//! Pruning of unused `wasm:js/callbacks` implementations.
//!
//! In the web's convention for components, a callback is a resource imported
//! from `wasm:js/callbacks`, and it's implemented by a resource of the same
//! name exported from the world. A host rejects any component which imports a
//! callback without exporting its implementation, but an implementation whose
//! callback isn't imported has no effect.
//!
//! Bindings generated for the web contain an implementation of every callback,
//! and the ones that a component doesn't need are removed here. A callback is
//! used if its type is mentioned by anything the main module imports, such as
//! the signature of a function, because then the component imports that type.
//! Whether the module ever calls the import doesn't matter: removing unused
//! imports is the linker's job.
//!
//! The linker can't remove the implementations because they're exported, so
//! removing one here leaves behind functions, and imports, that only it needed.
//! Those are found by looking through the module's code and are removed too.

use super::ComponentEncoder;
use super::world::add_live_import;
use crate::validation::{Export, Import, validate_adapter_module, validate_module};
use anyhow::{Context, Result};
use std::collections::{HashMap, HashSet};
use std::mem;
use wasmparser::{
    ConstExpr, ElementItems, ExternalKind, FunctionBody, Operator, Parser, Payload, TableInit,
    TypeRef,
};
use wit_parser::{
    InterfaceId, LiveTypes, Resolve, TypeDefKind, TypeId, TypeOwner, World, WorldItem, WorldKey,
    abi::AbiVariant,
};

/// The interface that callbacks are imported from.
pub(super) const CALLBACKS: &str = "wasm:js/callbacks";

/// Returns the interface that `world` imports callbacks from, if any.
pub(super) fn callbacks_interface(resolve: &Resolve, world: &World) -> Option<InterfaceId> {
    world.imports.keys().find_map(|key| match key {
        WorldKey::Interface(id) if resolve.id_of(*id).as_deref() == Some(CALLBACKS) => Some(*id),
        _ => None,
    })
}

/// Returns the resource that `world` exports to implement the callback `name`,
/// if any.
pub(super) fn callback_impl(resolve: &Resolve, world: &World, name: &str) -> Option<TypeId> {
    match world.exports.get(&WorldKey::Name(name.to_string()))? {
        WorldItem::Type { id, .. } if matches!(resolve.types[*id].kind, TypeDefKind::Resource) => {
            Some(*id)
        }
        _ => None,
    }
}

/// A callback whose implementation could be removed.
struct Callback {
    /// The resource in `wasm:js/callbacks`.
    import_ty: TypeId,
    /// The resource exported from the world.
    impl_ty: TypeId,
    /// World exports for the implementation: the resource and its functions.
    keys: Vec<WorldKey>,
    /// Core module exports for the implementation.
    core_exports: Vec<String>,
    live: bool,
}

impl ComponentEncoder {
    /// Removes implementations of callbacks that this component doesn't use from
    /// both the world and the main module.
    pub(super) fn prune_callbacks(&mut self) -> Result<()> {
        // Liveness isn't tracked between modules that are linked together.
        if self.adapters.values().any(|a| a.library_info.is_some()) {
            return Ok(());
        }
        let mut callbacks = self.find_callbacks();
        if callbacks.is_empty() {
            return Ok(());
        }

        let info = validate_module(self, &self.module, self.module_import_map.as_ref())
            .context("module was not valid")?;

        // Associate core exports with callbacks. Anything with a function that
        // isn't a plain synchronous export of the main module is left alone.
        let mut by_key = HashMap::new();
        let mut by_type = HashMap::new();
        for (i, callback) in callbacks.iter().enumerate() {
            by_key.extend(callback.keys.iter().map(|key| (key.clone(), i)));
            by_type.insert(callback.impl_ty, i);
        }
        let mut sync_exports = HashSet::new();
        for (name, export) in info.exports.iter() {
            let owner = match export {
                Export::WorldFunc(key, _, AbiVariant::GuestExport) => {
                    sync_exports.insert(key);
                    by_key.get(key)
                }
                Export::WorldFuncPostReturn(key) => by_key.get(key),
                Export::ResourceDtor(ty) => by_type.get(ty),
                _ => None,
            };
            if let Some(i) = owner {
                callbacks[*i].core_exports.push(name.to_string());
            }
        }
        callbacks.retain(|callback| {
            callback.keys.iter().all(|key| {
                matches!(
                    self.metadata.resolve.worlds[self.metadata.world].exports[key],
                    WorldItem::Type { .. }
                ) || sync_exports.contains(key)
            })
        });

        let resolve = &self.metadata.resolve;
        let world = &resolve.worlds[self.metadata.world];

        // Adapters can import callbacks as well. They haven't been minimized
        // yet so this may be more than they end up needing.
        let mut adapters = Vec::new();
        for (name, adapter) in self.adapters.iter() {
            let required_by_import = info.imports.required_from_adapter(name);
            if required_by_import.is_empty() && adapter.required_exports.is_empty() {
                continue;
            }
            let info = validate_adapter_module(
                self,
                &adapter.wasm,
                &required_by_import,
                &adapter.required_exports,
                None,
                info.index_type,
            )
            .with_context(|| {
                format!("failed to validate the imports of the adapter module `{name}`")
            })?;
            adapters.push(info);
        }

        // Types which are used regardless of which callbacks are.
        let owned_keys = callbacks
            .iter()
            .flat_map(|c| c.keys.iter().cloned())
            .collect::<HashSet<_>>();
        let mut callback_types = LiveTypes::default();
        for key in owned_keys.iter() {
            callback_types.add_world_item(resolve, &world.exports[key]);
        }
        let base_types = || {
            let mut types = LiveTypes::default();
            for (key, item) in world.exports.iter() {
                if !owned_keys.contains(key) {
                    types.add_world_item(resolve, item);
                }
            }
            for item in world.imports.values() {
                if let WorldItem::Type { id, .. } = item
                    && !callback_types.contains(*id)
                {
                    types.add_type_id(resolve, *id);
                }
            }
            for info in adapters.iter() {
                for (_, _, import) in info.imports.imports() {
                    add_live_import(resolve, world, import, &mut types);
                }
            }
            types
        };

        // Decide which callbacks are used. As everywhere else in this crate,
        // anything that the main module imports is presumed to be used, because
        // the linker is expected to have removed imports that aren't. The
        // exception is intrinsics for the implementations themselves, which are
        // there because the linker can't remove an implementation's exports.
        let mut used_types = base_types();
        for (_, _, import) in info.imports.imports() {
            if impl_intrinsic(import).is_none_or(|ty| callbacks.iter().all(|c| c.impl_ty != ty)) {
                add_live_import(resolve, world, import, &mut used_types);
            }
        }
        mark_used(&mut callbacks, &mut used_types, resolve, world);
        if callbacks.iter().all(|c| c.live) {
            return Ok(());
        }

        // Some callbacks are unused, so find the functions that are only there
        // for the sake of their exports. Any function that those exports don't
        // reach is kept, even if nothing else reaches it either.
        let module = CoreModule::parse(&self.module)?;
        let imports = info
            .imports
            .imports()
            .map(|(module, name, import)| ((module, name), import))
            .collect::<HashMap<(&str, &str), &Import>>();
        let intrinsics = module
            .imports
            .iter()
            .map(|import| impl_intrinsic(imports[import]))
            .collect::<Vec<_>>();
        let live_funcs = loop {
            let dead_exports = callbacks
                .iter()
                .filter(|c| !c.live)
                .flat_map(|c| &c.core_exports)
                .map(|name| name.as_str())
                .collect::<HashSet<_>>();
            let dead_impls = callbacks
                .iter()
                .filter(|c| !c.live)
                .map(|c| c.impl_ty)
                .collect::<HashSet<_>>();

            let work = dead_exports.iter().map(|name| module.exports[name]);
            let (from_dead, _) = module.reachable(work.collect())?;

            let mut work = module.roots.clone();
            for (name, func) in module.exports.iter() {
                if !dead_exports.contains(name) {
                    work.push(*func);
                }
            }
            for (i, from_dead) in from_dead.iter().enumerate() {
                let dead_intrinsic =
                    matches!(intrinsics.get(i), Some(Some(ty)) if dead_impls.contains(ty));
                if !from_dead && !dead_intrinsic {
                    work.push(i as u32);
                }
            }
            let (live_funcs, ref_funcs) = module.reachable(work)?;

            // An implementation can't be removed if what's left of the module
            // still needs it.
            let mut changed = false;
            for callback in callbacks.iter_mut().filter(|c| !c.live) {
                let intrinsic_required = intrinsics
                    .iter()
                    .zip(&live_funcs)
                    .any(|(ty, live)| *live && *ty == Some(callback.impl_ty));
                // A `ref.func` is only valid if something outside of a function
                // body, such as an export, refers to the same function. Keep
                // any export that could be what makes it valid.
                let export_required = callback
                    .core_exports
                    .iter()
                    .any(|name| ref_funcs.contains(&module.exports[name.as_str()]));
                if intrinsic_required || export_required {
                    used_types.add_type_id(resolve, callback.impl_ty);
                    changed = true;
                }
            }
            if !changed {
                break live_funcs;
            }
            mark_used(&mut callbacks, &mut used_types, resolve, world);
        };

        // Now that it's known which imports remain, find the types they use.
        let mut live_types = base_types();
        for (import, live) in module.imports.iter().zip(&live_funcs) {
            if *live {
                add_live_import(resolve, world, imports[import], &mut live_types);
            }
        }
        for key in callbacks.iter().filter(|c| c.live).flat_map(|c| &c.keys) {
            live_types.add_world_item(resolve, &world.exports[key]);
        }

        callbacks.retain(|c| !c.live);
        if callbacks.is_empty() {
            return Ok(());
        }
        let dead = callbacks;

        let drop_exports = dead
            .iter()
            .flat_map(|c| &c.core_exports)
            .map(|name| name.as_str())
            .collect::<HashSet<_>>();
        let wasm = crate::strip::run(&self.module, &live_funcs, &drop_exports)
            .context("failed to remove unused callbacks from module")?;

        // World-level types which only existed for the sake of dead callbacks
        // are no longer needed.
        let mut dead_types = LiveTypes::default();
        for key in dead.iter().flat_map(|c| &c.keys) {
            dead_types.add_world_item(resolve, &world.exports[key]);
        }
        let mut removed_types = dead.iter().map(|c| c.impl_ty).collect::<Vec<_>>();
        let mut removed_imports = HashSet::new();
        for (key, item) in world.imports.iter() {
            if let WorldItem::Type { id, .. } = item
                && dead_types.contains(*id)
                && !live_types.contains(*id)
            {
                removed_types.push(*id);
                removed_imports.insert(key.clone());
            }
        }
        let removed_exports = dead.iter().flat_map(|c| &c.keys).collect::<HashSet<_>>();

        self.module = wasm;
        self.main_module_exports
            .retain(|key| !removed_exports.contains(key));
        let resolve = &mut self.metadata.resolve;
        let world = &mut resolve.worlds[self.metadata.world];
        world
            .exports
            .retain(|key, _| !removed_exports.contains(key));
        world
            .imports
            .retain(|key, _| !removed_imports.contains(key));
        for id in removed_types {
            resolve.types[id].owner = TypeOwner::None;
        }
        Ok(())
    }

    /// Finds all callbacks which have an implementation exported from the main
    /// module. Their `core_exports` are not filled in.
    fn find_callbacks(&self) -> Vec<Callback> {
        let resolve = &self.metadata.resolve;
        let world = &resolve.worlds[self.metadata.world];
        let Some(interface) = callbacks_interface(resolve, world) else {
            return Vec::new();
        };
        let mut callbacks = Vec::new();
        for (name, import_ty) in resolve.interfaces[interface].types.iter() {
            if !matches!(resolve.types[*import_ty].kind, TypeDefKind::Resource) {
                continue;
            }
            let Some(impl_ty) = callback_impl(resolve, world, name) else {
                continue;
            };
            let key = WorldKey::Name(name.clone());
            if !self.main_module_exports.contains(&key)
                || self
                    .adapters
                    .values()
                    .any(|a| a.required_exports.contains(&key))
            {
                continue;
            }
            let mut keys = vec![key];
            for (key, item) in world.exports.iter() {
                if let WorldItem::Function(func) = item
                    && func.kind.resource() == Some(impl_ty)
                {
                    keys.push(key.clone());
                }
            }
            callbacks.push(Callback {
                import_ty: *import_ty,
                impl_ty,
                keys,
                core_exports: Vec::new(),
                live: false,
            });
        }
        callbacks
    }
}

/// Marks callbacks as live if `used_types` has either their own type or their
/// implementation's. Types used by those implementations are added too, which
/// may make more callbacks live.
fn mark_used(
    callbacks: &mut [Callback],
    used_types: &mut LiveTypes,
    resolve: &Resolve,
    world: &World,
) {
    loop {
        let mut changed = false;
        for callback in callbacks.iter_mut().filter(|c| !c.live) {
            if used_types.contains(callback.import_ty) || used_types.contains(callback.impl_ty) {
                callback.live = true;
                changed = true;
                for key in callback.keys.iter() {
                    used_types.add_world_item(resolve, &world.exports[key]);
                }
            }
        }
        if !changed {
            break;
        }
    }
}

/// Returns the exported resource that `import` is an intrinsic for, if any.
fn impl_intrinsic(import: &Import) -> Option<TypeId> {
    match import {
        Import::ExportedResourceNew(_, ty)
        | Import::ExportedResourceRep(_, ty)
        | Import::ExportedResourceDrop(_, ty) => Some(*ty),
        _ => None,
    }
}

/// The parts of a core module needed to determine which functions are live.
#[derive(Default)]
struct CoreModule<'a> {
    /// Module and field name of each imported function.
    imports: Vec<(&'a str, &'a str)>,
    /// Bodies of each defined function.
    bodies: Vec<FunctionBody<'a>>,
    /// Exported functions.
    exports: HashMap<&'a str, u32>,
    /// Functions that are referred to by something other than an export or
    /// another function.
    roots: Vec<u32>,
}

impl<'a> CoreModule<'a> {
    fn parse(wasm: &'a [u8]) -> Result<Self> {
        let mut ret = CoreModule::default();
        for payload in Parser::new(0).parse_all(wasm) {
            match payload? {
                Payload::ImportSection(s) => {
                    for import in s.into_imports() {
                        let import = import?;
                        if let TypeRef::Func(_) = import.ty {
                            ret.imports.push((import.module, import.name));
                        }
                    }
                }
                Payload::TableSection(s) => {
                    for table in s {
                        if let TableInit::Expr(expr) = table?.init {
                            ret.add_const_expr(&expr)?;
                        }
                    }
                }
                Payload::GlobalSection(s) => {
                    for global in s {
                        ret.add_const_expr(&global?.init_expr)?;
                    }
                }
                Payload::ExportSection(s) => {
                    for export in s {
                        let export = export?;
                        if let ExternalKind::Func | ExternalKind::FuncExact = export.kind {
                            ret.exports.insert(export.name, export.index);
                        }
                    }
                }
                Payload::StartSection { func, .. } => ret.roots.push(func),
                Payload::ElementSection(s) => {
                    for element in s {
                        match element?.items {
                            ElementItems::Functions(funcs) => {
                                for func in funcs {
                                    ret.roots.push(func?);
                                }
                            }
                            ElementItems::Expressions(_, exprs) => {
                                for expr in exprs {
                                    ret.add_const_expr(&expr?)?;
                                }
                            }
                        }
                    }
                }
                Payload::CodeSectionEntry(body) => ret.bodies.push(body),
                _ => {}
            }
        }
        Ok(ret)
    }

    /// Returns whether each function is reachable from those in `work`, and the
    /// targets of every `ref.func` in the reachable functions.
    fn reachable(&self, mut work: Vec<u32>) -> Result<(Vec<bool>, HashSet<u32>)> {
        let mut reachable = vec![false; self.imports.len() + self.bodies.len()];
        let mut ref_funcs = HashSet::new();
        while let Some(func) = work.pop() {
            let func = func as usize;
            if mem::replace(&mut reachable[func], true) || func < self.imports.len() {
                continue;
            }
            let mut ops = self.bodies[func - self.imports.len()].get_operators_reader()?;
            while !ops.eof() {
                match ops.read()? {
                    Operator::Call { function_index } | Operator::ReturnCall { function_index } => {
                        work.push(function_index)
                    }
                    Operator::RefFunc { function_index } => {
                        work.push(function_index);
                        ref_funcs.insert(function_index);
                    }
                    _ => {}
                }
            }
        }
        Ok((reachable, ref_funcs))
    }

    fn add_const_expr(&mut self, expr: &ConstExpr<'_>) -> Result<()> {
        for op in expr.get_operators_reader() {
            if let Operator::RefFunc { function_index } = op? {
                self.roots.push(function_index);
            }
        }
        Ok(())
    }
}
