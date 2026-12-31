//! Removal of dead functions from a core module.
//!
//! Unlike `gc.rs`, which minimizes adapters, this handles arbitrary modules but
//! only removes functions and exports. The caller decides what's live.

use anyhow::Result;
use std::collections::HashSet;
use std::convert::Infallible;
use wasm_encoder::reencode::{Error, Reencode, utils};
use wasm_encoder::{
    CodeSection, ElementSection, ExportSection, FunctionSection, GlobalSection, ImportSection,
    IndirectNameMap, Module, NameMap, NameSection, RawSection, StartSection, TableSection,
};
use wasmparser::{FunctionBody, KnownCustom, Name, Operator, Parser, Payload, TypeRef};

/// Removes all functions of `wasm` which aren't in `live`, a list indexed by
/// function index, along with all exports in `drop_exports`.
///
/// Live functions, and everything else that remains in the module, must not
/// refer to dead functions. A `ref.func` in a live function must not rely on an
/// export in `drop_exports` to declare its function.
///
/// Live function bodies are preserved byte-for-byte other than the function
/// indices within them, which are updated in-place. If the module has DWARF,
/// which refers to code by its offset in the code section, then dead functions
/// are replaced with a stub of the same size instead of being removed.
pub fn run(wasm: &[u8], live: &[bool], drop_exports: &HashSet<&str>) -> Result<Vec<u8>> {
    let mut num_imports = 0;
    let mut has_dwarf = false;
    for payload in Parser::new(0).parse_all(wasm) {
        match payload? {
            Payload::ImportSection(s) => {
                for import in s.into_imports() {
                    if is_func(&import?.ty) {
                        num_imports += 1;
                    }
                }
            }
            Payload::CustomSection(s) if s.name() == ".debug_info" => has_dwarf = true,
            _ => {}
        }
    }

    let mut map = Vec::with_capacity(live.len());
    let mut next = 0;
    for (i, live) in live.iter().enumerate() {
        let keep_slot = *live || (has_dwarf && i >= num_imports);
        map.push(keep_slot.then_some(next));
        if keep_slot {
            next += 1;
        }
    }

    let mut strip = Strip { live, map };
    strip
        .module(wasm, num_imports, has_dwarf, drop_exports)
        .map_err(|e| anyhow::anyhow!("{e}"))
}

fn is_func(ty: &TypeRef) -> bool {
    matches!(ty, TypeRef::Func(_) | TypeRef::FuncExact(_))
}

struct Strip<'a> {
    live: &'a [bool],
    /// New index of each function, or `None` if it's been removed.
    map: Vec<Option<u32>>,
}

impl Strip<'_> {
    fn module(
        &mut self,
        wasm: &[u8],
        num_imports: usize,
        has_dwarf: bool,
        drop_exports: &HashSet<&str>,
    ) -> Result<Vec<u8>, Error<Infallible>> {
        let mut module = Module::new();
        for payload in Parser::new(0).parse_all(wasm) {
            let payload = payload?;
            match payload {
                Payload::ImportSection(s) => {
                    let mut imports = ImportSection::new();
                    let mut func = 0;
                    for import in s.into_imports() {
                        let import = import?;
                        if is_func(&import.ty) {
                            func += 1;
                            if self.map[func - 1].is_none() {
                                continue;
                            }
                        }
                        self.parse_import(&mut imports, import)?;
                    }
                    module.section(&imports);
                }
                Payload::FunctionSection(s) => {
                    let mut funcs = FunctionSection::new();
                    for (ty, new_index) in s.into_iter().zip(&self.map[num_imports..]) {
                        let ty = ty?;
                        if new_index.is_some() {
                            funcs.function(ty);
                        }
                    }
                    module.section(&funcs);
                }
                Payload::TableSection(s) => {
                    let mut tables = TableSection::new();
                    self.parse_table_section(&mut tables, s)?;
                    module.section(&tables);
                }
                Payload::GlobalSection(s) => {
                    let mut globals = GlobalSection::new();
                    self.parse_global_section(&mut globals, s)?;
                    module.section(&globals);
                }
                Payload::ExportSection(s) => {
                    let mut exports = ExportSection::new();
                    for export in s {
                        let export = export?;
                        if !drop_exports.contains(export.name) {
                            self.parse_export(&mut exports, export)?;
                        }
                    }
                    module.section(&exports);
                }
                Payload::StartSection { func, .. } => {
                    module.section(&StartSection {
                        function_index: self.function_index(func)?,
                    });
                }
                Payload::ElementSection(s) => {
                    let mut elements = ElementSection::new();
                    self.parse_element_section(&mut elements, s)?;
                    module.section(&elements);
                }
                Payload::CodeSectionStart {
                    ref unchecked_range,
                    ..
                } => {
                    let (id, _) = payload.as_section().unwrap();
                    let range = unchecked_range.start as usize..unchecked_range.end as usize;
                    let bodies = code_bodies(wasm)?;
                    if has_dwarf {
                        // Edit a copy of the entire section so that nothing in
                        // it can move.
                        let mut data = wasm[range.clone()].to_vec();
                        for (i, body) in bodies.iter().enumerate() {
                            let start = body.range().start as usize - range.start;
                            let end = body.range().end as usize - range.start;
                            let bytes = &mut data[start..end];
                            if self.live[num_imports + i] {
                                self.patch_body(body, bytes)?;
                            } else {
                                stub_body(bytes);
                            }
                        }
                        module.section(&RawSection { id, data: &data });
                    } else {
                        let mut code = CodeSection::new();
                        for (i, body) in bodies.iter().enumerate() {
                            if self.live[num_imports + i] {
                                let mut bytes = body.as_bytes().to_vec();
                                self.patch_body(body, &mut bytes)?;
                                code.raw(&bytes);
                            }
                        }
                        module.section(&code);
                    }
                }
                Payload::CustomSection(ref s) => {
                    // Optional hints which are indexed by function.
                    if s.name().starts_with("metadata.code.") {
                        continue;
                    }
                    if let KnownCustom::Name(names) = s.as_known() {
                        module.section(&self.custom_name_section(names)?);
                    } else {
                        self.parse_custom_section(&mut module, s.clone())?;
                    }
                }
                _ => {
                    if let Some((id, range)) = payload.as_section() {
                        module.section(&RawSection {
                            id,
                            data: &wasm[range.start as usize..range.end as usize],
                        });
                    }
                }
            }
        }
        Ok(module.finish())
    }

    /// Updates all function indices in `bytes`, the contents of `body`.
    fn patch_body(
        &mut self,
        body: &FunctionBody<'_>,
        bytes: &mut [u8],
    ) -> Result<(), Error<Infallible>> {
        let base = body.range().start;
        let mut ops = body.get_operators_reader()?;
        while !ops.eof() {
            let (op, offset) = ops.read_with_offset()?;
            let (Operator::Call { function_index }
            | Operator::ReturnCall { function_index }
            | Operator::RefFunc { function_index }) = op
            else {
                continue;
            };
            // All of these are a one-byte opcode followed by just the index.
            let start = (offset + 1 - base) as usize;
            let end = (ops.original_position() - base) as usize;
            write_leb_in_place(&mut bytes[start..end], self.function_index(function_index)?);
        }
        Ok(())
    }

    fn live_names(
        &mut self,
        names: wasmparser::IndirectNameMap<'_>,
    ) -> Result<IndirectNameMap, Error<Infallible>> {
        let mut ret = IndirectNameMap::new();
        for naming in names {
            let naming = naming?;
            // Functions which have been replaced with a stub no longer have
            // the locals or labels that these names are for.
            if self.live.get(naming.index as usize) == Some(&true) {
                let inner = utils::name_map(naming.names, Ok::<_, Error<Infallible>>)?;
                ret.append(self.function_index(naming.index)?, &inner);
            }
        }
        Ok(ret)
    }
}

impl Reencode for Strip<'_> {
    type Error = Infallible;

    fn function_index(&mut self, func: u32) -> Result<u32, Error<Infallible>> {
        Ok(self.map[func as usize].expect("live items should only refer to live functions"))
    }

    fn parse_custom_name_subsection(
        &mut self,
        names: &mut NameSection,
        section: Name<'_>,
    ) -> Result<(), Error<Infallible>> {
        match section {
            Name::Function(map) => {
                let mut ret = NameMap::new();
                for naming in map {
                    let naming = naming?;
                    if let Some(Some(index)) = self.map.get(naming.index as usize) {
                        ret.append(*index, naming.name);
                    }
                }
                names.functions(&ret);
            }
            Name::Local(map) => {
                names.locals(&self.live_names(map)?);
            }
            Name::Label(map) => {
                names.labels(&self.live_names(map)?);
            }
            other => utils::parse_custom_name_subsection(self, names, other)?,
        }
        Ok(())
    }
}

fn code_bodies(wasm: &[u8]) -> Result<Vec<FunctionBody<'_>>, wasmparser::Error> {
    let mut bodies = Vec::new();
    for payload in Parser::new(0).parse_all(wasm) {
        if let Payload::CodeSectionEntry(body) = payload? {
            bodies.push(body);
        }
    }
    Ok(bodies)
}

/// Replaces a function body with one of the same size that does nothing but
/// trap, and is therefore valid for any function type.
fn stub_body(bytes: &mut [u8]) {
    let [locals, unreachable, padding @ .., end] = bytes else {
        // This is a function with no locals or instructions, so there's nothing
        // to remove.
        return;
    };
    *locals = 0x00;
    *unreachable = 0x00;
    padding.fill(0x01);
    *end = 0x0b;
}

/// Overwrites the LEB128 in `bytes` with `value`, padded to the same width.
fn write_leb_in_place(bytes: &mut [u8], mut value: u32) {
    let (last, rest) = bytes.split_last_mut().unwrap();
    for byte in rest {
        *byte = (value & 0x7f) as u8 | 0x80;
        value >>= 7;
    }
    assert!(value < 0x80);
    *last = value as u8;
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fmt::Write;
    use wasmparser::{Validator, WasmFeatures};

    /// Strips the functions with the indices in `dead` and the exports in
    /// `drop_exports`, and validates the result.
    fn strip(wasm: &[u8], dead: &[u32], drop_exports: &[&str]) -> Vec<u8> {
        let total = function_names(wasm).len();
        let live = (0..total as u32)
            .map(|i| !dead.contains(&i))
            .collect::<Vec<_>>();
        let ret = run(wasm, &live, &drop_exports.iter().copied().collect()).unwrap();
        Validator::new_with_features(WasmFeatures::all())
            .validate_all(&ret)
            .unwrap();
        ret
    }

    fn function_names(wasm: &[u8]) -> Vec<(u32, String)> {
        let mut ret = Vec::new();
        for payload in Parser::new(0).parse_all(wasm) {
            let Payload::CustomSection(s) = payload.unwrap() else {
                continue;
            };
            let KnownCustom::Name(names) = s.as_known() else {
                continue;
            };
            for name in names {
                if let Name::Function(map) = name.unwrap() {
                    for naming in map {
                        let naming = naming.unwrap();
                        ret.push((naming.index, naming.name.to_string()));
                    }
                }
            }
        }
        ret
    }

    fn local_names(wasm: &[u8]) -> Vec<(u32, String)> {
        let mut ret = Vec::new();
        for payload in Parser::new(0).parse_all(wasm) {
            let Payload::CustomSection(s) = payload.unwrap() else {
                continue;
            };
            let KnownCustom::Name(names) = s.as_known() else {
                continue;
            };
            for name in names {
                if let Name::Local(map) = name.unwrap() {
                    for func in map {
                        let func = func.unwrap();
                        for naming in func.names {
                            ret.push((func.index, naming.unwrap().name.to_string()));
                        }
                    }
                }
            }
        }
        ret
    }

    /// Returns the contents of the code section, and the offset within it and
    /// bytes of each body.
    fn code(wasm: &[u8]) -> (&[u8], Vec<(usize, &[u8])>) {
        let mut section = 0..0;
        for payload in Parser::new(0).parse_all(wasm) {
            if let Payload::CodeSectionStart {
                unchecked_range, ..
            } = payload.unwrap()
            {
                section = unchecked_range.start as usize..unchecked_range.end as usize;
            }
        }
        let bodies = code_bodies(wasm)
            .unwrap()
            .into_iter()
            .map(|b| (b.range().start as usize - section.start, b.as_bytes()))
            .collect();
        (&wasm[section], bodies)
    }

    /// Returns the targets of every call in the body.
    fn calls(wasm: &[u8], body: usize) -> Vec<u32> {
        let bodies = code_bodies(wasm).unwrap();
        let mut ret = Vec::new();
        for op in bodies[body].get_operators_reader().unwrap() {
            if let Operator::Call { function_index }
            | Operator::ReturnCall { function_index }
            | Operator::RefFunc { function_index } = op.unwrap()
            {
                ret.push(function_index);
            }
        }
        ret
    }

    fn names(list: &[(u32, &str)]) -> Vec<(u32, String)> {
        list.iter().map(|(i, n)| (*i, n.to_string())).collect()
    }

    const SMALL: &str = r#"
        (module
            (import "m" "dead" (func $dead-import (param i32)))
            (import "m" "live" (func $live-import (param i32)))
            (table 1 funcref)
            (global funcref (ref.func $live2))
            (elem (i32.const 0) $live2)
            (func $dead1 (export "dead") (param $x i32) (result i32)
                (local $y i64)
                local.get $x
                call $dead-import
                local.get $x)
            (func $live1 (export "live") (param $p i32)
                local.get $p
                call $live-import
                call $live2
                drop
                ref.func $live2
                drop)
            (func $dead-empty)
            (func $live2 (result i32)
                (local $q i32)
                return_call $live2)
            (@custom "metadata.code.example" "")
            (@custom "other" "abc")
        )
    "#;

    fn custom_section_names(wasm: &[u8]) -> Vec<String> {
        let mut ret = Vec::new();
        for payload in Parser::new(0).parse_all(wasm) {
            if let Payload::CustomSection(s) = payload.unwrap() {
                ret.push(s.name().to_string());
            }
        }
        ret
    }

    #[test]
    fn names_follow_functions() {
        let wasm = wat::parse_str(SMALL).unwrap();
        let ret = strip(&wasm, &[0, 2, 4], &["dead"]);
        assert_eq!(
            function_names(&ret),
            names(&[(0, "live-import"), (1, "live1"), (2, "live2")])
        );
        assert_eq!(local_names(&ret), names(&[(1, "p"), (2, "q")]));
        assert_eq!(calls(&ret, 0), [0, 2, 2]);
        assert_eq!(calls(&ret, 1), [2]);
        assert_eq!(custom_section_names(&ret), ["other", "name"]);
    }

    #[test]
    fn wide_indices_keep_their_width() {
        // Function 0 is dead, so 128 becomes 127 and no longer needs two bytes.
        let mut wat = String::from("(module (func $f0)");
        for i in 1..200 {
            write!(wat, "(func $f{i})").unwrap();
        }
        wat.push_str(
            "(func $caller (export \"caller\")
                call $f1 call $f127 call $f128 call $f199)
            )",
        );
        let wasm = wat::parse_str(&wat).unwrap();
        let ret = strip(&wasm, &[0], &[]);
        assert_eq!(calls(&ret, 199), [0, 126, 127, 198]);
        let (_, bodies) = code(&ret);
        assert_eq!(
            bodies[199].1,
            [
                0x00, // locals
                0x10, 0x00, // 1 => 0
                0x10, 0x7e, // 127 => 126
                0x10, 0xff, 0x00, // 128 => 127
                0x10, 0xc6, 0x01, // 199 => 198
                0x0b,
            ]
        );
    }

    #[test]
    fn dwarf_offsets_are_preserved() {
        let wat = SMALL.replace("\"other\"", "\".debug_info\"");
        let wasm = wat::parse_str(&wat).unwrap();
        let ret = strip(&wasm, &[0, 2, 4], &["dead"]);

        // Only the dead import's index goes away.
        assert_eq!(
            function_names(&ret),
            names(&[
                (0, "live-import"),
                (1, "dead1"),
                (2, "live1"),
                (3, "dead-empty"),
                (4, "live2"),
            ])
        );
        assert_eq!(local_names(&ret), names(&[(2, "p"), (4, "q")]));
        assert_eq!(calls(&ret, 1), [0, 4, 4]);

        let (before, before_bodies) = code(&wasm);
        let (after, after_bodies) = code(&ret);
        assert_eq!(before.len(), after.len());
        assert_eq!(before_bodies.len(), after_bodies.len());
        for ((before_offset, before), (after_offset, after)) in
            before_bodies.iter().zip(&after_bodies)
        {
            assert_eq!(before_offset, after_offset);
            assert_eq!(before.len(), after.len());
        }
        let (_, stub) = after_bodies[0];
        assert_eq!(stub[..3], [0x00, 0x00, 0x01]);
        assert_eq!(stub.last(), Some(&0x0b));
        assert_eq!(after_bodies[2].1, [0x00, 0x0b]);
    }
}
