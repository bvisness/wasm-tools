use pretty_assertions::assert_eq;
use wit_encoder::{
    Package, PackageName, Params, ResourceFunc, StandaloneFunc, Type, TypeDef, World,
    packages_from_parsed,
};

const WIT: &str = r#"package foo:bar;

world my-world {
  resource a {
  }
  resource b {
    constructor();
    get: func() -> u32;
  }
  type t = list<b>;
  export resource c {
    constructor(x: u32);
    get: func() -> u32;
    make: static func(x: borrow<b>) -> c;
  }
  export resource d {
  }
  import f: func(x: a);
  export g: func(x: borrow<c>, y: t) -> a;
  export h: func() -> d;
}
"#;

#[test]
fn round_trip() {
    // First round trip
    let mut resolve = wit_parser::Resolve::new();
    resolve.push_str("", WIT).unwrap();
    let packages = packages_from_parsed(&resolve);

    assert_eq!(packages.len(), 1, "Should create exactly one package");
    let package = &packages[0];
    assert_eq!(WIT, package.to_string());

    // Second round trip
    let mut resolve = wit_parser::Resolve::new();
    resolve.push_str("", &package.to_string()).unwrap();
    let packages = packages_from_parsed(&resolve);

    assert_eq!(packages.len(), 1, "Should create exactly one package");
    let package = &packages[0];
    assert_eq!(WIT, package.to_string());
}

#[test]
fn build() {
    let mut package = Package::new(PackageName::new("foo", "bar", None));
    let mut world = World::new("my-world");

    world.type_def_import(TypeDef::resource("a", Vec::<ResourceFunc>::new()));
    world.type_def_export(TypeDef::resource("c", {
        let mut get = ResourceFunc::method("get", false);
        get.set_result(Some(Type::U32));
        [get]
    }));
    world.function_export({
        let mut func = StandaloneFunc::new("g", false);
        func.set_params(Params::from_iter([("x", Type::borrow("c"))]));
        func.set_result(Some(Type::named("a")));
        func
    });
    package.world(world);

    let expected = r#"package foo:bar;

world my-world {
  resource a {
  }
  export resource c {
    get: func() -> u32;
  }
  export g: func(x: borrow<c>) -> a;
}
"#;
    assert_eq!(expected, package.to_string());

    // The result must also be valid WIT.
    let mut resolve = wit_parser::Resolve::new();
    resolve.push_str("", &package.to_string()).unwrap();
}
