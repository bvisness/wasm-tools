(module
  (import "wasm:js/global" "add" (func $add (param i32)))
  (func (export "log") (call $add (i32.const 1)))
)
