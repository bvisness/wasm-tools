(module
  (import "wasm:js/global" "then" (func $then (param i32 i32 i32 i32)))
  (import "[export]$root" "[resource-new]a" (func $new-a (param i32) (result i32)))
  (func (export "[constructor]a") (param i64) (result i32) (call $new-a (i32.const 1)))
  (func (export "[method]a.call") (param i32 i32))
  (func (export "_initialize")
    (call $then (i32.const 0) (i32.const 0) (i32.const 0) (i32.const 0)))
)
