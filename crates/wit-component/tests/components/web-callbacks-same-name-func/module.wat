;; `b` is an unused callback, but the export of the same name is a function and
;; not an implementation of it.
(module
  (import "wasm:js/callbacks" "[constructor]a" (func $new-callback-a (param i64) (result i32)))
  (import "[export]$root" "[resource-new]a" (func $new-a (param i32) (result i32)))
  (func (export "[constructor]a") (param i64) (result i32) (call $new-a (i32.const 1)))
  (func (export "[method]a.call") (param i32 i32))
  (func (export "b"))
  (func (export "_initialize") (drop (call $new-callback-a (i64.const 0))))
)
