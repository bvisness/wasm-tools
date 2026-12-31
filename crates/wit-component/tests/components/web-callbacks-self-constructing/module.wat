;; `b` is only constructed by its own implementation, so that can never run. It's
;; still kept because its constructor is imported, which is all that's checked.
(module
  (import "wasm:js/callbacks" "[constructor]a" (func $new-callback-a (param i64) (result i32)))
  (import "wasm:js/callbacks" "[constructor]b" (func $new-callback-b (param i64) (result i32)))
  (import "[export]$root" "[resource-new]a" (func $new-a (param i32) (result i32)))
  (import "[export]$root" "[resource-new]b" (func $new-b (param i32) (result i32)))
  (func (export "[constructor]a") (param i64) (result i32) (call $new-a (i32.const 1)))
  (func (export "[method]a.call") (param i32 i32))
  (func (export "[constructor]b") (param i64) (result i32) (call $new-b (i32.const 1)))
  (func (export "[method]b.call") (param i32 i32) (drop (call $new-callback-b (i64.const 0))))
  (func (export "_initialize") (drop (call $new-callback-a (i64.const 0))))
)
