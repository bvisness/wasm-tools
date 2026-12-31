;; Both callbacks are used so nothing should be changed, including functions
;; which are unreachable.
(module
  (import "wasm:js/callbacks" "[constructor]a" (func $new-callback-a (param i64) (result i32)))
  (import "wasm:js/callbacks" "[constructor]b" (func $new-callback-b (param i64) (result i32)))
  (import "wasm:js/global" "add" (func $add (param i32 i32)))
  (import "[export]$root" "[resource-new]a" (func $new-a (param i32) (result i32)))
  (import "[export]$root" "[resource-new]b" (func $new-b (param i32) (result i32)))
  (func (export "[constructor]a") (param i64) (result i32) (call $new-a (i32.const 1)))
  (func (export "[method]a.call") (param i32 i32))
  (func (export "[constructor]b") (param i64) (result i32) (call $new-b (i32.const 1)))
  (func (export "[method]b.call") (param i32 i32))
  (func $unreachable)
  (func (export "_initialize")
    (call $add
      (call $new-callback-a (i64.const 0))
      (call $new-callback-b (i64.const 0))))
)
