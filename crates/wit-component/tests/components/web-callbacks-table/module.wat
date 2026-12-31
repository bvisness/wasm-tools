;; Everything in a table is reachable, including here an intrinsic for the
;; implementation of `b`, so `b` must be kept.
(module
  (import "wasm:js/callbacks" "[constructor]a" (func $new-callback-a (param i64) (result i32)))
  (import "[export]$root" "[resource-new]a" (func $new-a (param i32) (result i32)))
  (import "[export]$root" "[resource-new]b" (func $new-b (param i32) (result i32)))
  (table 1 funcref)
  (elem (i32.const 0) $in-table)
  (func $in-table (drop (call $new-b (i32.const 0))))
  (func (export "[constructor]a") (param i64) (result i32) (call $new-a (i32.const 1)))
  (func (export "[method]a.call") (param i32 i32))
  (func (export "[constructor]b") (param i64) (result i32) (call $new-b (i32.const 1)))
  (func (export "[method]b.call") (param i32 i32))
  (func (export "_initialize") (drop (call $new-callback-a (i64.const 0))))
)
