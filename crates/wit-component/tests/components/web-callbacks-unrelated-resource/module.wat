;; `b` should be removed, but not `other` or `unused` because they have nothing
;; to do with callbacks.
(module
  (import "wasm:js/callbacks" "[constructor]a" (func $new-callback-a (param i64) (result i32)))
  (import "$root" "[resource-drop]other" (func $drop-other (param i32)))
  (import "[export]$root" "[resource-new]a" (func $new-a (param i32) (result i32)))
  (import "[export]$root" "[resource-new]b" (func $new-b (param i32) (result i32)))
  (func (export "[constructor]a") (param i64) (result i32) (call $new-a (i32.const 1)))
  (func (export "[method]a.call") (param i32 i32))
  (func (export "[constructor]b") (param i64) (result i32) (call $new-b (i32.const 1)))
  (func (export "[method]b.call") (param i32 i32))
  (func (export "_initialize")
    (drop (call $new-callback-a (i64.const 0)))
    (call $drop-other (i32.const 1)))
)
