;; Only `a` is used, so everything for `b` should be removed: its exports, the
;; functions and imports that only those reached, and the `message` type.
(module
  (import "wasm:js/global" "log" (func $log))
  (import "[export]$root" "[resource-new]b" (func $new-b (param i32) (result i32)))
  (import "[export]$root" "[resource-drop]b" (func $drop-b (param i32)))
  (import "wasm:js/global" "[resource-drop]message" (func $drop-message (param i32)))
  (import "wasm:js/callbacks" "[constructor]a" (func $new-callback-a (param i64) (result i32)))
  (import "wasm:js/callbacks" "[resource-drop]a" (func $drop-callback-a (param i32)))
  (import "wasm:js/global" "add" (func $add (param i32)))
  (import "[export]$root" "[resource-new]a" (func $new-a (param i32) (result i32)))
  (import "wasm:js/global" "[resource-drop]event" (func $drop-event (param i32)))

  (memory (export "memory") 1)
  (data (i32.const 0) "data")

  (func $b-ctor (export "[constructor]b") (param $rep i64) (result i32)
    call $helper-b
    local.get $rep
    i32.wrap_i64
    call $new-b)
  (func $b-call (export "[method]b.call") (param $self i32) (param $e i32) (param $m i32) (result i32)
    call $shared
    local.get $m
    call $drop-message
    local.get $e
    call $drop-event
    i32.const 0)
  (func $b-post (export "cabi_post_[method]b.call") (param $ret i32)
    call $helper-b)
  (func $b-dtor (export "[dtor]b") (param $rep i32)
    call $helper-b)
  (func $helper-b
    call $log)

  (func $shared)

  (func $a-ctor (export "[constructor]a") (param $rep i64) (result i32)
    local.get $rep
    i32.wrap_i64
    call $new-a)
  (func $a-call (export "[method]a.call") (param $self i32) (param $e i32)
    call $shared
    local.get $e
    call $drop-event)
  (func $a-dtor (export "[dtor]a") (param $rep i32))

  (func $init (export "_initialize")
    (local $callback i32)
    i64.const 1
    call $new-callback-a
    local.tee $callback
    call $add
    local.get $callback
    call $drop-callback-a)

  (func $unrecognized (export "unrecognized"))
)
