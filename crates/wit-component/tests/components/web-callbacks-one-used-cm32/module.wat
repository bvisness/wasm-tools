;; Same as `web-callbacks-one-used`, but with `cm32p2` names.
(module
  (import "cm32p2|wasm:js/global" "log" (func $log))
  (import "cm32p2_ex_" "b_new" (func $new-b (param i32) (result i32)))
  (import "cm32p2_ex_" "b_drop" (func $drop-b (param i32)))
  (import "cm32p2|wasm:js/global" "message_drop" (func $drop-message (param i32)))
  (import "cm32p2|wasm:js/callbacks" "[constructor]a" (func $new-callback-a (param i64) (result i32)))
  (import "cm32p2|wasm:js/callbacks" "a_drop" (func $drop-callback-a (param i32)))
  (import "cm32p2|wasm:js/global" "add" (func $add (param i32)))
  (import "cm32p2_ex_" "a_new" (func $new-a (param i32) (result i32)))
  (import "cm32p2|wasm:js/global" "event_drop" (func $drop-event (param i32)))

  (memory (export "cm32p2_memory") 1)

  (func $b-ctor (export "cm32p2||[constructor]b") (param $rep i64) (result i32)
    call $helper-b
    local.get $rep
    i32.wrap_i64
    call $new-b)
  (func $b-call (export "cm32p2||[method]b.call") (param $self i32) (param $e i32) (param $m i32) (result i32)
    call $shared
    local.get $m
    call $drop-message
    local.get $e
    call $drop-event
    i32.const 0)
  (func $b-post (export "cm32p2||[method]b.call_post") (param $ret i32)
    call $helper-b)
  (func $b-dtor (export "cm32p2||b_dtor") (param $rep i32)
    call $helper-b)
  (func $helper-b
    call $log)

  (func $shared)

  (func $a-ctor (export "cm32p2||[constructor]a") (param $rep i64) (result i32)
    local.get $rep
    i32.wrap_i64
    call $new-a)
  (func $a-call (export "cm32p2||[method]a.call") (param $self i32) (param $e i32)
    call $shared
    local.get $e
    call $drop-event)
  (func $a-dtor (export "cm32p2||a_dtor") (param $rep i32))

  (func $init (export "cm32p2_initialize")
    (local $callback i32)
    i64.const 1
    call $new-callback-a
    local.tee $callback
    call $add
    local.get $callback
    call $drop-callback-a)
)
