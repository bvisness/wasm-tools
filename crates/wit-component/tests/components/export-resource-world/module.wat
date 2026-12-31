(module
  (import "$root" "[resource-drop]imp" (func (param i32)))
  (import "[export]$root" "[resource-new]a" (func $new (param i32) (result i32)))
  (import "[export]$root" "[resource-rep]a" (func $rep (param i32) (result i32)))
  (import "[export]$root" "[resource-drop]a" (func (param i32)))
  (import "[export]$root" "[resource-new]no-dtor" (func $new-no-dtor (param i32) (result i32)))

  (func (export "[constructor]a") (result i32)
    (call $new (i32.const 100))
  )
  (func (export "[method]a.get") (param i32) (result i32)
    local.get 0
  )
  (func (export "[static]a.other-new") (param i32) (result i32)
    (call $new (i32.const 200))
  )
  (func (export "[dtor]a") (param i32)
    ;; ...
  )
  (func (export "make") (result i32)
    (call $new-no-dtor (i32.const 300))
  )
  (func (export "take") (param i32 i32)
    ;; ...
  )
)
