(module
  (import "cm32p2_ex_" "a_new" (func $new (param i32) (result i32)))
  (import "cm32p2_ex_" "a_rep" (func (param i32) (result i32)))
  (import "cm32p2_ex_" "a_drop" (func (param i32)))

  (memory (export "cm32p2_memory") 0)

  (func (export "cm32p2||[constructor]a") (result i32)
    (call $new (i32.const 100))
  )
  (func (export "cm32p2||[method]a.get") (param i32) (result i32)
    local.get 0
  )
  (func (export "cm32p2||a_dtor") (param i32)
    ;; ...
  )
  (func (export "cm32p2||take") (param i32)
    ;; ...
  )
)
