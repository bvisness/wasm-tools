;; Setters are only valid alongside their getters, so the getters must be
;; preserved in the component's imports even though they aren't imported here.
(module
  (import "foo:foo/props" "[set]prop" (func (param i32)))
  (import "foo:foo/props" "[method][set]r.p" (func (param i32 i32)))
  (import "foo:foo/props" "[static][set]r.s" (func (param i32)))
  (import "$root" "[set]root-prop" (func (param i32)))
)
