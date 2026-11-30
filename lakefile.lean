import Lake
open Lake DSL

package psic where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib PSIC where
