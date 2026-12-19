import Lake
open Lake DSL

package BFCUL where

lean_lib src where
  globs := `src.+
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`pp.fieldNotation, false⟩,
    ⟨`pp.proofs, true⟩,
    ⟨`weak.linter.concreteInstances, false⟩
  ]

require "leanprover-community" / "mathlib" @ git "v4.37.1"

@[default_target]
lean_exe «bfcul» where
  root := `Main
