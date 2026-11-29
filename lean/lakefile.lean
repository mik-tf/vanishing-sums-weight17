import Lake
open Lake DSL

package vanishing_sums where
  leanOptions := #[⟨`autoImplicit, false⟩]

-- Same Mathlib pin as keiper-li-sign-runs (fc4f59e5, tag v4.36.0).
require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"

@[default_target] lean_lib VanishingSums where
  roots := #[`VanishingSums.Defs, `VanishingSums.Statement, `VanishingSums.Sanity, `VanishingSums.Reduction, `VanishingSums.Weight4, `VanishingSums.P34, `VanishingSums.P4bProof, `VanishingSums.P3Proof, `VanishingSums.P4aProof, `VanishingSums.Search, `VanishingSums.Data.C17, `VanishingSums.T12, `VanishingSums.T3, `VanishingSums.T4, `VanishingSums.T6, `VanishingSums.Cert, `VanishingSums.T9a, `VanishingSums.T7a, `VanishingSums.T6b, `VanishingSums.T7b, `VanishingSums.T5, `VanishingSums.T6c, `VanishingSums.T9b, `VanishingSums.T7c, `VanishingSums.T7d, `VanishingSums.T9c]

lean_lib VSCert where
  srcDir := "cert"
  roots := #[]
  globs := #[.submodules `VSCert]

lean_lib Challenge
lean_lib Solution
