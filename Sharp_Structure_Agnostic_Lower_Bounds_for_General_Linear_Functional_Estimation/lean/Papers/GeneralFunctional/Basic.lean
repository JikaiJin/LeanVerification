module

public import Mathlib.Data.Nat.Basic

/-!
# Fixed notation for the general functional estimation paper

This file records the numerical nondegeneracy order and the descriptive scope
of the main assumptions section. The scope description is not a proof premise.
-/

@[expose] public section

namespace Papers.GeneralFunctional.Definitions

-- @node: def:nondegeneracy-index
/-- [The fixed nondegeneracy order](goal) is ten, as used for the conditioning-coordinate measure space in the general lower-bound assumptions.

`sections/main/structure-agnostic-general.tex:191`.
@realizes K^*(the fixed natural number 10) -/
def NondegeneracyIndex : ℕ := 10

-- @node: def:main-assumptions-section-context
/-- [The descriptive context string](goal) summarizes the independent training and target samples, fitted nuisance errors, minimax risk, uncertainty classes and lower-bound regularity conditions. It records explanatory text and introduces no proof assumption.

`sections/main/structure-agnostic-general.tex:2–12`. -/
def MainAssumptionsSectionContext : String :=
  "Minimax estimation of a semiparametric functional from independent training " ++
  "and target samples, with independently fitted nuisances controlled by L2 " ++
  "error tolerances. The section specifies the experiment, quantile minimax " ++
  "risk, uncertainty classes of distribution pairs, and the regularity and " ++
  "curvature conditions used by the lower-bound constructions. This text " ++
  "introduces no additional mathematical assumption."

end Papers.GeneralFunctional.Definitions
