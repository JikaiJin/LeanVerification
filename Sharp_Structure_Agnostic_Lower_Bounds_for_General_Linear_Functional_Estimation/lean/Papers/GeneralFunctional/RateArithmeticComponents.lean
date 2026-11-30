module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith

/-!
# Arithmetic at the testing-to-quantile step

These exact inequalities justify the strict probability slack used to pass
from the Hellinger testing bound to the paper's quantile risk.
-/

public section

namespace Papers.GeneralFunctional.RateArithmeticComponents

/-- [The displayed square-root expression strictly exceeds one minus the real parameter ξ](goal). Use [a real parameter](hyp:ξ) with [value strictly above one half](hyp:hξ). The square-root budget is exactly the one shown in the conclusion. -/
theorem testing_slack_strict (ξ : ℝ) (hξ : 1 / 2 < ξ) :
    1 - ξ < (1 - Real.sqrt
      (((2 * ξ - 1) ^ 2 / 4) * (1 - ((2 * ξ - 1) ^ 2 / 4) / 4))) / 2 := by
  have ht : 0 < 2 * ξ - 1 := by linarith
  have ht2 : 0 < (2 * ξ - 1) ^ 2 := sq_pos_of_pos ht
  have hrad : ((2 * ξ - 1) ^ 2 / 4) * (1 - ((2 * ξ - 1) ^ 2 / 4) / 4) <
      (2 * ξ - 1) ^ 2 := by
    nlinarith [sq_nonneg ((2 * ξ - 1) ^ 2 / 4)]
  have hsqrt := (Real.sqrt_lt' ht).mpr hrad
  linarith

/-- [The budget (2*ξ-1)^2/4 is positive and strictly below one quarter](goal) for [a quantile level](hyp:ξ) [strictly between one half and one](hyp:hξ). -/
theorem testing_budget_range (ξ : ℝ) (hξ : 1 / 2 < ξ ∧ ξ < 1) :
    0 < (2 * ξ - 1) ^ 2 / 4 ∧ (2 * ξ - 1) ^ 2 / 4 < 1 / 4 := by
  have ht : 0 < 2 * ξ - 1 := by linarith [hξ.1]
  have hu : 2 * ξ - 1 < 1 := by linarith [hξ.2]
  have ht2 := sq_pos_of_pos ht
  have hprod := mul_pos ht (sub_pos.mpr hu)
  constructor <;> nlinarith

end Papers.GeneralFunctional.RateArithmeticComponents
