module
public import Mathlib.Data.NNReal.Basic

/-! Case 1 radius order at the current sample index. -/
@[expose] public section
set_option autoImplicit false
open scoped NNReal
namespace Papers.GeneralFunctional.SourceLawReadings
/-- For [a regression-radius sequence](hyp:εγ), [an auxiliary-radius sequence](hyp:εα),
and [a sample index](hyp:N), [the radius-order condition](goal) says that the regression radius
is no greater than the auxiliary radius at that index. -/
-- @node: ass:case1-radius-order
def Case1RadiusOrderAtIndex (εγ εα : ℕ → ℝ≥0) (N : ℕ) : Prop :=
  εγ N ≤ εα N
end Papers.GeneralFunctional.SourceLawReadings
