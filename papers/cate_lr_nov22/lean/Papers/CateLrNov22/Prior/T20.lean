module
public import Papers.CateLrNov22.Prior.Helpers.GaussianInterpolation

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators Topology
noncomputable section
variable (d : ℕ) (hd : 1 ≤ d) (sigma : ℝ) (hsigma : 0 < sigma)
include hd hsigma

/-- In positive dimension, with positive Gaussian bandwidth,
[there is a positive constant C such that every nonzero Gaussian RKHS function of
norm at most a positive R has essential supremum under uniform cube measure at
most C times its L2 norm times the d-th power of the Gaussian logarithmic scale
evaluated at R divided by that L2 norm](goal). -/
theorem gauss_interpolation : assumption_pin_14 d sigma := by
  obtain ⟨C, hC, hpoint⟩ := gaussian_interpolation_pointwise d sigma hsigma
  refine ⟨C, hC, ?_⟩
  intro R hR f hf hfR
  unfold normBound
  rw [eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_bound
  apply Filter.Eventually.of_forall
  intro x
  have h := hpoint R f hfR hf x
  rw [gaussian_kernelL2_norm d sigma hsigma] at h
  simpa only [Real.norm_eq_abs, Real.rpow_natCast, RKHS.coeCLM_apply] using h

end
end Papers.CateLrNov22.Prior
