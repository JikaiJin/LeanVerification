module
public import Papers.CateLrNov22.Prior.Helpers.GaussianSpectralCounting
public import Papers.CateLrNov22.Prior.Helpers.GaussianFiniteFeatures
public import Papers.CateLrNov22.Prior.Helpers.GaussianSpectralLower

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
if [Gaussian feature truncations converge in RKHS norm](hyp:hconv), then
[every ordered Mercer system of the Gaussian RKHS under uniform cube measure has
eigenvalues bounded above and below by positive constant multiples of exponentials
of negative positive-constant multiples of (j + 1) to the power 1/d times
log(e + j + 1), uniformly over nonnegative eigenvalue indices j](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
theorem gauss_spectrum (hconv : assumption_pin_22 d sigma)
    : ∀ eigen : {data : (ℕ → ℝ) × (ℕ → GaussianH d sigma) // orderedMercer (cubeMeasure d) data},
    let data := mercer_system (cubeMeasure d) eigen
    assumption_pin_13 d data.1 := by
  obtain ⟨C2, c2, hC2, hc2, hupper⟩ := gaussian_mercer_upper d (by omega) sigma hsigma
  obtain ⟨c1, C1, hc1, hC1, hlower⟩ := gaussian_mercer_lower d (by omega) sigma hsigma
  intro eigen
  change assumption_pin_13 d eigen.1.1
  refine ⟨c1, C1, C2, c2, hc1, hC1, hC2, hc2, ?_⟩
  intro j
  constructor
  · simpa only [Nat.cast_add, Nat.cast_one] using hlower eigen j
  · exact hupper eigen j

end
end Papers.CateLrNov22.Prior
