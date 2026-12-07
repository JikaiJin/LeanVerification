module
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import Papers.CateLrNov22.Prior.Helpers.GaussianFeatures
public import Papers.CateLrNov22.Prior.Helpers.LegendreBounds.WeightedPolynomial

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
[there is a positive constant C such that every polynomial of degree at most m in
each coordinate, multiplied by the Gaussian weight, has essential supremum at most
C times (m + 1) to the dimension times its L2 norm under the uniform cube measure](goal). -/
lemma weighted_poly (hconv : assumption_pin_22 d sigma) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∀ P : MvPolynomial (Fin d) ℝ,
      assumption_weighted_poly_degree d P m →
      normBound (cubeMeasure d) ⊤ (fun x => gaussianWeight d sigma x * MvPolynomial.eval (fun j => (x j : ℝ)) P)
        (C*(m+1)^d*populationNorm (cubeMeasure d) 2
          (fun x => gaussianWeight d sigma x * MvPolynomial.eval (fun j => (x j : ℝ)) P))  := by
  refine ⟨Real.exp ((d : ℝ) / (2 * sigma ^ 2)), Real.exp_pos _, ?_⟩
  intro m P hdeg
  have hweight : gaussianWeight d sigma =
      LegendreBounds.WeightedPolynomial.weight d sigma := by
    funext x
    unfold gaussianWeight LegendreBounds.WeightedPolynomial.weight
    congr 1
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hmem := LegendreBounds.WeightedPolynomial.continuous_cube_memLp d _
    (LegendreBounds.WeightedPolynomial.continuous_weightedEval d sigma P) 2
  unfold normBound populationNorm
  simp only [hweight]
  change eLpNorm (LegendreBounds.WeightedPolynomial.weightedEval d sigma P) ⊤
      (cubeMeasure d) ≤ ENNReal.ofReal
      (Real.exp ((d : ℝ) / (2 * sigma ^ 2)) * ((m : ℝ) + 1) ^ d *
        (eLpNorm (LegendreBounds.WeightedPolynomial.weightedEval d sigma P) 2
          (cubeMeasure d)).toReal)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
  exact LegendreBounds.WeightedPolynomial.weighted_poly_eLpNorm d m sigma hsigma P hdeg

end
end Papers.CateLrNov22.Prior
