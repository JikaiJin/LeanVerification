module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Gaussian.Definitions
public import Papers.CateLrNov22.Prior.Helpers.GaussianFeatures
public import Papers.CateLrNov22.Prior.Helpers.LegendreBounds.WeightedPolynomial

/-! Current paper statements over the preserved Prior development. -/

public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open scoped ENNReal BigOperators Topology
noncomputable section

variable (d : ℕ) (hd : 1 ≤ d) (sigma : ℝ) (hsigma : 0 < sigma)

include hd hsigma

-- PRIOR: Papers.CateLrNov22.Prior.weighted_poly
-- @node: lem:weighted-poly
/-- If the dimension is at least one and the bandwidth is positive,
[there is a positive constant C such that every polynomial of degree at most m in
each coordinate, multiplied by the Gaussian weight, has essential supremum at most
$C(m+1)^d$ times its population L² norm under the uniform cube measure](goal). -/
lemma Results.weightedPoly  :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∀ P : MvPolynomial (Fin d) ℝ, -- @realizes P(real multivariate polynomial on the cube)
      Assumptions.weightedPolyDegree d P m →
      normBound (cubeMeasure d) ⊤ (fun x => gaussianWeight d sigma x * MvPolynomial.eval (fun j => (x j : ℝ)) P)
        (C*(m+1)^d*populationNorm (cubeMeasure d) 2
          (fun x => gaussianWeight d sigma x * MvPolynomial.eval (fun j => (x j : ℝ)) P)) := by
  obtain ⟨C, hC, hbound⟩ := Prior.LegendreBounds.WeightedPolynomial.weighted_poly d sigma hsigma
  refine ⟨C, hC, fun m P hdeg => ?_⟩
  have hweight : gaussianWeight d sigma =
      Prior.LegendreBounds.WeightedPolynomial.weight d sigma := by
    funext x
    unfold gaussianWeight Prior.gaussianWeight Prior.LegendreBounds.WeightedPolynomial.weight
    congr 1
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hmem := Prior.LegendreBounds.WeightedPolynomial.continuous_cube_memLp d _
    (Prior.LegendreBounds.WeightedPolynomial.continuous_weightedEval d sigma P) 2
  change MemLp (fun x : Cube d => Prior.LegendreBounds.WeightedPolynomial.weight d sigma x *
    MvPolynomial.eval (fun j => (x j : ℝ)) P) 2 (cubeMeasure d) at hmem
  change eLpNorm _ ⊤ (cubeMeasure d) ≤ _
  unfold populationNorm
  rw [hweight, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
  exact hbound m P hdeg

end
end Papers.CateLrNov22
