module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Gaussian.Definitions
public import Papers.CateLrNov22.Prior.Helpers.GaussianFeatures
public import Papers.CateLrNov22.Prior.Helpers.GaussianFeatureTail

/-! Current paper statements over the preserved Prior development. -/

public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open StatLean.NonparametricStatistics
open scoped ENNReal BigOperators Topology
noncomputable section

variable (d : ℕ) (hd : 1 ≤ d) (sigma : ℝ) (hsigma : 0 < sigma)

include hd hsigma

-- PRIOR: Papers.CateLrNov22.Prior.gauss_feature_tail
-- @node: lem:gauss-feature-tail
/-- If the dimension is at least one and the bandwidth is positive,
[there are positive constants C and c such that, for every positive R and Gaussian RKHS
function of norm at most R, each rectangular feature truncation is the Gaussian weight
times a polynomial of degree at most m in every coordinate, and its approximation error
has essential supremum at most $CR\exp(-cm\log(e+m))$ under the uniform cube measure](goal). -/
lemma Results.gaussFeatureTail  :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ R : ℝ, 0 < R → ∀ f : GaussianH d sigma,
      Assumptions.gaussFeatureFunction d sigma f R →
      ∀ m : ℕ, (∀ x, RKHS.coeCLM ℝ (featureTruncation d sigma f m) x =
        gaussianWeight d sigma x * MvPolynomial.eval (fun j => (x j : ℝ)) (truncationPolynomial d sigma f m)) ∧
      Assumptions.weightedPolyDegree d (truncationPolynomial d sigma f m) m ∧
      normBound (cubeMeasure d) ⊤ (fun x => RKHS.coeCLM ℝ f x -
        RKHS.coeCLM ℝ (featureTruncation d sigma f m) x)
        (C*R*Real.exp (-c*m*Real.log (Real.exp 1+m))) := by
  obtain ⟨C, hC, hpoint⟩ := Prior.gaussian_truncation_pointwise d sigma hsigma
  refine ⟨C, 1/8, hC, by norm_num, fun R hR f hf m => ?_⟩
  refine ⟨Prior.featureTruncation_polynomial d sigma f m,
    Prior.truncationPolynomial_degree d sigma f m, ?_⟩
  change eLpNorm _ ⊤ (cubeMeasure d) ≤ _
  rw [eLpNorm_exponent_top]
  exact eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall (fun x => by
    simpa only [Real.norm_eq_abs] using hpoint R hR f hf m x))

end
end Papers.CateLrNov22
