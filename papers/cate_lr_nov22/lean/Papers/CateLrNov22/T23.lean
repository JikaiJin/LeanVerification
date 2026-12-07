module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Gaussian.Definitions
public import Papers.CateLrNov22.Helpers.Rates
public import Papers.CateLrNov22.Prior.T20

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

-- PRIOR: Papers.CateLrNov22.Prior.gauss_interpolation
-- @node: prop:gauss-interpolation
/-- In [positive dimension](hyp:hd), with [positive Gaussian bandwidth](hyp:hs), [a positive constant bounds the essential supremum of every nonzero Gaussian RKHS function of norm at most any positive radius R by its population L² norm times that constant times the d-th power of the Gaussian scale evaluated at the ratio of R to its L² norm](goal). -/
theorem Results.gaussInterpolation (d : ℕ) (hd : 1 ≤ d) (sigma : ℝ) (hs : 0 < sigma) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ f : Prior.GaussianH d sigma,
      Assumptions.gaussInterpolationFunction d sigma R f →
      Prior.normBound (cubeMeasure d) ⊤ (fun x => f x)
        (C*Prior.kernelNorm (cubeMeasure d) 2 f*gaussScale (R/Prior.kernelNorm (cubeMeasure d) 2 f)^d) := by
  obtain ⟨C, hC, hinterp⟩ := Prior.gauss_interpolation d hd sigma hs
  refine ⟨C, hC, ?_⟩
  intro R hR f hf
  simpa only [gaussScale, Real.rpow_natCast, RKHS.coeCLM_apply] using
    hinterp R hR f hf.2 hf.1

end
end Papers.CateLrNov22
