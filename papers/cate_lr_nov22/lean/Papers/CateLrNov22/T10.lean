module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Linear
public import Papers.CateLrNov22.Helpers.Testing
public import Papers.CateLrNov22.Helpers.LinearWhitening
public import Papers.CateLrNov22.Prior.Helpers.BLPTanhLower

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

-- PRIOR: Papers.CateLrNov22.Prior.blp_sampling_lower
-- @node: prop:lr-blp-sampling-lb
/-- For [a population norm exponent](hyp:r), suppose [the exponent is at least two](hyp:hr), [the overlap margin is positive](hyp:hc) [and below one quarter](hyp:hc1), and [the failure probability is positive](hyp:hg) [and below one half](hyp:hg1). Then [positive constants exist uniformly over covariate and feature dimensions such that, for measurable features with positive-definite second moments, the sub-Gaussian and essential-supremum feature bounds, and the specified finite moment constants, the constant-reference local BLP minimax risk is at least a constant times the smaller of the regression radius and the square root of feature dimension over sample size, whenever the covariate dimension and sample size are positive, the sample size exceeds the constant multiplier times feature dimension, the regression radius is positive and sufficiently small, and the propensity radius is nonnegative](goal). -/
theorem Results.lrBlpSamplingLb (K2 : ℝ) (r : ℝ≥0∞) (hr : 2 ≤ r) (c gamma Kbar : ℝ)
    (hc : 0 < c) (hc1 : c < 1/4) (hg : 0 < gamma) (hg1 : gamma < 1/2) :
    ∃ cg eps0 n0 : ℝ, 0 < cg ∧ 0 < eps0 ∧ 0 < n0 ∧ -- @realizes c_\gamma(positive sampling lower-bound constant chosen before feature dimension sample size and radii)
    ∀ (d k : ℕ), 1 ≤ d → ∀ eta : Cube d → Euclid k, Measurable eta →
      ∀ hlinear : linearClass (cubeMeasure d) eta, Assumptions.etaTails (cubeMeasure d) eta K2 →
      Assumptions.blpInfinityFeature (cubeMeasure d) eta r Kbar →
    ∀ K4 Kr : ℝ≥0∞, Assumptions.bkOwner2 (cubeMeasure d) eta r hlinear hr K4 Kr →
    ∀ n : ℕ, 1 ≤ n → n0*k ≤ n → ∀ eg em : ℝ,
      0 < eg → eg ≤ eps0 → 0 ≤ em →
      ENNReal.ofReal (cg*min eg (Real.sqrt (k/(n : ℝ)))) ≤
        localMinimaxRisk n gamma r c eg em (Prior.constantPair (Cube d))
          (Prior.featureProjection (cubeMeasure d) eta) := by
  obtain ⟨cg, eps0, n0, hcg, heps0, hn0, hbound⟩ :=
    Prior.blp_sampling_lower K2 r hr c gamma Kbar hc hc1 hg hg1
  refine ⟨cg, eps0, n0, hcg, heps0, hn0, ?_⟩
  intro d k hd eta heta hlinear htail hinfty K4 Kr hconstants
  exact hbound d k hd eta heta hlinear.moments.2
    ⟨rfl, linearClass_whitened_isotropy (cubeMeasure d) eta hlinear, htail, hinfty.2⟩

end
end Papers.CateLrNov22
