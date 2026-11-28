module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Linear
public import Papers.CateLrNov22.Helpers.Testing
public import Papers.CateLrNov22.Prior.Helpers.Features
public import Papers.CateLrNov22.Prior.Helpers.BLPProductBounds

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

-- PRIOR: Papers.CateLrNov22.Prior.blp_nuisance_lower
-- @node: prop:lr-blp-nuisance-lb
/-- For [a population norm exponent](hyp:r), suppose [the covariate dimension is positive](hyp:hd), [the feature map is measurable](hyp:heta), [its coordinates have finite second moments with a positive-definite second-moment matrix](hyp:hclass), [the feature coordinates are square-integrable and the design is uniform on the cube](hyp:hmom), [the exponent is at least two](hyp:hr), [the overlap margin is positive](hyp:hc) [and below one quarter](hyp:hc1), [the failure probability is positive](hyp:hg) [and below one half](hyp:hg1), [the regression radius is nonnegative](hyp:heg), [the propensity radius is nonnegative](hyp:hem), and [the sample size is positive](hyp:hn). Then [the constant-reference local BLP minimax risk is at least one quarter of the BLP product modulus with half the propensity and regression radii and caps equal to one quarter and one eighth of the overlap margin](goal). -/
theorem Results.lrBlpNuisanceLb {d k : ℕ} (hd : 1 ≤ d)
    (eta : Cube d → Euclid k) (heta : Measurable eta)
    (hclass : linearClass (cubeMeasure d) eta)
    (hmom : Assumptions.lrBlpLowerDesign (cubeMeasure d) eta)
    (r : ℝ≥0∞) (hr : 2 ≤ r) (c gamma eg em : ℝ)
    (hc : 0 < c) (hc1 : c < 1 / 4) (hg : 0 < gamma) (hg1 : gamma < 1 / 2)
    (heg : 0 ≤ eg) (hem : 0 ≤ em) (n : ℕ) (hn : 1 ≤ n) :
    (1/4 : ℝ≥0∞) * blp_product (cubeMeasure d) eta r (em/2) (eg/2) (c/4) (c/8) ≤
      localMinimaxRisk n gamma r c eg em (constantPair (Cube d))
        (featureProjection (cubeMeasure d) eta) := by
  exact Prior.blp_nuisance_lower hd eta heta hclass.moments.2 hmom r hr c gamma eg em
    hc hc1 hg hg1 heg hem n hn

end
end Papers.CateLrNov22
