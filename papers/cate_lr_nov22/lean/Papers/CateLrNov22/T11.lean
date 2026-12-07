module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Linear
public import Papers.CateLrNov22.Prior.Helpers.BLPProductBounds
public import Papers.CateLrNov22.Prior.Helpers.Features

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

-- PRIOR: Papers.CateLrNov22.Prior.blp_product_holder
-- @node: prop:lr-blp-comparison
/-- For [a population norm exponent](hyp:r), suppose [the feature map is measurable](hyp:heta), [its coordinates have finite second moments and a positive-definite second-moment matrix](hyp:hclass), [the exponent exceeds two](hyp:hr), [the propensity radius is nonnegative](hyp:hem), [the regression radius is nonnegative](hyp:heg), [the propensity cap is positive](hyp:hMm), and [the regression cap is positive](hyp:hMg). Then [the BLP product modulus is at most the product of the two radii times the supremum over unit directions of the population norm of the whitened feature projection, with norm exponent equal to the original exponent divided by that exponent minus two, or one when the original exponent is infinite](goal). -/
theorem Results.lrBlpComparison {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] {k : ℕ}
    (eta : X → Euclid k) (heta : Measurable eta)
    (hclass : linearClass PX eta)
    (r : ℝ≥0∞) (hr : 2 < r) (eg em Mm Mg : ℝ) (hem : 0 ≤ em) (heg : 0 ≤ eg) (hMm : 0 < Mm) (hMg : 0 < Mg) :
    blp_product PX eta r em eg Mm Mg ≤ ENNReal.ofReal (eg*em) *
      ⨆ a : {a : Euclid k // ‖a‖ = 1},
        eLpNorm (fun x => inner ℝ a.1 (whitenedFeature PX eta x))
          (if r = ⊤ then 1 else r/(r-2)) PX := by
  simpa only [whitenedFeature] using
    (Prior.blp_product_holder PX eta heta hclass.moments.2 r hr eg em Mm Mg hem)

end
end Papers.CateLrNov22
