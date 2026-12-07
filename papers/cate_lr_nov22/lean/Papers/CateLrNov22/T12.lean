module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Linear
public import Papers.CateLrNov22.Helpers.LinearProduct

/-! Current paper statements over the preserved Prior development. -/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open scoped ENNReal BigOperators Topology
noncomputable section

/-- For [a covariate probability law](hyp:PX), [a feature map](hyp:eta), [a norm exponent r](hyp:r), [an overlap margin c](hyp:c), [lower and upper comparison constants a and b](hyp:a,b), [a common radius cutoff](hyp:eps0), and [square-integrable feature coordinates with a positive-definite second-moment matrix](hyp:hlinear), the [product comparison property](goal) requires, for every pair of nonnegative regression and propensity radii up to the cutoff, [the interior BLP product modulus to be at least a times the product of the radii](step:1) [and at most b times that product](step:2). -/
def productComparisonAt {X : Type*} [MeasurableSpace X] (PX : Measure X) {k : ℕ}
    (eta : X → Euclid k) (r : ℝ≥0∞) (c a b eps0 : ℝ)
    [IsProbabilityMeasure PX] (hlinear : linearClass PX eta) : Prop :=
  ∀ eg em : ℝ, 0 ≤ eg → eg ≤ eps0 → 0 ≤ em → em ≤ eps0 →
    ENNReal.ofReal (a*eg*em) ≤ blpProductInterior PX eta r eg em c hlinear ∧
    blpProductInterior PX eta r eg em c hlinear ≤ ENNReal.ofReal (b*eg*em)

-- PRIOR: Papers.CateLrNov22.Prior.blp_product_holder, Papers.CateLrNov22.Prior.blp_nuisance_lower
-- @node: thm:lr-blp-product
/-- [There is a radius cutoff, positive for every overlap margin strictly between zero and one quarter, such that the interior BLP product modulus is bounded above and below by positive multiples of the product of the nuisance radii: for each r greater than two the comparison constants are uniform over covariate laws and positive feature dimensions satisfying measurability, positive-definite second moments, and the given sub-Gaussian bound; at r equal to two the same conclusion holds for essentially bounded whitened features with fixed finite BLP leverage, with constants allowed to depend on that leverage](goal). -/
theorem Results.lrBlpProduct (K2 : ℝ) :
    ∃ eps0 : ℝ → ℝ, (∀ c : ℝ, 0 < c → c < 1/4 → 0 < eps0 c) ∧
    (∀ r : ℝ≥0∞, 2 < r → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ (c : ℝ), 0 < c → c < 1/4 →
      ∀ (X : Type) [MeasurableSpace X] (PX : Measure X) [IsProbabilityMeasure PX]
        (k : ℕ) (eta : X → Euclid k), Measurable eta → ∀ hlinear : linearClass PX eta,
        Assumptions.etaTails PX eta K2 → Assumptions.bkOwner1 k →
        Assumptions.blpProductRegimes PX eta r → productComparisonAt PX eta r c a b (eps0 c) hlinear) ∧
    (∀ Lambda : ℝ, 0 ≤ Lambda → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ (c : ℝ), 0 < c → c < 1/4 →
      ∀ (X : Type) [MeasurableSpace X] (PX : Measure X) [IsProbabilityMeasure PX]
        (k : ℕ) (eta : X → Euclid k), Measurable eta → ∀ hlinear : linearClass PX eta,
        Assumptions.etaTails PX eta K2 → Assumptions.bkOwner1 k →
        Assumptions.blpProductRegimes PX eta 2 →
        (blpLeverage PX eta 0).1 = ENNReal.ofReal Lambda →
        productComparisonAt PX eta 2 c a b (eps0 c) hlinear) := by
  obtain ⟨M, hM, htrunc⟩ := blp_truncated_direction K2
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let a := 1/(8*M)
  have ha : 0 < a := by dsimp [a]; positivity
  have hlower {X : Type} [MeasurableSpace X] (PX : Measure X) [IsProbabilityMeasure PX]
      {k : ℕ} (eta : X → Euclid k) (heta : Measurable eta)
      (hlinear : linearClass PX eta) (htail : Assumptions.etaTails PX eta K2)
      (hk : Assumptions.bkOwner1 k) (r : ℝ≥0∞) (eg em c : ℝ)
      (heg : 0 ≤ eg) (hem : 0 ≤ em) (hegcap : eg ≤ c/4) (hemcap : em ≤ c/4) :
      ENNReal.ofReal (a*eg*em) ≤ blpProductInterior PX eta r eg em c hlinear := by
    let u : Euclid k := EuclideanSpace.single ⟨0, hk⟩ 1
    have hu : ‖u‖ = 1 := by simp [u, PiLp.norm_single]
    obtain ⟨psi, hpsi, hbound, _, hcorr⟩ := htrunc PX eta heta hlinear htail u hu
    exact blpProductInterior_lower_truncated PX eta heta hlinear M hMpos psi hpsi hbound
      u hu hcorr r eg em c heg hem hegcap hemcap
  refine ⟨fun c => c/4, ?_, ?_, ?_⟩
  · intro c hc _
    positivity
  · intro r hr
    obtain ⟨b, hb, hupper⟩ := blpProductInterior_upper_gt_two K2 r hr
    refine ⟨a, b, ha, hb, ?_⟩
    intro c hc hc1 X _ PX _ k eta heta hlinear htail hk hreg
    intro eg em heg hegcap hem hemcap
    exact ⟨hlower PX eta heta hlinear htail hk r eg em c heg hem hegcap hemcap,
      hupper PX eta heta hlinear htail eg em c heg hem⟩
  · intro Lambda hLambda
    refine ⟨a, 1+Lambda, ha, by positivity, ?_⟩
    intro c hc hc1 X _ PX _ k eta heta hlinear htail hk hreg hleverage
    intro eg em heg hegcap hem hemcap
    exact ⟨hlower PX eta heta hlinear htail hk 2 eg em c heg hem hegcap hemcap,
      blpProductInterior_upper_two PX eta hlinear Lambda hLambda hleverage eg em c heg hem⟩

end
end Papers.CateLrNov22
