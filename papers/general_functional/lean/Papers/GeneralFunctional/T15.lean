module

public import Papers.GeneralFunctional.Helpers.ConcreteModels
public import Papers.GeneralFunctional.T24
public import Papers.GeneralFunctional.EqdVerificationComponents

/-!
# Conditional quantile derivative on the full weak uncertainty class
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional


/-- Assume [`K` is at least two](hyp:hK); [`phat` represents the density of `Phat` relative to `((μX.prod intervalReference).prod intervalReference)`](hyp:hp); [`q` is positive and `q` is strictly less than `1`](hyp:hq); [`w` has C1 treatment sections bounded by `W` with derivative bounded by `CW`, with nonnegative weight bound and positive derivative bound](hyp:hw); [`w` is jointly measurable on the covariate space times the closed unit interval](hyp:hwmeas); [`w` vanishes at both treatment endpoints for every covariate](hyp:hboundary); [`phat` has two genuine treatment derivatives and one genuine outcome derivative within the closed unit intervals](hyp:hc); [the positive constants `l u` bound `phat` almost everywhere under the product reference based on `μX`](hyp:hb); [the positive budgets `CX CY₁ CY₂` bound the treatment, first outcome, and second outcome derivatives of `phat` almost everywhere under the reference based on `μX`](hyp:hd); [`phat` has the specified mixed treatment orders zero to one and outcome orders zero to three, with continuous uniformly bounded mixed sections and the required genuine within derivatives](hyp:hmixed); [`eLpNorm (fun o => derivWithin (fun t => phat ((o.1.1, t), o.2)) (Set.Icc 0 1) o.1.2) ⊤ ((μX.prod intervalReference).prod intervalReference)` is strictly less than `ENNReal.ofReal CX` and `eLpNorm (fun o => derivWithin (fun y => phat (o.1, y)) (Set.Icc 0 1) o.2) ⊤ ((μX.prod intervalReference).prod intervalReference)` is strictly less than `ENNReal.ofReal CY₁` and `eLpNorm (fun o => derivWithin (fun y => derivWithin (fun v => phat (o.1, v)) (Set.Icc 0 1) y) (Set.Icc 0 1) o.2) ⊤ ((μX.prod intervalReference).prod intervalReference)` is strictly less than `ENNReal.ofReal CY₂`](hyp:hslack); [`μX` is a probability reference admitting the specified ten-dimensional nondegenerate slicing object](hyp:hnondeg); [the raw EQD auxiliary is nonzero on a set of positive covariate-dose reference measure (`Assumptions.EqdAlphaNonzero μX phat q w`)](hyp:hnonzero); [the product of the EQD auxiliary and normalized outcome density slope at its quantile is nonzero on a set of positive covariate-dose reference measure (`Assumptions.EqdCurvatureMass μX phat q w`)](hyp:hcurvature); [`ξ` lies strictly between one half and one](hyp:hξ); [`cmin` is positive](hyp:hfloor). Then [Classical path conclusions are on the declared smooth slice model only; the lower rate retains every law in the full weak-derivative uncertainty set](goal). -/
theorem Eqd {X : Type*} [MeasurableSpace X]
    (K : ℕ) (hK : Assumptions.EqdDimensionSlicing K)
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × ℝ)) (phat : (X × ℝ) × ℝ → ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) Phat phat)
    (w : X × ℝ → ℝ) (W CW l u CX CY₁ CY₂ q ξ cmin : ℝ)
    (hq : 0 < q ∧ q < 1)
    (hw : Assumptions.EqdWeightSmoothBounded w W CW)
    (hwmeas : Assumptions.EqdWeightJointMeasurable w)
    (hboundary : Assumptions.EqdWeightBoundary w)
    (hc : Assumptions.EqdDensityDifferentiability phat)
    (hb : Assumptions.EqdDensityBounds μX phat l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX phat CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives phat)
    (hslack : eLpNorm (fun o => derivWithin (fun t => phat ((o.1.1, t), o.2))
      (Set.Icc 0 1) o.1.2) ⊤ ((μX.prod intervalReference).prod intervalReference) <
        ENNReal.ofReal CX ∧
      eLpNorm (fun o => derivWithin (fun y => phat (o.1, y)) (Set.Icc 0 1) o.2)
        ⊤ ((μX.prod intervalReference).prod intervalReference) < ENNReal.ofReal CY₁ ∧
      eLpNorm (fun o => derivWithin (fun y => derivWithin (fun v => phat (o.1, v))
        (Set.Icc 0 1) y) (Set.Icc 0 1) o.2)
        ⊤ ((μX.prod intervalReference).prod intervalReference) < ENNReal.ofReal CY₂)
    (hnondeg : Assumptions.EqdSlicingNondegeneracy μX)
    (hnonzero : Assumptions.EqdAlphaNonzero μX phat q w)
    (hcurvature : Assumptions.EqdCurvatureMass μX phat q w)
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hfloor : 0 < cmin) :
    let pa := eqdAnchorDensity μX Phat l u CX CY₁ CY₂
    ∃ r : ℝ, 0 < r ∧ r ≤ l / 2 ∧
    let p := anchoredApplicationDensity ((μX.prod intervalReference).prod intervalReference)
      (EqdSmoothDomain l u CX CY₁ CY₂) Phat pa
    let qdens := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let smooth := applicationLawClass ((μX.prod intervalReference).prod intervalReference)
      (EqdSmoothDomain l u CX CY₁ CY₂) pa r (l / 2) (2 * u)
    let model := noShiftLocalModel smooth
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.EqdTarget μX P q w
    ApplicationFramework μX intervalReference intervalReference (eqdSliceClass l u CX CY₁ CY₂)
      model Phat (trainingMarginal Phat) p qdens
      (fun x h => eqdGammaSlice x h q) (eqdAlphaSlice q w) (eqdLinearMap w)
      (fun o a => (if o.2 < a then 1 else 0) - q) χ true ∧
    (∀ P ∈ smooth, P ∈ applicationLawClass ((μX.prod intervalReference).prod intervalReference)
      (EqdWeakDomain μX l u CX CY₁ CY₂) pa r (l / 2) (2 * u)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα → ∃ n₀ : ℕ,
      ∀ n ≥ n₀, 0 < n →
        ENNReal.ofReal (C * ((εγ n : ℝ) ^ 2 + (εγ n : ℝ) * (εα n : ℝ) + (Real.sqrt n)⁻¹)) ≤
          csRiskAt χ ξ ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ n
            (noShiftLocalModel (eqdUncertaintyClass μX Phat pa q w r l u CX CY₁ CY₂
              (εγ n) (εα n)))  := by
  exact AEGeneration.EqdFullResultDraft.Eqd_approved
    K hK μX Phat phat hp w W CW l u CX CY₁ CY₂ q ξ cmin
    hq hw hwmeas hboundary hc hb hd hmixed hslack hnondeg hnonzero hcurvature hξ hfloor

end Papers.GeneralFunctional
