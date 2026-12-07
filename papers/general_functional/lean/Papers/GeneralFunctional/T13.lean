module

public import Papers.GeneralFunctional.DsRateTransportComponents

/-!
# Distribution shift with a genuinely nonlocal linear map
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional


-- @node: thm:ds
/-- Assume [`phat` represents the density of `Phat` relative to `(μX.prod (Measure.count : Measure
Bool))`](hyp:hp); [`f₁` represents the density of `F₁` relative to `μX`](hyp:hf₁); [`f₂`
represents the density of `F₂` relative to `μX`](hyp:hf₂); [`l` is positive and `l` is at most `u`
and for almost every `o ∂μX.prod (Measure.count : Measure Bool)`, `l` is at most `phat o` and
`phat o` is at most `u`](hyp:hb); [`f₁ f₂` have absolute values bounded by the positive constant
`CF`](hyp:hknown); [`F₁` and `F₂` are distinct probability laws](hyp:hdistinct); [`μX` admits the
specified ten-dimensional nondegenerate slicing object](hyp:hnondeg); [`ξ` lies strictly between
one half and one](hyp:hξ); [`cmin` is positive](hyp:hfloor). Then [There is a positive local
radius at most l/4 such that the original lifted covariate-shift model satisfies the application
framework and the original flat model satisfies the concrete nonquadratic minimax lower rate for
the actual density-shift target with its original selected nuisances](goal). -/
theorem Ds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure (X × Bool)) (phat : X × Bool → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) Phat phat)
    -- @realizes F_1(first known covariate probability law)
    -- @realizes F_2(second known covariate probability law)
    -- @realizes f_1(specified density of first known law)
    -- @realizes f_2(specified density of second known law)
    (F₁ F₂ : ProbabilityMeasure X) (f₁ f₂ : X → ℝ)
    (hf₁ : RepresentsDensity μX F₁ f₁) (hf₂ : RepresentsDensity μX F₂ f₂)
    (l u CF ξ cmin : ℝ)
    (hb : 0 < l ∧ l ≤ u ∧ ∀ᵐ o ∂μX.prod (Measure.count : Measure Bool), l ≤ phat o ∧ phat o ≤ u)
    (hknown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF)
    (hdistinct : Assumptions.DsDistributionsDistinct F₁ F₂)
    (hnondeg : Assumptions.DsSlicingNondegeneracy μX)
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hfloor : 0 < cmin) :
    ∃ r : ℝ, 0 < r ∧ r ≤ l / 4 ∧
    let μ := μX.prod (Measure.count : Measure Bool)
    let p := anchoredApplicationDensity μ (fun _ => True) Phat phat
    let laws := applicationLawClass μ (fun _ => True) phat r (l / 2) (2 * u)
    let model := noShiftLocalModel laws
    let γ := fun P => binaryMean (p P)
    let α := fun P (_Q : ProbabilityMeasure X) x => (f₂ x - f₁ x) / (p P (x, false) + p P (x, true))
    let χ := fun P (_Q : ProbabilityMeasure X) => Definitions.DsTarget μX P F₁ F₂
    let plift := absentPresentation μX (Measure.count : Measure Bool) (fun _ => True) Phat phat
    let qlift := applicationDensity (μX.prod absentReference) (fun _ => True)
    let mlift := absentModel laws trainingMarginal
    let χlift := fun P (_Q : ProbabilityMeasure (X × PUnit)) =>
      Definitions.DsTarget μX (dropAbsentLaw P) F₁ F₂
    ApplicationFramework μX absentReference (Measure.count : Measure Bool)
      {h | ∀ o, l / 2 ≤ h o ∧ h o ≤ 2 * u} mlift
      (liftAbsentLaw Phat) (liftAbsentTarget (trainingMarginal Phat)) plift qlift
      dsGammaSlice (dsAlphaSlice f₁ f₂)
      (fun _ h => ∫ x, h (x, PUnit.unit) * (f₂ x - f₁ x) ∂μX)
      (fun o a => (if o.2 then 1 else 0) - a) χlift false
      (l⁻¹ + 4 * l⁻¹ ^ 2 + 2 * CF * l⁻¹ ^ 2 + 8 * CF * l⁻¹ ^ 3) ∧
    ConcreteLowerRate χ γ α model Phat (trainingMarginal Phat) ξ cmin
      ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false := by
  let r : ℝ := min 1 (l/4)
  have hr : 0 < r := lt_min (by norm_num) (div_pos hb.1 (by norm_num))
  have hu : 0 < u := lt_of_lt_of_le hb.1 hb.2.1
  refine ⟨r,hr,min_le_right _ _,?_,?_⟩
  · exact DsApplicationComponents.concrete_ds_application_framework
      μX Phat phat hp l u CF r hb.1 hu hr hb.2.2
      F₁ F₂ f₁ f₂ hf₁ hf₂ hknown hdistinct hnondeg
      (l⁻¹ + 4*l⁻¹^2 + 2*CF*l⁻¹^2 + 8*CF*l⁻¹^3)
  · exact DsRateTransportComponents.concrete_ds_flat_lower_rate
      μX Phat phat hp l u CF r hb.1 hu hb.2.1 hr hb.2.2
      F₁ F₂ f₁ f₂ hf₁ hf₂ hknown hdistinct hnondeg ξ cmin hξ hfloor

end Papers.GeneralFunctional
