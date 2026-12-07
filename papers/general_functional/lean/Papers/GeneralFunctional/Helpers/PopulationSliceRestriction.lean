module
public import Papers.GeneralFunctional.AlignmentV2NaturalOverviewComponents
public import Papers.GeneralFunctional.Helpers.PopulationRegularityRestriction
public import Papers.GeneralFunctional.Helpers.PopulationLawTube

/-! The original regularity on a full model restricts to an internal submodel. -/
@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.PopulationModelRestriction
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (small full : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞) (r ct : ℝ)


/-- For [a target functional](hyp:χ) and [a slice integrand](hyp:Φ), if
[the smaller model is contained in the full model](hyp:hSubset) and
[the target equals the slice integral on the full model](hyp:h),
[the same slice integral represents the target on the smaller model](goal). -/
lemma targetSlice_restrict
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
    (hSubset : small ⊆ full)
    (h : RieszExtensionTargetBackend.TargetSliceIntegralForχ μ₁ μ₂ μW M full χ Φ) :
    RieszExtensionTargetBackend.TargetSliceIntegralForχ μ₁ μ₂ μW M small χ Φ := by
  intro P Q p q hAD
  exact h P Q p q ⟨hSubset hAD.1, hAD.2⟩

/-- For [a slice integrand](hyp:Φ), if [the smaller model is contained in the full model](hyp:hSubset)
and [differentiation under the slice integral is justified on the full model by integrable envelopes](hyp:h),
[it is also justified on the smaller model with the same anchors, direction gauges and regularity radius](goal). -/
lemma sliceDominated_restrict
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
    (hSubset : small ⊆ full)
    (h : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M full phat qhat normG normK r Φ) :
    Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M small phat qhat normG normK r Φ := by
  intro P Q p q hBase d e hd he hRect
  obtain ⟨a, b, ha, hb, hPresented, B₀, B₁, B₂, hB₀, hB₁, hB₂, hMeas, hDeriv⟩ :=
    h P Q p q (regularBase_mono_model μ₁ μ₂ μW M small full phat qhat r hSubset _ _ _ _ hBase)
      d e
      (localDirection_mono_model μ₁ μ₂ μW M small full phat qhat normG normK r hSubset _ _ _ _ d hd)
      (localDirection_mono_model μ₁ μ₂ μW M small full phat qhat normG normK r hSubset _ _ _ _ e he)
      (regularRectangle_mono_model μ₁ μ₂ μW M small full phat qhat r hSubset _ _ _ _ d e hRect)
  obtain ⟨c, f, hc, hf, hSmall, hDistance⟩ := hRect
  refine ⟨min a c, min b f, lt_min ha hc, lt_min hb hf, ?_,
    B₀, B₁, B₂, hB₀, hB₁, hB₂, ?_, ?_⟩
  · intro s t hs ht
    exact hSmall s t (hs.trans (min_le_right _ _)) (ht.trans (min_le_right _ _))
  · intro s t hs ht
    exact hMeas s t (hs.trans (min_le_left _ _)) (ht.trans (min_le_left _ _))
  · filter_upwards [hDeriv] with z hz
    intro s t hs ht
    exact hz s t (hs.trans (min_le_left _ _)) (ht.trans (min_le_left _ _))
end Papers.GeneralFunctional.PopulationModelRestriction
