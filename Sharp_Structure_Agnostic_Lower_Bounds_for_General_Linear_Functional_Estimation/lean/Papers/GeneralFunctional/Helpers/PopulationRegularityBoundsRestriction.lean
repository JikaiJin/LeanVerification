module
public import Papers.GeneralFunctional.Helpers.PopulationRegularityRestriction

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


/-- [Full-model nuisance derivative bounds](hyp:h) retain [the same constants on the submodel](goal)
under [inclusion of the smaller model in the larger model](hyp:hSubset), for the same nuisance maps and anchor training law. -/
lemma nuisanceBounds_restrict
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (L₁ L₂ : ℝ) (hSubset : small ⊆ full)
    (h : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M full Phat phat qhat normG normK r valueγ valueα L₁ L₂) :
    Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M small Phat phat qhat normG normK r valueγ valueα L₁ L₂ := by
  intro P Q p q hBase
  have hF := h P Q p q (regularBase_mono_model μ₁ μ₂ μW M small full phat qhat r hSubset _ _ _ _ hBase)
  constructor
  · intro d hd
    exact hF.1 d (localDirection_mono_model μ₁ μ₂ μW M small full phat qhat normG normK r hSubset _ _ _ _ d hd)
  · intro d e hd he hR
    exact hF.2 d e
      (localDirection_mono_model μ₁ μ₂ μW M small full phat qhat normG normK r hSubset _ _ _ _ d hd)
      (localDirection_mono_model μ₁ μ₂ μW M small full phat qhat normG normK r hSubset _ _ _ _ e he)
      (regularRectangle_mono_model μ₁ μ₂ μW M small full phat qhat r hSubset _ _ _ _ d e hR)

/-- [Full-model nuisance Taylor bounds](hyp:h) retain [the same path cap and remainder constant on the submodel](goal)
under [inclusion of the smaller model in the larger model](hyp:hSubset), for the same nuisance maps and anchor training law. -/
lemma nuisanceTaylor_restrict
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (L₂ : ℝ) (hSubset : small ⊆ full)
    (h : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M full Phat phat qhat normG normK r ct valueγ valueα L₂) :
    Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M small Phat phat qhat normG normK r ct valueγ valueα L₂ := by
  intro P Q p q hBase d a t hDom
  exact h P Q p q
    (regularBase_mono_model μ₁ μ₂ μW M small full phat qhat r hSubset _ _ _ _ hBase)
    d a t (feasiblePathDomain_mono_model μ₁ μ₂ μW M small full phat qhat normG normK r ct hSubset _ _ _ _ d a t hDom)

/-- [Full-model first-derivative change bounds](hyp:h) retain [their original values and constant on the submodel](goal)
under [inclusion of the smaller model in the larger model](hyp:hSubset), for the same nuisance maps and anchor training law. -/
lemma firstChange_restrict
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (L₁ : ℝ) (hSubset : small ⊆ full)
    (h : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M full Phat phat qhat normG normK r ct valueγ valueα L₁) :
    Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M small Phat phat qhat normG normK r ct valueγ valueα L₁ := by
  intro P Q p q hBase d e a t hDom he hShift
  exact h P Q p q
    (regularBase_mono_model μ₁ μ₂ μW M small full phat qhat r hSubset _ _ _ _ hBase)
    d e a t
    (feasiblePathDomain_mono_model μ₁ μ₂ μW M small full phat qhat normG normK r ct hSubset _ _ _ _ d a t hDom)
    (localDirection_mono_model μ₁ μ₂ μW M small full phat qhat normG normK r hSubset _ _ _ _ e he)
    (localDirection_mono_model μ₁ μ₂ μW M small full phat qhat normG normK r hSubset _ _ _ _ e hShift)

/-- [Full-model target derivatives](hyp:h) retain [their actual signed-path formulas on the submodel](goal)
under [inclusion of the smaller model in the larger model](hyp:hSubset), for the same target functional and density radius. -/
lemma targetC2_restrict
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (hSubset : small ⊆ full)
    (h : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M full phat qhat normG normK χ r) :
    Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M small phat qhat normG normK χ r := by
  intro P Q p q hBase
  have hF := h P Q p q (regularBase_mono_model μ₁ μ₂ μW M small full phat qhat r hSubset _ _ _ _ hBase)
  constructor
  · intro d hd
    exact hF.1 d (localDirection_mono_model μ₁ μ₂ μW M small full phat qhat normG normK r hSubset _ _ _ _ d hd)
  · intro d hd e he hR
    exact hF.2 d
      (localDirection_mono_model μ₁ μ₂ μW M small full phat qhat normG normK r hSubset _ _ _ _ d hd)
      e (localDirection_mono_model μ₁ μ₂ μW M small full phat qhat normG normK r hSubset _ _ _ _ e he)
      (regularRectangle_mono_model μ₁ μ₂ μW M small full phat qhat r hSubset _ _ _ _ d e hR)

/-- [Full-model target Hessian bounds](hyp:h) retain [both magnitude and variation constants on the submodel](goal)
under [inclusion of the smaller model in the larger model](hyp:hSubset), for the same target functional, density radius and path cap. -/
lemma targetHessian_restrict
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (Lχ₂ Lχ₃ : ℝ) (hSubset : small ⊆ full)
    (h : Assumptions.TargetHessianBounds μ₁ μ₂ μW M full phat qhat normG normK χ r ct Lχ₂ Lχ₃) :
    Assumptions.TargetHessianBounds μ₁ μ₂ μW M small phat qhat normG normK χ r ct Lχ₂ Lχ₃ := by
  intro P Q p q hBase
  have hF := h P Q p q (regularBase_mono_model μ₁ μ₂ μW M small full phat qhat r hSubset _ _ _ _ hBase)
  constructor
  · intro d e hd he hR
    exact hF.1 d e
      (localDirection_mono_model μ₁ μ₂ μW M small full phat qhat normG normK r hSubset _ _ _ _ d hd)
      (localDirection_mono_model μ₁ μ₂ μW M small full phat qhat normG normK r hSubset _ _ _ _ e he)
      (regularRectangle_mono_model μ₁ μ₂ μW M small full phat qhat r hSubset _ _ _ _ d e hR)
  · intro d e f a t hDom he hf hR
    dsimp only
    intro hShift
    exact hF.2 d e f a t
      (feasiblePathDomain_mono_model μ₁ μ₂ μW M small full phat qhat normG normK r ct hSubset _ _ _ _ d a t hDom)
      (localDirection_mono_model μ₁ μ₂ μW M small full phat qhat normG normK r hSubset _ _ _ _ e he)
      (localDirection_mono_model μ₁ μ₂ μW M small full phat qhat normG normK r hSubset _ _ _ _ f hf)
      (regularRectangle_mono_model μ₁ μ₂ μW M small full phat qhat r hSubset _ _ _ _ e f hR)
      (regularRectangle_mono_model μ₁ μ₂ μW M small full phat qhat r hSubset _ _ _ _ e f hShift)
end Papers.GeneralFunctional.PopulationModelRestriction
