module
public import Papers.GeneralFunctional.Helpers.ModelRestrictionPrimitives
public import Papers.GeneralFunctional.Helpers.PopulationLawTube

/-! The original regularity restricts to a smaller density-radius neighborhood. -/
@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.PopulationModelRestriction
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞) (rSmall rFull : ℝ)

/-- If [the smaller density radius does not exceed the larger one](hyp:hRadius), then
[a regular base within the smaller radius](hyp:h) is [a regular base within the larger radius](goal). -/
lemma regularBase_mono_radius (hRadius : rSmall ≤ rFull)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (h : RegularBase μ₁ μ₂ μW M model phat qhat rSmall P Q p q) :
    RegularBase μ₁ μ₂ μW M model phat qhat rFull P Q p q :=
  ⟨h.1,h.2.1.trans (ENNReal.ofReal_le_ofReal hRadius),h.2.2.trans (ENNReal.ofReal_le_ofReal hRadius)⟩

/-- If [the smaller density radius does not exceed the larger one](hyp:hRadius), then
[a regular law segment within the smaller radius](hyp:h) remains
[regular within the larger radius, with the same direction and time cap](goal). -/
lemma regularSegment_mono_radius (hRadius : rSmall ≤ rFull)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ) (d : RawDirection (Z₁ × Z₂) W) (a : ℝ)
    (h : RegularSegment μ₁ μ₂ μW M model phat qhat rSmall P Q p q d a) :
    RegularSegment μ₁ μ₂ μW M model phat qhat rFull P Q p q d a := by
  intro t ht
  obtain ⟨R,S,hR,hS,hBase⟩ := h t ht
  exact ⟨R,S,hR,hS,regularBase_mono_radius μ₁ μ₂ μW M model phat qhat rSmall rFull hRadius _ _ _ _ hBase⟩

/-- If [the smaller density radius does not exceed the larger one](hyp:hRadius), then
[a locally feasible direction within the smaller radius](hyp:h) remains
[locally feasible within the larger radius](goal). -/
lemma localDirection_mono_radius (hRadius : rSmall ≤ rFull)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ) (d : RawDirection (Z₁ × Z₂) W)
    (h : LocalDirection μ₁ μ₂ μW M model phat qhat normG normK rSmall P Q p q d) :
    LocalDirection μ₁ μ₂ μW M model phat qhat normG normK rFull P Q p q d := by
  obtain ⟨hFinite,a,ha,hSegment⟩ := h
  exact ⟨hFinite,a,ha,regularSegment_mono_radius μ₁ μ₂ μW M model phat qhat rSmall rFull hRadius _ _ _ _ d a hSegment⟩

/-- If [the smaller density radius does not exceed the larger one](hyp:hRadius), then
[a regular perturbation rectangle within the smaller radius](hyp:h) is
[a regular rectangle within the larger radius](goal). -/
lemma regularRectangle_mono_radius (hRadius : rSmall ≤ rFull)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ) (d e : RawDirection (Z₁ × Z₂) W)
    (h : RegularRectangle μ₁ μ₂ μW M model phat qhat rSmall P Q p q d e) :
    RegularRectangle μ₁ μ₂ μW M model phat qhat rFull P Q p q d e := by
  obtain ⟨a,b,ha,hb,hRectangle,hDistance⟩ := h
  refine ⟨a,b,ha,hb,hRectangle,?_⟩
  intro s t hs ht
  exact ⟨(hDistance s t hs ht).1.trans (ENNReal.ofReal_le_ofReal hRadius),
    (hDistance s t hs ht).2.trans (ENNReal.ofReal_le_ofReal hRadius)⟩

/-- If [the smaller density radius does not exceed the larger one](hyp:hRadius) and
[both nuisance maps are twice differentiable throughout the larger neighborhood](hyp:hC2),
then [both maps are twice differentiable throughout the smaller neighborhood](goal). -/
lemma nuisanceC2_restrict_radius
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hRadius : rSmall ≤ rFull)
    (hC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model phat qhat normG normK rFull valueγ valueα) :
    Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model phat qhat normG normK rSmall valueγ valueα := by
  intro P Q p q hBase
  have hBaseFull := regularBase_mono_radius μ₁ μ₂ μW M model phat qhat rSmall rFull hRadius P Q p q hBase
  have h := hC2 P Q p q hBaseFull
  have hST : {d | LocalDirection μ₁ μ₂ μW M model phat qhat normG normK rSmall P Q p q d} ⊆
      {d | LocalDirection μ₁ μ₂ μW M model phat qhat normG normK rFull P Q p q d} := by
    intro d hd
    exact localDirection_mono_radius μ₁ μ₂ μW M model phat qhat normG normK rSmall rFull hRadius P Q p q d hd
  have hRU : ∀ d e, RegularRectangle μ₁ μ₂ μW M model phat qhat rSmall P Q p q d e →
      RegularRectangle μ₁ μ₂ μW M model phat qhat rFull P Q p q d e := by
    intro d e hd
    exact regularRectangle_mono_radius μ₁ μ₂ μW M model phat qhat rSmall rFull hRadius P Q p q d e hd
  exact ⟨rawC2At_mono_domains (μ₁.prod μ₂) (rawGamma valueγ) p q _ _ _ _ hST hRU h.1,
    rawC2At_mono_domains (μ₁.prod μ₂) (rawAlpha valueα) p q _ _ _ _ hST hRU h.2⟩
/-- If [the smaller density radius does not exceed the larger one](hyp:hRadius) and
[both nuisance maps satisfy the first- and second-derivative bounds throughout the larger neighborhood](hyp:h),
then [the same derivative bounds hold throughout the smaller neighborhood with the same constants](goal). -/
lemma nuisanceBounds_restrict_radius
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (L₁ L₂ : ℝ) (hRadius : rSmall ≤ rFull)
    (h : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat phat qhat normG normK rFull valueγ valueα L₁ L₂) :
    Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat phat qhat normG normK rSmall valueγ valueα L₁ L₂ := by
  intro P Q p q hBase
  have hF := h P Q p q (regularBase_mono_radius μ₁ μ₂ μW M model phat qhat rSmall rFull hRadius _ _ _ _ hBase)
  constructor
  · intro d hd
    exact hF.1 d (localDirection_mono_radius μ₁ μ₂ μW M model phat qhat normG normK rSmall rFull hRadius _ _ _ _ d hd)
  · intro d e hd he hR
    exact hF.2 d e
      (localDirection_mono_radius μ₁ μ₂ μW M model phat qhat normG normK rSmall rFull hRadius _ _ _ _ d hd)
      (localDirection_mono_radius μ₁ μ₂ μW M model phat qhat normG normK rSmall rFull hRadius _ _ _ _ e he)
      (regularRectangle_mono_radius μ₁ μ₂ μW M model phat qhat rSmall rFull hRadius _ _ _ _ d e hR)

end Papers.GeneralFunctional.PopulationModelRestriction
