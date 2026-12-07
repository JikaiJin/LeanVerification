module
public import Papers.GeneralFunctional.Helpers.ModelRestrictionPrimitives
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

/-- [Submodel regular-base membership](hyp:h) implies [full-model regular-base membership](goal)
under [inclusion of the smaller model in the larger model](hyp:hSubset), for the training and target laws and their densities. -/
lemma regularBase_mono_model (hSubset : small ⊆ full)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (h : RegularBase μ₁ μ₂ μW M small phat qhat r P Q p q) :
    RegularBase μ₁ μ₂ μW M full phat qhat r P Q p q :=
  ⟨admissible_mono_model μ₁ μ₂ μW M small full P Q p q hSubset h.1,h.2⟩

/-- [A regular segment in the submodel](hyp:h) remains [the same regular segment in the full model](goal)
under [inclusion of the smaller model in the larger model](hyp:hSubset), with the same perturbation direction and time interval. -/
lemma regularSegment_mono_model (hSubset : small ⊆ full)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ) (d : RawDirection (Z₁ × Z₂) W) (a : ℝ)
    (h : RegularSegment μ₁ μ₂ μW M small phat qhat r P Q p q d a) :
    RegularSegment μ₁ μ₂ μW M full phat qhat r P Q p q d a := by
  intro t ht
  obtain ⟨R,S,hR,hS,hBase⟩ := h t ht
  exact ⟨R,S,hR,hS,regularBase_mono_model μ₁ μ₂ μW M small full phat qhat r hSubset _ _ _ _ hBase⟩

/-- [A presented rectangle in the submodel](hyp:h) remains [the same rectangle in the full model](goal)
under [inclusion of the smaller model in the larger model](hyp:hSubset), with the same density presentations, two perturbation directions and time caps. -/
lemma presentedRectangle_mono_model (hSubset : small ⊆ full)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d e : RawDirection (Z₁ × Z₂) W) (a b : ℝ)
    (h : PresentedRectangle μ₁ μ₂ μW M small P Q p q d e a b) :
    PresentedRectangle μ₁ μ₂ μW M full P Q p q d e a b := by
  intro s t hs ht
  obtain ⟨R,S,hR,hS,hAd⟩ := h s t hs ht
  exact ⟨R,S,hR,hS,admissible_mono_model μ₁ μ₂ μW M small full _ _ _ _ hSubset hAd⟩

/-- [A locally feasible direction in the submodel](hyp:h) remains [locally feasible in the full model](goal)
under [inclusion of the smaller model in the larger model](hyp:hSubset), with the same direction norms and density radius. -/
lemma localDirection_mono_model (hSubset : small ⊆ full)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ) (d : RawDirection (Z₁ × Z₂) W)
    (h : LocalDirection μ₁ μ₂ μW M small phat qhat normG normK r P Q p q d) :
    LocalDirection μ₁ μ₂ μW M full phat qhat normG normK r P Q p q d := by
  obtain ⟨hFinite,a,ha,hSegment⟩ := h
  exact ⟨hFinite,a,ha,regularSegment_mono_model μ₁ μ₂ μW M small full phat qhat r hSubset _ _ _ _ d a hSegment⟩

/-- [A regular rectangle in the submodel](hyp:h) remains [a regular rectangle in the full model](goal)
under [inclusion of the smaller model in the larger model](hyp:hSubset), with the same density radius and perturbation directions. -/
lemma regularRectangle_mono_model (hSubset : small ⊆ full)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ) (d e : RawDirection (Z₁ × Z₂) W)
    (h : RegularRectangle μ₁ μ₂ μW M small phat qhat r P Q p q d e) :
    RegularRectangle μ₁ μ₂ μW M full phat qhat r P Q p q d e := by
  obtain ⟨a,b,ha,hb,hRectangle,hDistance⟩ := h
  exact ⟨a,b,ha,hb,presentedRectangle_mono_model μ₁ μ₂ μW M small full hSubset _ _ _ _ d e a b hRectangle,hDistance⟩

/-- [An admitted path-domain point in the submodel](hyp:h) remains [admitted in the full model](goal)
under [inclusion of the smaller model in the larger model](hyp:hSubset), with the same perturbation direction, segment cap and evaluation time. -/
lemma feasiblePathDomain_mono_model (hSubset : small ⊆ full)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ) (d : RawDirection (Z₁ × Z₂) W) (a t : ℝ)
    (h : Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M small phat qhat normG normK r ct P Q p q d a t) :
    Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M full phat qhat normG normK r ct P Q p q d a t :=
  ⟨localDirection_mono_model μ₁ μ₂ μW M small full phat qhat normG normK r hSubset _ _ _ _ d h.1,
    regularSegment_mono_model μ₁ μ₂ μW M small full phat qhat r hSubset _ _ _ _ d a h.2.1,h.2.2⟩

/-- [The original full-model nuisance regularity](hyp:hC2) restricts to [the submodel with all derivatives and witnesses unchanged](goal)
under [inclusion of the smaller model in the larger model](hyp:hSubset), for the same regression and auxiliary nuisance maps. -/
lemma nuisanceC2_restrict
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hSubset : small ⊆ full)
    (hC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M full phat qhat normG normK r valueγ valueα) :
    Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M small phat qhat normG normK r valueγ valueα := by
  intro P Q p q hBase
  have hBaseFull := regularBase_mono_model μ₁ μ₂ μW M small full phat qhat r hSubset P Q p q hBase
  have h := hC2 P Q p q hBaseFull
  have hST : {d | LocalDirection μ₁ μ₂ μW M small phat qhat normG normK r P Q p q d} ⊆
      {d | LocalDirection μ₁ μ₂ μW M full phat qhat normG normK r P Q p q d} := by
    intro d hd
    exact localDirection_mono_model μ₁ μ₂ μW M small full phat qhat normG normK r hSubset P Q p q d hd
  have hRU : ∀ d e, RegularRectangle μ₁ μ₂ μW M small phat qhat r P Q p q d e →
      RegularRectangle μ₁ μ₂ μW M full phat qhat r P Q p q d e := by
    intro d e hd
    exact regularRectangle_mono_model μ₁ μ₂ μW M small full phat qhat r hSubset P Q p q d e hd
  exact ⟨rawC2At_mono_domains (μ₁.prod μ₂) (rawGamma valueγ) p q _ _ _ _ hST hRU h.1,
    rawC2At_mono_domains (μ₁.prod μ₂) (rawAlpha valueα) p q _ _ _ _ hST hRU h.2⟩
end Papers.GeneralFunctional.PopulationModelRestriction
