module
public import Papers.GeneralFunctional.BumpPresentationComponents
public import Papers.GeneralFunctional.Helpers.PopulationRawOwner
@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.PopulationBumpPresentation
open RawCommonVersionsProposal BumpPresentationComponents.Full
/-- [The original law paths and full modulation radius](hyp:μ₁,μ₂,μW,M,model,P,Q,phat,qhat,d,rmod) have [one common presentation with full-interval nuisance versions and rescaling identities](goal), for [reference regression and population auxiliary classes with the same raw maps](hyp:γClass,αClass,valueγ,valueα). -/
def CompatibleNuisanceVersions {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (rmod : ℝ)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) : Prop :=
  ∃ p0 : (Z₁ × Z₂) × W → ℝ, ∃ q0 : Z₁ × Z₂ → ℝ, ∃ e : RawDirection (Z₁ × Z₂) W,
    IsCompatibleBumpPresentation μ₁ μ₂ μW M model P Q phat qhat d rmod p0 q0 e ∧
    (∀ t : ℝ, |t| ≤ rmod →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂)
        (γClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t))
        (rawGamma valueγ (Definitions.affineDensity p0 e.1 t) (Definitions.affineDensity q0 e.2 t)) ∧
      Assumptions.IsSelectedL2Version (trainingMarginal (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t) : Measure (Z₁ × Z₂))
        (αClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
          (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t))
        (rawAlpha valueα (Definitions.affineDensity p0 e.1 t) (Definitions.affineDensity q0 e.2 t))) ∧
    (∀ (ψ : Z₁ → ℝ) (C : ℝ), Assumptions.BumpFunctionBounded ψ C →
      RawCentered μ₁ μ₂ μW (modulateRaw ψ d) → ∀ s : ℝ, |s| ≤ C⁻¹*rmod →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂)
        (γClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) s))
        (rawGamma valueγ (Definitions.affineDensity p0 (modulateRaw ψ e).1 s) (Definitions.affineDensity q0 (modulateRaw ψ e).2 s)) ∧
      Assumptions.IsSelectedL2Version (trainingMarginal (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) s) : Measure (Z₁ × Z₂))
        (αClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) s)
          (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) s))
        (rawAlpha valueα (Definitions.affineDensity p0 (modulateRaw ψ e).1 s) (Definitions.affineDensity q0 (modulateRaw ψ e).2 s))) ∧
    (∀ (ψ : Z₁ → ℝ) (s : ℝ) (z : Z₁ × Z₂),
      rawGamma valueγ (Definitions.affineDensity p0 (modulateRaw ψ e).1 s) (Definitions.affineDensity q0 (modulateRaw ψ e).2 s) z =
        rawGamma valueγ (Definitions.affineDensity p0 e.1 (s*ψ z.1)) (Definitions.affineDensity q0 e.2 (s*ψ z.1)) z ∧
      rawAlpha valueα (Definitions.affineDensity p0 (modulateRaw ψ e).1 s) (Definitions.affineDensity q0 (modulateRaw ψ e).2 s) z =
        rawAlpha valueα (Definitions.affineDensity p0 e.1 (s*ψ z.1)) (Definitions.affineDensity q0 e.2 (s*ψ z.1)) z) ∧
    ∀ ψ : Z₁ → ℝ, Assumptions.RawBumpDerivativeExistence p0 q0 valueγ valueα e →
      (∀ z, rawFirst (rawGamma valueγ) p0 q0 (modulateRaw ψ e) z = ψ z.1*rawFirst (rawGamma valueγ) p0 q0 e z) ∧
      (∀ z, rawFirst (rawAlpha valueα) p0 q0 (modulateRaw ψ e) z = ψ z.1*rawFirst (rawAlpha valueα) p0 q0 e z)

/-- [The complete original and modulated density presentations](hyp:hPresentation) and [reference regression and population auxiliary versions on every admitted presentation](hyp:hVersionΓ,hVersionΑ) give [the same full-interval nuisance versions, time rescaling and raw derivative identities](goal), for [the fixed references, model, anchors, directions and maps](hyp:μ₁,μ₂,μW,M,model,P,Q,phat,qhat,d,rmod,γClass,αClass,valueγ,valueα). -/
lemma compatible_nuisance_versions_of_presentations {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (rmod : ℝ)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hVersionΓ : ∀ A B f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model A B f g →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (γClass A) (rawGamma valueγ f g))
    (hVersionΑ : ∀ A B f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model A B f g →
      Assumptions.IsSelectedL2Version (trainingMarginal A : Measure (Z₁ × Z₂)) (αClass A B) (rawAlpha valueα f g))
    (hPresentation : CompatibleBumpPresentations μ₁ μ₂ μW M model P Q phat qhat d rmod) :
    CompatibleNuisanceVersions μ₁ μ₂ μW M model P Q phat qhat d rmod γClass αClass valueγ valueα := by
  obtain ⟨p0,q0,e,hData⟩ := hPresentation
  refine ⟨p0,q0,e,hData,?_,?_,?_,?_⟩
  · intro t ht
    exact ⟨hVersionΓ _ _ _ _ (hData.2.2.2.2.1 t ht),hVersionΑ _ _ _ _ (hData.2.2.2.2.1 t ht)⟩
  · intro ψ C hψ hc s hs
    exact ⟨hVersionΓ _ _ _ _ (hData.2.2.2.2.2 ψ C hψ hc s hs),
      hVersionΑ _ _ _ _ (hData.2.2.2.2.2 ψ C hψ hc s hs)⟩
  · intro ψ s z
    exact ⟨modulated_gamma_path_eq valueγ p0 e.1 ψ s z,
      modulated_alpha_path_eq valueα p0 e.1 q0 e.2 ψ s z⟩
  · intro ψ hRaw
    exact BumpPathComponents.raw_derivative_modulation p0 q0 valueγ valueα e ψ hRaw

end Papers.GeneralFunctional.PopulationBumpPresentation
