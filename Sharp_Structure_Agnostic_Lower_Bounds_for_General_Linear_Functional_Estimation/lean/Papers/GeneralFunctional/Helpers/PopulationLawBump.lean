module

public import Papers.GeneralFunctional.Helpers.PopulationWeakBump
public import Papers.GeneralFunctional.Helpers.AdmissibleDensityChoices

/-! Full feasible-law unified bump with class-invariant ownership and no raw-selector restriction. -/

public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.PopulationLawBump
open RawCommonVersionsProposal PopulationModelRestriction
-- @env: S3
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- Use [the training signed-direction size function](hyp:normG), [the target signed-direction size function](hyp:normK), [the training direction-size axioms](hyp:hNormG), [the target direction-size axioms](hyp:hNormK), [the training signed-density modulation bound](hyp:hModG), [the target signed-density modulation bound](hyp:hModK), [the global and fibre law-indexed L2 agreements](hyp:hOwner), [the anchor membership in the entire feasible-law model](hyp:hAnchor), [the represented anchor density bounds](hyp:hDensity), [positivity of the supplied radius](hyp:hr), [positivity of the direction time cap](hyp:hct), [nonnegativity of the first derivative coefficient](hyp:hL₁), [the nuisance first and mixed second L2 differentiability](hyp:hC2), [the nuisance derivative bounds under the base training marginal](hyp:hBounds), [convexity of the raw slice class](hyp:hConvex), [measurability and absolute integrability of both raw direction components](hyp:hRaw), [positive-radius centered-modulation law paths](hyp:hMod), [measurability and the absolute bound C for the slicing multiplier](hyp:hψ), [zero signed mass of both modulated direction components](hyp:hCenter). [The full centered-modulation path has common compatible density versions and selected-L2 nuisance versions on its original intervals; pointwise nuisance formulas use the same slice maps, and reference-regression and locally justified reference-auxiliary law-path derivative formulas hold only in the finite-T branch, with the modulated derivatives equal almost everywhere to multiplier times the unmodulated derivatives](goal). -/
-- @node: lem:bump-derivative
lemma population_unified_bump_complete_law
    (μ₁ : Measure Z₁)
    (μ₂ : Measure Z₂)
    (μW : Measure W)
    [SigmaFinite μ₁]
    [SigmaFinite μ₂]
    [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ))
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (Q : ProbabilityMeasure (Z₁ × Z₂))
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (hNormG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hNormK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (hModG : BumpPresentationComponents.Family.NormModulation
      ((μ₁.prod μ₂).prod μW) (fun o => o.1.1) normG)
    (hModK : BumpPresentationComponents.Family.NormModulation
      (μ₁.prod μ₂) Prod.fst normK)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : (A : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 A)
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hOwner : PopulationNuisanceVersions.RawOwner μ₁ μ₂ μW M
      (FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling) γClass αClass Γγ Γα valueγ valueα)
    (hAnchor : (P,Q) ∈ FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling)
    (b₀ b₁ : ℝ)
    (hDensity : Assumptions.AnchorDensityBounds
      ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) P Q ((AdmissibleDensityChoices.training μ₁ μ₂ μW M) P) ((AdmissibleDensityChoices.target μ₁ μ₂) Q) b₀ b₁)
    (r ct L₁ L₂ : ℝ)
    (hr : 0 < r)
    (hct : 0 < ct)
    (hL₁ : 0 ≤ L₁)
    (hC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M
      (FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling)
      ((AdmissibleDensityChoices.training μ₁ μ₂ μW M) P) ((AdmissibleDensityChoices.target μ₁ μ₂) Q) normG normK r valueγ valueα)
    (hBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M
      (FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling) P
      ((AdmissibleDensityChoices.training μ₁ μ₂ μW M) P) ((AdmissibleDensityChoices.target μ₁ μ₂) Q) normG normK r valueγ valueα L₁ L₂)
    (hConvex : Convex ℝ M)
    (d : RawDirection (Z₁ × Z₂) W)
    (rmod : ℝ)
    (hRaw : Measurable d.1 ∧ Integrable d.1 ((μ₁.prod μ₂).prod μW) ∧
      Measurable d.2 ∧ Integrable d.2 (μ₁.prod μ₂))
    (hMod : Assumptions.BumpModulationClosure μ₁ μ₂ μW (AdmissibleDensityChoices.training μ₁ μ₂ μW M) (AdmissibleDensityChoices.target μ₁ μ₂)
      (FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling) P Q d rmod)
    (ψ : Z₁ → ℝ)
    (C : ℝ)
    (hψ : Assumptions.BumpFunctionBounded ψ C)
    (hCenter : RawCentered μ₁ μ₂ μW (modulateRaw ψ d)) :
    Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
      (AdmissibleDensityChoices.training μ₁ μ₂ μW M) (AdmissibleDensityChoices.target μ₁ μ₂) (FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling) P Q
      (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1)
      ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) ∧
    (∀ s : ℝ, |s| ≤ C⁻¹*rmod →
      ∃ A : ProbabilityMeasure ((Z₁ × Z₂) × W),
      ∃ B : ProbabilityMeasure (Z₁ × Z₂),
        (A : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure +
          s • (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) ∧
        (B : Measure _).toSignedMeasure = (Q : Measure _).toSignedMeasure +
          s • ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) ∧
        (A,B) ∈ FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling ∧
        RepresentsDensity ((μ₁.prod μ₂).prod μW) A
          (Definitions.affineDensity ((AdmissibleDensityChoices.training μ₁ μ₂ μW M) P) (modulateRaw ψ d).1 s) ∧
        RepresentsDensity (μ₁.prod μ₂) B
          (Definitions.affineDensity ((AdmissibleDensityChoices.target μ₁ μ₂) Q) (modulateRaw ψ d).2 s) ∧
        densityDistance ((μ₁.prod μ₂).prod μW) ((AdmissibleDensityChoices.training μ₁ μ₂ μW M) A) ((AdmissibleDensityChoices.training μ₁ μ₂ μW M) P) < ⊤ ∧
        densityDistance (μ₁.prod μ₂) ((AdmissibleDensityChoices.target μ₁ μ₂) B) ((AdmissibleDensityChoices.target μ₁ μ₂) Q) < ⊤) ∧
    BumpPresentationComponents.Full.CompatibleBumpPresentations
      μ₁ μ₂ μW M (FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling)
      P Q ((AdmissibleDensityChoices.training μ₁ μ₂ μW M) P) ((AdmissibleDensityChoices.target μ₁ μ₂) Q) d rmod ∧
    PopulationBumpPresentation.CompatibleNuisanceVersions
      μ₁ μ₂ μW M (FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling)
      P Q ((AdmissibleDensityChoices.training μ₁ μ₂ μW M) P) ((AdmissibleDensityChoices.target μ₁ μ₂) Q) d rmod γClass αClass valueγ valueα ∧
    (let αRef := referenceAlphaShadow μ₁ μ₂ valueα (AdmissibleDensityChoices.training μ₁ μ₂ μW M) (AdmissibleDensityChoices.target μ₁ μ₂)
    ∃ η : ℝ, 0 < η ∧ η ≤ r ∧ η ≤ b₀ / 2 ∧
      (∀ A B f g, RegularBase μ₁ μ₂ μW M (FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling)
        ((AdmissibleDensityChoices.training μ₁ μ₂ μW M) P) ((AdmissibleDensityChoices.target μ₁ μ₂) Q) η A B f g →
        Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (αRef A B)
          (rawAlpha valueα f g)) ∧
    (FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d →
      ∃ vΓ vΑ vΓψ vΑψ : Lp ℝ 2 (μ₁.prod μ₂),
        HasDerivAt
          (fun t => γClass
            (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)) vΓ 0 ∧
        HasDerivAt
          (fun t => αRef
            (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
            (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)) vΑ 0 ∧
        HasDerivAt
          (fun t => γClass
            (signedPathLaw P
              (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) t)) vΓψ 0 ∧
        HasDerivAt
          (fun t => αRef
            (signedPathLaw P
              (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) t)
            (signedPathLaw Q
              ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) t)) vΑψ 0 ∧
        (vΓψ : Z₁ × Z₂ → ℝ) =ᵐ[μ₁.prod μ₂]
          (fun z => ψ z.1 * (vΓ : Z₁ × Z₂ → ℝ) z) ∧
        (vΑψ : Z₁ × Z₂ → ℝ) =ᵐ[μ₁.prod μ₂]
          (fun z => ψ z.1 * (vΑ : Z₁ × Z₂ → ℝ) z))) := by
  let pChosen := AdmissibleDensityChoices.training μ₁ μ₂ μW M
  let qChosen := AdmissibleDensityChoices.target μ₁ μ₂
  have hModel := AdmissibleDensityChoices.selected_model_eq_law_model μ₁ μ₂ μW M coupling
  have hMember : (P,Q) ∈ feasibleModel μ₁ μ₂ μW M pChosen qChosen coupling := by
    simpa only [pChosen,qChosen,hModel] using hAnchor
  have hSelected := Case1FeasibilityComponents.feasibleModel_selected_admissible
    μ₁ μ₂ μW M pChosen qChosen coupling P Q hMember
  have hResult := PopulationWeakBump.population_unified_bump_complete
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW)
    (M := M) (p := pChosen) (q := qChosen)
    (coupling := coupling) (P := P) (Q := Q)
    (normG := normG) (normK := normK) (hNormG := hNormG)
    (hNormK := hNormK) (hModG := hModG) (hModK := hModK)
    (γClass := γClass) (αClass := αClass) (Γγ := Γγ)
    (Γα := Γα) (valueγ := valueγ) (valueα := valueα)
    (hOwner := by simpa only [pChosen,qChosen,hModel] using hOwner) (hAnchor := hSelected) (b₀ := b₀)
    (b₁ := b₁) (hDensity := hDensity) (r := r)
    (ct := ct) (L₁ := L₁) (L₂ := L₂)
    (hr := hr) (hct := hct) (hL₁ := hL₁)
    (hC2 := by simpa only [pChosen,qChosen,hModel] using hC2) (hBounds := by simpa only [pChosen,qChosen,hModel] using hBounds) (hConvex := hConvex)
    (d := d) (rmod := rmod) (hRaw := hRaw)
    (hMod := by simpa only [pChosen,qChosen,hModel] using hMod) (ψ := ψ) (C := C)
    (hψ := hψ) (hCenter := hCenter)
  simpa only [pChosen,qChosen,hModel] using hResult

end Papers.GeneralFunctional.PopulationLawBump
