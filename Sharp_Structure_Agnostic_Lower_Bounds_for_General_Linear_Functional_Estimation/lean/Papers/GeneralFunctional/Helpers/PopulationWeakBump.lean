module
public import Papers.GeneralFunctional.Helpers.PopulationBumpDerivatives
public import Papers.GeneralFunctional.Helpers.PopulationBumpPresentation
@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.PopulationWeakBump
open RawCommonVersionsProposal PopulationBumpDerivatives PopulationModelRestriction
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
/-- [The original gauges, ownership, anchor and regularity hypotheses](hyp:normG,normK,hNormG,hNormK,hModG,hModK,hOwner,hAnchor,hDensity,hr,hct,hL₁,hC2,hBounds,hConvex,hRaw,hMod,hψ,hCenter) give [the full original feasibility and population nuisance versions, with the finite-direction derivative formulas in a justified local reference space](goal), for [the unchanged references, model data, maps and interval](hyp:μ₁,μ₂,μW,M,p,q,coupling,P,Q,γClass,αClass,Γγ,Γα,valueγ,valueα,b₀,b₁,r,ct,L₁,L₂,d,rmod,ψ,C). -/
lemma population_unified_bump_complete
    (μ₁ : Measure Z₁)
    (μ₂ : Measure Z₂)
    (μW : Measure W)
    [SigmaFinite μ₁]
    [SigmaFinite μ₂]
    [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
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
      (feasibleModel μ₁ μ₂ μW M p q coupling) γClass αClass Γγ Γα valueγ valueα)
    (hAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M
      (feasibleModel μ₁ μ₂ μW M p q coupling) P Q (p P) (q Q))
    (b₀ b₁ : ℝ)
    (hDensity : Assumptions.AnchorDensityBounds
      ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) P Q (p P) (q Q) b₀ b₁)
    (r ct L₁ L₂ : ℝ)
    (hr : 0 < r)
    (hct : 0 < ct)
    (hL₁ : 0 ≤ L₁)
    (hC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M
      (feasibleModel μ₁ μ₂ μW M p q coupling)
      (p P) (q Q) normG normK r valueγ valueα)
    (hBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M
      (feasibleModel μ₁ μ₂ μW M p q coupling) P
      (p P) (q Q) normG normK r valueγ valueα L₁ L₂)
    (hConvex : Convex ℝ M)
    (d : RawDirection (Z₁ × Z₂) W)
    (rmod : ℝ)
    (hRaw : Measurable d.1 ∧ Integrable d.1 ((μ₁.prod μ₂).prod μW) ∧
      Measurable d.2 ∧ Integrable d.2 (μ₁.prod μ₂))
    (hMod : Assumptions.BumpModulationClosure μ₁ μ₂ μW p q
      (feasibleModel μ₁ μ₂ μW M p q coupling) P Q d rmod)
    (ψ : Z₁ → ℝ)
    (C : ℝ)
    (hψ : Assumptions.BumpFunctionBounded ψ C)
    (hCenter : RawCentered μ₁ μ₂ μW (modulateRaw ψ d)) :
    Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
      p q (feasibleModel μ₁ μ₂ μW M p q coupling) P Q
      (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1)
      ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) ∧
    (∀ s : ℝ, |s| ≤ C⁻¹*rmod →
      ∃ A : ProbabilityMeasure ((Z₁ × Z₂) × W),
      ∃ B : ProbabilityMeasure (Z₁ × Z₂),
        (A : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure +
          s • (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) ∧
        (B : Measure _).toSignedMeasure = (Q : Measure _).toSignedMeasure +
          s • ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) ∧
        (A,B) ∈ feasibleModel μ₁ μ₂ μW M p q coupling ∧
        RepresentsDensity ((μ₁.prod μ₂).prod μW) A
          (Definitions.affineDensity (p P) (modulateRaw ψ d).1 s) ∧
        RepresentsDensity (μ₁.prod μ₂) B
          (Definitions.affineDensity (q Q) (modulateRaw ψ d).2 s) ∧
        densityDistance ((μ₁.prod μ₂).prod μW) (p A) (p P) < ⊤ ∧
        densityDistance (μ₁.prod μ₂) (q B) (q Q) < ⊤) ∧
    BumpPresentationComponents.Full.CompatibleBumpPresentations
      μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling)
      P Q (p P) (q Q) d rmod ∧
    PopulationBumpPresentation.CompatibleNuisanceVersions
      μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling)
      P Q (p P) (q Q) d rmod γClass αClass valueγ valueα ∧
    (let αRef := referenceAlphaShadow μ₁ μ₂ valueα p q
    ∃ η : ℝ, 0 < η ∧ η ≤ r ∧ η ≤ b₀ / 2 ∧
      (∀ A B f g, RegularBase μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling)
        (p P) (q Q) η A B f g →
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
  obtain ⟨hJoint,hPaths⟩ :=
    GeneralFeasibleBumpReviewProposal.original_path_prerequisites_without_TNorm
      μ₁ μ₂ μW M p q coupling P Q hAnchor d rmod hRaw hMod ψ C hψ hCenter
  have hPresent :=
    GeneralFeasibleBumpReviewProposal.full_compatible_presentations_without_TNorm
      μ₁ μ₂ μW M hConvex p q coupling P Q hAnchor d rmod hRaw hMod
  have hNuisance :=
    PopulationBumpPresentation.compatible_nuisance_versions_of_presentations
      μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling)
      P Q (p P) (q Q) d rmod γClass αClass valueγ valueα
      (fun A B f g hAd => (hOwner A B f g hAd).1)
      (fun A B f g hAd => (hOwner A B f g hAd).2.1) hPresent
  have hDerivative := population_bump_reference_derivatives
    μ₁ μ₂ μW M p q coupling P Q normG normK hNormG hNormK hModG hModK
    γClass αClass Γγ Γα valueγ valueα hOwner hAnchor b₀ b₁ hDensity
    r ct L₁ L₂ hr hct hL₁ hC2 hBounds hConvex d rmod hMod ψ C hψ hCenter
  exact ⟨hJoint,hPaths,hPresent,hNuisance,hDerivative⟩
end Papers.GeneralFunctional.PopulationWeakBump
