module
public import Papers.GeneralFunctional.Helpers.SourceWeakBump
public import Papers.GeneralFunctional.Helpers.PopulationLocalOwner
public import Papers.GeneralFunctional.Helpers.PopulationRadiusRestriction
@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.PopulationBumpDerivatives
open RawCommonVersionsProposal PopulationModelRestriction
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
/-- [The original gauges and modulation bounds](hyp:normG,normK,hNormG,hNormK,hModG,hModK), [population nuisance ownership and admissible anchor](hyp:hOwner,hAnchor), [bounded anchor densities](hyp:hDensity), [positive local caps and nuisance regularity bounds](hyp:hr,hct,hL₁,hC2,hBounds), [convex slices](hyp:hConvex), and [full modulation feasibility and a centered multiplier](hyp:hMod,hψ,hCenter) give [a justified local reference auxiliary and the original finite-direction derivative modulation formulas](goal), for [the same references, class, choices, anchor laws and nuisance maps](hyp:μ₁,μ₂,μW,M,p,q,coupling,P,Q,γClass,αClass,Γγ,Γα,valueγ,valueα,b₀,b₁,r,ct,L₁,L₂,d,rmod,ψ,C). The actual auxiliary remains population-valued globally. -/
-- @node: population_bump_reference_derivatives
lemma population_bump_reference_derivatives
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
    (hMod : Assumptions.BumpModulationClosure μ₁ μ₂ μW p q
      (feasibleModel μ₁ μ₂ μW M p q coupling) P Q d rmod)
    (ψ : Z₁ → ℝ)
    (C : ℝ)
    (hψ : Assumptions.BumpFunctionBounded ψ C)
    (hCenter : RawCentered μ₁ μ₂ μW (modulateRaw ψ d)) :
    let αRef := referenceAlphaShadow μ₁ μ₂ valueα p q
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
          (fun z => ψ z.1 * (vΑ : Z₁ × Z₂ → ℝ) z)) := by
  let model := feasibleModel μ₁ μ₂ μW M p q coupling
  let η := min r (b₀ / 2)
  let αRef := referenceAlphaShadow μ₁ μ₂ valueα p q
  have hη : 0 < η := lt_min hr (half_pos hDensity.2.2.1)
  have hηr : η ≤ r := min_le_left _ _
  have hηb : η ≤ b₀ / 2 := min_le_right _ _
  have hpLower : ∀ᵐ o ∂(μ₁.prod μ₂).prod μW, b₀ ≤ p P o :=
    hDensity.2.2.2.2.1.mono fun _ h => h.1
  have hSelected := Case1FeasibilityComponents.feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling
  have hOwnerLocal := population_owner_local_reference μ₁ μ₂ μW M model (p P) (q Q)
    η r b₀ normG normK γClass αClass Γγ Γα valueγ valueα p q
    hηr hDensity.2.2.1 hη.le hηb hpLower hC2 hOwner hSelected
  have hVersionΑ : ∀ A B f g, RegularBase μ₁ μ₂ μW M model (p P) (q Q) η A B f g →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (αRef A B) (rawAlpha valueα f g) := by
    intro A B f g hBase
    have hAd : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M
        (LocalModel ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) model (p P) (q Q) η) A B f g :=
      ⟨⟨hBase.1.1, f, g, hBase.1.2.1, hBase.1.2.2.1, hBase.2⟩, hBase.1.2⟩
    exact (hOwnerLocal A B f g hAd).2.1
  refine ⟨η,hη,hηr,hηb,hVersionΑ,?_⟩
  intro hFinite
  exact BumpLawComponents.source_law_derivative_modulation
    μ₁ μ₂ μW M p q coupling P Q normG normK hNormG hNormK hModG hModK
    γClass αRef η ct L₁ L₂ valueγ valueα
    (fun A B f g hAd => (hOwner A B f g hAd).1) hVersionΑ hAnchor
    b₀ b₁ hDensity hη hct hL₁
    (nuisanceC2_restrict_radius μ₁ μ₂ μW M model (p P) (q Q) normG normK η r
      valueγ valueα hηr hC2)
    (nuisanceBounds_restrict_radius μ₁ μ₂ μW M model (p P) (q Q) normG normK η r
      valueγ valueα P L₁ L₂ hηr hBounds)
    hConvex d hFinite rmod hMod ψ C hψ hCenter
end Papers.GeneralFunctional.PopulationBumpDerivatives
