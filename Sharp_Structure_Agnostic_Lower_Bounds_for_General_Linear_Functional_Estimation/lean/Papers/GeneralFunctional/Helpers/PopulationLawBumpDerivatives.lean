module
public import Papers.GeneralFunctional.Helpers.PopulationBumpDerivatives
public import Papers.GeneralFunctional.Helpers.AdmissibleDensityChoices
/-! # Full-law nuisance derivative modulation

Specializes the proved selected-density derivative endpoint to admissible density
choices, retaining the complete feasible-law model in every model-valued premise
and in the local version certificate. -/

public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.PopulationBumpDerivatives
open RawCommonVersionsProposal PopulationModelRestriction
-- @env: S3
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
/-- For [the product references](hyp:μ₁,μ₂,μW), [slice class and coupling](hyp:M,coupling),
[anchor laws belonging to the full feasible-law model](hyp:P,Q,hAnchor),
[direction gauges and their modulation inequalities](hyp:normG,normK,hNormG,hNormK,hModG,hModK),
and [nuisance classes, slice maps and full-model version agreement](hyp:γClass,αClass,Γγ,Γα,valueγ,valueα,hOwner),
suppose [the admissible anchor densities have positive lower and finite upper bounds](hyp:b₀,b₁,hDensity),
[the neighborhood radius and time cap are positive and the first derivative coefficient is nonnegative](hyp:r,ct,L₁,L₂,hr,hct,hL₁),
[the nuisance maps are twice differentiable with the stated derivative bounds](hyp:hC2,hBounds),
and [the raw slice class is convex](hyp:hConvex). For [a raw direction and radius whose full-law
paths admit centered bounded modulation](hyp:d,rmod,hMod), [a measurable bounded multiplier](hyp:ψ,C,hψ)
with [zero mass for both modulated components](hyp:hCenter), [there is a positive local radius
with a justified reference auxiliary version, and every finite-norm direction has both original
and modulated law-path derivatives, whose modulated values equal the multiplier times the
original derivatives almost everywhere](goal). The old selected-model proof is reused through
exact equality with the full feasible-law model; no selector-validity premise is added. -/
-- @node: lem:cor-fix-2bba4a01
lemma population_bump_reference_derivatives_law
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
    (hMod : Assumptions.BumpModulationClosure μ₁ μ₂ μW (AdmissibleDensityChoices.training μ₁ μ₂ μW M) (AdmissibleDensityChoices.target μ₁ μ₂)
      (FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling) P Q d rmod)
    (ψ : Z₁ → ℝ)
    (C : ℝ)
    (hψ : Assumptions.BumpFunctionBounded ψ C)
    (hCenter : RawCentered μ₁ μ₂ μW (modulateRaw ψ d)) :
    let αRef := referenceAlphaShadow μ₁ μ₂ valueα (AdmissibleDensityChoices.training μ₁ μ₂ μW M) (AdmissibleDensityChoices.target μ₁ μ₂)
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
          (fun z => ψ z.1 * (vΑ : Z₁ × Z₂ → ℝ) z)) := by
  let pChosen := AdmissibleDensityChoices.training μ₁ μ₂ μW M
  let qChosen := AdmissibleDensityChoices.target μ₁ μ₂
  have hModel := AdmissibleDensityChoices.selected_model_eq_law_model μ₁ μ₂ μW M coupling
  have hMember : (P,Q) ∈ feasibleModel μ₁ μ₂ μW M pChosen qChosen coupling := by
    simpa only [pChosen,qChosen,hModel] using hAnchor
  have hSelected := Case1FeasibilityComponents.feasibleModel_selected_admissible
    μ₁ μ₂ μW M pChosen qChosen coupling P Q hMember
  have hResult := PopulationBumpDerivatives.population_bump_reference_derivatives
    μ₁ μ₂ μW M pChosen qChosen coupling P Q normG normK hNormG hNormK hModG hModK
    γClass αClass Γγ Γα valueγ valueα
    (by simpa only [pChosen,qChosen,hModel] using hOwner)
    hSelected b₀ b₁ hDensity r ct L₁ L₂ hr hct hL₁
    (by simpa only [pChosen,qChosen,hModel] using hC2)
    (by simpa only [pChosen,qChosen,hModel] using hBounds)
    hConvex d rmod
    (by simpa only [pChosen,qChosen,hModel] using hMod)
    ψ C hψ hCenter
  simpa only [pChosen,qChosen,hModel] using hResult
end Papers.GeneralFunctional.PopulationBumpDerivatives
