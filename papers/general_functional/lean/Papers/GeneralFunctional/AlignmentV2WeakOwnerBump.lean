module

public import Papers.GeneralFunctional.FixedKernelLowerSourceComponents
public import Papers.GeneralFunctional.UnifiedSourceBumpReviewProposal

/-!
# AlignmentV2WeakOwnerBump

Existing source interfaces and checked proofs, exported through the module system.
-/

public section

section KeyConsumerPart1


open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RawCommonVersionsProposal
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- Use [the training signed-direction size function](hyp:normG), [the target signed-direction size function](hyp:normK), [the training direction-size axioms](hyp:hNormG), [the target direction-size axioms](hyp:hNormK), [the training signed-density modulation bound](hyp:hModG), [the target signed-density modulation bound](hyp:hModK), [the global/fibre L2-version and statistical-selector compatibility](hyp:hOwner), [the selected anchor densities forming an admissible presentation](hyp:hAnchor), [the represented anchor density bounds](hyp:hDensity), [positivity of the supplied radius](hyp:hr), [positivity of the direction time cap](hyp:hct), [nonnegativity of the first derivative coefficient](hyp:hL₁), [the nuisance first and mixed second L2 differentiability](hyp:hC2), [the nuisance derivative bounds under the base training marginal](hyp:hBounds), [convexity of the raw slice class](hyp:hConvex), [measurability and absolute integrability of both raw direction components](hyp:hRaw), [positive-radius centered-modulation law paths](hyp:hMod), [measurability and the absolute bound C for the slicing multiplier](hyp:hψ), [zero signed mass of both modulated direction components](hyp:hCenter). [The full centered-modulation path has common compatible density versions and selected-L2 nuisance versions on its original intervals; first and mixed pointwise nuisance formulas use the same slice maps, and genuine law-class derivative formulas hold only in the finite-T branch, with the modulated derivatives equal almost everywhere to multiplier times the unmodulated derivatives](goal). -/
-- Saved legacy API; its statement and proof remain available for interface comparison.
-- keep: Public weak-owner unified-bump variant retained with its original typed
-- hypotheses for compatibility.
lemma source_unified_bump_complete_weak_owner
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
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hOwner : Assumptions.BkOwner1 μ₁ μ₂ μW M
      (feasibleModel μ₁ μ₂ μW M p q coupling) γClass αClass Γγ Γα valueγ valueα p q)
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
    BumpPresentationComponents.Full.CompatibleNuisanceVersions
      μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling)
      P Q (p P) (q Q) d rmod γClass αClass valueγ valueα ∧
    (FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d →
      ∃ vΓ vΑ vΓψ vΑψ : Lp ℝ 2 (μ₁.prod μ₂),
        HasDerivAt
          (fun t => γClass
            (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)) vΓ 0 ∧
        HasDerivAt
          (fun t => αClass
            (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
            (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)) vΑ 0 ∧
        HasDerivAt
          (fun t => γClass
            (signedPathLaw P
              (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) t)) vΓψ 0 ∧
        HasDerivAt
          (fun t => αClass
            (signedPathLaw P
              (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) t)
            (signedPathLaw Q
              ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) t)) vΑψ 0 ∧
        (vΓψ : Z₁ × Z₂ → ℝ) =ᵐ[μ₁.prod μ₂]
          (fun z => ψ z.1 * (vΓ : Z₁ × Z₂ → ℝ) z) ∧
        (vΑψ : Z₁ × Z₂ → ℝ) =ᵐ[μ₁.prod μ₂]
          (fun z => ψ z.1 * (vΑ : Z₁ × Z₂ → ℝ) z)) := by
  have hResult := UnifiedSourceBumpReviewProposal.unified_source_bump_finite_derivative_branch
    (μ₁ := μ₁)
    (μ₂ := μ₂)
    (μW := μW)
    (M := M)
    (p := p)
    (q := q)
    (coupling := coupling)
    (P := P)
    (Q := Q)
    (normG := normG)
    (normK := normK)
    (hNormG := hNormG)
    (hNormK := hNormK)
    (hModG := hModG)
    (hModK := hModK)
    (γClass := γClass)
    (αClass := αClass)
    (valueγ := valueγ)
    (valueα := valueα)
    (hVersionΓ := fun A B f g hAd => (hOwner.raw A B f g hAd).1)
    (hVersionΑ := fun A B f g hAd => (hOwner.raw A B f g hAd).2.1)
    (hAnchor := hAnchor)
    (b₀ := b₀)
    (b₁ := b₁)
    (hDensity := hDensity)
    (r := r)
    (ct := ct)
    (L₁ := L₁)
    (L₂ := L₂)
    (hr := hr)
    (hct := hct)
    (hL₁ := hL₁)
    (hC2 := hC2)
    (hBounds := hBounds)
    (hConvex := hConvex)
    (d := d)
    (rmod := rmod)
    (hRaw := hRaw)
    (hMod := hMod)
    (ψ := ψ)
    (C := C)
    (hψ := hψ)
    (hCenter := hCenter)
  exact hResult

end Papers.GeneralFunctional.RawCommonVersionsProposal

end KeyConsumerPart1

