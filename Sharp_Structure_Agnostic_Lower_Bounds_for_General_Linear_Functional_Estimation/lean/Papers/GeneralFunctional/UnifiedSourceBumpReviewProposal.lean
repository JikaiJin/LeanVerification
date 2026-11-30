module

public import Papers.GeneralFunctional.GeneralFeasibleBumpReviewProposal
public import Papers.GeneralFunctional.BumpLawComponents

/-!
# UnifiedSourceBumpReviewProposal

Existing source interfaces and checked proofs, exported through the module system.
-/

@[expose] public section

/-!
Unrestricted structural Bump conclusions, with finite T-norm required only for the statistical derivative implication. This component makes no derivative assertion for infinite T-norm directions.
-/

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.UnifiedSourceBumpReviewProposal

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- Fix [first-coordinate reference measure](hyp:μ₁), [second-coordinate reference measure](hyp:μ₂), [outcome reference measure](hyp:μW), [training slice class](hyp:M), [training density selector assigning a raw density to each training law](hyp:p), [target density selector assigning a raw density to each target law](hyp:q), [source law-pair coupling relation](hyp:coupling), [base training law](hyp:P), [base target law](hyp:Q), [training-direction norm function](hyp:normG), [target-direction norm function](hyp:normK), [law-indexed regression L2 classes](hyp:γClass), [law-indexed auxiliary L2 classes](hyp:αClass), [regression slice-value map](hyp:valueγ), [auxiliary slice-value map](hyp:valueα), [anchor lower density bound](hyp:b₀), [anchor upper density bound](hyp:b₁), [density-neighborhood cap](hyp:r), [standing path cap](hyp:ct), [first derivative-bound coefficient](hyp:L₁), [second derivative-bound coefficient](hyp:L₂), [raw joint direction](hyp:d), [modulation radius](hyp:rmod), [first-coordinate multiplier](hyp:ψ), [positive multiplier bound](hyp:C). Assume [the training norm vanishes at zero and only there, satisfies the triangle inequality and absolute scalar homogeneity, and dominates the density essential supremum for every integrable direction density](hyp:hNormG); [the target norm vanishes at zero and only there, satisfies the triangle inequality and absolute scalar homogeneity, and dominates the density essential supremum for every integrable direction density](hyp:hNormK); [multiplication by a measurable bounded first-coordinate coefficient increases the training direction norm by at most its pointwise bound](hyp:hModG); [multiplication by a measurable bounded first-coordinate coefficient increases the target direction norm by at most its pointwise bound](hyp:hModK); [on every admissible presentation, the raw regression is almost-everywhere strongly measurable, square integrable and represents the same regression L2 class](hyp:hVersionΓ); [on every admissible presentation, the raw auxiliary nuisance is almost-everywhere strongly measurable, square integrable and represents the same auxiliary L2 class](hyp:hVersionΑ); [membership of the anchor pair in the model, representation by its selected densities, and almost-everywhere admissibility and integrability of the selected slices](hyp:hAnchor); [the original positive lower and finite upper anchor density bounds](hyp:hDensity); [positivity of the density-neighborhood cap](hyp:hr); [positivity of the standing path cap](hyp:hct); [nonnegativity of the first derivative-bound coefficient](hyp:hL₁); [the existing standing L2 nuisance twice-differentiability with local L2 membership, first linearity and mixed bilinearity on its admitted finite-T domain](hyp:hC2); [at each regular base and admitted direction or rectangle, the sum of both nuisance first-derivative essential norms is bounded by L₁ times the direction norm, and the mixed-derivative sum by L₂ times both direction norms, using the anchor training marginal](hyp:hBounds); [convexity of the original training slice class](hyp:hConvex); [measurability and integrability of both raw direction components](hyp:hRaw); [the original feasible joint perturbation together with a positive rmod such that every measurable centered multiplier bounded by one gives model probability laws throughout |t| ≤ rmod](hyp:hMod); [measurability and the pointwise bound |ψ| ≤ C with C positive](hyp:hψ); [zero total mass of both modulated signed measures](hyp:hCenter). Then [the general feasible perturbation, full-radius actual laws with density and distance certificates, and compatible density and nuisance versions all hold; additionally, if this direction has finite T norm, both original and modulated actual-law L2 curves have genuine derivatives satisfying the almost-everywhere multiplier identities. The derivative branch is derived from the existing finite-domain law theorem; no infinite-T derivative assertion follows](goal). -/
lemma unified_source_bump_finite_derivative_branch
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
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
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hVersionΓ : ∀ A B f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M
      (feasibleModel μ₁ μ₂ μW M p q coupling) A B f g →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂)
        (γClass A) (rawGamma valueγ f g))
    (hVersionΑ : ∀ A B f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M
      (feasibleModel μ₁ μ₂ μW M p q coupling) A B f g →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂)
        (αClass A B) (rawAlpha valueα f g))
    (hAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M
      (feasibleModel μ₁ μ₂ μW M p q coupling) P Q (p P) (q Q))
    (b₀ b₁ : ℝ)
    (hDensity : Assumptions.AnchorDensityBounds
      ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) P Q (p P) (q Q) b₀ b₁)
    (r ct L₁ L₂ : ℝ) (hr : 0 < r) (hct : 0 < ct) (hL₁ : 0 ≤ L₁)
    (hC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M
      (feasibleModel μ₁ μ₂ μW M p q coupling)
      (p P) (q Q) normG normK r valueγ valueα)
    (hBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M
      (feasibleModel μ₁ μ₂ μW M p q coupling) P
      (p P) (q Q) normG normK r valueγ valueα L₁ L₂)
    (hConvex : Convex ℝ M)
    (d : RawDirection (Z₁ × Z₂) W) (rmod : ℝ)
    (hRaw : Measurable d.1 ∧ Integrable d.1 ((μ₁.prod μ₂).prod μW) ∧
      Measurable d.2 ∧ Integrable d.2 (μ₁.prod μ₂))
    (hMod : Assumptions.BumpModulationClosure μ₁ μ₂ μW p q
      (feasibleModel μ₁ μ₂ μW M p q coupling) P Q d rmod)
    (ψ : Z₁ → ℝ) (C : ℝ) (hψ : Assumptions.BumpFunctionBounded ψ C)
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
  obtain ⟨hJoint,hPaths⟩ :=
    GeneralFeasibleBumpReviewProposal.original_path_prerequisites_without_TNorm
      μ₁ μ₂ μW M p q coupling P Q hAnchor d rmod hRaw hMod ψ C hψ hCenter
  have hPresent :=
    GeneralFeasibleBumpReviewProposal.full_compatible_presentations_without_TNorm
      μ₁ μ₂ μW M hConvex p q coupling P Q hAnchor d rmod hRaw hMod
  have hNuisance :=
    BumpPresentationComponents.Full.compatible_nuisance_versions_of_presentations
      μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling)
      P Q (p P) (q Q) d rmod γClass αClass valueγ valueα
      hVersionΓ hVersionΑ hPresent
  refine ⟨hJoint,hPaths,hPresent,hNuisance,?_⟩
  intro hFinite
  exact BumpLawComponents.source_law_derivative_modulation
    μ₁ μ₂ μW M p q coupling P Q normG normK hNormG hNormK hModG hModK
    γClass αClass r ct L₁ L₂ valueγ valueα hVersionΓ
    (fun A B f g hBase => hVersionΑ A B f g hBase.1) hAnchor
    b₀ b₁ hDensity hr hct hL₁ hC2 hBounds hConvex
    d hFinite rmod hMod ψ C hψ hCenter

end Papers.GeneralFunctional.UnifiedSourceBumpReviewProposal

#print axioms Papers.GeneralFunctional.UnifiedSourceBumpReviewProposal.unified_source_bump_finite_derivative_branch
