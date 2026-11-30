module
public import Papers.GeneralFunctional.TargetDifferentialLawComponents
@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional
open Case1GapComponents TargetDifferentialComponents
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ)
  (ρ : ((Z₁ × Z₂) × W) → ℝ → ℝ)
  (νm : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (νρ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
  (domain : Set (Z₁ × Z₂ → ℝ))
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod
    μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
  (r ct L₁ L₂ Lχ₂ Lχ₃ cmin ξ : ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- [The complete first, mixed and diagonal target derivative formulas and the law-class invariant zero-curvature subcase hold for the original operators](goal). Assume [an admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG) and [the target direction-norm axioms](hyp:h_normK). Assume [the standing positive anchor density bounds](hyp:h_density), [positive neighborhood radii and smoothness constants](hyp:h_neighborhood) and [local L2 differentiability of both nuisance maps](hyp:h_nuisanceC2). Assume [the uniform nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor remainder bound](hyp:h_remainder) and [the first derivative-change bound](hyp:h_change). Assume [twice differentiability of the actual target](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian) and [convexity and integrability of the slice class](hyp:h_convex). Assume [the conditional-slice class factorization](hyp:h_slice), [the target-linked moment extensions and Riesz and score representations](hyp:h_riesz) and [integrability of the moments, scores and cross-law products](hyp:h_integrable). Assume [the integrated target slice formula](hyp:h_representation), [dominated differentiation of the target slices](hyp:h_dominated) and [selected nuisance versions on every admissible presentation](hyp:h_owner). -/
theorem Compute2ndOrderDifferentialLaw
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat))
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p Phat) (q
      Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p Phat) (q Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Assumptions.LinearRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)

    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)

    :
    let S := {d | LocalDirection μ₁ μ₂ μW M model (p Phat) (q Qhat)
      normG normK r Phat Qhat (p Phat) (q Qhat) d}
    (∀ d ∈ S,
      Assumptions.TargetDerivativeSupport μ₁ μ₂ Qhat (marginalDensity μW (p Phat)) {d} →
      targetFirstRaw μ₁ μ₂ μW Phat Qhat χ d =
        (extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f ∂(Qhat : Measure _))
          (l2First (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d)) +
        ∫ z, m₁ z (γ Phat) * d.2 z ∂μ₁.prod μ₂) ∧
    (∀ d ∈ S, ∀ e ∈ S,
      RegularRectangle μ₁ μ₂ μW M model (p Phat) (q Qhat) r Phat Qhat (p Phat) (q Qhat) d e →
      Assumptions.TargetDerivativeSupport μ₁ μ₂ Qhat (marginalDensity μW (p Phat)) {d, e} →
      targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d e =
        (extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f ∂(Qhat : Measure _))
          (l2Second (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d e)) +
        (extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f * d.2 z ∂μ₁.prod μ₂)
          (l2First (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) e)) +
        extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f * e.2 z ∂μ₁.prod μ₂)
          (l2First (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d)) ∧
    (∀ d ∈ S,
      RegularRectangle μ₁ μ₂ μW M model (p Phat) (q Qhat) r Phat Qhat (p Phat) (q Qhat) d d →
      Assumptions.TargetDerivativeSupport μ₁ μ₂ Qhat (marginalDensity μW (p Phat)) {d} →
      targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d =
        (extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f ∂(Qhat : Measure _))
          (l2Second (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d d)) +
        2 * (extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f * d.2 z ∂μ₁.prod μ₂)
          (l2First (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d))) ∧
    (∀ d ∈ S,
      (∀ t : ℝ, |t| ≤ ct → γClass (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t) = γClass Phat) →
      targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d = 0) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro d hd _hSupport
    exact Papers.GeneralFunctional.TargetDifferentialLawComponents.actual_target_first μ₁ μ₂ μW M p q coupling Phat Qhat normG normK m₁ ρ νm νρ domain γClass αClass Γγ Γα valueγ valueα Φ r ct L₁ L₂ Lχ₂ Lχ₃
      h_anchor h_normG h_normK h_density h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder
      h_change h_targetC2 h_hessian h_convex h_slice h_riesz h_integrable h_representation h_dominated h_owner d hd
  · intro d hd e he hReg _hSupport
    exact Papers.GeneralFunctional.TargetDifferentialLawComponents.actual_target_mixed μ₁ μ₂ μW M p q coupling Phat Qhat normG normK m₁ ρ νm νρ domain γClass αClass Γγ Γα valueγ valueα Φ r ct L₁ L₂ Lχ₂ Lχ₃
      h_anchor h_normG h_normK h_density h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder
      h_change h_targetC2 h_hessian h_convex h_slice h_riesz h_integrable h_representation h_dominated h_owner d hd e he hReg
  · intro d hd hReg _hSupport
    have h := Papers.GeneralFunctional.TargetDifferentialLawComponents.actual_target_mixed μ₁ μ₂ μW M p q coupling Phat Qhat normG normK m₁ ρ νm νρ domain γClass αClass Γγ Γα valueγ valueα Φ r ct L₁ L₂ Lχ₂ Lχ₃
      h_anchor h_normG h_normK h_density h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder
      h_change h_targetC2 h_hessian h_convex h_slice h_riesz h_integrable h_representation h_dominated h_owner d hd d hd hReg
    rw [h]
    ring
  · intro d hd hInv
    exact Papers.GeneralFunctional.TargetDifferentialLawComponents.invariant_target_diagonal_zero μ₁ μ₂ μW M p q coupling Phat Qhat normG normK m₁ ρ νm νρ domain γClass αClass Γγ Γα valueγ valueα Φ r ct L₁ L₂ Lχ₂ Lχ₃
      h_anchor h_normG h_normK h_density h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder
      h_change h_targetC2 h_hessian h_convex h_slice h_riesz h_integrable h_representation h_dominated h_owner d hd hInv
end Papers.GeneralFunctional
