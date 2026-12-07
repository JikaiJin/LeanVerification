module

public import Papers.GeneralFunctional.Helpers.Alternatives
public import Papers.GeneralFunctional.Helpers.BumpedSlices
public import Papers.GeneralFunctional.Helpers.ModulationMeasures
public import Papers.GeneralFunctional.TargetDifferentialComponents

/-!
# Compute2ndOrderDifferential on the actual presented probability-law paths
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional

-- @env: S3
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


-- keep: Currently unused saved-checkpoint/API compatibility endpoint Compute2ndOrderDifferential in T21; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- With [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)`)](hyp:h_anchor); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μ₁.prod μ₂).prod μW)`](hyp:h_normG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μ₁.prod μ₂)`](hyp:h_normK); [density representations for both anchor laws with one common positive lower bound and finite upper bound almost everywhere](hyp:h_density); [strict positivity of the density radius, path radius and four derivative-control constants for `r ct L₁ L₂ Lχ₂ Lχ₃`](hyp:h_neighborhood); [L2 membership and genuine first and mixed second L2 path derivatives of both nuisances at every regular base, with linear first derivatives and separate linearity of second derivatives on admitted direction pairs](hyp:h_nuisanceC2); [bounds on the sums of both first-derivative essential norms by the first coefficient times direction size and both second-derivative essential norms by the second coefficient times the two direction sizes, under the fixed anchor marginal for `μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r valueγ valueα L₁ L₂`](hyp:h_nuisanceBounds); [a bound on the sum of both L2 Taylor remainders by the quadratic coefficient times squared time and squared direction size under the fixed anchor marginal for `μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r ct valueγ valueα L₂`](hyp:h_remainder); [an essential-norm bound on both nuisance first-derivative changes by the variation coefficient times absolute time and both direction sizes under the fixed anchor marginal for `μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r ct valueγ valueα L₁`](hyp:h_change); [actual first signed-law path derivatives on local directions and iterated mixed derivatives on admitted regular rectangles at every regular base for `μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK χ r`](hyp:h_targetC2); [a bilinear direction-size bound for the target Hessian and a path-change bound proportional to time and all three direction sizes for `μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK χ r ct Lχ₂ Lχ₃`](hyp:h_hessian); [the raw slice class is convex and every member is integrable under the product reference (`Assumptions.SliceClassConvex μ₂ μW M`)](hyp:h_convex); [selected raw slice values representing the fixed fibre L2 maps and agreeing with the global nuisance-class restrictions almost everywhere for `μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα`](hyp:h_slice); [a dense linear L2 domain containing the true regression, moment linearity, a measurable nonzero score derivative, the almost-everywhere auxiliary quotient, and an L2 representer of one continuous extension agreeing with domain moments for `μW model p γ α νm νρ m₁ ρ domain`](hyp:h_riesz); [absolute integrability of domain moments, their training Riesz products, true scores and every ordered cross-law auxiliary times score difference for `model γ α νm m₁ ρ domain`](hyp:h_integrable); [the target equals an integrable outer integral of the designated raw slice functional for every admissible presentation (`Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ`)](hyp:h_representation); [admitted finite-norm rectangles have local integrable envelopes for the slice integrand and its genuine first and mixed derivatives (`Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ`)](hyp:h_dominated); [one jointly selected tuple of four finite feasible directions and a feasible parametric direction, with positive common radius, pointwise nuisance invariance, two-step rectangles and nonzero mixed and parametric derivatives](hyp:h_directions); [selected versions of the global and fibre L2 nuisance classes at every admissible raw presentation and measurability at statistical density choices for `μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q`](hyp:h_owner), [For every admitted local direction with the stated derivative-support condition, the first target derivative is the continuous domain extension applied to the first L2 nuisance derivative plus the moment paired with the target-density direction. For each admitted regular direction pair with joint support, the mixed derivative is the extension applied to the second L2 nuisance derivative plus the two cross-pairings of first nuisance derivatives with the opposite target-density directions. On an admitted diagonal with derivative support this becomes the second-derivative term plus twice the cross-pairing. For every local direction in the pointwise regression-invariant subcase the diagonal target curvature is zero](goal). -/
theorem Compute2ndOrderDifferential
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
    (h_directions : Assumptions.MainDirectionsExist μ₁ μ₂ μW M model Phat Qhat p q
      (p Phat) (q Qhat) normG normK χ valueγ valueα)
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
      Assumptions.TargetInvariantSubcase (p Phat) ct valueγ d.1 →
      targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d = 0) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro d hd _hSupport
    exact TargetDifferentialComponents.actual_target_first μ₁ μ₂ μW M p q coupling Phat Qhat normG normK m₁ ρ νm νρ domain γClass αClass Γγ Γα valueγ valueα Φ r ct L₁ L₂ Lχ₂ Lχ₃
      h_anchor h_normG h_normK h_density h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder
      h_change h_targetC2 h_hessian h_convex h_slice h_riesz h_integrable h_representation h_dominated h_directions h_owner d hd
  · intro d hd e he hReg _hSupport
    exact TargetDifferentialComponents.actual_target_mixed μ₁ μ₂ μW M p q coupling Phat Qhat normG normK m₁ ρ νm νρ domain γClass αClass Γγ Γα valueγ valueα Φ r ct L₁ L₂ Lχ₂ Lχ₃
      h_anchor h_normG h_normK h_density h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder
      h_change h_targetC2 h_hessian h_convex h_slice h_riesz h_integrable h_representation h_dominated h_directions h_owner d hd e he hReg
  · intro d hd hReg _hSupport
    have h := TargetDifferentialComponents.actual_target_mixed μ₁ μ₂ μW M p q coupling Phat Qhat normG normK m₁ ρ νm νρ domain γClass αClass Γγ Γα valueγ valueα Φ r ct L₁ L₂ Lχ₂ Lχ₃
      h_anchor h_normG h_normK h_density h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder
      h_change h_targetC2 h_hessian h_convex h_slice h_riesz h_integrable h_representation h_dominated h_directions h_owner d hd d hd hReg
    rw [h]
    ring
  · intro d hd hInv
    exact TargetDifferentialComponents.invariant_target_diagonal_zero μ₁ μ₂ μW M p q coupling Phat Qhat normG normK m₁ ρ νm νρ domain γClass αClass Γγ Γα valueγ valueα Φ r ct L₁ L₂ Lχ₂ Lχ₃
      h_anchor h_normG h_normK h_density h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder
      h_change h_targetC2 h_hessian h_convex h_slice h_riesz h_integrable h_representation h_dominated h_directions h_owner d hd hInv

end Papers.GeneralFunctional
