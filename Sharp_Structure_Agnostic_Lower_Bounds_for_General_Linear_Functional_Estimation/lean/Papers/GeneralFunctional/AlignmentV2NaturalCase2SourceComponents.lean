module

public import Papers.GeneralFunctional.GeneralFeasibleBumpReviewProposal
public import Papers.GeneralFunctional.Helpers.PresentationBridges
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Papers.GeneralFunctional.LawInvariantComponents
public import Papers.GeneralFunctional.Helpers.TargetRegularity
public import Papers.GeneralFunctional.Helpers.Representation
public import Papers.GeneralFunctional.ParametricPathComponents
public import Papers.GeneralFunctional.Helpers.Alternatives
public import Papers.GeneralFunctional.BumpPresentationComponents
public import Papers.GeneralFunctional.Helpers.Risk
public import Papers.GeneralFunctional.FixedKernelLowerSourceComponents
public import Papers.GeneralFunctional.AECase2RiskComponents
public import Papers.GeneralFunctional.AlignmentV2NaturalMainComponents
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.Ext
public import Mathlib.Tactic.SplitIfs

/-!
# Saved natural Case 2 endpoints

The existing interfaces and proofs remain available for compatibility.
The source quadratic-gap binding now uses the four-direction interface.
-/

@[expose] public section

section PublicCase2Part0



section NaturalMainPart0



section CommonCase1Part2


open MeasureTheory Filter
open scoped ENNReal
namespace Papers.GeneralFunctional.RawCommonVersionsProposal


section Reference
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (phat p0 : (Z₁ × Z₂) × W → ℝ) (qhat q0 : Z₁ × Z₂ → ℝ) (r : ℝ)
  (hp : p0 =ᵐ[((μ₁.prod μ₂).prod μW)] phat) (hq : q0 =ᵐ[μ₁.prod μ₂] qhat)

include hp hq




variable (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)









end Reference

end Papers.GeneralFunctional.RawCommonVersionsProposal

end CommonCase1Part2

end NaturalMainPart0

end PublicCase2Part0


section PublicCase2Part1

open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.NaturalCase2PublicProposal
open RawCommonVersionsProposal

/-- Use [the slicing reference measure](hyp:μ₁), [the second-coordinate reference measure](hyp:μ₂), [the outcome reference measure](hyp:μW), [the raw training slice class](hyp:M), [the candidate law-pair model](hyp:model), [the training anchor law](hyp:Phat), [the target anchor law](hyp:Qhat), [the original training anchor density](hyp:pSource), [the original target anchor density](hyp:qSource), [the training signed-direction size function](hyp:normG), [the target signed-direction size function](hyp:normK), [the original paired source direction](hyp:e₀), [the two-law target functional](hyp:χ), [the raw target slice functional](hyp:Φ), [the regression family](hyp:γ), [the auxiliary family](hyp:α), [the raw auxiliary slice evaluator](hyp:valueα), [the two nuisance derivative constants and anchor density floor](hyp:L₁,L₂,b₀). [The family data fix common admissible anchor versions and a finite norm-at-most-one direction agreeing almost everywhere with the original normalized e₀, preserve its nonzero diagonal curvature, and give a positive threshold and a constructor for every positive caller cap below it, all five-balanced partitions, radii and signs, retaining certified original-law alternatives, auxiliary invariance and fitted-class membership](goal). -/
structure NaturalCase2SourceFamily
    {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (pSource : (Z₁ × Z₂) × W → ℝ) (qSource : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (e₀ : RawDirection (Z₁ × Z₂) W)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
    (γ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
    (α : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (L₁ L₂ b₀ : ℝ) where
  p0 : (Z₁ × Z₂) × W → ℝ
  q0 : Z₁ × Z₂ → ℝ
  p0_ae : p0 =ᵐ[((μ₁.prod μ₂).prod μW)] pSource
  q0_ae : q0 =ᵐ[μ₁.prod μ₂] qSource
  anchor_admissible : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat p0 q0
  direction : RawDirection (Z₁ × Z₂) W
  direction_training_ae : direction.1 =ᵐ[((μ₁.prod μ₂).prod μW)]
    (normalizedRawDirection μ₁ μ₂ μW normG normK e₀).1
  direction_target_ae : direction.2 =ᵐ[μ₁.prod μ₂]
    (normalizedRawDirection μ₁ μ₂ μW normG normK e₀).2
  finite : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK direction
  norm_one : rawDirectionNorm μ₁ μ₂ μW normG normK direction ≤ 1
  curvature_ne : targetSecondRaw μ₁ μ₂ μW Phat Qhat χ direction direction ≠ 0 -- @realizes I_3(nonzero actual normalized-direction curvature equal to the source curvature)
  curvature_source_eq : targetSecondRaw μ₁ μ₂ μW Phat Qhat χ direction direction =
    targetSecondRaw μ₁ μ₂ μW Phat Qhat χ
      (normalizedRawDirection μ₁ μ₂ μW normG normK e₀) (normalizedRawDirection μ₁ μ₂ μW normG normK e₀)
  threshold : ℝ
  threshold_pos : 0 < threshold
  threshold_one : threshold ≤ 1
  threshold_density : threshold ≤ b₀/4
  build : ∀ τ : ℝ, 0 < τ → τ ≤ threshold → -- @realizes t_0(every sufficiently small strictly positive caller cap, independent of sample size)
    ∀ m : ℕ, ∀ hm : 0 < m, ∀ B : Fin m × Bool → Set Z₁, ∀ hB : Definitions.IsPairedPartition B,
    (∀ f ∈ ({p0,direction.1} : Set (((Z₁ × Z₂) × W) → ℝ)), ∀ j,
      (∫ o in {o | o.1.1 ∈ B j}, f o ∂(μ₁.prod μ₂).prod μW) = ((2*m : ℕ) : ℝ)⁻¹*∫ o, f o ∂(μ₁.prod μ₂).prod μW) →
    (∀ f ∈ ({q0,direction.2} : Set ((Z₁ × Z₂) → ℝ)), ∀ j,
      (∫ z in {z | z.1 ∈ B j}, f z ∂μ₁.prod μ₂) = ((2*m : ℕ) : ℝ)⁻¹*∫ z, f z ∂μ₁.prod μ₂) →
    (∀ j, (∫ z₁ in B j, sliceTargetFirst Φ p0 q0 direction z₁ ∂μ₁) = ((2*m : ℕ) : ℝ)⁻¹*∫ z₁, sliceTargetFirst Φ p0 q0 direction z₁ ∂μ₁) →
    ∀ εγ εα : ℝ≥0, ∀ signs : Fin m → Bool,
    {A : FixedKernelLowerRebased.CertifiedCase2AlternativesDraft.CertifiedCase2Alternative
      μ₁ μ₂ μW M model Phat Qhat p0 q0 χ direction (Definitions.GeneralPairedBump m hm B hB signs) εγ L₁ L₂ τ //
      (let ψ := Definitions.GeneralPairedBump m hm B hB signs
       let t := min ((εγ : ℝ)/(8*(L₁+L₂+1))) τ
       rawAlpha valueα (Definitions.affineDensity p0 (modulateRaw ψ direction).1 t)
         (Definitions.affineDensity q0 (modulateRaw ψ direction).2 t) =ᵐ[μ₁.prod μ₂] rawAlpha valueα p0 q0) ∧
      A.laws ∈ fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) εγ εα}

end Papers.GeneralFunctional.NaturalCase2PublicProposal

end PublicCase2Part1


section PublicCase2Part2

open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.NaturalCase2PublicProposal
open RawCommonVersionsProposal Case1RiskComponents
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityTheory.Kernel (Z₁ × Z₂) W)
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
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


/-- Use [the represented anchor laws and their admissible raw slices](hyp:h_anchor), [the training direction-size axioms](hyp:h_normG), [the target direction-size axioms](hyp:h_normK), [the integrable training-density bounded-modulation inequality](hyp:h_normModG), [the integrable target-density bounded-modulation inequality](hyp:h_normModK), [the represented anchor densities and their common positive lower and upper bounds](hyp:h_density), [the positive density/path radii and regularity constants](hyp:h_neighborhood), [the first and mixed second nuisance differentiability with linear derivative maps](hyp:h_nuisanceC2), [the uniform first and second nuisance derivative bounds](hyp:h_nuisanceBounds), [the quadratic nuisance Taylor remainder bounds](hyp:h_remainder), [the nuisance first-derivative variation bound](hyp:h_change), [the target first and mixed second path differentiability](hyp:h_targetC2), [the bilinear target Hessian and its variation bound](hyp:h_hessian), [the order-ten nondegeneracy of the slicing reference](hyp:h_nontrivial), [convexity and integrability of the raw slice class](hyp:h_convex), [the global-to-fibre nuisance-class dependence](hyp:h_slice), [the fixed-kernel score derivative, dense moment-domain and population-L2 Riesz identities](hyp:h_riesz), [absolute integrability of the source moments, Riesz products and cross-law score differences](hyp:h_integrable), [the target identity as an integrable slice integral](hyp:h_representation), [the local integrable envelopes justifying first and mixed differentiation of that slice integral](hyp:h_dominated), [the finite feasible source directions at the anchor](hyp:h_directions), [the statistical law-class nuisance invariances](hyp:h_invariant), [law-level centered modulated rectangles in the original model](hyp:h_rectangle), [nonzero mixed target curvatures](hyp:h_mixed), [the finite feasible parametric direction with nonzero first target derivative](hyp:h_parametric), [one complete common-presentation owner retaining global and fibre L2-version compatibility](hyp:h_owner), [the quantile level strictly between one half and one](hyp:h_quantile), [positivity of the parametric floor coefficient](hyp:h_floorConstant), [positive-radius centered modulation paths for the four directions and the parametric direction](hyp:h_modulation), [nonzero diagonal target curvature in the auxiliary-invariant direction](hyp:hpure). [The natural-law source assumptions construct actual coherent Case2 family data, choosing the common anchor and normalized-direction versions before all caller caps, partitions and signs; the family supplies every sufficiently small positive caller cap with the original five balances and unchanged fitted class](goal). -/
-- Saved legacy API; its statement and proof remain available for interface comparison.
-- keep: Earlier natural-law Case2 alternative-family construction retained alongside
-- the later physical law-owner interfaces.
noncomputable def SourceCase2AlternativesNaturalLaw
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p Phat) (q Qhat) b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p Phat) (q Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : LawInvariantComponents.LawInvariantDirections μ₁ μ₂ μW Phat Qhat γClass αClass d₀ e₀ ct)
    (h_rectangle : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : SourceOwnerComplete μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)

    (hpure : Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀)
 : NaturalCase2SourceFamily μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
      normG normK e₀ χ Φ γ α valueα L₁ L₂ b₀ := by
  classical
  have hOwnerLegacy := sourceOwnerComplete_to_legacy μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q h_owner
  have hLowerRiesz := FixedKernelLowerConsumerProposal.fixed_source_riesz_to_lower
    μW model p κ γ α νm νρ m₁ ρ domain h_riesz
  let C := commonMainLawPresentation μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
  let c := ct/4
  have hct : 0 < ct := h_directions.1
  have hc : 0 < c := by dsimp [c]; positivity
  have hcc : c ≤ ct := by dsimp [c]; linarith
  have hDensityNew := anchorDensityBounds_of_ae ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    Phat Qhat (p Phat) C.p0 (q Qhat) C.q0 b₀ b₁ h_density
    C.anchor_admissible.2.1 C.anchor_admissible.2.2.1 C.p0_ae C.q0_ae
  have hNeighborhoodNew : Assumptions.RegularityNeighborhood r c L₁ L₂ Lχ₂ Lχ₃ :=
    ⟨h_neighborhood.1,hc,h_neighborhood.2.2⟩
  have hC2New := Eq.mpr (nuisanceTwiceDifferentiable_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK valueγ valueα) h_nuisanceC2
  have hBoundsNew := Eq.mpr (nuisanceDerivativesBounded_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK Phat valueγ valueα L₁ L₂) h_nuisanceBounds
  have hTaylorAnchor := Eq.mpr (nuisanceTaylorRemainders_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK Phat valueγ valueα ct L₂) h_remainder
  have hTaylorNew := MainRateComponents.nuisance_taylor_shrink_ct μ₁ μ₂ μW M model
    C.p0 C.q0 normG normK r c ct Phat valueγ valueα L₂ hcc hTaylorAnchor
  have hChangeAnchor := Eq.mpr (firstDerivativeChanges_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK Phat valueγ valueα ct L₁) h_change
  have hChangeNew := MainRateComponents.first_change_shrink_ct μ₁ μ₂ μW M model
    C.p0 C.q0 normG normK r c ct Phat valueγ valueα L₁ hcc hChangeAnchor
  have hTargetNew := Eq.mpr (targetTwiceDifferentiable_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK χ) h_targetC2
  have hHessianAnchor := Eq.mpr (targetHessianBounds_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK χ ct Lχ₂ Lχ₃) h_hessian
  have hHessianNew := MainRateComponents.target_hessian_shrink_ct μ₁ μ₂ μW M model
    C.p0 C.q0 normG normK r c ct χ Lχ₂ Lχ₃ hcc hHessianAnchor
  have hDominatedNew := Eq.mpr (sliceDifferentiationUnderIntegral_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK Φ) h_dominated
  have hDirectionsNew := commonMain_directions μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
  have hInvariantNew := commonMain_raw_invariance μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
    γClass αClass Γγ Γα valueγ valueα hOwnerLegacy h_invariant
  have hRectangleNew := commonMain_rectangles μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
  have hMixedNew := commonMain_mixed_curvature μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle χ h_mixed
  have hModulationNew := commonMain_modulation μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle dc h_modulation
  have hG2 : (C.e 2).1 =ᵐ[((μ₁.prod μ₂).prod μW)] e₀.1 := by
    simpa [mainFourDirections] using (C.e_ae 2).1
  have hK2 : (C.e 2).2 =ᵐ[μ₁.prod μ₂] e₀.2 := by
    simpa [mainFourDirections] using (C.e_ae 2).2
  have hPureNew : Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ (C.e 2) := by
    change targetSecondRaw μ₁ μ₂ μW Phat Qhat χ (C.e 2) (C.e 2) ≠ 0
    rw [targetSecondRaw_congr_ae μ₁ μ₂ μW Phat Qhat χ e₀ e₀ (C.e 2) (C.e 2) hG2 hK2 hG2 hK2]
    exact hpure
  have hFactory := GenericAnchorCase2CertifiedFactory
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (d₀ := C.e 0) (d₁ := C.e 1) (e₀ := C.e 2) (e₁ := C.e 3) (dc := dc)
    (r := r) (ct := c) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (b₀ := b₀) (b₁ := b₁) (cmin := cmin) (ξ := ξ) (p0 := C.p0) (q0 := C.q0)
    C.anchor_admissible h_normG h_normK h_normModG h_normModK hDensityNew hNeighborhoodNew
    hC2New hBoundsNew hTaylorNew hChangeNew hTargetNew hHessianNew h_nontrivial h_convex
    h_slice hLowerRiesz h_integrable h_representation hDominatedNew hDirectionsNew hInvariantNew
    hRectangleNew hMixedNew h_parametric hOwnerLegacy h_quantile h_floorConstant hModulationNew hPureNew
  let d := normalizedRawDirection μ₁ μ₂ μW normG normK (C.e 2)
  have hNormAE := normalizedRawDirection_congr_ae μ₁ μ₂ μW normG normK e₀ (C.e 2) hG2 hK2
  have hFinite := Case1FeasibilityComponents.normalized_finite μ₁ μ₂ μW normG normK h_normG h_normK (C.e 2)
    (hDirectionsNew.2 (C.e 2) (by
      change C.e 2 ∈ ({C.e 0,C.e 1,C.e 2,C.e 3} : Set (RawDirection (Z₁ × Z₂) W))
      simp)).1
  have hNorm := Case1FeasibilityComponents.normalized_raw_norm_le_one μ₁ μ₂ μW normG normK h_normG h_normK (C.e 2)
  have hCurvature := Case1RiskComponents.normalized_mixed_nonzero μ₁ μ₂ μW normG normK Phat Qhat χ (C.e 2) (C.e 2) hPureNew
  let threshold := Classical.choose hFactory
  have hProperties := Classical.choose_spec hFactory
  exact {
    p0 := C.p0
    q0 := C.q0
    p0_ae := C.p0_ae
    q0_ae := C.q0_ae
    anchor_admissible := C.anchor_admissible
    direction := d
    direction_training_ae := hNormAE.1
    direction_target_ae := hNormAE.2
    finite := hFinite
    norm_one := hNorm
    curvature_ne := hCurvature
    curvature_source_eq := targetSecondRaw_congr_ae μ₁ μ₂ μW Phat Qhat χ
      (normalizedRawDirection μ₁ μ₂ μW normG normK e₀) (normalizedRawDirection μ₁ μ₂ μW normG normK e₀)
      d d hNormAE.1 hNormAE.2 hNormAE.1 hNormAE.2
    threshold := threshold
    threshold_pos := hProperties.1
    threshold_one := hProperties.2.1
    threshold_density := hProperties.2.2.1
    build := fun τ hτ hτcap m hm B hB hTraining hTarget hSlice εγ εα signs =>
      Classical.choice (hProperties.2.2.2 τ hτ hτcap m hm B hB hTraining hTarget hSlice εγ εα signs) }

end Papers.GeneralFunctional.NaturalCase2PublicProposal

end PublicCase2Part2


section PublicCase2Part3

open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.NaturalCase2PublicProposal
open RawCommonVersionsProposal Case1RiskComponents
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityTheory.Kernel (Z₁ × Z₂) W)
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
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- SourceCase2QuadraticGapNaturalLaw in AlignmentV2NaturalCase2SourceComponents;
-- retain the existing proof/interface under the explicit old-proof preservation
-- instruction, without asserting current reachability.
/-- Use [the represented anchor laws and their admissible raw slices](hyp:h_anchor), [the training direction-size axioms](hyp:h_normG), [the target direction-size axioms](hyp:h_normK), [the integrable training-density bounded-modulation inequality](hyp:h_normModG), [the integrable target-density bounded-modulation inequality](hyp:h_normModK), [the represented anchor densities and their common positive lower and upper bounds](hyp:h_density), [the positive density/path radii and regularity constants](hyp:h_neighborhood), [the first and mixed second nuisance differentiability with linear derivative maps](hyp:h_nuisanceC2), [the uniform first and second nuisance derivative bounds](hyp:h_nuisanceBounds), [the quadratic nuisance Taylor remainder bounds](hyp:h_remainder), [the nuisance first-derivative variation bound](hyp:h_change), [the target first and mixed second path differentiability](hyp:h_targetC2), [the bilinear target Hessian and its variation bound](hyp:h_hessian), [the order-ten nondegeneracy of the slicing reference](hyp:h_nontrivial), [convexity and integrability of the raw slice class](hyp:h_convex), [the global-to-fibre nuisance-class dependence](hyp:h_slice), [the fixed-kernel score derivative, dense moment-domain and population-L2 Riesz identities](hyp:h_riesz), [absolute integrability of the source moments, Riesz products and cross-law score differences](hyp:h_integrable), [the target identity as an integrable slice integral](hyp:h_representation), [the local integrable envelopes justifying first and mixed differentiation of that slice integral](hyp:h_dominated), [the finite feasible source directions at the anchor](hyp:h_directions), [law-level centered modulated rectangles in the original model](hyp:h_rectangle), [nonzero mixed target curvatures](hyp:h_mixed), [the finite feasible parametric direction with nonzero first target derivative](hyp:h_parametric), [one complete common-presentation owner retaining global and fibre L2-version compatibility](hyp:h_owner), [the quantile level strictly between one half and one](hyp:h_quantile), [positivity of the parametric floor coefficient](hyp:h_floorConstant), [positive-radius centered modulation paths for the four directions and the parametric direction](hyp:h_modulation), [nonzero diagonal target curvature in the auxiliary-invariant direction](hyp:hpure). [There is a positive threshold before all caller caps, partitions, radii and signs, such that every positive cap below it gives the signed quadratic target gap at least |I| t²/4 for the actual original normalized-e₀ alternatives, where t is the capped regression-radius time and I is that original direction’s diagonal target curvature](goal). -/
lemma SourceCase2QuadraticGapNaturalLaw
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p Phat) (q Qhat) b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p Phat) (q Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_rectangle : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : SourceOwnerComplete μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)

    (hpure : Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀)
 :
    let C := commonMainLawPresentation μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
      d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
    let d := normalizedRawDirection μ₁ μ₂ μW normG normK (C.e 2)
    let sourceD := normalizedRawDirection μ₁ μ₂ μW normG normK e₀
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ sourceD sourceD
    ∃ threshold : ℝ, 0 < threshold ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ threshold →
    ∀ m : ℕ, ∀ hm : 0 < m, ∀ B : Fin m × Bool → Set Z₁, ∀ hB : Definitions.IsPairedPartition B,
    (∀ f ∈ ({C.p0,d.1} : Set (((Z₁ × Z₂) × W) → ℝ)), ∀ j,
      (∫ o in {o | o.1.1 ∈ B j}, f o ∂(μ₁.prod μ₂).prod μW) = ((2*m : ℕ) : ℝ)⁻¹*∫ o, f o ∂(μ₁.prod μ₂).prod μW) →
    (∀ f ∈ ({C.q0,d.2} : Set ((Z₁ × Z₂) → ℝ)), ∀ j,
      (∫ z in {z | z.1 ∈ B j}, f z ∂μ₁.prod μ₂) = ((2*m : ℕ) : ℝ)⁻¹*∫ z, f z ∂μ₁.prod μ₂) →
    (∀ j, (∫ z₁ in B j, sliceTargetFirst Φ C.p0 C.q0 d z₁ ∂μ₁) = ((2*m : ℕ) : ℝ)⁻¹*∫ z₁, sliceTargetFirst Φ C.p0 C.q0 d z₁ ∂μ₁) →
    ∀ εγ : ℝ≥0, ∀ signs : Fin m → Bool,
      let ψ := Definitions.GeneralPairedBump m hm B hB signs
      let t := min ((εγ : ℝ)/(8*(L₁+L₂+1))) τ
      let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat sourceD sourceD ψ t 0
      Real.sign I*(χ PQ.1 PQ.2-χ Phat Qhat) ≥ |I| *t^2/4 := by
  classical
  have hOwnerLegacy := sourceOwnerComplete_to_legacy μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q h_owner
  have hLowerRiesz := FixedKernelLowerConsumerProposal.fixed_source_riesz_to_lower
    μW model p κ γ α νm νρ m₁ ρ domain h_riesz
  let C := commonMainLawPresentation μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
  let c := ct/4
  have hct : 0 < ct := h_directions.1
  have hc : 0 < c := by dsimp [c]; positivity
  have hcc : c ≤ ct := by dsimp [c]; linarith
  have hDensityNew := anchorDensityBounds_of_ae ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    Phat Qhat (p Phat) C.p0 (q Qhat) C.q0 b₀ b₁ h_density
    C.anchor_admissible.2.1 C.anchor_admissible.2.2.1 C.p0_ae C.q0_ae
  have hNeighborhoodNew : Assumptions.RegularityNeighborhood r c L₁ L₂ Lχ₂ Lχ₃ :=
    ⟨h_neighborhood.1,hc,h_neighborhood.2.2⟩
  have hC2New := Eq.mpr (nuisanceTwiceDifferentiable_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK valueγ valueα) h_nuisanceC2
  have hBoundsNew := Eq.mpr (nuisanceDerivativesBounded_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK Phat valueγ valueα L₁ L₂) h_nuisanceBounds
  have hTaylorAnchor := Eq.mpr (nuisanceTaylorRemainders_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK Phat valueγ valueα ct L₂) h_remainder
  have hTaylorNew := MainRateComponents.nuisance_taylor_shrink_ct μ₁ μ₂ μW M model
    C.p0 C.q0 normG normK r c ct Phat valueγ valueα L₂ hcc hTaylorAnchor
  have hChangeAnchor := Eq.mpr (firstDerivativeChanges_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK Phat valueγ valueα ct L₁) h_change
  have hChangeNew := MainRateComponents.first_change_shrink_ct μ₁ μ₂ μW M model
    C.p0 C.q0 normG normK r c ct Phat valueγ valueα L₁ hcc hChangeAnchor
  have hTargetNew := Eq.mpr (targetTwiceDifferentiable_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK χ) h_targetC2
  have hHessianAnchor := Eq.mpr (targetHessianBounds_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK χ ct Lχ₂ Lχ₃) h_hessian
  have hHessianNew := MainRateComponents.target_hessian_shrink_ct μ₁ μ₂ μW M model
    C.p0 C.q0 normG normK r c ct χ Lχ₂ Lχ₃ hcc hHessianAnchor
  have hDominatedNew := Eq.mpr (sliceDifferentiationUnderIntegral_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK Φ) h_dominated
  have hDirectionsNew := commonMain_directions μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
  have hRectangleNew := commonMain_rectangles μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
  have hMixedNew := commonMain_mixed_curvature μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle χ h_mixed
  have hModulationNew := commonMain_modulation μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle dc h_modulation
  have hG2 : (C.e 2).1 =ᵐ[((μ₁.prod μ₂).prod μW)] e₀.1 := by
    simpa [mainFourDirections] using (C.e_ae 2).1
  have hK2 : (C.e 2).2 =ᵐ[μ₁.prod μ₂] e₀.2 := by
    simpa [mainFourDirections] using (C.e_ae 2).2
  have hPureNew : Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ (C.e 2) := by
    change targetSecondRaw μ₁ μ₂ μW Phat Qhat χ (C.e 2) (C.e 2) ≠ 0
    rw [targetSecondRaw_congr_ae μ₁ μ₂ μW Phat Qhat χ e₀ e₀ (C.e 2) (C.e 2) hG2 hK2 hG2 hK2]
    exact hpure
  obtain ⟨gapCap,hGapCap,hGap⟩ := GenericAnchorCase2QuadraticGap
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (d₀ := C.e 0) (d₁ := C.e 1) (e₀ := C.e 2) (e₁ := C.e 3) (dc := dc)
    (r := r) (ct := c) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (b₀ := b₀) (b₁ := b₁) (cmin := cmin) (ξ := ξ) (p0 := C.p0) (q0 := C.q0)
    C.anchor_admissible h_normG h_normK h_normModG h_normModK hDensityNew hNeighborhoodNew
    hC2New hBoundsNew hTaylorNew hChangeNew hTargetNew hHessianNew h_nontrivial h_convex
    h_slice hLowerRiesz h_integrable h_representation hDominatedNew hDirectionsNew
    hRectangleNew hMixedNew h_parametric hOwnerLegacy h_quantile h_floorConstant hModulationNew hPureNew
  dsimp only
  refine ⟨gapCap,hGapCap,?_⟩
  intro τ hτ hτcap m hm B hB hTraining hTarget hSlice εγ signs
  let Cη := 8*(L₁+L₂+1)
  have hCη : 0 < Cη := by
    dsimp only [Cη]
    have hL₁ := h_neighborhood.2.2.1
    have hL₂ := h_neighborhood.2.2.2.1
    positivity
  let t := min ((εγ : ℝ)/Cη) τ
  have ht : 0 ≤ t := le_min (div_nonneg εγ.coe_nonneg hCη.le) hτ.le
  let εold : ℝ≥0 := ⟨Cη*t,mul_nonneg hCη.le ht⟩
  have hTime : min ((εold : ℝ)/(8*(L₁+L₂+1))) gapCap=t := by
    change min ((Cη*t)/Cη) gapCap=t
    rw [mul_div_cancel_left₀ _ (ne_of_gt hCη)]
    exact min_eq_left ((min_le_right _ _).trans hτcap)
  have h := hGap m hm B hB hTraining hTarget hSlice εold signs
  have hNormAE := normalizedRawDirection_congr_ae μ₁ μ₂ μW normG normK e₀ (C.e 2) hG2 hK2
  have hIeq := targetSecondRaw_congr_ae μ₁ μ₂ μW Phat Qhat χ
    (normalizedRawDirection μ₁ μ₂ μW normG normK e₀) (normalizedRawDirection μ₁ μ₂ μW normG normK e₀)
    (normalizedRawDirection μ₁ μ₂ μW normG normK (C.e 2)) (normalizedRawDirection μ₁ μ₂ μW normG normK (C.e 2))
    hNormAE.1 hNormAE.2 hNormAE.1 hNormAE.2
  have hLaws := rawAlternativeLaws_congr_ae μ₁ μ₂ μW Phat Qhat
    (normalizedRawDirection μ₁ μ₂ μW normG normK e₀) (normalizedRawDirection μ₁ μ₂ μW normG normK e₀)
    (normalizedRawDirection μ₁ μ₂ μW normG normK (C.e 2)) (normalizedRawDirection μ₁ μ₂ μW normG normK (C.e 2))
    hNormAE.1 hNormAE.2 hNormAE.1 hNormAE.2
    (Definitions.GeneralPairedBump m hm B hB signs) t 0
  simpa only [hTime,hIeq,hLaws] using h


set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
-- keep: Saved legacy endpoint retained for exact old-interface/proof comparison under
-- the explicit preservation instruction; no current production caller is claimed.
/-- Use [the represented anchor laws and their admissible raw slices](hyp:h_anchor), [the training direction-size axioms](hyp:h_normG), [the target direction-size axioms](hyp:h_normK), [the integrable training-density bounded-modulation inequality](hyp:h_normModG), [the integrable target-density bounded-modulation inequality](hyp:h_normModK), [the represented anchor densities and their common positive lower and upper bounds](hyp:h_density), [the positive density/path radii and regularity constants](hyp:h_neighborhood), [the first and mixed second nuisance differentiability with linear derivative maps](hyp:h_nuisanceC2), [the uniform first and second nuisance derivative bounds](hyp:h_nuisanceBounds), [the quadratic nuisance Taylor remainder bounds](hyp:h_remainder), [the nuisance first-derivative variation bound](hyp:h_change), [the target first and mixed second path differentiability](hyp:h_targetC2), [the bilinear target Hessian and its variation bound](hyp:h_hessian), [convexity and integrability of the raw slice class](hyp:h_convex), [the global-to-fibre nuisance-class dependence](hyp:h_slice), [the fixed-kernel score derivative, dense moment-domain and population-L2 Riesz identities](hyp:h_riesz), [absolute integrability of the source moments, Riesz products and cross-law score differences](hyp:h_integrable), [the target identity as an integrable slice integral](hyp:h_representation), [the local integrable envelopes justifying first and mixed differentiation of that slice integral](hyp:h_dominated), [the finite feasible source directions at the anchor](hyp:h_directions), [law-level centered modulated rectangles in the original model](hyp:h_rectangle), [nonzero mixed target curvatures](hyp:h_mixed), [the finite feasible parametric direction with nonzero first target derivative](hyp:h_parametric), [one complete common-presentation owner retaining global and fibre L2-version compatibility](hyp:h_owner), [the quantile level strictly between one half and one](hyp:h_quantile), [positivity of the parametric floor coefficient](hyp:h_floorConstant), [positive-radius centered modulation paths for the four directions and the parametric direction](hyp:h_modulation), [nonzero diagonal target curvature in the auxiliary-invariant direction](hyp:hpure). [There is a positive threshold before all caller caps, partitions, radii and signs, such that every positive cap below it gives the signed quadratic target gap at least |I| t²/4 for the actual original normalized-e₀ alternatives, where t is the capped regression-radius time and I is that original direction’s diagonal target curvature](goal). -/
lemma SourceCase2QuadraticGapFromPartition
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p Phat) (q Qhat) b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r valueγ valueα L₁ L₂)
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_rectangle : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : SourceOwnerComplete μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)

    (hpure : Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀)
 :
    let C := commonMainLawPresentation μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
      d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
    let d := normalizedRawDirection μ₁ μ₂ μW normG normK (C.e 2)
    let sourceD := normalizedRawDirection μ₁ μ₂ μW normG normK e₀
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ sourceD sourceD
    ∃ threshold : ℝ, 0 < threshold ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ threshold →
    ∀ m : ℕ, ∀ hm : 0 < m, ∀ B : Fin m × Bool → Set Z₁, ∀ hB : Definitions.IsPairedPartition B,
    (∀ f ∈ ({C.p0,d.1} : Set (((Z₁ × Z₂) × W) → ℝ)), ∀ j,
      (∫ o in {o | o.1.1 ∈ B j}, f o ∂(μ₁.prod μ₂).prod μW) = ((2*m : ℕ) : ℝ)⁻¹*∫ o, f o ∂(μ₁.prod μ₂).prod μW) →
    (∀ f ∈ ({C.q0,d.2} : Set ((Z₁ × Z₂) → ℝ)), ∀ j,
      (∫ z in {z | z.1 ∈ B j}, f z ∂μ₁.prod μ₂) = ((2*m : ℕ) : ℝ)⁻¹*∫ z, f z ∂μ₁.prod μ₂) →
    (∀ j, (∫ z₁ in B j, sliceTargetFirst Φ C.p0 C.q0 d z₁ ∂μ₁) = ((2*m : ℕ) : ℝ)⁻¹*∫ z₁, sliceTargetFirst Φ C.p0 C.q0 d z₁ ∂μ₁) →
    ∀ εγ : ℝ≥0, ∀ signs : Fin m → Bool,
      let ψ := Definitions.GeneralPairedBump m hm B hB signs
      let t := min ((εγ : ℝ)/(8*(L₁+L₂+1))) τ
      let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat sourceD sourceD ψ t 0
      Real.sign I*(χ PQ.1 PQ.2-χ Phat Qhat) ≥ |I| *t^2/4 := by
  classical
  have hOwnerLegacy := sourceOwnerComplete_to_legacy μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q h_owner
  have hLowerRiesz := FixedKernelLowerConsumerProposal.fixed_source_riesz_to_lower
    μW model p κ γ α νm νρ m₁ ρ domain h_riesz
  let C := commonMainLawPresentation μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
  let c := ct/4
  have hct : 0 < ct := h_directions.1
  have hc : 0 < c := by dsimp [c]; positivity
  have hcc : c ≤ ct := by dsimp [c]; linarith
  have hDensityNew := anchorDensityBounds_of_ae ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    Phat Qhat (p Phat) C.p0 (q Qhat) C.q0 b₀ b₁ h_density
    C.anchor_admissible.2.1 C.anchor_admissible.2.2.1 C.p0_ae C.q0_ae
  have hNeighborhoodNew : Assumptions.RegularityNeighborhood r c L₁ L₂ Lχ₂ Lχ₃ :=
    ⟨h_neighborhood.1,hc,h_neighborhood.2.2⟩
  have hC2New := Eq.mpr (nuisanceTwiceDifferentiable_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK valueγ valueα) h_nuisanceC2
  have hBoundsNew := Eq.mpr (nuisanceDerivativesBounded_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK Phat valueγ valueα L₁ L₂) h_nuisanceBounds
  have hTaylorAnchor := Eq.mpr (nuisanceTaylorRemainders_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK Phat valueγ valueα ct L₂) h_remainder
  have hTaylorNew := MainRateComponents.nuisance_taylor_shrink_ct μ₁ μ₂ μW M model
    C.p0 C.q0 normG normK r c ct Phat valueγ valueα L₂ hcc hTaylorAnchor
  have hChangeAnchor := Eq.mpr (firstDerivativeChanges_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK Phat valueγ valueα ct L₁) h_change
  have hChangeNew := MainRateComponents.first_change_shrink_ct μ₁ μ₂ μW M model
    C.p0 C.q0 normG normK r c ct Phat valueγ valueα L₁ hcc hChangeAnchor
  have hTargetNew := Eq.mpr (targetTwiceDifferentiable_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK χ) h_targetC2
  have hHessianAnchor := Eq.mpr (targetHessianBounds_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK χ ct Lχ₂ Lχ₃) h_hessian
  have hHessianNew := MainRateComponents.target_hessian_shrink_ct μ₁ μ₂ μW M model
    C.p0 C.q0 normG normK r c ct χ Lχ₂ Lχ₃ hcc hHessianAnchor
  have hDominatedNew := Eq.mpr (sliceDifferentiationUnderIntegral_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK Φ) h_dominated
  have hDirectionsNew := commonMain_directions μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
  have hRectangleNew := commonMain_rectangles μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
  have hMixedNew := commonMain_mixed_curvature μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle χ h_mixed
  have hModulationNew := commonMain_modulation μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle dc h_modulation
  have hG2 : (C.e 2).1 =ᵐ[((μ₁.prod μ₂).prod μW)] e₀.1 := by
    simpa [mainFourDirections] using (C.e_ae 2).1
  have hK2 : (C.e 2).2 =ᵐ[μ₁.prod μ₂] e₀.2 := by
    simpa [mainFourDirections] using (C.e_ae 2).2
  have hPureNew : Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ (C.e 2) := by
    change targetSecondRaw μ₁ μ₂ μW Phat Qhat χ (C.e 2) (C.e 2) ≠ 0
    rw [targetSecondRaw_congr_ae μ₁ μ₂ μW Phat Qhat χ e₀ e₀ (C.e 2) (C.e 2) hG2 hK2 hG2 hK2]
    exact hpure
  obtain ⟨gapCap,hGapCap,hGap⟩ := GenericAnchorCase2QuadraticGapFromPartition
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (d₀ := C.e 0) (d₁ := C.e 1) (e₀ := C.e 2) (e₁ := C.e 3) (dc := dc)
    (r := r) (ct := c) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (b₀ := b₀) (b₁ := b₁) (cmin := cmin) (ξ := ξ) (p0 := C.p0) (q0 := C.q0)
    C.anchor_admissible h_normG h_normK h_normModG h_normModK hDensityNew hNeighborhoodNew
    hC2New hBoundsNew hTaylorNew hChangeNew hTargetNew hHessianNew h_convex
    h_slice hLowerRiesz h_integrable h_representation hDominatedNew hDirectionsNew
    hRectangleNew hMixedNew h_parametric hOwnerLegacy h_quantile h_floorConstant hModulationNew hPureNew
  dsimp only
  refine ⟨gapCap,hGapCap,?_⟩
  intro τ hτ hτcap m hm B hB hTraining hTarget hSlice εγ signs
  let Cη := 8*(L₁+L₂+1)
  have hCη : 0 < Cη := by
    dsimp only [Cη]
    have hL₁ := h_neighborhood.2.2.1
    have hL₂ := h_neighborhood.2.2.2.1
    positivity
  let t := min ((εγ : ℝ)/Cη) τ
  have ht : 0 ≤ t := le_min (div_nonneg εγ.coe_nonneg hCη.le) hτ.le
  let εold : ℝ≥0 := ⟨Cη*t,mul_nonneg hCη.le ht⟩
  have hTime : min ((εold : ℝ)/(8*(L₁+L₂+1))) gapCap=t := by
    change min ((Cη*t)/Cη) gapCap=t
    rw [mul_div_cancel_left₀ _ (ne_of_gt hCη)]
    exact min_eq_left ((min_le_right _ _).trans hτcap)
  have h := hGap m hm B hB hTraining hTarget hSlice εold signs
  have hNormAE := normalizedRawDirection_congr_ae μ₁ μ₂ μW normG normK e₀ (C.e 2) hG2 hK2
  have hIeq := targetSecondRaw_congr_ae μ₁ μ₂ μW Phat Qhat χ
    (normalizedRawDirection μ₁ μ₂ μW normG normK e₀) (normalizedRawDirection μ₁ μ₂ μW normG normK e₀)
    (normalizedRawDirection μ₁ μ₂ μW normG normK (C.e 2)) (normalizedRawDirection μ₁ μ₂ μW normG normK (C.e 2))
    hNormAE.1 hNormAE.2 hNormAE.1 hNormAE.2
  have hLaws := rawAlternativeLaws_congr_ae μ₁ μ₂ μW Phat Qhat
    (normalizedRawDirection μ₁ μ₂ μW normG normK e₀) (normalizedRawDirection μ₁ μ₂ μW normG normK e₀)
    (normalizedRawDirection μ₁ μ₂ μW normG normK (C.e 2)) (normalizedRawDirection μ₁ μ₂ μW normG normK (C.e 2))
    hNormAE.1 hNormAE.2 hNormAE.1 hNormAE.2
    (Definitions.GeneralPairedBump m hm B hB signs) t 0
  simpa only [hTime,hIeq,hLaws] using h


end Papers.GeneralFunctional.NaturalCase2PublicProposal

end PublicCase2Part3


section PublicCase2Part4

open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.NaturalCase2PublicProposal
open RawCommonVersionsProposal
variable
    {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (pSource : (Z₁ × Z₂) × W → ℝ) (qSource : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (e₀ : RawDirection (Z₁ × Z₂) W)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
    (γ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
    (α : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (L₁ L₂ b₀ : ℝ)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- build_laws_eq_source in AlignmentV2NaturalCase2SourceComponents; retain the
-- existing proof/interface under the explicit old-proof preservation instruction,
-- without asserting current reachability.
/-- Use [positivity of the caller cap](hyp:hτ), [the caller cap no larger than the family threshold](hyp:hτcap), [positivity of the number of directions](hyp:hm), [the measurable disjoint covering paired-partition conditions](hyp:hB), [every cell carrying 1/(2m) of each training anchor-density and direction integral](hyp:hTraining), [every cell carrying 1/(2m) of each target anchor-density and direction integral](hyp:hTarget), [each cell carrying 1/(2m) of the total slice first-derivative integral](hyp:hSlice), [the nonnegative regression and auxiliary error radii](hyp:εγ,εα). [The probability-law pair returned by the family constructor equals the original two-step alternative law pair formed from normalized e₀ and the same paired bump and capped time, despite using common almost-everywhere density versions internally](goal). -/
lemma build_laws_eq_source (F : NaturalCase2SourceFamily μ₁ μ₂ μW M model Phat Qhat pSource qSource normG normK e₀ χ Φ γ α valueα L₁ L₂ b₀)
    (τ : ℝ) (hτ : 0 < τ) (hτcap : τ ≤ F.threshold)
    (m : ℕ) (hm : 0 < m) (B : Fin m × Bool → Set Z₁) (hB : Definitions.IsPairedPartition B)
    (hTraining : ∀ f ∈ ({F.p0,F.direction.1} : Set (((Z₁ × Z₂) × W) → ℝ)), ∀ j,
      (∫ o in {o | o.1.1 ∈ B j}, f o ∂(μ₁.prod μ₂).prod μW) = ((2*m : ℕ) : ℝ)⁻¹*∫ o, f o ∂(μ₁.prod μ₂).prod μW)
    (hTarget : ∀ f ∈ ({F.q0,F.direction.2} : Set ((Z₁ × Z₂) → ℝ)), ∀ j,
      (∫ z in {z | z.1 ∈ B j}, f z ∂μ₁.prod μ₂) = ((2*m : ℕ) : ℝ)⁻¹*∫ z, f z ∂μ₁.prod μ₂)
    (hSlice : ∀ j, (∫ z₁ in B j, sliceTargetFirst Φ F.p0 F.q0 F.direction z₁ ∂μ₁) = ((2*m : ℕ) : ℝ)⁻¹*∫ z₁, sliceTargetFirst Φ F.p0 F.q0 F.direction z₁ ∂μ₁)
    (εγ εα : ℝ≥0) (signs : Fin m → Bool) :
    (F.build τ hτ hτcap m hm B hB hTraining hTarget hSlice εγ εα signs).val.laws =
      rawAlternativeLaws μ₁ μ₂ μW Phat Qhat
        (normalizedRawDirection μ₁ μ₂ μW normG normK e₀) (normalizedRawDirection μ₁ μ₂ μW normG normK e₀)
        (Definitions.GeneralPairedBump m hm B hB signs) (min ((εγ : ℝ)/(8*(L₁+L₂+1))) τ) 0 := by
  rw [(F.build τ hτ hτcap m hm B hB hTraining hTarget hSlice εγ εα signs).val.laws_eq]
  exact rawAlternativeLaws_congr_ae μ₁ μ₂ μW Phat Qhat
    (normalizedRawDirection μ₁ μ₂ μW normG normK e₀) (normalizedRawDirection μ₁ μ₂ μW normG normK e₀)
    F.direction F.direction F.direction_training_ae F.direction_target_ae F.direction_training_ae F.direction_target_ae
    (Definitions.GeneralPairedBump m hm B hB signs) (min ((εγ : ℝ)/(8*(L₁+L₂+1))) τ) 0

end Papers.GeneralFunctional.NaturalCase2PublicProposal

end PublicCase2Part4

