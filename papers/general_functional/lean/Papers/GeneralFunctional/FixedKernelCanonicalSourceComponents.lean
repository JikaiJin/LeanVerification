module

public import Papers.GeneralFunctional.LawMixedBias
public import Papers.GeneralFunctional.LawMain
public import Papers.GeneralFunctional.RieszMomentComponents
public import Papers.GeneralFunctional.GeneralUpperBiasComponents
public import Papers.GeneralFunctional.UpperQuantileComponents
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Papers.GeneralFunctional.AffineScoreComponents
public import Papers.GeneralFunctional.TargetDifferentialComponents
public import Papers.GeneralFunctional.TargetDifferentialLawComponents
public import Papers.GeneralFunctional.PartitionGapScopeComponents
public import Papers.GeneralFunctional.AECase2RiskComponents
public import Papers.GeneralFunctional.CertifiedCase2AlternativesDraft
public import Papers.GeneralFunctional.Case2SourceInvariantBindingDraft
public import Papers.GeneralFunctional.AECase1FeasibilityComponents
public import Papers.GeneralFunctional.AECase1GapComponents
public import Papers.GeneralFunctional.AECase1HellingerComponents
public import Papers.GeneralFunctional.AECase1RateComponents
public import Papers.GeneralFunctional.CaseRadiusScopeComponents
public import Papers.GeneralFunctional.T21
public import Papers.GeneralFunctional.TargetDifferentialLaw
public import Papers.GeneralFunctional.Helpers.Case1Feasibility
public import Papers.GeneralFunctional.Helpers.Case1Gap
public import Papers.GeneralFunctional.Helpers.Case1Hellinger
public import Papers.GeneralFunctional.Helpers.Case1Risk
public import Papers.GeneralFunctional.Helpers.Case2Gap
public import Papers.GeneralFunctional.Helpers.Case2Risk
public import Papers.GeneralFunctional.AffineAxisComponents
public import Papers.GeneralFunctional.AffineCase2GapComponents
public import Papers.GeneralFunctional.AffineCase2TestingComponents
public import Papers.GeneralFunctional.AffineCase2RateComponents
public import Papers.GeneralFunctional.AEAffineAxisComponents
public import Papers.GeneralFunctional.AEAffineCase2FeasibilityComponents
public import Papers.GeneralFunctional.AEAffineCase2GapComponents
public import Papers.GeneralFunctional.AEAffineCase2HellingerComponents
public import Papers.GeneralFunctional.AEAffineCase2RateComponents
public import Papers.GeneralFunctional.AEMixedBias
public import Papers.GeneralFunctional.AEMain
public import Papers.GeneralFunctional.FixedKernelSourceComponents
public import Papers.GeneralFunctional.GroundedStatementComponents
public import Papers.GeneralFunctional.FixedKernelLowerSourceComponents

/-!
# FixedKernelCanonicalSourceComponents

Existing source interfaces and checked proofs, exported through the module system.
-/

@[expose] public section

-- VERIFIED COMPOSITION INPUT formalization/checks/conditional_family_source_repair/verification/CheckedFixedKernelSource42.lean
section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
open Papers.GeneralFunctional Papers.GeneralFunctional.FixedKernelLowerRebased
namespace Papers.GeneralFunctional.FixedKernelLowerCanonicalSource
open Papers.GeneralFunctional.CertifiedCase2AlternativesDraft
open Case1FeasibilityComponents Case1GapComponents Case2GapComponents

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





set_option linter.unusedVariables false in
/-- [The same actual source invariant direction qualifies the unchanged alternative factory and supplies normalized bumped auxiliary invariance and fitted-class membership for every supplied five-balance packet, including zero radii.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the nonzero diagonal target curvature](hyp:hpure). -/
noncomputable def SourceCase2AlternativesFactoryWithInvariant
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat) b₀ b₁)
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
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂)
      (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)
    (hpure : Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀)

    :
    let original :=
      Papers.GeneralFunctional.FixedKernelLowerRebased.CertifiedCase2AlternativesDraft.sourceCase2AlternativesFactory
        (h_anchor := h_anchor)
        (h_normG := h_normG)
        (h_normK := h_normK)
        (h_normModG := h_normModG)
        (h_normModK := h_normModK)
        (h_density := h_density)
        (h_neighborhood := h_neighborhood)
        (h_nuisanceC2 := h_nuisanceC2)
        (h_nuisanceBounds := h_nuisanceBounds)
        (h_remainder := h_remainder)
        (h_change := h_change)
        (h_targetC2 := h_targetC2)
        (h_hessian := h_hessian)
        (h_nontrivial := h_nontrivial)
        (h_convex := h_convex)
        (h_slice := h_slice)
        (h_riesz := (Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.fixed_source_riesz_to_lower μW model p κ γ α νm νρ m₁ ρ domain h_riesz))
        (h_integrable := h_integrable)
        (h_representation := h_representation)
        (h_dominated := h_dominated)
        (h_directions := h_directions)
        (h_rectangle := h_rectangle)
        (h_mixed := h_mixed)
        (h_parametric := h_parametric)
        (h_owner := h_owner)
        (h_quantile := h_quantile)
        (h_floorConstant := h_floorConstant)
        (h_modulation := h_modulation)
        (hpure := hpure)
    {F : Papers.GeneralFunctional.FixedKernelLowerRebased.CertifiedCase2AlternativesDraft.CertifiedCase2SourceFactory μ₁ μ₂ μW M model Phat Qhat
      (p Phat) (q Qhat) normG normK e₀ χ Φ r ct L₁ L₂ Lχ₃ b₀ //
      F = original ∧
      AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂)
        (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct ∧
      (∀ m : ℕ, ∀ hm : 0 < m, ∀ B : Fin m × Bool → Set Z₁,
        ∀ hB : Definitions.IsPairedPartition B, ∀ εγ : ℝ≥0, ∀ signs : Fin m → Bool,
          let ψ := Definitions.GeneralPairedBump m hm B hB signs
          let t := min ((εγ : ℝ)/(8*(L₁+L₂+1))) F.cap
          rawAlpha valueα
            (Definitions.affineDensity (p Phat) (modulateRaw ψ F.direction).1 t)
            (Definitions.affineDensity (q Qhat) (modulateRaw ψ F.direction).2 t)
            =ᵐ[μ₁.prod μ₂] rawAlpha valueα (p Phat) (q Qhat)) ∧
      ∀ m : ℕ, ∀ hm : 0 < m, ∀ B : Fin m × Bool → Set Z₁,
        ∀ hB : Definitions.IsPairedPartition B,
        ∀ hTraining : (∀ f ∈ ({p Phat, F.direction.1} : Set (((Z₁ × Z₂) × W) → ℝ)), ∀ j,
          (∫ o in {o | o.1.1 ∈ B j}, f o ∂(μ₁.prod μ₂).prod μW) =
            ((2*m : ℕ) : ℝ)⁻¹ * ∫ o, f o ∂(μ₁.prod μ₂).prod μW),
        ∀ hTarget : (∀ f ∈ ({q Qhat, F.direction.2} : Set ((Z₁ × Z₂) → ℝ)), ∀ j,
          (∫ z in {z | z.1 ∈ B j}, f z ∂μ₁.prod μ₂) =
            ((2*m : ℕ) : ℝ)⁻¹ * ∫ z, f z ∂μ₁.prod μ₂),
        ∀ hSlice : (∀ j, (∫ z₁ in B j, sliceTargetFirst Φ (p Phat) (q Qhat) F.direction z₁ ∂μ₁) =
          ((2*m : ℕ) : ℝ)⁻¹ * ∫ z₁, sliceTargetFirst Φ (p Phat) (q Qhat) F.direction z₁ ∂μ₁),
        ∀ εγ εα : ℝ≥0, ∀ signs : Fin m → Bool,
          (F.build m hm B hB hTraining hTarget hSlice εγ signs).laws ∈
            fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) εγ εα}  := by
  have hLowerRiesz := Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.fixed_source_riesz_to_lower μW model p κ γ α νm νρ m₁ ρ domain h_riesz
  exact Papers.GeneralFunctional.FixedKernelLowerRebased.Case2SourceInvariantBindingDraft.sourceCase2AlternativesFactoryWithInvariant
    (μ₁ := μ₁)
    (μ₂ := μ₂)
    (μW := μW)
    (M := M)
    (p := p)
    (q := q)
    (coupling := coupling)
    (Phat := Phat)
    (Qhat := Qhat)
    (normG := normG)
    (normK := normK)
    (m₁ := m₁)
    (ρ := ρ)
    (νm := νm)
    (νρ := νρ)
    (domain := domain)
    (γClass := γClass)
    (αClass := αClass)
    (Γγ := Γγ)
    (Γα := Γα)
    (valueγ := valueγ)
    (valueα := valueα)
    (Φ := Φ)
    (d₀ := d₀)
    (d₁ := d₁)
    (e₀ := e₀)
    (e₁ := e₁)
    (dc := dc)
    (r := r)
    (ct := ct)
    (L₁ := L₁)
    (L₂ := L₂)
    (Lχ₂ := Lχ₂)
    (Lχ₃ := Lχ₃)
    (b₀ := b₀)
    (b₁ := b₁)
    (cmin := cmin)
    (ξ := ξ)
    (h_anchor := h_anchor)
    (h_normG := h_normG)
    (h_normK := h_normK)
    (h_normModG := h_normModG)
    (h_normModK := h_normModK)
    (h_density := h_density)
    (h_neighborhood := h_neighborhood)
    (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds)
    (h_remainder := h_remainder)
    (h_change := h_change)
    (h_targetC2 := h_targetC2)
    (h_hessian := h_hessian)
    (h_nontrivial := h_nontrivial)
    (h_convex := h_convex)
    (h_slice := h_slice)
    (h_riesz := hLowerRiesz)
    (h_integrable := h_integrable)
    (h_representation := h_representation)
    (h_dominated := h_dominated)
    (h_directions := h_directions)
    (h_invariant := h_invariant)
    (h_rectangle := h_rectangle)
    (h_mixed := h_mixed)
    (h_parametric := h_parametric)
    (h_owner := h_owner)
    (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant)
    (h_modulation := h_modulation)
    (hpure := hpure)

end Papers.GeneralFunctional.FixedKernelLowerCanonicalSource
end

section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
open Papers.GeneralFunctional Papers.GeneralFunctional.FixedKernelLowerRebased
namespace Papers.GeneralFunctional.FixedKernelLowerCanonicalSource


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


open Case1FeasibilityComponents



-- keep: Currently unused saved-checkpoint/API compatibility endpoint SourceCase1BumpPerturbationsFeasibleAE in FixedKernelCanonicalSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
set_option linter.unusedVariables false in
/-- [The original Case1 alternatives eventually belong to the anchored fitted class uniformly over signs, with both training and target density distances at most half the prescribed radius.](goal) Use [the nuisance-radius sequences](hyp:εγ,εα), [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the vanishing nuisance radii](hyp:hvanish), [the nuisance-radius ordering condition](hyp:horder), [the target moment map](hyp:m), [measurability of the conditional mean](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the complete balanced-partition certificate](hyp:hpartition), [the curvature-dependent balancing cap](hyp:hbalance). -/
lemma SourceCase1BumpPerturbationsFeasibleAE
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat) b₀ b₁)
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
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)))
    (horder : Assumptions.Case1RadiusOrder εγ εα)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ signs : Fin (m N) → Bool,
      let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
      let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
      let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2
      PQ ∈ fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N) ∧
        densityDistance ((μ₁.prod μ₂).prod μW)
          (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2 ψ ab.1 ab.2).1
          (p Phat) ≤ ENNReal.ofReal (r / 2) ∧
        densityDistance (μ₁.prod μ₂)
          (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2 ψ ab.1 ab.2).2
          (q Qhat) ≤ ENNReal.ofReal (r / 2)  := by
  have hLowerRiesz := Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.fixed_source_riesz_to_lower μW model p κ γ α νm νρ m₁ ρ domain h_riesz
  exact Papers.GeneralFunctional.FixedKernelLowerRebased.Case1BumpPerturbationsFeasibleAE
    (μ₁ := μ₁)
    (μ₂ := μ₂)
    (μW := μW)
    (M := M)
    (p := p)
    (q := q)
    (coupling := coupling)
    (Phat := Phat)
    (Qhat := Qhat)
    (normG := normG)
    (normK := normK)
    (m₁ := m₁)
    (ρ := ρ)
    (νm := νm)
    (νρ := νρ)
    (domain := domain)
    (γClass := γClass)
    (αClass := αClass)
    (Γγ := Γγ)
    (Γα := Γα)
    (valueγ := valueγ)
    (valueα := valueα)
    (Φ := Φ)
    (d₀ := d₀)
    (d₁ := d₁)
    (e₀ := e₀)
    (e₁ := e₁)
    (dc := dc)
    (r := r)
    (ct := ct)
    (L₁ := L₁)
    (L₂ := L₂)
    (Lχ₂ := Lχ₂)
    (Lχ₃ := Lχ₃)
    (b₀ := b₀)
    (b₁ := b₁)
    (cmin := cmin)
    (ξ := ξ)
    (h_anchor := h_anchor)
    (h_normG := h_normG)
    (h_normK := h_normK)
    (h_normModG := h_normModG)
    (h_normModK := h_normModK)
    (h_density := h_density)
    (h_neighborhood := h_neighborhood)
    (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds)
    (h_remainder := h_remainder)
    (h_change := h_change)
    (h_targetC2 := h_targetC2)
    (h_hessian := h_hessian)
    (h_nontrivial := h_nontrivial)
    (h_convex := h_convex)
    (h_slice := h_slice)
    (h_riesz := hLowerRiesz)
    (h_integrable := h_integrable)
    (h_representation := h_representation)
    (h_dominated := h_dominated)
    (h_directions := h_directions)
    (h_invariant := h_invariant)
    (h_rectangle := h_rectangle)
    (h_mixed := h_mixed)
    (h_parametric := h_parametric)
    (h_owner := h_owner)
    (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant)
    (h_modulation := h_modulation)
    (a₀ := a₀)
    (ha₀ := ha₀)
    (hcap := hcap)
    (εγ := εγ)
    (εα := εα)
    (hvanish := hvanish)
    (horder := horder)
    (m := m)
    (hm := hm)
    (B := B)
    (hB := hB)
    (hpartition := hpartition)
    (hbalance := hbalance)

end Papers.GeneralFunctional.FixedKernelLowerCanonicalSource
end

section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
open Papers.GeneralFunctional Papers.GeneralFunctional.FixedKernelLowerRebased
namespace Papers.GeneralFunctional.FixedKernelLowerCanonicalSource
open Case1FeasibilityComponents Case1GapComponents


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





-- keep: Currently unused saved-checkpoint/API compatibility endpoint SourceCase1FunctionalValueGapAE in FixedKernelCanonicalSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
set_option linter.unusedVariables false in
/-- [The original oriented two-step alternatives have target separation at least the mixed curvature times both prescribed amplitudes divided by four, eventually and uniformly over signs.](goal) Use [the nuisance-radius sequences](hyp:εγ,εα), [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the vanishing nuisance radii](hyp:hvanish), [the nuisance-radius ordering condition](hyp:horder), [the target moment map](hyp:m), [measurability of the conditional mean](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the complete balanced-partition certificate](hyp:hpartition), [the curvature-dependent balancing cap](hyp:hbalance). -/
lemma SourceCase1FunctionalValueGapAE
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat) b₀ b₁)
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
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)))
    (horder : Assumptions.Case1RadiusOrder εγ εα)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ signs : Fin (m N) → Bool,
      let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
      let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
      let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2
      χ PQ.1 PQ.2 - χ Phat Qhat ≥ I * ab.1 * ab.2 / 4  := by
  have hLowerRiesz := Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.fixed_source_riesz_to_lower μW model p κ γ α νm νρ m₁ ρ domain h_riesz
  have hOwnerClasses := Papers.GeneralFunctional.selected_nuisances_are_owner_classes μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
  have hOwnerTrainingClasses := Papers.GeneralFunctional.selected_nuisances_are_owner_classes_training_ae μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
  exact Papers.GeneralFunctional.FixedKernelLowerRebased.Case1FunctionalValueGapAE
    (μ₁ := μ₁)
    (μ₂ := μ₂)
    (μW := μW)
    (M := M)
    (p := p)
    (q := q)
    (coupling := coupling)
    (Phat := Phat)
    (Qhat := Qhat)
    (normG := normG)
    (normK := normK)
    (m₁ := m₁)
    (ρ := ρ)
    (νm := νm)
    (νρ := νρ)
    (domain := domain)
    (γClass := γClass)
    (αClass := αClass)
    (Γγ := Γγ)
    (Γα := Γα)
    (valueγ := valueγ)
    (valueα := valueα)
    (Φ := Φ)
    (d₀ := d₀)
    (d₁ := d₁)
    (e₀ := e₀)
    (e₁ := e₁)
    (dc := dc)
    (r := r)
    (ct := ct)
    (L₁ := L₁)
    (L₂ := L₂)
    (Lχ₂ := Lχ₂)
    (Lχ₃ := Lχ₃)
    (b₀ := b₀)
    (b₁ := b₁)
    (cmin := cmin)
    (ξ := ξ)
    (h_anchor := h_anchor)
    (h_normG := h_normG)
    (h_normK := h_normK)
    (h_normModG := h_normModG)
    (h_normModK := h_normModK)
    (h_density := h_density)
    (h_neighborhood := h_neighborhood)
    (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds)
    (h_remainder := h_remainder)
    (h_change := h_change)
    (h_targetC2 := h_targetC2)
    (h_hessian := h_hessian)
    (h_nontrivial := h_nontrivial)
    (h_convex := h_convex)
    (h_slice := h_slice)
    (h_riesz := hLowerRiesz)
    (h_integrable := h_integrable)
    (h_representation := h_representation)
    (h_dominated := h_dominated)
    (h_directions := h_directions)
    (h_invariant := h_invariant)
    (h_rectangle := h_rectangle)
    (h_mixed := h_mixed)
    (h_parametric := h_parametric)
    (h_owner := h_owner)
    (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant)
    (h_modulation := h_modulation)
    (a₀ := a₀)
    (ha₀ := ha₀)
    (hcap := hcap)
    (εγ := εγ)
    (εα := εα)
    (hvanish := hvanish)
    (horder := horder)
    (m := m)
    (hm := hm)
    (B := B)
    (hB := hB)
    (hpartition := hpartition)
    (hbalance := hbalance)

end Papers.GeneralFunctional.FixedKernelLowerCanonicalSource
end

section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
open Papers.GeneralFunctional Papers.GeneralFunctional.FixedKernelLowerRebased
namespace Papers.GeneralFunctional.FixedKernelLowerCanonicalSource
open Case1RiskComponents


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




















-- keep: Currently unused saved-checkpoint/API compatibility endpoint SourceCase1AsymptoticSeparationAtIndex in FixedKernelCanonicalSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
set_option linter.unusedVariables false in
/-- [The original fitted-class minimax risk has the nuisance-error-product plus inverse-square-root sample lower bound, with one constant before the radius sequences and an eventual threshold for each sequence pair. The ordering is required at the current sufficiently large index, not at every sequence index.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation). -/
lemma SourceCase1AsymptoticSeparationAtIndex
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat) b₀ b₁)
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
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)

    : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        εγ N ≤ εα N →
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N))  := by
  have hLowerRiesz := Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.fixed_source_riesz_to_lower μW model p κ γ α νm νρ m₁ ρ domain h_riesz
  exact Papers.GeneralFunctional.FixedKernelLowerRebased.CaseRadiusScopeComponents.Case1AsymptoticSeparationAtIndex
    (μ₁ := μ₁)
    (μ₂ := μ₂)
    (μW := μW)
    (M := M)
    (p := p)
    (q := q)
    (coupling := coupling)
    (Phat := Phat)
    (Qhat := Qhat)
    (normG := normG)
    (normK := normK)
    (m₁ := m₁)
    (ρ := ρ)
    (νm := νm)
    (νρ := νρ)
    (domain := domain)
    (γClass := γClass)
    (αClass := αClass)
    (Γγ := Γγ)
    (Γα := Γα)
    (valueγ := valueγ)
    (valueα := valueα)
    (Φ := Φ)
    (d₀ := d₀)
    (d₁ := d₁)
    (e₀ := e₀)
    (e₁ := e₁)
    (dc := dc)
    (r := r)
    (ct := ct)
    (L₁ := L₁)
    (L₂ := L₂)
    (Lχ₂ := Lχ₂)
    (Lχ₃ := Lχ₃)
    (b₀ := b₀)
    (b₁ := b₁)
    (cmin := cmin)
    (ξ := ξ)
    (h_anchor := h_anchor)
    (h_normG := h_normG)
    (h_normK := h_normK)
    (h_normModG := h_normModG)
    (h_normModK := h_normModK)
    (h_density := h_density)
    (h_neighborhood := h_neighborhood)
    (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds)
    (h_remainder := h_remainder)
    (h_change := h_change)
    (h_targetC2 := h_targetC2)
    (h_hessian := h_hessian)
    (h_nontrivial := h_nontrivial)
    (h_convex := h_convex)
    (h_slice := h_slice)
    (h_riesz := hLowerRiesz)
    (h_integrable := h_integrable)
    (h_representation := h_representation)
    (h_dominated := h_dominated)
    (h_directions := h_directions)
    (h_invariant := h_invariant)
    (h_rectangle := h_rectangle)
    (h_mixed := h_mixed)
    (h_parametric := h_parametric)
    (h_owner := h_owner)
    (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant)
    (h_modulation := h_modulation)

end Papers.GeneralFunctional.FixedKernelLowerCanonicalSource
end

section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
open Papers.GeneralFunctional Papers.GeneralFunctional.FixedKernelLowerRebased
namespace Papers.GeneralFunctional.FixedKernelLowerCanonicalSource
open Case2RiskComponents Case2GapComponents Case1FeasibilityComponents Case1GapComponents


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





















-- keep: Currently unused saved-checkpoint/API compatibility endpoint SourceCase2AsymptoticSeparationAtIndex in FixedKernelCanonicalSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
set_option linter.unusedVariables false in
/-- [The original non-affine Case2 fitted-class risk has the squared-regression-error plus inverse-square-root sample lower bound under the stated source curvature and radius regime. Only the current-index strict ordering is used.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the nonzero diagonal target curvature](hyp:hpure). -/
lemma SourceCase2AsymptoticSeparationAtIndex
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat) b₀ b₁)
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
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)
    (hpure : Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀)
    : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        εα N < εγ N →
        ENNReal.ofReal (C * ((εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N))  := by
  have hLowerRiesz := Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.fixed_source_riesz_to_lower μW model p κ γ α νm νρ m₁ ρ domain h_riesz
  exact Papers.GeneralFunctional.FixedKernelLowerRebased.CaseRadiusScopeComponents.Case2AsymptoticSeparationAtIndex
    (μ₁ := μ₁)
    (μ₂ := μ₂)
    (μW := μW)
    (M := M)
    (p := p)
    (q := q)
    (coupling := coupling)
    (Phat := Phat)
    (Qhat := Qhat)
    (normG := normG)
    (normK := normK)
    (m₁ := m₁)
    (ρ := ρ)
    (νm := νm)
    (νρ := νρ)
    (domain := domain)
    (γClass := γClass)
    (αClass := αClass)
    (Γγ := Γγ)
    (Γα := Γα)
    (valueγ := valueγ)
    (valueα := valueα)
    (Φ := Φ)
    (d₀ := d₀)
    (d₁ := d₁)
    (e₀ := e₀)
    (e₁ := e₁)
    (dc := dc)
    (r := r)
    (ct := ct)
    (L₁ := L₁)
    (L₂ := L₂)
    (Lχ₂ := Lχ₂)
    (Lχ₃ := Lχ₃)
    (b₀ := b₀)
    (b₁ := b₁)
    (cmin := cmin)
    (ξ := ξ)
    (h_anchor := h_anchor)
    (h_normG := h_normG)
    (h_normK := h_normK)
    (h_normModG := h_normModG)
    (h_normModK := h_normModK)
    (h_density := h_density)
    (h_neighborhood := h_neighborhood)
    (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds)
    (h_remainder := h_remainder)
    (h_change := h_change)
    (h_targetC2 := h_targetC2)
    (h_hessian := h_hessian)
    (h_nontrivial := h_nontrivial)
    (h_convex := h_convex)
    (h_slice := h_slice)
    (h_riesz := hLowerRiesz)
    (h_integrable := h_integrable)
    (h_representation := h_representation)
    (h_dominated := h_dominated)
    (h_directions := h_directions)
    (h_invariant := h_invariant)
    (h_rectangle := h_rectangle)
    (h_mixed := h_mixed)
    (h_parametric := h_parametric)
    (h_owner := h_owner)
    (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant)
    (h_modulation := h_modulation)
    (hpure := hpure)

end Papers.GeneralFunctional.FixedKernelLowerCanonicalSource
end

section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
open Papers.GeneralFunctional Papers.GeneralFunctional.FixedKernelLowerRebased
namespace Papers.GeneralFunctional.FixedKernelLowerCanonicalSource
open Case1GapComponents TargetDifferentialComponents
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
  (r ct L₁ L₂ Lχ₂ Lχ₃ cmin ξ : ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ




-- keep: Currently unused saved-checkpoint/API compatibility endpoint SourceCompute2ndOrderDifferentialLaw in FixedKernelCanonicalSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
set_option linter.unusedVariables false in
/-- [The complete first, mixed and diagonal target derivative formulas hold on their admitted support and nuisance domains, and the invariant subcase has zero diagonal curvature. The actual target and all cross terms are retained.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the fixed-version and class-compatibility owner](hyp:h_owner). -/
theorem SourceCompute2ndOrderDifferentialLaw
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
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
      targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d = 0)  := by
  have hLowerRiesz := Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.fixed_source_riesz_to_lower μW model p κ γ α νm νρ m₁ ρ domain h_riesz
  exact Papers.GeneralFunctional.FixedKernelLowerRebased.Compute2ndOrderDifferentialLaw
    (μ₁ := μ₁)
    (μ₂ := μ₂)
    (μW := μW)
    (M := M)
    (p := p)
    (q := q)
    (coupling := coupling)
    (Phat := Phat)
    (Qhat := Qhat)
    (normG := normG)
    (normK := normK)
    (m₁ := m₁)
    (ρ := ρ)
    (νm := νm)
    (νρ := νρ)
    (domain := domain)
    (γClass := γClass)
    (αClass := αClass)
    (Γγ := Γγ)
    (Γα := Γα)
    (valueγ := valueγ)
    (valueα := valueα)
    (Φ := Φ)
    (r := r)
    (ct := ct)
    (L₁ := L₁)
    (L₂ := L₂)
    (Lχ₂ := Lχ₂)
    (Lχ₃ := Lχ₃)
    (h_anchor := h_anchor)
    (h_normG := h_normG)
    (h_normK := h_normK)
    (h_density := h_density)
    (h_neighborhood := h_neighborhood)
    (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds)
    (h_remainder := h_remainder)
    (h_change := h_change)
    (h_targetC2 := h_targetC2)
    (h_hessian := h_hessian)
    (h_convex := h_convex)
    (h_slice := h_slice)
    (h_riesz := hLowerRiesz)
    (h_integrable := h_integrable)
    (h_representation := h_representation)
    (h_dominated := h_dominated)
    (h_owner := h_owner)

end Papers.GeneralFunctional.FixedKernelLowerCanonicalSource
end

section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
open Papers.GeneralFunctional Papers.GeneralFunctional.FixedKernelLowerRebased
namespace Papers.GeneralFunctional.FixedKernelLowerCanonicalSource
open Case1FeasibilityComponents Case1HellingerComponents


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




-- keep: Currently unused saved-checkpoint/API compatibility endpoint SourceCase1HellingerBound in FixedKernelCanonicalSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
set_option linter.unusedVariables false in
/-- [The original sign-mixture experiment satisfies the displayed squared Hellinger bound at all sufficiently large positive sample counts under its stated radius and testing-size regime.](goal) Use [the nuisance-radius sequences](hyp:εγ,εα), [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the target moment map](hyp:m), [measurability of the conditional mean](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the complete balanced-partition certificate](hyp:hpartition), [the curvature-dependent balancing cap](hyp:hbalance), [the prescribed testing-size relation](hyp:hsize). -/
lemma SourceCase1HellingerBound
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat) b₀ b₁)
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
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    (hsize : ∀ N, ∀ hN : 0 < N, m N = (Definitions.TestingParameters N hN ξ h_quantile).2.1)
    :
    let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∀ N : ℕ, 0 < N →
      let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
      let alternatives := fun signs =>
        let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
        rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2
      
      let prior := (PMF.uniformOfFintype (Fin (m N) → Bool)).toMeasure
      let μ := jointSampleLaw Phat Qhat N
      let mix := Measure.bind prior (fun signs =>
        jointSampleLaw (alternatives signs).1 (alternatives signs).2 N)
      Causalean.Stat.hellingerSqDensity (μ + mix)
        (fun x => (μ.rnDeriv (μ + mix) x).toReal)
        (fun x => (mix.rnDeriv (μ + mix) x).toReal) ≤ (2 * ξ - 1) ^ 2 / 4   := by
  have hLowerRiesz := Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.fixed_source_riesz_to_lower μW model p κ γ α νm νρ m₁ ρ domain h_riesz
  exact Papers.GeneralFunctional.FixedKernelLowerRebased.Case1HellingerBound
    (μ₁ := μ₁)
    (μ₂ := μ₂)
    (μW := μW)
    (M := M)
    (p := p)
    (q := q)
    (coupling := coupling)
    (Phat := Phat)
    (Qhat := Qhat)
    (normG := normG)
    (normK := normK)
    (m₁ := m₁)
    (ρ := ρ)
    (νm := νm)
    (νρ := νρ)
    (domain := domain)
    (γClass := γClass)
    (αClass := αClass)
    (Γγ := Γγ)
    (Γα := Γα)
    (valueγ := valueγ)
    (valueα := valueα)
    (Φ := Φ)
    (d₀ := d₀)
    (d₁ := d₁)
    (e₀ := e₀)
    (e₁ := e₁)
    (dc := dc)
    (r := r)
    (ct := ct)
    (L₁ := L₁)
    (L₂ := L₂)
    (Lχ₂ := Lχ₂)
    (Lχ₃ := Lχ₃)
    (b₀ := b₀)
    (b₁ := b₁)
    (cmin := cmin)
    (ξ := ξ)
    (h_anchor := h_anchor)
    (h_normG := h_normG)
    (h_normK := h_normK)
    (h_normModG := h_normModG)
    (h_normModK := h_normModK)
    (h_density := h_density)
    (h_neighborhood := h_neighborhood)
    (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds)
    (h_remainder := h_remainder)
    (h_change := h_change)
    (h_targetC2 := h_targetC2)
    (h_hessian := h_hessian)
    (h_nontrivial := h_nontrivial)
    (h_convex := h_convex)
    (h_slice := h_slice)
    (h_riesz := hLowerRiesz)
    (h_integrable := h_integrable)
    (h_representation := h_representation)
    (h_dominated := h_dominated)
    (h_directions := h_directions)
    (h_rectangle := h_rectangle)
    (h_mixed := h_mixed)
    (h_parametric := h_parametric)
    (h_owner := h_owner)
    (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant)
    (h_modulation := h_modulation)
    (a₀ := a₀)
    (ha₀ := ha₀)
    (hcap := hcap)
    (εγ := εγ)
    (εα := εα)
    (m := m)
    (hm := hm)
    (B := B)
    (hB := hB)
    (hpartition := hpartition)
    (hbalance := hbalance)
    (hsize := hsize)

end Papers.GeneralFunctional.FixedKernelLowerCanonicalSource
end

section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
open Papers.GeneralFunctional Papers.GeneralFunctional.FixedKernelLowerRebased
namespace Papers.GeneralFunctional.FixedKernelLowerCanonicalSource
open Case2GapComponents Case1FeasibilityComponents Case1GapComponents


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




-- keep: Currently unused saved-checkpoint/API compatibility endpoint SourceCase2QuadraticGap in FixedKernelCanonicalSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
set_option linter.unusedVariables false in
/-- [The actual normalized Case2 alternatives have the stated curvature-oriented quadratic target separation at the original capped amplitude, uniformly over signs on the specified balanced partitions.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the nonzero diagonal target curvature](hyp:hpure). -/
lemma SourceCase2QuadraticGap
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat) b₀ b₁)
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
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)
    (hpure : Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀)
    :
    let d := normalizedRawDirection μ₁ μ₂ μW normG normK e₀
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ m : ℕ, ∀ hm : 0 < m,
      ∀ B : Fin m × Bool → Set Z₁, ∀ hB : Definitions.IsPairedPartition B,
      (∀ f ∈ ({p Phat, d.1} : Set (((Z₁ × Z₂) × W) → ℝ)), ∀ j,
        (∫ o in {o | o.1.1 ∈ B j}, f o ∂(μ₁.prod μ₂).prod μW) =
          ((2 * m : ℕ) : ℝ)⁻¹ * ∫ o, f o ∂(μ₁.prod μ₂).prod μW) →
      (∀ f ∈ ({q Qhat, d.2} : Set ((Z₁ × Z₂) → ℝ)), ∀ j,
        (∫ z in {z | z.1 ∈ B j}, f z ∂μ₁.prod μ₂) =
          ((2 * m : ℕ) : ℝ)⁻¹ * ∫ z, f z ∂μ₁.prod μ₂) →
      (∀ j, (∫ z₁ in B j, sliceTargetFirst Φ (p Phat) (q Qhat) d z₁ ∂μ₁) =
        ((2 * m : ℕ) : ℝ)⁻¹ * ∫ z₁, sliceTargetFirst Φ (p Phat) (q Qhat) d z₁ ∂μ₁) →
      ∀ εγ : ℝ≥0, ∀ signs : Fin m → Bool,
        let ψ := Definitions.GeneralPairedBump m hm B hB signs
        let t := min ((εγ : ℝ) / (8 * (L₁ + L₂ + 1))) t₀
        let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat d d ψ t 0
        Real.sign I * (χ PQ.1 PQ.2 - χ Phat Qhat) ≥ |I| *t ^ 2 / 4   := by
  have hLowerRiesz := Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.fixed_source_riesz_to_lower μW model p κ γ α νm νρ m₁ ρ domain h_riesz
  exact Papers.GeneralFunctional.FixedKernelLowerRebased.Case2QuadraticGap
    (μ₁ := μ₁)
    (μ₂ := μ₂)
    (μW := μW)
    (M := M)
    (p := p)
    (q := q)
    (coupling := coupling)
    (Phat := Phat)
    (Qhat := Qhat)
    (normG := normG)
    (normK := normK)
    (m₁ := m₁)
    (ρ := ρ)
    (νm := νm)
    (νρ := νρ)
    (domain := domain)
    (γClass := γClass)
    (αClass := αClass)
    (Γγ := Γγ)
    (Γα := Γα)
    (valueγ := valueγ)
    (valueα := valueα)
    (Φ := Φ)
    (d₀ := d₀)
    (d₁ := d₁)
    (e₀ := e₀)
    (e₁ := e₁)
    (dc := dc)
    (r := r)
    (ct := ct)
    (L₁ := L₁)
    (L₂ := L₂)
    (Lχ₂ := Lχ₂)
    (Lχ₃ := Lχ₃)
    (b₀ := b₀)
    (b₁ := b₁)
    (cmin := cmin)
    (ξ := ξ)
    (h_anchor := h_anchor)
    (h_normG := h_normG)
    (h_normK := h_normK)
    (h_normModG := h_normModG)
    (h_normModK := h_normModK)
    (h_density := h_density)
    (h_neighborhood := h_neighborhood)
    (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds)
    (h_remainder := h_remainder)
    (h_change := h_change)
    (h_targetC2 := h_targetC2)
    (h_hessian := h_hessian)
    (h_nontrivial := h_nontrivial)
    (h_convex := h_convex)
    (h_slice := h_slice)
    (h_riesz := hLowerRiesz)
    (h_integrable := h_integrable)
    (h_representation := h_representation)
    (h_dominated := h_dominated)
    (h_directions := h_directions)
    (h_rectangle := h_rectangle)
    (h_mixed := h_mixed)
    (h_parametric := h_parametric)
    (h_owner := h_owner)
    (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant)
    (h_modulation := h_modulation)
    (hpure := hpure)

end Papers.GeneralFunctional.FixedKernelLowerCanonicalSource
end


-- ADDITIVE INPUT formalization/checks/fixed_kernel_lower_consumer_audit/source_riesz_canonical_map/SourceOverview.UNCOMPILED.fragment.lean
/-! Proper fixed-family universal upper statement and separately conditioned overview. UNCOMPILED. -/
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open Papers.GeneralFunctional
namespace Papers.GeneralFunctional.FixedKernelLowerCanonicalSource
open FixedKernelUniformSourceDraft
/-- [The overview upper assertion gives universal fixed-fit probability and quantile guarantees from the substantive fixed-kernel upper inputs, including the affine zero-quadratic case. It contains no lower-branch assumptions.](goal) Use [the reference spaces](hyp:Z,W), [the actual fixed conditional kernel](hyp:κ). -/
def SourceOverviewUpperStatement (Z W : Type*) [MeasurableSpace Z] [MeasurableSpace W]
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W) : Prop :=
  ∀
    (μZ : Measure Z)
    (μW : Measure W)
    [SigmaFinite μZ]
    [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W))
    (Q : ProbabilityMeasure Z)
    (m₁ : Z → (Z → ℝ) → ℝ)
    (extension : StrongDual ℝ (PopulationL2 P))
    (domain : Set (Z → ℝ))
    (p : Z × W → ℝ)
    (ρ : Z × W → ℝ → ℝ)
    (γ γhat a ahat w : Z → ℝ)
    (mean : Z → ℝ → ℝ)
    (A C C2 Cm Cρ : ℝ)
    (hp : RepresentsDensity (μZ.prod μW) P p)
    (r2 : ℝ)
    (εd εa : ℝ≥0)
    (_I : FixedKernelUpperSourceInputs
      (κ := κ P)
      (μZ := μZ)
      (μW := μW)
      (P := P)
      (Q := Q)
      (m₁ := m₁)
      (extension := extension)
      (domain := domain)
      (p := p)
      (ρ := ρ)
      (γ := γ)
      (γhat := γhat)
      (a := a)
      (ahat := ahat)
      (w := w)
      (mean := mean)
      (A := A)
      (C := C)
      (C2 := C2)
      (Cm := Cm)
      (Cρ := Cρ)
      (hp := hp)
      (r2 := r2)
      (εd := εd)
      (εa := εa))
    (n : ℕ) (hn : 0 < n) (δ : ℝ) (_hδ : 0 < δ),
    let Cδ := Real.sqrt (2/δ)
    (0 < Cδ ∧ (jointSampleLaw P Q n).real {sample |
      |Definitions.DmlEstimator n hn m₁ ρ γhat ahat sample.1 sample.2 -
        (∫ z, m₁ z γ ∂(Q : Measure Z))| ≤
      Cδ * (C*(εa : ℝ)*(εd : ℝ) + A*C2*(εd : ℝ)^2 +
        (Cm+A*Cρ)*(Real.sqrt n)⁻¹)} ≥ 1-δ) ∧
    (Assumptions.UpperAffineSubcase ρ →
      (∀ g ∈ domain, MemLp g 2 (trainingMarginal P : Measure Z) →
        ∀ᵐ o ∂(P : Measure (Z × W)),
          (P : Measure (Z × W))[fun x => ρ x (g x.1)-ρ x (γ x.1)-
            a x.1*(g x.1-γ x.1) |
              MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)] o = 0) ∧
      (jointSampleLaw P Q n).real {sample |
        |Definitions.DmlEstimator n hn m₁ ρ γhat ahat sample.1 sample.2 -
          (∫ z, m₁ z γ ∂(Q : Measure Z))| ≤
        Cδ*(C*(εa : ℝ)*(εd : ℝ)+(Cm+A*Cρ)*(Real.sqrt n)⁻¹)} ≥ 1-δ) ∧
    (∀ ξ : ℝ, 0 < ξ → ξ < 1 →
      ENNReal.ofReal (absoluteErrorQuantile (jointSampleLaw P Q n)
        (fun sample => Definitions.DmlEstimator n hn m₁ ρ γhat ahat sample.1 sample.2)
        (∫ z, m₁ z γ ∂(Q : Measure Z)) ξ) ≤
      ENNReal.ofReal (Real.sqrt (2/(1-ξ)) *
        (C*(εa : ℝ)*(εd : ℝ)+A*C2*(εd : ℝ)^2+(Cm+A*Cρ)*(Real.sqrt n)⁻¹))) ∧
    (Assumptions.UpperAffineSubcase ρ → ∀ ξ : ℝ, 0 < ξ → ξ < 1 →
      ENNReal.ofReal (absoluteErrorQuantile (jointSampleLaw P Q n)
        (fun sample => Definitions.DmlEstimator n hn m₁ ρ γhat ahat sample.1 sample.2)
        (∫ z, m₁ z γ ∂(Q : Measure Z)) ξ) ≤
      ENNReal.ofReal (Real.sqrt (2/(1-ξ)) *
        (C*(εa : ℝ)*(εd : ℝ)+(Cm+A*Cρ)*(Real.sqrt n)⁻¹)))

/-- [The substantive fixed-kernel upper inputs imply the complete overview probability and quantile assertion, with the same estimator, target and constants.](goal) Use [the reference spaces](hyp:Z,W), [the actual fixed conditional kernel](hyp:κ). -/
lemma sourceOverviewUpperStatement {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W) :
    SourceOverviewUpperStatement Z W κ := by
  intro μZ μW _ _ P Q m₁ extension domain p ρ γ γhat a ahat w mean A C C2 Cm Cρ hp r2 εd εa I n hn δ hδ
  have hT (d : ℝ) (hd : 0 < d) :=
    fixed_kernel_upper_inputs_probability μZ μW P (κ P) Q m₁ extension domain p ρ
      γ γhat a ahat w mean A C C2 Cm Cρ hp r2 εd εa I n hn d hd
  have hTA (hAffine : Assumptions.UpperAffineSubcase ρ) (d : ℝ) (hd : 0 < d) :
      0 < Real.sqrt (2/d) ∧ (jointSampleLaw P Q n).real {sample |
        |Definitions.DmlEstimator n hn m₁ ρ γhat ahat sample.1 sample.2 -
          (∫ z, m₁ z γ ∂(Q : Measure Z))| ≤
        Real.sqrt (2/d)*(C*(εa : ℝ)*(εd : ℝ)+(Cm+A*Cρ)*(Real.sqrt n)⁻¹)} ≥ 1-d := by
    let I0 : FixedKernelUpperSourceInputs
      (κ := κ P)
      (μZ := μZ)
      (μW := μW)
      (P := P)
      (Q := Q)
      (m₁ := m₁)
      (extension := extension)
      (domain := domain)
      (p := p)
      (ρ := ρ)
      (γ := γ)
      (γhat := γhat)
      (a := a)
      (ahat := ahat)
      (w := w)
      (mean := mean)
      (A := A)
      (C := C)
      (C2 := 0)
      (Cm := Cm)
      (Cρ := Cρ)
      (hp := hp)
      (r2 := r2)
      (εd := εd)
      (εa := εa) := {
      hA := I.hA
      hC2 := le_rfl
      hMoment := I.hMoment
      hLip := I.hLip
      hR := FixedKernelAffineSourceDraft.affine_kernel_source_remainder_coefficient_zero
        P (κ P) ρ γ a domain r2 I.hR.2.1 I.hMoment I.hSourceDerivative.2 hAffine
      hHat := I.hHat
      hw := I.hw
      hHatB := I.hHatB
      hwB := I.hwB
      hSourceDerivative := I.hSourceDerivative
      hWeight := I.hWeight
      hD := I.hD
      hErr := I.hErr
      hRadius := I.hRadius
      hDB := I.hDB
      hErrB := I.hErrB
      hTrueDomain := I.hTrueDomain
      hFitDomain := I.hFitDomain
      hExt := I.hExt
      hMeas := I.hMeas
      hU := I.hU
      hM := I.hM
    }
    have ht := fixed_kernel_upper_inputs_probability μZ μW P (κ P) Q m₁ extension domain p ρ
      γ γhat a ahat w mean A C 0 Cm Cρ hp r2 εd εa I0 n hn d hd
    simpa only [mul_zero,zero_mul,add_zero] using ht
  refine ⟨hT δ hδ,?_,?_,?_⟩
  · intro hAffine
    refine ⟨?_,(hTA hAffine δ hδ).2⟩
    intro g _hg _hLp
    let F : Z × W → ℝ := fun x => ρ x (g x.1)-ρ x (γ x.1)-a x.1*(g x.1-γ x.1)
    by_cases hInt : Integrable F (P : Measure (Z × W))
    · have hCE := FixedSourceKernelCompatibilityDraft.conditional_expectation_of_fixed_kernel_integrable
        P (κ P) I.hMoment.1 F hInt
      have hAll := FixedKernelAffineSourceDraft.affine_kernel_fibre_remainder_zero
        P (κ P) ρ γ a I.hMoment I.hSourceDerivative.2 hAffine
      have hZero : (fun z => ∫ w, F (z,w) ∂κ P z) =ᵐ[(trainingMarginal P : Measure Z)] 0 :=
        hAll.mono (fun z hz => (hz (g z)).2.2)
      have hPull := ae_of_ae_map measurable_fst.aemeasurable hZero
      exact hCE.trans hPull
    · change ∀ᵐ o ∂(P : Measure (Z × W)),
        (P : Measure (Z × W))[F | MeasurableSpace.comap Prod.fst
          (inferInstance : MeasurableSpace Z)] o = 0
      rw [condExp_of_not_integrable hInt]
      exact Filter.Eventually.of_forall (fun _ => rfl)
  · intro ξ hξ hξ1
    have hcut := (hT (1-ξ) (sub_pos.mpr hξ1)).2
    have hc : (1-(1-ξ) : ℝ) = ξ := by ring
    rw [hc] at hcut
    exact ENNReal.ofReal_le_ofReal
      (UpperQuantileComponents.absolute_error_quantile_le_of_cdf_ge _ _ _ ξ _ hξ hcut)
  · intro hAffine ξ hξ hξ1
    have hcut := (hTA hAffine (1-ξ) (sub_pos.mpr hξ1)).2
    have hc : (1-(1-ξ) : ℝ) = ξ := by ring
    rw [hc] at hcut
    exact ENNReal.ofReal_le_ofReal
      (UpperQuantileComponents.absolute_error_quantile_le_of_cdf_ge _ _ _ ξ _ hξ hcut)

end Papers.GeneralFunctional.FixedKernelLowerCanonicalSource
end

section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open Papers.GeneralFunctional
namespace Papers.GeneralFunctional.FixedKernelLowerCanonicalSource


variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Kernel (Z₁ × Z₂) W)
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


-- keep: Currently unused saved-checkpoint/API compatibility endpoint SourceTheorem1Law in FixedKernelCanonicalSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [Both original lower-rate branches and their corresponding first-order attainability follow under their substantive source inputs. The affine branch has no quadratic regression term; candidate classes and sample regimes are unchanged.](goal) -/
theorem SourceTheorem1Law :
  ((∀ (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat))
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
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
    (h_directions : Assumptions.MainDirectionsWithLaw μ₁ μ₂ μW M model Phat Qhat p q
      (p Phat) (q Qhat) normG normK χ γClass αClass true false)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_affine : Assumptions.MixedBiasAffineScore ρ)
    (h_score : ∀ PQ ∈ model, Definitions.ScoreMoment PQ.1 γ ρ),
∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainMixedBiasToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)))
              ∧ SourceOverviewUpperStatement (Z₁ × Z₂) W κ) ∧
  ((∀ (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat))
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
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
    (h_directions : Assumptions.MainDirectionsWithLaw μ₁ μ₂ μW M model Phat Qhat p q
      (p Phat) (q Qhat) normG normK χ γClass αClass true true)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin),
∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)))
              ∧ SourceOverviewUpperStatement (Z₁ × Z₂) W κ) := by
  refine ⟨⟨?_,sourceOverviewUpperStatement κ⟩,⟨?_,sourceOverviewUpperStatement κ⟩⟩
  · exact Papers.GeneralFunctional.FixedKernelLowerPublicSource.SourceMainMixedBiasLaw
      (κ := κ)
      (μ₁ := μ₁)
      (μ₂ := μ₂)
      (μW := μW)
      (M := M)
      (p := p)
      (q := q)
      (coupling := coupling)
      (Phat := Phat)
      (Qhat := Qhat)
      (normG := normG)
      (normK := normK)
      (m₁ := m₁)
      (ρ := ρ)
      (νm := νm)
      (νρ := νρ)
      (domain := domain)
      (γClass := γClass)
      (αClass := αClass)
      (Γγ := Γγ)
      (Γα := Γα)
      (valueγ := valueγ)
      (valueα := valueα)
      (Φ := Φ)
      (r := r)
      (ct := ct)
      (L₁ := L₁)
      (L₂ := L₂)
      (Lχ₂ := Lχ₂)
      (Lχ₃ := Lχ₃)
      (cmin := cmin)
      (ξ := ξ)
  · exact Papers.GeneralFunctional.FixedKernelLowerPublicSource.SourceMainLaw
      (κ := κ)
      (μ₁ := μ₁)
      (μ₂ := μ₂)
      (μW := μW)
      (M := M)
      (p := p)
      (q := q)
      (coupling := coupling)
      (Phat := Phat)
      (Qhat := Qhat)
      (normG := normG)
      (normK := normK)
      (m₁ := m₁)
      (ρ := ρ)
      (νm := νm)
      (νρ := νρ)
      (domain := domain)
      (γClass := γClass)
      (αClass := αClass)
      (Γγ := Γγ)
      (Γα := Γα)
      (valueγ := valueγ)
      (valueα := valueα)
      (Φ := Φ)
      (r := r)
      (ct := ct)
      (L₁ := L₁)
      (L₂ := L₂)
      (Lχ₂ := Lχ₂)
      (Lχ₃ := Lχ₃)
      (cmin := cmin)
      (ξ := ξ)


end Papers.GeneralFunctional.FixedKernelLowerCanonicalSource
end


