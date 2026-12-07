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
public import Papers.GeneralFunctional.FixedKernelLowerSourceComponents

/-!
# SourcePin70Components

Existing source interfaces and checked proofs, exported through the module system.
-/

@[expose] public section

-- VERIFIED COMPOSITION INPUT formalization/checks/conditional_family_source_repair/verification/CheckedFixedKernelSource42.lean
section FinalSourcePin70Part0
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.FixedKernelPin70SourceDraft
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

/-- [The bundle records the complete supplying inputs of the public source-rebased mixed-bias lower theorem, including fixed-kernel Riesz data, and assumes no rate conclusion.](goal) -/
structure SourceMixedBiasSupplyingHypotheses : Prop where
  h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
  h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG
  h_normK : IsDirectionNorm (μ₁.prod μ₂) normK
  h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
        → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
        o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g)
  h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
        Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
        ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k)
  h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
        Phat) (q Qhat)
  h_nontrivial : Assumptions.CondSpaceNontrivial μ₁
  h_convex : Assumptions.SliceClassConvex μ₂ μW M
  h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
        valueγ valueα
  h_riesz : FixedKernelLowerConsumerProposal.SourceFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain
  h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain
  h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ
  h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
        Qhat) normG normK r Φ
  h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃
  h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat)
        normG normK r valueγ valueα
  h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p Phat) (q
        Qhat) normG normK r valueγ valueα L₁ L₂
  h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p Phat) (q Qhat)
        normG normK r ct valueγ valueα L₂
  h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG
        normK r ct valueγ valueα L₁
  h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG
        normK χ r
  h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK
        χ r ct Lχ₂ Lχ₃
  h_directions : Assumptions.MainDirectionsWithLaw μ₁ μ₂ μW M model Phat Qhat p q
        (p Phat) (q Qhat) normG normK χ γClass αClass true false
  h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q
  h_quantile : 1 / 2 < ξ ∧ ξ < 1
  h_floorConstant : 0 < cmin
  h_affine : Assumptions.MixedBiasAffineScore ρ
  h_score : ∀ PQ ∈ model, Definitions.ScoreMoment PQ.1 γ ρ

end Papers.GeneralFunctional.FixedKernelPin70SourceDraft

end FinalSourcePin70Part0

section FinalSourcePin70Part1
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.FixedKernelPin70SourceDraft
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

/-- [The bundle records the complete supplying inputs of the public source-rebased non-affine lower theorem, including fixed-kernel Riesz data and nonzero diagonal curvature, and assumes no lower-rate conclusion.](goal) -/
structure SourceNonaffineSupplyingHypotheses : Prop where
  h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
  h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG
  h_normK : IsDirectionNorm (μ₁.prod μ₂) normK
  h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
        → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
        o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g)
  h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
        Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
        ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k)
  h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
        Phat) (q Qhat)
  h_nontrivial : Assumptions.CondSpaceNontrivial μ₁
  h_convex : Assumptions.SliceClassConvex μ₂ μW M
  h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
        valueγ valueα
  h_riesz : FixedKernelLowerConsumerProposal.SourceFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain
  h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain
  h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ
  h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
        Qhat) normG normK r Φ
  h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃
  h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat)
        normG normK r valueγ valueα
  h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p Phat) (q
        Qhat) normG normK r valueγ valueα L₁ L₂
  h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p Phat) (q Qhat)
        normG normK r ct valueγ valueα L₂
  h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG
        normK r ct valueγ valueα L₁
  h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG
        normK χ r
  h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK
        χ r ct Lχ₂ Lχ₃
  h_directions : Assumptions.MainDirectionsWithLaw μ₁ μ₂ μW M model Phat Qhat p q
        (p Phat) (q Qhat) normG normK χ γClass αClass true true
  h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q
  h_quantile : 1 / 2 < ξ ∧ ξ < 1
  h_floorConstant : 0 < cmin

end Papers.GeneralFunctional.FixedKernelPin70SourceDraft

end FinalSourcePin70Part1

section FinalSourcePin70Part2
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.FixedKernelPin70SourceDraft
open FixedKernelUniformSourceDraft FixedKernelAffineSourceDraft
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


variable
  (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Kernel (Z₁ × Z₂) W)
  (mean : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ → ℝ)

/-- [The source overview inputs combine the appropriate source-rebased lower branch with one upper envelope whose six constants precede all nuisance radii and candidates. The same fixed kernel and derivative witness link both parts.](goal) -/
structure SourceFixedKernelPin70SupplyingInputs where
  lower : SourceMixedBiasSupplyingHypotheses (κ := κ) (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) ∨ SourceNonaffineSupplyingHypotheses (κ := κ) (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ)
  upper : SixConstantKernelEnvelope (μ₁.prod μ₂) μW model p κ ρ γ α νρ mean m₁ domain
    (γ Phat) (α Phat Qhat)

/-- [Either source supplying lower branch entails the required quantile interval.](goal) Use [the source overview supplying inputs](hyp:S). -/
lemma source_supplying_inputs_quantile (S : SourceFixedKernelPin70SupplyingInputs (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) κ mean) : 1 / 2 < ξ ∧ ξ < 1 := by
  rcases S.lower with H | H
  · exact H.h_quantile
  · exact H.h_quantile

/-- [The substantive source-rebased lower inputs and uniform fixed-kernel upper envelope give the matching lower rate and candidate-uniform quantile attainability. The affine rate omits the quadratic term and the original sequence/sample quantifiers remain.](goal) Use [the source overview supplying inputs](hyp:S). -/
theorem source_fixed_kernel_pin70_supplied_overview (S : SourceFixedKernelPin70SupplyingInputs (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) κ mean) :
    ((∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainMixedBiasToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) (source_supplying_inputs_quantile (S := S)).1, (source_supplying_inputs_quantile (S := S)).2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N))) ∧ (∀ εg εa : ℝ≥0, (εg : ℝ) ≤ S.upper.r2 →
      ∀ PQ ∈ fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) εg εa,
      ∀ N : ℕ, ∀ hN : 0 < N,
      ENNReal.ofReal (absoluteErrorQuantile (jointSampleLaw PQ.1 PQ.2 N)
        (fun sample => Definitions.DmlEstimator N hN m₁ ρ (γ Phat) (α Phat Qhat) sample.1 sample.2)
        (Definitions.CsTargetFunctional m₁ γ PQ.1 PQ.2) ξ) ≤
      ENNReal.ofReal (Real.sqrt (2/(1-ξ)) *
        (S.upper.C*(εa : ℝ)*(εg : ℝ) +
          (S.upper.Cm+S.upper.A*S.upper.Cρ)*(Real.sqrt N)⁻¹)))) ∨ ((∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) (source_supplying_inputs_quantile (S := S)).1, (source_supplying_inputs_quantile (S := S)).2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N))) ∧ (∀ εg εa : ℝ≥0, (εg : ℝ) ≤ S.upper.r2 →
      ∀ PQ ∈ fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) εg εa,
      ∀ N : ℕ, ∀ hN : 0 < N,
      ENNReal.ofReal (absoluteErrorQuantile (jointSampleLaw PQ.1 PQ.2 N)
        (fun sample => Definitions.DmlEstimator N hN m₁ ρ (γ Phat) (α Phat Qhat) sample.1 sample.2)
        (Definitions.CsTargetFunctional m₁ γ PQ.1 PQ.2) ξ) ≤
      ENNReal.ofReal (Real.sqrt (2/(1-ξ)) *
        (S.upper.C*(εa : ℝ)*(εg : ℝ) + S.upper.A*S.upper.C2*(εg : ℝ)^2 +
          (S.upper.Cm+S.upper.A*S.upper.Cρ)*(Real.sqrt N)⁻¹)))) := by
  rcases S.lower with H | H
  · left
    constructor
    · exact FixedKernelLowerPublicSource.SourceMainMixedBiasLaw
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
        (h_anchor := H.h_anchor)
        (h_normG := H.h_normG)
        (h_normK := H.h_normK)
        (h_normModG := H.h_normModG)
        (h_normModK := H.h_normModK)
        (h_density := H.h_density)
        (h_nontrivial := H.h_nontrivial)
        (h_convex := H.h_convex)
        (h_slice := H.h_slice)
        (h_riesz := H.h_riesz)
        (h_integrable := H.h_integrable)
        (h_representation := H.h_representation)
        (h_dominated := H.h_dominated)
        (h_neighborhood := H.h_neighborhood)
        (h_nuisanceC2 := H.h_nuisanceC2)
        (h_nuisanceBounds := H.h_nuisanceBounds)
        (h_remainder := H.h_remainder)
        (h_change := H.h_change)
        (h_targetC2 := H.h_targetC2)
        (h_hessian := H.h_hessian)
        (h_directions := H.h_directions)
        (h_owner := H.h_owner)
        (h_quantile := H.h_quantile)
        (h_floorConstant := H.h_floorConstant)
        (h_affine := H.h_affine)
        (h_score := H.h_score)
    · intro εg εa hRadius
      let U := envelope_at_radii (μ₁.prod μ₂) μW model p κ ρ γ α νρ mean m₁ domain
        (γ Phat) (α Phat Qhat) S.upper εg εa hRadius
      have hQuant := source_supplying_inputs_quantile (S := S)
      have hAffine : Assumptions.UpperAffineSubcase ρ := H.h_affine
      simpa only [U, envelope_at_radii, Definitions.CsTargetFunctional] using
        affine_fixed_kernel_candidate_quantile (μ₁.prod μ₂) μW
          (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) εg εa)
          p κ ρ m₁ γ (γ Phat) (α Phat Qhat) domain εg εa U hAffine ξ
          (lt_trans (by norm_num) hQuant.1) hQuant.2
  · right
    constructor
    · exact FixedKernelLowerPublicSource.SourceMainLaw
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
        (h_anchor := H.h_anchor)
        (h_normG := H.h_normG)
        (h_normK := H.h_normK)
        (h_normModG := H.h_normModG)
        (h_normModK := H.h_normModK)
        (h_density := H.h_density)
        (h_nontrivial := H.h_nontrivial)
        (h_convex := H.h_convex)
        (h_slice := H.h_slice)
        (h_riesz := H.h_riesz)
        (h_integrable := H.h_integrable)
        (h_representation := H.h_representation)
        (h_dominated := H.h_dominated)
        (h_neighborhood := H.h_neighborhood)
        (h_nuisanceC2 := H.h_nuisanceC2)
        (h_nuisanceBounds := H.h_nuisanceBounds)
        (h_remainder := H.h_remainder)
        (h_change := H.h_change)
        (h_targetC2 := H.h_targetC2)
        (h_hessian := H.h_hessian)
        (h_directions := H.h_directions)
        (h_owner := H.h_owner)
        (h_quantile := H.h_quantile)
        (h_floorConstant := H.h_floorConstant)
    · intro εg εa hRadius
      let U := envelope_at_radii (μ₁.prod μ₂) μW model p κ ρ γ α νρ mean m₁ domain
        (γ Phat) (α Phat Qhat) S.upper εg εa hRadius
      have hQuant := source_supplying_inputs_quantile (S := S)
      simpa only [U, envelope_at_radii, Definitions.CsTargetFunctional] using
        fixed_kernel_candidate_uniform_quantile (μ₁.prod μ₂) μW
          (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) εg εa)
          p κ ρ m₁ γ (γ Phat) (α Phat Qhat) domain εg εa U ξ
          (lt_trans (by norm_num) hQuant.1) hQuant.2
end Papers.GeneralFunctional.FixedKernelPin70SourceDraft

end FinalSourcePin70Part2

section FinalSourcePin70Part3
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.FixedKernelUpperLowerLinkage
open FixedKernelLowerConsumerProposal

/-- [The lower source representer and the upper target-extension representer agree almost everywhere as versions of the same population L2 vector, by uniqueness of the same dense-domain extension.](goal) Use [the reference spaces](hyp:Z,W), [the actual training and target laws](hyp:P,Q), [the true regression version](hyp:γ), [the auxiliary version](hyp:α), [the target representer](hyp:νm), [the conditional-score derivative](hyp:νρ), [the target moment map](hyp:m₁), [the nuisance function domain](hyp:H), [the fixed-kernel source Riesz data](hyp:core), [the bounded linear extension](hyp:L), [the first extension agreement](hyp:hL). -/
lemma source_representer_ae_upper_riesz
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (γ α νm νρ : Z → ℝ) (m₁ : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ))
    (core : SourceRieszAt P Q γ α νm νρ m₁ H)
    (L : StrongDual ℝ (PopulationL2 P))
    (hL : RieszMomentComponents.IsTargetMomentExtension P Q m₁ H L) :
    (Definitions.RieszRepresenter P L : Z → ℝ) =ᵐ[(trainingMarginal P : Measure Z)] νm := by
  obtain ⟨hν,L₀,hRep,hAgree⟩ := core.representation
  have hL₀ : RieszMomentComponents.IsTargetMomentExtension P Q m₁ H L₀ :=
    ⟨core.dense,hL.2.1,
      TargetDifferentialComponents.extends_domain_of_witnesses P H
        (fun f => ∫ z, m₁ z f ∂(Q : Measure Z)) L₀ hAgree⟩
  have hUnique : L₀ = L := RieszMomentComponents.extension_unique P Q m₁ H L₀ L hL₀ hL
  have hVersion := RieszMomentComponents.Formula.chosen_riesz_ae P L₀ νm hν hRep
  rw [hUnique] at hVersion
  exact hVersion

/-- [The upper quotient weight agrees almost everywhere with the actual lower-source auxiliary class using the same derivative witness and unique target extension.](goal) Use [the reference spaces](hyp:Z,W), [the actual training and target laws](hyp:P,Q), [the true regression version](hyp:γ), [the auxiliary version](hyp:α), [the target representer](hyp:νm), [the conditional-score derivative](hyp:νρ), [the bounded auxiliary version](hyp:w), [the target moment map](hyp:m₁), [the nuisance function domain](hyp:H), [the fixed-kernel source Riesz data](hyp:core), [the bounded linear extension](hyp:L), [the first extension agreement](hyp:hL), [the actual negative Riesz quotient identity](hyp:hWeight). -/
lemma upper_weight_ae_source_auxiliary
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (γ α νm νρ w : Z → ℝ) (m₁ : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ))
    (core : SourceRieszAt P Q γ α νm νρ m₁ H)
    (L : StrongDual ℝ (PopulationL2 P))
    (hL : RieszMomentComponents.IsTargetMomentExtension P Q m₁ H L)
    (hWeight : ∀ᵐ z ∂(trainingMarginal P : Measure Z),
      w z = -(Definitions.RieszRepresenter P L : Z → ℝ) z / νρ z) :
    w =ᵐ[(trainingMarginal P : Measure Z)] α := by
  have hRepresenter := source_representer_ae_upper_riesz P Q γ α νm νρ m₁ H core L hL
  filter_upwards [hWeight,core.auxiliary_quotient,hRepresenter] with z hw hα hν
  rw [hw,hα,hν]

-- keep: Currently unused saved-checkpoint/API compatibility endpoint upper_auxiliary_error_eq_source_error in SourcePin70Components; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [The entire extended L2 auxiliary error is unchanged when the upper quotient weight replaces its almost-everywhere equal lower-source auxiliary version, even without a finite error bound.](goal) Use [the reference spaces](hyp:Z,W), [the actual training and target laws](hyp:P,Q), [the true regression version](hyp:γ), [the auxiliary version](hyp:α), [the target representer](hyp:νm), [the conditional-score derivative](hyp:νρ), [the bounded auxiliary version](hyp:w), [the fitted auxiliary version](hyp:ahat), [the target moment map](hyp:m₁), [the nuisance function domain](hyp:H), [the fixed-kernel source Riesz data](hyp:core), [the bounded linear extension](hyp:L), [the first extension agreement](hyp:hL), [the actual negative Riesz quotient identity](hyp:hWeight). -/
lemma upper_auxiliary_error_eq_source_error
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (γ α νm νρ w ahat : Z → ℝ) (m₁ : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ))
    (core : SourceRieszAt P Q γ α νm νρ m₁ H)
    (L : StrongDual ℝ (PopulationL2 P))
    (hL : RieszMomentComponents.IsTargetMomentExtension P Q m₁ H L)
    (hWeight : ∀ᵐ z ∂(trainingMarginal P : Measure Z),
      w z = -(Definitions.RieszRepresenter P L : Z → ℝ) z / νρ z) :
    l2Error (trainingMarginal P : Measure Z) ahat w =
      l2Error (trainingMarginal P : Measure Z) ahat α := by
  have hSame := upper_weight_ae_source_auxiliary P Q γ α νm νρ w m₁ H core L hL hWeight
  unfold l2Error
  apply eLpNorm_congr_ae
  exact hSame.mono (fun z hz => congrArg (fun t : ℝ => ahat z-t) hz)

/-- [Membership in the actual lower-source fitted uncertainty class gives the upper quotient weight’s required L2 membership and error bound, rather than assuming an independent upper-accuracy premise.](goal) Use [the reference spaces](hyp:Z,W), [the actual training and target laws](hyp:P,Q), [the nuisance error radii](hyp:εa,εg), [the law-pair model](hyp:model), [the true regression version](hyp:γ), [the auxiliary version](hyp:α), [the target representer](hyp:νm), [the conditional-score derivative](hyp:νρ), [the target moment map](hyp:m₁), [the nuisance function domain](hyp:H), [the fitted regression](hyp:γhat), [the fitted auxiliary version](hyp:ahat), [membership of the actual law pair in the model](hyp:hPQ), [the fixed-kernel source Riesz data](hyp:core), [the bounded linear extension](hyp:L), [the first extension agreement](hyp:hL), [the bounded auxiliary version](hyp:w), [the actual negative Riesz quotient identity](hyp:hWeight). -/
lemma candidate_derives_upper_auxiliary_accuracy
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (νρ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ))
    (γhat ahat : Z → ℝ) (εg εa : ℝ≥0)
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (hPQ : (P,Q) ∈ fittedUncertaintyClass model γ α γhat ahat εg εa)
    (core : SourceRieszAt P Q (γ P) (α P Q) (νm P Q) (νρ P) m₁ H)
    (L : StrongDual ℝ (PopulationL2 P))
    (hL : RieszMomentComponents.IsTargetMomentExtension P Q m₁ H L)
    (w : Z → ℝ)
    (hWeight : ∀ᵐ z ∂(trainingMarginal P : Measure Z),
      w z = -(Definitions.RieszRepresenter P L : Z → ℝ) z / νρ P z) :
    MemLp (fun z => ahat z-w z) 2 (trainingMarginal P : Measure Z) ∧
      eLpNorm (fun z => ahat z-w z) 2 (trainingMarginal P : Measure Z) ≤ (εa : ℝ≥0∞) := by
  have hSame := upper_weight_ae_source_auxiliary P Q (γ P) (α P Q) (νm P Q) (νρ P)
    w m₁ H core L hL hWeight
  rcases hPQ with ⟨_hModel,_hγhat,hahat,_hγ,hα,_heγ,heα⟩
  have hErrorLp : MemLp (fun z => ahat z-α P Q z) 2 (trainingMarginal P : Measure Z) :=
    ⟨(hahat.sub hα).aestronglyMeasurable,
      lt_of_le_of_lt heα ENNReal.coe_lt_top⟩
  have hDifference : (fun z => ahat z-w z) =ᵐ[(trainingMarginal P : Measure Z)]
      (fun z => ahat z-α P Q z) := hSame.mono (fun z hz => congrArg (fun t : ℝ => ahat z-t) hz)
  refine ⟨(memLp_congr_ae hDifference).2 hErrorLp,?_⟩
  rw [eLpNorm_congr_ae hDifference]
  exact heα
end Papers.GeneralFunctional.FixedKernelUpperLowerLinkage

namespace Papers.GeneralFunctional.FixedKernelUpperLowerLinkage
open FixedKernelLowerConsumerProposal FixedKernelPin70SourceDraft
-- keep: Currently unused saved-checkpoint/API compatibility endpoint pin70_envelope_weight_and_accuracy in SourcePin70Components; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [The source overview fields identify the upper and lower auxiliary versions, and actual candidate membership supplies the complete upper auxiliary error certificate.](goal) Use [the reference spaces](hyp:Z,W,E), [the reference measures](hyp:μZ,μW), [the law-pair model](hyp:model), [the training density presentation](hyp:p), [the actual fixed conditional kernel](hyp:κ), [the observation score](hyp:ρ), [the true regression version](hyp:γ), [the auxiliary version](hyp:α), [the target representer](hyp:νm), [the conditional-score derivative](hyp:νρ), [the chosen conditional score family](hyp:mean), [the target moment map](hyp:m₁), [the nuisance function domain](hyp:H), [the fitted regression](hyp:γhat), [the fitted auxiliary version](hyp:ahat), [the fixed-kernel source Riesz data](hyp:hSource). -/
lemma pin70_envelope_weight_and_accuracy
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (κ : ProbabilityMeasure (Z × W) → ProbabilityTheory.Kernel Z W)
    (ρ : Z × W → ℝ → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (νρ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (mean : ProbabilityMeasure (Z × W) → Z → ℝ → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ)) (γhat ahat : Z → ℝ)
    (hSource : SourceFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ H)
    (E : SixConstantKernelEnvelope μZ μW model p κ ρ γ α νρ mean m₁ H γhat ahat) :
    ∀ εg εa : ℝ≥0, (εg : ℝ) ≤ E.r2 →
      ∀ PQ, ∀ _hPQ : PQ ∈ fittedUncertaintyClass model γ α γhat ahat εg εa,
        E.weight PQ =ᵐ[(trainingMarginal PQ.1 : Measure Z)] α PQ.1 PQ.2 ∧
        MemLp (fun z => ahat z-E.weight PQ z) 2 (trainingMarginal PQ.1 : Measure Z) ∧
        eLpNorm (fun z => ahat z-E.weight PQ z) 2
          (trainingMarginal PQ.1 : Measure Z) ≤ (εa : ℝ≥0∞) := by
  intro εg εa hRadius PQ hPQ
  let I := E.per_radii εg εa hRadius PQ hPQ
  have core := (hSource PQ hPQ.1).1
  have hL := E.target_extension PQ hPQ.1
  refine ⟨upper_weight_ae_source_auxiliary PQ.1 PQ.2 (γ PQ.1) (α PQ.1 PQ.2)
    (νm PQ.1 PQ.2) (νρ PQ.1) (E.weight PQ) m₁ H core (E.extension PQ) hL I.hWeight,?_⟩
  exact candidate_derives_upper_auxiliary_accuracy model γ α νm νρ m₁ H γhat ahat εg εa
    PQ.1 PQ.2 hPQ core (E.extension PQ) hL (E.weight PQ) I.hWeight
end Papers.GeneralFunctional.FixedKernelUpperLowerLinkage

end FinalSourcePin70Part3

