module

public import Papers.GeneralFunctional.AteLowerComponents
public import Papers.GeneralFunctional.GeneralFeasibleBumpReviewProposal
public import Papers.GeneralFunctional.Helpers.PresentationBridges
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.Ext
public import Mathlib.Tactic.SplitIfs
public import Papers.GeneralFunctional.LawInvariantComponents
public import Papers.GeneralFunctional.Helpers.TargetRegularity
public import Papers.GeneralFunctional.Helpers.Representation
public import Papers.GeneralFunctional.Helpers.SourceOwnerPaths
public import Papers.GeneralFunctional.Helpers.SelectedNuisanceCompatibility
public import Papers.GeneralFunctional.ParametricPathComponents
public import Papers.GeneralFunctional.Helpers.Alternatives
public import Papers.GeneralFunctional.BumpPresentationComponents
public import Papers.GeneralFunctional.Helpers.Risk
public import Papers.GeneralFunctional.FixedKernelLowerSourceComponents
public import Papers.GeneralFunctional.AECase2RiskComponents
public import Papers.GeneralFunctional.SourcePin70Components
public import Papers.GeneralFunctional.FixedKernelCanonicalSourceComponents
public import Papers.GeneralFunctional.AlignmentV2NaturalMainComponents
public import Papers.GeneralFunctional.AlignmentV2SupportComponents
public import Papers.GeneralFunctional.AcceptedSourceReadings
public import Papers.GeneralFunctional.AlignmentV2NaturalDifferentialComponents
public import Papers.GeneralFunctional.AcceptedSourceRegistrationComponents

/-!
# AlignmentV2NaturalOverviewComponents

Existing source interfaces and checked proofs, exported through the module system.
-/

@[expose] public section

section NaturalOverviewPart0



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

end NaturalOverviewPart0


section NaturalOverviewPart2

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.NaturalOverviewProposal
open RawCommonVersionsProposal FactoryUniformityRepair
open FixedKernelLowerCanonicalSource ConditionalFamilySourceDraft FixedKernelUniformSourceDraft FixedKernelAffineSourceDraft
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


/-- [The mixed-bias supplying record retains admissible anchors, direction-size and modulation bounds, density and slicing conditions, fixed-kernel Riesz and integrability identities, target representation and differentiation, nuisance and target regularity, natural modulated directions, the complete owner, quantile and floor constants, affine score and zero score moment](goal). -/
structure NaturalMixedBiasSupplyingHypotheses : Prop where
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
  h_directions : SourceMainDirectionsWithLaw μ₁ μ₂ μW model Phat Qhat p q
        normG normK χ γClass αClass true false
  h_owner : SourceOwnerComplete μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q
  h_quantile : 1 / 2 < ξ ∧ ξ < 1
  h_floorConstant : 0 < cmin
  h_affine : Assumptions.MixedBiasAffineScore ρ
  h_score : ∀ PQ ∈ model, Definitions.ScoreMoment PQ.1 γ ρ


/-- [The nonaffine supplying record retains admissible anchors, direction-size and modulation bounds, density and slicing conditions, fixed-kernel Riesz and integrability identities, target representation and differentiation, nuisance and target regularity, natural modulated directions with diagonal curvature, the complete owner, quantile and floor constants](goal). -/
structure NaturalNonaffineSupplyingHypotheses : Prop where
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
  h_directions : SourceMainDirectionsWithLaw μ₁ μ₂ μW model Phat Qhat p q
        normG normK χ γClass αClass true true
  h_owner : SourceOwnerComplete μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q
  h_quantile : 1 / 2 < ξ ∧ ξ < 1
  h_floorConstant : 0 < cmin


/-- Use [the natural lower supplying record](hyp:H). [Positive constants precede all vanishing radius sequences satisfying the eventual parametric floors, and the full product-radius plus inverse-square-root-sample lower bound holds on the original fitted class at every sufficiently large positive sample count](goal). -/
def NaturalMixedLowerClaim (H : NaturalMixedBiasSupplyingHypotheses (κ := κ) (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ)) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainMixedBiasToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) H.h_quantile.1, H.h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N))


/-- [Every natural mixed-bias supplying record entails its complete original fitted-class lower claim, with product-radius and inverse-square-root-sample terms and constants before radius sequences](goal). -/
lemma natural_mixed_lower (H : NaturalMixedBiasSupplyingHypotheses (κ := κ) (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ)) : NaturalMixedLowerClaim (κ := κ) (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) H := by
  exact SourceMainMixedBiasNaturalLaw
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


/-- Use [the natural lower supplying record](hyp:H). [Positive constants precede all vanishing radius sequences satisfying the eventual parametric floors, and the full product-radius plus squared-regression-radius plus inverse-square-root-sample lower bound holds on the original fitted class at every sufficiently large positive sample count](goal). -/
def NaturalGeneralLowerClaim (H : NaturalNonaffineSupplyingHypotheses (κ := κ) (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ)) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) H.h_quantile.1, H.h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N))


/-- [Every natural nonaffine supplying record entails its complete original fitted-class lower claim, with product-radius, squared-regression-radius and inverse-square-root-sample terms and constants before radius sequences](goal). -/
lemma natural_general_lower (H : NaturalNonaffineSupplyingHypotheses (κ := κ) (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ)) : NaturalGeneralLowerClaim (κ := κ) (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) H := by
  exact SourceMainNaturalLaw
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

end Papers.GeneralFunctional.NaturalOverviewProposal







end NaturalOverviewPart2


section NaturalOverviewPart3

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.NaturalOverviewProposal
open FactoryUniformityRepair FixedKernelUniformSourceDraft FixedKernelAffineSourceDraft ConditionalFamilySourceDraft

/-- Use [the covariate and outcome carrier types](hyp:Z,W), [the fixed conditional kernel family](hyp:κ). [For every fixed fitted class with its own six-constant source upper package, DML has the stated quantile bound uniformly over its candidates and positive sample counts; the affine-score subcase removes the quadratic regression-error term without requiring an envelope over unrelated radius pairs](goal). -/
def NaturalClassUpperStatement (Z W : Type*) [MeasurableSpace Z] [MeasurableSpace W]
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W) : Prop :=
  ∀ (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (ρ : Z × W → ℝ → ℝ) (m₁ : Z → (Z → ℝ) → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (a : ProbabilityMeasure (Z × W) → Z → ℝ)
    (mean : ProbabilityMeasure (Z × W) → Z → ℝ → ℝ)
    (γhat ahat : Z → ℝ) (domain : Set (Z → ℝ)) (εd εa : ℝ≥0)
    (E : SixConstantKernelClassInputs μZ μW model p κ ρ γ α a mean m₁ domain γhat ahat εd εa)
    (ξ : ℝ), 0 < ξ → ξ < 1 →
    (∀ PQ ∈ fittedUncertaintyClass model γ α γhat ahat εd εa, ∀ n : ℕ, ∀ hn : 0 < n,
      ENNReal.ofReal (absoluteErrorQuantile (jointSampleLaw PQ.1 PQ.2 n)
        (fun sample => Definitions.DmlEstimator n hn m₁ ρ γhat ahat sample.1 sample.2)
        (∫ z, m₁ z (γ PQ.1) ∂(PQ.2 : Measure Z)) ξ) ≤
      ENNReal.ofReal (Real.sqrt (2/(1-ξ)) *
        (E.C*(εa : ℝ)*(εd : ℝ) + E.A*E.C2*(εd : ℝ)^2 +
          (E.Cm+E.A*E.Cρ)*(Real.sqrt n)⁻¹))) ∧
    (Assumptions.UpperAffineSubcase ρ →
      ∀ PQ ∈ fittedUncertaintyClass model γ α γhat ahat εd εa, ∀ n : ℕ, ∀ hn : 0 < n,
      ENNReal.ofReal (absoluteErrorQuantile (jointSampleLaw PQ.1 PQ.2 n)
        (fun sample => Definitions.DmlEstimator n hn m₁ ρ γhat ahat sample.1 sample.2)
        (∫ z, m₁ z (γ PQ.1) ∂(PQ.2 : Measure Z)) ξ) ≤
      ENNReal.ofReal (Real.sqrt (2/(1-ξ)) *
        (E.C*(εa : ℝ)*(εd : ℝ) + (E.Cm+E.A*E.Cρ)*(Real.sqrt n)⁻¹)))

/-- [The fixed-class DML upper assertion holds for the given conditional-kernel family, including its affine-score bound without the quadratic regression-error term](goal). -/
lemma naturalClassUpperStatement {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W) : NaturalClassUpperStatement Z W κ := by
  intro μZ μW _ _ model p ρ m₁ γ α a mean γhat ahat domain εd εa E ξ hξ hξ1
  constructor
  · exact class_uniform_quantile μZ μW model p κ ρ m₁ γ α a mean γhat ahat domain εd εa E ξ hξ hξ1
  · intro hAffine
    exact affine_fixed_kernel_candidate_quantile μZ μW
      (fittedUncertaintyClass model γ α γhat ahat εd εa) p κ ρ m₁ γ γhat ahat domain εd εa
      (class_to_uniform μZ μW model p κ ρ γ α a mean m₁ domain γhat ahat εd εa E) hAffine ξ hξ hξ1

/-- Use [the covariate and outcome carrier types](hyp:Z,W), [the fixed conditional kernel family](hyp:κ). [One six-constant tuple for the specified family of radius-pair classes gives the DML quantile bound at every positive sample index and every candidate in that index’s class; the affine-score subcase omits the quadratic term](goal). -/
def NaturalSequenceUpperStatement (Z W : Type*) [MeasurableSpace Z] [MeasurableSpace W]
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W) : Prop :=
  ∀ (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (ρ : Z × W → ℝ → ℝ) (m₁ : Z → (Z → ℝ) → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (a : ProbabilityMeasure (Z × W) → Z → ℝ)
    (mean : ProbabilityMeasure (Z × W) → Z → ℝ → ℝ)
    (γhat ahat : Z → ℝ) (domain : Set (Z → ℝ)) (εd εa : ℕ → ℝ≥0)
    (E : SixConstantKernelClassFamilyInputs μZ μW model p κ ρ γ α a mean m₁ domain γhat ahat εd εa)
    (ξ : ℝ), 0 < ξ → ξ < 1 →
    (∀ n : ℕ, ∀ hn : 0 < n, ∀ PQ ∈ fittedUncertaintyClass model γ α γhat ahat (εd n) (εa n),
      ENNReal.ofReal (absoluteErrorQuantile (jointSampleLaw PQ.1 PQ.2 n)
        (fun sample => Definitions.DmlEstimator n hn m₁ ρ γhat ahat sample.1 sample.2)
        (∫ z, m₁ z (γ PQ.1) ∂(PQ.2 : Measure Z)) ξ) ≤
      ENNReal.ofReal (Real.sqrt (2/(1-ξ)) *
        (E.C*(εa n : ℝ)*(εd n : ℝ) + E.A*E.C2*(εd n : ℝ)^2 +
          (E.Cm+E.A*E.Cρ)*(Real.sqrt n)⁻¹))) ∧
    (Assumptions.UpperAffineSubcase ρ →
      ∀ n : ℕ, ∀ hn : 0 < n, ∀ PQ ∈ fittedUncertaintyClass model γ α γhat ahat (εd n) (εa n),
      ENNReal.ofReal (absoluteErrorQuantile (jointSampleLaw PQ.1 PQ.2 n)
        (fun sample => Definitions.DmlEstimator n hn m₁ ρ γhat ahat sample.1 sample.2)
        (∫ z, m₁ z (γ PQ.1) ∂(PQ.2 : Measure Z)) ξ) ≤
      ENNReal.ofReal (Real.sqrt (2/(1-ξ)) *
        (E.C*(εa n : ℝ)*(εd n : ℝ) + (E.Cm+E.A*E.Cρ)*(Real.sqrt n)⁻¹)))

/-- [The DML upper assertion for a specified radius-class family holds for the given conditional-kernel family, with its constants common across the family and its affine-score specialization](goal). -/
lemma naturalSequenceUpperStatement {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W) : NaturalSequenceUpperStatement Z W κ := by
  intro μZ μW _ _ model p ρ m₁ γ α a mean γhat ahat domain εd εa E ξ hξ hξ1
  constructor
  · intro n hn PQ hPQ
    exact (naturalClassUpperStatement κ μZ μW model p ρ m₁ γ α a mean γhat ahat domain
      (εd n) (εa n) (family_at_index μZ μW model p κ ρ γ α a mean m₁ domain γhat ahat εd εa E n)
      ξ hξ hξ1).1 PQ hPQ n hn
  · intro hAffine n hn PQ hPQ
    exact (naturalClassUpperStatement κ μZ μW model p ρ m₁ γ α a mean γhat ahat domain
      (εd n) (εa n) (family_at_index μZ μW model p κ ρ γ α a mean m₁ domain γhat ahat εd εa E n)
      ξ hξ hξ1).2 hAffine PQ hPQ n hn

end Papers.GeneralFunctional.NaturalOverviewProposal

end NaturalOverviewPart3


section NaturalOverviewPart4

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.NaturalOverviewProposal
open RawCommonVersionsProposal FactoryUniformityRepair FixedKernelLowerCanonicalSource ConditionalFamilySourceDraft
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


/-- [The natural mixed-bias and nonaffine supplying conditions imply their respective complete lower bounds, while the separately conditioned pointwise, fixed-class and fixed-family source DML upper statements all hold; no upper condition is inferred from the lower assumptions alone](goal). -/
theorem SourceTheorem1NaturalLaw :
    (∀ H : NaturalMixedBiasSupplyingHypotheses (κ := κ) (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ), NaturalMixedLowerClaim (κ := κ) (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) H) ∧
    (∀ H : NaturalNonaffineSupplyingHypotheses (κ := κ) (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ), NaturalGeneralLowerClaim (κ := κ) (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) H) ∧
    SourceOverviewUpperStatement (Z₁ × Z₂) W κ ∧
    NaturalClassUpperStatement (Z₁ × Z₂) W κ ∧
    NaturalSequenceUpperStatement (Z₁ × Z₂) W κ := by
  refine ⟨?_,?_,sourceOverviewUpperStatement κ,naturalClassUpperStatement κ,naturalSequenceUpperStatement κ⟩
  · intro H
    exact natural_mixed_lower (κ := κ) (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) H
  · intro H
    exact natural_general_lower (κ := κ) (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) H

variable (mean : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ → ℝ)

/-- Use [the regression and auxiliary radii](hyp:εg,εa). [At the supplied radii, the source supplying data consist of a natural mixed-bias or nonaffine lower record and six-constant upper inputs uniform on exactly that fitted class](goal). -/
structure SourceNaturalSupplyingAtRadii (εg εa : ℝ≥0) where
  lower : NaturalMixedBiasSupplyingHypotheses (κ := κ) (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) ∨ NaturalNonaffineSupplyingHypotheses (κ := κ) (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ)
  upper : SixConstantKernelClassInputs (μ₁.prod μ₂) μW model p κ ρ γ α νρ mean m₁ domain
    (γ Phat) (α Phat Qhat) εg εa

/-- Use [the regression and auxiliary radii](hyp:εg,εa). [At the supplied radii, the pin90 reading asserts that the natural lower-and-class-upper supplying data are inhabited, with law-level directions, the complete common-version owner and class-local upper constants](goal). -/
def SourcePin90NaturalAtRadii (εg εa : ℝ≥0) : Prop :=
  Nonempty (SourceNaturalSupplyingAtRadii (κ := κ) (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) (mean := mean) εg εa)

/-- Use [the regression and auxiliary radii](hyp:εg,εa). [The natural supplying data place the quantile level strictly between one half and one](goal). -/
lemma sourceNaturalSupplying_quantile (εg εa : ℝ≥0)
    (S : SourceNaturalSupplyingAtRadii (κ := κ) (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) (mean := mean) εg εa) : 1/2 < ξ ∧ ξ < 1 := by
  rcases S.lower with H | H
  · exact H.h_quantile
  · exact H.h_quantile

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- sourceNaturalSupplying_weight_and_accuracy in AlignmentV2NaturalOverviewComponents;
-- retain the existing proof/interface under the explicit old-proof preservation
-- instruction, without asserting current reachability.
/-- Use [the regression and auxiliary radii](hyp:εg,εa). [For every candidate in the corresponding fitted class, the constructed upper weight equals the actual auxiliary almost everywhere under the candidate training marginal, and the fitted auxiliary error is in L2 with norm at most the auxiliary radius](goal). -/
lemma sourceNaturalSupplying_weight_and_accuracy (εg εa : ℝ≥0)
    (S : SourceNaturalSupplyingAtRadii (κ := κ) (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) (mean := mean) εg εa) :
    ∀ PQ, ∀ _hPQ : PQ ∈ fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) εg εa,
      S.upper.weight PQ =ᵐ[(trainingMarginal PQ.1 : Measure (Z₁ × Z₂))] α PQ.1 PQ.2 ∧
      MemLp (fun z => α Phat Qhat z-S.upper.weight PQ z) 2 (trainingMarginal PQ.1 : Measure (Z₁ × Z₂)) ∧
      eLpNorm (fun z => α Phat Qhat z-S.upper.weight PQ z) 2
        (trainingMarginal PQ.1 : Measure (Z₁ × Z₂)) ≤ (εa : ℝ≥0∞) := by
  have hSource : FixedKernelLowerConsumerProposal.SourceFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain := by
    rcases S.lower with H | H
    · exact H.h_riesz
    · exact H.h_riesz
  exact class_weight_and_accuracy (μ₁.prod μ₂) μW model p κ ρ γ α νm νρ mean m₁ domain
    (γ Phat) (α Phat Qhat) hSource εg εa S.upper

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- sourcePin90NaturalAtRadii_bounds in AlignmentV2NaturalOverviewComponents; retain
-- the existing proof/interface under the explicit old-proof preservation instruction,
-- without asserting current reachability.
/-- Use [the regression and auxiliary radii](hyp:εg,εa), [inhabited natural supplying data at the specified radii](hyp:h90). [The inhabited natural supplying condition yields its witnessed mixed or general lower claim and class-uniform DML quantile bounds on the same target; the affine-score upper branch drops the quadratic term](goal). -/
lemma sourcePin90NaturalAtRadii_bounds (εg εa : ℝ≥0)
    (h90 : SourcePin90NaturalAtRadii (κ := κ) (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) (mean := mean) εg εa) :
    ∃ S : SourceNaturalSupplyingAtRadii (κ := κ) (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) (mean := mean) εg εa,
    (∀ PQ ∈ fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) εg εa, ∀ N : ℕ, ∀ hN : 0 < N,
      ENNReal.ofReal (absoluteErrorQuantile (jointSampleLaw PQ.1 PQ.2 N)
        (fun sample => Definitions.DmlEstimator N hN m₁ ρ (γ Phat) (α Phat Qhat) sample.1 sample.2)
        (χ PQ.1 PQ.2) ξ) ≤
      ENNReal.ofReal (Real.sqrt (2/(1-ξ)) *
        (S.upper.C*(εa : ℝ)*(εg : ℝ) + S.upper.A*S.upper.C2*(εg : ℝ)^2 +
          (S.upper.Cm+S.upper.A*S.upper.Cρ)*(Real.sqrt N)⁻¹))) ∧
    (Assumptions.UpperAffineSubcase ρ →
      ∀ PQ ∈ fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) εg εa, ∀ N : ℕ, ∀ hN : 0 < N,
      ENNReal.ofReal (absoluteErrorQuantile (jointSampleLaw PQ.1 PQ.2 N)
        (fun sample => Definitions.DmlEstimator N hN m₁ ρ (γ Phat) (α Phat Qhat) sample.1 sample.2)
        (χ PQ.1 PQ.2) ξ) ≤
      ENNReal.ofReal (Real.sqrt (2/(1-ξ)) *
        (S.upper.C*(εa : ℝ)*(εg : ℝ) + (S.upper.Cm+S.upper.A*S.upper.Cρ)*(Real.sqrt N)⁻¹))) := by
  obtain ⟨S⟩ := h90
  have hξ := sourceNaturalSupplying_quantile (κ := κ) (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) (mean := mean) εg εa S
  refine ⟨S,?_⟩
  exact naturalClassUpperStatement κ (μ₁.prod μ₂) μW model p ρ m₁ γ α νρ mean
    (γ Phat) (α Phat Qhat) domain εg εa S.upper ξ
    (lt_trans (by norm_num) hξ.1) hξ.2

end Papers.GeneralFunctional.NaturalOverviewProposal







end NaturalOverviewPart4



section Current13CheckedCarriers17
section SharedPredicatePart0
/-! Used score domains are evaluated with the same actual conditional kernel.
The fit family contains the nuisance fits used by the application; finite fibre
integrals are required there without adding unconditional score integrability
for every competitor. -/
open MeasureTheory ProbabilityTheory
namespace Papers.GeneralFunctional.Current13SharedPredicateReview
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- Fix [law-pair statistical model](hyp:model), [law-indexed regression family](hyp:γ), [actual family of nuisance fits used in these formulas](hyp:fits), [training probability law](hyp:P), [covariate value](hyp:z). Then [the used scalar arguments are exactly model regression values at this covariate and values of the actual fit family for this training law](goal). -/
def UsedScalarArguments
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (fits : ProbabilityMeasure (Z × W) → Set (Z → ℝ))
    (P : ProbabilityMeasure (Z × W)) (z : Z) : Set ℝ :=
  {a | (∃ RS ∈ model, a = γ RS.1 z) ∨ ∃ h ∈ fits P, a = h z}

/-- Fix [law-pair statistical model](hyp:model), [fixed conditional kernel family](hyp:κ), [law-indexed regression family](hyp:γ), [observation score](hyp:ρ), [actual family of nuisance fits used in these formulas](hyp:fits). Then [each model training law has the same disintegrating Markov kernel and one marginal full-measure set on which every used scalar score section is absolutely integrable and evaluated by that kernel](goal). -/
def FiniteUsedKernelSections
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ) (ρ : Z × W → ℝ → ℝ)
    (fits : ProbabilityMeasure (Z × W) → Set (Z → ℝ)) : Prop :=
  ∀ PQ ∈ model, SourceAcceptedReadings.FiniteKernelSections PQ.1 (κ PQ.1) ρ
    (UsedScalarArguments model γ fits PQ.1)
    (fun z a => SourceAcceptedReadings.ConditionalScoreMean (κ PQ.1) ρ z a)

-- keep: Saved declaration SourceRieszObjectsOnUsedArguments retained for earlier
-- verified endpoint/API comparison under the explicit old-proof preservation
-- instruction; no current production caller is claimed.
/-- Fix [law-pair statistical model](hyp:model), [fixed conditional kernel family](hyp:κ), [law-indexed regression family](hyp:γ), [law-pair auxiliary family](hyp:α), [target Riesz representer family](hyp:νm), [measurable conditional-score derivative family](hyp:νρ), [linear target moment map](hyp:m₁), [observation score](hyp:ρ), [dense target-moment nuisance domain](hyp:H), [actual family of nuisance fits used in these formulas](hyp:fits). Then [the source condition retains all fixed-kernel Riesz data and genuine local derivative clauses, and also requires finite same-kernel score sections on all actual model and used-fit arguments](goal). -/
def SourceRieszObjectsOnUsedArguments
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (νρ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (H : Set (Z → ℝ))
    (fits : ProbabilityMeasure (Z × W) → Set (Z → ℝ)) : Prop :=
  FixedKernelLowerConsumerProposal.SourceFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ H ∧
    FiniteUsedKernelSections model κ γ ρ fits

/-- Fix [law-pair statistical model](hyp:model), [fixed conditional kernel family](hyp:κ), [law-indexed regression family](hyp:γ), [law-pair auxiliary family](hyp:α), [target Riesz representer family](hyp:νm), [linear target moment map](hyp:m₁), [observation score](hyp:ρ), [dense target-moment nuisance domain](hyp:H), [actual family of nuisance fits used in these formulas](hyp:fits). Then [the source condition retains every original absolute-expectation clause and additionally requires finite conditional score sections on the actual used arguments against the same kernel](goal). -/
def SourceExpectationsIntegrableOnUsedArguments
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (H : Set (Z → ℝ))
    (fits : ProbabilityMeasure (Z × W) → Set (Z → ℝ)) : Prop :=
  Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ H ∧
    FiniteUsedKernelSections model κ γ ρ fits

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- used_sections_at_every_model_nuisance in AlignmentV2NaturalOverviewComponents;
-- retain the existing proof/interface under the explicit old-proof preservation
-- instruction, without asserting current reachability.
/-- Fix [law-pair statistical model](hyp:model), [fixed conditional kernel family](hyp:κ), [law-indexed regression family](hyp:γ), [observation score](hyp:ρ), [actual family of nuisance fits used in these formulas](hyp:fits), [finite score sections over the entire used domain against the same kernel](hyp:h), [actual training-target law pair](hyp:PQ), [membership of this pair in the model](hyp:hPQ). Then [one marginal full-measure set gives finite same-kernel score integrals at every regression value from every model law pair](goal). -/
lemma used_sections_at_every_model_nuisance
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ) (ρ : Z × W → ℝ → ℝ)
    (fits : ProbabilityMeasure (Z × W) → Set (Z → ℝ))
    (h : FiniteUsedKernelSections model κ γ ρ fits)
    (PQ : ProbabilityMeasure (Z × W) × ProbabilityMeasure Z) (hPQ : PQ ∈ model) :
    ∀ᵐ z ∂(trainingMarginal PQ.1 : Measure Z), ∀ RS ∈ model,
      Integrable (fun w => ρ (z,w) (γ RS.1 z)) (κ PQ.1 z) := by
  filter_upwards [(h PQ hPQ).2] with z hz
  intro RS hRS
  exact (hz (γ RS.1 z) (Or.inl ⟨RS,hRS,rfl⟩)).1

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- used_sections_at_every_supplied_fit in AlignmentV2NaturalOverviewComponents; retain
-- the existing proof/interface under the explicit old-proof preservation instruction,
-- without asserting current reachability.
/-- Fix [law-pair statistical model](hyp:model), [fixed conditional kernel family](hyp:κ), [law-indexed regression family](hyp:γ), [observation score](hyp:ρ), [actual family of nuisance fits used in these formulas](hyp:fits), [finite score sections over the entire used domain against the same kernel](hyp:h), [actual training-target law pair](hyp:PQ), [membership of this pair in the model](hyp:hPQ). Then [one marginal full-measure set gives finite same-kernel score integrals at every function in the actual fit family](goal). -/
lemma used_sections_at_every_supplied_fit
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ) (ρ : Z × W → ℝ → ℝ)
    (fits : ProbabilityMeasure (Z × W) → Set (Z → ℝ))
    (h : FiniteUsedKernelSections model κ γ ρ fits)
    (PQ : ProbabilityMeasure (Z × W) × ProbabilityMeasure Z) (hPQ : PQ ∈ model) :
    ∀ᵐ z ∂(trainingMarginal PQ.1 : Measure Z), ∀ f ∈ fits PQ.1,
      Integrable (fun w => ρ (z,w) (f z)) (κ PQ.1 z) := by
  filter_upwards [(h PQ hPQ).2] with z hz
  intro f hf
  exact (hz (f z) (Or.inr ⟨f,hf,rfl⟩)).1

end Papers.GeneralFunctional.Current13SharedPredicateReview
end SharedPredicatePart0

section SharedPredicatePart1

open MeasureTheory
namespace Papers.GeneralFunctional.Current13SharedPredicateReview
open RawCommonVersionsProposal
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
section Owner
variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)





/-- Fix [first-coordinate reference measure](hyp:μ₁), [fibre-coordinate reference measure](hyp:μ₂), [outcome reference measure](hyp:μW), [admissible training slice class](hyp:M), [law-pair statistical model](hyp:model), [law-indexed regression L2 classes](hyp:γClass), [law-pair auxiliary L2 classes](hyp:αClass), [fixed regression slice evaluator](hyp:valueγ), [fixed auxiliary slice evaluator](hyp:valueα). Then [one regression and auxiliary representative are chosen by law before all raw presentations, are measurable and represent their original L2 classes, and agree almost everywhere with every admissible raw slice evaluation](goal). -/
def FixedMeasurableClassSelection : Prop :=
  ∃ g : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ,
  ∃ a : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ,
    (∀ P, Measurable (g P)) ∧ (∀ P Q, Measurable (a P Q)) ∧
    (∀ P, g P =ᵐ[μ₁.prod μ₂] (γClass P : Z₁ × Z₂ → ℝ)) ∧
    (∀ P Q, a P Q =ᵐ[μ₁.prod μ₂] (αClass P Q : Z₁ × Z₂ → ℝ)) ∧
    ∀ P Q p q, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q p q →
      Definitions.selectedGamma valueγ p =ᵐ[μ₁.prod μ₂] g P ∧
      Definitions.selectedAlpha valueα p q =ᵐ[μ₁.prod μ₂] a P Q

/-- Fix [global and fibre L2-version compatibility of the original owner](hyp:h). Then [fixed measurable law-indexed representatives exist for every admissible presentation and agree almost everywhere with its raw nuisance outputs](goal). -/
lemma fixedMeasurableClassSelection_of_owner
    (h : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα ps qs) :
    FixedMeasurableClassSelection μ₁ μ₂ μW M model γClass αClass valueγ valueα := by
  refine ⟨(fun P => (γClass P : Z₁ × Z₂ → ℝ)),
    (fun P Q => (αClass P Q : Z₁ × Z₂ → ℝ)),
    (fun P => (Lp.stronglyMeasurable (γClass P)).measurable),
    (fun P Q => (Lp.stronglyMeasurable (αClass P Q)).measurable),
    (fun _ => Filter.EventuallyEq.rfl), (fun _ _ => Filter.EventuallyEq.rfl), ?_⟩
  intro P Q p q hAd
  have hRaw := h.raw P Q p q hAd
  exact ⟨selectedVersion_ae_eq (γClass P) _ hRaw.1,
    selectedVersion_ae_eq (αClass P Q) _ hRaw.2.1⟩



/-- Fix [first-coordinate reference measure](hyp:μ₁), [fibre-coordinate reference measure](hyp:μ₂), [outcome reference measure](hyp:μW), [admissible training slice class](hyp:M), [law-pair statistical model](hyp:model), [law-indexed regression L2 classes](hyp:γClass), [law-pair auxiliary L2 classes](hyp:αClass), [fixed regression slice L2 map](hyp:Γγ), [fixed auxiliary slice L2 map](hyp:Γα), [fixed regression slice evaluator](hyp:valueγ), [fixed auxiliary slice evaluator](hyp:valueα), [statistical training-density selector](hyp:ps), [statistical target-density selector](hyp:qs). Then [the complete parametric-path owner and its common compatible families are retained, together with a coherent measurable selection of the same law-indexed classes for all admissible presentations](goal). -/
def SourceOwner2MeasurableVersions : Prop :=
  SourceOwner2Complete μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα ps qs ∧
    FixedMeasurableClassSelection μ₁ μ₂ μW M model γClass αClass valueγ valueα

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- sourceOwner2MeasurableVersions_iff in AlignmentV2NaturalOverviewComponents; retain
-- the existing proof/interface under the explicit old-proof preservation instruction,
-- without asserting current reachability.
/-- [The version-level owner condition is equivalent to the original complete owner because the measurable law-indexed representatives are derived from its existing L2 classes](goal). -/
lemma sourceOwner2MeasurableVersions_iff :
    SourceOwner2MeasurableVersions μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα ps qs ↔
    SourceOwner2Complete μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα ps qs := by
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h, fixedMeasurableClassSelection_of_owner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα ps qs h.1⟩
end Owner
end Papers.GeneralFunctional.Current13SharedPredicateReview
end SharedPredicatePart1

section SharedPredicatePart2


open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.Current13SharedPredicateReview
open NaturalOverviewProposal
open RawCommonVersionsProposal FactoryUniformityRepair FixedKernelLowerCanonicalSource ConditionalFamilySourceDraft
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





/-- Fix [fixed conditional kernel family](hyp:κ), [first-coordinate reference measure](hyp:μ₁), [fibre-coordinate reference measure](hyp:μ₂), [outcome reference measure](hyp:μW), [admissible training slice class](hyp:M), [training-density selector](hyp:p), [target-density selector](hyp:q), [application law-pair coupling](hyp:coupling), [fixed training anchor law](hyp:Phat), [fixed target anchor law](hyp:Qhat), [training signed-direction size](hyp:normG), [target signed-direction size](hyp:normK), [linear target moment map](hyp:m₁), [observation score](hyp:ρ), [target Riesz representer family](hyp:νm), [measurable conditional-score derivative family](hyp:νρ), [target-moment function domain](hyp:domain), [law-indexed regression L2 classes](hyp:γClass), [law-pair auxiliary L2 classes](hyp:αClass), [fixed regression slice L2 map](hyp:Γγ), [fixed auxiliary slice L2 map](hyp:Γα), [fixed regression slice evaluator](hyp:valueγ), [fixed auxiliary slice evaluator](hyp:valueα), [target slice-integral map](hyp:Φ), [original positive density-neighborhood radius](hyp:r), [original directional path cap](hyp:ct), [first nuisance derivative bound](hyp:L₁), [second nuisance derivative bound](hyp:L₂), [target Hessian bound](hyp:Lχ₂), [target third-order remainder bound](hyp:Lχ₃), [eventual parametric-floor constant](hyp:cmin), [fixed quantile level](hyp:ξ). Then [the mixed and general lower rates hold separately under their own hypotheses on vanishing radius sequences with eventual parametric floors, and the sample-split DML upper statements hold under their own conditions with constants fixed uniformly before the candidate and sample index](goal). -/
-- Saved legacy API; its statement and proof remain available for interface comparison.
def SourcePin91AsymptoticInterpretation : Prop :=
    (∀ H : NaturalMixedBiasSupplyingHypotheses (κ := κ) (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ), NaturalMixedLowerClaim (κ := κ) (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) H) ∧
    (∀ H : NaturalNonaffineSupplyingHypotheses (κ := κ) (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ), NaturalGeneralLowerClaim (κ := κ) (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) H) ∧
    SourceOverviewUpperStatement (Z₁ × Z₂) W κ ∧
    NaturalClassUpperStatement (Z₁ × Z₂) W κ ∧
    NaturalSequenceUpperStatement (Z₁ × Z₂) W κ

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- sourcePin91AsymptoticInterpretation in AlignmentV2NaturalOverviewComponents; retain
-- the existing proof/interface under the explicit old-proof preservation instruction,
-- without asserting current reachability.
/-- [The full asymptotic interpretation follows from the existing overview theorem, with separate conditional lower cases and conditional-on-fixed-fit pointwise, class-uniform and sequence-uniform upper conclusions](goal). -/
lemma sourcePin91AsymptoticInterpretation :
    SourcePin91AsymptoticInterpretation (κ := κ) (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) := by
  exact SourceTheorem1NaturalLaw (κ := κ) (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ)

end Papers.GeneralFunctional.Current13SharedPredicateReview
end SharedPredicatePart2

section SharedPredicatePart3

open MeasureTheory Filter
open scoped ENNReal
namespace Papers.GeneralFunctional.Current13SharedPredicateReview
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]



/-- Fix [first-coordinate reference measure](hyp:μ₁), [fibre-coordinate reference measure](hyp:μ₂), [outcome reference measure](hyp:μW), [law-pair statistical model](hyp:model), [training-density selector](hyp:p), [target-density selector](hyp:q), [fixed training anchor law](hyp:Phat), [fixed target anchor law](hyp:Qhat), [original positive density-neighborhood radius](hyp:r). Then [the law-pair neighborhood retains model membership and both original anchor density-distance bounds](goal). -/
def Pin95LawNeighborhood
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (r : ℝ) : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)) :=
  {PQ | PQ ∈ model ∧
    densityDistance ((μ₁.prod μ₂).prod μW) (p PQ.1) (p Phat) ≤ ENNReal.ofReal r ∧
    densityDistance (μ₁.prod μ₂) (q PQ.2) (q Qhat) ≤ ENNReal.ofReal r}

/-- Fix [fixed training anchor law](hyp:Phat), [law-indexed regression family](hyp:γ), [law-pair auxiliary family](hyp:α), [training probability law](hyp:P), [target covariate probability law](hyp:Q), [outer signed training direction](hyp:G₀), [inner signed training direction](hyp:G₁), [outer signed target direction](hyp:K₀), [inner signed target direction](hyp:K₁), [first regression L2 derivative value](hyp:dγ), [first auxiliary L2 derivative value](hyp:dα), [ordered mixed regression L2 derivative value](hyp:ddγ), [ordered mixed auxiliary L2 derivative value](hyp:ddα). Then [the actual law-indexed paths have the indicated first derivatives in the fixed anchor-marginal L2 space, the inner derivatives exist throughout a positive outer interval, and the ordered outer derivatives have the indicated L2 values](goal). -/
def GenuineLawL2DerivativeValues {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (Phat : ProbabilityMeasure (Z × Ω))
    (γ : ProbabilityMeasure (Z × Ω) → Lp ℝ 2 (trainingMarginal Phat : Measure Z))
    (α : ProbabilityMeasure (Z × Ω) → ProbabilityMeasure Z → Lp ℝ 2 (trainingMarginal Phat : Measure Z))
    (P : ProbabilityMeasure (Z × Ω)) (Q : ProbabilityMeasure Z)
    (G₀ G₁ : SignedMeasure (Z × Ω)) (K₀ K₁ : SignedMeasure Z)
    (dγ dα ddγ ddα : Lp ℝ 2 (trainingMarginal Phat : Measure Z)) : Prop :=
  HasDerivAt (fun t => γ (signedPathLaw P G₁ t)) dγ 0 ∧
  HasDerivAt (fun t => α (signedPathLaw P G₁ t) (signedPathLaw Q K₁ t)) dα 0 ∧
  (∃ a : ℝ, 0 < a ∧ ∀ s : ℝ, |s| < a →
    HasDerivAt (fun t => γ (signedPathLaw (signedPathLaw P G₀ s) G₁ t))
      (deriv (fun t => γ (signedPathLaw (signedPathLaw P G₀ s) G₁ t)) 0) 0 ∧
    HasDerivAt (fun t => α (signedPathLaw (signedPathLaw P G₀ s) G₁ t)
      (signedPathLaw (signedPathLaw Q K₀ s) K₁ t))
      (deriv (fun t => α (signedPathLaw (signedPathLaw P G₀ s) G₁ t)
        (signedPathLaw (signedPathLaw Q K₀ s) K₁ t)) 0) 0) ∧
  HasDerivAt (fun s => deriv (fun t =>
    γ (signedPathLaw (signedPathLaw P G₀ s) G₁ t)) 0) ddγ 0 ∧
  HasDerivAt (fun s => deriv (fun t =>
    α (signedPathLaw (signedPathLaw P G₀ s) G₁ t)
      (signedPathLaw (signedPathLaw Q K₀ s) K₁ t)) 0) ddα 0

/-- Fix [fixed training anchor law](hyp:Phat), [law-indexed regression family](hyp:γ), [law-pair auxiliary family](hyp:α), [training probability law](hyp:P), [target covariate probability law](hyp:Q), [outer signed training direction](hyp:G₀), [inner signed training direction](hyp:G₁), [outer signed target direction](hyp:K₀), [inner signed target direction](hyp:K₁), [first regression L2 derivative value](hyp:dγ), [first auxiliary L2 derivative value](hyp:dα), [ordered mixed regression L2 derivative value](hyp:ddγ), [ordered mixed auxiliary L2 derivative value](hyp:ddα), [genuine first, neighborhood inner and ordered outer L2 derivatives](hyp:h). Then [the four genuine derivative values equal the legacy totalized derivative expressions for this same ordered pair](goal). -/
lemma genuineLawL2DerivativeValues_identities {Ω Z : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Z]
    (Phat : ProbabilityMeasure (Z × Ω))
    (γ : ProbabilityMeasure (Z × Ω) → Lp ℝ 2 (trainingMarginal Phat : Measure Z))
    (α : ProbabilityMeasure (Z × Ω) → ProbabilityMeasure Z → Lp ℝ 2 (trainingMarginal Phat : Measure Z))
    (P : ProbabilityMeasure (Z × Ω)) (Q : ProbabilityMeasure Z)
    (G₀ G₁ : SignedMeasure (Z × Ω)) (K₀ K₁ : SignedMeasure Z)
    (dγ dα ddγ ddα : Lp ℝ 2 (trainingMarginal Phat : Measure Z))
    (h : GenuineLawL2DerivativeValues Phat γ α P Q G₀ G₁ K₀ K₁ dγ dα ddγ ddα) :
    Assumptions.Pin79 Phat γ α P Q G₀ G₁ K₀ K₁ dγ dα ddγ ddα :=
  ⟨h.1.deriv.symm,h.2.1.deriv.symm,h.2.2.2.1.deriv.symm,h.2.2.2.2.deriv.symm⟩




/-- Fix [first-coordinate reference measure](hyp:μ₁), [fibre-coordinate reference measure](hyp:μ₂), [outcome reference measure](hyp:μW), [law-pair statistical model](hyp:model), [training-density selector](hyp:p), [target-density selector](hyp:q), [fixed training anchor law](hyp:Phat), [fixed target anchor law](hyp:Qhat), [original positive density-neighborhood radius](hyp:r), [training signed-direction size](hyp:normG), [target signed-direction size](hyp:normK), [law-indexed regression family](hyp:γ), [law-pair auxiliary family](hyp:α), [training probability law](hyp:P), [target covariate probability law](hyp:Q), [outer raw signed-density direction](hyp:d₀), [inner raw signed-density direction](hyp:d₁), [first regression L2 derivative value](hyp:dγ), [first auxiliary L2 derivative value](hyp:dα), [ordered mixed regression L2 derivative value](hyp:ddγ), [ordered mixed auxiliary L2 derivative value](hyp:ddα). Then [the ordered directions have finite size and actual positive law paths and rectangles within the original anchor neighborhood, and the first and ordered second nuisance derivatives genuinely exist in the same anchor-marginal L2 space](goal). -/
def SourcePin95GenuineFiniteDomainAt
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (r : ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (γ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (trainingMarginal Phat : Measure (Z₁ × Z₂)))
    (α : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (trainingMarginal Phat : Measure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W)
    (dγ dα ddγ ddα : Lp ℝ 2 (trainingMarginal Phat : Measure (Z₁ × Z₂))) : Prop :=
  let localModel := Pin95LawNeighborhood μ₁ μ₂ μW model p q Phat Qhat r
  0 < r ∧ (P,Q) ∈ localModel ∧
  NaturalDifferentialProposal.FiniteLawDirection μ₁ μ₂ μW localModel P Q normG normK d₀ ∧
  NaturalDifferentialProposal.FiniteLawDirection μ₁ μ₂ μW localModel P Q normG normK d₁ ∧
  NaturalDifferentialProposal.FeasibleLawPair μ₁ μ₂ μW localModel P Q d₀ d₁ ∧
  GenuineLawL2DerivativeValues Phat γ α P Q
    (((μ₁.prod μ₂).prod μW).withDensityᵥ d₀.1)
    (((μ₁.prod μ₂).prod μW).withDensityᵥ d₁.1)
    ((μ₁.prod μ₂).withDensityᵥ d₀.2) ((μ₁.prod μ₂).withDensityᵥ d₁.2)
    dγ dα ddγ ddα



/-- Fix [product reference measures](hyp:μ₁,μ₂,μW), [a law-pair model](hyp:model), [density selectors](hyp:p,q), [anchor laws](hyp:Phat,Qhat), [a neighborhood radius](hyp:r), [training and target direction sizes](hyp:normG,normK), and [nuisance classes in the anchor-marginal L2 space](hyp:γ,α). [The finite-direction differentiability condition](goal) requires a positive radius and genuine first and mixed second law-L2 derivative values at every model pair in that neighborhood, for each finite feasible direction pair admitting the required rectangle. -/
def SourcePin95GenuineFiniteDomain
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (r : ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (γ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (trainingMarginal Phat : Measure (Z₁ × Z₂)))
    (α : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (trainingMarginal Phat : Measure (Z₁ × Z₂)))
 : Prop :=
  let localModel := Pin95LawNeighborhood μ₁ μ₂ μW model p q Phat Qhat r
  0 < r ∧ ∀ P Q, (P,Q) ∈ localModel →
    ∀ d₀ d₁ : RawDirection (Z₁ × Z₂) W,
      NaturalDifferentialProposal.FiniteLawDirection μ₁ μ₂ μW localModel P Q normG normK d₀ →
      NaturalDifferentialProposal.FiniteLawDirection μ₁ μ₂ μW localModel P Q normG normK d₁ →
      NaturalDifferentialProposal.FeasibleLawPair μ₁ μ₂ μW localModel P Q d₀ d₁ →
      ∃ dγ dα ddγ ddα : Lp ℝ 2 (trainingMarginal Phat : Measure (Z₁ × Z₂)),
        GenuineLawL2DerivativeValues Phat γ α P Q
          (((μ₁.prod μ₂).prod μW).withDensityᵥ d₀.1)
          (((μ₁.prod μ₂).prod μW).withDensityᵥ d₁.1)
          ((μ₁.prod μ₂).withDensityᵥ d₀.2) ((μ₁.prod μ₂).withDensityᵥ d₁.2)
          dγ dα ddγ ddα


-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- sourcePin95GenuineFiniteDomain_identities in AlignmentV2NaturalOverviewComponents;
-- retain the existing proof/interface under the explicit old-proof preservation
-- instruction, without asserting current reachability.
/-- Fix [first-coordinate reference measure](hyp:μ₁), [fibre-coordinate reference measure](hyp:μ₂), [outcome reference measure](hyp:μW), [law-pair statistical model](hyp:model), [training-density selector](hyp:p), [target-density selector](hyp:q), [fixed training anchor law](hyp:Phat), [fixed target anchor law](hyp:Qhat), [original positive density-neighborhood radius](hyp:r), [training signed-direction size](hyp:normG), [target signed-direction size](hyp:normK), [law-indexed regression family](hyp:γ), [law-pair auxiliary family](hyp:α), [training probability law](hyp:P), [target covariate probability law](hyp:Q), [outer raw signed-density direction](hyp:d₀), [inner raw signed-density direction](hyp:d₁), [first regression L2 derivative value](hyp:dγ), [first auxiliary L2 derivative value](hyp:dα), [ordered mixed regression L2 derivative value](hyp:ddγ), [ordered mixed auxiliary L2 derivative value](hyp:ddα), [genuine L2 derivatives on the finite feasible local law domain](hyp:h). Then [the source-admitted ordered pair satisfies the four legacy derivative-value identities in the fixed anchor-marginal L2 space](goal). -/
lemma sourcePin95GenuineFiniteDomain_identities
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (r : ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (γ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (trainingMarginal Phat : Measure (Z₁ × Z₂)))
    (α : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (trainingMarginal Phat : Measure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W)
    (dγ dα ddγ ddα : Lp ℝ 2 (trainingMarginal Phat : Measure (Z₁ × Z₂)))
    (h : SourcePin95GenuineFiniteDomainAt μ₁ μ₂ μW model p q Phat Qhat r normG normK γ α P Q d₀ d₁ dγ dα ddγ ddα) :
    Assumptions.Pin79 Phat γ α P Q
      (((μ₁.prod μ₂).prod μW).withDensityᵥ d₀.1)
      (((μ₁.prod μ₂).prod μW).withDensityᵥ d₁.1)
      ((μ₁.prod μ₂).withDensityᵥ d₀.2) ((μ₁.prod μ₂).withDensityᵥ d₁.2)
      dγ dα ddγ ddα := by
  exact genuineLawL2DerivativeValues_identities Phat γ α P Q _ _ _ _ dγ dα ddγ ddα h.2.2.2.2.2

end Papers.GeneralFunctional.Current13SharedPredicateReview
end SharedPredicatePart3
end Current13CheckedCarriers17


section Current13CheckedPin95Transport7
section Pin95TransportPart0

open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Papers.GeneralFunctional.Current13SharedPredicateReview.Pin95Transport

/-- Fix [anchor or target measure](hyp:μ), [original reference measure](hyp:ν), [finite measure-comparison constant](hyp:C), [finiteness of the comparison constant](hyp:hC), [domination of the anchor measure by the reference measure](hyp:hBound), [reference-space derivative or class value](hyp:v), [actual real-valued representative family](hyp:f), [local selected-version agreement with the same law-indexed class](hyp:hVersion). Then [the fixed continuous linear L2 transfer returns the same actual representative class under the anchor measure](goal). -/
lemma transfer_selected_class {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (C : ℝ≥0∞) (hC : C ≠ ⊤) (hBound : μ ≤ C • ν)
    (v : Lp ℝ 2 ν) (f : X → ℝ) (hVersion : Assumptions.IsSelectedL2Version ν v f) :
    Lp.LpToLpOfMeasureLeSMul hC hBound v = presentationL2 μ f := by
  have hMem := hVersion.2.choose
  have hClass := presentationL2_eq_class v f hVersion
  have hTransfer := TargetDifferentialComponents.lp_transfer_presentation μ ν C hC hBound f hMem
  rw [hClass] at hTransfer
  exact hTransfer

/-- Fix [anchor or target measure](hyp:μ), [original reference measure](hyp:ν), [finite measure-comparison constant](hyp:C), [finiteness of the comparison constant](hyp:hC), [domination of the anchor measure by the reference measure](hyp:hBound), [genuine reference-L2 class curve or surface](hyp:F), [actual real-valued representative family](hyp:f), [reference-space derivative or class value](hyp:v), [positive outer path radius](hyp:a), [positivity of the outer radius](hyp:ha), [local selected-version agreement with the same law-indexed class](hyp:hVersion), [genuine reference-L2 first derivative](hyp:hFirst). Then [the same actual representative curve has the transferred genuine first derivative in anchor L2](goal). -/
lemma first_curve_transport {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (C : ℝ≥0∞) (hC : C ≠ ⊤) (hBound : μ ≤ C • ν)
    (F : ℝ → Lp ℝ 2 ν) (f : ℝ → X → ℝ) (v : Lp ℝ 2 ν)
    (a : ℝ) (ha : 0 < a)
    (hVersion : ∀ t : ℝ, |t| < a → Assumptions.IsSelectedL2Version ν (F t) (f t))
    (hFirst : HasDerivAt F v 0) :
    HasDerivAt (fun t => presentationL2 μ (f t))
      (Lp.LpToLpOfMeasureLeSMul hC hBound v) 0 := by
  let T : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ := Lp.LpToLpOfMeasureLeSMul hC hBound
  have hT := T.hasFDerivAt.comp_hasDerivAt 0 hFirst
  apply hT.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with t ht
  exact (transfer_selected_class μ ν C hC hBound (F t) (f t) (hVersion t (abs_lt.mpr ht))).symm

/-- Fix [anchor or target measure](hyp:μ), [original reference measure](hyp:ν), [finite measure-comparison constant](hyp:C), [finiteness of the comparison constant](hyp:hC), [domination of the anchor measure by the reference measure](hyp:hBound), [genuine reference-L2 class curve or surface](hyp:F), [actual real-valued representative family](hyp:f), [reference-space derivative or class value](hyp:v), [positive outer path radius](hyp:a), [positive inner path radius](hyp:b), [positivity of the outer radius](hyp:ha), [positivity of the inner radius](hyp:hb), [local selected-version agreement with the same law-indexed class](hyp:hVersion), [genuine reference-L2 inner derivatives on the outer neighborhood](hyp:hInner), [genuine reference-L2 ordered outer derivative](hyp:hOuter). Then [the same actual representative surface has genuine inner derivatives throughout the outer interval and the transferred ordered outer derivative in anchor L2](goal). -/
lemma mixed_curve_transport {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (C : ℝ≥0∞) (hC : C ≠ ⊤) (hBound : μ ≤ C • ν)
    (F : ℝ → ℝ → Lp ℝ 2 ν) (f : ℝ → ℝ → X → ℝ) (v : Lp ℝ 2 ν)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hVersion : ∀ s t : ℝ, |s| < a → |t| < b →
      Assumptions.IsSelectedL2Version ν (F s t) (f s t))
    (hInner : ∀ s : ℝ, |s| < a → HasDerivAt (F s) (deriv (F s) 0) 0)
    (hOuter : HasDerivAt (fun s => deriv (F s) 0) v 0) :
    (∀ s : ℝ, |s| < a → HasDerivAt (fun t => presentationL2 μ (f s t))
      (Lp.LpToLpOfMeasureLeSMul hC hBound (deriv (F s) 0)) 0) ∧
    HasDerivAt (fun s => deriv (fun t => presentationL2 μ (f s t)) 0)
      (Lp.LpToLpOfMeasureLeSMul hC hBound v) 0 := by
  let T : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ := Lp.LpToLpOfMeasureLeSMul hC hBound
  have hTransferred (s : ℝ) (hs : |s| < a) :
      HasDerivAt (fun t => presentationL2 μ (f s t)) (T (deriv (F s) 0)) 0 :=
    first_curve_transport μ ν C hC hBound (F s) (f s) (deriv (F s) 0)
      b hb (fun t ht => hVersion s t hs ht) (hInner s hs)
  refine ⟨hTransferred,?_⟩
  have hT := T.hasFDerivAt.comp_hasDerivAt 0 hOuter
  apply hT.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with s hs
  exact (hTransferred s (abs_lt.mpr hs)).deriv



section SourcePair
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
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (r b₀ b₁ : ℝ)
local notation "ν" => μ₁.prod μ₂
local notation "μA" => (trainingMarginal Phat : Measure (Z₁ × Z₂))
local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling





/-- Fix [original anchor density representations and positive lower and finite upper bounds](hyp:hDensity), [existing global and fibre nuisance-class owner compatibility](hyp:hOwner), [existing standing nuisance twice-differentiability on the source domain](hyp:hStanding), [actual base training law](hyp:P), [actual base target law](hyp:Q), [common compatible training-density version](hyp:p0), [common compatible target-density version](hyp:q0), [outer signed-density direction](hyp:d₀), [inner signed-density direction](hyp:d₁), [regular compatible base in the original anchor neighborhood](hyp:hBase), [finite first direction with its actual feasible local path](hyp:hd₀), [finite second direction with its actual feasible local path](hyp:hd₁), [actual positive two-direction law rectangle in the original neighborhood](hyp:hPair). Then [existing density bounds construct one fixed bounded L2 transfer and yield both actual statistical nuisance curves’ genuine first and ordered second derivatives in anchor L2](goal). -/
lemma source_nuisance_pair_anchor
    (hDensity : Assumptions.AnchorDensityBounds ((ν).prod μW) ν Phat Qhat (p Phat) (q Qhat) b₀ b₁)
    (hOwner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (hStanding : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model
      (p Phat) (q Qhat) normG normK r valueγ valueα)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W)
    (hBase : RegularBase μ₁ μ₂ μW M model (p Phat) (q Qhat) r P Q p0 q0)
    (hd₀ : LocalDirection μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r P Q p0 q0 d₀)
    (hd₁ : LocalDirection μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r P Q p0 q0 d₁)
    (hPair : RegularRectangle μ₁ μ₂ μW M model (p Phat) (q Qhat) r P Q p0 q0 d₀ d₁) :
    ∃ C : ℝ≥0∞, ∃ hC : C ≠ ⊤, ∃ hBound : μA ≤ C • ν,
      let T : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μA := Lp.LpToLpOfMeasureLeSMul hC hBound
      GenuineLawL2DerivativeValues Phat
        (fun R => presentationL2 μA (Definitions.selectedGamma valueγ (p R)))
        (fun R S => presentationL2 μA (Definitions.selectedAlpha valueα (p R) (q S))) P Q
        (((ν).prod μW).withDensityᵥ d₀.1) (((ν).prod μW).withDensityᵥ d₁.1)
        ((ν).withDensityᵥ d₀.2) ((ν).withDensityᵥ d₁.2)
        (T (nuisanceFirst ν (rawGamma valueγ) p0 q0 d₁))
        (T (nuisanceFirst ν (rawAlpha valueα) p0 q0 d₁))
        (T (nuisanceSecond ν (rawGamma valueγ) p0 q0 d₀ d₁))
        (T (nuisanceSecond ν (rawAlpha valueα) p0 q0 d₀ d₁)) := by
  classical
  obtain ⟨C,hC,hBound⟩ := TargetDifferentialComponents.anchor_marginal_reference_domination ν μW Phat Qhat
    (p Phat) (q Qhat) hDensity.1 hDensity.2.1 b₀ b₁ hDensity.2.2.1
    (hDensity.2.2.2.2.1.mono fun _ hz => hz.1) (hDensity.2.2.2.2.1.mono fun _ hz => hz.2)
  let T : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μA := Lp.LpToLpOfMeasureLeSMul hC hBound
  have hvγ : ∀ A B f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model A B f g →
      Assumptions.IsSelectedL2Version ν (γClass A) (rawGamma valueγ f g) :=
    fun A B f g hAd => (hOwner.raw A B f g hAd).1
  have hvα : ∀ A B f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model A B f g →
      Assumptions.IsSelectedL2Version ν (αClass A B) (rawAlpha valueα f g) :=
    fun A B f g hAd => (hOwner.raw A B f g hAd).2.1
  have hC2γ := (hStanding P Q p0 q0 hBase).1
  have hC2α := (hStanding P Q p0 q0 hBase).2
  obtain ⟨aγ,haγ,hIγ,hOγ⟩ := NaturalDifferentialProposal.law_regression_mixed_of_compatible_rectangle
    μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r P Q p0 q0 valueγ γClass hvγ
    hC2γ d₀ d₁ hd₀ hd₁ hPair
  obtain ⟨aα,haα,hIα,hOα⟩ := NormedBumpedSliceScopeReviewProposal.law_mixed_of_normed_reading
    μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r P Q p0 q0 valueα αClass hvα
    hC2α d₀ d₁ hd₀ hd₁ hPair
  obtain ⟨aR,bR,haR,hbR,hRect,_hDistances⟩ := hPair
  let a := min aγ (min aα aR)
  have ha : 0 < a := lt_min haγ (lt_min haα haR)
  have haG : a ≤ aγ := min_le_left _ _
  have haA : a ≤ aα := (min_le_right _ _).trans (min_le_left _ _)
  have haRect : a ≤ aR := (min_le_right _ _).trans (min_le_right _ _)
  let PF := fun s t => signedTwoParameterLaw P (((ν).prod μW).withDensityᵥ d₀.1) (((ν).prod μW).withDensityᵥ d₁.1) s t
  let QF := fun s t => signedTwoParameterLaw Q ((ν).withDensityᵥ d₀.2) ((ν).withDensityᵥ d₁.2) s t
  let Fγ := fun s t => γClass (PF s t)
  let Fα := fun s t => αClass (PF s t) (QF s t)
  let fγ := fun s t => Definitions.selectedGamma valueγ (p (PF s t))
  let fα := fun s t => Definitions.selectedAlpha valueα (p (PF s t)) (q (QF s t))
  have hAt (s t : ℝ) (hs : |s| < a) (ht : |t| < bR) : (PF s t,QF s t) ∈ model :=
    (Case1GapComponents.rectangle_actual_admissible μ₁ μ₂ μW M model P Q p0 q0 d₀ d₁ aR bR s t
      hRect (hs.le.trans haRect) ht.le).1
  have hSelected (s t : ℝ) (hs : |s| < a) (ht : |t| < bR) :=
    hOwner.raw (PF s t) (QF s t) (p (PF s t)) (q (QF s t))
      (Case1FeasibilityComponents.feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling
        (PF s t) (QF s t) (hAt s t hs ht))
  have hTγ := mixed_curve_transport μA ν C hC hBound Fγ fγ
    (nuisanceSecond ν (rawGamma valueγ) p0 q0 d₀ d₁) a bR ha hbR
    (fun s t hs ht => (hSelected s t hs ht).1)
    (fun s hs => (hIγ s (hs.trans_le haG)).differentiableAt.hasDerivAt) hOγ
  have hTα := mixed_curve_transport μA ν C hC hBound Fα fα
    (nuisanceSecond ν (rawAlpha valueα) p0 q0 d₀ d₁) a bR ha hbR
    (fun s t hs ht => (hSelected s t hs ht).2.1)
    (fun s hs => (hIα s (hs.trans_le haA)).differentiableAt.hasDerivAt) hOα
  have hpZero : Definitions.affineDensity p0 d₀.1 0 = p0 := by
    funext x; simp [Definitions.affineDensity]
  have hqZero : Definitions.affineDensity q0 d₀.2 0 = q0 := by
    funext x; simp [Definitions.affineDensity]
  have hFirstγ := hTγ.1 0 (by simpa only [abs_zero] using ha)
  have hFirstα := hTα.1 0 (by simpa only [abs_zero] using ha)
  have hRefγ := (hIγ 0 (by simpa only [abs_zero] using haγ)).deriv
  have hRefα := (hIα 0 (by simpa only [abs_zero] using haα)).deriv
  rw [hpZero,hqZero] at hRefγ hRefα
  change deriv (Fγ 0) 0 = nuisanceFirst ν (rawGamma valueγ) p0 q0 d₁ at hRefγ
  change deriv (Fα 0) 0 = nuisanceFirst ν (rawAlpha valueα) p0 q0 d₁ at hRefα
  rw [hRefγ] at hFirstγ
  rw [hRefα] at hFirstα
  refine ⟨C,hC,hBound,?_,?_,⟨a,ha,?_⟩,?_,?_⟩
  · simpa only [fγ,PF,signedTwoParameterLaw,Case1GapComponents.signedPathLaw_time_zero] using hFirstγ
  · simpa only [fα,PF,QF,signedTwoParameterLaw,Case1GapComponents.signedPathLaw_time_zero] using hFirstα
  · intro s hs
    exact ⟨(hTγ.1 s hs).differentiableAt.hasDerivAt,(hTα.1 s hs).differentiableAt.hasDerivAt⟩
  · exact hTγ.2
  · exact hTα.2
end SourcePair

end Papers.GeneralFunctional.Current13SharedPredicateReview.Pin95Transport
end Pin95TransportPart0

section Pin95TransportPart1

open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Papers.GeneralFunctional.Current13SharedPredicateReview.Pin95Transport

/-- Fix [anchor or target measure](hyp:μ), [actual real-valued representative family](hyp:f), [almost-everywhere matching density](hyp:g), [unchanged anchor density](hyp:anchor), [almost-everywhere equality of the two density versions](hyp:h). Then [changing the first density by almost-everywhere equality preserves exactly its distance from the same anchor density](goal). -/
lemma densityDistance_left_ae {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f g anchor : X → ℝ) (h : f =ᵐ[μ] g) :
    densityDistance μ f anchor = densityDistance μ g anchor := by
  exact eLpNorm_congr_ae (h.sub Filter.EventuallyEq.rfl)

section OriginalRectangle
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (phat p0 : (Z₁ × Z₂) × W → ℝ) (qhat q0 : Z₁ × Z₂ → ℝ)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞) (r : ℝ)
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
/-- Fix [first compatible density direction](hyp:d), [second compatible density direction](hyp:e), [finite size of the first direction](hyp:hd), [finite size of the second direction](hyp:he), [regular rectangle with the original anchor and cap](hyp:hRect). Then [both directions have regular one-direction paths with the original anchor densities and the original neighborhood cap](goal). -/
lemma local_directions_of_original_rectangle (d e : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (he : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e)
    (hRect : RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p0 q0 d e) :
    LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p0 q0 d ∧
      LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p0 q0 e := by
  obtain ⟨a,b,ha,hb,hPresented,hDist⟩ := hRect
  constructor
  · refine ⟨hd,a,ha,?_⟩
    intro s hs
    obtain ⟨R,S,hR,hS,hAd⟩ := hPresented s 0 hs (by simpa using hb.le)
    have hP : Definitions.twoParameterDensity p0 d.1 e.1 s 0 = Definitions.affineDensity p0 d.1 s := by
      funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    have hQ : Definitions.twoParameterDensity q0 d.2 e.2 s 0 = Definitions.affineDensity q0 d.2 s := by
      funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    have hD := hDist s 0 hs (by simpa using hb.le)
    rw [hP,hQ] at hAd hD
    exact ⟨R,S,by simpa only [zero_smul,add_zero] using hR,
      by simpa only [zero_smul,add_zero] using hS,hAd,hD⟩
  · refine ⟨he,b,hb,?_⟩
    intro t ht
    obtain ⟨R,S,hR,hS,hAd⟩ := hPresented 0 t (by simpa using ha.le) ht
    have hP : Definitions.twoParameterDensity p0 d.1 e.1 0 t = Definitions.affineDensity p0 e.1 t := by
      funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    have hQ : Definitions.twoParameterDensity q0 d.2 e.2 0 t = Definitions.affineDensity q0 e.2 t := by
      funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    have hD := hDist 0 t (by simpa using ha.le) ht
    rw [hP,hQ] at hAd hD
    exact ⟨R,S,by simpa only [zero_smul,add_zero] using hR,
      by simpa only [zero_smul,add_zero] using hS,hAd,hD⟩

end OriginalRectangle

section FullSourceDomain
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
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (r b₀ b₁ : ℝ)
local notation "ν" => μ₁.prod μ₂
local notation "μA" => (trainingMarginal Phat : Measure (Z₁ × Z₂))
local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "sourceLocal" => Pin95LawNeighborhood μ₁ μ₂ μW model p q Phat Qhat r





-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- source_pin95_from_law_domain in AlignmentV2NaturalOverviewComponents; retain the
-- existing proof/interface under the explicit old-proof preservation instruction,
-- without asserting current reachability.
/-- Fix [original anchor density representations and positive lower and finite upper bounds](hyp:hDensity), [existing global and fibre nuisance-class owner compatibility](hyp:hOwner), [existing standing nuisance twice-differentiability on the source domain](hyp:hStanding), [existing convex integrable slice class](hyp:hConvex), [training direction-size axioms](hyp:hNormG), [target direction-size axioms](hyp:hNormK), [positivity of the original neighborhood radius](hyp:hr), [actual base training law](hyp:P), [actual base target law](hyp:Q), [outer signed-density direction](hyp:d₀), [inner signed-density direction](hyp:d₁), [base law-pair membership in the original anchor neighborhood](hyp:hMember), [finite first direction with its actual feasible local path](hyp:hd₀), [finite second direction with its actual feasible local path](hyp:hd₁), [actual positive two-direction law rectangle in the original neighborhood](hyp:hPair). Then [the complete source Pin95 certificate has genuine anchor-L2 derivative values for the original finite law directions at every admitted base, including boundary bases](goal). -/
lemma source_pin95_from_law_domain
    (hDensity : Assumptions.AnchorDensityBounds ((ν).prod μW) ν Phat Qhat (p Phat) (q Qhat) b₀ b₁)
    (hOwner : RawCommonVersionsProposal.SourceOwnerComplete μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (hStanding : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model
      (p Phat) (q Qhat) normG normK r valueγ valueα)
    (hConvex : Assumptions.SliceClassConvex μ₂ μW M)
    (hNormG : IsDirectionNorm ((ν).prod μW) normG) (hNormK : IsDirectionNorm ν normK)
    (hr : 0 < r)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W)
    (hMember : (P,Q) ∈ sourceLocal)
    (hd₀ : NaturalDifferentialProposal.FiniteLawDirection μ₁ μ₂ μW sourceLocal P Q normG normK d₀)
    (hd₁ : NaturalDifferentialProposal.FiniteLawDirection μ₁ μ₂ μW sourceLocal P Q normG normK d₁)
    (hPair : NaturalDifferentialProposal.FeasibleLawPair μ₁ μ₂ μW sourceLocal P Q d₀ d₁) :
    ∃ dγ dα ddγ ddα : Lp ℝ 2 μA,
      SourcePin95GenuineFiniteDomainAt μ₁ μ₂ μW model p q Phat Qhat r normG normK
        (fun R => presentationL2 μA (Definitions.selectedGamma valueγ (p R)))
        (fun R S => presentationL2 μA (Definitions.selectedAlpha valueα (p R) (q S)))
        P Q d₀ d₁ dγ dα ddγ ddα := by
  classical
  let localCoupling := fun A B => coupling A B ∧
    densityDistance ((ν).prod μW) (p A) (p Phat) ≤ ENNReal.ofReal r ∧
    densityDistance ν (q B) (q Qhat) ≤ ENNReal.ofReal r
  let localModel := feasibleModel μ₁ μ₂ μW M p q localCoupling
  have hLocalEq (PQ : ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)) :
      PQ ∈ localModel ↔ PQ ∈ sourceLocal := by
    constructor
    · rintro ⟨hp,hq,hFeasible,hCouple,hTrain,hTarget⟩
      exact ⟨⟨hp,hq,hFeasible,hCouple⟩,hTrain,hTarget⟩
    · rintro ⟨⟨hp,hq,hFeasible,hCouple⟩,hTrain,hTarget⟩
      exact ⟨hp,hq,hFeasible,hCouple,hTrain,hTarget⟩
  have hPairLocal : NaturalDifferentialProposal.FeasibleLawPair μ₁ μ₂ μW localModel P Q d₀ d₁ := by
    obtain ⟨a,b,ha,hb,hLaw⟩ := hPair
    refine ⟨a,b,ha,hb,?_⟩
    intro s t hs ht
    obtain ⟨A,B,hA,hB,hAB⟩ := hLaw s t hs ht
    exact ⟨A,B,hA,hB,(hLocalEq (A,B)).mpr hAB⟩
  obtain ⟨F⟩ := NaturalDifferentialProposal.compatible_frame_of_natural_pair
    μ₁ μ₂ μW M hConvex.1 p q localCoupling P Q ((hLocalEq (P,Q)).mpr hMember)
    normG normK hNormG hNormK r hr d₀ d₁ hd₀.1 hd₁.1 hPairLocal
  have hAdOriginal : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q F.p0 F.q0 :=
    ⟨((hLocalEq (P,Q)).mp F.anchor.1).1,F.anchor.2⟩
  have hBaseOriginal : RegularBase μ₁ μ₂ μW M model (p Phat) (q Qhat) r P Q F.p0 F.q0 := by
    refine ⟨hAdOriginal,?_,?_⟩
    · exact (densityDistance_left_ae ((ν).prod μW) F.p0 (p P) (p Phat) F.p_ae).trans_le hMember.2.1
    · exact (densityDistance_left_ae ν F.q0 (q Q) (q Qhat) F.q_ae).trans_le hMember.2.2
  have hFrameRectangle := F.rectangle
  obtain ⟨a,b,ha,hb,hPresentedLocal,_hBaseCenteredBounds⟩ := hFrameRectangle
  have hPresentedOriginal : PresentedRectangle μ₁ μ₂ μW M model P Q F.p0 F.q0 F.d0 F.e0 a b := by
    intro s t hs ht
    obtain ⟨A,B,hA,hB,hAd⟩ := hPresentedLocal s t hs ht
    exact ⟨A,B,hA,hB,((hLocalEq (A,B)).mp hAd.1).1,hAd.2⟩
  have hRectangleOriginal : RegularRectangle μ₁ μ₂ μW M model (p Phat) (q Qhat) r P Q F.p0 F.q0 F.d0 F.e0 := by
    refine ⟨a,b,ha,hb,hPresentedOriginal,?_⟩
    intro s t hs ht
    obtain ⟨A,B,_hA,_hB,hAd⟩ := hPresentedLocal s t hs ht
    have hLawLocal := (hLocalEq (A,B)).mp hAd.1
    have hStatAd := Case1FeasibilityComponents.feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling A B hLawLocal.1
    have hPae := RawCommonVersionsProposal.represented_densities_ae ((ν).prod μW) A _ _ hAd.2.1 hStatAd.2.1
    have hQae := RawCommonVersionsProposal.represented_densities_ae ν B _ _ hAd.2.2.1 hStatAd.2.2.1
    exact ⟨(densityDistance_left_ae ((ν).prod μW) _ _ (p Phat) hPae).trans_le hLawLocal.2.1,
      (densityDistance_left_ae ν _ _ (q Qhat) hQae).trans_le hLawLocal.2.2⟩
  have hLocalOriginal := local_directions_of_original_rectangle μ₁ μ₂ μW M model
    (p Phat) F.p0 (q Qhat) F.q0 normG normK r P Q F.d0 F.e0 F.local_d.1 F.local_e.1 hRectangleOriginal
  obtain ⟨C,hC,hBound,hGenuine⟩ := source_nuisance_pair_anchor μ₁ μ₂ μW M p q coupling Phat Qhat
    normG normK γClass αClass Γγ Γα valueγ valueα r b₀ b₁ hDensity hOwner.1 hStanding
    P Q F.p0 F.q0 F.d0 F.e0 hBaseOriginal hLocalOriginal.1 hLocalOriginal.2 hRectangleOriginal
  let T : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μA := Lp.LpToLpOfMeasureLeSMul hC hBound
  refine ⟨T (nuisanceFirst ν (rawGamma valueγ) F.p0 F.q0 F.e0),
    T (nuisanceFirst ν (rawAlpha valueα) F.p0 F.q0 F.e0),
    T (nuisanceSecond ν (rawGamma valueγ) F.p0 F.q0 F.d0 F.e0),
    T (nuisanceSecond ν (rawAlpha valueα) F.p0 F.q0 F.d0 F.e0),hr,hMember,hd₀,hd₁,hPair,?_⟩
  have hG₀ := WithDensityᵥEq.congr_ae F.d_ae.1
  have hK₀ := WithDensityᵥEq.congr_ae F.d_ae.2
  have hG₁ := WithDensityᵥEq.congr_ae F.e_ae.1
  have hK₁ := WithDensityᵥEq.congr_ae F.e_ae.2
  rw [hG₀,hG₁,hK₀,hK₁] at hGenuine
  exact hGenuine
end FullSourceDomain
end Papers.GeneralFunctional.Current13SharedPredicateReview.Pin95Transport
end Pin95TransportPart1
end Current13CheckedPin95Transport7

section EqdWeakSourceIntegrated43

section WeakEqdReviewPart0
/-! UNCOMPILED review candidate. The new moment uses the existing fixed
AE-invariant weak operator. No test or candidate-law class is restricted. -/
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.EqdWeakScoreRepair

/-- Given [the covariate-dose weight](hyp:w), [the evaluation point](hyp:z), [the raw test function](hyp:h), [define the EQD moment as the weight times the existing fixed weak dose derivative of the supplied test function](goal). -/
noncomputable def eqdWeakLinearMap {X : Type*} (w : X × ℝ → ℝ)
    (z : X × ℝ) (h : X × ℝ → ℝ) : ℝ :=
  w z * weakIntervalDerivative (fun t => h (z.1,t)) z.2

/-- Given [the covariate-dose weight](hyp:w), [the raw test function](hyp:h), [the outer covariate](hyp:x), [the proposed weak derivative](hyp:dh), [the genuine weak derivative identity on this test fibre](hyp:hh), [the weak moment on this fibre agrees almost everywhere with the weight times its genuine weak derivative](goal). -/
lemma weak_map_fibre_ae {X : Type*} (w : X × ℝ → ℝ) (h : X × ℝ → ℝ)
    (x : X) (dh : ℝ → ℝ) (hh : HasWeakIntervalDerivative (fun t => h (x,t)) dh) :
    (fun t => eqdWeakLinearMap w (x,t) h) =ᵐ[intervalReference] (fun t => w (x,t)*dh t) := by
  filter_upwards [weakIntervalDerivative_ae_eq hh] with t ht
  exact congrArg (fun u : ℝ => w (x,t)*u) ht

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- weak_map_fibre_congr in AlignmentV2NaturalOverviewComponents; retain the existing
-- proof/interface under the explicit old-proof preservation instruction, without
-- asserting current reachability.
/-- Given [the covariate-dose weight](hyp:w), [the two raw test functions](hyp:f,g), [the outer covariate](hyp:x), [almost-everywhere equality of f and g under the displayed measure](hyp:hfg), [changing the test on an interval-null set leaves its fixed weak moment equal at every dose argument on that fibre](goal). -/
lemma weak_map_fibre_congr {X : Type*} (w : X × ℝ → ℝ) (f g : X × ℝ → ℝ)
    (x : X) (hfg : (fun t => f (x,t)) =ᵐ[intervalReference] (fun t => g (x,t))) :
    ∀ t, eqdWeakLinearMap w (x,t) f = eqdWeakLinearMap w (x,t) g := by
  intro t
  unfold eqdWeakLinearMap
  rw [weakIntervalDerivative_congr_ae hfg]

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- weak_derivative_add_ae in AlignmentV2NaturalOverviewComponents; retain the existing
-- proof/interface under the explicit old-proof preservation instruction, without
-- asserting current reachability.
/-- Given [the genuine weak derivative identity for f](hyp:hf), [the genuine weak derivative identity for g](hyp:hg), [the fixed weak derivative of the sum equals the sum of fixed weak derivatives almost everywhere](goal). -/
lemma weak_derivative_add_ae {f g df dg : ℝ → ℝ}
    (hf : HasWeakIntervalDerivative f df) (hg : HasWeakIntervalDerivative g dg) :
    weakIntervalDerivative (fun t => f t+g t) =ᵐ[intervalReference]
      (fun t => weakIntervalDerivative f t+weakIntervalDerivative g t) := by
  filter_upwards [weakIntervalDerivative_ae_eq (WeakDoseJetDraft.weak_add hf hg),
    weakIntervalDerivative_ae_eq hf,weakIntervalDerivative_ae_eq hg] with t hs hft hgt
  rw [hs,hft,hgt]

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- weak_derivative_smul_ae in AlignmentV2NaturalOverviewComponents; retain the
-- existing proof/interface under the explicit old-proof preservation instruction,
-- without asserting current reachability.
/-- Given [the genuine weak derivative identity for f](hyp:hf), [the real scaling coefficient](hyp:a), [the fixed weak derivative of the scaled function equals the scaled fixed weak derivative almost everywhere](goal). -/
lemma weak_derivative_smul_ae {f df : ℝ → ℝ}
    (hf : HasWeakIntervalDerivative f df) (a : ℝ) :
    weakIntervalDerivative (fun t => a*f t) =ᵐ[intervalReference]
      (fun t => a*weakIntervalDerivative f t) := by
  filter_upwards [weakIntervalDerivative_ae_eq (WeakDoseJetDraft.weak_const_mul hf a),
    weakIntervalDerivative_ae_eq hf] with t hs hft
  rw [hs,hft]

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- weak_map_bounded_fibre_ae in AlignmentV2NaturalOverviewComponents; retain the
-- existing proof/interface under the explicit old-proof preservation instruction,
-- without asserting current reachability.
/-- Given [the covariate-dose weight](hyp:w), [the raw test function](hyp:h), [membership in the existing bounded differentiable backend test domain](hyp:hh), [the outer covariate](hyp:x), [on this bounded differentiable backend test, the weak and classical EQD moments agree almost everywhere on the fibre](goal). -/
lemma weak_map_bounded_fibre_ae {X : Type*} [MeasurableSpace X]
    (w : X × ℝ → ℝ) (h : X × ℝ → ℝ)
    (hh : h ∈ EqdLawTestDomainDraft.boundedDoseDomain X) (x : X) :
    (fun t => eqdWeakLinearMap w (x,t) h) =ᵐ[intervalReference]
      (fun t => eqdLinearMap w (x,t) h) :=
  weak_map_fibre_ae w h x _ (WeakDerivativeDomainCoreDraft.boundedDose_has_weak h hh x)

/-- Given [the outer covariate reference](hyp:μX), [the covariate-dose weight](hyp:w), [the test and its proposed dose derivative](hyp:h,dh), [the specified genuine measurable integrable weak dose jet](hyp:hh), [the weak moment agrees almost everywhere under the product reference with the weight times the supplied genuine dose derivative](goal). -/
lemma weak_map_jet_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (w : X × ℝ → ℝ)
    (h dh : X × ℝ → ℝ) (hh : WeakDoseJetDraft.HasWeakDoseJet μX h dh) :
    (fun z => eqdWeakLinearMap w z h) =ᵐ[μX.prod intervalReference] (fun z => w z*dh z) := by
  filter_upwards [WeakDoseJetDraft.weak_dose_derivative_ae_eq μX hh] with z hz
  exact congrArg (fun u : ℝ => w z*u) hz

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- weighted_weak_ibp_general in AlignmentV2NaturalOverviewComponents; retain the
-- existing proof/interface under the explicit old-proof preservation instruction,
-- without asserting current reachability.
/-- Given [the genuine weak derivative identity for the test](hyp:hf), [C1 regularity of the coefficient on the closed interval](hyp:hU), [its zero value at the left endpoint](hyp:hU0), [its zero value at the right endpoint](hyp:hU1), [the weighted fixed weak-derivative integral equals the integral of the test against the negative coefficient derivative, without requiring a classical derivative of the test](goal). -/
lemma weighted_weak_ibp_general {f g U : ℝ → ℝ}
    (hf : HasWeakIntervalDerivative f g)
    (hU : ContDiffOn ℝ 1 U (Icc (0 : ℝ) 1)) (hU0 : U 0=0) (hU1 : U 1=0) :
    (∫ t in (0 : ℝ)..1, U t * weakIntervalDerivative f t) =
      ∫ t in (0 : ℝ)..1, -derivWithin U (Icc 0 1) t * f t := by
  obtain ⟨v, hfv, hvAC, hvD⟩ := WeakIntervalComponents.weak_has_AC_representative hf
  have hUAC : AbsolutelyContinuousOnInterval U 0 1 := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hU
  have hOp := weakIntervalDerivative_ae_eq hf
  have hLeft := ApplicationDensityComponents.interval_integral_eq_of_interval_ae
    ((EventuallyEq.rfl : U =ᵐ[intervalReference] U).fun_mul hOp) 1 (by norm_num)
  have hDer : (∫ t in (0 : ℝ)..1, U t * deriv v t) =
      ∫ t in (0 : ℝ)..1, U t * g t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hvD] with t ht
    intro htin
    rw [(ht (uIoc_subset_uIcc htin)).deriv]
  have hRight := ApplicationDensityComponents.interval_integral_eq_of_interval_ae
    ((WadAnchorComponents.deriv_eq_within_ae hU).fun_mul hfv.symm)
    1 (by norm_num)
  have hIBP : (∫ t in (0 : ℝ)..1, U t * deriv v t) =
      -(∫ t in (0 : ℝ)..1, deriv U t * v t) := by
    simpa only [hU0, hU1, zero_mul, sub_zero, zero_sub]
      using hUAC.integral_mul_deriv_eq_deriv_mul hvAC
  calc
    _ = ∫ t in (0 : ℝ)..1, U t * g t := hLeft
    _ = ∫ t in (0 : ℝ)..1, U t * deriv v t := hDer.symm
    _ = -(∫ t in (0 : ℝ)..1, deriv U t * v t) := hIBP
    _ = -(∫ t in (0 : ℝ)..1, derivWithin U (Icc 0 1) t * f t) :=
      congrArg Neg.neg hRight
    _ = _ := by
      rw [← intervalIntegral.integral_neg]
      congr 1
      funext t
      ring

/-- Given [the outer covariate reference](hyp:μX), [the density box and three density-derivative budgets](hyp:l,u,CX,CY₁,CY₂), [positivity of the lower density parameter](hyp:_hl), [the same law with a represented density in the unchanged joint EQD source domain](hyp:P), [the conditional quantile level](hyp:q), [the strict interior quantile-level condition](hyp:_hq), [the covariate-dose weight](hyp:w), [return the seven EQD score objects on the same joint source-law domain, using the fixed weak test derivative only for the moment-map component](goal). -/
-- @node: def:eqd-score-objects
noncomputable def SourceEqdWeakScoreObjects {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (l u CX CY₁ CY₂ : ℝ) (_hl : 0 < l)
    (P : {P : ProbabilityMeasure ((X × ℝ) × ℝ) //
      ∃ p, RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p ∧
        EqdJointFamilyBridge.sourceJointDensityDomain μX l u CX CY₁ CY₂ p})
    (q : ℝ) (_hq : 0 < q ∧ q < 1) (w : X × ℝ → ℝ) :=
  let p := applicationDensity ((μX.prod intervalReference).prod intervalReference)
    EqdContinuousSections P.val
  let numerator := fun z : X × ℝ =>
    weakIntervalDerivative (fun t => w (z.1, t) * eqdMarginal p (z.1, t)) z.2
  (eqdQuantileRaw p q, -- @realizes \gamma(conditional lower quantile at q)
    eqdWeakAlphaRaw p q w, -- @realizes \alpha(weighted marginal derivative divided by quantile density)
    eqdWeakLinearMap w, -- @realizes m_1(weight times the nuisance x1 derivative)
    (fun (o : (X × ℝ) × ℝ) (a : ℝ) => (if o.2 < a then (1 : ℝ) else 0) - q), -- @realizes \rho(strict conditional quantile score)
    (fun z : X × ℝ => -numerator z / eqdMarginal p z), -- @realizes \nu_m(negative weighted marginal derivative divided by marginal)
    (fun z : X × ℝ => p (z, eqdQuantileRaw p q z) / eqdMarginal p z), -- @realizes \nu_\rho(conditional density at the quantile)
    (fun z : X × ℝ =>
      weakIntervalDerivative (fun y => p (z, y)) (eqdQuantileRaw p q z) /
        eqdMarginal p z)) -- @realizes \upsilon_\rho(conditional y derivative at the quantile)


/-- Given [the outer covariate reference](hyp:μX), [the covariate-dose weight](hyp:w), [the raw test function](hyp:h), [membership in the existing bounded differentiable backend test domain](hyp:hh), [the weak and classical moments agree almost everywhere under the original product reference on this bounded differentiable backend domain](goal). -/
lemma weak_map_bounded_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (w : X × ℝ → ℝ) (h : X × ℝ → ℝ)
    (hh : h ∈ EqdLawTestDomainDraft.boundedDoseDomain X) :
    (fun z => eqdWeakLinearMap w z h) =ᵐ[μX.prod intervalReference]
      (fun z => eqdLinearMap w z h) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  have hD := EqdLawAuxiliaryMeasurableDraft.closed_interval_deriv_measurable h hh.1
    (fun x t ht => hh.2.1 x t ht)
  have hSet : MeasurableSet {z : X × ℝ | WeakDoseJetDraft.weakDoseDerivative h z =
      derivWithin (fun t => h (z.1,t)) (Icc (0 : ℝ) 1) z.2} :=
    measurableSet_eq_fun (WeakDoseJetDraft.weak_dose_derivative_measurable h hh.1) hD
  have hEq : WeakDoseJetDraft.weakDoseDerivative h =ᵐ[μX.prod intervalReference]
      (fun z => derivWithin (fun t => h (z.1,t)) (Icc (0 : ℝ) 1) z.2) := by
    have hF : ∀ᵐ x ∂μX,∀ᵐ t ∂intervalReference,
        WeakDoseJetDraft.weakDoseDerivative h (x,t)=derivWithin (fun v => h (x,v)) (Icc (0 : ℝ) 1) t := by
      exact Eventually.of_forall (fun x => by
        change weakIntervalDerivative (fun t => h (x,t)) =ᵐ[intervalReference]
          (fun t => derivWithin (fun v => h (x,v)) (Icc (0 : ℝ) 1) t)
        exact weakIntervalDerivative_ae_eq
          (f := fun t => h (x,t))
          (df := fun t => derivWithin (fun v => h (x,v)) (Icc (0 : ℝ) 1) t)
          (WeakDerivativeDomainCoreDraft.boundedDose_has_weak h hh x))
    exact (Measure.ae_prod_iff_ae_ae (μ := μX) (ν := intervalReference)
      (p := fun z : X × ℝ => WeakDoseJetDraft.weakDoseDerivative h z=
        derivWithin (fun t => h (z.1,t)) (Icc (0 : ℝ) 1) z.2) hSet).mpr hF
  filter_upwards [hEq] with z hz
  exact congrArg (fun u : ℝ => w z*u) hz

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- weak_moment_eq_legacy_on_bounded in AlignmentV2NaturalOverviewComponents; retain
-- the existing proof/interface under the explicit old-proof preservation instruction,
-- without asserting current reachability.
/-- Given [the outer covariate reference](hyp:μX), [the integration measure](hyp:ν), [absolute continuity under the original product reference](hyp:hAC), [the covariate-dose weight](hyp:w), [the raw test function](hyp:h), [membership in the existing bounded differentiable backend test domain](hyp:hh), [the actual weak and classical moment integrals are equal under the dominated measure for this backend test](goal). -/
lemma weak_moment_eq_legacy_on_bounded {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (ν : Measure (X × ℝ))
    (hAC : ν ≪ μX.prod intervalReference) (w : X × ℝ → ℝ) (h : X × ℝ → ℝ)
    (hh : h ∈ EqdLawTestDomainDraft.boundedDoseDomain X) :
    (∫ z,eqdWeakLinearMap w z h ∂ν) = ∫ z,eqdLinearMap w z h ∂ν :=
  integral_congr_ae ((weak_map_bounded_ae μX w h hh).filter_mono hAC.ae_le)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- score_other_six_fields_unchanged in AlignmentV2NaturalOverviewComponents; retain
-- the existing proof/interface under the explicit old-proof preservation instruction,
-- without asserting current reachability.
/-- Given [the outer covariate reference](hyp:μX), [the density box and three density-derivative budgets](hyp:l,u,CX,CY₁,CY₂), [positivity of the lower density parameter](hyp:hl), [the same law with a represented density in the unchanged joint EQD source domain](hyp:P), [the conditional quantile level](hyp:q), [the strict interior quantile-level condition](hyp:hq), [the covariate-dose weight](hyp:w), [the quantile, auxiliary and final four score objects equal the previous public tuple components exactly; only its moment-map component is changed](goal). -/
lemma score_other_six_fields_unchanged {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (l u CX CY₁ CY₂ : ℝ) (hl : 0 < l)
    (P : {P : ProbabilityMeasure ((X × ℝ) × ℝ) //
      ∃ p, RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p ∧
        EqdJointFamilyBridge.sourceJointDensityDomain μX l u CX CY₁ CY₂ p})
    (q : ℝ) (hq : 0 < q ∧ q < 1) (w : X × ℝ → ℝ) :
    let updated :=  SourceEqdWeakScoreObjects μX l u CX CY₁ CY₂ hl P q hq w
    let previous :=  CurrentAlignmentPredicateBindingsV2.SourceEqdScoreObjects μX l u CX CY₁ CY₂ hl P q hq w
    updated.1=previous.1 ∧ updated.2.1=previous.2.1 ∧ updated.2.2.2=previous.2.2.2 := by
  exact ⟨rfl,rfl,rfl⟩

end Papers.GeneralFunctional.EqdWeakScoreRepair













end WeakEqdReviewPart0


section WeakEqdReviewPart1
/-! UNCOMPILED extension; append after EqdWeakMomentCandidate. The test needs
only a genuine weak derivative. Coefficient AC is DERIVED from the original
EQD bounded classical coefficient derivative, not imposed on tests. -/
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.EqdWeakScoreRepair
open EqdLawAuxiliaryDraft EqdLawAuxiliaryMeasurableDraft EqdLawPopulationDraft EqdLawScoreDerivativeDraft

/-- Given [the genuine weak derivative identity for the test](hyp:hf), [absolute continuity of the coefficient](hyp:hU), [agreement of its actual derivative with the supplied coefficient derivative almost everywhere](hyp:hDU), [its zero left-endpoint value](hyp:hU0), [its zero right-endpoint value](hyp:hU1), [the weighted weak-derivative integral equals the test paired with the negative supplied coefficient derivative for an absolutely continuous coefficient](goal). -/
lemma weighted_weak_ibp_of_AC {f df U dU : ℝ → ℝ}
    (hf : HasWeakIntervalDerivative f df)
    (hU : AbsolutelyContinuousOnInterval U 0 1)
    (hDU : deriv U =ᵐ[intervalReference] dU) (hU0 : U 0=0) (hU1 : U 1=0) :
    (∫ t in (0 : ℝ)..1,U t*weakIntervalDerivative f t) =
      ∫ t in (0 : ℝ)..1,f t*(-dU t) := by
  obtain ⟨v,hfv,hvAC,hvD⟩ := WeakIntervalComponents.weak_has_AC_representative hf
  have hLeft := ApplicationDensityComponents.interval_integral_eq_of_interval_ae
    ((EventuallyEq.rfl : U =ᵐ[intervalReference] U).fun_mul (weakIntervalDerivative_ae_eq hf)) 1 (by norm_num)
  have hDer : (∫ t in (0 : ℝ)..1,U t*deriv v t) = ∫ t in (0 : ℝ)..1,U t*df t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hvD] with t ht
    intro htin
    rw [(ht (uIoc_subset_uIcc htin)).deriv]
  have hRight := ApplicationDensityComponents.interval_integral_eq_of_interval_ae
    (hDU.fun_mul hfv.symm) 1 (by norm_num)
  have hIBP : (∫ t in (0 : ℝ)..1,U t*deriv v t) = -(∫ t in (0 : ℝ)..1,deriv U t*v t) := by
    simpa only [hU0,hU1,zero_mul,sub_zero,zero_sub] using hU.integral_mul_deriv_eq_deriv_mul hvAC
  calc
    _ = ∫ t in (0 : ℝ)..1,U t*df t := hLeft
    _ = ∫ t in (0 : ℝ)..1,U t*deriv v t := hDer.symm
    _ = -(∫ t in (0 : ℝ)..1,deriv U t*v t) := hIBP
    _ = -(∫ t in (0 : ℝ)..1,dU t*f t) := congrArg Neg.neg hRight
    _ = _ := by
      rw [← intervalIntegral.integral_neg]
      congr 1
      funext t
      ring

/-- Given [the raw joint input](hyp:p), [the covariate-dose weight](hyp:w), [the density box, density-derivative budgets and weight bounds](hyp:l,u,CX,CY₁,CY₂,W,CW), [the density box [l/2,2u], C1 dose/C2 outcome sections and doubled derivative budgets](hyp:hs), [positivity of the lower density parameter](hyp:hl), [nonnegative W, positive CW and the C1 weight value/derivative bounds](hyp:hw), [zero weight values at both dose endpoints](hyp:hwb), [the raw test function](hyp:h), [the outer covariate](hyp:x), [the proposed weak derivative](hyp:dh), [the genuine weak derivative identity on this test fibre](hyp:hh), [the weighted weak EQD moment has the exact negative-numerator pairing on this fibre for a genuine weak test](goal). -/
lemma eqd_weak_fibre_pairing {X : Type*} [MeasurableSpace X]
    (p : (X × ℝ) × ℝ → ℝ) (w : X × ℝ → ℝ)
    (l u CX CY₁ CY₂ W CW : ℝ)
    (hs : EqdSmoothDomain l u CX CY₁ CY₂ p) (hl : 0 < l)
    (hw : Assumptions.EqdWeightSmoothBounded w W CW) (hwb : Assumptions.EqdWeightBoundary w)
    (h : X × ℝ → ℝ) (x : X) (dh : ℝ → ℝ)
    (hh : HasWeakIntervalDerivative (fun t => h (x,t)) dh) :
    (∫ t,eqdMarginal p (x,t)*eqdWeakLinearMap w (x,t) h ∂intervalReference) =
      ∫ t,h (x,t)*(-eqdNumerator p w (x,t)) ∂intervalReference := by
  let U : ℝ → ℝ := fun t => w (x,t)*eqdMarginal p (x,t)
  let dU : ℝ → ℝ := fun t => eqdNumerator p w (x,t)
  have hU : ∀ t ∈ Icc (0 : ℝ) 1,HasDerivWithinAt U (dU t) (Icc (0 : ℝ) 1) t := by
    intro t ht
    change HasDerivWithinAt (fun v => w (x,v)*eqdMarginal p (x,v))
      (eqdNumerator p w (x,t)) (Icc (0 : ℝ) 1) t
    rw [numerator_formula p w l u CX CY₁ CY₂ W CW hs hw (x,t) ht]
    exact weighted_marginal_hasDerivWithinAt p w l u CX CY₁ CY₂ W CW hs hw x t ht
  let B : ℝ := 2*CW*u+2*W*CX
  have hBound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖dU t‖ ≤ |B| := by
    rw [Real.norm_eq_abs]
    exact (numerator_bound p w l u CX CY₁ CY₂ W CW hs hl hw (x,t) ht).trans (le_abs_self B)
  have hLip : LipschitzOnWith ⟨|B|,abs_nonneg B⟩ U (Icc (0 : ℝ) 1) := by
    apply Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (show Convex ℝ (Icc (0 : ℝ) 1) from convex_Icc (0 : ℝ) 1) hU
    intro t ht
    exact_mod_cast hBound t ht
  have hUAC : AbsolutelyContinuousOnInterval U 0 1 := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval
    simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hLip
  have hDU : deriv U =ᵐ[intervalReference] dU := by
    change deriv U =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] dU
    rw [← restrict_Ioo_eq_restrict_Icc]
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    exact Eventually.of_forall (fun t ht =>
      ((hU t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv)
  have hU0 : U 0=0 := by simp only [U,(hwb x).1,zero_mul]
  have hU1 : U 1=0 := by simp only [U,(hwb x).2,zero_mul]
  have hPair := weighted_weak_ibp_of_AC hh hUAC hDU hU0 hU1
  rw [WadCoefficientComponents.interval_integral_reference,
    WadCoefficientComponents.interval_integral_reference] at hPair
  calc
    _ = ∫ t,U t*weakIntervalDerivative (fun v => h (x,v)) t ∂intervalReference := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun t => by unfold eqdWeakLinearMap U; ring)
    _ = _ := hPair

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- weak_moment_integrable_of_jet in AlignmentV2NaturalOverviewComponents; retain the
-- existing proof/interface under the explicit old-proof preservation instruction,
-- without asserting current reachability.
/-- Given [the outer covariate reference](hyp:μX), [the integration measure](hyp:ν), [absolute continuity under the original product reference](hyp:hAC), [the weight, test and proposed weak dose derivative](hyp:w,h,dh), [the weight value and derivative bounds](hyp:W,CW), [nonnegative W, positive CW and the C1 weight value/derivative bounds](hyp:hw), [physical joint measurability of the weight](hyp:hwm), [measurability and integrability of h and dh with their genuine fibrewise weak derivative identities](hyp:hJet), [integrability of the supplied derivative under the chosen measure](hyp:hD), [the actual weighted weak moment is absolutely integrable under the dominated measure, with no boundedness assumption on the test or its derivative](goal). -/
lemma weak_moment_integrable_of_jet {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (ν : Measure (X × ℝ))
    (hAC : ν ≪ μX.prod intervalReference)
    (w h dh : X × ℝ → ℝ) (W CW : ℝ)
    (hw : Assumptions.EqdWeightSmoothBounded w W CW) (hwm : Assumptions.EqdWeightJointMeasurable w)
    (hJet : WeakDoseJetDraft.HasWeakDoseJet μX h dh) (hD : Integrable dh ν) :
    Integrable (fun z => eqdWeakLinearMap w z h) ν := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  let wc : X × ℝ → ℝ := fun z => w (z.1,doseClamp z.2)
  have hWM : Measurable wc :=
    hwm.comp (measurable_fst.prodMk (dose_clamp_measurable.comp measurable_snd))
  have hWI : Integrable (fun z => wc z*dh z) ν := hD.bdd_mul hWM.aestronglyMeasurable
    (Eventually.of_forall (fun z => by
      rw [Real.norm_eq_abs]
      exact ((hw.2.2 z.1).2 (doseClamp z.2) (doseClamp z.2).property).1))
  have hOp := (weak_map_jet_ae μX w h dh hJet).filter_mono hAC.ae_le
  have hPhysRef : ∀ᵐ z ∂μX.prod intervalReference,z.2 ∈ Icc (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).ae
      (ae_restrict_mem measurableSet_Icc)
  have hEq : (fun z => wc z*dh z)=ᵐ[ν](fun z => eqdWeakLinearMap w z h) := by
    filter_upwards [hOp,hPhysRef.filter_mono hAC.ae_le] with z hop hz
    rw [hop]
    change w (z.1,doseClamp z.2)*dh z=w z*dh z
    rw [dose_clamp_eq hz]
  exact hWI.congr hEq

/-- Given [the outer covariate reference](hyp:μX), [the training law](hyp:P), [the raw joint input](hyp:p), [the actual training density representation](hyp:hp), [the raw target input and covariate-dose weight](hyp:qdens,w), [the density, derivative and weight bounds and quantile level](hyp:l,u,CX,CY₁,CY₂,W,CW,q), [the density box [l/2,2u], C1 dose/C2 outcome sections and doubled derivative budgets](hyp:hs), [positivity of the lower density parameter](hyp:hl), [nonnegative W, positive CW and the C1 weight value/derivative bounds](hyp:hw), [physical joint measurability of the weight](hyp:hwm), [zero weight values at both dose endpoints](hyp:hwb), [the strict interior quantile-level condition](hyp:hq), [the raw test function](hyp:h), [genuine weak dose derivatives on almost every outer fibre](hyp:hWeak), [square integrability of the test under the actual training marginal](hyp:hL2), [absolute integrability of its actual weak moment](hyp:hMoment), [the actual weak moment integral equals the unchanged population Riesz-coefficient pairing for every such weak test with a defined moment](goal). -/
lemma eqd_weak_population_pairing {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (qdens w : X × ℝ → ℝ) (l u CX CY₁ CY₂ W CW q : ℝ)
    (hs : EqdSmoothDomain l u CX CY₁ CY₂ p) (hl : 0 < l)
    (hw : Assumptions.EqdWeightSmoothBounded w W CW) (hwm : Assumptions.EqdWeightJointMeasurable w)
    (hwb : Assumptions.EqdWeightBoundary w) (hq : 0 < q ∧ q < 1)
    (h : X × ℝ → ℝ)
    (hWeak : ∀ᵐ x ∂μX, ∃ dh, HasWeakIntervalDerivative (fun t => h (x,t)) dh)
    (hL2 : MemLp h 2 (trainingMarginal P : Measure (X × ℝ)))
    (hMoment : Integrable (fun z => eqdWeakLinearMap w z h) (trainingMarginal P : Measure (X × ℝ))) :
    (∫ z,eqdWeakLinearMap w z h ∂(trainingMarginal P : Measure (X × ℝ))) =
      ∫ z,h z*(-Definitions.selectedAlpha (eqdAlphaSlice q w) p qdens z *
        conditionalScoreDerivative intervalReference p
          (fun o a => (if o.2 < a then (1 : ℝ) else 0)-q) (eqdQuantileRaw p q) z)
        ∂(trainingMarginal P : Measure (X × ℝ)) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  let k : X × ℝ → ℝ := fun z => -Definitions.selectedAlpha (eqdAlphaSlice q w) p qdens z *
    conditionalScoreDerivative intervalReference p (fun o a => (if o.2<a then (1 : ℝ) else 0)-q) (eqdQuantileRaw p q) z
  have hm := (actual_marginal_data μX P p hp l u CX CY₁ CY₂ hs).1
  have hK : MemLp k 2 (trainingMarginal P : Measure (X × ℝ)) :=
    (original_coefficients_memLp _ p hp.1 qdens w l u CX CY₁ CY₂ W CW q hs hl hw hwm hq).2
  have hPair : Integrable (fun z => h z*k z) (trainingMarginal P : Measure (X × ℝ)) := hL2.integrable_mul hK
  have hLI := (GeneralUpperBiasComponents.represented_integrable_iff _ _ _ _ hm).mp hMoment
  have hRI := (GeneralUpperBiasComponents.represented_integrable_iff _ _ _ _ hm).mp hPair
  have hPhys := (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).ae
    (ae_restrict_mem measurableSet_Icc : ∀ᵐ t ∂intervalReference,t ∈ Icc (0 : ℝ) 1)
  have hEq : (fun z => (h z*k z)*eqdMarginal p z)=ᵐ[μX.prod intervalReference]
      (fun z => h z*(-eqdNumerator p w z)) := by
    filter_upwards [hPhys] with z hz
    have hk := negative_riesz_coefficient p qdens w l u CX CY₁ CY₂ q hs hl hq z hz
    change k z = _ at hk
    rw [hk]
    have hNonzero : eqdMarginal p z ≠ 0 :=
      ((half_pos hl).trans_le (physical_marginal_bounds p l u CX CY₁ CY₂ hs z hz).1).ne'
    field_simp
  have hR0 : Integrable (fun z => h z*(-eqdNumerator p w z)) (μX.prod intervalReference) := hRI.congr hEq
  change (∫ z,eqdWeakLinearMap w z h ∂(trainingMarginal P : Measure (X × ℝ))) =
    ∫ z,h z*k z ∂(trainingMarginal P : Measure (X × ℝ))
  rw [GeneralUpperBiasComponents.represented_integral _ _ _ _ hm,
    GeneralUpperBiasComponents.represented_integral _ _ _ _ hm]
  calc
    _ = ∫ x,∫ t,eqdMarginal p (x,t)*eqdWeakLinearMap w (x,t) h ∂intervalReference ∂μX := by
      rw [integral_prod _ hLI]
      apply integral_congr_ae
      exact ae_of_all μX (fun x => integral_congr_ae (ae_of_all intervalReference (fun t => mul_comm _ _)))
    _ = ∫ x,∫ t,h (x,t)*(-eqdNumerator p w (x,t)) ∂intervalReference ∂μX := by
      apply integral_congr_ae
      filter_upwards [hWeak] with x hx
      obtain ⟨dh,hdh⟩ := hx
      exact eqd_weak_fibre_pairing p w l u CX CY₁ CY₂ W CW hs hl hw hwb h x dh hdh
    _ = ∫ z,h z*(-eqdNumerator p w z) ∂μX.prod intervalReference := (integral_prod _ hR0).symm
    _ = ∫ z,(h z*k z)*eqdMarginal p z ∂μX.prod intervalReference := integral_congr_ae hEq.symm

end Papers.GeneralFunctional.EqdWeakScoreRepair


end WeakEqdReviewPart1


section WeakEqdReviewPart2
/-! UNCOMPILED additive quotient/integrated certificate. The old pointwise
certificate and all its proofs remain unchanged. H is the SAME input domain;
this adapter adds no restriction or replacement of that domain. -/
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.EqdWeakScoreRepair

/-- Given [the training law](hyp:P), [the target measure](hyp:Q), [the actual moment map](hyp:m), [the unchanged raw test domain](hyp:H), [the true and fitted nuisance functions](hyp:γ,γhat), [record the same dense raw domain, true and fitted membership, and one bounded population-L2 extension of all actual integrable target moments, without asserting pointwise raw linearity](goal). -/
structure CertifiedIntegratedFunctionDomain {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (m : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ)) (γ γhat : Z → ℝ) where
  dense : Assumptions.IsDenseFunctionDomain P H
  true_mem : γ ∈ H
  fit_mem : γhat ∈ H
  extension : StrongDual ℝ (PopulationL2 P)
  moment : RieszMomentComponents.IsTargetMomentExtension P Q m H extension

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- integrated_of_pointwise in AlignmentV2NaturalOverviewComponents; retain the
-- existing proof/interface under the explicit old-proof preservation instruction,
-- without asserting current reachability.
/-- Given [the training law](hyp:P), [the target measure](hyp:Q), [the actual moment map](hyp:m), [the unchanged raw test domain](hyp:H), [the true and fitted nuisance functions](hyp:γ,γhat), [the existing stronger pointwise-linear domain certificate](hyp:D), [retain the same domain, nuisances and extension in the integrated certificate by forgetting the stronger pointwise-linearity field](goal). -/
noncomputable def integrated_of_pointwise {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (m : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ)) (γ γhat : Z → ℝ)
    (D : CertifiedLinearDomainComponents.CertifiedLinearFunctionDomain P Q m H γ γhat) :
    CertifiedIntegratedFunctionDomain P Q m H γ γhat :=
  ⟨D.dense,D.true_mem,D.fit_mem,D.extension,D.moment⟩

namespace CertifiedIntegratedFunctionDomain
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    {P : ProbabilityMeasure (Z × W)} {Q : ProbabilityMeasure Z}
    {m : Z → (Z → ℝ) → ℝ} {H : Set (Z → ℝ)} {γ γhat : Z → ℝ}

/-- Given [the same-H integrated-domain certificate](hyp:D), [form exactly the L2 submodule represented by raw functions in this same certified domain](goal). -/
def l2Domain (D : CertifiedIntegratedFunctionDomain P Q m H γ γhat) : Submodule ℝ (PopulationL2 P) :=
  CertifiedLinearDomainComponents.rawDomainImage P H D.dense

/-- Given [the same-H integrated-domain certificate](hyp:D), [the inclusion of this exact domain image into population L2 has dense range](goal). -/
lemma l2Domain_dense (D : CertifiedIntegratedFunctionDomain P Q m H γ γhat) : DenseRange D.l2Domain.subtype :=
  CertifiedLinearDomainComponents.rawDomainImage_dense P H D.dense

/-- Given [the same-H integrated-domain certificate](hyp:D), [the true and fitted nuisance classes belong to this exact L2 domain image and are square-integrable](goal). -/
lemma nuisances_in_domain (D : CertifiedIntegratedFunctionDomain P Q m H γ γhat) :
    Assumptions.NuisancesInDomain P D.l2Domain γ γhat := by
  let hγ := (D.dense.2.2.2.1 γ D.true_mem).2
  let hFit := (D.dense.2.2.2.1 γhat D.fit_mem).2
  exact ⟨hγ,hFit,⟨γ,D.true_mem,hγ,rfl⟩,⟨γhat,D.fit_mem,hFit,rfl⟩⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint integrated_congr
-- in AlignmentV2NaturalOverviewComponents; retain the existing proof/interface under
-- the explicit old-proof preservation instruction, without asserting current
-- reachability.
/-- Given [the same-H integrated-domain certificate](hyp:D), [the two raw test functions](hyp:f,g), [the first test belonging to the certified domain](hyp:hf), [the second test belonging to the certified domain](hyp:hg), [the first test representing a population-L2 class](hyp:hfLp), [the second test representing a population-L2 class](hyp:hgLp), [equality of those population-L2 classes](hyp:heq), [equal training-L2 classes have equal absolutely defined target moment integrals on this same domain](goal). -/
lemma integrated_congr (D : CertifiedIntegratedFunctionDomain P Q m H γ γhat)
    (f g : Z → ℝ) (hf : f ∈ H) (hg : g ∈ H)
    (hfLp : MemLp f 2 (trainingMarginal P : Measure Z))
    (hgLp : MemLp g 2 (trainingMarginal P : Measure Z)) (heq : hfLp.toLp f=hgLp.toLp g) :
    (∫ z,m z f ∂(Q : Measure Z))=∫ z,m z g ∂(Q : Measure Z) := by
  calc
    _ = D.extension (hfLp.toLp f) := (D.moment.2.2 f hf hfLp).symm
    _ = D.extension (hgLp.toLp g) := congrArg D.extension heq
    _ = _ := D.moment.2.2 g hg hgLp

-- keep: Currently unused saved-checkpoint/API compatibility endpoint integrated_add
-- in AlignmentV2NaturalOverviewComponents; retain the existing proof/interface under
-- the explicit old-proof preservation instruction, without asserting current
-- reachability.
/-- Given [the same-H integrated-domain certificate](hyp:D), [the two raw test functions](hyp:f,g), [the first test belonging to the certified domain](hyp:hf), [the second test belonging to the certified domain](hyp:hg), [the actual target moment integral is additive on the unchanged domain](goal). -/
lemma integrated_add (D : CertifiedIntegratedFunctionDomain P Q m H γ γhat)
    (f g : Z → ℝ) (hf : f ∈ H) (hg : g ∈ H) :
    (∫ z,m z (f+g) ∂(Q : Measure Z))=(∫ z,m z f ∂(Q : Measure Z))+(∫ z,m z g ∂(Q : Measure Z)) := by
  let hfLp := (D.dense.2.2.2.1 f hf).2
  let hgLp := (D.dense.2.2.2.1 g hg).2
  calc
    _ = D.extension ((hfLp.add hgLp).toLp (f+g)) :=
      (D.moment.2.2 (f+g) (D.dense.2.1 f hf g hg) (hfLp.add hgLp)).symm
    _ = D.extension (hfLp.toLp f+hgLp.toLp g) := congrArg D.extension (MemLp.toLp_add hfLp hgLp)
    _ = D.extension (hfLp.toLp f)+D.extension (hgLp.toLp g) := map_add D.extension _ _
    _ = _ := congrArg₂ (fun a b : ℝ => a+b) (D.moment.2.2 f hf hfLp) (D.moment.2.2 g hg hgLp)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint integrated_smul
-- in AlignmentV2NaturalOverviewComponents; retain the existing proof/interface under
-- the explicit old-proof preservation instruction, without asserting current
-- reachability.
/-- Given [the same-H integrated-domain certificate](hyp:D), [the real scaling coefficient](hyp:a), [the raw test argument](hyp:f), [the first test belonging to the certified domain](hyp:hf), [the actual target moment integral commutes with real scaling on the unchanged domain](goal). -/
lemma integrated_smul (D : CertifiedIntegratedFunctionDomain P Q m H γ γhat)
    (a : ℝ) (f : Z → ℝ) (hf : f ∈ H) :
    (∫ z,m z (a • f) ∂(Q : Measure Z))=a*(∫ z,m z f ∂(Q : Measure Z)) := by
  let hfLp := (D.dense.2.2.2.1 f hf).2
  calc
    _ = D.extension ((hfLp.const_smul a).toLp (a • f)) :=
      (D.moment.2.2 (a • f) (D.dense.2.2.1 a f hf) (hfLp.const_smul a)).symm
    _ = D.extension (a • hfLp.toLp f) := congrArg D.extension (MemLp.toLp_const_smul a hfLp)
    _ = a*D.extension (hfLp.toLp f) := by
      simpa only [smul_eq_mul] using D.extension.map_smul a (hfLp.toLp f)
    _ = _ := congrArg (fun t : ℝ => a*t) (D.moment.2.2 f hf hfLp)
end CertifiedIntegratedFunctionDomain

open EqdLawAuxiliaryMeasurableDraft EqdLawPopulationDraft

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- eqd_integrated_domain_of_weak_tests in AlignmentV2NaturalOverviewComponents; retain
-- the existing proof/interface under the explicit old-proof preservation instruction,
-- without asserting current reachability.
/-- Given [the outer covariate reference](hyp:μX), [the training law](hyp:P), [the raw joint input](hyp:p), [the actual training density representation](hyp:hp), [the raw target input and covariate-dose weight](hyp:qdens,w), [the density, derivative and weight bounds and quantile level](hyp:l,u,CX,CY₁,CY₂,W,CW,q), [the density box [l/2,2u], C1 dose/C2 outcome sections and doubled derivative budgets](hyp:hs), [positivity of the lower density parameter](hyp:hl), [nonnegative W, positive CW and the C1 weight value/derivative bounds](hyp:hw), [physical joint measurability of the weight](hyp:hwm), [zero weight values at both dose endpoints](hyp:hwb), [the strict interior quantile-level condition](hyp:hq), [the unchanged raw test domain](hyp:H), [the true and fitted nuisance functions](hyp:γ,γhat), [measurability, linear closure and dense population-L2 image of this same domain](hyp:hDense), [true nuisance membership in this same domain](hyp:hTrue), [fitted nuisance membership in this same domain](hyp:hFit), [genuine weak dose derivatives on almost every outer fibre](hyp:hWeak), [absolute integrability of the actual moments on the specified domain](hyp:hDefined), [construct the same-H integrated weak-moment certificate from the actual EQD coefficient dual and the proved weak population pairing](goal). -/
noncomputable def eqd_integrated_domain_of_weak_tests {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (qdens w : X × ℝ → ℝ) (l u CX CY₁ CY₂ W CW q : ℝ)
    (hs : EqdSmoothDomain l u CX CY₁ CY₂ p) (hl : 0 < l)
    (hw : Assumptions.EqdWeightSmoothBounded w W CW) (hwm : Assumptions.EqdWeightJointMeasurable w)
    (hwb : Assumptions.EqdWeightBoundary w) (hq : 0 < q ∧ q < 1)
    (H : Set (X × ℝ → ℝ)) (γ γhat : X × ℝ → ℝ)
    (hDense : Assumptions.IsDenseFunctionDomain P H) (hTrue : γ ∈ H) (hFit : γhat ∈ H)
    (hWeak : ∀ h ∈ H, ∀ᵐ x ∂μX, ∃ dh,HasWeakIntervalDerivative (fun t => h (x,t)) dh)
    (hDefined : ∀ h ∈ H,Integrable (fun z => eqdWeakLinearMap w z h) (trainingMarginal P : Measure (X × ℝ))) :
    CertifiedIntegratedFunctionDomain P (trainingMarginal P) (eqdWeakLinearMap w) H γ γhat := by
  classical
  let k : X × ℝ → ℝ := fun z => -Definitions.selectedAlpha (eqdAlphaSlice q w) p qdens z *
    conditionalScoreDerivative intervalReference p (fun o a => (if o.2<a then (1 : ℝ) else 0)-q) (eqdQuantileRaw p q) z
  have hk : MemLp k 2 (trainingMarginal P : Measure (X × ℝ)) :=
    (original_coefficients_memLp _ p hp.1 qdens w l u CX CY₁ CY₂ W CW q hs hl hw hwm hq).2
  let L := Classical.choose (AteRieszComponents.population_pairing_dual P k hk)
  have hL := Classical.choose_spec (AteRieszComponents.population_pairing_dual P k hk)
  refine ⟨hDense,hTrue,hFit,L,?_⟩
  refine ⟨hDense,hDefined,?_⟩
  intro h hh hLp
  calc
    L (hLp.toLp h) = ∫ z,h z*k z ∂(trainingMarginal P : Measure (X × ℝ)) := by
      rw [hL]
      apply integral_congr_ae
      filter_upwards [hLp.coeFn_toLp] with z hz
      rw [hz]
    _ = ∫ z,eqdWeakLinearMap w z h ∂(trainingMarginal P : Measure (X × ℝ)) :=
      (eqd_weak_population_pairing μX P p hp qdens w l u CX CY₁ CY₂ W CW q hs hl hw hwm hwb hq
        h (hWeak h hh) hLp (hDefined h hh)).symm

end Papers.GeneralFunctional.EqdWeakScoreRepair


end WeakEqdReviewPart2


section WeakEqdReviewPart3
/-! UNCOMPILED extension. Append after actual weak fibre/population pairing.
This identifies the coefficient with the UNCHANGED public nu_m formula on
its actual joint-M law domain, not a newly selected statistical law class. -/
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.EqdWeakScoreRepair
open EqdLawAuxiliaryMeasurableDraft EqdLawPopulationDraft EqdLawScoreDerivativeDraft

/-- Given [the raw joint input](hyp:p), [the covariate-dose weight](hyp:w), [the evaluation point](hyp:z), [define the unchanged public EQD Riesz coefficient as minus the weighted-marginal fixed weak derivative divided by that marginal](goal). -/
noncomputable def weakNuM {X : Type*} (p : (X × ℝ) × ℝ → ℝ) (w : X × ℝ → ℝ) (z : X × ℝ) : ℝ :=
  -weakIntervalDerivative (fun t => w (z.1,t)*eqdMarginal p (z.1,t)) z.2 / eqdMarginal p z

/-- Given [the outer covariate reference](hyp:μX), [the two joint input versions](hyp:p,p'), [the covariate-dose weight](hyp:w), [equality of those population-L2 classes](hyp:heq), [almost-everywhere changes of the joint density preserve the public weak Riesz coefficient almost everywhere under the product reference](goal). -/
lemma weak_nu_m_congr {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (p p' : (X × ℝ) × ℝ → ℝ) (w : X × ℝ → ℝ)
    (heq : p =ᵐ[(μX.prod intervalReference).prod intervalReference] p') :
    weakNuM p w =ᵐ[μX.prod intervalReference] weakNuM p' w := by
  have : SigmaFinite intervalReference := by unfold intervalReference;infer_instance
  have hmarg := ApplicationDensityComponents.eqd_marginal_ae μX p p' heq
  have hweighted : (fun z : X × ℝ => w z*eqdMarginal p z)=ᵐ[μX.prod intervalReference]
      (fun z => w z*eqdMarginal p' z) := by
    filter_upwards [hmarg] with z hz
    rw [hz]
  have hfunc : (fun x => weakIntervalDerivative (fun t => w (x,t)*eqdMarginal p (x,t)))=ᵐ[μX]
      (fun x => weakIntervalDerivative (fun t => w (x,t)*eqdMarginal p' (x,t))) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hweighted] with x hx
    exact weakIntervalDerivative_congr_ae hx
  have hLift := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae_eq hfunc
  filter_upwards [hLift,hmarg] with z hn hm
  unfold weakNuM
  have hv := congrFun hn z.2
  change weakIntervalDerivative (fun t => w (z.1,t)*eqdMarginal p (z.1,t)) z.2=
    weakIntervalDerivative (fun t => w (z.1,t)*eqdMarginal p' (z.1,t)) z.2 at hv
  rw [hv,hm]

/-- Given [the outer covariate reference](hyp:μX), [the raw joint input](hyp:p), [measurability of the joint input](hyp:hp), [the raw target input and covariate-dose weight](hyp:qdens,w), [the density, derivative and weight bounds and quantile level](hyp:l,u,CX,CY₁,CY₂,W,CW,q), [the density box [l/2,2u], C1 dose/C2 outcome sections and doubled derivative budgets](hyp:hs), [positivity of the lower density parameter](hyp:hl), [nonnegative W, positive CW and the C1 weight value/derivative bounds](hyp:hw), [the strict interior quantile-level condition](hyp:hq), [the original smooth coefficient equals the unchanged public weak coefficient almost everywhere under the product reference](goal). -/
lemma classical_coefficient_ae_weak_nu_m {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (p : (X × ℝ) × ℝ → ℝ) (hp : Measurable p) (qdens w : X × ℝ → ℝ)
    (l u CX CY₁ CY₂ W CW q : ℝ) (hs : EqdSmoothDomain l u CX CY₁ CY₂ p) (hl : 0 < l)
    (hw : Assumptions.EqdWeightSmoothBounded w W CW) (hq : 0 < q ∧ q < 1) :
    (fun z => -Definitions.selectedAlpha (eqdAlphaSlice q w) p qdens z *
      conditionalScoreDerivative intervalReference p (fun o a => (if o.2<a then (1 : ℝ) else 0)-q) (eqdQuantileRaw p q) z)
      =ᵐ[μX.prod intervalReference] weakNuM p w := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  have hi : ∀ᵐ t ∂intervalReference,t ∈ Ioo (0 : ℝ) 1 := by
    change ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),t ∈ Ioo (0 : ℝ) 1
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hPhys := (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).ae hi
  filter_upwards [hPhys] with z hz
  rw [negative_riesz_coefficient p qdens w l u CX CY₁ CY₂ q hs hl hq z (Ioo_subset_Icc_self hz)]
  have hreg := WeakSmoothComponents.smooth_weighted_marginal p hp l u CX CY₁ CY₂ hs w W CW hw z.1
  have hd := (hreg.2 z.2 hz).hasDerivAt
  have hop := WeakSmoothComponents.operator_at_interior hreg.1 hz hd
  have hwithin := hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one z.2 (Ioo_subset_Icc_self hz))
  unfold weakNuM eqdNumerator
  rw [hop,hwithin]

/-- Given [the outer covariate reference](hyp:μX), [the density, derivative and weight bounds and quantile level](hyp:l,u,CX,CY₁,CY₂,W,CW,q), [positivity of the lower density parameter](hyp:hl), [the strict interior quantile-level condition](hyp:hq), [the same law with a represented density in the unchanged joint EQD source domain](hyp:P), [the covariate-dose weight](hyp:w), [nonnegative W, positive CW and the C1 weight value/derivative bounds](hyp:hw), [physical joint measurability of the weight](hyp:hwm), [zero weight values at both dose endpoints](hyp:hwb), [the raw test function](hyp:h), [genuine weak dose derivatives on almost every outer fibre](hyp:hWeak), [square integrability of the test under the actual training marginal](hyp:hL2), [absolute integrability of the actual moments on the specified domain](hyp:hDefined), [the weak moment has the exact pairing with the public selected-density weak coefficient on the unchanged joint source-law domain](goal). -/
lemma public_weak_population_pairing {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (l u CX CY₁ CY₂ W CW q : ℝ) (hl : 0 < l) (hq : 0 < q ∧ q < 1)
    (P : {P : ProbabilityMeasure ((X × ℝ) × ℝ) // ∃ p,
      RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p ∧
      EqdJointFamilyBridge.sourceJointDensityDomain μX l u CX CY₁ CY₂ p})
    (w : X × ℝ → ℝ) (hw : Assumptions.EqdWeightSmoothBounded w W CW)
    (hwm : Assumptions.EqdWeightJointMeasurable w) (hwb : Assumptions.EqdWeightBoundary w)
    (h : X × ℝ → ℝ)
    (hWeak : ∀ᵐ x ∂μX, ∃ dh,HasWeakIntervalDerivative (fun t => h (x,t)) dh)
    (hL2 : MemLp h 2 (trainingMarginal P.val : Measure (X × ℝ)))
    (hDefined : Integrable (fun z => eqdWeakLinearMap w z h) (trainingMarginal P.val : Measure (X × ℝ))) :
    let ps := applicationDensity ((μX.prod intervalReference).prod intervalReference) EqdContinuousSections P.val
    (∫ z,eqdWeakLinearMap w z h ∂(trainingMarginal P.val : Measure (X × ℝ))) =
      ∫ z,h z*weakNuM ps w z ∂(trainingMarginal P.val : Measure (X × ℝ)) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  obtain ⟨p,hp,hSource⟩ := P.property
  obtain ⟨pj,hpj,hJoint,_hAE⟩ := EqdJointFamilyBridge.law_with_ae_joint_slices_has_global_joint_version
    μX P.val p l u CX CY₁ CY₂ hl hp hSource
  let ps := applicationDensity ((μX.prod intervalReference).prod intervalReference) EqdContinuousSections P.val
  have hSel := ApplicationDensityComponents.application_density_ae
    ((μX.prod intervalReference).prod intervalReference) EqdContinuousSections P.val pj hpj
  have hNu := weak_nu_m_congr μX ps pj w hSel
  let qdens : X × ℝ → ℝ := fun _ => 0
  have hCoef := classical_coefficient_ae_weak_nu_m μX pj hpj.1 qdens w l u CX CY₁ CY₂ W CW q hJoint.1 hl hw hq
  have hm := (actual_marginal_data μX P.val pj hpj l u CX CY₁ CY₂ hJoint.1).1
  have hAC : (trainingMarginal P.val : Measure (X × ℝ)) ≪ μX.prod intervalReference := by
    rw [← hm.2.2]
    exact withDensity_absolutelyContinuous _ _
  calc
    _ = ∫ z,h z*(-Definitions.selectedAlpha (eqdAlphaSlice q w) pj qdens z *
        conditionalScoreDerivative intervalReference pj (fun o a => (if o.2<a then (1 : ℝ) else 0)-q) (eqdQuantileRaw pj q) z)
        ∂(trainingMarginal P.val : Measure (X × ℝ)) :=
      eqd_weak_population_pairing μX P.val pj hpj qdens w l u CX CY₁ CY₂ W CW q hJoint.1 hl hw hwm hwb hq h hWeak hL2 hDefined
    _ = ∫ z,h z*weakNuM ps w z ∂(trainingMarginal P.val : Measure (X × ℝ)) := by
      apply integral_congr_ae
      filter_upwards [hCoef.filter_mono hAC.ae_le,hNu.filter_mono hAC.ae_le] with z hk hn
      rw [hk,hn]


/-- Given [the outer covariate reference](hyp:μX), [the density, derivative and weight bounds and quantile level](hyp:l,u,CX,CY₁,CY₂,W,CW,q), [positivity of the lower density parameter](hyp:hl), [the strict interior quantile-level condition](hyp:hq), [the same law with a represented density in the unchanged joint EQD source domain](hyp:P), [the covariate-dose weight](hyp:w), [nonnegative W, positive CW and the C1 weight value/derivative bounds](hyp:hw), [physical joint measurability of the weight](hyp:hwm), [the unchanged public weak coefficient belongs to the actual training-marginal L2 space](goal). -/
lemma public_weak_nu_m_memLp {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (l u CX CY₁ CY₂ W CW q : ℝ) (hl : 0 < l) (hq : 0 < q ∧ q < 1)
    (P : {P : ProbabilityMeasure ((X × ℝ) × ℝ) // ∃ p,
      RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p ∧
      EqdJointFamilyBridge.sourceJointDensityDomain μX l u CX CY₁ CY₂ p})
    (w : X × ℝ → ℝ) (hw : Assumptions.EqdWeightSmoothBounded w W CW)
    (hwm : Assumptions.EqdWeightJointMeasurable w) :
    let ps := applicationDensity ((μX.prod intervalReference).prod intervalReference) EqdContinuousSections P.val
    MemLp (weakNuM ps w) 2 (trainingMarginal P.val : Measure (X × ℝ)) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  obtain ⟨p,hp,hSource⟩ := P.property
  obtain ⟨pj,hpj,hJoint,_hAE⟩ := EqdJointFamilyBridge.law_with_ae_joint_slices_has_global_joint_version
    μX P.val p l u CX CY₁ CY₂ hl hp hSource
  let ps := applicationDensity ((μX.prod intervalReference).prod intervalReference) EqdContinuousSections P.val
  have hSel := ApplicationDensityComponents.application_density_ae
    ((μX.prod intervalReference).prod intervalReference) EqdContinuousSections P.val pj hpj
  have hNu := weak_nu_m_congr μX ps pj w hSel
  let qdens : X × ℝ → ℝ := fun _ => 0
  have hCoef := classical_coefficient_ae_weak_nu_m μX pj hpj.1 qdens w l u CX CY₁ CY₂ W CW q hJoint.1 hl hw hq
  have hm := (actual_marginal_data μX P.val pj hpj l u CX CY₁ CY₂ hJoint.1).1
  have hAC : (trainingMarginal P.val : Measure (X × ℝ)) ≪ μX.prod intervalReference := by
    rw [← hm.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hk := (original_coefficients_memLp (trainingMarginal P.val : Measure (X × ℝ)) pj hpj.1 qdens w
    l u CX CY₁ CY₂ W CW q hJoint.1 hl hw hwm hq).2
  have hEq := (hCoef.trans hNu.symm).filter_mono hAC.ae_le
  exact (memLp_congr_ae hEq).mp hk

end Papers.GeneralFunctional.EqdWeakScoreRepair


end WeakEqdReviewPart3


section WeakEqdReviewPart4
/-! UNCOMPILED source-facing same-H integrated domain. Append after the
integrated adapter and public weak coefficient/pairing proofs. H is unchanged;
its finite-moment domain condition is the source's existing well-definedness,
not the desired Riesz pairing conclusion. No global derivative bound is added. -/
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.EqdWeakScoreRepair

/-- Given [the outer covariate reference](hyp:μX), [the density, derivative and weight bounds and quantile level](hyp:l,u,CX,CY₁,CY₂,W,CW,q), [positivity of the lower density parameter](hyp:hl), [the strict interior quantile-level condition](hyp:hq), [the same law with a represented density in the unchanged joint EQD source domain](hyp:P), [the covariate-dose weight](hyp:w), [nonnegative W, positive CW and the C1 weight value/derivative bounds](hyp:hw), [physical joint measurability of the weight](hyp:hwm), [zero weight values at both dose endpoints](hyp:hwb), [the unchanged raw test domain](hyp:H), [the true and fitted nuisance functions](hyp:γ,γhat), [measurability, linear closure and dense population-L2 image of this same domain](hyp:hDense), [true nuisance membership in this same domain](hyp:hTrue), [fitted nuisance membership in this same domain](hyp:hFit), [genuine weak dose derivatives on almost every outer fibre](hyp:hWeak), [absolute integrability of the actual moments on the specified domain](hyp:hDefined), [construct the same-H source weak-moment domain certificate using the public weak coefficient and its actual bounded L2 pairing dual](goal). -/
noncomputable def public_integrated_eqd_domain {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (l u CX CY₁ CY₂ W CW q : ℝ) (hl : 0 < l) (hq : 0 < q ∧ q < 1)
    (P : {P : ProbabilityMeasure ((X × ℝ) × ℝ) // ∃ p,
      RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p ∧
      EqdJointFamilyBridge.sourceJointDensityDomain μX l u CX CY₁ CY₂ p})
    (w : X × ℝ → ℝ) (hw : Assumptions.EqdWeightSmoothBounded w W CW)
    (hwm : Assumptions.EqdWeightJointMeasurable w) (hwb : Assumptions.EqdWeightBoundary w)
    (H : Set (X × ℝ → ℝ)) (γ γhat : X × ℝ → ℝ)
    (hDense : Assumptions.IsDenseFunctionDomain P.val H) (hTrue : γ ∈ H) (hFit : γhat ∈ H)
    (hWeak : ∀ h ∈ H,∀ᵐ x ∂μX,∃ dh,HasWeakIntervalDerivative (fun t => h (x,t)) dh)
    (hDefined : ∀ h ∈ H,Integrable (fun z => eqdWeakLinearMap w z h) (trainingMarginal P.val : Measure (X × ℝ))) :
    CertifiedIntegratedFunctionDomain P.val (trainingMarginal P.val) (eqdWeakLinearMap w) H γ γhat := by
  classical
  let ps := applicationDensity ((μX.prod intervalReference).prod intervalReference) EqdContinuousSections P.val
  have hk := public_weak_nu_m_memLp μX l u CX CY₁ CY₂ W CW q hl hq P w hw hwm
  let L := Classical.choose (AteRieszComponents.population_pairing_dual P.val (weakNuM ps w) hk)
  have hL := Classical.choose_spec (AteRieszComponents.population_pairing_dual P.val (weakNuM ps w) hk)
  refine ⟨hDense,hTrue,hFit,L,hDense,hDefined,?_⟩
  intro h hh hLp
  calc
    L (hLp.toLp h) = ∫ z,h z*weakNuM ps w z ∂(trainingMarginal P.val : Measure (X × ℝ)) := by
      rw [hL]
      apply integral_congr_ae
      filter_upwards [hLp.coeFn_toLp] with z hz
      rw [hz]
    _ = ∫ z,eqdWeakLinearMap w z h ∂(trainingMarginal P.val : Measure (X × ℝ)) :=
      (public_weak_population_pairing μX l u CX CY₁ CY₂ W CW q hl hq P w hw hwm hwb h
        (hWeak h hh) hLp (hDefined h hh)).symm

end Papers.GeneralFunctional.EqdWeakScoreRepair

end WeakEqdReviewPart4


section WeakEqdReviewPart5
/-! UNCOMPILED integrated/estimator consumer bridges. These do not construct
an unsupported pointwise LinearOnDomain certificate. No model or domain is
replaced, and rate constants are transferred by exact estimator-law equality. -/
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.EqdWeakScoreRepair

/-- Given [the training law](hyp:P), [the target measure](hyp:Q), [the actual and comparison moment maps](hyp:m,old), [the unchanged raw test domain](hyp:H), [the bounded population-L2 functional](hyp:L), [the previous actual target-moment extension certificate](hyp:hOld), [target-almost-everywhere agreement of the actual moments for every domain test](hyp:hAE), [the same bounded extension certifies the new actual moments on the entire same domain after target-almost-everywhere moment agreement](goal). -/
lemma moment_extension_transfer_ae {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (m old : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ)) (L : StrongDual ℝ (PopulationL2 P))
    (hOld : RieszMomentComponents.IsTargetMomentExtension P Q old H L)
    (hAE : ∀ f ∈ H,(fun z => m z f)=ᵐ[(Q : Measure Z)](fun z => old z f)) :
    RieszMomentComponents.IsTargetMomentExtension P Q m H L := by
  refine ⟨hOld.1,?_,?_⟩
  · intro f hf
    exact (hOld.2.1 f hf).congr (hAE f hf).symm
  · intro f hf hLp
    exact (hOld.2.2 f hf hLp).trans (integral_congr_ae (hAE f hf)).symm

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- weak_map_joint_congr in AlignmentV2NaturalOverviewComponents; retain the existing
-- proof/interface under the explicit old-proof preservation instruction, without
-- asserting current reachability.
/-- Given [the outer covariate reference](hyp:μX), [the weight and two raw test versions](hyp:w,f,g), [almost-everywhere equality of f and g under the displayed measure](hyp:hfg), [product-reference almost-everywhere changes of a test preserve its fixed weak moment almost everywhere](goal). -/
lemma weak_map_joint_congr {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (w f g : X × ℝ → ℝ) (hfg : f =ᵐ[μX.prod intervalReference] g) :
    (fun z => eqdWeakLinearMap w z f)=ᵐ[μX.prod intervalReference](fun z => eqdWeakLinearMap w z g) := by
  have : SigmaFinite intervalReference := by unfold intervalReference;infer_instance
  have hfunc : (fun x => weakIntervalDerivative (fun t => f (x,t)))=ᵐ[μX]
      (fun x => weakIntervalDerivative (fun t => g (x,t))) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hfg] with x hx
    exact weakIntervalDerivative_congr_ae hx
  have hLift := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae_eq hfunc
  filter_upwards [hLift] with z hz
  unfold eqdWeakLinearMap
  have hv := congrFun hz z.2
  change weakIntervalDerivative (fun t => f (z.1,t)) z.2=
    weakIntervalDerivative (fun t => g (z.1,t)) z.2 at hv
  rw [hv]

/-- Given [the training law](hyp:P), [the target measure](hyp:Q), [the actual and comparison moment maps](hyp:m,old), [the observation score](hyp:ρ), [the two supplied regression and auxiliary pairs](hyp:γ,α,γold,αold), [target-law almost-everywhere equality of the evaluated fitted moments](hyp:hTarget), [training-law almost-everywhere equality of the fitted score-correction terms](hyp:hScore), [the sample count](hyp:N), [positivity of the sample count](hyp:hN), [the two estimators agree almost everywhere under the original independent joint IID sample law at this sample size](goal). -/
lemma dml_estimator_congr_ae {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (m old : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ)
    (γ α γold αold : Z → ℝ)
    (hTarget : (fun z => m z γ)=ᵐ[(Q : Measure Z)](fun z => old z γold))
    (hScore : (fun o : Z × W => α o.1*ρ o (γ o.1))=ᵐ[(P : Measure (Z × W))]
      (fun o => αold o.1*ρ o (γold o.1)))
    (N : ℕ) (hN : 0 < N) :
    (fun sample : JointSample Z W N => Definitions.DmlEstimator N hN m ρ γ α sample.1 sample.2)
      =ᵐ[jointSampleLaw P Q N]
    (fun sample => Definitions.DmlEstimator N hN old ρ γold αold sample.1 sample.2) := by
  have hT : ∀ᵐ target ∂Measure.pi (fun _ : Fin N => (Q : Measure Z)),
      ∀ i, m (target i) γ=old (target i) γold := by
    apply (ae_all_iff).mpr
    intro i
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin N => (Q : Measure Z)) i).ae_eq hTarget
  have hS : ∀ᵐ training ∂Measure.pi (fun _ : Fin N => (P : Measure (Z × W))),
      ∀ i, α (training i).1*ρ (training i) (γ (training i).1)=
        αold (training i).1*ρ (training i) (γold (training i).1) := by
    apply (ae_all_iff).mpr
    intro i
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin N => (P : Measure (Z × W))) i).ae_eq hScore
  have hTT := (Measure.quasiMeasurePreserving_snd
    (μ := Measure.pi (fun _ : Fin N => (P : Measure (Z × W))))
    (ν := Measure.pi (fun _ : Fin N => (Q : Measure Z)))).ae hT
  have hSS := (Measure.quasiMeasurePreserving_fst
    (μ := Measure.pi (fun _ : Fin N => (P : Measure (Z × W))))
    (ν := Measure.pi (fun _ : Fin N => (Q : Measure Z)))).ae hS
  change ∀ᵐ sample ∂(Measure.pi (fun _ : Fin N => (P : Measure (Z × W)))).prod
      (Measure.pi (fun _ : Fin N => (Q : Measure Z))), _
  filter_upwards [hTT,hSS] with sample ht hs
  unfold Definitions.DmlEstimator
  congr 1
  · congr 1
    exact Finset.sum_congr rfl (fun i _ => ht i)
  · congr 1
    exact Finset.sum_congr rfl (fun i _ => hs i)

/-- Given [the observation measure](hyp:R), [the two raw test functions](hyp:f,g), [almost-everywhere equality of f and g under the displayed measure](hyp:hfg), [the common target value and quantile level](hyp:target,ξ), [the absolute-error quantiles of the two versions are exactly equal at the common target and level](goal). -/
lemma absolute_error_quantile_congr_ae {Ω : Type*} [MeasurableSpace Ω]
    (R : Measure Ω) (f g : Ω → ℝ) (hfg : f =ᵐ[R] g) (target ξ : ℝ) :
    absoluteErrorQuantile R f target ξ=absoluteErrorQuantile R g target ξ := by
  unfold absoluteErrorQuantile
  congr 1
  funext t
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [hfg] with x hx
  exact congrArg (fun v : ℝ => |v-target| ≤ t) hx

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- l2_pairing_dual_unique in AlignmentV2NaturalOverviewComponents; retain the existing
-- proof/interface under the explicit old-proof preservation instruction, without
-- asserting current reachability.
/-- Given [the training law](hyp:P), [the common Riesz pairing function](hyp:k), [the two bounded population-L2 functionals](hyp:L,K), [the first functional having the displayed L2 pairing](hyp:hL), [the second functional having that same pairing](hyp:hK), [the two bounded L2 functionals are equal because they have the same pairing on every population-L2 vector](goal). -/
lemma l2_pairing_dual_unique {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (k : Z → ℝ) (L K : StrongDual ℝ (PopulationL2 P))
    (hL : ∀ h : PopulationL2 P,L h=∫ z,(h : Z → ℝ) z*k z ∂(trainingMarginal P : Measure Z))
    (hK : ∀ h : PopulationL2 P,K h=∫ z,(h : Z → ℝ) z*k z ∂(trainingMarginal P : Measure Z)) : L=K := by
  ext h
  rw [hL,hK]


/-- Given [the outer covariate reference](hyp:μX), [the training law](hyp:P), [the conditional quantile level](hyp:q), [the covariate-dose weight](hyp:w), [absolute integrability of the actual moments on the specified domain](hyp:hDefined), [the existing weak EQD target equals the actual integrated weak moment at the same public selected quantile](goal). -/
lemma weak_target_framework_agreement {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (q : ℝ) (w : X × ℝ → ℝ)
    (hDefined : let ps := applicationDensity ((μX.prod intervalReference).prod intervalReference) EqdContinuousSections P
      Integrable (fun z => eqdWeakLinearMap w z (eqdQuantileRaw ps q)) (trainingMarginal P : Measure (X × ℝ))) :
    let ps := applicationDensity ((μX.prod intervalReference).prod intervalReference) EqdContinuousSections P
    Definitions.EqdTarget μX P q w=
      ∫ z,eqdWeakLinearMap w z (eqdQuantileRaw ps q) ∂(trainingMarginal P : Measure (X × ℝ)) := by
  let ps := applicationDensity ((μX.prod intervalReference).prod intervalReference) EqdContinuousSections P
  unfold Definitions.EqdTarget
  change (∫ o,eqdWeakLinearMap w o.1 (eqdQuantileRaw ps q) ∂(P : Measure ((X × ℝ) × ℝ)))=
    ∫ z,eqdWeakLinearMap w z (eqdQuantileRaw ps q) ∂Measure.map Prod.fst (P : Measure ((X × ℝ) × ℝ))
  have hM : AEStronglyMeasurable (fun z => eqdWeakLinearMap w z (eqdQuantileRaw ps q))
      (Measure.map Prod.fst (P : Measure ((X × ℝ) × ℝ))) := by
    simpa only [trainingMarginal,ProbabilityMeasure.toMeasure_map] using hDefined.aestronglyMeasurable
  exact (integral_map (μ := (P : Measure ((X × ℝ) × ℝ)))
    (f := fun z => eqdWeakLinearMap w z (eqdQuantileRaw ps q)) measurable_fst.aemeasurable hM).symm

end Papers.GeneralFunctional.EqdWeakScoreRepair


end WeakEqdReviewPart5


section WeakEqdReviewPart6
/-! UNCOMPILED original-fit upper bridge. This uses a measurable version of the
WEAK moment at the SAME supplied fit, never classical differentiation of a weak
raw fit. H, score, fits, target moment extension and constants are unchanged. -/
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.EqdWeakScoreRepair

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- bounded_measurable_moment_version in AlignmentV2NaturalOverviewComponents; retain
-- the existing proof/interface under the explicit old-proof preservation instruction,
-- without asserting current reachability.
/-- Given [the target measure](hyp:Q), [the original moment integrand](hyp:F), [absolute integrability of the original integrand](hyp:hDefined), [the fitted-moment magnitude bound](hyp:Cm), [nonnegativity of the moment bound](hyp:hCm), [the almost-everywhere magnitude bound for the original integrand](hyp:hBound), [there is a globally measurable version of the same moment integrand with the same magnitude bound at every point](goal). -/
lemma bounded_measurable_moment_version {Z : Type*} [MeasurableSpace Z]
    (Q : Measure Z) (F : Z → ℝ) (hDefined : Integrable F Q)
    (Cm : ℝ) (hCm : 0 ≤ Cm) (hBound : ∀ᵐ z ∂Q, |F z| ≤ Cm) :
    ∃ g : Z → ℝ, Measurable g ∧ (∀ z, |g z| ≤ Cm) ∧ g=ᵐ[Q]F := by
  let g0 := hDefined.aestronglyMeasurable.mk F
  let g := fun z => max (-Cm) (min Cm (g0 z))
  have hM : Measurable g := measurable_const.max
    (measurable_const.min hDefined.aestronglyMeasurable.measurable_mk)
  refine ⟨g,hM,?_,?_⟩
  · intro z
    apply abs_le.mpr
    exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  · filter_upwards [hDefined.aestronglyMeasurable.ae_eq_mk,hBound] with z hz hb
    change max (-Cm) (min Cm (g0 z))=F z
    change F z=g0 z at hz
    rw [← hz,min_eq_right (abs_le.mp hb).2,max_eq_right (abs_le.mp hb).1]

/-- Given [the actual moment map](hyp:m), [the original fit and its replacement moment evaluation](hyp:fit,g), [the evaluation point](hyp:z), [the raw test argument](hyp:f), [use the supplied version only when the raw test equals the specified fit, and retain the original moment for every other raw test](goal). -/
noncomputable def evalMomentVersion {Z : Type*} (m : Z → (Z → ℝ) → ℝ)
    (fit g : Z → ℝ) (z : Z) (f : Z → ℝ) : ℝ := by
  classical
  exact if f=fit then g z else m z f

/-- Given [the target measure](hyp:Q), [the actual moment map](hyp:m), [the original fit and its replacement moment evaluation](hyp:fit,g), [target-almost-everywhere agreement of the replacement evaluation with the original moment at the same fit](hyp:hg), [the raw test argument](hyp:f), [every raw test retains its same target-almost-everywhere moment after this single-fit evaluation-version change](goal). -/
lemma evalMomentVersion_ae {Z : Type*} [MeasurableSpace Z]
    (Q : Measure Z) (m : Z → (Z → ℝ) → ℝ) (fit g : Z → ℝ)
    (hg : g=ᵐ[Q](fun z => m z fit)) (f : Z → ℝ) :
    (fun z => evalMomentVersion m fit g z f)=ᵐ[Q](fun z => m z f) := by
  classical
  by_cases h : f=fit
  · subst f
    simpa [evalMomentVersion] using hg
  · exact Eventually.of_forall (fun z => by simp only [evalMomentVersion,if_neg h])

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- evalMomentVersion_extension in AlignmentV2NaturalOverviewComponents; retain the
-- existing proof/interface under the explicit old-proof preservation instruction,
-- without asserting current reachability.
/-- Given [the training law](hyp:P), [the target measure](hyp:Q), [the actual moment map](hyp:m), [the unchanged raw test domain](hyp:H), [the original fit and its replacement moment evaluation](hyp:fit,g), [the bounded population-L2 functional](hyp:L), [the actual same-domain moment-extension certificate](hyp:hExt), [target-almost-everywhere agreement of the replacement evaluation at the same fit](hyp:hg), [the same domain and bounded extension certify the evaluation-version moments for every domain test](goal). -/
lemma evalMomentVersion_extension {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (m : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ)) (fit g : Z → ℝ)
    (L : StrongDual ℝ (PopulationL2 P))
    (hExt : RieszMomentComponents.IsTargetMomentExtension P Q m H L)
    (hg : g=ᵐ[(Q : Measure Z)](fun z => m z fit)) :
    RieszMomentComponents.IsTargetMomentExtension P Q (evalMomentVersion m fit g) H L :=
  moment_extension_transfer_ae P Q (evalMomentVersion m fit g) m H L hExt
    (fun f _ => evalMomentVersion_ae (Q : Measure Z) m fit g hg f)

/-- Given [the training law](hyp:P), [the target measure](hyp:Q), [the actual moment map](hyp:m), [the observation score](hyp:ρ), [the original fit, original auxiliary and replacement moment evaluation](hyp:fit,αfit,g), [target-almost-everywhere agreement of that moment version at the identical supplied fit](hyp:hg), [the sample count](hyp:N), [positivity of the sample count](hyp:hN), [the common target value and quantile level](hyp:target,ξ), [the original estimator at the identical supplied fit and auxiliary has exactly the same error quantile as its moment evaluation version](goal). -/
lemma original_fit_quantile_eq_eval_version {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (m : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (fit αfit g : Z → ℝ)
    (hg : g=ᵐ[(Q : Measure Z)](fun z => m z fit)) (N : ℕ) (hN : 0 < N) (target ξ : ℝ) :
    absoluteErrorQuantile (jointSampleLaw P Q N)
      (fun sample => Definitions.DmlEstimator N hN m ρ fit αfit sample.1 sample.2) target ξ=
    absoluteErrorQuantile (jointSampleLaw P Q N)
      (fun sample => Definitions.DmlEstimator N hN (evalMomentVersion m fit g) ρ fit αfit sample.1 sample.2) target ξ := by
  apply absolute_error_quantile_congr_ae
  exact dml_estimator_congr_ae P Q m (evalMomentVersion m fit g) ρ fit αfit fit αfit
    (evalMomentVersion_ae (Q : Measure Z) m fit g hg fit).symm EventuallyEq.rfl N hN

end Papers.GeneralFunctional.EqdWeakScoreRepair

end WeakEqdReviewPart6


section WeakEqdReviewPart7
/-! UNCOMPILED actual upper consumer. Append after OriginalFitUpperRepresentative.
All source upper conditions are the EXISTING fixed-kernel input data on an AE
version of the WEAK fitted moment. The conclusion uses the ORIGINAL supplied
fits and original moment/target, not the auxiliary representative. No C1 or
boundedDoseDomain premise appears. hExt transfers on the SAME H by the proved
same-H extension lemma; g exists from hDefined and the source Cm bound. -/
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.EqdWeakScoreRepair
open FixedKernelUniformSourceDraft
-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- upper_quantile_for_original_fit in AlignmentV2NaturalOverviewComponents; retain the
-- existing proof/interface under the explicit old-proof preservation instruction,
-- without asserting current reachability.
/-- Given [the covariate reference](hyp:μZ), [the outcome reference](hyp:μW), [the training law](hyp:P), [the fixed conditional outcome kernel](hyp:κ), [the target measure](hyp:Q), [the actual moment map](hyp:m₁), [the bounded population-L2 extension](hyp:extension), [the unchanged raw test domain](hyp:domain), [the raw joint input](hyp:p), [the observation score](hyp:ρ), [the true/fitted regressions, score-derivative version and fitted/chosen auxiliaries](hyp:γ,γhat,a,ahat,w), [the chosen conditional score-mean family](hyp:mean), [the unchanged auxiliary, conditional-mean, remainder, moment and score-moment constants](hyp:A,C,C2,Cm,Cρ), [the actual training density representation](hyp:hp), [the local conditional remainder radius](hyp:r2), [the two nonnegative supplied nuisance-error radii](hyp:εd,εa), [the fitted-moment evaluation version used by the upper inputs](hyp:g), [target-almost-everywhere agreement of that version at the original supplied fit](hyp:hg), [kernel centering, derivative, Lipschitz and remainder conditions, domain membership, moment extension, measurability, uniform bounds and nuisance accuracy for the evaluation representative](hyp:I), [the sample count](hyp:n), [positivity of the sample count](hyp:hn), [the quantile level](hyp:ξ), [positivity of the quantile level](hyp:hξ), [the quantile level below one](hyp:hξ1), [the estimator at the original supplied fit has the unchanged product-plus-quadratic-plus-sampling quantile bound, proved through its moment evaluation version](goal). -/
lemma upper_quantile_for_original_fit {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z)
    (μW : Measure W)
    [SigmaFinite μZ]
    [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W))
    (κ : ProbabilityTheory.Kernel Z W)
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
    (g : Z → ℝ)
    (hg : g=ᵐ[(Q : Measure Z)](fun z => m₁ z γhat))
    (I : FixedKernelUpperSourceInputs
      (κ := κ)
      (μZ := μZ)
      (μW := μW)
      (P := P)
      (Q := Q)
      (m₁ := evalMomentVersion m₁ γhat g)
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
    (n : ℕ) (hn : 0 < n) (ξ : ℝ) (hξ : 0 < ξ) (hξ1 : ξ < 1) :
    ENNReal.ofReal (absoluteErrorQuantile (jointSampleLaw P Q n)
      (fun sample => Definitions.DmlEstimator n hn m₁ ρ γhat ahat sample.1 sample.2)
      (∫ z,m₁ z γ ∂(Q : Measure Z)) ξ) ≤
    ENNReal.ofReal (Real.sqrt (2/(1-ξ)) *
      (C*(εa : ℝ)*(εd : ℝ)+A*C2*(εd : ℝ)^2+(Cm+A*Cρ)*(Real.sqrt n)⁻¹)) := by
  have hCut := (fixed_kernel_upper_inputs_probability
    (μZ := μZ)
    (μW := μW)
    (P := P)
    (κ := κ)
    (Q := Q)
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
    (εa := εa)
    (m₁ := evalMomentVersion m₁ γhat g) (I := I) n hn (1-ξ) (sub_pos.mpr hξ1)).2
  have hc : (1-(1-ξ) : ℝ)=ξ := by ring
  rw [hc] at hCut
  have hQuant := ENNReal.ofReal_le_ofReal
    (UpperQuantileComponents.absolute_error_quantile_le_of_cdf_ge _ _ _ ξ _ hξ hCut)
  have hTargetEq : (∫ z,evalMomentVersion m₁ γhat g z γ ∂(Q : Measure Z))=
      ∫ z,m₁ z γ ∂(Q : Measure Z) :=
    integral_congr_ae (evalMomentVersion_ae (Q : Measure Z) m₁ γhat g hg γ)
  rw [hTargetEq] at hQuant
  rw [original_fit_quantile_eq_eval_version P Q m₁ ρ γhat ahat g hg n hn
    (∫ z,m₁ z γ ∂(Q : Measure Z)) ξ]
  exact hQuant

end Papers.GeneralFunctional.EqdWeakScoreRepair

end WeakEqdReviewPart7


end EqdWeakSourceIntegrated43

section CheckedEqdWeakApplicationConsumer1
/-! HELD, UNVERIFIED thin public EQD application closure. Append after actual
checked43 or import its eventual canonical module. The first conjunct is the
EXACT existing source theorem result, including its classical proof backend
and unchanged full weak-class risk. The second proves the source weak-domain
interface for every supplied source H with its already-required finite moments;
it adds no hypothesis to the original EQD theorem. -/
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.EqdWeakScoreRepair
open EqdJointFamilyBridge
/-- [The unchanged classical proof framework and full weak-class lower rate hold at the exact quarter radius, together with a same-domain integrated weak-moment certificate, actual weak-target identity and exact quantile-version equality at the original supplied regression and auxiliary, for every dense source weak domain containing the true and fitted regressions and having defined moments](goal). All original source regularity, actual derivative slack, curvature and quantile conditions are retained; the final weak law class is not narrowed to its smooth proof subclass. Use [the source covariate dimension](hyp:K), [the source dimension condition](hyp:hK), [the literal source support](hyp:S), [the covariate reference](hyp:μX), [the anchor training law](hyp:Phat), [the fixed anchor density](hyp:phat), [the density representation](hyp:hp), [the EQD weight](hyp:w), [the source weight bound](hyp:W), [the weight derivative budget](hyp:CW), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the treatment-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY₁), [the second outcome-derivative budget](hyp:CY₂), [the interior quantile level](hyp:q), [the quantile level](hyp:ξ), [the nuisance-radius floor coefficient](hyp:cmin), [the interior quantile level](hyp:hq), [the source weight smoothness and bounds](hyp:hw), [the joint weight measurability](hyp:hwmeas), [the weight boundary condition](hyp:hboundary), [the source density differentiability condition](hyp:hc), [the anchor density bounds](hyp:hb), [the source derivative-budget condition](hyp:hd), [the source mixed-density derivatives](hyp:hmixed), [the actual anchor derivative slack](hyp:hslack), [the source slicing nondegeneracy](hyp:hnondeg), [the actual raw anchor auxiliary being nonzero almost everywhere under μX.prod intervalReference](hyp:hnonzero), [the nonzero target curvature condition](hyp:hcurvature), [the source quantile range](hyp:hξ), [the positive floor coefficient](hyp:hfloor). -/
-- @node: SourceEqdQuarterWeakApplication
theorem SourceEqdQuarterWeakApplication
    (K : ℕ) (hK : Assumptions.EqdDimensionSlicing K) (S : Set (Fin (K - 1) → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((S × ℝ) × ℝ)) (phat : (S × ℝ) × ℝ → ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) Phat phat)
    (w : S × ℝ → ℝ) (W CW l u CX CY₁ CY₂ q ξ cmin : ℝ)
    (hq : 0 < q ∧ q < 1)
    (hw : Assumptions.EqdWeightSmoothBounded w W CW)
    (hwmeas : Assumptions.EqdWeightJointMeasurable w)
    (hboundary : Assumptions.EqdWeightBoundary w)
    (hc : Assumptions.EqdDensityDifferentiability phat)
    (hb : Assumptions.EqdDensityBounds μX phat l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX phat CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives phat)
    (hslack : eLpNorm (fun o => derivWithin (fun t => phat ((o.1.1, t), o.2))
      (Set.Icc 0 1) o.1.2) ⊤ ((μX.prod intervalReference).prod intervalReference) <
        ENNReal.ofReal CX ∧
      eLpNorm (fun o => derivWithin (fun y => phat (o.1, y)) (Set.Icc 0 1) o.2)
        ⊤ ((μX.prod intervalReference).prod intervalReference) < ENNReal.ofReal CY₁ ∧
      eLpNorm (fun o => derivWithin (fun y => derivWithin (fun v => phat (o.1, v))
        (Set.Icc 0 1) y) (Set.Icc 0 1) o.2)
        ⊤ ((μX.prod intervalReference).prod intervalReference) < ENNReal.ofReal CY₂)
    (hnondeg : CompactUniformReferenceComponents.SourceEqdSlicingNondegeneracy S μX)
    (hnonzero : Assumptions.SourceEqdAlphaNonzeroAE μX phat q w)
    (hcurvature : Assumptions.EqdCurvatureMass μX phat q w)
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hfloor : 0 < cmin) :
    (    let pa := eqdAnchorDensity μX Phat l u CX CY₁ CY₂
    let r := l / 4
    0 < r ∧ r ≤ l / 2 ∧
    let p := anchoredApplicationDensity ((μX.prod intervalReference).prod intervalReference)
      (EqdSmoothDomain l u CX CY₁ CY₂) Phat pa
    let qdens := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let smooth := applicationLawClass ((μX.prod intervalReference).prod intervalReference)
      (sourceJointDensityDomain μX l u CX CY₁ CY₂) pa r (l / 2) (2 * u)
    let model := noShiftLocalModel smooth
    let χ := fun P (_Q : ProbabilityMeasure (S × ℝ)) => Definitions.EqdTarget μX P q w
    ApplicationFramework μX intervalReference intervalReference (sourceJointSliceClass l u CX CY₁ CY₂)
      model Phat (trainingMarginal Phat) p qdens
      (fun x h => eqdGammaSlice x h q) (eqdAlphaSlice q w) (eqdLinearMap w)
      (fun o a => (if o.2 < a then 1 else 0) - q) χ true ∧
    (∀ P ∈ smooth, P ∈ applicationLawClass ((μX.prod intervalReference).prod intervalReference)
      (EqdWeakDomain μX l u CX CY₁ CY₂) pa r (l / 2) (2 * u)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα → ∃ n₀ : ℕ,
      ∀ n ≥ n₀, 0 < n →
        ENNReal.ofReal (C * ((εγ n : ℝ) ^ 2 + (εγ n : ℝ) * (εα n : ℝ) + (Real.sqrt n)⁻¹)) ≤
          csRiskAt χ ξ ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ n
            (noShiftLocalModel (eqdUncertaintyClass μX Phat pa q w r l u CX CY₁ CY₂
              (εγ n) (εα n)))) ∧
    (let pa := eqdAnchorDensity μX Phat l u CX CY₁ CY₂
     ∀ P : {P : ProbabilityMeasure ((S × ℝ) × ℝ) // ∃ p,
       RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p ∧
       EqdJointFamilyBridge.sourceJointDensityDomain μX l u CX CY₁ CY₂ p},
     let ps := applicationDensity ((μX.prod intervalReference).prod intervalReference) EqdContinuousSections P.val
     let γ := eqdQuantileRaw ps q
     let γhat := eqdQuantileRaw pa q
     let αhat := eqdWeakAlphaRaw pa q w
     ∀ H : Set (S × ℝ → ℝ),
       Assumptions.IsDenseFunctionDomain P.val H → γ ∈ H → γhat ∈ H →
       (∀ h ∈ H,∀ᵐ x ∂μX,∃ dh,HasWeakIntervalDerivative (fun t => h (x,t)) dh) →
       (∀ h ∈ H,Integrable (fun z => eqdWeakLinearMap w z h)
          (trainingMarginal P.val : Measure (S × ℝ))) →
       Nonempty (CertifiedIntegratedFunctionDomain P.val (trainingMarginal P.val)
         (eqdWeakLinearMap w) H γ γhat) ∧
       Definitions.EqdTarget μX P.val q w=
         (∫ z,eqdWeakLinearMap w z γ ∂(trainingMarginal P.val : Measure (S × ℝ))) ∧
       ∀ g : S × ℝ → ℝ,
         g=ᵐ[(trainingMarginal P.val : Measure (S × ℝ))](fun z => eqdWeakLinearMap w z γhat) →
         ∀ N : ℕ, ∀ hN : 0 < N, ∀ ζ : ℝ,
         absoluteErrorQuantile (jointSampleLaw P.val (trainingMarginal P.val) N)
           (fun sample => Definitions.DmlEstimator N hN (eqdWeakLinearMap w)
             (fun (o : (S × ℝ) × ℝ) a => (if o.2<a then (1 : ℝ) else 0)-q)
             γhat αhat sample.1 sample.2) (Definitions.EqdTarget μX P.val q w) ζ =
         absoluteErrorQuantile (jointSampleLaw P.val (trainingMarginal P.val) N)
           (fun sample => Definitions.DmlEstimator N hN (evalMomentVersion (eqdWeakLinearMap w) γhat g)
             (fun (o : (S × ℝ) × ℝ) a => (if o.2<a then (1 : ℝ) else 0)-q)
             γhat αhat sample.1 sample.2) (Definitions.EqdTarget μX P.val q w) ζ) := by
  constructor
  · exact (SourceApplicationBindingsDraft.SourceEqdQuarterAE K hK S μX Phat phat hp w W CW l u CX CY₁ CY₂ q ξ cmin
      hq hw hwmeas hboundary hc hb hd hmixed hslack hnondeg hnonzero hcurvature hξ hfloor)
  · dsimp only
    intro P H hDense hTrue hFit hWeak hDefined
    let pa := eqdAnchorDensity μX Phat l u CX CY₁ CY₂
    let ps := applicationDensity ((μX.prod intervalReference).prod intervalReference) EqdContinuousSections P.val
    let γ := eqdQuantileRaw ps q
    let γhat := eqdQuantileRaw pa q
    let αhat := eqdWeakAlphaRaw pa q w
    refine ⟨⟨public_integrated_eqd_domain μX l u CX CY₁ CY₂ W CW q hb.1 hq P w hw hwmeas hboundary
      H γ γhat hDense hTrue hFit hWeak hDefined⟩,?_,?_⟩
    · exact weak_target_framework_agreement μX P.val q w (hDefined γ hTrue)
    · intro g hg N hN ζ
      exact original_fit_quantile_eq_eval_version P.val (trainingMarginal P.val)
        (eqdWeakLinearMap w) (fun (o : (S × ℝ) × ℝ) a => (if o.2<a then (1 : ℝ) else 0)-q)
        γhat αhat g hg N hN (Definitions.EqdTarget μX P.val q w) ζ

end Papers.GeneralFunctional.EqdWeakScoreRepair

end CheckedEqdWeakApplicationConsumer1


section ApprovedOverlapLowerClassScope

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators Topology
namespace Papers.GeneralFunctional.OverlapLowerClassRepair
open AteHellingerFoundations AteParametricComponents

/-- For [the covariate law](hyp:PX), [propensity](hyp:m), and [one margin](hyp:δ),
[the margin is positive and bounds the propensity away from both endpoints
almost everywhere under the entire fixed covariate law](goal). -/
def UniformOverlapAt {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (m : X → ℝ) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ᵐ x ∂(PX : Measure X), δ ≤ m x ∧ m x ≤ 1-δ

/-- For [the covariate law](hyp:PX) and [propensity](hyp:m), [there is one positive
uniform covariate-almost-everywhere overlap margin for this candidate](goal).
The margin is not chosen separately at each covariate point. -/
-- @realizes m(candidate-specific positive overlap uniform in the covariate)
def HasUniformOverlap {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (m : X → ℝ) : Prop :=
  ∃ δ : ℝ, UniformOverlapAt PX m δ

/-- For [the original law and fits](hyp:PX,mhat,ghat), [the two error radii](hyp:εm,εg),
and [a fixed margin](hyp:δ), [intersect the original nuisance class with that
particular uniform overlap certificate](goal). This is a proof subclass. -/
def commonMarginClass {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (mhat : X → ℝ) (ghat : Bool → X → ℝ)
    (εm εg : ℝ≥0) (δ : ℝ) : Set {mg : (X → ℝ) × (Bool → X → ℝ) //
      IsAteNuisancePair mg.1 mg.2} :=
  ateUncertaintyClass PX mhat ghat εm εg ∩ {mg | UniformOverlapAt PX mg.val.1 δ}

/-- For [the original law and fits](hyp:PX,mhat,ghat) and [error radii](hyp:εm,εg),
[the approved lower class is exactly the old error class intersected with
existence of a positive uniform overlap margin for each candidate](goal).
Outcome probabilities retain their original closed ranges. -/
def overlapUncertaintyClass {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (mhat : X → ℝ) (ghat : Bool → X → ℝ)
    (εm εg : ℝ≥0) : Set {mg : (X → ℝ) × (Bool → X → ℝ) //
      IsAteNuisancePair mg.1 mg.2} :=
  ateUncertaintyClass PX mhat ghat εm εg ∩ {mg | HasUniformOverlap PX mg.val.1}

/-- From [a positive uniform overlap certificate](hyp:h), [the propensity is
strictly between zero and one almost everywhere](goal). -/
lemma strict_of_overlap {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (m : X → ℝ) (h : HasUniformOverlap PX m) :
    ∀ᵐ x ∂(PX : Measure X), 0 < m x ∧ m x < 1 := by
  obtain ⟨δ,hδ,hbounds⟩ := h
  filter_upwards [hbounds] with x hx
  constructor <;> linarith [hδ,hx.1,hx.2]

/-- For [the law and fits](hyp:PX,mhat,ghat), [radii](hyp:εm,εg), and
[a fixed margin](hyp:δ), [the fixed-margin proof subclass lies inside the
approved class with an existential uniform margin](goal). -/
lemma commonMarginClass_subset {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (mhat : X → ℝ) (ghat : Bool → X → ℝ)
    (εm εg : ℝ≥0) (δ : ℝ) :
    commonMarginClass PX mhat ghat εm εg δ ⊆ overlapUncertaintyClass PX mhat ghat εm εg := by
  intro mg hmg
  exact ⟨hmg.1,δ,hmg.2⟩

/-- Given [the fitted scalar overlap box](hyp:hbox), [a nonnegative amplitude](hyp:hε0),
[the amplitude fitting within the remaining margin](hyp:hcap), and
[a multiplier bounded by one](hyp:hΔ), [the perturbed propensity retains the
specified margin](goal). -/
lemma scalar_margin (m c δ ε Δ : ℝ) (hbox : c ≤ m ∧ m ≤ 1-c)
    (hε0 : 0 ≤ ε) (hcap : ε ≤ c-δ) (hΔ : |Δ| ≤ 1) :
    δ ≤ m+ε*Δ ∧ m+ε*Δ ≤ 1-δ := by
  have hd := abs_le.mp hΔ
  have hlo : -ε ≤ ε*Δ := by nlinarith [hd.1]
  have hhi : ε*Δ ≤ ε := by nlinarith [hd.2]
  constructor <;> linarith [hbox.1,hbox.2]

/-- Use [the two nonnegative error radii](hyp:εm,εg). Given [the covariate law](hyp:PX), [fits](hyp:mhat,ghat), [their positive margin](hyp:hb),
[the desired positive margin](hyp:hδ), [the fitting amplitude cap](hyp:hcap),
[positive partition depth](hyp:hr), and [the paired partition](hyp:hB),
[EVERY signed paired alternative has the same prescribed uniform margin](goal).
This margin is fixed before the partition, signs or sample count. -/
lemma paired_margin_at {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (mhat : X → ℝ) (ghat : Bool → X → ℝ)
    (c δ : ℝ) (hb : Assumptions.EstimatorMargin mhat ghat c) (hδ : 0 < δ)
    (εm εg : ℝ≥0) (hcap : (εm : ℝ) ≤ c-δ)
    (r : ℕ) (hr : 0 < r) (B : Fin (2^(r-1)) × Bool → Set X)
    (hB : Definitions.IsPairedPartition B) (signs : Fin (2^(r-1)) → Bool) :
    UniformOverlapAt PX (Definitions.AteAlternatives mhat ghat εm εg
      (Definitions.AtePairedBump r hr B hB signs)).1 δ := by
  refine ⟨hδ,ae_of_all _ fun x => ?_⟩
  have hsq := PairedBumpComponents.bump_square_one
    (show 0 < 2^(r-1) by positivity) B hB signs x
  have habs : |Definitions.AtePairedBump r hr B hB signs x| ≤ 1 := by
    change (Definitions.AtePairedBump r hr B hB signs x)^2 = 1 at hsq
    nlinarith [sq_abs (Definitions.AtePairedBump r hr B hB signs x),
      abs_nonneg (Definitions.AtePairedBump r hr B hB signs x)]
  exact scalar_margin (mhat x) c δ (εm : ℝ) _ (hb.2.2.1 x) εm.2 hcap habs

/-- Use [the nonnegative error radii](hyp:εm,εg), [positive partition depth](hyp:hr), and [the measurable paired partition](hyp:hB). Given [a strictly positive fitted margin](hyp:hb) and [an error below it](hyp:hstrict),
[the actual paired propensity has the positive common margin c-epsilon_m](goal).
The original outcome range and construction are unchanged. -/
lemma paired_overlap_of_strict {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (mhat : X → ℝ) (ghat : Bool → X → ℝ)
    (c : ℝ) (hb : Assumptions.EstimatorMargin mhat ghat c)
    (εm εg : ℝ≥0) (hstrict : (εm : ℝ) < c)
    (r : ℕ) (hr : 0 < r) (B : Fin (2^(r-1)) × Bool → Set X)
    (hB : Definitions.IsPairedPartition B) (signs : Fin (2^(r-1)) → Bool) :
    HasUniformOverlap PX (Definitions.AteAlternatives mhat ghat εm εg
      (Definitions.AtePairedBump r hr B hB signs)).1 := by
  refine ⟨c-(εm : ℝ),paired_margin_at PX mhat ghat c (c-(εm : ℝ)) hb
    (sub_pos.mpr hstrict) εm εg ?_ r hr B hB signs⟩
  linarith

/-- Given [the original fitted margin](hyp:hb), [the fitted propensity itself
has the fixed positive half-margin](goal), independently of every error radius. -/
lemma baseline_margin_half {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (mhat : X → ℝ) (ghat : Bool → X → ℝ)
    (c : ℝ) (hb : Assumptions.EstimatorMargin mhat ghat c) :
    UniformOverlapAt PX mhat (c/2) := by
  refine ⟨half_pos hb.1,ae_of_all _ fun x => ?_⟩
  have hx := hb.2.2.1 x
  constructor <;> linarith [hb.1,hx.1,hx.2]

/-- Use [a positive sample count](hyp:hn), [the uniform covariate identity](hyp:hU), and [an interior quantile level](hyp:hξ). For [any two candidate classes](hyp:C,D), [their inclusion](hyp:hCD) gives
[the correctly directed minimax comparison from the smaller to the larger class](goal).
This lemma is never used to infer a smaller-class lower bound from an old larger-class bound. -/
lemma minimax_mono (K n : ℕ) (hn : 0 < n)
    (PX : ProbabilityMeasure (AteCube K)) (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1)
    (C D : Set {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) // IsAteNuisancePair mg.1 mg.2})
    (hCD : C ⊆ D) :
    Definitions.AteMinimaxRisk K n hn PX hU ξ hξ C ≤
      Definitions.AteMinimaxRisk K n hn PX hU ξ hξ D := by
  unfold Definitions.AteMinimaxRisk
  apply iInf_mono
  intro estimator
  apply iSup_le
  intro mg
  exact le_iSup_of_le (⟨mg.val,hCD mg.property⟩ : D) le_rfl

/-- Use [the nonnegative error radii](hyp:εm,εg). Given [the source fit and confidence hypotheses](hyp:hK,hn,hU,hm,hg,hb,hξ,hs),
[a set of valid Bernoulli nuisance pairs](hyp:C) with [the fitted baseline](hyp:hbaseMember)
and [every actual paired hard alternative](hyp:hfamilyMember), [the original
product-error testing proof gives its lower bound INSIDE that class](goal).
Only the two membership constructions differ from the old proof. -/
lemma product_lower_bound_of_class (K n : ℕ) (hK : 0 < K) (hn : 0 < n)
    (PX : ProbabilityMeasure (AteCube K)) (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ)
    (hm : Measurable mhat) (hg : ∀ d, Measurable (ghat d))
    (c ξ : ℝ) (hb : Assumptions.EstimatorMargin mhat ghat c)
    (hξ : Assumptions.AteOnlyQuantile ξ) (εm εg : ℝ≥0)
    (hs : Assumptions.Pin7 εm εg c)
    (C : Set {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) // IsAteNuisancePair mg.1 mg.2})
    (hbaseMember : (⟨(mhat,ghat),nuisance_pair_of_margin mhat ghat hm hg c hb⟩ :
      {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) // IsAteNuisancePair mg.1 mg.2}) ∈ C)
    (hfamilyMember : ∀ (r : ℕ) (hr : 0 < r)
      (B : Fin (2^(r-1)) × Bool → Set (AteCube K)) (hB : Definitions.IsPairedPartition B)
      (a : Fin (2^(r-1)) → Bool),
      (⟨Definitions.AteAlternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB a),
        (AteFeasibilityComponents.ate_alternatives_feasible PX mhat ghat hm hg c hb
          εm εg hs r hr B hB a).1⟩ :
        {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) // IsAteNuisancePair mg.1 mg.2}) ∈ C) :
    ENNReal.ofReal ((εm : ℝ) * (εg : ℝ)) ≤
      Definitions.AteMinimaxRisk K n hn PX hU ξ
        ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ C := by
  classical
  let δ : ℝ := (2 * ξ - 1) ^ 2 / 4
  have hgap : 0 < 2 * ξ - 1 := by linarith [hξ.1]
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδ2 : δ < 2 := by dsimp only [δ]; nlinarith [hξ.1, hξ.2]
  have hslack : 1 - ξ < (1 - Real.sqrt (δ * (1 - δ / 4))) / 2 :=
    testing_quantile_slack_strict ξ hξ
  obtain ⟨r, hr, hsize⟩ := AteCubeComponents.partition_size_exists n hn c δ hb.1 hδ0
  have hbase := nuisance_pair_of_margin mhat ghat hm hg c hb
  obtain ⟨B, hB, hpart⟩ := AteCubeComponents.selected_partition_exists K hK PX hU mhat hm
    hbase.2.2.1 r hr
  let A := Fin (2 ^ (r - 1)) → Bool
  let : MeasurableSpace (Option A) := ⊤
  let Ω := (AteCube K × Bool) × Bool
  let baseline : {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) // IsAteNuisancePair mg.1 mg.2} :=
    ⟨(mhat, ghat), hbase⟩
  have hbaseC : baseline ∈ C := hbaseMember
  let alt := fun a : A => Definitions.AteAlternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB a)
  have hvalid (a : A) := AteFeasibilityComponents.ate_alternatives_feasible PX mhat ghat hm hg c hb
    εm εg hs r hr B hB a
  let altC : A → C := fun a => ⟨⟨alt a, (hvalid a).1⟩, hfamilyMember r hr B hB a⟩
  let family : Option A → C := fun i => match i with
    | none => ⟨baseline, hbaseC⟩
    | some a => altC a
  let P : Kernel (Option A) (Fin n → Ω) :=
    ⟨fun i => Measure.pi (fun _ : Fin n => (ateBinaryLaw PX (family i).val.val.1
      (family i).val.val.2 (family i).val.property : Measure Ω)), measurable_of_countable _⟩
  have hP (i : Option A) : IsProbabilityMeasure (P i) := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin n =>
      (ateBinaryLaw PX (family i).val.val.1 (family i).val.val.2 (family i).val.property : Measure Ω)))
    infer_instance
  have hSome : Measurable (Option.some : A → Option A) := measurable_of_countable _
  let ρ : ProbabilityMeasure A := ⟨Definitions.AteMixingMeasure r hr, by
    unfold Definitions.AteMixingMeasure
    infer_instance⟩
  let prior : ProbabilityMeasure (Option A) := ρ.map hSome.aemeasurable
  let θ₀ : ℝ := Definitions.AteAlternativeTarget PX ghat
  let threshold : ℝ := (εm : ℝ) * (εg : ℝ)
  have hsep (a : A) : Definitions.AteAlternativeTarget PX (alt a).2 = θ₀ - 2 * threshold := by
    simpa only [alt, θ₀, threshold, mul_assoc] using
      AteSeparationComponents.ate_separation_actual PX mhat ghat hg c hb εm εg r hr B hB hpart a
  have hG : MeasurableSet {i : Option A | -θ₀ + 2 * threshold ≤
      -Definitions.AteAlternativeTarget PX (family i).val.val.2} := (Set.toFinite _).measurableSet
  have hmass : (prior : Measure (Option A)) {i | -θ₀ + 2 * threshold ≤
      -Definitions.AteAlternativeTarget PX (family i).val.val.2} = 1 := by
    rw [ProbabilityMeasure.map_apply' ρ hSome.aemeasurable hG]
    have hset : Option.some ⁻¹' {i : Option A | -θ₀ + 2 * threshold ≤
        -Definitions.AteAlternativeTarget PX (family i).val.val.2} = Set.univ := by
      apply Set.eq_univ_of_forall
      intro a
      change -θ₀ + 2 * threshold ≤ -Definitions.AteAlternativeTarget PX (alt a).2
      rw [hsep]
      linarith
    rw [hset, measure_univ]
  let μ : Measure Ω := ((PX : Measure (AteCube K)).prod (Measure.count : Measure Bool)).prod
    (Measure.count : Measure Bool)
  let P₀ : ProbabilityMeasure Ω := ateBinaryLaw PX mhat ghat hbase
  let Q : A → ProbabilityMeasure Ω := fun a => ateBinaryLaw PX (alt a).1 (alt a).2 (hvalid a).1
  let p₁ : Ω → ℝ := ateBinaryDensity mhat ghat
  let q₁ : A → Ω → ℝ := fun a => ateBinaryDensity (alt a).1 (alt a).2
  have hp : DensityRepresentative μ P₀ p₁ := binary_law_density PX mhat ghat hbase
  have hq (a : A) : DensityRepresentative μ (Q a) (q₁ a) :=
    binary_law_density PX (alt a).1 (alt a).2 (hvalid a).1
  have hjoint : Measurable (Function.uncurry q₁) :=
    alternatives_joint_measurable mhat ghat εm εg r hr B hB (fun a => (hvalid a).1)
  let μN : Measure (Fin n → Ω) := Measure.pi (fun _ : Fin n => μ)
  let PN : ProbabilityMeasure (Fin n → Ω) := ⟨Measure.pi (fun _ : Fin n => (P₀ : Measure Ω)), by infer_instance⟩
  let QN := fun a : A => Measure.pi (fun _ : Fin n => (Q a : Measure Ω))
  have hQN : Measurable QN := measurable_of_countable _
  let QM : ProbabilityMeasure (Fin n → Ω) := ⟨(ρ : Measure A).bind QN,
    isProbabilityMeasure_bind hQN.aemeasurable (Filter.Eventually.of_forall fun a => by
      dsimp only [QN]
      infer_instance)⟩
  let pN : (Fin n → Ω) → ℝ := fun x => ∏ i, p₁ (x i)
  let qN : (Fin n → Ω) → ℝ := fun x => ∫ a, ∏ i, q₁ a (x i) ∂(ρ : Measure A)
  have hpN : DensityRepresentative μN PN pN := iid_density μ P₀ p₁ hp n
  have hmix := finite_prior_iid_mixture_density ρ μ Q q₁ hq hjoint n
  have hqN : DensityRepresentative μN QM qN := ⟨hmix.1, hmix.2.1, hmix.2.2.symm⟩
  have hpos (x : Fin n → Ω) : 0 < pN x :=
    Finset.prod_pos fun i _ => (binary_density_positive mhat ghat c hb (x i)).2
  have hHdens := hellinger_eq_positive_reference_density μN PN QM pN qN hpN hqN hpos
  have hbind : (prior : Measure (Option A)).bind P = (QM : Measure (Fin n → Ω)) := by
    change Measure.join (Measure.map P (Measure.map Option.some (ρ : Measure A))) = _
    rw [Measure.map_map P.measurable hSome]
    rfl
  have hH : Causalean.Stat.Minimax.hellingerSqMeasure (P none) ((prior : Measure (Option A)).bind P) ≤ δ := by
    rw [hbind]
    change Causalean.Stat.Minimax.hellingerSqMeasure (PN : Measure (Fin n → Ω))
      (QM : Measure (Fin n → Ω)) ≤ δ
    rw [hHdens]
    exact HellingerBoundAte K n r hn hr PX hU mhat ghat hm hg c δ εm εg hb hs B hB hpart hsize
  apply AteTestingComponents.minimax_ge_of_point_null_kernel K n hn PX hU ξ threshold
    (-θ₀) δ ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ C family P hP (fun _ => rfl)
    (prior : Measure (Option A)) none
  · exact le_rfl
  · exact hG
  · exact hmass
  · exact hH
  · exact hδ2
  · exact hslack

/-- Use [the nonnegative error radii](hyp:εm,εg). Under [the original fit and confidence hypotheses](hyp:hK,hn,hU,hm,hg,hb,hξ,hs)
and [the eventual half-margin propensity-error cap](hyp:hhalf), [the SAME original
product testing family proves the product lower bound on the fixed c/2 overlap
subclass](goal). No larger-class lower bound is used. -/
lemma product_lower_bound_common_margin (K n : ℕ) (hK : 0 < K) (hn : 0 < n)
    (PX : ProbabilityMeasure (AteCube K)) (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ)
    (hm : Measurable mhat) (hg : ∀ d,Measurable (ghat d))
    (c ξ : ℝ) (hb : Assumptions.EstimatorMargin mhat ghat c)
    (hξ : Assumptions.AteOnlyQuantile ξ) (εm εg : ℝ≥0)
    (hs : Assumptions.Pin7 εm εg c) (hhalf : (εm : ℝ) ≤ c/2) :
    ENNReal.ofReal ((εm : ℝ)*(εg : ℝ)) ≤
      Definitions.AteMinimaxRisk K n hn PX hU ξ
        ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩
        (commonMarginClass PX mhat ghat εm εg (c/2)) := by
  apply product_lower_bound_of_class K n hK hn PX hU mhat ghat hm hg c ξ hb hξ εm εg hs
    (commonMarginClass PX mhat ghat εm εg (c/2))
  · refine ⟨?_,baseline_margin_half PX mhat ghat c hb⟩
    constructor
    · intro d
      simp [l2Error]
    · simp [l2Error]
  · intro r hr B hB signs
    have hv := AteFeasibilityComponents.ate_alternatives_feasible PX mhat ghat hm hg c hb
      εm εg hs r hr B hB signs
    refine ⟨hv.2,paired_margin_at PX mhat ghat c (c/2) hb (half_pos hb.1) εm εg ?_
      r hr B hB signs⟩
    linarith

/-- Use [the nonnegative error radii](hyp:εm,εg). Under [the source fit and confidence conditions](hyp:hn,hU,hm,hg,hb,hξ)
and [the original regression-radius cap](hyp:hε), [the existing generic two-point
proof gives the truncated parametric contribution inside the fixed c/2 overlap
subclass](goal). Its treated shifts leave the propensity unchanged. -/
lemma parametric_lower_bound_common_margin (K n : ℕ) (hn : 0 < n)
    (PX : ProbabilityMeasure (AteCube K)) (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ)
    (hm : Measurable mhat) (hg : ∀ d,Measurable (ghat d))
    (c ξ : ℝ) (hb : Assumptions.EstimatorMargin mhat ghat c)
    (hξ : Assumptions.AteOnlyQuantile ξ) (εm εg : ℝ≥0) (hε : (εg : ℝ) ≤ 1) :
    ENNReal.ofReal ((c*Real.sqrt ((2*ξ-1)^2/4)/8)*min (εg : ℝ) (1/Real.sqrt n)) ≤
      Definitions.AteMinimaxRisk K n hn PX hU ξ
        ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩
        (commonMarginClass PX mhat ghat εm εg (c/2)) := by
  have hbase := nuisance_pair_of_margin mhat ghat hm hg c hb
  apply AteLowerComponents.parametric_lower_bound_of_class K n hn PX hU mhat ghat hbase c ξ
    hb.1 hb.2.1 (fun x => (hb.2.2.1 x).1) (fun x => hb.2.2.2 true x) hξ εg hε
    (commonMarginClass PX mhat ghat εm εg (c/2))
  · refine ⟨?_,baseline_margin_half PX mhat ghat c hb⟩
    constructor
    · intro d
      simp [l2Error]
    · simp [l2Error]
  · intro a ha0 hac haε
    refine ⟨shift_valid mhat ghat hbase c a ha0 hac (fun x => (hb.2.2.2 true x).1),?_,
      baseline_margin_half PX mhat ghat c hb⟩
    exact shift_accuracy PX mhat ghat εm εg a ha0 haε

/-- Under [the original dimension, fits and confidence assumptions](hyp:hK,hUniform,hmhat,hghat,hbounded,hξ), [choose the fitted margin c and the same positive rate constant BEFORE every vanishing error sequence; the full rate holds even on the fixed c/2 overlap subclass](goal). All zero-error cases and eventual positive sample sizes are retained. -/
theorem AteOnlyCommonMargin (K : ℕ) (hK : 0 < K)
    (PX : ProbabilityMeasure (AteCube K))
    (hUniform : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ)
    (hmhat : Measurable mhat) (hghat : ∀ d, Measurable (ghat d)) (ξ : ℝ)
    (hbounded : Assumptions.EstimatorBounded mhat ghat)
    (hξ : Assumptions.AteOnlyQuantile ξ) :
    ∃ c : ℝ, Assumptions.EstimatorMargin mhat ghat c ∧
    ∃ C : ℝ, 0 < C ∧ ∀ εm εg : ℕ → ℝ≥0,
      Assumptions.AteRadiiVanish εm εg →
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ hn : 0 < n,
        ENNReal.ofReal (C * ((εm n : ℝ) * (εg n : ℝ) +
          min (εg n : ℝ) (1 / Real.sqrt n))) ≤
        Definitions.AteMinimaxRisk K n hn PX hUniform ξ
          ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩
          (commonMarginClass PX mhat ghat (εm n) (εg n) (c/2)) := by
  obtain ⟨c, hmargin⟩ := hbounded
  have hc0 : 0 < c := hmargin.1
  have hc : c < 1 / 2 := hmargin.2.1
  let δ : ℝ := (2 * ξ - 1) ^ 2 / 4
  have hgap : 0 < 2 * ξ - 1 := by linarith [hξ.1]
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδ2 : δ < 2 := by dsimp only [δ]; nlinarith [hξ.1, hξ.2]
  let κ := c * Real.sqrt δ / 4
  have hκ := AteParametricComponents.confidence_amplitude 1 (by decide) c δ hc0 hc hδ0 hδ2
    (0 : ℝ≥0) (by norm_num)
  have hκ0 : 0 < κ := hκ.1
  have hκ1 : κ ≤ 1 := hκ.2.1
  refine ⟨c,hmargin,κ / 4,by positivity,?_⟩
  intro εm εg hvanish
  have hmev : ∀ᶠ n : ℕ in atTop, (εm n : ℝ) ≤ c / 2 :=
    ((tendsto_order.1 hvanish.1).2 (c / 2) (by positivity)).mono fun n hn => hn.le
  have hgev : ∀ᶠ n : ℕ in atTop, (εg n : ℝ) ≤ c / 2 :=
    ((tendsto_order.1 hvanish.2).2 (c / 2) (by positivity)).mono fun n hn => hn.le
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hmev.and hgev)
  refine ⟨n₀, ?_⟩
  intro n hn₀n hn
  have hsmall := hn₀ n hn₀n
  have hs : Assumptions.Pin7 (εm n) (εg n) c := ⟨by linarith [hsmall.1], by linarith [hsmall.2]⟩
  have hεg : (εg n : ℝ) ≤ 1 := by linarith [hsmall.2]
  let R := Definitions.AteMinimaxRisk K n hn PX hUniform ξ
    ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ (commonMarginClass PX mhat ghat (εm n) (εg n) (c/2))
  let A : ℝ := (εm n : ℝ) * (εg n : ℝ)
  let B : ℝ := min (εg n : ℝ) (1 / Real.sqrt n)
  have hA : ENNReal.ofReal A ≤ R :=
    product_lower_bound_common_margin K n hK hn PX hUniform mhat ghat hmhat hghat c ξ hmargin hξ
      (εm n) (εg n) hs hsmall.1
  have hBraw := parametric_lower_bound_common_margin K n hn PX hUniform mhat ghat hmhat hghat c ξ
    hmargin hξ (εm n) (εg n) hεg
  have hcoef : κ / 2 = c * Real.sqrt ((2 * ξ - 1) ^ 2 / 4) / 8 := by
    dsimp only [κ, δ]
    ring
  have hB : ENNReal.ofReal (κ / 2 * B) ≤ R := by
    rw [hcoef]
    exact hBraw
  exact AteLowerComponents.combine_rate_components R A B κ
    (mul_nonneg (εm n).2 (εg n).2) (le_min (εg n).2 (by positivity)) hκ0.le hκ1 hA hB


/-- Under [the unchanged source assumptions](hyp:hK,hU,hm,hg,hbounded,hξ),
[the full original rate holds on the approved uniform-overlap class](goal),
by a lower bound proved first on its actual common-margin witness subclass. -/
theorem AteOnlyOverlapMarked (K : ℕ) (hK : 0 < K)
    (PX : ProbabilityMeasure (AteCube K)) (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ)
    (hm : Measurable mhat) (hg : ∀ d,Measurable (ghat d)) (ξ : ℝ)
    (hbounded : Assumptions.EstimatorBounded mhat ghat) (hξ : Assumptions.AteOnlyQuantile ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ εm εg : ℕ → ℝ≥0,
      Assumptions.AteRadiiVanish εm εg → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ hn : 0 < n,
        ENNReal.ofReal (C*((εm n : ℝ)*(εg n : ℝ)+min (εg n : ℝ) (1/Real.sqrt n))) ≤
          Definitions.AteMinimaxRisk K n hn PX hU ξ
            ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩
            (overlapUncertaintyClass PX mhat ghat (εm n) (εg n)) := by
  obtain ⟨c,hc,C,hC,hRate⟩ := AteOnlyCommonMargin K hK PX hU mhat ghat hm hg ξ hbounded hξ
  refine ⟨C,hC,?_⟩
  intro εm εg hvanish
  obtain ⟨n₀,hn₀⟩ := hRate εm εg hvanish
  refine ⟨n₀,?_⟩
  intro n hn₀n hn
  exact (hn₀ n hn₀n hn).trans
    (minimax_mono K n hn PX hU ξ ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ _ _
      (commonMarginClass_subset PX mhat ghat (εm n) (εg n) (c/2)))

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- intrinsic_target_on_overlap_class in AlignmentV2NaturalOverviewComponents; retain
-- the existing proof/interface under the explicit old-proof preservation instruction,
-- without asserting current reachability.
/-- Use [the uniform covariate identity](hyp:hU) and [the two nonnegative error radii](hyp:εm,εg). Given [a valid candidate](hyp:mg) and [its membership in the approved class](hyp:hmg),
[the target computed from its observed law equals the marked regression contrast
on the ENTIRE new class](goal), not only on the constructed hard family. -/
lemma intrinsic_target_on_overlap_class (K : ℕ) (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ) (εm εg : ℝ≥0)
    (mg : {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) // IsAteNuisancePair mg.1 mg.2})
    (hmg : mg ∈ overlapUncertaintyClass PX mhat ghat εm εg) :
    TargetDomainSourceRepairs.intrinsicAteAlternativeTarget K PX hU
      (TargetDomainSourceRepairs.uniformAteCandidate K PX mg.val.1 mg.val.2 mg.property
        (strict_of_overlap PX mg.val.1 hmg.2)) =
      Definitions.AteAlternativeTarget PX mg.val.2 :=
  TargetDomainSourceRepairs.intrinsicAteAlternativeTarget_candidate_value K PX hU
    mg.val.1 mg.val.2 mg.property (strict_of_overlap PX mg.val.1 hmg.2)

/-- Given [two valid uniform-overlap pairs](hyp:ha,hb,hma,hmb) with
[exactly the same observed law](hyp:hLaw), [their target values are identical](goal).
This supplies actual observed-law identification on the full approved class. -/
lemma target_identified_by_observed_law {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (ma mb : X → ℝ) (ga gb : Bool → X → ℝ)
    (ha : IsAteNuisancePair ma ga) (hb : IsAteNuisancePair mb gb)
    (hma : HasUniformOverlap PX ma) (hmb : HasUniformOverlap PX mb)
    (hLaw : ateBinaryLaw PX ma ga ha = ateBinaryLaw PX mb gb hb) :
    Definitions.AteAlternativeTarget PX ga = Definitions.AteAlternativeTarget PX gb := by
  rw [← TargetDomainSourceRepairs.actual_binary_candidate_target PX ma ga ha
    (strict_of_overlap PX ma hma),
    ← TargetDomainSourceRepairs.actual_binary_candidate_target PX mb gb hb
      (strict_of_overlap PX mb hmb),hLaw]

/-- For [the dimension and positive sample count](hyp:K,n,_hn),
[the fixed uniform covariate law and reference identity](hyp:PX,hU),
[the quantile level and its interior range](hyp:ξ,_hξ),
[ANY class of valid Bernoulli nuisance pairs](hyp:C), and
[uniform overlap for every candidate in that class](hyp:hCoverlap),
[the minimax risk uses every measurable full-sample estimator, its original
candidate sampling law, and the ATE intrinsic to that observed law](goal).
The class is arbitrary subject to the approved overlap domain. -/
-- @node: def:ate-minimax-risk
-- @realizes \mathfrak M(generic full-sample intrinsic ATE quantile risk)
noncomputable def IntrinsicAteMinimaxRisk (K n : ℕ) (_hn : 0 < n)
    (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (ξ : ℝ) (_hξ : 0 < ξ ∧ ξ < 1)
    (C : Set {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) // IsAteNuisancePair mg.1 mg.2})
    (hCoverlap : ∀ mg ∈ C, HasUniformOverlap PX mg.val.1) : ℝ≥0∞ :=
  ⨅ estimator : {f : (Fin n → ((AteCube K × Bool) × Bool)) → ℝ // Measurable f},
    ⨆ mg : C, ENNReal.ofReal (absoluteErrorQuantile
      (Measure.pi (fun _ : Fin n =>
        (ateBinaryLaw PX mg.val.val.1 mg.val.val.2 mg.val.property :
          Measure ((AteCube K × Bool) × Bool))))
      estimator.val
      (TargetDomainSourceRepairs.intrinsicAteAlternativeTarget K PX hU
        (TargetDomainSourceRepairs.uniformAteCandidate K PX mg.val.val.1 mg.val.val.2
          mg.val.property (strict_of_overlap PX mg.val.val.1 (hCoverlap mg.val mg.property)))) ξ)

/-- Given [a positive sample count](hyp:hn), [the uniform covariate identity](hyp:hU),
[an interior quantile level](hyp:hξ), and [overlap of every candidate of C](hyp:hCoverlap),
[the intrinsic risk equals the old numerical risk on the SAME arbitrary class](goal).
No class comparison or restriction to a particular radius family is made. -/
lemma intrinsic_risk_eq_marked (K n : ℕ) (hn : 0 < n)
    (PX : ProbabilityMeasure (AteCube K)) (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1)
    (C : Set {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) // IsAteNuisancePair mg.1 mg.2})
    (hCoverlap : ∀ mg ∈ C, HasUniformOverlap PX mg.val.1) :
    IntrinsicAteMinimaxRisk K n hn PX hU ξ hξ C hCoverlap =
      Definitions.AteMinimaxRisk K n hn PX hU ξ hξ C := by
  unfold IntrinsicAteMinimaxRisk Definitions.AteMinimaxRisk
  apply iInf_congr
  intro estimator
  apply iSup_congr
  intro mg
  rw [TargetDomainSourceRepairs.intrinsicAteAlternativeTarget_candidate_value]

/-- For [the original sampling and fit inputs](hyp:K,n,_hn,PX,hU,ξ,_hξ,mhat,ghat,εm,εg),
[instantiate the generic intrinsic risk on exactly the approved overlap nuisance
uncertainty class](goal), retaining the same candidate laws and all estimators. -/
noncomputable def OverlapAteMinimaxRisk (K n : ℕ) (_hn : 0 < n)
    (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (ξ : ℝ) (_hξ : 0 < ξ ∧ ξ < 1)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ) (εm εg : ℝ≥0) : ℝ≥0∞ :=
  IntrinsicAteMinimaxRisk K n _hn PX hU ξ _hξ
    (overlapUncertaintyClass PX mhat ghat εm εg) (fun _mg hmg => hmg.2)

/-- Use [a positive sample count](hyp:hn), [the uniform covariate identity](hyp:hU), and [an interior quantile level](hyp:hξ). [The intrinsic observed-law risk equals the old numerical risk evaluated
on exactly the new overlap class](goal), since [every candidate has overlap](hyp:εm,εg).
This is target equality, not a comparison with the old larger class. -/
lemma overlap_risk_eq_marked (K n : ℕ) (hn : 0 < n)
    (PX : ProbabilityMeasure (AteCube K)) (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ) (εm εg : ℝ≥0) :
    OverlapAteMinimaxRisk K n hn PX hU ξ hξ mhat ghat εm εg =
      Definitions.AteMinimaxRisk K n hn PX hU ξ hξ (overlapUncertaintyClass PX mhat ghat εm εg) := by
  exact intrinsic_risk_eq_marked K n hn PX hU ξ hξ
    (overlapUncertaintyClass PX mhat ghat εm εg) (fun _mg hmg => hmg.2)


/-- Under [the unchanged dimension, fit and confidence assumptions](hyp:hK,hU,hm,hg,hbounded,hξ),
[one positive constant before all vanishing radius sequences gives the full
original rate for the actual identified ATE over the approved overlap class](goal).
The original product and truncated parametric terms are both retained. -/
-- @node: thm:ate-only
theorem AteOnlyOverlap (K : ℕ) (hK : 0 < K)
    (PX : ProbabilityMeasure (AteCube K)) (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ)
    (hm : Measurable mhat) (hg : ∀ d,Measurable (ghat d)) (ξ : ℝ)
    (hbounded : Assumptions.EstimatorBounded mhat ghat) (hξ : Assumptions.AteOnlyQuantile ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ εm εg : ℕ → ℝ≥0,
      Assumptions.AteRadiiVanish εm εg → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ hn : 0 < n,
        ENNReal.ofReal (C*((εm n : ℝ)*(εg n : ℝ)+min (εg n : ℝ) (1/Real.sqrt n))) ≤
          OverlapAteMinimaxRisk K n hn PX hU ξ
            ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ mhat ghat (εm n) (εg n) := by
  obtain ⟨C,hC,hRate⟩ := AteOnlyOverlapMarked K hK PX hU mhat ghat hm hg ξ hbounded hξ
  refine ⟨C,hC,?_⟩
  intro εm εg hvanish
  obtain ⟨n₀,hn₀⟩ := hRate εm εg hvanish
  refine ⟨n₀,?_⟩
  intro n hn₀n hn
  rw [overlap_risk_eq_marked]
  exact hn₀ n hn₀n hn

/-- Use [the nonnegative error radii](hyp:εm,εg). Given [the original closed feasibility conditions](hyp:hmg,hgg,hb,hs,hr,hB),
[all old validity/error conclusions hold, and strict propensity radius additionally
places the same pair in the approved overlap class](goal). -/
-- @node: lem:inside-uncertainty-set
lemma paired_closed_bounds_and_overlap_if_strict {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (mhat : X → ℝ) (ghat : Bool → X → ℝ)
    (hmg : Measurable mhat) (hgg : ∀ d,Measurable (ghat d))
    (c : ℝ) (hb : Assumptions.EstimatorMargin mhat ghat c)
    (εm εg : ℝ≥0) (hs : Assumptions.AteAlternativeRadiiSmall εm εg c)
    (r : ℕ) (hr : 0 < r) (B : Fin (2^(r-1)) × Bool → Set X)
    (hB : Definitions.IsPairedPartition B) (signs : Fin (2^(r-1)) → Bool) :
    let mg := Definitions.AteAlternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB signs)
    IsAteNuisancePair mg.1 mg.2 ∧
    Assumptions.AteNuisanceEstimationError PX mg.1 mhat mg.2 ghat εm εg ∧
    ((εm : ℝ) < c → HasUniformOverlap PX mg.1) := by
  have hv := AteFeasibilityComponents.ate_alternatives_feasible PX mhat ghat hmg hgg c hb
    εm εg hs r hr B hB signs
  exact ⟨hv.1,hv.2,fun hstrict => paired_overlap_of_strict PX mhat ghat c hb εm εg hstrict
    r hr B hB signs⟩

/-- Given [the original paired-construction data](hyp:K,PX,hU,mhat,ghat,hmg,hgg,c,hb,εm,εg,hs,r,hr,B,hB,signs)
and [the propensity radius strictly below the fitted margin](hyp:hstrict),
[the source alternative target is the ATE intrinsic to its observed law](goal).
The old closed-domain algebra remains unchanged as support. -/
noncomputable def pairedIntrinsicSourceTarget (K : ℕ)
    (PX : ProbabilityMeasure (AteCube K)) (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ)
    (hmg : Measurable mhat) (hgg : ∀ d,Measurable (ghat d))
    (c : ℝ) (hb : Assumptions.EstimatorMargin mhat ghat c)
    (εm εg : ℝ≥0) (hs : Assumptions.AteAlternativeRadiiSmall εm εg c)
    (hstrict : (εm : ℝ) < c)
    (r : ℕ) (hr : 0 < r) (B : Fin (2^(r-1)) × Bool → Set (AteCube K))
    (hB : Definitions.IsPairedPartition B) (signs : Fin (2^(r-1)) → Bool) : ℝ :=
  let mg := Definitions.AteAlternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB signs)
  let hv := (AteFeasibilityComponents.ate_alternatives_feasible PX mhat ghat hmg hgg c hb
    εm εg hs r hr B hB signs).1
  TargetDomainSourceRepairs.intrinsicAteAlternativeTarget K PX hU
    (TargetDomainSourceRepairs.uniformAteCandidate K PX mg.1 mg.2 hv
      (strict_of_overlap PX mg.1 (paired_overlap_of_strict PX mhat ghat c hb εm εg hstrict
        r hr B hB signs)))

/-- Use [the nonnegative error radii](hyp:εm,εg). Given [the original valid construction](hyp:hU,hmg,hgg,hb,hs,hr,hB)
and [strict propensity radius](hyp:hstrict), [the actual observed-law source
target equals the old marked value on this admitted family](goal). -/
lemma pairedIntrinsicSourceTarget_eq_marked (K : ℕ)
    (PX : ProbabilityMeasure (AteCube K)) (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ)
    (hmg : Measurable mhat) (hgg : ∀ d,Measurable (ghat d))
    (c : ℝ) (hb : Assumptions.EstimatorMargin mhat ghat c)
    (εm εg : ℝ≥0) (hs : Assumptions.AteAlternativeRadiiSmall εm εg c)
    (hstrict : (εm : ℝ) < c)
    (r : ℕ) (hr : 0 < r) (B : Fin (2^(r-1)) × Bool → Set (AteCube K))
    (hB : Definitions.IsPairedPartition B) (signs : Fin (2^(r-1)) → Bool) :
    pairedIntrinsicSourceTarget K PX hU mhat ghat hmg hgg c hb εm εg hs hstrict r hr B hB signs =
      MarkedAteAlternativeSourceReview.pairedAlternativeSourceTarget K PX hU mhat ghat hmg hgg
        c hb εm εg hs r hr B hB signs := by
  exact TargetDomainSourceRepairs.intrinsicAteAlternativeTarget_candidate_value K PX hU _ _ _ _

/-- Use [the nonnegative error radii](hyp:εm,εg). Given [the unchanged valid paired construction and balances](hyp:hU,hmg,hgg,hb,hs,hr,hB,hpartition)
and [strict propensity radius](hyp:hstrict), [the identified ATE separation is
exactly the original anchor minus two times the product of radii](goal). -/
lemma pairedIntrinsicSeparation (K : ℕ)
    (PX : ProbabilityMeasure (AteCube K)) (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ)
    (hmg : Measurable mhat) (hgg : ∀ d,Measurable (ghat d))
    (c : ℝ) (hb : Assumptions.EstimatorMargin mhat ghat c)
    (εm εg : ℝ≥0) (hs : Assumptions.AteAlternativeRadiiSmall εm εg c)
    (hstrict : (εm : ℝ) < c)
    (r : ℕ) (hr : 0 < r) (B : Fin (2^(r-1)) × Bool → Set (AteCube K))
    (hB : Definitions.IsPairedPartition B)
    (hpartition : Assumptions.AteSelectedPartition (PX : Measure (AteCube K)) mhat r B)
    (signs : Fin (2^(r-1)) → Bool) :
    pairedIntrinsicSourceTarget K PX hU mhat ghat hmg hgg c hb εm εg hs hstrict r hr B hB signs =
      Definitions.AteAlternativeTarget PX ghat - 2*(εm : ℝ)*(εg : ℝ) := by
  rw [pairedIntrinsicSourceTarget_eq_marked]
  exact AteSeparationComponents.ate_separation_actual PX mhat ghat hgg c hb εm εg
    r hr B hB hpartition signs



-- @node: def:ate-alternative-target
-- @realizes \theta^{\ate}(identified ATE of the actual overlap-admissible paired law)
-- @realizes \theta(identified paired-alternative parameter)
/-- For [a cube dimension](hyp:K), [a covariate law](hyp:PX) with [the uniform-cube reference identity](hyp:hU), [fitted propensity and outcome functions](hyp:mhat,ghat), [error radii](hyp:εm,εg), [a positive partition exponent](hyp:r,hr), [paired cells](hyp:B) with [their partition certificate](hyp:hB), and [cell signs](hyp:signs), assume [the constructed Bernoulli nuisance pair is valid](hyp:hValid) and [its propensity has uniform overlap](hyp:hOverlap). [The intrinsic target](goal) is the ATE of that actual paired observed-data law. -/
noncomputable def pairedIntrinsicTargetOfOverlap (K : ℕ)
    (PX : ProbabilityMeasure (AteCube K)) (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ)
    (εm εg : ℝ≥0)
    (r : ℕ) (hr : 0 < r) (B : Fin (2^(r-1)) × Bool → Set (AteCube K))
    (hB : Definitions.IsPairedPartition B) (signs : Fin (2^(r-1)) → Bool)
    (hValid : IsAteNuisancePair
      (Definitions.AteAlternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB signs)).1
      (Definitions.AteAlternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB signs)).2)
    (hOverlap : HasUniformOverlap PX (Definitions.AteAlternatives mhat ghat εm εg
      (Definitions.AtePairedBump r hr B hB signs)).1) : ℝ :=
  let mg := Definitions.AteAlternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB signs)
  TargetDomainSourceRepairs.intrinsicAteAlternativeTarget K PX hU
    (TargetDomainSourceRepairs.uniformAteCandidate K PX mg.1 mg.2 hValid
      (strict_of_overlap PX mg.1 hOverlap))

/-- Under [the uniform covariate-law identity](hyp:hU), [the two nuisance-error radii](hyp:εm,εg), [a positive partition exponent](hyp:hr), [a paired measurable partition](hyp:hB), [validity of the constructed Bernoulli nuisance pair](hyp:hValid), and [uniform propensity overlap](hyp:hOverlap), [the intrinsic ATE of the constructed law equals its integrated treated-minus-control outcome contrast](goal). -/
lemma pairedIntrinsicTargetOfOverlap_eq_marked (K : ℕ)
    (PX : ProbabilityMeasure (AteCube K)) (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ)
    (εm εg : ℝ≥0)
    (r : ℕ) (hr : 0 < r) (B : Fin (2^(r-1)) × Bool → Set (AteCube K))
    (hB : Definitions.IsPairedPartition B) (signs : Fin (2^(r-1)) → Bool)
    (hValid : IsAteNuisancePair
      (Definitions.AteAlternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB signs)).1
      (Definitions.AteAlternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB signs)).2)
    (hOverlap : HasUniformOverlap PX (Definitions.AteAlternatives mhat ghat εm εg
      (Definitions.AtePairedBump r hr B hB signs)).1) :
    pairedIntrinsicTargetOfOverlap K PX hU mhat ghat εm εg r hr B hB signs hValid hOverlap =
      Definitions.AteAlternativeTarget PX
        (Definitions.AteAlternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB signs)).2 := by
  exact TargetDomainSourceRepairs.intrinsicAteAlternativeTarget_candidate_value K PX hU _ _ _ _


-- @node: lem:ate-separation
/-- Under [the uniform covariate-law identity](hyp:hU), [measurable fitted outcome functions](hyp:hgg), [the fitted-function margin bounds](hyp:hb), [both nuisance-error radii](hyp:εm,εg), [a positive partition exponent](hyp:hr), [a paired measurable partition](hyp:hB) satisfying [the selected balancing identities](hyp:hpartition), [validity of the constructed Bernoulli pair](hyp:hValid), and [uniform propensity overlap](hyp:hOverlap), [the constructed intrinsic ATE equals the fitted arm contrast minus twice the product of the two radii](goal). -/
lemma pairedIntrinsicSeparationOfOverlap (K : ℕ)
    (PX : ProbabilityMeasure (AteCube K)) (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ)
    (hgg : ∀ d,Measurable (ghat d))
    (c : ℝ) (hb : Assumptions.EstimatorMargin mhat ghat c)
    (εm εg : ℝ≥0)
    (r : ℕ) (hr : 0 < r) (B : Fin (2^(r-1)) × Bool → Set (AteCube K))
    (hB : Definitions.IsPairedPartition B)
    (hpartition : Assumptions.AteSelectedPartition (PX : Measure (AteCube K)) mhat r B)
    (signs : Fin (2^(r-1)) → Bool)
    (hValid : IsAteNuisancePair
      (Definitions.AteAlternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB signs)).1
      (Definitions.AteAlternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB signs)).2)
    (hOverlap : HasUniformOverlap PX (Definitions.AteAlternatives mhat ghat εm εg
      (Definitions.AtePairedBump r hr B hB signs)).1) :
    pairedIntrinsicTargetOfOverlap K PX hU mhat ghat εm εg r hr B hB signs hValid hOverlap =
      Definitions.AteAlternativeTarget PX ghat - 2*(εm : ℝ)*(εg : ℝ) := by
  rw [pairedIntrinsicTargetOfOverlap_eq_marked]
  exact AteSeparationComponents.ate_separation_actual PX mhat ghat hgg c hb εm εg
    r hr B hB hpartition signs

end Papers.GeneralFunctional.OverlapLowerClassRepair

end ApprovedOverlapLowerClassScope


section ApprovedOverlapClassStructure

open MeasureTheory
open scoped NNReal
namespace Papers.GeneralFunctional.OverlapLowerClassRepair

/-- For [the cube dimension](hyp:K), [the covariate probability law](hyp:PX),
[its uniform reference identity](hyp:_hUniform), [the fitted propensity and arm means](hyp:mhat,ghat),
[the two nuisance radii](hyp:εm,εg), and [an admissible probability-range candidate
with uniform almost-sure overlap](hyp:candidate), [the class membership structure
has exactly the source nuisance-accuracy field](goal).
The index carries the remaining source domain restrictions. -/
-- @node: def:ate-local-set
-- @realizes \gM_1(overlap-admissible uniform-cube nuisance class)
structure AteOverlapLocalSet (K : ℕ) (PX : ProbabilityMeasure (AteCube K))
    (_hUniform : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ)
    (εm εg : ℝ≥0)
    (candidate : {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) //
      IsAteNuisancePair mg.1 mg.2 ∧ HasUniformOverlap PX mg.1}) : Prop where
  accuracy : Assumptions.AteNuisanceEstimationError PX
    candidate.val.1 mhat candidate.val.2 ghat εm εg

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- ateOverlapLocalSet_iff in AlignmentV2NaturalOverviewComponents; retain the existing
-- proof/interface under the explicit old-proof preservation instruction, without
-- asserting current reachability.
/-- Given [the cube and uniform covariate law](hyp:K,PX,hU), [the fits](hyp:mhat,ghat),
[the radii](hyp:εm,εg), and [the probability-range overlapping candidate](hyp:candidate),
[the structure is equivalent to membership in the exact verified overlap set](goal). -/
lemma ateOverlapLocalSet_iff (K : ℕ) (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ) (εm εg : ℝ≥0)
    (candidate : {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) //
      IsAteNuisancePair mg.1 mg.2 ∧ HasUniformOverlap PX mg.1}) :
    AteOverlapLocalSet K PX hU mhat ghat εm εg candidate ↔
      (⟨candidate.val,candidate.property.1⟩ :
        {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) // IsAteNuisancePair mg.1 mg.2}) ∈
        overlapUncertaintyClass PX mhat ghat εm εg := by
  constructor
  · intro h
    exact ⟨h.accuracy,candidate.property.2⟩
  · intro h
    exact ⟨h.1⟩

/-- Given [the cube and uniform law](hyp:K,PX,hU), [the fits](hyp:mhat,ghat),
[the radii](hyp:εm,εg), and [a valid Bernoulli pair](hyp:mg), [admitting an overlap
index and the structure is exactly membership in the verified class](goal). -/
lemma exists_ateOverlapLocalSet_iff (K : ℕ) (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ) (εm εg : ℝ≥0)
    (mg : {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) // IsAteNuisancePair mg.1 mg.2}) :
    (∃ hOverlap : HasUniformOverlap PX mg.val.1,
      AteOverlapLocalSet K PX hU mhat ghat εm εg ⟨mg.val,⟨mg.property,hOverlap⟩⟩) ↔
      mg ∈ overlapUncertaintyClass PX mhat ghat εm εg := by
  constructor
  · rintro ⟨hOverlap,h⟩
    exact ⟨h.accuracy,hOverlap⟩
  · intro h
    exact ⟨h.2,⟨h.1⟩⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- overlap_class_eq_structure_membership in AlignmentV2NaturalOverviewComponents;
-- retain the existing proof/interface under the explicit old-proof preservation
-- instruction, without asserting current reachability.
/-- Given [the cube and uniform law](hyp:K,PX,hU), [the fits](hyp:mhat,ghat),
[the radii](hyp:εm,εg), [the structure-defined set equals the same overlap set
used by the proved minimax rate](goal). -/
lemma overlap_class_eq_structure_membership (K : ℕ) (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ) (εm εg : ℝ≥0) :
    {mg : {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) // IsAteNuisancePair mg.1 mg.2} |
      ∃ hOverlap : HasUniformOverlap PX mg.val.1,
        AteOverlapLocalSet K PX hU mhat ghat εm εg ⟨mg.val,⟨mg.property,hOverlap⟩⟩} =
      overlapUncertaintyClass PX mhat ghat εm εg := by
  ext mg
  exact exists_ateOverlapLocalSet_iff K PX hU mhat ghat εm εg mg

end Papers.GeneralFunctional.OverlapLowerClassRepair






end ApprovedOverlapClassStructure

section AcceptedOverlapReadings

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace Papers.GeneralFunctional.OverlapAcceptedReadings
open OverlapLowerClassRepair

-- @env: S7
variable (K : ℕ) (PX : ProbabilityMeasure (AteCube K))
  (hU : (PX : Measure (AteCube K)) = ateCubeReference K)


-- @node: ass:pin-92
/-- For [a cube dimension](hyp:K), [a covariate law](hyp:PX), and [a partition reference measure](hyp:μ), [the reference condition](goal) requires that the partition reference equal the covariate law and that this law equal the uniform cube reference. -/
def SourcePin92CovariateReference (μ : Measure (AteCube K)) : Prop :=
  μ = (PX : Measure (AteCube K)) ∧ -- @realizes \mu(covariate partition reference equals P_X)
    (PX : Measure (AteCube K)) = ateCubeReference K -- @realizes P_X(uniform cube law)

/-- For [the uniform cube covariate setup](hyp:K,PX,hU) and
[the fits and radii](hyp:mhat,ghat,εm,εg), [structure membership means
exactly population nuisance accuracy and candidate-specific uniform overlap](goal).
The candidate index retains measurable Bernoulli probabilities in the closed unit interval. -/
-- @node: ass:pin-owner-13
def SourcePinOwner13
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ) (εm εg : ℝ≥0) : Prop :=
  ∀ mg : {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) // IsAteNuisancePair mg.1 mg.2},
    (∃ hOverlap : HasUniformOverlap PX mg.val.1,
      AteOverlapLocalSet K PX hU mhat ghat εm εg ⟨mg.val,⟨mg.property,hOverlap⟩⟩) ↔
      Assumptions.AteNuisanceEstimationError PX mg.val.1 mhat mg.val.2 ghat εm εg ∧
        ∃ κ : ℝ, 0 < κ ∧ ∀ᵐ x ∂(PX : Measure (AteCube K)),
          κ ≤ mg.val.1 x ∧ mg.val.1 x ≤ 1 - κ

/-- For [the uniform covariate setup](hyp:K,PX,_hUniform),
[every member of the actual overlap uncertainty class](hyp:mhat,ghat,εm,εg)
has [a positive margin constant in the covariate](goal); the witness may vary
between candidates and no class-wide common margin is required. -/
-- @node: ass:pin-110
def SourcePin110
    (_hUniform : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ) (εm εg : ℝ≥0) : Prop :=
  ∀ mg ∈ overlapUncertaintyClass PX mhat ghat εm εg,
    ∃ κ : ℝ, 0 < κ ∧ ∀ᵐ x ∂(PX : Measure (AteCube K)),
      κ ≤ mg.val.1 x ∧ mg.val.1 x ≤ 1 - κ

/-- For [the uniform cube setup](hyp:K,PX,hU), [positive sample count](hyp:n,hn),
[interior quantile level](hyp:ξ,hξ), and [an arbitrary valid candidate class](hyp:C)
with [overlap](hyp:hCoverlap),
[the generic intrinsic risk uses all measurable full-sample estimators and each
candidate's IID absolute-error quantile at its integrated arm contrast](goal).
The contrast is the identified ATE under the standing causal interpretation. -/
-- @node: ass:pin-112
def SourcePin112 (n : ℕ) (hn : 0 < n) (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1)
    (C : Set {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) // IsAteNuisancePair mg.1 mg.2})
    (hCoverlap : ∀ mg ∈ C, HasUniformOverlap PX mg.val.1) : Prop :=
  IntrinsicAteMinimaxRisk K n hn PX hU ξ hξ C hCoverlap =
    ⨅ estimator : {f : (Fin n → ((AteCube K × Bool) × Bool)) → ℝ // Measurable f},
      ⨆ mg : C, ENNReal.ofReal (absoluteErrorQuantile
        (Measure.pi (fun _ : Fin n =>
          (ateBinaryLaw PX mg.val.val.1 mg.val.val.2 mg.val.property :
            Measure ((AteCube K × Bool) × Bool))))
        estimator.val (∫ x, mg.val.val.2 true x - mg.val.val.2 false x
          ∂(PX : Measure (AteCube K))) ξ)

/-- For [the uniform cube setup](hyp:K,PX,hU), [positive sample count](hyp:n,hn),
[interior quantile level](hyp:ξ,hξ), and [the same arbitrary overlap class](hyp:C,hCoverlap),
[each observed-law
ATE is the integrated arm contrast, and the risk has the full IID estimator and
quantile interpretation](goal), without a fitted-radius specialization. -/
-- @node: ass:pin-owner-14
def SourcePinOwner14 (n : ℕ) (hn : 0 < n) (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1)
    (C : Set {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) // IsAteNuisancePair mg.1 mg.2})
    (hCoverlap : ∀ mg ∈ C, HasUniformOverlap PX mg.val.1) : Prop :=
  (∀ mg : C,
    TargetDomainSourceRepairs.intrinsicAteAlternativeTarget K PX hU
      (TargetDomainSourceRepairs.uniformAteCandidate K PX mg.val.val.1 mg.val.val.2
        mg.val.property (strict_of_overlap PX mg.val.val.1 (hCoverlap mg.val mg.property))) =
      ∫ x, mg.val.val.2 true x - mg.val.val.2 false x ∂(PX : Measure (AteCube K))) ∧
    SourcePin112 K PX hU n hn ξ hξ C hCoverlap

section PairedAlternatives

-- @env: S7
variable (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ)
  (hmg : Measurable mhat) (hgg : ∀ d, Measurable (ghat d))
  (c : ℝ) (hb : Assumptions.EstimatorMargin mhat ghat c)
  (εm εg : ℝ≥0) (hs : Assumptions.AteAlternativeRadiiSmall εm εg c)
  (r : ℕ) (hr : 0 < r) (B : Fin (2 ^ (r - 1)) × Bool → Set (AteCube K))
  (hB : Definitions.IsPairedPartition B) (signs : Fin (2 ^ (r - 1)) → Bool)


-- @node: ass:pin-111
/-- Given [validity of the paired Bernoulli nuisance functions](hyp:hValid) and [uniform overlap of their propensity](hyp:hOverlap), [the target identity](goal) equates the intrinsic ATE of the paired alternative law with its integrated treated-minus-control outcome contrast. -/
def SourcePin111
    (hValid : IsAteNuisancePair
      (Definitions.AteAlternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB signs)).1
      (Definitions.AteAlternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB signs)).2)
    (hOverlap : HasUniformOverlap PX (Definitions.AteAlternatives mhat ghat εm εg
      (Definitions.AtePairedBump r hr B hB signs)).1) : Prop :=
  pairedIntrinsicTargetOfOverlap K PX hU mhat ghat εm εg
    r hr B hB signs hValid hOverlap =
      let mg := Definitions.AteAlternatives mhat ghat εm εg
        (Definitions.AtePairedBump r hr B hB signs)
      ∫ x, mg.2 true x - mg.2 false x ∂(PX : Measure (AteCube K))

/-- For [a positive fitted margin](hyp:c), [vanishing radius sequences eventually
have propensity radius below that margin](goal). This names the source domain
condition used to obtain overlap, without asserting any risk or separation bound. -/
def EventuallyStrictRadius (c : ℝ) : Prop :=
  ∀ εm εg : ℕ → ℝ≥0, Assumptions.AteRadiiVanish εm εg →
    ∀ᶠ n in atTop, (εm n : ℝ) < c

/-- For [the uniform cube setup](hyp:K,PX,hU),
[measurable bounded fits](hyp:mhat,ghat,hmg,hgg,c,hb),
[closed error caps](hyp:εm,εg,hs), and [the same paired family](hyp:r,hr,B,hB,signs),
[the target has its identified meaning, strict propensity radius suffices for
overlap, and vanishing sequences eventually meet that sufficient condition](goal).
Actual overlap, rather than the sufficient strict cap, is the target's domain. -/
-- @node: ass:pin-owner-15
def SourcePinOwner15 : Prop :=
  (∀ (hValid : IsAteNuisancePair
      (Definitions.AteAlternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB signs)).1
      (Definitions.AteAlternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB signs)).2)
    (hOverlap : HasUniformOverlap PX (Definitions.AteAlternatives mhat ghat εm εg
      (Definitions.AtePairedBump r hr B hB signs)).1),
    SourcePin111 K PX hU mhat ghat εm εg r hr B hB signs hValid hOverlap) ∧
    ((εm : ℝ) < c → HasUniformOverlap PX (Definitions.AteAlternatives mhat ghat εm εg
      (Definitions.AtePairedBump r hr B hB signs)).1) ∧
    EventuallyStrictRadius c

/-- For [the uniform cube setup](hyp:K,PX,_hUniform),
[measurable bounded fits](hyp:mhat,ghat,_hmg,_hgg,c,_hb),
[closed error caps](hyp:εm,εg,_hs), and [the paired partition and signs](hyp:r,hr,B,hB,signs),
[the same paired construction has
valid closed probability ranges and population nuisance errors, strict propensity
radius suffices for overlap, and vanishing sequences eventually meet it](goal).
Membership still requires actual overlap; the closed caps alone do not assert it. -/
-- @node: ass:pin-owner-16
def SourcePinOwner16
    (_hUniform : (PX : Measure (AteCube K)) = ateCubeReference K)
    (_hmg : Measurable mhat) (_hgg : ∀ d, Measurable (ghat d))
    (_hb : Assumptions.EstimatorMargin mhat ghat c)
    (_hs : Assumptions.AteAlternativeRadiiSmall εm εg c) : Prop :=
  let mg := Definitions.AteAlternatives mhat ghat εm εg
    (Definitions.AtePairedBump r hr B hB signs)
  ∃ hValid : IsAteNuisancePair mg.1 mg.2,
    Assumptions.AteNuisanceEstimationError PX mg.1 mhat mg.2 ghat εm εg ∧
    (∀ hOverlap : HasUniformOverlap PX mg.1,
      AteOverlapLocalSet K PX _hUniform mhat ghat εm εg ⟨mg,⟨hValid,hOverlap⟩⟩) ∧
    ((εm : ℝ) < c → HasUniformOverlap PX mg.1) ∧
    EventuallyStrictRadius c

end PairedAlternatives
end Papers.GeneralFunctional.OverlapAcceptedReadings
end AcceptedOverlapReadings


section LateF4AttConditionalComplete

set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.LateF4CausalRepair

variable {X : Type*} [MeasurableSpace X]

/-- At [a covariate value](hyp:x) in [the covariate space](hyp:X), [the density profile](hyp:p) satisfies [overlap with margin c](hyp:c) when [its propensity lies between c and 1−c](step:1), [its control mean has those bounds](step:2), and [its treated mean has those bounds](step:3). These three requirements define [the good-fibre condition](goal). -/
def attGood (p : X × (Bool × Bool) → ℝ) (c : ℝ) (x : X) : Prop :=
  (c ≤ binaryPropensity (fun o => p (o.1.1,(o.1.2,o.2))) x ∧
    binaryPropensity (fun o => p (o.1.1,(o.1.2,o.2))) x ≤ 1-c) ∧
  (c ≤ binaryArmMean (fun o => p (o.1.1,(o.1.2,o.2))) false x ∧
    binaryArmMean (fun o => p (o.1.1,(o.1.2,o.2))) false x ≤ 1-c) ∧
  (c ≤ binaryArmMean (fun o => p (o.1.1,(o.1.2,o.2))) true x ∧
    binaryArmMean (fun o => p (o.1.1,(o.1.2,o.2))) true x ≤ 1-c)

/-- Relative to [the covariate reference measure](hyp:μX) on [the covariate space](hyp:X), [almost-everywhere anchor overlap](goal) requires [the joint density profile](hyp:p) to have propensity and both arm means between [c and 1−c](hyp:c) outside a reference-null set. -/
def AttAnchorOverlapAE (μX : Measure X) (p : X × (Bool × Bool) → ℝ) (c : ℝ) : Prop :=
  ∀ᵐ x ∂μX, attGood p c x

/-- For [a joint density profile](hyp:p) on [covariates](hyp:X) and two binary coordinates, [the covariate mass](goal) at [x](hyp:x) is the sum of its four treatment–response cells. -/
def attMass (p : X × (Bool × Bool) → ℝ) (x : X) : ℝ :=
  p (x,(false,false))+p (x,(false,true))+p (x,(true,false))+p (x,(true,true))

open Classical in
/-- At [an observation](hyp:o) with covariates in [X](hyp:X), [the repaired density profile](goal) retains [p](hyp:p) whenever its propensity and both means satisfy [margin c](hyp:c); otherwise it assigns one quarter of the original covariate mass to each binary cell. -/
noncomputable def attNice (p : X × (Bool × Bool) → ℝ) (c : ℝ)
    (o : X × (Bool × Bool)) : ℝ :=
  if attGood p c o.1 then p o else attMass p o.1/4

/-- If [the joint density profile is measurable](hyp:hp), [the covariate set where its propensity and both arm means satisfy margin c is measurable](goal). -/
lemma attGood_measurable (p : X × (Bool × Bool) → ℝ) (hp : Measurable p) (c : ℝ) :
    MeasurableSet {x | attGood p c x} := by
  have hsec (d y : Bool) : Measurable (fun x => p (x,(d,y))) :=
    hp.comp (measurable_id.prodMk measurable_const)
  have hm (d : Bool) : Measurable
      (binaryArmMean (fun o => p (o.1.1,(o.1.2,o.2))) d) :=
    (hsec d true).div ((hsec d false).add (hsec d true))
  have hπ : Measurable (binaryPropensity (fun o => p (o.1.1,(o.1.2,o.2)))) :=
    ((hsec true false).add (hsec true true)).div
      (((hsec false false).add (hsec false true)).add
        ((hsec true false).add (hsec true true)))
  exact ((measurableSet_le measurable_const hπ).inter
    (measurableSet_le hπ measurable_const)).inter
      (((measurableSet_le measurable_const (hm false)).inter
        (measurableSet_le (hm false) measurable_const)).inter
      ((measurableSet_le measurable_const (hm true)).inter
        (measurableSet_le (hm true) measurable_const)))

/-- For [a measurable joint density profile](hyp:hp), [the density obtained by replacing bad fibres with four equal cells is measurable](goal). -/
lemma attNice_measurable (p : X × (Bool × Bool) → ℝ) (hp : Measurable p) (c : ℝ) :
    Measurable (attNice p c) := by
  classical
  have hs (d y : Bool) : Measurable (fun o : X × (Bool × Bool) => p (o.1,(d,y))) :=
    hp.comp (measurable_fst.prodMk measurable_const)
  exact Measurable.ite ((attGood_measurable p hp c).preimage measurable_fst) hp
    ((((hs false false).add (hs false true)).add (hs true false)).add
      (hs true true) |>.div_const 4)

omit [MeasurableSpace X] in
/-- [Replacing a bad fibre by four equal cells preserves its total covariate mass](goal), at every covariate and for every margin. -/
lemma attNice_mass (p : X × (Bool × Bool) → ℝ) (c : ℝ) (x : X) :
    attMass (attNice p c) x = attMass p x := by
  classical
  by_cases h : attGood p c x
  · simp [attMass,attNice,h]
  · simp only [attMass,attNice,h,if_false]
    ring

omit [MeasurableSpace X] in
/-- If [c lies strictly between zero and one half](hyp:hc) and [every fibre has positive total mass](hyp:hmass), [the repaired profile has propensity and both arm means between c and 1−c everywhere](goal). -/
lemma attNice_overlap (p : X × (Bool × Bool) → ℝ) (c : ℝ)
    (hc : Assumptions.AttConstant c) (hmass : ∀ x, 0 < attMass p x) :
    Assumptions.AttAnchorOverlap (fun o => attNice p c (o.1.1,(o.1.2,o.2))) c := by
  classical
  have hHalf : c ≤ (1:ℝ)/2 ∧ (1:ℝ)/2 ≤ 1-c := by constructor <;> linarith [hc.2]
  have hπ (x : X) : c ≤ binaryPropensity
      (fun o => attNice p c (o.1.1,(o.1.2,o.2))) x ∧
      binaryPropensity (fun o => attNice p c (o.1.1,(o.1.2,o.2))) x ≤ 1-c := by
    by_cases h : attGood p c x
    · simpa only [binaryPropensity,binaryCovariateMass,binaryTreatmentMass,attNice,h,if_true]
        using h.1
    · have hden : attMass p x/4+attMass p x/4+
          (attMass p x/4+attMass p x/4) ≠ 0 := by linarith [hmass x]
      have heq : (attMass p x/4+attMass p x/4)/
          (attMass p x/4+attMass p x/4+(attMass p x/4+attMass p x/4))=(1:ℝ)/2 := by
        apply (div_eq_iff hden).mpr
        ring
      simpa only [binaryPropensity,binaryCovariateMass,binaryTreatmentMass,
        attNice,h,if_false,heq] using hHalf
  refine ⟨hπ,?_⟩
  intro d x
  by_cases h : attGood p c x
  · cases d
    · simpa only [binaryArmMean,attNice,h,if_true] using h.2.1
    · simpa only [binaryArmMean,attNice,h,if_true] using h.2.2
  · have hden : attMass p x/4+attMass p x/4 ≠ 0 := by linarith [hmass x]
    have heq : (attMass p x/4)/(attMass p x/4+attMass p x/4)=(1:ℝ)/2 := by
      apply (div_eq_iff hden).mpr
      ring
    simpa only [binaryArmMean,attNice,h,if_false,heq] using hHalf

/-- For [a measurable profile](hyp:hp) whose [propensity and both means satisfy overlap almost everywhere](hyp:hAE), [the repaired and original joint densities agree almost everywhere under the binary product reference](goal). -/
lemma attNice_ae (μX : Measure X) [IsProbabilityMeasure μX]
    (p : X × (Bool × Bool) → ℝ) (hp : Measurable p) (c : ℝ)
    (hAE : AttAnchorOverlapAE μX p c) :
    attNice p c =ᵐ[μX.prod (Measure.count : Measure (Bool × Bool))] p := by
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun (attNice_measurable p hp c) hp)).mpr
  filter_upwards [hAE] with x hx
  exact ae_of_all _ fun dy => by simp [attNice,hx]

/-- If [p represents a probability law](hyp:hp), [q is measurable](hyp:hq), and [q equals p almost everywhere under the reference](hyp:heq), [q represents the same probability law](goal). -/
lemma representsDensity_congr_ae {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (P : ProbabilityMeasure E) (p q : E → ℝ)
    (hp : RepresentsDensity μ P p) (hq : Measurable q) (heq : q =ᵐ[μ] p) :
    RepresentsDensity μ P q := by
  refine ⟨hq,?_,?_⟩
  · filter_upwards [heq,hp.2.1] with o ho hn
    simpa only [ho] using hn
  · exact (withDensity_congr_ae (heq.mono fun _ h => congrArg ENNReal.ofReal h)).trans hp.2.2

/-- If [p represents the anchor law](hyp:hp) and [satisfies overlap almost everywhere](hyp:hAE), [repairing its exceptional fibres gives another density of that same law](goal). -/
lemma attNice_represents (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (p : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P p)
    (c : ℝ) (hAE : AttAnchorOverlapAE μX p c) :
    RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P (attNice p c) :=
  representsDensity_congr_ae _ _ _ _ hp (attNice_measurable p hp.1 c)
    (attNice_ae μX p hp.1 c hAE)

omit [MeasurableSpace X] in
/-- Under [the original positive lower and upper bounds on covariate mass and target density](hyp:hb), [the repaired profile retains exactly those bounds with the same target density](goal). -/
lemma attNice_marginal_bounds (p : X × (Bool × Bool) → ℝ) (q : X → ℝ) (c l u : ℝ)
    (hb : Assumptions.AttAnchorMarginalBounds (fun o => p (o.1.1,(o.1.2,o.2))) q l u) :
    Assumptions.AttAnchorMarginalBounds (fun o => attNice p c (o.1.1,(o.1.2,o.2))) q l u := by
  refine ⟨hb.1,hb.2.1,?_⟩
  intro x
  have heq : binaryCovariateMass (fun o => attNice p c (o.1.1,(o.1.2,o.2))) x =
      binaryCovariateMass (fun o => p (o.1.1,(o.1.2,o.2))) x := by
    simpa only [binaryCovariateMass,binaryTreatmentMass,attMass,add_assoc] using attNice_mass p c x
  simpa only [heq] using hb.2.2 x

/-- If [two anchor densities agree reference-almost-everywhere](hyp:heq), [they define exactly the same local law class for every essential density-distance radius, regularity condition and density box](goal). -/
lemma applicationLawClass_congr_anchor_ae {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (regular : (E → ℝ) → Prop) (p q : E → ℝ)
    (heq : p =ᵐ[μ] q) (r l u : ℝ) :
    applicationLawClass μ regular p r l u = applicationLawClass μ regular q r l u := by
  have hdist (f : E → ℝ) : densityDistance μ f p = densityDistance μ f q := by
    apply eLpNorm_congr_ae
    filter_upwards [heq] with x hx
    rw [hx]
  ext P
  simp only [applicationLawClass,Set.mem_ofPred_eq,hdist]

/-- When [two anchor representatives agree almost everywhere](hyp:heq), [the corresponding anchored density selectors agree almost everywhere for every candidate law](goal). -/
lemma anchoredApplicationDensity_congr_anchor_ae {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (regular : (E → ℝ) → Prop) (P₀ P : ProbabilityMeasure E)
    (p q : E → ℝ) (heq : p =ᵐ[μ] q) :
    anchoredApplicationDensity μ regular P₀ p P =ᵐ[μ]
      anchoredApplicationDensity μ regular P₀ q P := by
  classical
  by_cases h : P=P₀
  · simpa only [anchoredApplicationDensity,h,if_true] using heq
  · simp only [anchoredApplicationDensity,h,if_false]
    exact ae_of_all _ fun _ => rfl

/-- If [two fitted functions agree almost everywhere](hyp:hf) and [their two comparison functions also agree almost everywhere](hyp:hg), [the resulting L2 errors are equal](goal). -/
lemma l2Error_congr_both {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (f f' g g' : E → ℝ)
    (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') :
    l2Error μ f g = l2Error μ f' g' := by
  apply eLpNorm_congr_ae
  filter_upwards [hf,hg] with x hx hy
  rw [hx,hy]

/-- Suppose [both regression fits](hyp:hgh,hgh') and [both auxiliary fits](hyp:hah,hah') are measurable, [both candidate regression families](hyp:hγ) and [both candidate auxiliary families](hyp:hα) are measurable on the model, and [the fits and candidate functions agree almost everywhere under every candidate training marginal](hyp:hAE). At [the two nonnegative L2 error radii](hyp:eg,ea), [both representations give exactly the same fitted uncertainty class](goal). -/
lemma fittedUncertaintyClass_congr_ae {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ γ' : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α α' : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (gh gh' ah ah' : Z → ℝ)
    (hgh : Measurable gh) (hgh' : Measurable gh')
    (hah : Measurable ah) (hah' : Measurable ah')
    (hγ : ∀ PQ ∈ model, Measurable (γ PQ.1) ∧ Measurable (γ' PQ.1))
    (hα : ∀ PQ ∈ model, Measurable (α PQ.1 PQ.2) ∧ Measurable (α' PQ.1 PQ.2))
    (hAE : ∀ PQ ∈ model,
      gh =ᵐ[(trainingMarginal PQ.1 : Measure Z)] gh' ∧
      ah =ᵐ[(trainingMarginal PQ.1 : Measure Z)] ah' ∧
      γ PQ.1 =ᵐ[(trainingMarginal PQ.1 : Measure Z)] γ' PQ.1 ∧
      α PQ.1 PQ.2 =ᵐ[(trainingMarginal PQ.1 : Measure Z)] α' PQ.1 PQ.2)
    (eg ea : ℝ≥0) :
    fittedUncertaintyClass model γ α gh ah eg ea =
      fittedUncertaintyClass model γ' α' gh' ah' eg ea := by
  ext PQ
  by_cases hm : PQ∈model
  · obtain ⟨hg,ha,hv,hw⟩ := hAE PQ hm
    have heG := l2Error_congr_both (trainingMarginal PQ.1 : Measure Z) gh gh'
      (γ PQ.1) (γ' PQ.1) hg hv
    have heA := l2Error_congr_both (trainingMarginal PQ.1 : Measure Z) ah ah'
      (α PQ.1 PQ.2) (α' PQ.1 PQ.2) ha hw
    simp only [fittedUncertaintyClass,Set.mem_ofPred_eq,hm,true_and,hgh,hgh',hah,hah',
      (hγ PQ hm).1,(hγ PQ hm).2,(hα PQ hm).1,(hα PQ hm).2,heG,heA]
  · simp only [fittedUncertaintyClass,Set.mem_ofPred_eq,hm,false_and]

/-- At [an interior quantile level](hyp:hξ), if [two nuisance representations give identical fitted classes at every pair of radii](hyp:hclasses) and [their target values coincide throughout the model](hyp:htarget), [their complete lower-rate assertions are equivalent, including one constant before the radius sequences and the same eventual sample regime](goal). -/
lemma ConcreteLowerRate_congr_exact {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (χ χ' : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (γ γ' : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α α' : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (ξ cmin : ℝ) (hξ : 0<ξ ∧ ξ<1) (quadratic : Bool)
    (hclasses : ∀ eg ea : ℝ≥0,
      fittedUncertaintyClass model γ α (γ P) (α P Q) eg ea =
      fittedUncertaintyClass model γ' α' (γ' P) (α' P Q) eg ea)
    (htarget : ∀ PQ∈model, χ PQ.1 PQ.2=χ' PQ.1 PQ.2) :
    ConcreteLowerRate χ γ α model P Q ξ cmin hξ quadratic ↔
      ConcreteLowerRate χ' γ' α' model P Q ξ cmin hξ quadratic := by
  have hrisk (n : ℕ) (eg ea : ℝ≥0) :
      csRiskAt χ ξ hξ n (fittedUncertaintyClass model γ α (γ P) (α P Q) eg ea)=
      csRiskAt χ' ξ hξ n (fittedUncertaintyClass model γ' α' (γ' P) (α' P Q) eg ea) := by
    rw [hclasses eg ea]
    unfold csRiskAt
    split_ifs with hn
    · apply AttRateTransportComponents.cs_minimax_congr_on_class
      intro PQ hPQ
      exact htarget PQ hPQ.1
    · rfl
  unfold ConcreteLowerRate
  simp_rw [hrisk]

/-- Given [a density of the anchor law](hyp:hp), [a margin strictly between zero and one half](hyp:hc), [positive covariate-mass and target-density bounds](hyp:hb), and [overlap almost everywhere](hyp:hAE), [there exists a density of the same law with the same covariate mass, pointwise overlap with the same margin, unchanged marginal bounds and exactly the same local law classes](goal). -/
lemma att_bounded_anchor_version (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (p : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P p)
    (q : X → ℝ) (c l u : ℝ) (hc : Assumptions.AttConstant c)
    (hb : Assumptions.AttAnchorMarginalBounds (fun o => p (o.1.1,(o.1.2,o.2))) q l u)
    (hAE : AttAnchorOverlapAE μX p c) :
    ∃ p' : X × (Bool × Bool) → ℝ,
      RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P p' ∧
      p' =ᵐ[μX.prod (Measure.count : Measure (Bool × Bool))] p ∧
      (∀ x, attMass p' x=attMass p x) ∧
      Assumptions.AttAnchorOverlap (fun o => p' (o.1.1,(o.1.2,o.2))) c ∧
      Assumptions.AttAnchorMarginalBounds (fun o => p' (o.1.1,(o.1.2,o.2))) q l u ∧
      ∀ r lo hi : ℝ,
        applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
          (fun _ => True) p' r lo hi =
        applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
          (fun _ => True) p r lo hi := by
  refine ⟨attNice p c,attNice_represents μX P p hp c hAE,
    attNice_ae μX p hp.1 c hAE,attNice_mass p c,?_,
    attNice_marginal_bounds p q c l u hb,?_⟩
  · apply attNice_overlap p c hc
    intro x
    have hm := (hb.2.2 x).1
    have heq : attMass p x=binaryCovariateMass (fun o => p (o.1.1,(o.1.2,o.2))) x := by
      simp only [attMass,binaryCovariateMass,binaryTreatmentMass,add_assoc]
    rw [heq]
    exact hb.1.trans_le hm
  · intro r lo hi
    exact applicationLawClass_congr_anchor_ae _ _ _ _ (attNice_ae μX p hp.1 c hAE) r lo hi

/-- If [two joint densities agree almost everywhere under the product reference](hyp:heq), [all four binary cell values agree simultaneously outside one covariate-reference null set](goal). -/
lemma att_density_sections_congr_ae (μX : Measure X)
    (p q : X × (Bool × Bool) → ℝ)
    (heq : p =ᵐ[μX.prod (Measure.count : Measure (Bool × Bool))] q) :
    ∀ᵐ x ∂μX, ∀ d y, p (x,(d,y))=q (x,(d,y)) := by
  filter_upwards [Measure.ae_ae_of_ae_prod heq] with x hx
  intro d y
  exact Measure.ae_count_iff.mp hx (d,y)

/-- From [almost-everywhere equality of two joint density representatives](hyp:heq), [their raw conditional means in either fixed treatment arm agree covariate-reference-almost-everywhere](goal). -/
lemma att_armMean_congr_ae (μX : Measure X) (p q : X × (Bool × Bool) → ℝ)
    (heq : p =ᵐ[μX.prod (Measure.count : Measure (Bool × Bool))] q) (d : Bool) :
    binaryArmMean (fun o => p (o.1.1,(o.1.2,o.2))) d =ᵐ[μX]
      binaryArmMean (fun o => q (o.1.1,(o.1.2,o.2))) d := by
  filter_upwards [att_density_sections_congr_ae μX p q heq] with x hx
  simp only [binaryArmMean,hx]

/-- If [two joint density representatives agree almost everywhere](hyp:heq), [dividing a common numerator by their control-arm masses gives equal auxiliary functions almost everywhere](goal). -/
lemma att_controlAlpha_congr_ae (μX : Measure X) (p q : X × (Bool × Bool) → ℝ)
    (heq : p =ᵐ[μX.prod (Measure.count : Measure (Bool × Bool))] q) (w : X → ℝ) :
    (fun x => w x/(p (x,(false,false))+p (x,(false,true)))) =ᵐ[μX]
      (fun x => w x/(q (x,(false,false))+q (x,(false,true)))) := by
  filter_upwards [att_density_sections_congr_ae μX p q heq] with x hx
  simp only [hx]

-- keep: Currently unused compatibility/support certificate. Retain the standalone
-- null-set invariance theorem for raw control-target integrals as a public support
-- result of the ATT representative repair; the selected-target proof currently uses
-- its own direct integral congruence.
/-- If [joint density representatives agree reference-almost-everywhere](hyp:heq) and [the target covariate law is absolutely continuous with respect to that reference](hyp:hQ), [integrating their control-arm means gives the same target value](goal). -/
lemma att_controlTarget_congr_ae (μX : Measure X) (p q : X × (Bool × Bool) → ℝ)
    (heq : p =ᵐ[μX.prod (Measure.count : Measure (Bool × Bool))] q)
    (Q : ProbabilityMeasure X) (hQ : (Q : Measure X) ≪ μX) :
    (∫ x, binaryArmMean (fun o => p (o.1.1,(o.1.2,o.2))) false x ∂(Q : Measure X)) =
      ∫ x, binaryArmMean (fun o => q (o.1.1,(o.1.2,o.2))) false x ∂(Q : Measure X) := by
  exact integral_congr_ae ((att_armMean_congr_ae μX p q heq false).filter_mono hQ.ae_le)

/-- Assume [measurability of both regression fits](hyp:hgh,hgh'), [both auxiliary fits](hyp:hah,hah'), [the candidate regression families](hyp:hγ) and [the candidate auxiliary families](hyp:hα). If [every candidate training marginal is dominated by the reference](hyp:hAC), [both regression fits](hyp:hghAE), [both auxiliary fits](hyp:hahAE), [the candidate regressions](hyp:hγAE) and [the candidate auxiliaries](hyp:hαAE) agree reference-almost-everywhere, then [the fitted uncertainty classes coincide exactly](goal) at [both nonnegative error radii](hyp:eg,ea). -/
lemma fittedUncertaintyClass_congr_reference {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ γ' : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α α' : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (gh gh' ah ah' : Z → ℝ)
    (hgh : Measurable gh) (hgh' : Measurable gh')
    (hah : Measurable ah) (hah' : Measurable ah')
    (hγ : ∀ PQ ∈ model, Measurable (γ PQ.1) ∧ Measurable (γ' PQ.1))
    (hα : ∀ PQ ∈ model, Measurable (α PQ.1 PQ.2) ∧ Measurable (α' PQ.1 PQ.2))
    (hAC : ∀ PQ ∈ model, (trainingMarginal PQ.1 : Measure Z) ≪ μZ)
    (hghAE : gh =ᵐ[μZ] gh') (hahAE : ah =ᵐ[μZ] ah')
    (hγAE : ∀ PQ∈model, γ PQ.1 =ᵐ[μZ] γ' PQ.1)
    (hαAE : ∀ PQ∈model, α PQ.1 PQ.2 =ᵐ[μZ] α' PQ.1 PQ.2)
    (eg ea : ℝ≥0) :
    fittedUncertaintyClass model γ α gh ah eg ea =
      fittedUncertaintyClass model γ' α' gh' ah' eg ea := by
  apply fittedUncertaintyClass_congr_ae model γ γ' α α' gh gh' ah ah'
    hgh hgh' hah hah' hγ hα
  intro PQ hPQ
  exact ⟨hghAE.filter_mono (hAC PQ hPQ).ae_le,
    hahAE.filter_mono (hAC PQ hPQ).ae_le,
    (hγAE PQ hPQ).filter_mono (hAC PQ hPQ).ae_le,
    (hαAE PQ hPQ).filter_mono (hAC PQ hPQ).ae_le⟩

/-- For [a represented ATT anchor](hyp:hp), [an interior overlap margin](hyp:hc), [almost-everywhere overlap](hyp:hoverlap), [a density of its treated covariate law](hyp:_hqWitness), [positive marginal bounds](hyp:hb), [uniform-reference slicing](hyp:hnondeg), [an admissible quantile level](hyp:hξ), [a positive radius floor](hyp:hfloor), and [any positive locality radius](hyp:hr), [one can choose a same-law density with the unchanged local law class for which the complete ATT framework and both original lower rates hold](goal). -/
theorem SourceAttAEVersion (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure (S × (Bool × Bool))) (phat : S × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat phat)
    (c l u ξ cmin : ℝ) (hc : Assumptions.AttConstant c)
    (hoverlap : AttAnchorOverlapAE μX phat c)
    (qWitness : S → ℝ)
    (_hqWitness : RepresentsDensity μX (attTargetLaw Phat) qWitness)
    (hb : Assumptions.AttAnchorMarginalBounds
      (fun o => phat (o.1.1, (o.1.2, o.2)))
      qWitness l u)
    (hnondeg : CompactUniformReferenceComponents.SourceAttSlicingNondegeneracy S μX)
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hfloor : 0 < cmin)
    (r : ℝ) (hr : 0 < r) :
    ∃ pNice : S × (Bool × Bool) → ℝ,
    RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat pNice ∧
    pNice =ᵐ[μX.prod (Measure.count : Measure (Bool × Bool))] phat ∧
    (∀ r' lo hi : ℝ,
      applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
        (fun _ => True) pNice r' lo hi =
      applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
        (fun _ => True) phat r' lo hi) ∧
    let μ := μX.prod (Measure.count : Measure (Bool × Bool))
    let p := anchoredApplicationDensity μ (fun _ => True) Phat pNice
    let q := applicationDensity μX (fun _ => True)
    let laws := applicationLawClass μ (fun _ => True) pNice r (l * c ^ 2 / 2) (2 * u)
    let model := coupledApplicationClass laws attTargetLaw
    let γ := fun P x => p P (x, (false, true)) / (p P (x, (false, false)) + p P (x, (false, true)))
    let α := fun P Q x => q Q x / (p P (x, (false, false)) + p P (x, (false, true)))
    let χ := fun P (Q : ProbabilityMeasure S) => ∫ x, γ P x ∂(Q : Measure S)
    let θ := fun (P : ProbabilityMeasure (S × (Bool × Bool))) (_Q : ProbabilityMeasure S) =>
      (∫ o, (if o.2.2 then (1 : ℝ) else 0) ∂
        (((P : Measure (S × (Bool × Bool))) {o | o.2.1 = true})⁻¹ •
          (P : Measure (S × (Bool × Bool))).restrict {o | o.2.1 = true})) -
        χ P (attTargetLaw P)
    let plift := absentPresentation μX (Measure.count : Measure (Bool × Bool))
      (fun _ => True) Phat pNice
    let qlift := applicationDensity (μX.prod absentReference) (fun _ => True)
    let mlift := absentModel laws attTargetLaw
    let χlift := fun P Q => Definitions.CsTargetFunctional (fun z h => h z)
      (fun R => Definitions.selectedGamma attGammaSlice (plift R)) P Q
    ApplicationFramework μX absentReference (Measure.count : Measure (Bool × Bool))
      {h | ∀ o, l * c ^ 2 / 2 ≤ h o ∧ h o ≤ 2 * u} mlift
      (liftAbsentLaw Phat) (liftAbsentTarget (attTargetLaw Phat)) plift qlift
      attGammaSlice attAlphaSlice (fun z h => h z)
      (fun o a => (if o.2.1 then 0 else 1) * ((if o.2.2 then 1 else 0) - a)) χlift false ∧
    ConcreteLowerRate χ γ α model Phat (attTargetLaw Phat) ξ cmin
      ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false ∧
    ConcreteLowerRate θ γ α model Phat (attTargetLaw Phat) ξ cmin
      ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false := by
  obtain ⟨pNice,hpNice,hEq,_hMass,hOverlap,hBounds,hClasses⟩ :=
    att_bounded_anchor_version μX Phat phat hp qWitness c l u hc hb hoverlap
  refine ⟨pNice,hpNice,hEq,hClasses,?_⟩
  exact CompactUniformReferenceComponents.SourceAtt K S μX Phat pNice hpNice
    c l u ξ cmin hc hOverlap qWitness _hqWitness hBounds hnondeg hξ hfloor r hr

/-- For [the covariate reference](hyp:μX) on [X](hyp:X), [the anchor law](hyp:P₀) and [its chosen density](hyp:p), [the selected control regression](goal) at [x](hyp:x) under [candidate P](hyp:P) first [selects the anchored joint density](step:1), then [divides its control–response-one cell by its total control mass](step:2). -/
noncomputable def attSelectedGamma (μX : Measure X)
    (P₀ : ProbabilityMeasure (X × (Bool × Bool))) (p : X × (Bool × Bool) → ℝ)
    (P : ProbabilityMeasure (X × (Bool × Bool))) (x : X) : ℝ :=
  let s := anchoredApplicationDensity (μX.prod (Measure.count : Measure (Bool × Bool)))
    (fun _ => True) P₀ p P
  s (x,(false,true))/(s (x,(false,false))+s (x,(false,true)))

/-- Using [the covariate reference](hyp:μX) on [X](hyp:X), [anchor law](hyp:P₀) and [anchor density](hyp:p), [the selected control auxiliary](goal) for [training law P](hyp:P) and [target law Q](hyp:Q), evaluated at [x](hyp:x), [selects the anchored joint density](step:1) and [divides the target density by its control-arm mass](step:2). -/
noncomputable def attSelectedAlpha (μX : Measure X)
    (P₀ : ProbabilityMeasure (X × (Bool × Bool))) (p : X × (Bool × Bool) → ℝ)
    (P : ProbabilityMeasure (X × (Bool × Bool))) (Q : ProbabilityMeasure X) (x : X) : ℝ :=
  let s := anchoredApplicationDensity (μX.prod (Measure.count : Measure (Bool × Bool)))
    (fun _ => True) P₀ p P
  applicationDensity μX (fun _ => True) Q x/(s (x,(false,false))+s (x,(false,true)))

/-- With [covariate reference](hyp:μX) on [X](hyp:X), [anchor law](hyp:P₀) and [density](hyp:p), [the selected control target](goal) integrates the control regression of [training law P](hyp:P) under [target covariate law Q](hyp:Q). -/
noncomputable def attSelectedControlTarget (μX : Measure X)
    (P₀ : ProbabilityMeasure (X × (Bool × Bool))) (p : X × (Bool × Bool) → ℝ)
    (P : ProbabilityMeasure (X × (Bool × Bool))) (Q : ProbabilityMeasure X) : ℝ :=
  ∫ x, attSelectedGamma μX P₀ p P x ∂(Q : Measure X)

/-- For [a law of covariates in X and binary treatment and response](hyp:X,P), [the observed treated mean](goal) integrates the binary response against the restriction to treated observations divided by its probability. It is zero when the treated group has zero probability. -/
noncomputable def attObservedTreatedMean (P : ProbabilityMeasure (X × (Bool × Bool))) : ℝ :=
  ∫ o, (if o.2.2 then (1 : ℝ) else 0) ∂
    (((P : Measure (X × (Bool × Bool))) {o | o.2.1=true})⁻¹ •
      (P : Measure (X × (Bool × Bool))).restrict {o | o.2.1=true})

/-- Relative to [the covariate reference](hyp:μX) on [X](hyp:X), [anchor law](hyp:P₀) and [density](hyp:p), [the selected ATT target](goal) for [training law P](hyp:P) subtracts its control regression averaged over its own treated covariate law from its observed treated mean; [the separate target-law argument](hyp:_Q) does not enter this definition. -/
noncomputable def attSelectedTheta (μX : Measure X)
    (P₀ : ProbabilityMeasure (X × (Bool × Bool))) (p : X × (Bool × Bool) → ℝ)
    (P : ProbabilityMeasure (X × (Bool × Bool))) (_Q : ProbabilityMeasure X) : ℝ :=
  attObservedTreatedMean P-attSelectedControlTarget μX P₀ p P (attTargetLaw P)

/-- If [the anchor density is measurable](hyp:hp), [its selected control regression and control auxiliary are measurable for every candidate training and target law](goal). -/
lemma att_selected_measurable (μX : Measure X)
    (P₀ : ProbabilityMeasure (X × (Bool × Bool))) (p : X × (Bool × Bool) → ℝ)
    (hp : Measurable p) (P : ProbabilityMeasure (X × (Bool × Bool))) (Q : ProbabilityMeasure X) :
    Measurable (attSelectedGamma μX P₀ p P) ∧ Measurable (attSelectedAlpha μX P₀ p P Q) :=
  AttRateTransportComponents.flat_att_nuisances_measurable μX P₀ p hp P Q

/-- When [two anchor density versions agree reference-almost-everywhere](hyp:heq), [their selected control regressions and auxiliaries agree reference-almost-everywhere for every candidate law pair](goal). -/
lemma att_selected_nuisances_congr_ae (μX : Measure X)
    (P₀ : ProbabilityMeasure (X × (Bool × Bool))) (p q : X × (Bool × Bool) → ℝ)
    (heq : p =ᵐ[μX.prod (Measure.count : Measure (Bool × Bool))] q)
    (P : ProbabilityMeasure (X × (Bool × Bool))) (Q : ProbabilityMeasure X) :
    attSelectedGamma μX P₀ p P =ᵐ[μX] attSelectedGamma μX P₀ q P ∧
      attSelectedAlpha μX P₀ p P Q =ᵐ[μX] attSelectedAlpha μX P₀ q P Q := by
  have hs := anchoredApplicationDensity_congr_anchor_ae
    (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) P₀ P p q heq
  exact ⟨att_armMean_congr_ae μX _ _ hs false,
    att_controlAlpha_congr_ae μX _ _ hs (applicationDensity μX (fun _ => True) Q)⟩

/-- If [every training law in the model has a strictly positive represented density almost everywhere](hyp:hLaws) and [a law pair couples such a training law to its treated covariate law](hyp:hPQ), [both its training covariate marginal and its target law are absolutely continuous with respect to the covariate reference](goal). -/
lemma att_model_marginals_ac (μX : Measure X) [IsProbabilityMeasure μX]
    (laws : Set (ProbabilityMeasure (X × (Bool × Bool))))
    (hLaws : ∀ P∈laws, ∃ ρ : X × (Bool × Bool) → ℝ,
      RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P ρ ∧
        (∀ᵐ o ∂μX.prod (Measure.count : Measure (Bool × Bool)), 0<ρ o))
    (PQ : ProbabilityMeasure (X × (Bool × Bool)) × ProbabilityMeasure X)
    (hPQ : PQ∈coupledApplicationClass laws attTargetLaw) :
    (trainingMarginal PQ.1 : Measure X) ≪ μX ∧ (PQ.2 : Measure X) ≪ μX := by
  obtain ⟨ρ,hρ,hPositive⟩ := hLaws PQ.1 hPQ.1
  have hm := GeneralUpperBiasComponents.marginal_represents μX
    (Measure.count : Measure (Bool × Bool)) PQ.1 ρ hρ
  have hTreated := AttLawComponents.represented_treated_positive μX PQ.1 ρ hρ hPositive
  have hq := AttTargetDensityComponents.target_represents μX PQ.1 ρ hρ hTreated
  constructor
  · rw [←hm.2.2]
    exact withDensity_absolutelyContinuous _ _
  · rw [hPQ.2,←hq.2.2]
    exact withDensity_absolutelyContinuous _ _

/-- For [two measurable anchor density versions](hyp:hp,hq) that [agree almost everywhere](hyp:heq), suppose [every allowed training law has a positive represented density almost everywhere](hyp:hLaws). At [the two nonnegative error radii](hyp:eg,ea), [the corresponding selected nuisance families and anchor fits define exactly the same coupled fitted uncertainty class](goal). -/
lemma att_selected_fitted_class_congr (μX : Measure X) [IsProbabilityMeasure μX]
    (P₀ : ProbabilityMeasure (X × (Bool × Bool))) (Q₀ : ProbabilityMeasure X)
    (p q : X × (Bool × Bool) → ℝ) (hp : Measurable p) (hq : Measurable q)
    (heq : p =ᵐ[μX.prod (Measure.count : Measure (Bool × Bool))] q)
    (laws : Set (ProbabilityMeasure (X × (Bool × Bool))))
    (hLaws : ∀ P∈laws, ∃ ρ : X × (Bool × Bool) → ℝ,
      RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P ρ ∧
        (∀ᵐ o ∂μX.prod (Measure.count : Measure (Bool × Bool)), 0<ρ o))
    (eg ea : ℝ≥0) :
    fittedUncertaintyClass (coupledApplicationClass laws attTargetLaw)
      (attSelectedGamma μX P₀ p) (attSelectedAlpha μX P₀ p)
      (attSelectedGamma μX P₀ p P₀) (attSelectedAlpha μX P₀ p P₀ Q₀) eg ea =
    fittedUncertaintyClass (coupledApplicationClass laws attTargetLaw)
      (attSelectedGamma μX P₀ q) (attSelectedAlpha μX P₀ q)
      (attSelectedGamma μX P₀ q P₀) (attSelectedAlpha μX P₀ q P₀ Q₀) eg ea := by
  apply fittedUncertaintyClass_congr_reference μX
  · exact (att_selected_measurable μX P₀ p hp P₀ Q₀).1
  · exact (att_selected_measurable μX P₀ q hq P₀ Q₀).1
  · exact (att_selected_measurable μX P₀ p hp P₀ Q₀).2
  · exact (att_selected_measurable μX P₀ q hq P₀ Q₀).2
  · intro PQ _hPQ
    exact ⟨(att_selected_measurable μX P₀ p hp PQ.1 PQ.2).1,
      (att_selected_measurable μX P₀ q hq PQ.1 PQ.2).1⟩
  · intro PQ _hPQ
    exact ⟨(att_selected_measurable μX P₀ p hp PQ.1 PQ.2).2,
      (att_selected_measurable μX P₀ q hq PQ.1 PQ.2).2⟩
  · intro PQ hPQ
    exact (att_model_marginals_ac μX laws hLaws PQ hPQ).1
  · exact (att_selected_nuisances_congr_ae μX P₀ p q heq P₀ Q₀).1
  · exact (att_selected_nuisances_congr_ae μX P₀ p q heq P₀ Q₀).2
  · intro PQ _hPQ
    exact (att_selected_nuisances_congr_ae μX P₀ p q heq PQ.1 PQ.2).1
  · intro PQ _hPQ
    exact (att_selected_nuisances_congr_ae μX P₀ p q heq PQ.1 PQ.2).2

/-- If [two anchor density versions agree almost everywhere](hyp:heq), [all allowed training laws have positive represented densities](hyp:hLaws), and [the candidate pair uses its training law's treated covariate law](hyp:hPQ), [both the selected control target and selected ATT target are unchanged](goal). -/
lemma att_selected_targets_congr (μX : Measure X) [IsProbabilityMeasure μX]
    (P₀ : ProbabilityMeasure (X × (Bool × Bool))) (p q : X × (Bool × Bool) → ℝ)
    (heq : p =ᵐ[μX.prod (Measure.count : Measure (Bool × Bool))] q)
    (laws : Set (ProbabilityMeasure (X × (Bool × Bool))))
    (hLaws : ∀ P∈laws, ∃ ρ : X × (Bool × Bool) → ℝ,
      RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P ρ ∧
        (∀ᵐ o ∂μX.prod (Measure.count : Measure (Bool × Bool)), 0<ρ o))
    (PQ : ProbabilityMeasure (X × (Bool × Bool)) × ProbabilityMeasure X)
    (hPQ : PQ∈coupledApplicationClass laws attTargetLaw) :
    attSelectedControlTarget μX P₀ p PQ.1 PQ.2=attSelectedControlTarget μX P₀ q PQ.1 PQ.2 ∧
    attSelectedTheta μX P₀ p PQ.1 PQ.2=attSelectedTheta μX P₀ q PQ.1 PQ.2 := by
  have hGamma := (att_selected_nuisances_congr_ae μX P₀ p q heq PQ.1 PQ.2).1
  have hIntegral : attSelectedControlTarget μX P₀ p PQ.1 PQ.2=
      attSelectedControlTarget μX P₀ q PQ.1 PQ.2 :=
    integral_congr_ae (hGamma.filter_mono (att_model_marginals_ac μX laws hLaws PQ hPQ).2.ae_le)
  refine ⟨hIntegral,?_⟩
  unfold attSelectedTheta
  have hAtTarget : attSelectedControlTarget μX P₀ p PQ.1 (attTargetLaw PQ.1)=
      attSelectedControlTarget μX P₀ q PQ.1 (attTargetLaw PQ.1) := by
    simpa only [hPQ.2] using hIntegral
  rw [hAtTarget]

/-- For [measurable anchor density versions](hyp:hp,hq) that [agree almost everywhere](hyp:heq), [positive represented candidate densities](hyp:hLaws), and [an interior quantile level](hyp:hξ), [the complete control-target and ATT lower-rate assertions are separately equivalent under the two representations](goal). The constants, radius sequences and eventual sample regime are retained. -/
lemma att_selected_rates_congr (μX : Measure X) [IsProbabilityMeasure μX]
    (P₀ : ProbabilityMeasure (X × (Bool × Bool))) (Q₀ : ProbabilityMeasure X)
    (p q : X × (Bool × Bool) → ℝ) (hp : Measurable p) (hq : Measurable q)
    (heq : p =ᵐ[μX.prod (Measure.count : Measure (Bool × Bool))] q)
    (laws : Set (ProbabilityMeasure (X × (Bool × Bool))))
    (hLaws : ∀ P∈laws, ∃ ρ : X × (Bool × Bool) → ℝ,
      RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P ρ ∧
        (∀ᵐ o ∂μX.prod (Measure.count : Measure (Bool × Bool)), 0<ρ o))
    (ξ cmin : ℝ) (hξ : 0<ξ ∧ ξ<1) (quadratic : Bool) :
    (ConcreteLowerRate (attSelectedControlTarget μX P₀ p) (attSelectedGamma μX P₀ p)
      (attSelectedAlpha μX P₀ p) (coupledApplicationClass laws attTargetLaw) P₀ Q₀ ξ cmin hξ quadratic ↔
     ConcreteLowerRate (attSelectedControlTarget μX P₀ q) (attSelectedGamma μX P₀ q)
      (attSelectedAlpha μX P₀ q) (coupledApplicationClass laws attTargetLaw) P₀ Q₀ ξ cmin hξ quadratic) ∧
    (ConcreteLowerRate (attSelectedTheta μX P₀ p) (attSelectedGamma μX P₀ p)
      (attSelectedAlpha μX P₀ p) (coupledApplicationClass laws attTargetLaw) P₀ Q₀ ξ cmin hξ quadratic ↔
     ConcreteLowerRate (attSelectedTheta μX P₀ q) (attSelectedGamma μX P₀ q)
      (attSelectedAlpha μX P₀ q) (coupledApplicationClass laws attTargetLaw) P₀ Q₀ ξ cmin hξ quadratic) := by
  constructor
  · apply ConcreteLowerRate_congr_exact
    · exact att_selected_fitted_class_congr μX P₀ Q₀ p q hp hq heq laws hLaws
    · intro PQ hPQ
      exact (att_selected_targets_congr μX P₀ p q heq laws hLaws PQ hPQ).1
  · apply ConcreteLowerRate_congr_exact
    · exact att_selected_fitted_class_congr μX P₀ Q₀ p q hp hq heq laws hLaws
    · intro PQ hPQ
      exact (att_selected_targets_congr μX P₀ p q heq laws hLaws PQ hPQ).2

/-- If [the local density floor is positive](hyp:hlo) and [a candidate belongs to the corresponding local law class](hyp:hP), [that candidate has a represented joint density which is strictly positive almost everywhere](goal). -/
lemma att_application_positive (μX : Measure X)
    (phat : X × (Bool × Bool) → ℝ) (r lo hi : ℝ) (hlo : 0<lo)
    (P : ProbabilityMeasure (X × (Bool × Bool)))
    (hP : P∈applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) phat r lo hi) :
    ∃ ρ : X × (Bool × Bool) → ℝ,
      RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P ρ ∧
        (∀ᵐ o ∂μX.prod (Measure.count : Measure (Bool × Bool)),0<ρ o) := by
  obtain ⟨ρ,hρ,_hreg,_hdist,hBox⟩ := hP
  exact ⟨ρ,hρ,hBox.mono fun _ h => hlo.trans_le h.1⟩

/-- Given [a represented ATT anchor](hyp:hp), [an interior overlap margin](hyp:hc), [almost-everywhere overlap](hyp:hoverlap), [a represented treated-covariate density](hyp:_hqWitness), [the marginal bounds](hyp:hb), [uniform-reference slicing](hyp:hnondeg), [an admissible quantile level](hyp:hξ), [a positive radius floor](hyp:hfloor), and [a positive locality radius](hyp:hr), [both original control-target and ATT lower rates hold with the original raw anchor's fitted classes and local law class](goal). -/
theorem SourceAttAEOriginalRates (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure (S × (Bool × Bool))) (phat : S × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat phat)
    (c l u ξ cmin : ℝ) (hc : Assumptions.AttConstant c)
    (hoverlap : AttAnchorOverlapAE μX phat c)
    (qWitness : S → ℝ)
    (_hqWitness : RepresentsDensity μX (attTargetLaw Phat) qWitness)
    (hb : Assumptions.AttAnchorMarginalBounds
      (fun o => phat (o.1.1, (o.1.2, o.2)))
      qWitness l u)
    (hnondeg : CompactUniformReferenceComponents.SourceAttSlicingNondegeneracy S μX)
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hfloor : 0 < cmin)
    (r : ℝ) (hr : 0 < r) :
    let μ := μX.prod (Measure.count : Measure (Bool × Bool))
    let p := anchoredApplicationDensity μ (fun _ => True) Phat phat
    let q := applicationDensity μX (fun _ => True)
    let laws := applicationLawClass μ (fun _ => True) phat r (l * c ^ 2 / 2) (2 * u)
    let model := coupledApplicationClass laws attTargetLaw
    let γ := fun P x => p P (x, (false, true)) / (p P (x, (false, false)) + p P (x, (false, true)))
    let α := fun P Q x => q Q x / (p P (x, (false, false)) + p P (x, (false, true)))
    let χ := fun P (Q : ProbabilityMeasure S) => ∫ x, γ P x ∂(Q : Measure S)
    let θ := fun (P : ProbabilityMeasure (S × (Bool × Bool))) (_Q : ProbabilityMeasure S) =>
      (∫ o, (if o.2.2 then (1 : ℝ) else 0) ∂
        (((P : Measure (S × (Bool × Bool))) {o | o.2.1 = true})⁻¹ •
          (P : Measure (S × (Bool × Bool))).restrict {o | o.2.1 = true})) -
        χ P (attTargetLaw P)
    ConcreteLowerRate χ γ α model Phat (attTargetLaw Phat) ξ cmin
      ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false ∧
    ConcreteLowerRate θ γ α model Phat (attTargetLaw Phat) ξ cmin
      ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false := by
  obtain ⟨pNice,hpNice,hEq,hClasses,hResult⟩ :=
    SourceAttAEVersion.{0} K S μX Phat phat hp c l u ξ cmin hc hoverlap
      qWitness _hqWitness hb hnondeg hξ hfloor r hr
  dsimp only at hResult ⊢
  obtain ⟨_hFramework,hControl,hTheta⟩ := hResult
  have hLocal := hClasses r (l*c^2/2) (2*u)
  rw [hLocal] at hControl hTheta
  have hlo : 0<l*c^2/2 := div_pos (mul_pos hb.1 (sq_pos_of_pos hc.1)) (by norm_num)
  have hLaws := att_application_positive μX phat r (l*c^2/2) (2*u) hlo
  have hRates := att_selected_rates_congr μX Phat (attTargetLaw Phat)
    pNice phat hpNice.1 hp.1 hEq
    (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) phat r (l*c^2/2) (2*u)) hLaws ξ cmin
      ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false
  exact ⟨hRates.1.mp hControl,hRates.2.mp hTheta⟩

/-- For [a covariate reference](hyp:μX) on [X](hyp:X), [joint density p](hyp:p) and [margin c](hyp:c), [bounded ratio versions](goal) consist of [a measurable propensity function](step:1), [measurable arm means](step:2), [propensity bounds between c and 1−c everywhere](step:3), [the same bounds for both means](step:4), [almost-everywhere agreement with the raw propensity](step:5), and [almost-everywhere agreement with each raw arm mean](step:6). -/
def AttBoundedRatioVersions (μX : Measure X) (p : X × (Bool × Bool) → ℝ) (c : ℝ) : Prop :=
  ∃ m : X → ℝ, ∃ g : Bool → X → ℝ,
    Measurable m ∧ (∀ d, Measurable (g d)) ∧
    (∀ x, c ≤ m x ∧ m x ≤ 1-c) ∧ (∀ d x, c ≤ g d x ∧ g d x ≤ 1-c) ∧
    binaryPropensity (fun o => p (o.1.1,(o.1.2,o.2))) =ᵐ[μX] m ∧
    ∀ d, binaryArmMean (fun o => p (o.1.1,(o.1.2,o.2))) d =ᵐ[μX] g d

/-- For [a measurable joint density](hyp:hp) and [a margin strictly between zero and one half](hyp:hc), [raw overlap almost everywhere is equivalent to the existence of measurable propensity and arm-mean versions satisfying the same bounds everywhere](goal). -/
lemma att_overlap_iff_bounded_ratio_versions (μX : Measure X)
    (p : X × (Bool × Bool) → ℝ) (hp : Measurable p) (c : ℝ)
    (hc : Assumptions.AttConstant c) :
    AttAnchorOverlapAE μX p c ↔ AttBoundedRatioVersions μX p c := by
  let π := binaryPropensity (fun o => p (o.1.1,(o.1.2,o.2)))
  let a := binaryArmMean (fun o => p (o.1.1,(o.1.2,o.2)))
  have hs (d y : Bool) : Measurable (fun x => p (x,(d,y))) :=
    hp.comp (measurable_id.prodMk measurable_const)
  have hπ : Measurable π := ((hs true false).add (hs true true)).div
    (((hs false false).add (hs false true)).add ((hs true false).add (hs true true)))
  have ha (d : Bool) : Measurable (a d) :=
    (hs d true).div ((hs d false).add (hs d true))
  have hclip (v : ℝ) : c ≤ max c (min (1-c) v) ∧ max c (min (1-c) v) ≤ 1-c :=
    ⟨le_max_left _ _,max_le (by linarith [hc.2]) (min_le_left _ _)⟩
  constructor
  · intro hAE
    refine ⟨fun x => max c (min (1-c) (π x)),
      fun d x => max c (min (1-c) (a d x)),
      measurable_const.max (measurable_const.min hπ),
      fun d => measurable_const.max (measurable_const.min (ha d)),
      fun x => hclip (π x),fun d x => hclip (a d x),?_,?_⟩
    · filter_upwards [hAE] with x hx
      exact (by rw [min_eq_right hx.1.2,max_eq_right hx.1.1])
    · intro d
      filter_upwards [hAE] with x hx
      have hd : c ≤ a d x ∧ a d x ≤ 1-c := by cases d; exact hx.2.1; exact hx.2.2
      rw [min_eq_right hd.2,max_eq_right hd.1]
  · rintro ⟨m,g,_hm,_hg,hm,hg,hmAE,hgAE⟩
    filter_upwards [hmAE,hgAE false,hgAE true] with x hx h0 h1
    exact ⟨by simpa only [hx] using hm x,
      by simpa only [h0] using hg false x,by simpa only [h1] using hg true x⟩

end Papers.GeneralFunctional.LateF4CausalRepair


namespace Papers.GeneralFunctional.LateF4CausalRepair
variable {X : Type*} [MeasurableSpace X]

/-- [Every real function of the two binary observation coordinates is integrable under any probability law](goal), even when it also has a covariate coordinate. -/
lemma att_finite_observation_integrable (P : ProbabilityMeasure (X × (Bool × Bool)))
    (H : Bool × Bool → ℝ) :
    Integrable (fun o : X × (Bool × Bool) => H o.2) (P : Measure (X × (Bool × Bool))) := by
  have hmeas : Measurable (fun o : X × (Bool × Bool) => H o.2) :=
    (measurable_of_countable H).comp measurable_snd
  apply Integrable.of_bound hmeas.aestronglyMeasurable (∑ dy : Bool × Bool, |H dy|)
  exact ae_of_all _ fun o => by
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (fun dy _ => abs_nonneg (H dy)) (Finset.mem_univ o.2)

/-- If [p represents the observed joint law under the binary product reference](hyp:hp), [the actual conditional treatment probability equals the raw propensity ratio almost everywhere under that observed law](goal). No overlap condition is required for this identity. -/
lemma att_sourcePropensity_eq_raw (μX : Measure X) [SigmaFinite μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (p : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P p) :
    sourcePropensity (P : Measure (X × (Bool × Bool))) Prod.fst (fun o => o.2.1) =ᵐ[(P : Measure (X × (Bool × Bool)))]
      fun o => binaryPropensity (fun z => p (z.1.1,(z.1.2,z.2))) o.1 := by
  have h := GeneralUpperBiasComponents.density_condExp_ratio μX
    (Measure.count : Measure (Bool × Bool)) P p
    (fun o => if o.2.1 then (1:ℝ) else 0) hp
    (att_finite_observation_integrable P (fun dy => if dy.1 then (1:ℝ) else 0))
  have hn (x : X) :
      (∫ dy : Bool × Bool, (if dy.1 then (1:ℝ) else 0)*p (x,dy) ∂Measure.count) =
        p (x,(true,false))+p (x,(true,true)) := by
    simp [integral_count,Fintype.sum_prod_type,Fintype.univ_bool,add_comm]
  filter_upwards [h] with o ho
  simpa only [sourcePropensity,hn,AttScoreComponents.joint_marginal_formula,
    binaryPropensity,binaryCovariateMass,binaryTreatmentMass,add_assoc] using ho

/-- For [a represented observed joint law](hyp:hp), [its actual conditional arm mean equals the raw arm-density ratio almost everywhere under the law](goal), with total real division handling an arm of zero conditional mass. -/
lemma att_sourceArmMean_eq_raw (μX : Measure X) [SigmaFinite μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (p : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P p)
    (d : Bool) :
    sourceArmMean (P : Measure (X × (Bool × Bool))) Prod.fst
      (fun o => o.2.1) (fun o => if o.2.2 then (1:ℝ) else 0) d =ᵐ[(P : Measure (X × (Bool × Bool)))]
      fun o => binaryArmMean (fun z => p (z.1.1,(z.1.2,z.2))) d o.1 := by
  let FN : X × (Bool × Bool) → ℝ :=
    fun o => if o.2.1=d then (if o.2.2 then 1 else 0) else 0
  let FD : X × (Bool × Bool) → ℝ := fun o => if o.2.1=d then 1 else 0
  have hn := GeneralUpperBiasComponents.density_condExp_ratio μX
    (Measure.count : Measure (Bool × Bool)) P p FN hp
      (att_finite_observation_integrable P (fun dy => if dy.1=d then (if dy.2 then 1 else 0) else 0))
  have hd := GeneralUpperBiasComponents.density_condExp_ratio μX
    (Measure.count : Measure (Bool × Bool)) P p FD hp
      (att_finite_observation_integrable P (fun dy => if dy.1=d then 1 else 0))
  have hNum (x : X) : (∫ dy : Bool × Bool, FN (x,dy)*p (x,dy) ∂Measure.count)=p (x,(d,true)) := by
    cases d <;> simp [FN,integral_count,Fintype.sum_prod_type,Fintype.univ_bool]
  have hDen (x : X) : (∫ dy : Bool × Bool, FD (x,dy)*p (x,dy) ∂Measure.count)=
      p (x,(d,false))+p (x,(d,true)) := by
    cases d <;> simp [FD,integral_count,Fintype.sum_prod_type,Fintype.univ_bool,add_comm]
  have hMass : ∀ᵐ o ∂(P : Measure (X × (Bool × Bool))),
      0 < marginalDensity (Measure.count : Measure (Bool × Bool)) p o.1 :=
    ae_of_ae_map measurable_fst.aemeasurable
      (GeneralUpperBiasComponents.marginal_density_positive μX
        (Measure.count : Measure (Bool × Bool)) P p hp)
  filter_upwards [hn,hd,hMass] with o hoN hoD hoM
  change ((P : Measure (X × (Bool × Bool)))[FN |
    MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace X)]) o /
    ((P : Measure (X × (Bool × Bool)))[FD |
    MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace X)]) o = _
  rw [hoN,hoD,hNum,hDen]
  change (p (o.1,(d,true))/marginalDensity Measure.count p o.1)/
    ((p (o.1,(d,false))+p (o.1,(d,true)))/marginalDensity Measure.count p o.1)=
      p (o.1,(d,true))/(p (o.1,(d,false))+p (o.1,(d,true)))
  by_cases hArm : p (o.1,(d,false))+p (o.1,(d,true))=0
  · simp only [hArm,zero_div,div_zero]
  · field_simp [hoM.ne',hArm]

/-- If [p represents the observed law](hyp:hp) and [its covariate mass is positive reference-almost-everywhere](hyp:hMass), [the actual covariate marginal and the reference measure are mutually absolutely continuous](goal). -/
lemma att_reference_marginal_equivalent (μX : Measure X) [SigmaFinite μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (p : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P p)
    (hMass : ∀ᵐ x ∂μX, 0 < attMass p x) :
    (trainingMarginal P : Measure X) ≪ μX ∧ μX ≪ (trainingMarginal P : Measure X) := by
  have hm := GeneralUpperBiasComponents.marginal_represents μX
    (Measure.count : Measure (Bool × Bool)) P p hp
  constructor
  · rw [←hm.2.2]
    exact withDensity_absolutelyContinuous _ _
  · rw [←hm.2.2]
    apply withDensity_absolutelyContinuous' hm.1.ennreal_ofReal.aemeasurable
    filter_upwards [hMass] with x hx
    apply ne_of_gt
    apply ENNReal.ofReal_pos.mpr
    simpa only [AttScoreComponents.joint_marginal_formula,attMass] using hx

/-- Under [density representation](hyp:hp) and [positive covariate mass almost everywhere](hyp:hMass), [two measurable covariate functions](hyp:hf,hg) [agree reference-almost-everywhere exactly when their pullbacks agree almost everywhere under the observed law](goal). -/
lemma att_pullback_ae_iff (μX : Measure X) [SigmaFinite μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (p : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P p)
    (hMass : ∀ᵐ x ∂μX, 0 < attMass p x)
    (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g) :
    f =ᵐ[μX] g ↔ (fun o : X × (Bool × Bool) => f o.1) =ᵐ[(P : Measure (X × (Bool × Bool)))] fun o => g o.1 := by
  obtain ⟨hForward,hReverse⟩ := att_reference_marginal_equivalent μX P p hp hMass
  constructor
  · intro h
    exact ae_of_ae_map measurable_fst.aemeasurable (h.filter_mono hForward.ae_le)
  · intro h
    have hCov : f =ᵐ[(trainingMarginal P : Measure X)] g :=
      (ae_map_iff measurable_fst.aemeasurable (measurableSet_eq_fun hf hg)).mpr h
    exact hCov.filter_mono hReverse.ae_le

-- @node: ass:att-anchor-overlap
/-- For [an observed law with covariates in X and binary treatment and response](hyp:X,P), [actual conditional overlap with margin c](hyp:c) means [there exist bounded conditional versions](goal) with [a measurable propensity](step:1), [measurable means for both arms](step:2), [propensity bounds between c and 1−c everywhere](step:3), [the same bounds for both arm means](step:4), [a propensity pullback equal to the actual conditional treatment probability almost everywhere](step:5), and [arm-mean pullbacks equal to the actual conditional arm means almost everywhere](step:6). -/
def AttActualConditionalVersions (P : ProbabilityMeasure (X × (Bool × Bool))) (c : ℝ) : Prop :=
  ∃ m : X → ℝ, ∃ g : Bool → X → ℝ,
    Measurable m ∧ (∀ d, Measurable (g d)) ∧
    (∀ x, c ≤ m x ∧ m x ≤ 1-c) ∧ (∀ d x, c ≤ g d x ∧ g d x ≤ 1-c) ∧
    sourcePropensity (P : Measure (X × (Bool × Bool))) Prod.fst (fun o => o.2.1) =ᵐ[(P : Measure (X × (Bool × Bool)))]
      (fun o => m o.1) ∧
    ∀ d, sourceArmMean (P : Measure (X × (Bool × Bool))) Prod.fst
      (fun o => o.2.1) (fun o => if o.2.2 then (1:ℝ) else 0) d =ᵐ[(P : Measure (X × (Bool × Bool)))] fun o => g d o.1

/-- When [p represents the observed law](hyp:hp) and [its covariate mass is positive almost everywhere](hyp:hMass), [existence of globally bounded measurable versions of its raw ratios is equivalent to existence of equally bounded actual conditional propensity and arm-mean versions](goal). -/
lemma att_ratio_versions_iff_actual_conditional_versions (μX : Measure X) [SigmaFinite μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (p : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P p)
    (hMass : ∀ᵐ x ∂μX, 0 < attMass p x) (c : ℝ) :
    AttBoundedRatioVersions μX p c ↔ AttActualConditionalVersions P c := by
  have hs (d y : Bool) : Measurable (fun x => p (x,(d,y))) :=
    hp.1.comp (measurable_id.prodMk measurable_const)
  have hπ : Measurable (binaryPropensity (fun z => p (z.1.1,(z.1.2,z.2)))) :=
    ((hs true false).add (hs true true)).div
      (((hs false false).add (hs false true)).add ((hs true false).add (hs true true)))
  have ha (d : Bool) : Measurable (binaryArmMean (fun z => p (z.1.1,(z.1.2,z.2))) d) :=
    (hs d true).div ((hs d false).add (hs d true))
  constructor
  · rintro ⟨m,g,hm,hg,hmB,hgB,hmAE,hgAE⟩
    refine ⟨m,g,hm,hg,hmB,hgB,?_,?_⟩
    · exact (att_sourcePropensity_eq_raw μX P p hp).trans
        ((att_pullback_ae_iff μX P p hp hMass _ _ hπ hm).mp hmAE)
    · intro d
      exact (att_sourceArmMean_eq_raw μX P p hp d).trans
        ((att_pullback_ae_iff μX P p hp hMass _ _ (ha d) (hg d)).mp (hgAE d))
  · rintro ⟨m,g,hm,hg,hmB,hgB,hmAE,hgAE⟩
    refine ⟨m,g,hm,hg,hmB,hgB,?_,?_⟩
    · apply (att_pullback_ae_iff μX P p hp hMass _ _ hπ hm).mpr
      exact (att_sourcePropensity_eq_raw μX P p hp).symm.trans hmAE
    · intro d
      apply (att_pullback_ae_iff μX P p hp hMass _ _ (ha d) (hg d)).mpr
      exact (att_sourceArmMean_eq_raw μX P p hp d).symm.trans (hgAE d)

/-- For [a represented observed law](hyp:hp), [positive covariate mass almost everywhere](hyp:hMass), and [an interior overlap margin](hyp:hc), [raw overlap almost everywhere is equivalent to the existence of actual conditional propensity and both arm-mean versions bounded everywhere by the same margin](goal). -/
lemma att_overlap_iff_actual_conditional_versions (μX : Measure X) [SigmaFinite μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (p : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P p)
    (hMass : ∀ᵐ x ∂μX, 0 < attMass p x) (c : ℝ) (hc : Assumptions.AttConstant c) :
    AttAnchorOverlapAE μX p c ↔ AttActualConditionalVersions P c :=
  (att_overlap_iff_bounded_ratio_versions μX p hp.1 c hc).trans
    (att_ratio_versions_iff_actual_conditional_versions μX P p hp hMass c)

end Papers.GeneralFunctional.LateF4CausalRepair

namespace Papers.GeneralFunctional.LateF4CausalRepair
/-- Suppose [the anchor is represented by its density](hyp:hp), [c is an interior margin](hyp:hc), [its actual conditional propensity and both means admit globally bounded versions](hyp:hoverlap), [its treated-covariate law has the chosen density](hyp:_hqWitness), [the marginal bounds hold](hyp:hb), [the reference admits uniform slicing](hyp:hnondeg), [the quantile level is admissible](hyp:hξ), [the radius floor is positive](hyp:hfloor), and [the locality radius is positive](hyp:hr). Then [a same-law anchor density preserves the local law class and realizes the complete ATT framework and both lower rates](goal). -/
theorem SourceAttConditionalVersion (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure (S × (Bool × Bool))) (phat : S × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat phat)
    (c l u ξ cmin : ℝ) (hc : Assumptions.AttConstant c)
    (hoverlap : AttActualConditionalVersions Phat c)
    (qWitness : S → ℝ)
    (_hqWitness : RepresentsDensity μX (attTargetLaw Phat) qWitness)
    (hb : Assumptions.AttAnchorMarginalBounds
      (fun o => phat (o.1.1, (o.1.2, o.2)))
      qWitness l u)
    (hnondeg : CompactUniformReferenceComponents.SourceAttSlicingNondegeneracy S μX)
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hfloor : 0 < cmin)
    (r : ℝ) (hr : 0 < r) :
    ∃ pNice : S × (Bool × Bool) → ℝ,
    RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat pNice ∧
    pNice =ᵐ[μX.prod (Measure.count : Measure (Bool × Bool))] phat ∧
    (∀ r' lo hi : ℝ,
      applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
        (fun _ => True) pNice r' lo hi =
      applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
        (fun _ => True) phat r' lo hi) ∧
    let μ := μX.prod (Measure.count : Measure (Bool × Bool))
    let p := anchoredApplicationDensity μ (fun _ => True) Phat pNice
    let q := applicationDensity μX (fun _ => True)
    let laws := applicationLawClass μ (fun _ => True) pNice r (l * c ^ 2 / 2) (2 * u)
    let model := coupledApplicationClass laws attTargetLaw
    let γ := fun P x => p P (x, (false, true)) / (p P (x, (false, false)) + p P (x, (false, true)))
    let α := fun P Q x => q Q x / (p P (x, (false, false)) + p P (x, (false, true)))
    let χ := fun P (Q : ProbabilityMeasure S) => ∫ x, γ P x ∂(Q : Measure S)
    let θ := fun (P : ProbabilityMeasure (S × (Bool × Bool))) (_Q : ProbabilityMeasure S) =>
      (∫ o, (if o.2.2 then (1 : ℝ) else 0) ∂
        (((P : Measure (S × (Bool × Bool))) {o | o.2.1 = true})⁻¹ •
          (P : Measure (S × (Bool × Bool))).restrict {o | o.2.1 = true})) -
        χ P (attTargetLaw P)
    let plift := absentPresentation μX (Measure.count : Measure (Bool × Bool))
      (fun _ => True) Phat pNice
    let qlift := applicationDensity (μX.prod absentReference) (fun _ => True)
    let mlift := absentModel laws attTargetLaw
    let χlift := fun P Q => Definitions.CsTargetFunctional (fun z h => h z)
      (fun R => Definitions.selectedGamma attGammaSlice (plift R)) P Q
    ApplicationFramework μX absentReference (Measure.count : Measure (Bool × Bool))
      {h | ∀ o, l * c ^ 2 / 2 ≤ h o ∧ h o ≤ 2 * u} mlift
      (liftAbsentLaw Phat) (liftAbsentTarget (attTargetLaw Phat)) plift qlift
      attGammaSlice attAlphaSlice (fun z h => h z)
      (fun o a => (if o.2.1 then 0 else 1) * ((if o.2.2 then 1 else 0) - a)) χlift false ∧
    ConcreteLowerRate χ γ α model Phat (attTargetLaw Phat) ξ cmin
      ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false ∧
    ConcreteLowerRate θ γ α model Phat (attTargetLaw Phat) ξ cmin
      ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false := by
  have hMass : ∀ᵐ x ∂μX, 0 < attMass phat x := ae_of_all _ fun x => by
    have h := hb.1.trans_le (hb.2.2 x).1
    simpa only [attMass,binaryCovariateMass,binaryTreatmentMass,add_assoc] using h
  have hAE := (att_overlap_iff_actual_conditional_versions μX Phat phat hp hMass c hc).mpr hoverlap
  exact SourceAttAEVersion K S μX Phat phat hp c l u ξ cmin hc hAE
    qWitness _hqWitness hb hnondeg hξ hfloor r hr

/-- Under [anchor density representation](hyp:hp), [an interior margin](hyp:hc), [bounded actual conditional propensity and both arm-mean versions](hyp:hoverlap), [the represented treated-covariate density](hyp:_hqWitness), [marginal bounds](hyp:hb), [uniform-reference slicing](hyp:hnondeg), [an admissible quantile level](hyp:hξ), [a positive radius floor](hyp:hfloor), and [a positive locality radius](hyp:hr), [the original raw-anchor fitted classes satisfy both the control-target and ATT lower rates](goal). -/
theorem SourceAttConditionalRates (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure (S × (Bool × Bool))) (phat : S × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat phat)
    (c l u ξ cmin : ℝ) (hc : Assumptions.AttConstant c)
    (hoverlap : AttActualConditionalVersions Phat c)
    (qWitness : S → ℝ)
    (_hqWitness : RepresentsDensity μX (attTargetLaw Phat) qWitness)
    (hb : Assumptions.AttAnchorMarginalBounds
      (fun o => phat (o.1.1, (o.1.2, o.2)))
      qWitness l u)
    (hnondeg : CompactUniformReferenceComponents.SourceAttSlicingNondegeneracy S μX)
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hfloor : 0 < cmin)
    (r : ℝ) (hr : 0 < r) :
    let μ := μX.prod (Measure.count : Measure (Bool × Bool))
    let p := anchoredApplicationDensity μ (fun _ => True) Phat phat
    let q := applicationDensity μX (fun _ => True)
    let laws := applicationLawClass μ (fun _ => True) phat r (l * c ^ 2 / 2) (2 * u)
    let model := coupledApplicationClass laws attTargetLaw
    let γ := fun P x => p P (x, (false, true)) / (p P (x, (false, false)) + p P (x, (false, true)))
    let α := fun P Q x => q Q x / (p P (x, (false, false)) + p P (x, (false, true)))
    let χ := fun P (Q : ProbabilityMeasure S) => ∫ x, γ P x ∂(Q : Measure S)
    let θ := fun (P : ProbabilityMeasure (S × (Bool × Bool))) (_Q : ProbabilityMeasure S) =>
      (∫ o, (if o.2.2 then (1 : ℝ) else 0) ∂
        (((P : Measure (S × (Bool × Bool))) {o | o.2.1 = true})⁻¹ •
          (P : Measure (S × (Bool × Bool))).restrict {o | o.2.1 = true})) -
        χ P (attTargetLaw P)
    ConcreteLowerRate χ γ α model Phat (attTargetLaw Phat) ξ cmin
      ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false ∧
    ConcreteLowerRate θ γ α model Phat (attTargetLaw Phat) ξ cmin
      ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false := by
  have hMass : ∀ᵐ x ∂μX, 0 < attMass phat x := ae_of_all _ fun x => by
    have h := hb.1.trans_le (hb.2.2 x).1
    simpa only [attMass,binaryCovariateMass,binaryTreatmentMass,add_assoc] using h
  have hAE := (att_overlap_iff_actual_conditional_versions μX Phat phat hp hMass c hc).mpr hoverlap
  exact SourceAttAEOriginalRates K S μX Phat phat hp c l u ξ cmin hc hAE
    qWitness _hqWitness hb hnondeg hξ hfloor r hr

end Papers.GeneralFunctional.LateF4CausalRepair


namespace Papers.GeneralFunctional.LateF4CausalRepair


-- @node: thm:att
/-- Given [anchor density representation](hyp:hp), [an overlap margin strictly between zero and one half](hyp:hc), [bounded actual conditional propensity and both arm-mean versions](hyp:hoverlap), [a represented treated-covariate density](hyp:_hqWitness), [positive marginal bounds](hyp:hb), [uniform-reference slicing](hyp:hnondeg), [an admissible quantile level](hyp:hξ), [a positive radius floor](hyp:hfloor), and [any positive locality radius](hyp:hr), [the complete ATT framework holds on a same-law bounded density version and both original statistical lower rates hold for the literal original-anchor fitted classes](goal). The framework includes its feasible invariant directions and mixed-bias conditions. -/
theorem SourceAttConditionalComplete (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure (S × (Bool × Bool))) (phat : S × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat phat)
    (c l u ξ cmin : ℝ) (hc : Assumptions.AttConstant c)
    (hoverlap : AttActualConditionalVersions Phat c)
    (qWitness : S → ℝ)
    (_hqWitness : RepresentsDensity μX (attTargetLaw Phat) qWitness)
    (hb : Assumptions.AttAnchorMarginalBounds
      (fun o => phat (o.1.1, (o.1.2, o.2)))
      qWitness l u)
    (hnondeg : CompactUniformReferenceComponents.SourceAttSlicingNondegeneracy S μX)
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hfloor : 0 < cmin)
    (r : ℝ) (hr : 0 < r) :
    (
    ∃ pNice : S × (Bool × Bool) → ℝ,
    RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat pNice ∧
    pNice =ᵐ[μX.prod (Measure.count : Measure (Bool × Bool))] phat ∧
    (∀ r' lo hi : ℝ,
      applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
        (fun _ => True) pNice r' lo hi =
      applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
        (fun _ => True) phat r' lo hi) ∧
    let μ := μX.prod (Measure.count : Measure (Bool × Bool))
    let p := anchoredApplicationDensity μ (fun _ => True) Phat pNice
    let q := applicationDensity μX (fun _ => True)
    let laws := applicationLawClass μ (fun _ => True) pNice r (l * c ^ 2 / 2) (2 * u)
    let model := coupledApplicationClass laws attTargetLaw
    let γ := fun P x => p P (x, (false, true)) / (p P (x, (false, false)) + p P (x, (false, true)))
    let α := fun P Q x => q Q x / (p P (x, (false, false)) + p P (x, (false, true)))
    let χ := fun P (Q : ProbabilityMeasure S) => ∫ x, γ P x ∂(Q : Measure S)
    let θ := fun (P : ProbabilityMeasure (S × (Bool × Bool))) (_Q : ProbabilityMeasure S) =>
      (∫ o, (if o.2.2 then (1 : ℝ) else 0) ∂
        (((P : Measure (S × (Bool × Bool))) {o | o.2.1 = true})⁻¹ •
          (P : Measure (S × (Bool × Bool))).restrict {o | o.2.1 = true})) -
        χ P (attTargetLaw P)
    let plift := absentPresentation μX (Measure.count : Measure (Bool × Bool))
      (fun _ => True) Phat pNice
    let qlift := applicationDensity (μX.prod absentReference) (fun _ => True)
    let mlift := absentModel laws attTargetLaw
    let χlift := fun P Q => Definitions.CsTargetFunctional (fun z h => h z)
      (fun R => Definitions.selectedGamma attGammaSlice (plift R)) P Q
    ApplicationFramework μX absentReference (Measure.count : Measure (Bool × Bool))
      {h | ∀ o, l * c ^ 2 / 2 ≤ h o ∧ h o ≤ 2 * u} mlift
      (liftAbsentLaw Phat) (liftAbsentTarget (attTargetLaw Phat)) plift qlift
      attGammaSlice attAlphaSlice (fun z h => h z)
      (fun o a => (if o.2.1 then 0 else 1) * ((if o.2.2 then 1 else 0) - a)) χlift false ∧
    ConcreteLowerRate χ γ α model Phat (attTargetLaw Phat) ξ cmin
      ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false ∧
    ConcreteLowerRate θ γ α model Phat (attTargetLaw Phat) ξ cmin
      ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false
    ) ∧ (
    let μ := μX.prod (Measure.count : Measure (Bool × Bool))
    let p := anchoredApplicationDensity μ (fun _ => True) Phat phat
    let q := applicationDensity μX (fun _ => True)
    let laws := applicationLawClass μ (fun _ => True) phat r (l * c ^ 2 / 2) (2 * u)
    let model := coupledApplicationClass laws attTargetLaw
    let γ := fun P x => p P (x, (false, true)) / (p P (x, (false, false)) + p P (x, (false, true)))
    let α := fun P Q x => q Q x / (p P (x, (false, false)) + p P (x, (false, true)))
    let χ := fun P (Q : ProbabilityMeasure S) => ∫ x, γ P x ∂(Q : Measure S)
    let θ := fun (P : ProbabilityMeasure (S × (Bool × Bool))) (_Q : ProbabilityMeasure S) =>
      (∫ o, (if o.2.2 then (1 : ℝ) else 0) ∂
        (((P : Measure (S × (Bool × Bool))) {o | o.2.1 = true})⁻¹ •
          (P : Measure (S × (Bool × Bool))).restrict {o | o.2.1 = true})) -
        χ P (attTargetLaw P)
    ConcreteLowerRate χ γ α model Phat (attTargetLaw Phat) ξ cmin
      ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false ∧
    ConcreteLowerRate θ γ α model Phat (attTargetLaw Phat) ξ cmin
      ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false
    ) := by
  exact ⟨SourceAttConditionalVersion K S μX Phat phat hp c l u ξ cmin hc hoverlap
      qWitness _hqWitness hb hnondeg hξ hfloor r hr,
    SourceAttConditionalRates K S μX Phat phat hp c l u ξ cmin hc hoverlap
      qWitness _hqWitness hb hnondeg hξ hfloor r hr⟩

end Papers.GeneralFunctional.LateF4CausalRepair

end LateF4AttConditionalComplete


/-! Continuous-extension lower and differential backend. Checked declarations are
assembled once below; old raw-domain and upper proofs remain available. -/

section VerifiedRieszCompute39Packet
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

/-!
OWNED UNCOMPILED step-one substrate. No source tags, canonical edits or claim
that an arbitrary raw target outside its moment domain equals this extension.
Native checking requires Root's separate exclusive grant.
-/

namespace Papers.GeneralFunctional.RieszTrueDomainExtensionRepair

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- For [the training and target laws](hyp:P,Q), [the auxiliary weight](hyp:α),
[the target representer](hyp:νm), [the score-derivative version](hyp:νρ),
[the moment map](hyp:m₁), and [its raw domain](hyp:H), [the extension Riesz core](goal)
records [a dense linear population-L² domain](step:1), [moment linearity on that
domain](step:2), [measurability of the score derivative](step:3),
[its almost-everywhere nonvanishing](step:4), [the negative auxiliary quotient](step:5),
and [a square-integrable representer of a bounded functional agreeing with the
domain moments](step:6). -/
structure SourceRieszExtensionCoreAt
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (α νm νρ : Z → ℝ) (m₁ : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ)) : Prop where
  dense : Assumptions.IsDenseFunctionDomain P H
  linear : ∀ z, LinearOnDomain H (m₁ z)
  derivative_measurable : Measurable νρ
  derivative_nonzero : ∀ᵐ z ∂(trainingMarginal P : Measure Z), νρ z ≠ 0
  auxiliary_quotient : ∀ᵐ z ∂(trainingMarginal P : Measure Z), α z = -νm z / νρ z
  representation : ∃ _hν : MemLp νm 2 (trainingMarginal P : Measure Z),
    ∃ L : StrongDual ℝ (PopulationL2 P),
      (∀ v : PopulationL2 P, L v =
        ∫ z, (v : Z → ℝ) z * νm z ∂(trainingMarginal P : Measure Z)) ∧
      (∀ f ∈ H, ∃ hf : MemLp f 2 (trainingMarginal P : Measure Z),
        L (hf.toLp f) = ∫ z, m₁ z f ∂(Q : Measure Z))

/-- The [extension Riesz core](hyp:hCore) and [absolute integrability of every
on-domain target moment](hyp:hInt) [supply a certificate for the existing
continuous integrated-moment extension on the full population L² space](goal). -/
lemma SourceRieszExtensionCoreAt.moment_exists
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (α νm νρ : Z → ℝ) (m₁ : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ))
    (hCore : SourceRieszExtensionCoreAt P Q α νm νρ m₁ H)
    (hInt : ∀ f ∈ H, Integrable (fun z => m₁ z f) (Q : Measure Z)) :
    ∃ L : StrongDual ℝ (PopulationL2 P),
      RieszMomentComponents.IsTargetMomentExtension P Q m₁ H L := by
  obtain ⟨_hν,L,_hPair,hAgree⟩ := hCore.representation
  refine ⟨L,hCore.dense,hInt,?_⟩
  intro f hf hLp
  obtain ⟨_hLp',hEq⟩ := hAgree f hf
  exact hEq

/-- For [the training and target laws](hyp:P,Q), [the moment map and raw
domain](hyp:m₁,H), [an existing continuous moment-extension certificate](hyp:hExtension),
and [an actual population-L² nuisance class](hyp:γ), [the extended target](goal)
is that certified functional evaluated on the nuisance class. -/
noncomputable def extendedTarget
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (m₁ : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ))
    (hExtension : ∃ L : StrongDual ℝ (PopulationL2 P),
      RieszMomentComponents.IsTargetMomentExtension P Q m₁ H L)
    (γ : PopulationL2 P) : ℝ :=
  RieszMomentComponents.momentExtension P Q m₁ H hExtension γ

-- keep: Exported raw-domain compatibility theorem retained for source-reading
-- compatibility and the exact canonical axiom audit; no current production caller is
-- claimed.
/-- If [the continuous integrated extension exists](hyp:hExtension), [the raw
nuisance belongs to its moment domain](hyp:hγ), and [it represents a population-L²
class](hyp:hγLp), [the extended target at that class equals the original raw
target-moment integral](goal). -/
lemma extendedTarget_eq_raw_on_domain
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (m₁ : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ))
    (hExtension : ∃ L : StrongDual ℝ (PopulationL2 P),
      RieszMomentComponents.IsTargetMomentExtension P Q m₁ H L)
    (γ : Z → ℝ) (hγ : γ ∈ H)
    (hγLp : MemLp γ 2 (trainingMarginal P : Measure Z)) :
    extendedTarget P Q m₁ H hExtension (hγLp.toLp γ) =
      ∫ z, m₁ z γ ∂(Q : Measure Z) := by
  exact (RieszMomentComponents.chosen_extension_certified P Q m₁ H hExtension).2.2
    γ hγ hγLp

/-- If [the representer has finite population L² norm](hyp:hν) and [the bounded
linear functional equals its population pairing on every L² class](hyp:hPair),
then [the representer times the difference of any two L² nuisance classes is
integrable, and its integral equals the difference of their functional values](goal). -/
lemma population_riesz_difference
    (P : ProbabilityMeasure (Z × W))
    (νm : Z → ℝ) (hν : MemLp νm 2 (trainingMarginal P : Measure Z))
    (L : StrongDual ℝ (PopulationL2 P))
    (hPair : ∀ v : PopulationL2 P, L v =
      ∫ z, (v : Z → ℝ) z * νm z ∂(trainingMarginal P : Measure Z))
    (γ g : PopulationL2 P) :
    Integrable (fun z => νm z * (g z - γ z)) (trainingMarginal P : Measure Z) ∧
      L g - L γ =
        ∫ z, νm z * (g z - γ z) ∂(trainingMarginal P : Measure Z) := by
  refine ⟨hν.integrable_mul ((Lp.memLp g).sub (Lp.memLp γ)),?_⟩
  calc
    L g - L γ = L (g - γ) := (L.map_sub g γ).symm
    _ = ∫ z, ((g - γ : PopulationL2 P) : Z → ℝ) z * νm z
        ∂(trainingMarginal P : Measure Z) := hPair (g - γ)
    _ = ∫ z, νm z * (g z - γ z)
        ∂(trainingMarginal P : Measure Z) := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub g γ] with z hz
      rw [hz]
      simp only [Pi.sub_apply]
      ring

-- keep: Saved declaration population_riesz_correction retained for earlier verified
-- endpoint/API comparison under the explicit old-proof preservation instruction; no
-- current production caller is claimed.
/-- Assume [a square-integrable representer](hyp:hν), [its pairing identity with
the bounded functional](hyp:hPair), [the negative representer coefficient
identity](hyp:hCoefficient), and [a mean equal to the score-derivative coefficient
times the nuisance difference](hyp:hMean).
Then [the auxiliary-weighted mean is integrable and corrects the comparison
functional value to the true functional value](goal). -/
lemma population_riesz_correction
    (P : ProbabilityMeasure (Z × W))
    (α νm νρ βg : Z → ℝ)
    (hν : MemLp νm 2 (trainingMarginal P : Measure Z))
    (L : StrongDual ℝ (PopulationL2 P))
    (hPair : ∀ v : PopulationL2 P, L v =
      ∫ z, (v : Z → ℝ) z * νm z ∂(trainingMarginal P : Measure Z))
    (γ g : PopulationL2 P)
    (hCoefficient : ∀ᵐ z ∂(trainingMarginal P : Measure Z), α z * νρ z = -νm z)
    (hMean : βg =ᵐ[(trainingMarginal P : Measure Z)]
      (fun z => νρ z * (g z - γ z))) :
    Integrable (fun z => α z * βg z) (trainingMarginal P : Measure Z) ∧
      L γ = L g + ∫ z, α z * βg z ∂(trainingMarginal P : Measure Z) := by
  have hDifference := population_riesz_difference P νm hν L hPair γ g
  have hProduct : (fun z => α z * βg z) =ᵐ[(trainingMarginal P : Measure Z)]
      -(fun z => νm z * (g z - γ z)) := by
    filter_upwards [hMean,hCoefficient] with z hzMean hzCoefficient
    change α z * βg z = -(νm z * (g z - γ z))
    rw [hzMean,← mul_assoc,hzCoefficient]
    ring
  refine ⟨hDifference.1.neg.congr hProduct.symm,?_⟩
  have hIntegral :
      (∫ z, α z * βg z ∂(trainingMarginal P : Measure Z)) =
        -(∫ z, νm z * (g z - γ z) ∂(trainingMarginal P : Measure Z)) := by
    rw [integral_congr_ae hProduct]
    exact integral_neg _
  rw [hIntegral]
  linarith [hDifference.2]

end Papers.GeneralFunctional.RieszTrueDomainExtensionRepair



namespace Papers.GeneralFunctional.RieszExtensionCalculusRepair
open ProbabilityTheory
open RieszTrueDomainExtensionRepair

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- For [the model](hyp:model), [the fixed conditional kernels](hyp:κ),
[the actual raw regression versions](hyp:γ), [the auxiliary and target representer
families](hyp:α,νm), [the score derivatives](hyp:νρ), [the moment and score maps](hyp:m₁,ρ),
and [the moment domain](hyp:H), [the weak fixed-kernel family](goal) retains the
extension core and the original disintegration and local score-derivative obligations. -/
def WeakFixedKernelRieszObjects
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (νρ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ)
    (H : Set (Z → ℝ)) : Prop :=
  ∀ PQ ∈ model,
    SourceRieszExtensionCoreAt PQ.1 PQ.2 (α PQ.1 PQ.2) (νm PQ.1 PQ.2)
      (νρ PQ.1) m₁ H ∧
    IsMarkovKernel (κ PQ.1) ∧
    (trainingMarginal PQ.1 : Measure Z).compProd (κ PQ.1) = (PQ.1 : Measure (Z × W)) ∧
    ∀ᵐ z ∂(trainingMarginal PQ.1 : Measure Z),
      (∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Ioo (-δ) δ,
        Integrable (fun w => ρ (z,w) (γ PQ.1 z+a)) (κ PQ.1 z)) ∧
      HasDerivAt (fun a => ∫ w, ρ (z,w) (γ PQ.1 z+a) ∂κ PQ.1 z) (νρ PQ.1 z) 0

-- keep: Saved declaration moment_integrability_of_expectations retained for earlier
-- verified endpoint/API comparison under the explicit old-proof preservation
-- instruction; no current production caller is claimed.
/-- The [existing expectation-integrability condition](hyp:hInt) [supplies
absolute integrability of all on-domain target moments at each admitted law pair](goal). -/
lemma moment_integrability_of_expectations
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ)
    (H : Set (Z → ℝ))
    (hInt : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ H) :
    ∀ PQ ∈ model, ∀ f ∈ H, Integrable (fun z => m₁ z f) (PQ.2 : Measure Z) := by
  intro PQ hPQ f hf
  exact ((hInt PQ hPQ).1 f hf).1

-- keep: Saved declaration local_population_domination_of_density_distance retained
-- for earlier verified endpoint/API comparison under the explicit old-proof
-- preservation instruction; no current production caller is claimed.
/-- A [represented anchor with positive lower density](hyp:hAnchor,hb₀,hLower)
and [a represented local law within that density-distance bound](hyp:hLocal,hDistance)
[give local population-marginal domination by twice the anchor marginal](goal). -/
lemma local_population_domination_of_density_distance
    (μZ : Measure Z) (μW : Measure W)
    (P₀ P : ProbabilityMeasure (Z × W)) (p₀ p : Z × W → ℝ)
    (hAnchor : RepresentsDensity (μZ.prod μW) P₀ p₀)
    (hLocal : RepresentsDensity (μZ.prod μW) P p)
    (b₀ : ℝ) (hb₀ : 0 < b₀)
    (hLower : ∀ᵐ o ∂μZ.prod μW, b₀ ≤ p₀ o)
    (hDistance : densityDistance (μZ.prod μW) p p₀ ≤ ENNReal.ofReal b₀) :
    (trainingMarginal P : Measure Z) ≤ (2 : ℝ≥0∞) • (trainingMarginal P₀ : Measure Z) := by
  exact Case1FeasibilityComponents.training_marginal_domination P₀ P
    (Case1FeasibilityComponents.measure_le_twice (μZ.prod μW) P₀ P p₀ p
      hAnchor hLocal b₀ hb₀ hLower hDistance)

/-- For [an actual local law family](hyp:model,P₀,Q₀) and [the target reference](hyp:μ),
[the local rectangle data](goal) record actual affine target densities and local
population domination on the entire selected closed rectangle. -/
structure LocalRieszLawRectangle
    (μ : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (P₀ : ProbabilityMeasure (Z × W)) (Q₀ : ProbabilityMeasure Z) where
  a : ℝ
  b : ℝ
  positive_a : 0 < a
  positive_b : 0 < b
  Ppath : ℝ → ℝ → ProbabilityMeasure (Z × W)
  Qpath : ℝ → ℝ → ProbabilityMeasure Z
  origin_P : Ppath 0 0 = P₀
  origin_Q : Qpath 0 0 = Q₀
  q₀ : Z → ℝ
  k₀ : Z → ℝ
  k₁ : Z → ℝ
  target_anchor : RepresentsDensity μ Q₀ q₀
  target_path : ∀ s t : ℝ, |s| ≤ a → |t| ≤ b →
    RepresentsDensity μ (Qpath s t) (Definitions.twoParameterDensity q₀ k₀ k₁ s t)
  in_model : ∀ s t : ℝ, |s| ≤ a → |t| ≤ b → (Ppath s t,Qpath s t) ∈ model
  population_domination : ∀ s t : ℝ, |s| ≤ a → |t| ≤ b →
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧
      (trainingMarginal (Ppath s t) : Measure Z) ≤ c • (trainingMarginal P₀ : Measure Z)

/-- The [actual local rectangle](hyp:R) [contains the original anchor law pair](goal). -/
lemma LocalRieszLawRectangle.anchor_mem
    (μ : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (P₀ : ProbabilityMeasure (Z × W)) (Q₀ : ProbabilityMeasure Z)
    (R : LocalRieszLawRectangle μ model P₀ Q₀) : (P₀,Q₀) ∈ model := by
  have h := R.in_model 0 0 (by simpa using R.positive_a.le) (by simpa using R.positive_b.le)
  simpa only [R.origin_P,R.origin_Q] using h

/-- For [the reference measure](hyp:μ), [the admitted model and anchor laws](hyp:model,P₀,Q₀), and [the actual local rectangle](hyp:R), [a point in its closed parameter domain](hyp:s,t,hs,ht) determines [a continuous linear transfer of anchor population-L² classes to the local population law](goal). The transfer keeps the same almost-everywhere representative under the finite marginal domination recorded by the rectangle. -/
noncomputable def LocalRieszLawRectangle.populationTransfer
    (μ : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (P₀ : ProbabilityMeasure (Z × W)) (Q₀ : ProbabilityMeasure Z)
    (R : LocalRieszLawRectangle μ model P₀ Q₀)
    (s t : ℝ) (hs : |s| ≤ R.a) (ht : |t| ≤ R.b) :
    PopulationL2 P₀ →L[ℝ] PopulationL2 (R.Ppath s t) :=
  let h := Classical.choose_spec (R.population_domination s t hs ht)
  Lp.LpToLpOfMeasureLeSMul h.1 h.2

/-- On [the actual local rectangle](hyp:R), at [an admitted parameter pair](hyp:s,t,hs,ht), [the anchor and local square-integrability witnesses](hyp:h₀,hLocal) [give the same raw function's class after population transfer](goal). -/
lemma LocalRieszLawRectangle.transfer_toLp
    (μ : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (P₀ : ProbabilityMeasure (Z × W)) (Q₀ : ProbabilityMeasure Z)
    (R : LocalRieszLawRectangle μ model P₀ Q₀)
    (s t : ℝ) (hs : |s| ≤ R.a) (ht : |t| ≤ R.b)
    (f : Z → ℝ) (h₀ : MemLp f 2 (trainingMarginal P₀ : Measure Z))
    (hLocal : MemLp f 2 (trainingMarginal (R.Ppath s t) : Measure Z)) :
    LocalRieszLawRectangle.populationTransfer μ model P₀ Q₀ R s t hs ht (h₀.toLp f) = hLocal.toLp f := by
  unfold LocalRieszLawRectangle.populationTransfer
  exact TargetDifferentialComponents.lp_transfer_toLp _ _ _ _ _ f h₀ hLocal

/-- At [an admitted point of the local rectangle](hyp:s,t,hs,ht), [the local functional's agreement with the target moments on the raw domain](hyp:hL) [makes its composition with population transfer extend those same moments on the anchor population-L² space](goal). -/
lemma LocalRieszLawRectangle.transferred_extension
    (μ : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (P₀ : ProbabilityMeasure (Z × W)) (Q₀ : ProbabilityMeasure Z)
    (R : LocalRieszLawRectangle μ model P₀ Q₀)
    (H : Set (Z → ℝ)) (m₁ : Z → (Z → ℝ) → ℝ)
    (s t : ℝ) (hs : |s| ≤ R.a) (ht : |t| ≤ R.b)
    (L : StrongDual ℝ (PopulationL2 (R.Ppath s t)))
    (hL : ExtendsDomainIntegral (R.Ppath s t) H
      (fun f => ∫ z, m₁ z f ∂(R.Qpath s t : Measure Z)) L) :
    ExtendsDomainIntegral P₀ H (fun f => ∫ z, m₁ z f ∂(R.Qpath s t : Measure Z))
      (L.comp (LocalRieszLawRectangle.populationTransfer μ model P₀ Q₀ R s t hs ht)) := by
  intro f hf h₀
  let h := Classical.choose_spec (R.population_domination s t hs ht)
  have hLocal := h₀.of_measure_le_smul h.1 h.2
  change L (LocalRieszLawRectangle.populationTransfer μ model P₀ Q₀ R s t hs ht (h₀.toLp f)) = _
  rw [LocalRieszLawRectangle.transfer_toLp μ model P₀ Q₀ R s t hs ht f h₀ hLocal]
  exact hL f hf hLocal

/-- For [the represented anchor and affine target laws](hyp:hQ₀,hQ),
[anchor-moment and direction-moment integrability](hyp:hF₀,hFk₀,hFk₁)
[give the exact affine decomposition of the actual target expectation](goal). -/
lemma represented_target_integral_affine
    (μ : Measure Z) (Q₀ Q : ProbabilityMeasure Z)
    (q₀ k₀ k₁ : Z → ℝ) (s t : ℝ)
    (hQ₀ : RepresentsDensity μ Q₀ q₀)
    (hQ : RepresentsDensity μ Q (Definitions.twoParameterDensity q₀ k₀ k₁ s t))
    (F : Z → ℝ) (hF₀ : Integrable F (Q₀ : Measure Z))
    (hFk₀ : Integrable (fun z => F z * k₀ z) μ)
    (hFk₁ : Integrable (fun z => F z * k₁ z) μ) :
    (∫ z, F z ∂(Q : Measure Z)) = (∫ z, F z ∂(Q₀ : Measure Z)) +
      s * (∫ z, F z * k₀ z ∂μ) + t * (∫ z, F z * k₁ z ∂μ) := by
  have hBase : Integrable (fun z => F z * q₀ z) μ :=
    (GeneralUpperBiasComponents.represented_integrable_iff μ Q₀ q₀ F hQ₀).mp hF₀
  have hS := hFk₀.const_mul s
  have hT := hFk₁.const_mul t
  have hFun : (fun z => F z * Definitions.twoParameterDensity q₀ k₀ k₁ s t z) =
      (fun z => F z * q₀ z + s * (F z * k₀ z) + t * (F z * k₁ z)) := by
    funext z
    dsimp only [Definitions.twoParameterDensity]
    ring
  rw [GeneralUpperBiasComponents.represented_integral μ Q _ F hQ,
    GeneralUpperBiasComponents.represented_integral μ Q₀ q₀ F hQ₀,hFun]
  have hAdd₀ :
      (∫ z, F z * q₀ z + s * (F z * k₀ z) + t * (F z * k₁ z) ∂μ) =
      (∫ z, F z * q₀ z + s * (F z * k₀ z) ∂μ) +
        ∫ z, t * (F z * k₁ z) ∂μ := by
    simpa only [Pi.add_apply] using integral_add (hBase.add hS) hT
  have hAdd₁ :
      (∫ z, F z * q₀ z + s * (F z * k₀ z) ∂μ) =
      (∫ z, F z * q₀ z ∂μ) + ∫ z, s * (F z * k₀ z) ∂μ := by
    simpa only [Pi.add_apply] using integral_add hBase hS
  rw [hAdd₀,hAdd₁,integral_const_mul,integral_const_mul]

/-- From [density of the anchor domain](hyp:hDense), [the anchor and directional moment extensions](hyp:hA,hB,hC), [integrability of the anchor and directional moments](hyp:hI₀,hIB,hIC), and [a local functional extending the same moments](hyp:hL), [its transfer to the anchor space equals the affine combination of the three fixed operators](goal) at [every admitted parameter pair](hyp:s,t,hs,ht). -/
lemma local_extension_operator_affine
    (μ : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (P₀ : ProbabilityMeasure (Z × W)) (Q₀ : ProbabilityMeasure Z)
    (R : LocalRieszLawRectangle μ model P₀ Q₀)
    (H : Set (Z → ℝ)) (m₁ : Z → (Z → ℝ) → ℝ)
    (hDense : Assumptions.IsDenseFunctionDomain P₀ H)
    (A B C : StrongDual ℝ (PopulationL2 P₀))
    (hA : ExtendsDomainIntegral P₀ H (fun f => ∫ z, m₁ z f ∂(Q₀ : Measure Z)) A)
    (hB : ExtendsDomainIntegral P₀ H (fun f => ∫ z, m₁ z f * R.k₀ z ∂μ) B)
    (hC : ExtendsDomainIntegral P₀ H (fun f => ∫ z, m₁ z f * R.k₁ z ∂μ) C)
    (hIB : ∀ f ∈ H, Integrable (fun z => m₁ z f * R.k₀ z) μ)
    (hIC : ∀ f ∈ H, Integrable (fun z => m₁ z f * R.k₁ z) μ)
    (hI₀ : ∀ f ∈ H, Integrable (fun z => m₁ z f) (Q₀ : Measure Z))
    (s t : ℝ) (hs : |s| ≤ R.a) (ht : |t| ≤ R.b)
    (L : StrongDual ℝ (PopulationL2 (R.Ppath s t)))
    (hL : ExtendsDomainIntegral (R.Ppath s t) H
      (fun f => ∫ z, m₁ z f ∂(R.Qpath s t : Measure Z)) L) :
    L.comp (LocalRieszLawRectangle.populationTransfer μ model P₀ Q₀ R s t hs ht) = A + s • B + t • C := by
  apply TargetDifferentialComponents.domain_extension_unique P₀ H
    (fun f => ∫ z, m₁ z f ∂(R.Qpath s t : Measure Z)) hDense
  · exact LocalRieszLawRectangle.transferred_extension μ model P₀ Q₀ R H m₁ s t hs ht L hL
  · intro f hf h₀
    change A (h₀.toLp f) + s * B (h₀.toLp f) + t * C (h₀.toLp f) = _
    rw [hA f hf h₀,hB f hf h₀,hC f hf h₀]
    exact (represented_target_integral_affine μ Q₀ (R.Qpath s t) R.q₀ R.k₀ R.k₁ s t
      R.target_anchor (R.target_path s t hs ht) (fun z => m₁ z f)
      (hI₀ f hf) (hIB f hf) (hIC f hf)).symm

end Papers.GeneralFunctional.RieszExtensionCalculusRepair


namespace Papers.GeneralFunctional.RieszExtensionCalculusRepair

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- The [positive anchor lower density](hyp:hb₀,hLower), [actual density
representations](hyp:hAnchor,hLocal), and [any finite density-distance bound](hyp:hd,hDistance)
[give finite one-way local population domination even when the local density
vanishes on part of the anchor support](goal). -/
lemma population_domination_of_finite_density_distance
    (μZ : Measure Z) (μW : Measure W)
    (P₀ P : ProbabilityMeasure (Z × W)) (p₀ p : Z × W → ℝ)
    (hAnchor : RepresentsDensity (μZ.prod μW) P₀ p₀)
    (hLocal : RepresentsDensity (μZ.prod μW) P p)
    (b₀ : ℝ) (hb₀ : 0 < b₀)
    (hLower : ∀ᵐ o ∂μZ.prod μW, b₀ ≤ p₀ o)
    (d : ℝ) (hd : 0 ≤ d)
    (hDistance : densityDistance (μZ.prod μW) p p₀ ≤ ENNReal.ofReal d) :
    (trainingMarginal P : Measure Z) ≤
      ENNReal.ofReal (1 + d / b₀) • (trainingMarginal P₀ : Measure Z) := by
  have hdiff := Case1FeasibilityComponents.ae_abs_of_top_bound (μZ.prod μW)
    (fun x => p x - p₀ x) d hd hDistance
  have hFraction : 0 ≤ d / b₀ := div_nonneg hd hb₀.le
  have hConstant : 0 ≤ 1 + d / b₀ := by positivity
  have hLaw : (P : Measure (Z × W)) ≤
      ENNReal.ofReal (1 + d / b₀) • (P₀ : Measure (Z × W)) := by
    rw [← hLocal.2.2,← hAnchor.2.2,
      ← withDensity_smul (ENNReal.ofReal (1 + d / b₀)) hAnchor.1.ennreal_ofReal]
    apply withDensity_mono
    filter_upwards [hLower,hdiff] with x hx he
    change ENNReal.ofReal (p x) ≤ ENNReal.ofReal (1 + d / b₀) * ENNReal.ofReal (p₀ x)
    have hScale : d ≤ (d / b₀) * p₀ x := by
      calc
        d = (d / b₀) * b₀ := (div_mul_cancel₀ d hb₀.ne').symm
        _ ≤ (d / b₀) * p₀ x := mul_le_mul_of_nonneg_left hx hFraction
    have hRaw : p x ≤ (1 + d / b₀) * p₀ x := by
      nlinarith [le_abs_self (p x - p₀ x)]
    calc
      _ ≤ ENNReal.ofReal ((1 + d / b₀) * p₀ x) := ENNReal.ofReal_le_ofReal hRaw
      _ = _ := by rw [ENNReal.ofReal_mul hConstant]
  change Measure.map Prod.fst (P : Measure (Z × W)) ≤
    ENNReal.ofReal (1 + d / b₀) • Measure.map Prod.fst (P₀ : Measure (Z × W))
  rw [← Measure.map_smul]
  exact Measure.map_mono hLaw measurable_fst

end Papers.GeneralFunctional.RieszExtensionCalculusRepair


namespace Papers.GeneralFunctional.RieszExtensionCalculusRepair
open ProbabilityTheory
open RieszTrueDomainExtensionRepair

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- From [a positive endpoint displacement](hyp:ha), [the two represented endpoint target densities](hyp:hQMinus,hQPlus), [their Riesz cores and integrable domain moments](hyp:hMinus,hPlus,hIMinus,hIPlus), and [finite population-domination factors and bounds](hyp:Cm,Cp,hCm,hCp,hBm,hBp), [construct a bounded directional moment extension and prove absolute integrability of its domain moments](goal). -/
lemma weak_endpoint_directional_extension
    (μ : Measure Z) (P₀ Pminus Pplus : ProbabilityMeasure (Z × W))
    (Qminus Qplus : ProbabilityMeasure Z) (q k : Z → ℝ) (a : ℝ) (ha : 0 < a)
    (hQMinus : RepresentsDensity μ Qminus (Definitions.affineDensity q k (-a)))
    (hQPlus : RepresentsDensity μ Qplus (Definitions.affineDensity q k a))
    (H : Set (Z → ℝ)) (m₁ : Z → (Z → ℝ) → ℝ)
    (αminus νminus ηminus αplus νplus ηplus : Z → ℝ)
    (hMinus : SourceRieszExtensionCoreAt Pminus Qminus αminus νminus ηminus m₁ H)
    (hPlus : SourceRieszExtensionCoreAt Pplus Qplus αplus νplus ηplus m₁ H)
    (hIMinus : ∀ f ∈ H, Integrable (fun z => m₁ z f) (Qminus : Measure Z))
    (hIPlus : ∀ f ∈ H, Integrable (fun z => m₁ z f) (Qplus : Measure Z))
    (Cm Cp : ℝ≥0∞) (hCm : Cm ≠ ⊤) (hCp : Cp ≠ ⊤)
    (hBm : (trainingMarginal Pminus : Measure Z) ≤ Cm • (trainingMarginal P₀ : Measure Z))
    (hBp : (trainingMarginal Pplus : Measure Z) ≤ Cp • (trainingMarginal P₀ : Measure Z)) :
    ∃ B : StrongDual ℝ (PopulationL2 P₀),
      ExtendsDomainIntegral P₀ H (fun f => ∫ z, m₁ z f * k z ∂μ) B ∧
      ∀ f ∈ H, Integrable (fun z => m₁ z f * k z) μ := by
  obtain ⟨_hνm,Lminus,_hPairMinus,hAgreeMinus⟩ := hMinus.representation
  obtain ⟨_hνp,Lplus,_hPairPlus,hAgreePlus⟩ := hPlus.representation
  have hLminus := TargetDifferentialComponents.extends_domain_of_witnesses Pminus H
    (fun f => ∫ z, m₁ z f ∂(Qminus : Measure Z)) Lminus hAgreeMinus
  have hLplus := TargetDifferentialComponents.extends_domain_of_witnesses Pplus H
    (fun f => ∫ z, m₁ z f ∂(Qplus : Measure Z)) Lplus hAgreePlus
  obtain ⟨B,hB⟩ := TargetDifferentialComponents.directional_extension_from_endpoints
    μ P₀ Pminus Pplus Qminus Qplus q k a ha hQMinus hQPlus H m₁ Lminus Lplus
    hLminus hLplus hIMinus hIPlus Cm Cp hCm hCp hBm hBp
  refine ⟨B,hB,?_⟩
  intro f hf
  exact (TargetDifferentialComponents.endpoint_integral_difference μ Qminus Qplus q k a
    ha hQMinus hQPlus (fun z => m₁ z f) (hIMinus f hf) (hIPlus f hf)).1

/-- For [the reference measure](hyp:μ), [the admitted model and anchor laws](hyp:model,P₀,Q₀), [the local law rectangle](hyp:R), and [the raw moment domain and moment map](hyp:H,m₁), [the common operators](goal) extend the anchor and two directional moments. Their affine combination identifies every transferred local extension on the entire selected closed rectangle. -/
structure LocalAffineMomentOperators
    (μ : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (P₀ : ProbabilityMeasure (Z × W)) (Q₀ : ProbabilityMeasure Z)
    (R : LocalRieszLawRectangle μ model P₀ Q₀)
    (H : Set (Z → ℝ)) (m₁ : Z → (Z → ℝ) → ℝ) where
  A : StrongDual ℝ (PopulationL2 P₀)
  B : StrongDual ℝ (PopulationL2 P₀)
  C : StrongDual ℝ (PopulationL2 P₀)
  anchor_agreement : ExtendsDomainIntegral P₀ H
    (fun f => ∫ z, m₁ z f ∂(Q₀ : Measure Z)) A
  first_direction_agreement : ExtendsDomainIntegral P₀ H
    (fun f => ∫ z, m₁ z f * R.k₀ z ∂μ) B
  second_direction_agreement : ExtendsDomainIntegral P₀ H
    (fun f => ∫ z, m₁ z f * R.k₁ z ∂μ) C
  first_direction_integrable : ∀ f ∈ H, Integrable (fun z => m₁ z f * R.k₀ z) μ
  second_direction_integrable : ∀ f ∈ H, Integrable (fun z => m₁ z f * R.k₁ z) μ
  affine : ∀ s t : ℝ, ∀ hs : |s| ≤ R.a, ∀ ht : |t| ≤ R.b,
    ∀ L : StrongDual ℝ (PopulationL2 (R.Ppath s t)),
    ExtendsDomainIntegral (R.Ppath s t) H
      (fun f => ∫ z, m₁ z f ∂(R.Qpath s t : Measure Z)) L →
    L.comp (LocalRieszLawRectangle.populationTransfer μ model P₀ Q₀ R s t hs ht) =
      A + s • B + t • C

/-- The [weak fixed-kernel family](hyp:hWeak), [existing on-domain moment
integrability](hyp:hMom), and [the actual closed local rectangle](hyp:R)
[construct the affine moment operators from endpoint extensions and density
of the same raw domain](goal). -/
lemma weak_local_operator_family
    (μ : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (νρ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (H : Set (Z → ℝ))
    (hWeak : WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ H)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ H, Integrable (fun z => m₁ z f) (PQ.2 : Measure Z))
    (P₀ : ProbabilityMeasure (Z × W)) (Q₀ : ProbabilityMeasure Z)
    (R : LocalRieszLawRectangle μ model P₀ Q₀) :
    Nonempty (LocalAffineMomentOperators μ model P₀ Q₀ R H m₁) := by
  classical
  have h₀ := (hWeak (P₀,Q₀) (LocalRieszLawRectangle.anchor_mem μ model P₀ Q₀ R)).1
  obtain ⟨_hν₀,A,_hPair₀,hAgree₀⟩ := h₀.representation
  have hA := TargetDifferentialComponents.extends_domain_of_witnesses P₀ H
    (fun f => ∫ z, m₁ z f ∂(Q₀ : Measure Z)) A hAgree₀
  have hIB₀ := hMom (P₀,Q₀) (LocalRieszLawRectangle.anchor_mem μ model P₀ Q₀ R)
  have hma : |-R.a| ≤ R.a := by rw [abs_neg,abs_of_pos R.positive_a]
  have hpa : |R.a| ≤ R.a := by rw [abs_of_pos R.positive_a]
  have hmb : |-R.b| ≤ R.b := by rw [abs_neg,abs_of_pos R.positive_b]
  have hpb : |R.b| ≤ R.b := by rw [abs_of_pos R.positive_b]
  have hza : |(0 : ℝ)| ≤ R.a := by simpa using R.positive_a.le
  have hzb : |(0 : ℝ)| ≤ R.b := by simpa using R.positive_b.le
  have hQBm : RepresentsDensity μ (R.Qpath (-R.a) 0)
      (Definitions.affineDensity R.q₀ R.k₀ (-R.a)) := by
    have hFn : Definitions.twoParameterDensity R.q₀ R.k₀ R.k₁ (-R.a) 0 =
        Definitions.affineDensity R.q₀ R.k₀ (-R.a) := by
      funext z
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    rw [← hFn]
    exact R.target_path (-R.a) 0 hma hzb
  have hQBp : RepresentsDensity μ (R.Qpath R.a 0)
      (Definitions.affineDensity R.q₀ R.k₀ R.a) := by
    have hFn : Definitions.twoParameterDensity R.q₀ R.k₀ R.k₁ R.a 0 =
        Definitions.affineDensity R.q₀ R.k₀ R.a := by
      funext z
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    rw [← hFn]
    exact R.target_path R.a 0 hpa hzb
  have hQCm : RepresentsDensity μ (R.Qpath 0 (-R.b))
      (Definitions.affineDensity R.q₀ R.k₁ (-R.b)) := by
    have hFn : Definitions.twoParameterDensity R.q₀ R.k₀ R.k₁ 0 (-R.b) =
        Definitions.affineDensity R.q₀ R.k₁ (-R.b) := by
      funext z
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    rw [← hFn]
    exact R.target_path 0 (-R.b) hza hmb
  have hQCp : RepresentsDensity μ (R.Qpath 0 R.b)
      (Definitions.affineDensity R.q₀ R.k₁ R.b) := by
    have hFn : Definitions.twoParameterDensity R.q₀ R.k₀ R.k₁ 0 R.b =
        Definitions.affineDensity R.q₀ R.k₁ R.b := by
      funext z
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    rw [← hFn]
    exact R.target_path 0 R.b hza hpb
  obtain ⟨Cm,hCm,hBm⟩ := R.population_domination (-R.a) 0 hma hzb
  obtain ⟨Cp,hCp,hBp⟩ := R.population_domination R.a 0 hpa hzb
  obtain ⟨B,hB,hBI⟩ := weak_endpoint_directional_extension μ P₀
    (R.Ppath (-R.a) 0) (R.Ppath R.a 0) (R.Qpath (-R.a) 0) (R.Qpath R.a 0)
    R.q₀ R.k₀ R.a R.positive_a hQBm hQBp H m₁ _ _ _ _ _ _
    (hWeak _ (R.in_model (-R.a) 0 hma hzb)).1
    (hWeak _ (R.in_model R.a 0 hpa hzb)).1
    (hMom _ (R.in_model (-R.a) 0 hma hzb)) (hMom _ (R.in_model R.a 0 hpa hzb))
    Cm Cp hCm hCp hBm hBp
  obtain ⟨Dm,hDm,hDmB⟩ := R.population_domination 0 (-R.b) hza hmb
  obtain ⟨Dp,hDp,hDpB⟩ := R.population_domination 0 R.b hza hpb
  obtain ⟨C,hC,hCI⟩ := weak_endpoint_directional_extension μ P₀
    (R.Ppath 0 (-R.b)) (R.Ppath 0 R.b) (R.Qpath 0 (-R.b)) (R.Qpath 0 R.b)
    R.q₀ R.k₁ R.b R.positive_b hQCm hQCp H m₁ _ _ _ _ _ _
    (hWeak _ (R.in_model 0 (-R.b) hza hmb)).1
    (hWeak _ (R.in_model 0 R.b hza hpb)).1
    (hMom _ (R.in_model 0 (-R.b) hza hmb)) (hMom _ (R.in_model 0 R.b hza hpb))
    Dm Dp hDm hDp hDmB hDpB
  refine ⟨⟨A,B,C,hA,hB,hC,hBI,hCI,?_⟩⟩
  intro s t hs ht L hL
  exact local_extension_operator_affine μ model P₀ Q₀ R H m₁ h₀.dense A B C
    hA hB hC hBI hCI hIB₀ s t hs ht L hL

end Papers.GeneralFunctional.RieszExtensionCalculusRepair


namespace Papers.GeneralFunctional.RieszExtensionCalculusRepair
open ProbabilityTheory
open RieszTrueDomainExtensionRepair

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- A [dense raw domain](hyp:hDense), [agreement of two bounded functionals with the same domain moments](hyp:hL₀,hL), and [evaluation of the given value by the first functional](hyp:hx) [identify that value with evaluation by the second functional](goal). -/
lemma target_value_independent_of_extension
    (P : ProbabilityMeasure (Z × W)) (H : Set (Z → ℝ)) (I : (Z → ℝ) → ℝ)
    (hDense : Assumptions.IsDenseFunctionDomain P H)
    (L₀ L : StrongDual ℝ (PopulationL2 P))
    (hL₀ : ExtendsDomainIntegral P H I L₀) (hL : ExtendsDomainIntegral P H I L)
    (v : PopulationL2 P) (x : ℝ) (hx : x = L₀ v) : x = L v := by
  have hEq := TargetDifferentialComponents.domain_extension_unique P H I hDense L₀ L hL₀ hL
  simpa only [hEq] using hx

/-- For [the reference measure](hyp:μ), [the admitted model and anchor laws](hyp:model,P₀,Q₀), [the local law rectangle](hyp:R), [the regression family](hyp:γ), [the moment map and raw domain](hyp:m₁,H), [the target values](hyp:χ), and [the anchor-space class curve](hyp:g), [local target identification](goal) requires the transported class to represent the regression and every extending functional to evaluate the same target value at each admitted local law. -/
def LocalContinuousTargetIdentification
    (μ : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (P₀ : ProbabilityMeasure (Z × W)) (Q₀ : ProbabilityMeasure Z)
    (R : LocalRieszLawRectangle μ model P₀ Q₀)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (H : Set (Z → ℝ)) (m₁ : Z → (Z → ℝ) → ℝ)
    (χ : ℝ → ℝ → ℝ) (g : ℝ → ℝ → PopulationL2 P₀) : Prop :=
  ∀ s t : ℝ, ∀ hs : |s| ≤ R.a, ∀ ht : |t| ≤ R.b,
    Assumptions.IsSelectedL2Version (trainingMarginal (R.Ppath s t) : Measure Z)
      (LocalRieszLawRectangle.populationTransfer μ model P₀ Q₀ R s t hs ht (g s t))
      (γ (R.Ppath s t)) ∧
    ∀ L : StrongDual ℝ (PopulationL2 (R.Ppath s t)),
      ExtendsDomainIntegral (R.Ppath s t) H
        (fun f => ∫ z, m₁ z f ∂(R.Qpath s t : Measure Z)) L →
      χ s t = L (LocalRieszLawRectangle.populationTransfer μ model P₀ Q₀ R s t hs ht (g s t))

/-- The [source-identified target](hyp:hTarget), [weak Riesz family](hyp:hWeak)
and [derived local moment operators](hyp:O) [give the target's exact affine-operator
representation throughout the selected closed local rectangle](goal). -/
lemma local_continuous_target_affine
    (μ : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (νρ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (H : Set (Z → ℝ))
    (hWeak : WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ H)
    (P₀ : ProbabilityMeasure (Z × W)) (Q₀ : ProbabilityMeasure Z)
    (R : LocalRieszLawRectangle μ model P₀ Q₀)
    (O : LocalAffineMomentOperators μ model P₀ Q₀ R H m₁)
    (χ : ℝ → ℝ → ℝ) (g : ℝ → ℝ → PopulationL2 P₀)
    (hTarget : LocalContinuousTargetIdentification μ model P₀ Q₀ R γ H m₁ χ g) :
    ∀ s t : ℝ, |s| ≤ R.a → |t| ≤ R.b →
      χ s t = O.A (g s t) + s * O.B (g s t) + t * O.C (g s t) := by
  intro s t hs ht
  have hCore := (hWeak _ (R.in_model s t hs ht)).1
  obtain ⟨_hν,L,_hPair,hAgree⟩ := hCore.representation
  have hL := TargetDifferentialComponents.extends_domain_of_witnesses (R.Ppath s t) H
    (fun f => ∫ z, m₁ z f ∂(R.Qpath s t : Measure Z)) L hAgree
  have hValue := (hTarget s t hs ht).2 L hL
  have hOp := O.affine s t hs ht L hL
  have hAt := congrArg (fun K : StrongDual ℝ (PopulationL2 P₀) => K (g s t)) hOp
  change L (LocalRieszLawRectangle.populationTransfer μ model P₀ Q₀ R s t hs ht (g s t)) =
    O.A (g s t) + s * O.B (g s t) + t * O.C (g s t) at hAt
  exact hValue.trans hAt

/-- For [the source weak family](hyp:hWeak), [the existing moment-integrability
conditions](hyp:hMom), and [actual local target identification](hyp:hTarget),
[the affine operators and their full closed-rectangle target identity are
constructed from the source moment data](goal). -/
lemma weak_local_continuous_target_operators
    (μ : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (νρ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (H : Set (Z → ℝ))
    (hWeak : WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ H)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ H, Integrable (fun z => m₁ z f) (PQ.2 : Measure Z))
    (P₀ : ProbabilityMeasure (Z × W)) (Q₀ : ProbabilityMeasure Z)
    (R : LocalRieszLawRectangle μ model P₀ Q₀)
    (χ : ℝ → ℝ → ℝ) (g : ℝ → ℝ → PopulationL2 P₀)
    (hTarget : LocalContinuousTargetIdentification μ model P₀ Q₀ R γ H m₁ χ g) :
    ∃ O : LocalAffineMomentOperators μ model P₀ Q₀ R H m₁,
      ∀ s t : ℝ, |s| ≤ R.a → |t| ≤ R.b →
        χ s t = O.A (g s t) + s * O.B (g s t) + t * O.C (g s t) := by
  obtain ⟨O⟩ := weak_local_operator_family μ model κ γ α νm νρ m₁ ρ H hWeak hMom P₀ Q₀ R
  exact ⟨O,local_continuous_target_affine μ model κ γ α νm νρ m₁ ρ H hWeak
    P₀ Q₀ R O χ g hTarget⟩

-- keep: Saved declaration local_fixed_class_affine retained for earlier verified
-- endpoint/API comparison under the explicit old-proof preservation instruction; no
-- current production caller is claimed.
/-- For [the three common moment operators](hyp:O), [a fixed anchor population-L² class](hyp:v), [an admitted parameter pair](hyp:s,t,hs,ht), and [a local functional extending the target moments](hyp:hL), [evaluation after population transfer equals the affine combination of the three anchor-space operator values](goal). -/
lemma local_fixed_class_affine
    (μ : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (P₀ : ProbabilityMeasure (Z × W)) (Q₀ : ProbabilityMeasure Z)
    (R : LocalRieszLawRectangle μ model P₀ Q₀)
    (H : Set (Z → ℝ)) (m₁ : Z → (Z → ℝ) → ℝ)
    (O : LocalAffineMomentOperators μ model P₀ Q₀ R H m₁)
    (v : PopulationL2 P₀)
    (s t : ℝ) (hs : |s| ≤ R.a) (ht : |t| ≤ R.b)
    (L : StrongDual ℝ (PopulationL2 (R.Ppath s t)))
    (hL : ExtendsDomainIntegral (R.Ppath s t) H
      (fun f => ∫ z, m₁ z f ∂(R.Qpath s t : Measure Z)) L) :
    L (LocalRieszLawRectangle.populationTransfer μ model P₀ Q₀ R s t hs ht v) =
      O.A v + s * O.B v + t * O.C v := by
  have h := congrArg (fun K : StrongDual ℝ (PopulationL2 P₀) => K v) (O.affine s t hs ht L hL)
  exact h

end Papers.GeneralFunctional.RieszExtensionCalculusRepair


namespace Papers.GeneralFunctional.RieszExtensionCalculusRepair
open ProbabilityTheory
open RieszTrueDomainExtensionRepair

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- The [actual regression reference-class invariance on the closed axis](hyp:hInvariant)
and [finite anchor domination](hyp:c₀,hc₀,hBound₀)
[give invariance of the transported anchor-space class on that same full axis](goal). -/
lemma reference_invariant_on_axis
    (μ : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (P₀ : ProbabilityMeasure (Z × W)) (Q₀ : ProbabilityMeasure Z)
    (R : LocalRieszLawRectangle μ model P₀ Q₀)
    (Γ : ProbabilityMeasure (Z × W) → Lp ℝ 2 μ)
    (c₀ : ℝ≥0∞) (hc₀ : c₀ ≠ ⊤)
    (hBound₀ : (trainingMarginal P₀ : Measure Z) ≤ c₀ • μ)
    (hInvariant : ∀ s : ℝ, |s| ≤ R.a → Γ (R.Ppath s 0) = Γ P₀) :
    ∀ s : ℝ, |s| ≤ R.a →
      Lp.LpToLpOfMeasureLeSMul hc₀ hBound₀ (Γ (R.Ppath s 0)) =
      Lp.LpToLpOfMeasureLeSMul hc₀ hBound₀ (Γ (R.Ppath 0 0)) := by
  intro s hs
  rw [hInvariant s hs,R.origin_P]

/-- The [finite reference-to-anchor domination](hyp:c₀,hc₀,hBound₀) and [reference-class version identity](hyp:hVersion) [identify the transported class with that same raw nuisance version under the local population law](goal) at [every admitted parameter pair](hyp:s,t,hs,ht). -/
lemma local_selected_version_from_reference
    (μ : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (P₀ : ProbabilityMeasure (Z × W)) (Q₀ : ProbabilityMeasure Z)
    (R : LocalRieszLawRectangle μ model P₀ Q₀)
    (c₀ : ℝ≥0∞) (hc₀ : c₀ ≠ ⊤)
    (hBound₀ : (trainingMarginal P₀ : Measure Z) ≤ c₀ • μ)
    (s t : ℝ) (hs : |s| ≤ R.a) (ht : |t| ≤ R.b)
    (v : Lp ℝ 2 μ) (f : Z → ℝ)
    (hVersion : Assumptions.IsSelectedL2Version μ v f) :
    Assumptions.IsSelectedL2Version (trainingMarginal (R.Ppath s t) : Measure Z)
      (LocalRieszLawRectangle.populationTransfer μ model P₀ Q₀ R s t hs ht
        (Lp.LpToLpOfMeasureLeSMul hc₀ hBound₀ v)) f := by
  obtain ⟨_hMeas,hRef,hClass⟩ := hVersion
  have hAnchor := hRef.of_measure_le_smul hc₀ hBound₀
  let h := Classical.choose_spec (R.population_domination s t hs ht)
  have hLocal := hAnchor.of_measure_le_smul h.1 h.2
  have hTransfer₀ : Lp.LpToLpOfMeasureLeSMul hc₀ hBound₀ v = hAnchor.toLp f := by
    rw [← hClass]
    exact TargetDifferentialComponents.lp_transfer_toLp _ _ c₀ hc₀ hBound₀ f hRef hAnchor
  refine ⟨hLocal.1,hLocal,?_⟩
  rw [hTransfer₀]
  exact (LocalRieszLawRectangle.transfer_toLp μ model P₀ Q₀ R s t hs ht
    f hAnchor hLocal).symm

/-- From [the weak Riesz family and integrable domain moments](hyp:hWeak,hMom), [the reference nuisance-class family](hyp:Γ), [finite domination of the anchor marginal](hyp:c₀,hc₀,hBound₀), [the local selected-version identities](hyp:hVersions), and [the target's extension values on those classes](hyp:hValues), [derive local continuous-target identification](goal). No population-L² regression class is required away from the admitted local laws. -/
lemma local_identification_from_reference_and_values
    (μ : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (Γ : ProbabilityMeasure (Z × W) → Lp ℝ 2 μ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (νρ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (H : Set (Z → ℝ))
    (hWeak : WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ H)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ H, Integrable (fun z => m₁ z f) (PQ.2 : Measure Z))
    (P₀ : ProbabilityMeasure (Z × W)) (Q₀ : ProbabilityMeasure Z)
    (R : LocalRieszLawRectangle μ model P₀ Q₀)
    (c₀ : ℝ≥0∞) (hc₀ : c₀ ≠ ⊤)
    (hBound₀ : (trainingMarginal P₀ : Measure Z) ≤ c₀ • μ)
    (χ : ℝ → ℝ → ℝ)
    (hVersions : ∀ s t : ℝ, |s| ≤ R.a → |t| ≤ R.b →
      Assumptions.IsSelectedL2Version μ (Γ (R.Ppath s t)) (γ (R.Ppath s t)))
    (hValues : ∀ s t : ℝ, ∀ hs : |s| ≤ R.a, ∀ ht : |t| ≤ R.b,
      let core := (hWeak (R.Ppath s t,R.Qpath s t) (R.in_model s t hs ht)).1
      let certificate := SourceRieszExtensionCoreAt.moment_exists (R.Ppath s t) (R.Qpath s t)
        _ _ _ m₁ H core (hMom _ (R.in_model s t hs ht))
      χ s t = extendedTarget (R.Ppath s t) (R.Qpath s t) m₁ H certificate
        (LocalRieszLawRectangle.populationTransfer μ model P₀ Q₀ R s t hs ht
          (Lp.LpToLpOfMeasureLeSMul hc₀ hBound₀ (Γ (R.Ppath s t))))) :
    LocalContinuousTargetIdentification μ model P₀ Q₀ R γ H m₁ χ
      (fun s t => Lp.LpToLpOfMeasureLeSMul hc₀ hBound₀ (Γ (R.Ppath s t))) := by
  intro s t hs ht
  refine ⟨local_selected_version_from_reference μ model P₀ Q₀ R c₀ hc₀ hBound₀
    s t hs ht _ _ (hVersions s t hs ht),?_⟩
  intro L hL
  let core := (hWeak (R.Ppath s t,R.Qpath s t) (R.in_model s t hs ht)).1
  let certificate := SourceRieszExtensionCoreAt.moment_exists (R.Ppath s t) (R.Qpath s t)
    _ _ _ m₁ H core (hMom _ (R.in_model s t hs ht))
  have hCertified := RieszMomentComponents.chosen_extension_certified
    (R.Ppath s t) (R.Qpath s t) m₁ H certificate
  exact target_value_independent_of_extension (R.Ppath s t) H
    (fun f => ∫ z, m₁ z f ∂(R.Qpath s t : Measure Z)) core.dense
    (RieszMomentComponents.momentExtension (R.Ppath s t) (R.Qpath s t) m₁ H certificate)
    L hCertified.2.2 hL _ (χ s t) (hValues s t hs ht)

end Papers.GeneralFunctional.RieszExtensionCalculusRepair


namespace Papers.GeneralFunctional.RieszExtensionCalculusRepair

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- A [finite bound of the anchor marginal by the reference measure](hyp:c,hc,hBound) and [the reference-class derivative](hyp:hg) [transport the derivative continuously into the anchor population-L² space](goal). -/
lemma reference_class_derivative_to_population
    (μ : Measure Z) (P₀ : ProbabilityMeasure (Z × W))
    (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (hBound : (trainingMarginal P₀ : Measure Z) ≤ c • μ)
    (g : ℝ → Lp ℝ 2 μ) (v : Lp ℝ 2 μ) (hg : HasDerivAt g v 0) :
    HasDerivAt (fun t => Lp.LpToLpOfMeasureLeSMul hc hBound (g t))
      (Lp.LpToLpOfMeasureLeSMul hc hBound v) 0 :=
  (Lp.LpToLpOfMeasureLeSMul hc hBound).hasFDerivAt.comp_hasDerivAt 0 hg

-- keep: Saved declaration reference_class_mixed_to_population retained for earlier
-- verified endpoint/API comparison under the explicit old-proof preservation
-- instruction; no current production caller is claimed.
/-- The [actual inner, outer and axis reference-class derivatives](hyp:hInner,hOuter,hBase)
and [finite anchor marginal domination](hyp:c,hc,hBound) [supply the corresponding
three population-L² derivative statements on the same local parameter domain](goal). -/
lemma reference_class_mixed_to_population
    (μ : Measure Z) (P₀ : ProbabilityMeasure (Z × W))
    (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (hBound : (trainingMarginal P₀ : Measure Z) ≤ c • μ)
    (g : ℝ → ℝ → Lp ℝ 2 μ) (u : ℝ → Lp ℝ 2 μ)
    (du v : Lp ℝ 2 μ) (a : ℝ)
    (hInner : ∀ s : ℝ, |s| < a → HasDerivAt (g s) (u s) 0)
    (hOuter : HasDerivAt u du 0) (hBase : HasDerivAt (fun s => g s 0) v 0) :
    (∀ s : ℝ, |s| < a →
      HasDerivAt (fun t => Lp.LpToLpOfMeasureLeSMul hc hBound (g s t))
        (Lp.LpToLpOfMeasureLeSMul hc hBound (u s)) 0) ∧
    HasDerivAt (fun s => Lp.LpToLpOfMeasureLeSMul hc hBound (u s))
      (Lp.LpToLpOfMeasureLeSMul hc hBound du) 0 ∧
    HasDerivAt (fun s => Lp.LpToLpOfMeasureLeSMul hc hBound (g s 0))
      (Lp.LpToLpOfMeasureLeSMul hc hBound v) 0 := by
  exact ⟨fun s hs => reference_class_derivative_to_population μ P₀ c hc hBound
    (g s) (u s) (hInner s hs),
    reference_class_derivative_to_population μ P₀ c hc hBound u du hOuter,
    reference_class_derivative_to_population μ P₀ c hc hBound (fun s => g s 0) v hBase⟩

/-- The [derived closed-rectangle target identity](hyp:hAffine) and [the actual
anchor-space first derivative](hyp:hg) [give the first target derivative,
with the target-direction operator evaluated on the actual nuisance class](goal). -/
lemma local_continuous_target_first
    (μ : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (P₀ : ProbabilityMeasure (Z × W)) (Q₀ : ProbabilityMeasure Z)
    (R : LocalRieszLawRectangle μ model P₀ Q₀)
    (H : Set (Z → ℝ)) (m₁ : Z → (Z → ℝ) → ℝ)
    (O : LocalAffineMomentOperators μ model P₀ Q₀ R H m₁)
    (χ : ℝ → ℝ → ℝ) (g : ℝ → ℝ → PopulationL2 P₀)
    (hAffine : ∀ s t : ℝ, |s| ≤ R.a → |t| ≤ R.b →
      χ s t = O.A (g s t) + s * O.B (g s t) + t * O.C (g s t))
    (v : PopulationL2 P₀) (hg : HasDerivAt (fun s => g s 0) v 0) :
    HasDerivAt (fun s => χ s 0) (O.A v + O.B (g 0 0)) 0 := by
  have hProxy := TargetDifferentialComponents.affine_functional_first O.A O.B
    (fun s => g s 0) v hg
  apply hProxy.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (show -R.a < (0 : ℝ) by linarith [R.positive_a])
    R.positive_a] with s hs
  simpa only [zero_mul,add_zero] using hAffine s 0 (abs_lt.mpr hs).le
    (by simpa using R.positive_b.le)

/-- The [derived local target identity](hyp:hAffine), [actual inner class
derivatives](hyp:hInner), [their outer derivative](hyp:hOuter), and [the outer
axis derivative](hyp:hBase) [give the ordered mixed target derivative with both
target-direction cross terms](goal). -/
lemma local_continuous_target_mixed
    (μ : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (P₀ : ProbabilityMeasure (Z × W)) (Q₀ : ProbabilityMeasure Z)
    (R : LocalRieszLawRectangle μ model P₀ Q₀)
    (H : Set (Z → ℝ)) (m₁ : Z → (Z → ℝ) → ℝ)
    (O : LocalAffineMomentOperators μ model P₀ Q₀ R H m₁)
    (χ : ℝ → ℝ → ℝ) (g : ℝ → ℝ → PopulationL2 P₀)
    (hAffine : ∀ s t : ℝ, |s| ≤ R.a → |t| ≤ R.b →
      χ s t = O.A (g s t) + s * O.B (g s t) + t * O.C (g s t))
    (u : ℝ → PopulationL2 P₀) (du v : PopulationL2 P₀)
    (hInner : ∀ s : ℝ, |s| < R.a → HasDerivAt (g s) (u s) 0)
    (hOuter : HasDerivAt u du 0)
    (hBase : HasDerivAt (fun s => g s 0) v 0) :
    HasDerivAt (fun s => deriv (fun t => χ s t) 0)
      (O.A du + O.B (u 0) + O.C v) 0 := by
  have hProxy := TargetDifferentialComponents.affine_functional_mixed O.A O.B O.C
    g u du v R.a R.positive_a hInner hOuter hBase
  apply hProxy.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (show -R.a < (0 : ℝ) by linarith [R.positive_a])
    R.positive_a] with s hs
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Ioo_mem_nhds (show -R.b < (0 : ℝ) by linarith [R.positive_b])
    R.positive_b] with t ht
  exact hAffine s t (abs_lt.mpr hs).le (abs_lt.mpr ht).le

/-- On [the same dense raw domain](hyp:hDense), [identical target direction
densities](hyp:hSame) [give equal continuous directional operators](goal). -/
lemma local_directional_operators_eq
    (μ : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (P₀ : ProbabilityMeasure (Z × W)) (Q₀ : ProbabilityMeasure Z)
    (R : LocalRieszLawRectangle μ model P₀ Q₀)
    (H : Set (Z → ℝ)) (m₁ : Z → (Z → ℝ) → ℝ)
    (O : LocalAffineMomentOperators μ model P₀ Q₀ R H m₁)
    (hDense : Assumptions.IsDenseFunctionDomain P₀ H)
    (hSame : R.k₁ = R.k₀) : O.C = O.B := by
  apply TargetDifferentialComponents.domain_extension_unique P₀ H
    (fun f => ∫ z, m₁ z f * R.k₀ z ∂μ) hDense
  · intro f hf hF
    simpa only [hSame] using O.second_direction_agreement f hf hF
  · exact O.first_direction_agreement

-- keep: Saved declaration local_continuous_target_diagonal retained for earlier
-- verified endpoint/API comparison under the explicit old-proof preservation
-- instruction; no current production caller is claimed.
/-- For [identical target directions](hyp:hSame) on [the same dense domain](hyp:hDense),
[the actual repeated-direction class derivatives](hyp:hInner,hOuter,hBase)
and [the derived target identity](hyp:hAffine) [give the diagonal formula with
twice the directional-operator first-derivative term](goal). -/
lemma local_continuous_target_diagonal
    (μ : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (P₀ : ProbabilityMeasure (Z × W)) (Q₀ : ProbabilityMeasure Z)
    (R : LocalRieszLawRectangle μ model P₀ Q₀)
    (H : Set (Z → ℝ)) (m₁ : Z → (Z → ℝ) → ℝ)
    (O : LocalAffineMomentOperators μ model P₀ Q₀ R H m₁)
    (hDense : Assumptions.IsDenseFunctionDomain P₀ H)
    (hSame : R.k₁ = R.k₀)
    (χ : ℝ → ℝ → ℝ) (g : ℝ → ℝ → PopulationL2 P₀)
    (hAffine : ∀ s t : ℝ, |s| ≤ R.a → |t| ≤ R.b →
      χ s t = O.A (g s t) + s * O.B (g s t) + t * O.C (g s t))
    (u : ℝ → PopulationL2 P₀) (du : PopulationL2 P₀)
    (hInner : ∀ s : ℝ, |s| < R.a → HasDerivAt (g s) (u s) 0)
    (hOuter : HasDerivAt u du 0)
    (hBase : HasDerivAt (fun s => g s 0) (u 0) 0) :
    HasDerivAt (fun s => deriv (fun t => χ s t) 0)
      (O.A du + 2 * O.B (u 0)) 0 := by
  have h := local_continuous_target_mixed μ model P₀ Q₀ R H m₁ O χ g hAffine
    u du (u 0) hInner hOuter hBase
  have hOp := local_directional_operators_eq μ model P₀ Q₀ R H m₁ O hDense hSame
  simpa only [hOp,two_mul,add_assoc] using h

/-- The [full closed-cap target identity](hyp:hAffine) and [actual class
invariance on that cap](hyp:hInvariant) [make the entire target axis affine,
with slope given by the directional extension at the invariant class](goal). -/
lemma local_invariant_target_affine
    (μ : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (P₀ : ProbabilityMeasure (Z × W)) (Q₀ : ProbabilityMeasure Z)
    (R : LocalRieszLawRectangle μ model P₀ Q₀)
    (H : Set (Z → ℝ)) (m₁ : Z → (Z → ℝ) → ℝ)
    (O : LocalAffineMomentOperators μ model P₀ Q₀ R H m₁)
    (χ : ℝ → ℝ → ℝ) (g : ℝ → ℝ → PopulationL2 P₀)
    (hAffine : ∀ s t : ℝ, |s| ≤ R.a → |t| ≤ R.b →
      χ s t = O.A (g s t) + s * O.B (g s t) + t * O.C (g s t))
    (hInvariant : ∀ s : ℝ, |s| ≤ R.a → g s 0 = g 0 0) :
    ∀ s : ℝ, |s| ≤ R.a → χ s 0 = χ 0 0 + s * O.B (g 0 0) := by
  have hza : |(0 : ℝ)| ≤ R.a := by simpa using R.positive_a.le
  have hzb : |(0 : ℝ)| ≤ R.b := by simpa using R.positive_b.le
  have h₀ : χ 0 0 = O.A (g 0 0) := by
    simpa only [zero_mul,add_zero] using hAffine 0 0 hza hzb
  intro s hs
  have h := hAffine s 0 hs hzb
  rw [hInvariant s hs] at h
  simpa only [zero_mul,add_zero,← h₀] using h

/-- If [a scalar curve is affine on a positive closed cap](hyp:hAffine,ha),
[its actual derivative function has derivative zero at the origin](goal). -/
lemma scalar_second_of_local_affine
    (f : ℝ → ℝ) (a : ℝ) (ha : 0 < a) (c b : ℝ)
    (hAffine : ∀ t : ℝ, |t| ≤ a → f t = c + t * b) :
    HasDerivAt (fun s => deriv f s) 0 0 := by
  apply TargetDifferentialComponents.local_affine_second_zero f b c a ha
  intro t ht
  calc
    f t = c + t * b := hAffine t ht
    _ = b * t + c := by ring

-- keep: Saved declaration local_continuous_target_invariant retained for earlier
-- verified endpoint/API comparison under the explicit old-proof preservation
-- instruction; no current production caller is claimed.
/-- The [source class invariance on the full selected cap](hyp:hInvariant)
and [the derived extension-target identity](hyp:hAffine)
[imply zero diagonal target curvature without a raw-domain nuisance condition](goal). -/
lemma local_continuous_target_invariant
    (μ : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (P₀ : ProbabilityMeasure (Z × W)) (Q₀ : ProbabilityMeasure Z)
    (R : LocalRieszLawRectangle μ model P₀ Q₀)
    (H : Set (Z → ℝ)) (m₁ : Z → (Z → ℝ) → ℝ)
    (O : LocalAffineMomentOperators μ model P₀ Q₀ R H m₁)
    (χ : ℝ → ℝ → ℝ) (g : ℝ → ℝ → PopulationL2 P₀)
    (hAffine : ∀ s t : ℝ, |s| ≤ R.a → |t| ≤ R.b →
      χ s t = O.A (g s t) + s * O.B (g s t) + t * O.C (g s t))
    (hInvariant : ∀ s : ℝ, |s| ≤ R.a → g s 0 = g 0 0) :
    HasDerivAt (fun s => deriv (fun t => χ t 0) s) 0 0 := by
  exact scalar_second_of_local_affine (fun s => χ s 0) R.a R.positive_a
    (χ 0 0) (O.B (g 0 0))
    (local_invariant_target_affine μ model P₀ Q₀ R H m₁ O χ g hAffine hInvariant)

-- keep: Saved declaration local_invariant_target_constant retained for earlier
-- verified endpoint/API comparison under the explicit old-proof preservation
-- instruction; no current production caller is claimed.
/-- Under [the source class invariance](hyp:hInvariant) and [the derived
full-cap target identity](hyp:hAffine), [a zero actual first derivative](hyp:hFirstZero)
[makes the entire admitted target axis constant, including both cap endpoints](goal). -/
lemma local_invariant_target_constant
    (μ : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (P₀ : ProbabilityMeasure (Z × W)) (Q₀ : ProbabilityMeasure Z)
    (R : LocalRieszLawRectangle μ model P₀ Q₀)
    (H : Set (Z → ℝ)) (m₁ : Z → (Z → ℝ) → ℝ)
    (O : LocalAffineMomentOperators μ model P₀ Q₀ R H m₁)
    (χ : ℝ → ℝ → ℝ) (g : ℝ → ℝ → PopulationL2 P₀)
    (hAffine : ∀ s t : ℝ, |s| ≤ R.a → |t| ≤ R.b →
      χ s t = O.A (g s t) + s * O.B (g s t) + t * O.C (g s t))
    (hInvariant : ∀ s : ℝ, |s| ≤ R.a → g s 0 = g 0 0)
    (hFirstZero : HasDerivAt (fun s => χ s 0) 0 0) :
    ∀ s : ℝ, |s| ≤ R.a → χ s 0 = χ 0 0 := by
  have hCap := local_invariant_target_affine μ model P₀ Q₀ R H m₁ O χ g hAffine hInvariant
  have hProxy : HasDerivAt (fun s : ℝ => O.B (g 0 0) * s + χ 0 0)
      (O.B (g 0 0)) 0 := by
    simpa only [Function.id_def,mul_one] using
      ((hasDerivAt_id (0 : ℝ)).const_mul (O.B (g 0 0))).add_const (χ 0 0)
  have hActual : HasDerivAt (fun s => χ s 0) (O.B (g 0 0)) 0 := by
    apply hProxy.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (show -R.a < (0 : ℝ) by linarith [R.positive_a])
      R.positive_a] with s hs
    calc
      χ s 0 = χ 0 0 + s * O.B (g 0 0) := hCap s (abs_lt.mpr hs).le
      _ = O.B (g 0 0) * s + χ 0 0 := by ring
  have hSlope : O.B (g 0 0) = 0 := hActual.unique hFirstZero
  intro s hs
  simpa only [hSlope,mul_zero,add_zero] using hCap s hs

end Papers.GeneralFunctional.RieszExtensionCalculusRepair

namespace Papers.GeneralFunctional.RieszExtensionTargetBackend
/-! UNCOMPILED geometry adapter. Assemble after lane A's checked operator/axis
substrate. Existing source common presentations supply the admitted rectangle;
this helper adds no global raw-model closure condition. -/
section PresentedRieszRectangle
open Filter
open RieszExtensionCalculusRepair

/-- For [the references, raw slice class and actual law model](hyp:μ₁,μ₂,μW,M,model),
[the anchor laws and their admitted raw densities](hyp:P,Q,p,q,hAnchor),
[the source direction norms and norm laws](hyp:normG,normK,hG,hK),
[two finite paired directions](hyp:d,e,hd,he),
[the positive anchor lower density](hyp:b₀,hb₀,hLower),
and [an actual presented rectangle on positive closed caps](hyp:a,b,ha,hb,hRectangle),
[construct the local actual-law rectangle used by the continuous Riesz extension](goal).
The finite one-way population domination is derived from these represented
finite-direction paths; no global population nuisance or training raw-box assumption is added. -/
noncomputable def localRieszLawRectangle_of_presented_finite
    {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (hAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q p q)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (d e : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (he : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e)
    (b₀ : ℝ) (hb₀ : 0 < b₀)
    (hLower : ∀ᵐ o ∂(μ₁.prod μ₂).prod μW, b₀ ≤ p o)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hRectangle : PresentedRectangle μ₁ μ₂ μW M model P Q p q d e a b) :
    LocalRieszLawRectangle (μ₁.prod μ₂) model P Q := by
  let Ppath := fun s t => signedTwoParameterLaw P
    (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)
    (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) s t
  let Qpath := fun s t => signedTwoParameterLaw Q
    ((μ₁.prod μ₂).withDensityᵥ d.2) ((μ₁.prod μ₂).withDensityᵥ e.2) s t
  have hAd (s t : ℝ) (hs : |s| ≤ a) (ht : |t| ≤ b) :
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model (Ppath s t) (Qpath s t)
        (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t) :=
    Case1GapComponents.rectangle_actual_admissible μ₁ μ₂ μW M model P Q p q
      d e a b s t hRectangle hs ht
  refine
    { a := a
      b := b
      positive_a := ha
      positive_b := hb
      Ppath := Ppath
      Qpath := Qpath
      origin_P := ?_
      origin_Q := ?_
      q₀ := q
      k₀ := d.2
      k₁ := e.2
      target_anchor := hAnchor.2.2.1
      target_path := ?_
      in_model := ?_
      population_domination := ?_ }
  · simp only [Ppath,signedTwoParameterLaw,Case1GapComponents.signedPathLaw_time_zero]
  · simp only [Qpath,signedTwoParameterLaw,Case1GapComponents.signedPathLaw_time_zero]
  · intro s t hs ht
    exact (hAd s t hs ht).2.2.1
  · intro s t hs ht
    exact (hAd s t hs ht).1
  · intro s t hs ht
    let ng := rawDirectionNorm μ₁ μ₂ μW normG normK d
    let nh := rawDirectionNorm μ₁ μ₂ μW normG normK e
    have hng : 0 ≤ ng := ENNReal.toReal_nonneg
    have hnh : 0 ≤ nh := ENNReal.toReal_nonneg
    have hdBound := TargetDifferentialComponents.finite_direction_density_le_norm
      μ₁ μ₂ μW normG normK hG hK d hd
    have heBound := TargetDifferentialComponents.finite_direction_density_le_norm
      μ₁ μ₂ μW normG normK hG hK e he
    have hDistance := NaturalDifferentialProposal.two_parameter_distance_bounded
      ((μ₁.prod μ₂).prod μW) p d.1 e.1 ng nh s t hng hnh hd.1 he.1
      hdBound.1 heBound.1
    let radius := |s| * ng + |t| * nh
    have hRadius : 0 ≤ radius := add_nonneg
      (mul_nonneg (abs_nonneg s) hng) (mul_nonneg (abs_nonneg t) hnh)
    refine ⟨ENNReal.ofReal (1 + radius / b₀),ENNReal.ofReal_ne_top,?_⟩
    exact population_domination_of_finite_density_distance (μ₁.prod μ₂) μW
      P (Ppath s t) p (Definitions.twoParameterDensity p d.1 e.1 s t)
      hAnchor.2.1 (hAd s t hs ht).2.1 b₀ hb₀ hLower radius hRadius hDistance

end PresentedRieszRectangle

/-! UNCOMPILED actual reference-class axis adapter. Assemble after lane A's
checked local operator/axis declarations. Source target VALUE identification,
not a derivative or rate conclusion, is the semantic input. -/
section SourceReferenceAxis
open Filter ProbabilityTheory
open RieszExtensionCalculusRepair

/-- For [the reference, model and source nuisance/Riesz families](hyp:μ,model,κ,γ,Γ,α,νm,νρ,m₁,ρ,H),
[the weak fixed-kernel Riesz objects](hyp:hWeak),
[the on-domain moment integrals actually used](hyp:hMom),
[the actual anchor and local law rectangle](hyp:P₀,Q₀,R),
[finite reference-to-anchor domination](hyp:c₀,hc₀,hBound₀),
[the same actual target and its local extension VALUE identification](hyp:χ,hTarget),
and [the reference nuisance-class invariance on the closed axis](hyp:hInvariant),
[construct an affine target identity on that whole axis](goal).
The operator identity is derived from the source moment data; no affine target
identity, statistical rate or global population nuisance class is an input. -/
lemma local_axis_affine_from_reference_identification
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (Γ : ProbabilityMeasure (Z × W) → Lp ℝ 2 μ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (νρ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (H : Set (Z → ℝ))
    (hWeak : WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ H)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ H, Integrable (fun z => m₁ z f) (PQ.2 : Measure Z))
    (P₀ : ProbabilityMeasure (Z × W)) (Q₀ : ProbabilityMeasure Z)
    (R : LocalRieszLawRectangle μ model P₀ Q₀)
    (c₀ : ℝ≥0∞) (hc₀ : c₀ ≠ ⊤)
    (hBound₀ : (trainingMarginal P₀ : Measure Z) ≤ c₀ • μ)
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (hTarget : LocalContinuousTargetIdentification μ model P₀ Q₀ R γ H m₁
      (fun s t => χ (R.Ppath s t) (R.Qpath s t))
      (fun s t => Lp.LpToLpOfMeasureLeSMul hc₀ hBound₀ (Γ (R.Ppath s t))))
    (hInvariant : ∀ s : ℝ, |s| ≤ R.a → Γ (R.Ppath s 0) = Γ P₀) :
    ∃ A B : ℝ, ∀ s : ℝ, |s| ≤ R.a → χ (R.Ppath s 0) (R.Qpath s 0) = A * s + B := by
  let g := fun s t => Lp.LpToLpOfMeasureLeSMul hc₀ hBound₀ (Γ (R.Ppath s t))
  obtain ⟨O,hAffine⟩ := weak_local_continuous_target_operators μ model κ γ α νm νρ m₁ ρ H
    hWeak hMom P₀ Q₀ R (fun s t => χ (R.Ppath s t) (R.Qpath s t)) g hTarget
  have hInv : ∀ s : ℝ, |s| ≤ R.a → g s 0 = g 0 0 :=
    reference_invariant_on_axis μ model P₀ Q₀ R Γ c₀ hc₀ hBound₀ hInvariant
  have hAxis := local_invariant_target_affine μ model P₀ Q₀ R H m₁ O
    (fun s t => χ (R.Ppath s t) (R.Qpath s t)) g hAffine hInv
  refine ⟨O.B (g 0 0),χ (R.Ppath 0 0) (R.Qpath 0 0),?_⟩
  intro s hs
  simpa only [mul_comm,add_comm] using hAxis s hs

end SourceReferenceAxis

/-! UNCOMPILED semantic adapters. This is the source target's VALUE definition
where an actual population-L2 nuisance class is available; it neither provides
nor assumes a global population-L2 witness for the nuisance family. -/
section AvailablePopulationTargetValues
open Filter ProbabilityTheory
open RieszExtensionCalculusRepair RieszTrueDomainExtensionRepair

/-- For [the actual model and source Riesz/nuisance objects](hyp:model,κ,γ,α,νm,νρ,m₁,ρ,H,hWeak),
[the on-domain target moments used](hyp:hMom), and [the same actual law target](hyp:χ),
[its value at any supplied actual population-L2 regression class is its
continuous integrated extension](goal). This states a target-definition link;
it asserts no global regression-L2 witness, raw off-domain equality or derivative formula. -/
def EvaluatesExtensionOnAvailableClasses
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (νρ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (H : Set (Z → ℝ))
    (hWeak : WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ H)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ H, Integrable (fun z => m₁ z f) (PQ.2 : Measure Z))
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ) : Prop :=
  ∀ (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z) (hPQ : (P,Q) ∈ model)
    (hγ : MemLp (γ P) 2 (trainingMarginal P : Measure Z)),
    let core := (hWeak (P,Q) hPQ).1
    let certificate := SourceRieszExtensionCoreAt.moment_exists P Q _ _ _ m₁ H core (hMom _ hPQ)
    χ P Q = extendedTarget P Q m₁ H certificate (hγ.toLp (γ P))

/-- For [the reference and actual source families](hyp:μ,model,κ,γ,Γ,α,νm,νρ,m₁,ρ,H),
[the weak kernel/Riesz data and on-domain moment integrals](hyp:hWeak,hMom),
[the same target and its available-class VALUE definition](hyp:χ,hValues),
[an actual local law rectangle](hyp:P₀,Q₀,R),
[finite anchor marginal domination by the reference](hyp:c₀,hc₀,hBound₀), and
[the actual local selected reference-class versions](hyp:hVersions),
[derive local continuous-target identification on every point of that closed rectangle](goal).
The local population classes come from the existing measure transfer. -/
lemma local_identification_of_available_extension_values
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (Γ : ProbabilityMeasure (Z × W) → Lp ℝ 2 μ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (νρ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (H : Set (Z → ℝ))
    (hWeak : WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ H)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ H, Integrable (fun z => m₁ z f) (PQ.2 : Measure Z))
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ H hWeak hMom χ)
    (P₀ : ProbabilityMeasure (Z × W)) (Q₀ : ProbabilityMeasure Z)
    (R : LocalRieszLawRectangle μ model P₀ Q₀)
    (c₀ : ℝ≥0∞) (hc₀ : c₀ ≠ ⊤)
    (hBound₀ : (trainingMarginal P₀ : Measure Z) ≤ c₀ • μ)
    (hVersions : ∀ s t : ℝ, |s| ≤ R.a → |t| ≤ R.b →
      Assumptions.IsSelectedL2Version μ (Γ (R.Ppath s t)) (γ (R.Ppath s t))) :
    LocalContinuousTargetIdentification μ model P₀ Q₀ R γ H m₁
      (fun s t => χ (R.Ppath s t) (R.Qpath s t))
      (fun s t => Lp.LpToLpOfMeasureLeSMul hc₀ hBound₀ (Γ (R.Ppath s t))) := by
  apply local_identification_from_reference_and_values μ model κ γ Γ α νm νρ m₁ ρ H
    hWeak hMom P₀ Q₀ R c₀ hc₀ hBound₀
    (fun s t => χ (R.Ppath s t) (R.Qpath s t)) hVersions
  intro s t hs ht
  have hVersion := local_selected_version_from_reference μ model P₀ Q₀ R c₀ hc₀ hBound₀
    s t hs ht _ _ (hVersions s t hs ht)
  obtain ⟨_hMeas,hPopulation,hClass⟩ := hVersion
  have hValue := hValues (R.Ppath s t) (R.Qpath s t) (R.in_model s t hs ht) hPopulation
  simpa only [hClass] using hValue

end AvailablePopulationTargetValues

end Papers.GeneralFunctional.RieszExtensionTargetBackend


namespace Papers.GeneralFunctional.RieszExtensionSourceComputeRepair
open ProbabilityTheory NaturalDifferentialProposal RieszExtensionCalculusRepair
open RieszExtensionTargetBackend TargetDifferentialComponents

variable {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- For [the reference measures and actual anchor laws](hyp:μ₁,μ₂,μW,P,Q),
[the same target and regression class](hyp:χ,Γ), [the dense raw moment domain](hyp:m₁,H),
and [an actual paired direction](hyp:d), [the first formula evaluates both
continuous integrated functionals at actual regression classes](goal).
The direction term uses the continuous extension at Γ(P); raw values outside H are not asserted. -/
def NaturalExtendedFirstFormula
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (Γ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ) (H : Set (Z₁ × Z₂ → ℝ))
    (d : RawDirection (Z₁ × Z₂) W) : Prop :=
  targetFirstRaw μ₁ μ₂ μW P Q χ d =
    extendedDomainIntegral P H (fun f => ∫ z, m₁ z f ∂(Q : Measure _))
      (lawRegressionFirst (μ₁.prod μ₂) Γ P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)) +
    extendedDomainIntegral P H (fun f => ∫ z, m₁ z f * d.2 z ∂μ₁.prod μ₂) (Γ P)

section Source
variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Kernel (Z₁ × Z₂) W)
    (m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ)
    (ρ : ((Z₁ × Z₂) × W) → ℝ → ℝ)
    (νm : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (νρ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
    (H : Set (Z₁ × Z₂ → ℝ))
    (Γ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (Α : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (r : ℝ)
local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun A => Definitions.selectedGamma valueγ (p A))
local notation "α" => (fun A B => Definitions.selectedAlpha valueα (p A) (q B))

/-- At [the represented density-bounded anchor](hyp:hAnchor,hDensity), [the direction norm laws](hyp:hG,hK), [source nuisance second derivatives](hyp:hC2), [the weak kernel/Riesz family and its integrable domain moments](hyp:hWeak,hMom), [the target's extension values on available classes](hyp:hValues), and [the selected-version owner](hyp:hOwner), [the two feasible directions and their compatible local scalar/L² frame](hyp:d,e,F) [give the actual first and mixed target formulas, together with zero diagonal curvature under regression invariance](goal). The operators and target derivative identities are derived in the proof. -/
lemma source_compute_on_compatible_frame
    (hAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q (p P) (q Q))
    (hG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (hDensity : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) P Q (p P) (q Q))
    (hC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p P) (q Q)
      normG normK r valueγ valueα)
    (hWeak : WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ H)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ H, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ H hWeak hMom χ)
    (hOwner : Assumptions.BkOwner1 μ₁ μ₂ μW M model Γ Α Γγ Γα valueγ valueα p q)
    (d e : RawDirection (Z₁ × Z₂) W)
    (F : CompatibleLawPairFrame μ₁ μ₂ μW M p q coupling P Q normG normK r d e) :
    NaturalExtendedFirstFormula μ₁ μ₂ μW P Q χ Γ m₁ H d ∧
    NaturalMixedFormula μ₁ μ₂ μW P Q χ Γ m₁ H d e ∧
    (e = d → ∀ ct : ℝ, 0 < ct →
      (∀ t : ℝ, |t| ≤ ct → Γ (signedPathLaw P
        (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t) = Γ P) →
      targetSecondRaw μ₁ μ₂ μW P Q χ d d = 0) := by
  classical
  have hC := hC2
  rw [← RawCommonVersionsProposal.nuisanceTwiceDifferentiable_anchor_congr
    μ₁ μ₂ μW M model (p P) F.p0 (q Q) F.q0 r F.p_ae F.q_ae normG normK valueγ valueα] at hC
  have hBase : RegularBase μ₁ μ₂ μW M model F.p0 F.q0 r P Q F.p0 F.q0 :=
    ⟨F.anchor, (ParametricPathComponents.density_distance_zero_of_ae _ F.p0 F.p0
      Filter.EventuallyEq.rfl).trans_le bot_le,
      (ParametricPathComponents.density_distance_zero_of_ae _ F.q0 F.q0
        Filter.EventuallyEq.rfl).trans_le bot_le⟩
  have hGamma := (hC P Q F.p0 F.q0 hBase).1
  have hVersion : ∀ A B f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model A B f g →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (Γ A) (rawGamma valueγ f g) := by
    intro A B f g hAd
    exact (hOwner.raw A B f g hAd).1
  have hFirst := law_regression_first_of_compatible_direction μ₁ μ₂ μW M model F.p0 F.q0
    normG normK r P Q F.p0 F.q0 valueγ Γ hVersion F.d0 F.local_d (hGamma.2.1 F.d0 F.local_d)
  obtain ⟨aDeriv,haDeriv,hInner,hOuter⟩ := law_regression_mixed_of_compatible_rectangle
    μ₁ μ₂ μW M model F.p0 F.q0 normG normK r P Q F.p0 F.q0 valueγ Γ hVersion
    hGamma F.d0 F.e0 F.local_d F.local_e F.rectangle
  obtain ⟨a,b,ha,hb,hRect,_hDistance⟩ := F.rectangle
  obtain ⟨b₀,b₁,hDens⟩ := hDensity
  have hLower : ∀ᵐ o ∂(μ₁.prod μ₂).prod μW, b₀ ≤ F.p0 o := by
    filter_upwards [hDens.2.2.2.2.1,F.p_ae] with o ho heq
    simpa only [heq] using ho.1
  let R := localRieszLawRectangle_of_presented_finite μ₁ μ₂ μW M model P Q F.p0 F.q0 F.anchor
    normG normK hG hK F.d0 F.e0 F.local_d.1 F.local_e.1 b₀ hDens.2.2.1 hLower a b ha hb hRect
  obtain ⟨c,hc,hBound⟩ := anchor_marginal_reference_domination (μ₁.prod μ₂) μW P Q
    (p P) (q Q) hAnchor.2.1 hAnchor.2.2.1 b₀ b₁ hDens.2.2.1
    (hDens.2.2.2.2.1.mono fun _ hz => hz.1) (hDens.2.2.2.2.1.mono fun _ hz => hz.2)
  let T : Lp ℝ 2 (μ₁.prod μ₂) →L[ℝ] PopulationL2 P := Lp.LpToLpOfMeasureLeSMul hc hBound
  let surface := fun s t => Γ (R.Ppath s t)
  let g := fun s t => T (surface s t)
  let inner := fun s => deriv (surface s) 0
  have hVersions (s t : ℝ) (hs : |s| ≤ R.a) (ht : |t| ≤ R.b) :
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (Γ (R.Ppath s t)) (γ (R.Ppath s t)) := by
    exact (hOwner.raw _ _ _ _ (Case1FeasibilityComponents.feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling
      _ _ (R.in_model s t hs ht))).1
  have hTarget := local_identification_of_available_extension_values (μ₁.prod μ₂) model κ γ Γ α
    νm νρ m₁ ρ H hWeak hMom χ hValues P Q R c hc hBound hVersions
  obtain ⟨O,hAffine⟩ := weak_local_continuous_target_operators (μ₁.prod μ₂) model κ γ α
    νm νρ m₁ ρ H hWeak hMom P Q R (fun s t => χ (R.Ppath s t) (R.Qpath s t)) g hTarget
  have hDG : ((μ₁.prod μ₂).prod μW).withDensityᵥ F.d0.1 =
      ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1 := WithDensityᵥEq.congr_ae F.d_ae.1
  have hDK : (μ₁.prod μ₂).withDensityᵥ F.d0.2 =
      (μ₁.prod μ₂).withDensityᵥ d.2 := WithDensityᵥEq.congr_ae F.d_ae.2
  have hEG : ((μ₁.prod μ₂).prod μW).withDensityᵥ F.e0.1 =
      ((μ₁.prod μ₂).prod μW).withDensityᵥ e.1 := WithDensityᵥEq.congr_ae F.e_ae.1
  have hEK : (μ₁.prod μ₂).withDensityᵥ F.e0.2 =
      (μ₁.prod μ₂).withDensityᵥ e.2 := WithDensityᵥEq.congr_ae F.e_ae.2
  have hFirstActual : HasDerivAt (fun s => surface s 0)
      (lawRegressionFirst (μ₁.prod μ₂) Γ P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)) 0 := by
    have hh := hFirst
    rw [← hFirst.deriv] at hh
    simpa only [surface,R,localRieszLawRectangle_of_presented_finite,signedTwoParameterLaw,
      Case1GapComponents.signedPathLaw_time_zero,hDG,lawRegressionFirst] using hh
  have hInnerActual (s : ℝ) (hs : |s| < aDeriv) : HasDerivAt (surface s) (inner s) 0 := by
    exact (hInner s hs).differentiableAt.hasDerivAt
  have hOuterActual : HasDerivAt inner
      (lawRegressionSecond (μ₁.prod μ₂) Γ P
        (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)
        (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1)) 0 := by
    have hh := hOuter
    rw [← hOuter.deriv] at hh
    simpa only [inner,surface,R,localRieszLawRectangle_of_presented_finite,hDG,hEG,lawRegressionSecond] using hh
  let v := lawRegressionFirst (μ₁.prod μ₂) Γ P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)
  let du := lawRegressionSecond (μ₁.prod μ₂) Γ P
    (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1)
  have hFirstPop := reference_class_derivative_to_population (μ₁.prod μ₂) P c hc hBound
    (fun s => surface s 0) v hFirstActual
  have hInnerPop (s : ℝ) (hs : |s| < min R.a aDeriv) : HasDerivAt (g s) (T (inner s)) 0 :=
    reference_class_derivative_to_population (μ₁.prod μ₂) P c hc hBound
      (surface s) (inner s) (hInnerActual s (hs.trans_le (min_le_right _ _)))
  have hOuterPop := reference_class_derivative_to_population (μ₁.prod μ₂) P c hc hBound
    inner du hOuterActual
  have hFirstχ := local_continuous_target_first (μ₁.prod μ₂) model P Q R H m₁ O
    (fun s t => χ (R.Ppath s t) (R.Qpath s t)) g hAffine (T v) hFirstPop
  -- The mixed calculus only needs the smaller positive inner-derivative neighborhood.
  have hMixedχ : HasDerivAt (fun s => deriv (fun t => χ (R.Ppath s t) (R.Qpath s t)) 0)
      (O.A (T du) + O.B (T (inner 0)) + O.C (T v)) 0 := by
    have hProxy := TargetDifferentialComponents.affine_functional_mixed O.A O.B O.C g
      (fun s => T (inner s)) (T du) (T v) (min R.a aDeriv)
      (lt_min R.positive_a haDeriv) hInnerPop hOuterPop hFirstPop
    apply hProxy.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (show -R.a < (0:ℝ) by linarith [R.positive_a]) R.positive_a] with s hs
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds (show -R.b < (0:ℝ) by linarith [R.positive_b]) R.positive_b] with t ht
    exact hAffine s t (abs_lt.mpr hs).le (abs_lt.mpr ht).le
  have hDense := ((hWeak (P,Q) hAnchor.1).1).dense
  have hB : ExtendsDomainIntegral P H (fun f => ∫ z, m₁ z f * d.2 z ∂μ₁.prod μ₂) O.B := by
    intro f hf hF
    rw [O.first_direction_agreement f hf hF]
    apply integral_congr_ae
    filter_upwards [F.d_ae.2] with z hz
    change m₁ z f * F.d0.2 z = m₁ z f * d.2 z
    rw [hz]
  have hCext : ExtendsDomainIntegral P H (fun f => ∫ z, m₁ z f * e.2 z ∂μ₁.prod μ₂) O.C := by
    intro f hf hF
    rw [O.second_direction_agreement f hf hF]
    apply integral_congr_ae
    filter_upwards [F.e_ae.2] with z hz
    change m₁ z f * F.e0.2 z = m₁ z f * e.2 z
    rw [hz]
  have hEvalA (x : Lp ℝ 2 (μ₁.prod μ₂)) := extended_integral_ref_class P H
    (fun f => ∫ z, m₁ z f ∂(Q : Measure _)) hDense O.A O.anchor_agreement (μ₁.prod μ₂) c hc hBound x
  have hEvalB (x : Lp ℝ 2 (μ₁.prod μ₂)) := extended_integral_ref_class P H
    (fun f => ∫ z, m₁ z f * d.2 z ∂μ₁.prod μ₂) hDense O.B hB (μ₁.prod μ₂) c hc hBound x
  have hEvalC (x : Lp ℝ 2 (μ₁.prod μ₂)) := extended_integral_ref_class P H
    (fun f => ∫ z, m₁ z f * e.2 z ∂μ₁.prod μ₂) hDense O.C hCext (μ₁.prod μ₂) c hc hBound x
  refine ⟨?_,?_,?_⟩
  · unfold NaturalExtendedFirstFormula targetFirstRaw Definitions.TargetFirstDerivativeNotation
    rw [hEvalA,hEvalB]
    simpa only [R,localRieszLawRectangle_of_presented_finite,signedTwoParameterLaw,
      Case1GapComponents.signedPathLaw_time_zero,hDG,hDK,g,surface,T,v,
      ContinuousLinearMap.comp_apply] using hFirstχ.deriv
  · unfold NaturalMixedFormula targetSecondRaw Definitions.MixedSecondDerivativeNotation
    rw [hEvalA,hEvalB,hEvalC]
    simpa only [R,localRieszLawRectangle_of_presented_finite,hDG,hDK,hEG,hEK,g,surface,inner,
      lawRegressionFirst,signedTwoParameterLaw,Case1GapComponents.signedPathLaw_time_zero,
      T,v,du,ContinuousLinearMap.comp_apply] using hMixedχ.deriv

  · intro hed ct hct hInv
    let cap := min R.a ct
    have hcap : 0 < cap := lt_min R.positive_a hct
    have hAffineAxis (s : ℝ) (hs : |s| ≤ cap) :
        χ (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) s)
          (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) s) =
          O.B (T (Γ P)) * s + O.A (T (Γ P)) := by
      have hsR : |s| ≤ R.a := hs.trans (min_le_left _ _)
      have hsct : |s| ≤ ct := hs.trans (min_le_right _ _)
      have hh := hAffine s 0 hsR (by simpa using R.positive_b.le)
      have hClass : g s 0 = T (Γ P) := by
        dsimp only [g,surface,R,localRieszLawRectangle_of_presented_finite]
        simpa only [signedTwoParameterLaw,Case1GapComponents.signedPathLaw_time_zero,hDG]
          using congrArg T (hInv s hsct)
      rw [hClass] at hh
      have hh' : χ (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) s)
          (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) s) =
          O.A (T (Γ P)) + s * O.B (T (Γ P)) := by
        simpa only [R,localRieszLawRectangle_of_presented_finite,signedTwoParameterLaw,
          Case1GapComponents.signedPathLaw_time_zero,hDG,hDK,zero_mul,add_zero] using hh
      rw [hh']; ring
    have hP (s : ℝ) (hs : |s| ≤ cap) : ∃ A : ProbabilityMeasure ((Z₁ × Z₂) × W),
        (A : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure +
          s • ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1 := by
      obtain ⟨A,B,hA,_hB,_hAd⟩ := hRect s 0 (hs.trans (min_le_left _ _)) (by simpa using hb.le)
      exact ⟨A,by simpa only [zero_smul,add_zero,hDG] using hA⟩
    have hQ (s : ℝ) (hs : |s| ≤ cap) : ∃ B : ProbabilityMeasure (Z₁ × Z₂),
        (B : Measure _).toSignedMeasure = (Q : Measure _).toSignedMeasure +
          s • (μ₁.prod μ₂).withDensityᵥ d.2 := by
      obtain ⟨A,B,_hA,hB,_hAd⟩ := hRect s 0 (hs.trans (min_le_left _ _)) (by simpa using hb.le)
      exact ⟨B,by simpa only [zero_smul,add_zero,hDK] using hB⟩
    have hSecond : HasDerivAt (fun s => deriv (fun t => χ
        (signedTwoParameterLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)
          (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) s t)
        (signedTwoParameterLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2)
          ((μ₁.prod μ₂).withDensityᵥ d.2) s t)) 0)
        (targetSecondRaw μ₁ μ₂ μW P Q χ d d) 0 := by
      have hh := hMixedχ
      rw [← hMixedχ.deriv] at hh
      simpa only [R,localRieszLawRectangle_of_presented_finite,hDG,hDK,hEG,hEK,hed,
        targetSecondRaw,Definitions.MixedSecondDerivativeNotation] using hh
    exact diagonal_second_zero_of_affine P Q
      (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) ((μ₁.prod μ₂).withDensityᵥ d.2)
      χ cap (O.B (T (Γ P))) (O.A (T (Γ P))) _ hcap hP hQ hAffineAxis hSecond

/-- For [the source anchor and density bounds](hyp:hAnchor,hDensity),
[the source finite-direction norm laws](hyp:hG,hK), [positive local and invariant caps](hyp:hr,ct,hct),
[convexity of the slice class](hyp:hConvex), [the source nuisance regularity](hyp:hC2),
[the weak Riesz/kernel data and domain moments](hyp:hWeak,hMom),
[the available-class definition of this same target](hyp:hValues), and
[the selected-version owner](hyp:hOwner), [all finite feasible law directions have
first and diagonal formulas, all admitted finite pairs have the mixed formula,
and source-cap regression invariance gives zero diagonal target curvature](goal).
Only the first formula changes its off-domain target-direction term to the continuous extension.
The legacy mixed and diagonal formulas and their direction quantifiers are retained. -/
-- Saved legacy API; its statement and proof remain available for interface comparison.
-- keep: Public extended-target natural-law differential variant retained under its
-- own original hypotheses; not claimed as the current registered proposition.
theorem SourceCompute2ndOrderDifferentialExtendedNaturalLaw
    (hAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q (p P) (q Q))
    (hG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (hDensity : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) P Q (p P) (q Q))
    (hC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p P) (q Q)
      normG normK r valueγ valueα)
    (hWeak : WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ H)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ H, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ H hWeak hMom χ)
    (hOwner : Assumptions.BkOwner1 μ₁ μ₂ μW M model Γ Α Γγ Γα valueγ valueα p q)
    (hr : 0 < r) (hConvex : Convex ℝ M) (ct : ℝ) (hct : 0 < ct) :
    let S := {d | FiniteLawDirection μ₁ μ₂ μW model P Q normG normK d}
    (∀ d ∈ S,
      Assumptions.TargetDerivativeSupport μ₁ μ₂ Q (marginalDensity μW (p P)) {d} →
      NaturalExtendedFirstFormula μ₁ μ₂ μW P Q χ Γ m₁ H d) ∧
    (∀ d ∈ S, ∀ e ∈ S, FeasibleLawPair μ₁ μ₂ μW model P Q d e →
      Assumptions.TargetDerivativeSupport μ₁ μ₂ Q (marginalDensity μW (p P)) {d,e} →
      NaturalMixedFormula μ₁ μ₂ μW P Q χ Γ m₁ H d e) ∧
    (∀ d ∈ S,
      Assumptions.TargetDerivativeSupport μ₁ μ₂ Q (marginalDensity μW (p P)) {d} →
      NaturalDiagonalFormula μ₁ μ₂ μW P Q χ Γ m₁ H d) ∧
    (∀ d ∈ S,
      (∀ t : ℝ, |t| ≤ ct → Γ (signedPathLaw P
        (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t) = Γ P) →
      targetSecondRaw μ₁ μ₂ μW P Q χ d d = 0) := by
  have hPair (d e : RawDirection (Z₁ × Z₂) W)
      (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
      (he : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e)
      (hp : FeasibleLawPair μ₁ μ₂ μW model P Q d e) :
      NaturalExtendedFirstFormula μ₁ μ₂ μW P Q χ Γ m₁ H d ∧
      NaturalMixedFormula μ₁ μ₂ μW P Q χ Γ m₁ H d e ∧
      (e = d → ∀ ct : ℝ, 0 < ct →
        (∀ t : ℝ, |t| ≤ ct → Γ (signedPathLaw P
          (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t) = Γ P) →
        targetSecondRaw μ₁ μ₂ μW P Q χ d d = 0) := by
    obtain ⟨F⟩ := compatible_frame_of_natural_pair μ₁ μ₂ μW M hConvex p q coupling
      P Q hAnchor.1 normG normK hG hK r hr d e hd he hp
    exact source_compute_on_compatible_frame
      (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M)
      (p := p) (q := q) (coupling := coupling) (P := P)
      (Q := Q) (normG := normG) (normK := normK) (κ := κ)
      (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ)
      (H := H) (Γ := Γ) (Α := Α) (Γγ := Γγ)
      (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (χ := χ)
      (r := r)
      (hAnchor := hAnchor) (hG := hG) (hK := hK) (hDensity := hDensity)
      (hC2 := hC2) (hWeak := hWeak) (hMom := hMom) (hValues := hValues)
      (hOwner := hOwner) (d := d) (e := e) (F := F)
  have hDiagPair (d : RawDirection (Z₁ × Z₂) W)
      (hd : FiniteLawDirection μ₁ μ₂ μW model P Q normG normK d) :
      FeasibleLawPair μ₁ μ₂ μW model P Q d d := by
    obtain ⟨a,ha,hPath⟩ := hd.2
    exact law_path_diagonal_pair μ₁ μ₂ μW model P Q d a ha hPath
  refine ⟨?_,?_,?_,?_⟩
  · intro d hd _hSupport
    exact (hPair d d hd.1 hd.1 (hDiagPair d hd)).1
  · intro d hd e he hp _hSupport
    exact (hPair d e hd.1 he.1 hp).2.1
  · intro d hd _hSupport
    exact diagonal_formula_of_mixed μ₁ μ₂ μW P Q χ Γ m₁ H d
      (hPair d d hd.1 hd.1 (hDiagPair d hd)).2.1
  · intro d hd hInv
    exact (hPair d d hd.1 hd.1 (hDiagPair d hd)).2.2 rfl ct hct hInv

end Source
end Papers.GeneralFunctional.RieszExtensionSourceComputeRepair
end VerifiedRieszCompute39Packet


section VerifiedExplicitTargetBackend16Packet
/-! Scratch extension-target interfaces. No source registration or off-domain
raw-target identity is asserted. Kernel verification has not run. -/
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal

namespace Papers.GeneralFunctional.RieszExtensionTargetBackend

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- For [the reference measures](hyp:μ₁,μ₂,μW), [raw slice class and law model](hyp:M,model),
[the actual two-law target](hyp:χ) and [the slice integrand](hyp:Φ),
[every admissible raw presentation has an integrable slice integrand whose integral
is the same actual target](goal). The target may be its continuous integrated extension. -/
-- @node: ass:target-slice-integral
def TargetSliceIntegralForχ
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ) : Prop :=
  ∀ P Q p q, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q p q →
    Integrable (fun z₁ => Φ z₁ (Definitions.ConditionalDensitySlices p q z₁).1
      (Definitions.ConditionalDensitySlices p q z₁).2) μ₁ ∧
    χ P Q = ∫ z₁, Φ z₁ (Definitions.ConditionalDensitySlices p q z₁).1
      (Definitions.ConditionalDensitySlices p q z₁).2 ∂μ₁

-- keep: Saved declaration targetSliceIntegralForχ_raw_iff retained for earlier
-- verified endpoint/API comparison under the explicit old-proof preservation
-- instruction; no current production caller is claimed.
/-- For [reference measures, slice class and model](hyp:μ₁,μ₂,μW,M,model),
[the raw moment map and regression family](hyp:m₁,γ), and [the slice integrand](hyp:Φ),
[specializing the explicit-target predicate to the old raw target gives exactly
its original source predicate](goal). The old predicate and proofs remain available. -/
lemma targetSliceIntegralForχ_raw_iff
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ)
    (γ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ) :
    TargetSliceIntegralForχ μ₁ μ₂ μW M model (Definitions.CsTargetFunctional m₁ γ) Φ ↔
      Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ := Iff.rfl

-- keep: Saved declaration targetSliceIntegralForχ_congr retained for earlier verified
-- endpoint/API comparison under the explicit old-proof preservation instruction; no
-- current production caller is claimed.
/-- For [reference measures, slice class and model](hyp:μ₁,μ₂,μW,M,model),
[two actual targets and a common slice integrand](hyp:χ,ψ,Φ), assume
[target equality on each admitted presentation](hyp:hEqual) and
[the first target's slice identity](hyp:hSlice).
[The second target has the identical slice representation and integrability](goal).
No equality at laws outside the admitted source domain is required. -/
lemma targetSliceIntegralForχ_congr
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (χ ψ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
    (hEqual : ∀ P Q p q,
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q p q → χ P Q = ψ P Q)
    (hSlice : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ) :
    TargetSliceIntegralForχ μ₁ μ₂ μW M model ψ Φ := by
  intro P Q p q hAdmissible
  obtain ⟨hIntegrable,hIdentity⟩ := hSlice P Q p q hAdmissible
  exact ⟨hIntegrable,(hEqual P Q p q hAdmissible).symm.trans hIdentity⟩

-- keep: Saved declaration csMinimaxRisk_congr_on_class retained for earlier verified
-- endpoint/API comparison under the explicit old-proof preservation instruction; no
-- current production caller is claimed.
/-- For [two law-indexed targets](hyp:χ,ψ), [a positive sample count](hyp:N,hN),
[a valid quantile level](hyp:ξ,hξ) and [the actual candidate law class](hyp:C),
assume [the two targets agree on that class](hyp:hEqual).
[Their complete minimax quantile risks on that same class are equal](goal).
The result asserts no target equality outside C. -/
lemma csMinimaxRisk_congr_on_class {Z : Type*} [MeasurableSpace Z]
    (χ ψ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (N : ℕ) (hN : 0 < N) (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1)
    (C : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (hEqual : ∀ P Q, (P,Q) ∈ C → χ P Q = ψ P Q) :
    Definitions.CsMinimaxRisk χ N hN ξ hξ C =
      Definitions.CsMinimaxRisk ψ N hN ξ hξ C := by
  unfold Definitions.CsMinimaxRisk
  congr 1
  funext estimator PQ
  rw [hEqual PQ.val.1 PQ.val.2 PQ.property]

/-! Additive actual-target slice calculus. The existing dominated proofs are
adapted only to make the same source target explicit; no raw moment extension
identity or nuisance-domain membership is assumed. UNCOMPILED. -/
open Filter
open scoped Topology
open Case1GapComponents

/-- For [reference measures and the actual slice/model domain](hyp:μ₁,μ₂,μW,M,model),
[anchor densities, direction norms and neighborhood radius](hyp:phat,qhat,normG,normK,r),
[the actual target and slice integrand](hyp:χ,Φ), assume
[its slice representation](hyp:hrep), [the source dominated derivative bounds](hyp:hdom),
[the base laws and raw densities](hyp:P,Q,p,q), [two finite local directions](hyp:d₀,d₁,hl₀,hl₁),
[a regular base](hyp:hbase) and [their admitted regular rectangle](hyp:hrect).
[The actual target's first derivative equals the integral of the first slice derivative](goal).
The proof uses the target identity only on the actual local law path. -/
lemma target_first_as_slice_integral_forχ {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞) (r : ℝ)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
    (hrep : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (hdom : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model phat qhat normG normK r Φ)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ) (d₀ d₁ : RawDirection (Z₁ × Z₂) W)
    (hbase : RegularBase μ₁ μ₂ μW M model phat qhat r P Q p q)
    (hl₀ : LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d₀)
    (hl₁ : LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d₁)
    (hrect : RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q d₀ d₁) :
    targetFirstRaw μ₁ μ₂ μW P Q χ d₁ =
      ∫ z, sliceTargetFirst Φ p q d₁ z ∂μ₁ := by
  obtain ⟨a,b,ha,hb,hPresented,B₀,B₁,B₂,hB₀,hB₁,_hB₂,hmeas,hAE⟩ := hdom P Q p q hbase d₀ d₁ hl₀ hl₁ hrect
  let F : ℝ → ℝ → Z₁ → ℝ := fun s t z => Φ z
    (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d₀.1 d₁.1 s t)
      (Definitions.twoParameterDensity q d₀.2 d₁.2 s t) z).1
    (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d₀.1 d₁.1 s t)
      (Definitions.twoParameterDensity q d₀.2 d₁.2 s t) z).2
  have hfirst : HasDerivAt (fun t => ∫ z, F 0 t z ∂μ₁) (∫ z, deriv (fun t => F 0 t z) 0 ∂μ₁) 0 := by
    apply dominated_derivative_at_zero μ₁ (F 0) B₀ B₁ b hb hB₀ hB₁
      (fun t ht => (hmeas 0 t (by simpa using ha.le) ht).1)
      (hmeas 0 0 (by simpa using ha.le) (by simpa using hb.le)).2.1
    filter_upwards [hAE] with z hz
    intro t ht
    exact ⟨(hz 0 t (by simpa using ha.le) ht).1,(hz 0 t (by simpa using ha.le) ht).2.2.1,(hz 0 t (by simpa using ha.le) ht).2.2.2.1⟩
  have heq : (fun t => χ
      (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d₁.1) t)
      (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d₁.2) t)) =ᶠ[𝓝 0]
      (fun t => ∫ z, F 0 t z ∂μ₁) := by
    filter_upwards [Ioo_mem_nhds (show -b < (0 : ℝ) by linarith) hb] with t ht
    have hAd := rectangle_actual_admissible μ₁ μ₂ μW M model P Q p q d₀ d₁ a b 0 t hPresented
      (by simpa using ha.le) (abs_lt.mpr ht).le
    have hrep' := (hrep _ _ _ _ hAd).2
    simpa only [signedTwoParameterLaw,signedPathLaw_time_zero,F] using hrep'
  have hpath := hfirst.congr_of_eventuallyEq heq
  change deriv _ 0= _
  rw [hpath.deriv]
  congr 1
  funext z
  simp only [F,sliceTargetFirst]
  congr 1
  funext t
  have hp₀ : Definitions.twoParameterDensity p d₀.1 d₁.1 0 t=Definitions.affineDensity p d₁.1 t := by
    funext x
    simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
  have hq₀ : Definitions.twoParameterDensity q d₀.2 d₁.2 0 t=Definitions.affineDensity q d₁.2 t := by
    funext x
    simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
  rw [hp₀,hq₀]

/-- For [reference measures and actual slice/model domain](hyp:μ₁,μ₂,μW,M,model),
[anchor densities, direction norms and neighborhood radius](hyp:phat,qhat,normG,normK,r),
[the actual target and slice integrand](hyp:χ,Φ), assume
[its slice representation](hyp:hrep), [the source dominated derivative bounds](hyp:hdom),
[the base laws and raw densities](hyp:P,Q,p,q), [two finite local directions](hyp:d₀,d₁,hl₀,hl₁),
[a regular base](hyp:hbase) and [their actual regular rectangle](hyp:hrect).
[The same target's mixed derivative equals the integral of its mixed slice derivative](goal),
using the existing fixed-path common almost-everywhere domination. -/
lemma target_second_as_slice_integral_forχ {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞) (r : ℝ)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
    (hrep : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (hdom : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model phat qhat normG normK r Φ)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ) (d₀ d₁ : RawDirection (Z₁ × Z₂) W)
    (hbase : RegularBase μ₁ μ₂ μW M model phat qhat r P Q p q)
    (hl₀ : LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d₀)
    (hl₁ : LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d₁)
    (hrect : RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q d₀ d₁) :
    targetSecondRaw μ₁ μ₂ μW P Q χ d₀ d₁ =
      ∫ z, sliceTargetSecond Φ p q d₀ d₁ z ∂μ₁ := by
  obtain ⟨a,b,ha,hb,hPresented,B₀,B₁,B₂,hB₀,hB₁,hB₂,hmeas,hAE⟩ := hdom P Q p q hbase d₀ d₁ hl₀ hl₁ hrect
  let F : ℝ → ℝ → Z₁ → ℝ := fun s t z => Φ z
    (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d₀.1 d₁.1 s t)
      (Definitions.twoParameterDensity q d₀.2 d₁.2 s t) z).1
    (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d₀.1 d₁.1 s t)
      (Definitions.twoParameterDensity q d₀.2 d₁.2 s t) z).2
  have hout := dominated_mixed_derivative_at_zero μ₁ F B₀ B₁ B₂ a b ha hb hB₀ hB₁ hB₂ hmeas hAE
  have heq : (fun s => deriv (fun t => χ
      (signedTwoParameterLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d₀.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ d₁.1) s t)
      (signedTwoParameterLaw Q ((μ₁.prod μ₂).withDensityᵥ d₀.2) ((μ₁.prod μ₂).withDensityᵥ d₁.2) s t)) 0) =ᶠ[𝓝 0]
      (fun s => deriv (fun t => ∫ z, F s t z ∂μ₁) 0) := by
    filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with s hs
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds (show -b < (0 : ℝ) by linarith) hb] with t ht
    exact (hrep _ _ _ _ (rectangle_actual_admissible μ₁ μ₂ μW M model P Q p q d₀ d₁ a b s t hPresented
      (abs_lt.mpr hs).le (abs_lt.mpr ht).le)).2
  have hpath := hout.congr_of_eventuallyEq heq
  change deriv _ 0= _
  rw [hpath.deriv]
  rfl

/-! UNCOMPILED χ-explicit geometry ports. The two old proof bodies are retained
verbatim after theorem renaming; only the three unused Riesz/raw-target hypotheses
are removed from their interfaces. All original radii, classes and sample regimes remain. -/
section ExplicitTargetCase1Geometry
open Filter
open scoped NNReal Topology
open RawCommonVersionsProposal Case1FeasibilityComponents Case1GapComponents Case1HellingerComponents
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
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)


set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
/-- From [the admissible anchor and density bounds](hyp:h_anchor,h_density),
[direction norms and their modulation bounds](hyp:h_normG,h_normK,h_normModG,h_normModK),
[positive neighborhood constants](hyp:h_neighborhood),
[nuisance derivatives, bounds, Taylor errors and derivative changes](hyp:h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change),
[target derivatives and Hessian bounds](hyp:h_targetC2,h_hessian),
[nontrivial slicing and convex integrable slices](hyp:h_nontrivial,h_convex),
[nuisance slice dependence and dominated slice derivatives](hyp:h_slice,h_dominated),
[finite feasible directions, invariant classes and rectangles](hyp:h_directions,h_invariant,h_rectangle),
[nonzero mixed and parametric derivatives](hyp:h_mixed,h_parametric),
[the selected-version owner](hyp:h_owner), [an interior quantile](hyp:h_quantile),
[a positive radius-floor constant](hyp:h_floorConstant), [modulation feasibility](hyp:h_modulation),
[a positive amplitude cap within the original budgets](hyp:a₀,ha₀,hcap),
[vanishing ordered nuisance tolerances](hyp:εγ,εα,hvanish,horder),
[positive partition sizes and paired measurable cells](hyp:m,hm,B,hB),
[the original eight integral balances](hyp:hpartition) and
[the curvature-dependent amplitude bound](hyp:hbalance),
[the Case1 alternatives eventually lie in the same fitted class and within the original
density-distance budget](goal). The retained proof uses no Riesz-domain hypothesis. -/
lemma anchor_case1_feasible_forχ
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat p0 q0)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat p0 q0 b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model p0 q0
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat p0 q0 normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat p0 q0
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat p0 q0 normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model p0 q0 normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model p0 q0 normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model p0 q0 normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) p0 q0 valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat p0 q0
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
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW p0 q0 Φ dd.1 dd.2 (B N))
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
          (Definitions.Case1Alternatives p0 q0 dd.1 dd.2 ψ ab.1 ab.2).1
          p0 ≤ ENNReal.ofReal (r / 2) ∧
        densityDistance (μ₁.prod μ₂)
          (Definitions.Case1Alternatives p0 q0 dd.1 dd.2 ψ ab.1 ab.2).2
          q0 ≤ ENNReal.ofReal (r / 2) := by
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hLχ₂ : 0 < Lχ₂ := h_neighborhood.2.2.2.2.1
  have hLχ₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  have hcaps : a₀ ≤ 1 ∧ a₀ ≤ r/4 ∧ a₀ ≤ b₀/4 ∧ a₀ ≤ ct/4 := by simpa only [le_min_iff] using hcap
  have hr4 : 4*a₀ ≤ r := by linarith [hcaps.2.1]
  have hct4 : 4*a₀ ≤ ct := by linarith [hcaps.2.2.2]
  have hfd₀ := (h_directions.2 d₀ (by simp)).1
  have hfd₁ := (h_directions.2 d₁ (by simp)).1
  have hdd := oriented_finite_and_norm μ₁ μ₂ μW normG normK h_normG h_normK Phat Qhat χ d₀ d₁ hfd₀ hfd₁
  refine ⟨0,?_⟩
  intro N _hN signs
  let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
  let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
  let a := ab.1
  let b := ab.2
  let u₀ := modulateRaw ψ dd.1
  let u₁ := modulateRaw ψ dd.2
  let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ a b
  have hRect := case1_selected_rectangle μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK χ d₀ d₁ ct Lχ₃ a₀
    hLχ₃ ha₀ hbalance (fun ψ hm hb => (h_rectangle ψ hm hb).1) Φ (hm N) (B N) (hB N) (hpartition N) signs
  have hSc := scale_bounds (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀ hL₁ hL₂ hLχ₂ hRect.1 ha₀
  have ha : 0 ≤ a := hSc.1
  have hb : 0 ≤ b := hSc.2.1
  have hba : b ≤ a := hSc.2.2.1
  have haa : a ≤ a₀ := hSc.2.2.2.1
  have hbb : b ≤ a₀ := hba.trans haa
  have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable (hm N) (B N) (hB N) signs
  have hbψ (x : Z₁) : |ψ x| ≤ 1 := by
    have hh := PairedBumpComponents.bump_square_one (hm N) (B N) (hB N) signs x
    change ψ x^2=1 at hh
    nlinarith [sq_abs (ψ x),abs_nonneg (ψ x)]
  have hu₀ := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK
    dd.1 hdd.1 hdd.2.2.1 ψ hmψ hbψ
  have hu₁ := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK
    dd.2 hdd.2.1 hdd.2.2.2 ψ hmψ hbψ
  obtain ⟨hBaseA,R,S,_hR,_hS,hBaseM,hDom₀,hDom₁⟩ := two_coordinate_domains μ₁ μ₂ μW normG normK M model Phat Qhat
    p0 q0 u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2 hu₀.2.1 hu₁.2.1 r ct a₀ a b ha₀ ha hb haa hbb hr4 hct4 hRect.2
  have hs : |a| ≤ ct := by rw [abs_of_nonneg ha]; linarith
  have ht : |b| ≤ ct := by rw [abs_of_nonneg hb]; linarith
  let pM := Definitions.affineDensity p0 u₀.1 a
  let qM := Definitions.affineDensity q0 u₀.2 a
  let pF := Definitions.twoParameterDensity p0 u₀.1 u₁.1 a b
  let qF := Definitions.twoParameterDensity q0 u₀.2 u₁.2 a b
  have hFinalAd : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model PQ.1 PQ.2 pF qF :=
    rawAlternativeLaws_admissible μ₁ μ₂ μW M model Phat Qhat p0 q0 dd.1 dd.2 ψ ct hRect.2 a b hs ht
  have hOwnA := actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
    Phat Qhat p0 q0 h_anchor
  have hOwnM := actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner R S pM qM hBaseM.1
  have hOwnF := actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner PQ.1 PQ.2 pF qF hFinalAd
  let gA := rawGamma valueγ p0 q0
  let gM := rawGamma valueγ pM qM
  let gF := rawGamma valueγ pF qF
  let aA := rawAlpha valueα p0 q0
  let aM := rawAlpha valueα pM qM
  let aF := rawAlpha valueα pF qF
  have hgA : AEStronglyMeasurable gA (μ₁.prod μ₂) := hOwnA.2.2.1
  have haA : AEStronglyMeasurable aA (μ₁.prod μ₂) := hOwnA.2.2.2.1
  have hRepMarg := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW Phat p0 h_anchor.2.1
  have hACa : (trainingMarginal Phat : Measure _) ≪ μ₁.prod μ₂ := by
    rw [← hRepMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hgM : AEStronglyMeasurable gM (trainingMarginal Phat : Measure _) := (hOwnM.2.2.1).mono_ac hACa
  have haM : AEStronglyMeasurable aM (trainingMarginal Phat : Measure _) := (hOwnM.2.2.2.1).mono_ac hACa
  have hgF : AEStronglyMeasurable gF (trainingMarginal Phat : Measure _) := (hOwnF.2.2.1).mono_ac hACa
  have haF : AEStronglyMeasurable aF (trainingMarginal Phat : Measure _) := (hOwnF.2.2.2.1).mono_ac hACa
  let Dg₀ := l2First (μ₁.prod μ₂) (rawGamma valueγ) p0 q0 u₀
  let Da₀ := l2First (μ₁.prod μ₂) (rawAlpha valueα) p0 q0 u₀
  let Dg₁ := l2First (μ₁.prod μ₂) (rawGamma valueγ) pM qM u₁
  let Da₁ := l2First (μ₁.prod μ₂) (rawAlpha valueα) pM qM u₁
  have hDg₀ : AEStronglyMeasurable Dg₀ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) p0 q0 u₀)).aestronglyMeasurable
  have hDa₀ : AEStronglyMeasurable Da₀ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawAlpha valueα) p0 q0 u₀)).aestronglyMeasurable
  have hDg₁ : AEStronglyMeasurable Dg₁ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) pM qM u₁)).aestronglyMeasurable
  have hDa₁ : AEStronglyMeasurable Da₁ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawAlpha valueα) pM qM u₁)).aestronglyMeasurable
  have hBound₀ := (h_nuisanceBounds Phat Qhat p0 q0 hBaseA).1 u₀ hDom₀.1
  have hBound₁ := (h_nuisanceBounds R S pM qM hBaseM).1 u₁ hDom₁.1
  have hRem₀ := h_remainder Phat Qhat p0 q0 hBaseA u₀ (2*a₀) a hDom₀
  have hRem₁ := h_remainder R S pM qM hBaseM u₁ (2*a₀) b hDom₁
  have hpF : Definitions.affineDensity pM u₁.1 b = pF := by funext x; rfl
  have hqF : Definitions.affineDensity qM u₁.2 b = qF := by funext x; rfl
  rw [hpF,hqF] at hRem₁
  have hStep₀ := paired_unit_step_error (trainingMarginal Phat) gA gM aA aM Dg₀ Da₀
    (hgA.mono_ac hACa) hgM (haA.mono_ac hACa) haM hDg₀ hDa₀
    a L₁ L₂ (rawDirectionNorm μ₁ μ₂ μW normG normK u₀) hL₁.le hL₂.le ⟨ENNReal.toReal_nonneg,hu₀.2.1⟩ hBound₀ hRem₀
  have hStep₁ := paired_unit_step_error (trainingMarginal Phat) gM gF aM aF Dg₁ Da₁
    hgM hgF haM haF hDg₁ hDa₁
    b L₁ L₂ (rawDirectionNorm μ₁ μ₂ μW normG normK u₁) hL₁.le hL₂.le ⟨ENNReal.toReal_nonneg,hu₁.2.1⟩ hBound₁ hRem₁
  have hgInv : gM =ᵐ[μ₁.prod μ₂] gA :=
    AEInvariantComponents.normalized_gamma_invariant_ae μ₁ μ₂ μW normG normK
      p0 q0 valueγ d₀ ψ
      (AEInvariantComponents.paired_bump_range_finite (hm N) (B N) (hB N) signs)
      a ct hbψ hs (fun t ht => (h_invariant t ht).1)
  have hgInvActual : gM =ᵐ[(trainingMarginal Phat : Measure _)] gA := hACa.ae_le hgInv
  let Cg := L₁*b+L₂*b^2
  let Ca := L₁*(a+b)+L₂*(a+b)^2
  have hGamma : eLpNorm (fun z => gF z-gA z) 2 (trainingMarginal Phat : Measure _) ≤ ENNReal.ofReal Cg := by
    have hNorm : eLpNorm (fun z => gF z-gA z) 2 (trainingMarginal Phat : Measure _) =
        eLpNorm (fun z => gF z-gM z) 2 (trainingMarginal Phat : Measure _) :=
      eLpNorm_congr_ae (hgInvActual.mono fun z hz => by
        change gF z-gA z = gF z-gM z
        rw [hz])
    rw [hNorm]
    simpa only [abs_of_nonneg hb] using hStep₁.1
  have hAlpha : eLpNorm (fun z => aF z-aA z) 2 (trainingMarginal Phat : Measure _) ≤ ENNReal.ofReal Ca := by
    have h0 : eLpNorm (fun z => aM z-aA z) 2 (trainingMarginal Phat : Measure _) ≤ ENNReal.ofReal (L₁*a+L₂*a^2) := by
      simpa only [abs_of_nonneg ha] using hStep₀.2
    have h1 : eLpNorm (fun z => aF z-aM z) 2 (trainingMarginal Phat : Measure _) ≤ ENNReal.ofReal (L₁*b+L₂*b^2) := by
      simpa only [abs_of_nonneg hb] using hStep₁.2
    have hC0 : 0 ≤ L₁*a+L₂*a^2 := add_nonneg (mul_nonneg hL₁.le ha) (mul_nonneg hL₂.le (sq_nonneg a))
    have hC1 : 0 ≤ L₁*b+L₂*b^2 := add_nonneg (mul_nonneg hL₁.le hb) (mul_nonneg hL₂.le (sq_nonneg b))
    have hTwo := two_step_error (trainingMarginal Phat : Measure _) aA aM aF (haA.mono_ac hACa) haM haF
      (L₁*a+L₂*a^2) (L₁*b+L₂*b^2) hC0 hC1 h0 h1
    apply hTwo.trans
    apply ENNReal.ofReal_le_ofReal
    dsimp only [Ca]
    nlinarith [mul_nonneg hL₂.le (mul_nonneg ha hb)]
  have hDP := two_parameter_distance ((μ₁.prod μ₂).prod μW) p0 u₀.1 u₁.1 hu₀.1.1 hu₁.1.1 hu₀.2.2.1 hu₁.2.2.1 a b
  have hDQ := two_parameter_distance (μ₁.prod μ₂) q0 u₀.2 u₁.2 hu₀.1.2.2.1 hu₁.1.2.2.1 hu₀.2.2.2 hu₁.2.2.2 a b
  have hDPr : densityDistance ((μ₁.prod μ₂).prod μW) pF p0 ≤ ENNReal.ofReal (r/2) := by
    apply hDP.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.1]
  have hDQr : densityDistance (μ₁.prod μ₂) qF q0 ≤ ENNReal.ofReal (r/2) := by
    apply hDQ.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.1]
  have hb₀ : 0 < b₀ := h_density.2.2.1
  have hDPb : densityDistance ((μ₁.prod μ₂).prod μW) pF p0 ≤ ENNReal.ofReal b₀ := by
    apply hDP.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.2.1]
  have hJoint := measure_le_twice ((μ₁.prod μ₂).prod μW) Phat PQ.1 p0 pF h_density.1 hFinalAd.2.1 b₀ hb₀
    (h_density.2.2.2.2.1.mono fun _ hz => hz.1) hDPb
  have hMarg := training_marginal_domination Phat PQ.1 hJoint
  have hAC : (trainingMarginal PQ.1 : Measure _) ≪ μ₁.prod μ₂ :=
    (Measure.absolutelyContinuous_of_le_smul hMarg).trans hACa
  have hGc := l2_transfer_twice (trainingMarginal PQ.1 : Measure _) (trainingMarginal Phat : Measure _) hMarg (fun z => gF z-gA z) Cg hGamma
  have hAc := l2_transfer_twice (trainingMarginal PQ.1 : Measure _) (trainingMarginal Phat : Measure _) hMarg (fun z => aF z-aA z) Ca hAlpha
  have hCal := error_calibration a b L₁ L₂ ha hb hba (haa.trans hcaps.1) hL₁.le hL₂.le
  have hGbudget : 2*Cg ≤ (εγ N : ℝ) := hCal.1.trans hSc.2.2.2.2.2.1
  have hAbudget : 2*Ca ≤ (εα N : ℝ) := hCal.2.trans hSc.2.2.2.2.1
  have hGe : eLpNorm (fun z => gA z-gF z) 2 (trainingMarginal PQ.1 : Measure _) ≤ (εγ N : ℝ≥0∞) := by
    have heq : (fun z => gA z-gF z) = -(fun z => gF z-gA z) := by funext z; simp only [Pi.neg_apply]; ring
    rw [heq,eLpNorm_neg]
    simpa using hGc.trans (ENNReal.ofReal_le_ofReal hGbudget)
  have hAe : eLpNorm (fun z => aA z-aF z) 2 (trainingMarginal PQ.1 : Measure _) ≤ (εα N : ℝ≥0∞) := by
    have heq : (fun z => aA z-aF z) = -(fun z => aF z-aA z) := by funext z; simp only [Pi.neg_apply]; ring
    rw [heq,eLpNorm_neg]
    simpa using hAc.trans (ENNReal.ofReal_le_ofReal hAbudget)
  have hAnchorG : gA =ᵐ[(trainingMarginal PQ.1 : Measure _)] γ Phat :=
    hAC.ae_le hOwnA.2.2.2.2.1
  have hAnchorA : aA =ᵐ[(trainingMarginal PQ.1 : Measure _)] α Phat Qhat :=
    hAC.ae_le hOwnA.2.2.2.2.2
  have hGeStat : eLpNorm (fun z => γ Phat z-gF z) 2 (trainingMarginal PQ.1 : Measure _) ≤
      (εγ N : ℝ≥0∞) := by
    have hEq : (fun z => γ Phat z-gF z) =ᵐ[(trainingMarginal PQ.1 : Measure _)] (fun z => gA z-gF z) := by
      filter_upwards [hAnchorG] with z hz
      rw [hz]
    rw [eLpNorm_congr_ae hEq]
    exact hGe
  have hAeStat : eLpNorm (fun z => α Phat Qhat z-aF z) 2 (trainingMarginal PQ.1 : Measure _) ≤
      (εα N : ℝ≥0∞) := by
    have hEq : (fun z => α Phat Qhat z-aF z) =ᵐ[(trainingMarginal PQ.1 : Measure _)] (fun z => aA z-aF z) := by
      filter_upwards [hAnchorA] with z hz
      rw [hz]
    rw [eLpNorm_congr_ae hEq]
    exact hAe
  have hClass := fitted_membership_of_raw_errors μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
    PQ.1 PQ.2 pF qF hFinalAd (γ Phat) (α Phat Qhat) hOwnA.1 hOwnA.2.1
    (εγ N) (εα N) hAC hGeStat hAeStat
  exact ⟨hClass,hDPr,hDQr⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
/-- Use [the anchor laws and density certificate](hyp:h_anchor,h_density),
[the direction norm and modulation inequalities](hyp:h_normG,h_normK,h_normModG,h_normModK),
[the positive local radii and derivative constants](hyp:h_neighborhood),
[nuisance differentiability, derivative bounds and Taylor controls](hyp:h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change),
[target differentiability and Hessian controls](hyp:h_targetC2,h_hessian),
[a nontrivial slicing measure with convex integrable slices](hyp:h_nontrivial,h_convex),
[slice dependence and dominated slice calculus](hyp:h_slice,h_dominated),
[the finite feasible directions and class invariance](hyp:h_directions,h_invariant),
[the actual rectangles and nonzero derivatives](hyp:h_rectangle,h_mixed,h_parametric),
[the owner of the selected nuisance versions](hyp:h_owner),
[the quantile level and positive floor constant](hyp:h_quantile,h_floorConstant),
[bounded-modulation feasibility](hyp:h_modulation),
[a positive amplitude cap below the original radii](hyp:a₀,ha₀,hcap),
[vanishing nuisance tolerances in Case1 order](hyp:εγ,εα,hvanish,horder),
[positive partition sizes and paired measurable partitions](hyp:m,hm,B,hB),
[the eight weight balances](hyp:hpartition),
[the curvature-dependent cap and testing-size bound](hyp:hbalance,hsize).
[The unchanged alternative family eventually satisfies the original joint-sample
Hellinger budget](goal). No target equality outside the admitted laws is used. -/
lemma anchor_case1_hellinger_forχ
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat p0 q0)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat p0 q0 b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model p0 q0
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat p0 q0 normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat p0 q0
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat p0 q0 normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model p0 q0 normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model p0 q0 normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model p0 q0 normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) p0 q0 valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat p0 q0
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
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW p0 q0 Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    (hsize : ∀ N, ∀ hN : 0 < N, m N = (Definitions.TestingParameters N hN ξ h_quantile).2.1)
    :
    let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 0 < N →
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
        (fun x => (mix.rnDeriv (μ + mix) x).toReal) ≤ (2 * ξ - 1) ^ 2 / 4 := by
  classical
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hLχ₂ : 0 < Lχ₂ := h_neighborhood.2.2.2.2.1
  have hLχ₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  have hcaps : a₀ ≤ 1 ∧ a₀ ≤ r/4 ∧ a₀ ≤ b₀/4 ∧ a₀ ≤ ct/4 := by simpa only [le_min_iff] using hcap
  have hfd₀ := (h_directions.2 d₀ (by simp)).1
  have hfd₁ := (h_directions.2 d₁ (by simp)).1
  have hdd := oriented_finite_and_norm μ₁ μ₂ μW normG normK h_normG h_normK Phat Qhat χ d₀ d₁ hfd₀ hfd₁
  have hdn₀ := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.1 hdd.1 hdd.2.2.1
  have hdn₁ := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.2 hdd.2.1 hdd.2.2.2
  have hI : 0 < I := by
    have hden : 0 < 16*(Lχ₃+1) := by positivity
    have hh := (lt_div_iff₀ hden).mp (lt_of_lt_of_le ha₀ hbalance)
    simpa only [zero_mul] using hh
  refine ⟨0,?_⟩
  intro N _ hN
  let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
  let a := ab.1
  let b := ab.2
  let d : (Z₁ × Z₂) × W → ℝ := fun x => a*dd.1.1 x+b*dd.2.1 x
  let e : Z₁ × Z₂ → ℝ := fun x => a*dd.1.2 x+b*dd.2.2 x
  let alternatives := fun signs => rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2
    (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b
  have hSc := scale_bounds (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀ hL₁ hL₂ hLχ₂ hI ha₀
  have ha : 0 ≤ a := hSc.1
  have hb : 0 ≤ b := hSc.2.1
  have haa : a ≤ a₀ := hSc.2.2.2.1
  have hbb : b ≤ a₀ := hSc.2.2.1.trans haa
  have hd : Integrable d ((μ₁.prod μ₂).prod μW) := (hdd.1.2.1.const_mul a).add (hdd.2.1.2.1.const_mul b)
  have he : Integrable e (μ₁.prod μ₂) := (hdd.1.2.2.2.1.const_mul a).add (hdd.2.1.2.2.2.1.const_mul b)
  have hdN : eLpNorm d ⊤ ((μ₁.prod μ₂).prod μW) ≤ ENNReal.ofReal (b₀/2) := by
    have ht := two_parameter_distance ((μ₁.prod μ₂).prod μW) (fun _ => 0) dd.1.1 dd.2.1 hdd.1.1 hdd.2.1.1 hdn₀.1 hdn₁.1 a b
    have heq : (fun x => Definitions.twoParameterDensity (fun _ => 0) dd.1.1 dd.2.1 a b x - 0) = d := by funext x; simp [Definitions.twoParameterDensity,d]
    change eLpNorm _ ⊤ _ ≤ _ at ht
    rw [heq] at ht
    apply ht.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.2.1]
  have heN : eLpNorm e ⊤ (μ₁.prod μ₂) ≤ ENNReal.ofReal (b₀/2) := by
    have ht := two_parameter_distance (μ₁.prod μ₂) (fun _ => 0) dd.1.2 dd.2.2 hdd.1.2.2.1 hdd.2.1.2.2.1 hdn₀.2 hdn₁.2 a b
    have heq : (fun x => Definitions.twoParameterDensity (fun _ => 0) dd.1.2 dd.2.2 a b x - 0) = e := by funext x; simp [Definitions.twoParameterDensity,e]
    change eLpNorm _ ⊤ _ ≤ _ at ht
    rw [heq] at ht
    apply ht.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.2.1]
  have hpart : Assumptions.Case1SelectedPartition μ₁ μ₂ μW p0 q0 Φ dd.1 dd.2 (B N) := hpartition N
  have hpB := (hpart.2.2.1 p0 (by simp)).2
  have hqB := (hpart.2.2.2.1 q0 (by simp)).2
  have hdB (i : Fin (m N)) : (∫ x in {x | x.1.1 ∈ B N (i,true)}, d x ∂(μ₁.prod μ₂).prod μW) =
      ∫ x in {x | x.1.1 ∈ B N (i,false)}, d x ∂(μ₁.prod μ₂).prod μW := by
    apply balanced_linear_combination _ _ _ dd.1.1 dd.2.1 hdd.1.2.1 hdd.2.1.2.1
    · exact ((hpart.2.2.1 dd.1.1 (by simp)).2 (i,true)).trans ((hpart.2.2.1 dd.1.1 (by simp)).2 (i,false)).symm
    · exact ((hpart.2.2.1 dd.2.1 (by simp)).2 (i,true)).trans ((hpart.2.2.1 dd.2.1 (by simp)).2 (i,false)).symm
  have heB (i : Fin (m N)) : (∫ x in {x | x.1 ∈ B N (i,true)}, e x ∂μ₁.prod μ₂) =
      ∫ x in {x | x.1 ∈ B N (i,false)}, e x ∂μ₁.prod μ₂ := by
    apply balanced_linear_combination _ _ _ dd.1.2 dd.2.2 hdd.1.2.2.2.1 hdd.2.1.2.2.2.1
    · exact ((hpart.2.2.2.1 dd.1.2 (by simp)).2 (i,true)).trans ((hpart.2.2.2.1 dd.1.2 (by simp)).2 (i,false)).symm
    · exact ((hpart.2.2.2.1 dd.2.2 (by simp)).2 (i,true)).trans ((hpart.2.2.2.1 dd.2.2 (by simp)).2 (i,false)).symm
  have hAd (signs : Fin (m N) → Bool) := case1_scaled_laws_admissible μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK χ d₀ d₁ ct Lχ₃ a₀
    hLχ₃ ha₀ hbalance (fun ψ hm hb => (h_rectangle ψ hm hb).1) Φ (hm N) (B N) (hB N) (hpartition N) signs L₁ L₂ Lχ₂ hL₁ hL₂ hLχ₂ (εγ N) (εα N) hcaps.2.2.2
  have hPRep (signs : Fin (m N) → Bool) : RepresentsDensity ((μ₁.prod μ₂).prod μW) (alternatives signs).1
      (fun x => p0 x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1.1*d x) := by
    have heq : (Definitions.Case1Alternatives p0 q0 dd.1 dd.2
      (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).1 =
      (fun x => p0 x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1.1*d x) := by
      funext x
      simp only [Definitions.Case1Alternatives,Definitions.twoParameterDensity,modulateRaw,d]
      ring
    exact heq ▸ (hAd signs).2.1
  have hQRep (signs : Fin (m N) → Bool) : RepresentsDensity (μ₁.prod μ₂) (alternatives signs).2
      (fun x => q0 x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1*e x) := by
    have heq : (Definitions.Case1Alternatives p0 q0 dd.1 dd.2
      (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).2 =
      (fun x => q0 x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1*e x) := by
      funext x
      simp only [Definitions.Case1Alternatives,Definitions.twoParameterDensity,modulateRaw,e]
      ring
    exact heq ▸ (hAd signs).2.2.1
  have hsz := testing_size_bounds N hN ξ h_quantile
  rw [← hsize N hN] at hsz
  have hbound := Case1HellingerComponents.heterogeneous_paired_bound ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    Phat Qhat (fun signs => (alternatives signs).1) (fun signs => (alternatives signs).2)
    p0 d q0 e (fun x => x.1.1) Prod.fst (B N) (hB N) N (hm N) hsz.2.1 hsz.1
    h_density.1 h_density.2.1 (measurable_fst.comp measurable_fst) measurable_fst hd he hpB hqB hdB heB hPRep hQRep
    b₀ h_density.2.2.1 (h_density.2.2.2.2.1.mono fun _ hx => hx.1) (h_density.2.2.2.2.2.mono fun _ hx => hx.1) hdN heN
  have hδ : 0 ≤ (2*ξ-1)^2/4 := by positivity
  have hfinal := hbound.trans (ENNReal.ofReal_le_ofReal hsz.2.2.2)
  apply (ENNReal.ofReal_le_ofReal_iff hδ).mp
  exact hfinal

end ExplicitTargetCase1Geometry

/-! UNCOMPILED explicit-target parametric branch. The existing actual local-law,
measurable-chord, nuisance-error, separation and testing proof is retained unchanged.
Only the formerly fixed target is made a parameter. -/
section ExplicitTargetParametric
open Filter
open scoped NNReal Topology
open ParametricPathComponents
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
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option maxHeartbeats 8000000 in
/-- Given [the admissible anchor](hyp:h_anchor), [the direction norm laws](hyp:h_normG,h_normK),
[convex integrable slices and bounded anchor density](hyp:h_convex,h_density),
[positive local radii and derivative constants](hyp:h_neighborhood),
[nuisance differentiability and derivative bounds](hyp:h_nuisanceC2,h_nuisanceBounds),
[the Taylor and derivative-change bounds](hyp:h_remainder,h_change),
[the actual target's differentiability and Hessian controls](hyp:h_targetC2,h_hessian),
[one finite locally feasible direction with nonzero first target derivative](hyp:h_parametric),
[an interior testing quantile](hyp:h_quantile), [a positive radius-floor constant](hyp:h_floorConstant)
and [the owner of the selected nuisance classes](hyp:h_owner),
[the same fitted candidate classes have the original eventual inverse-square-root
sample-size minimax lower rate for the explicit target χ](goal).
The retained proof constructs the parametric direction's own local radius;
no Riesz-domain membership or target equality outside that proof family is assumed. -/
lemma parametric_rootn_forχ
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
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
    (h_parametric : Assumptions.ParametricDirectionNonzero μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)

    (h_owner : Assumptions.BkOwner2 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.MainMixedBiasToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C / Real.sqrt N) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  classical
  obtain ⟨dc,hFinite,hJoint,hNonzero⟩ := h_parametric
  obtain ⟨b₀,b₁,hDensity⟩ := h_density
  have hb₀ : 0 < b₀ := hDensity.2.2.1
  have hpLower : ∀ᵐ x ∂(μ₁.prod μ₂).prod μW, b₀ ≤ p Phat x := hDensity.2.2.2.2.1.mono (fun _ hx => hx.1)
  have hqLower : ∀ᵐ z ∂μ₁.prod μ₂, b₀ ≤ q Qhat z := hDensity.2.2.2.2.2.mono (fun _ hz => hz.1)
  have hr : 0 < r := h_neighborhood.1
  have hct : 0 < ct := h_neighborhood.2.1
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  let G := ((μ₁.prod μ₂).prod μW).withDensityᵥ dc.1
  let H := (μ₁.prod μ₂).withDensityᵥ dc.2
  let n := rawDirectionNorm μ₁ μ₂ μW normG normK dc
  let B := n+1
  have hn : 0 ≤ n := ENNReal.toReal_nonneg
  have hBound := finite_norm_density_bound ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK h_normG h_normK dc hFinite
  have hB : 0 < B := hBound.1
  have hgBound : eLpNorm dc.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ ENNReal.ofReal B := hBound.2.1
  have hkBound : eLpNorm dc.2 ⊤ (μ₁.prod μ₂) ≤ ENNReal.ofReal B := hBound.2.2
  obtain ⟨a,ha,hpMidAE,hqMidAE,hgcAE,hkcAE,hAdFamily⟩ := actual_convex_chord_path μ₁ μ₂ μW M h_convex.1 p q coupling Phat Qhat
    dc.1 dc.2 hFinite.1 hFinite.2.2.1 hFinite.2.1 hFinite.2.2.2.1 h_anchor hJoint
  let Pp := signedPathLaw Phat G a
  let Pm := signedPathLaw Phat G (-a)
  let Qp := signedPathLaw Qhat H a
  let Qm := signedPathLaw Qhat H (-a)
  let pMid := fun x => (p Pp x+p Pm x)/2
  let qMid := fun x => (q Qp x+q Qm x)/2
  let e : RawDirection (Z₁ × Z₂) W :=
    (fun x => (p Pp x-p Pm x)/(2*a),fun x => (q Qp x-q Qm x)/(2*a))
  have hpAE : pMid =ᵐ[((μ₁.prod μ₂).prod μW)] p Phat := hpMidAE
  have hqAE : qMid =ᵐ[μ₁.prod μ₂] q Qhat := hqMidAE
  have heG : e.1 =ᵐ[((μ₁.prod μ₂).prod μW)] dc.1 := hgcAE
  have heK : e.2 =ᵐ[μ₁.prod μ₂] dc.2 := hkcAE
  have haa : |a| ≤ a := by rw [abs_of_pos ha]
  have hma : |-a| ≤ a := by rw [abs_neg,abs_of_pos ha]
  have hSelPlus := Case1FeasibilityComponents.feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling Pp Qp (hAdFamily a haa).1
  have hSelMinus := Case1FeasibilityComponents.feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling Pm Qm (hAdFamily (-a) hma).1
  have heMeasG : Measurable e.1 := (hSelPlus.2.1.1.sub hSelMinus.2.1.1).div_const (2*a)
  have heMeasK : Measurable e.2 := (hSelPlus.2.2.1.1.sub hSelMinus.2.2.1.1).div_const (2*a)
  have heFinite := finite_direction_congr_ae ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK dc e hFinite heMeasG heMeasK heG heK
  have heNorm : rawDirectionNorm μ₁ μ₂ μW normG normK e=n := by
    unfold rawDirectionNorm
    rw [heFinite.2.1,heFinite.2.2]
    rfl
  have heGBound : eLpNorm e.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ ENNReal.ofReal B := by
    rw [eLpNorm_congr_ae heG]
    exact hgBound
  have heKBound : eLpNorm e.2 ⊤ (μ₁.prod μ₂) ≤ ENNReal.ofReal B := by
    rw [eLpNorm_congr_ae heK]
    exact hkBound
  have heNormB : rawDirectionNorm μ₁ μ₂ μW normG normK e ≤ B := by rw [heNorm]; dsimp only [B]; linarith
  have hAd (t : ℝ) (ht : |t| ≤ a) : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
      (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) t) (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ e.2) t)
      (Definitions.affineDensity pMid e.1 t) (Definitions.affineDensity qMid e.2 t) := by
    rw [heFinite.2.1,heFinite.2.2]
    exact hAdFamily t ht
  obtain ⟨b,hb,hba,hBase,hDom⟩ := regular_domain_of_affine_admissible_path μ₁ μ₂ μW M model Phat Qhat
    (p Phat) pMid (q Qhat) qMid normG normK e heFinite.1 a r ct B ha hr hct hB.le hpAE hqAE heGBound heKBound heNormB hAd
  have hpMidLower : ∀ᵐ x ∂(μ₁.prod μ₂).prod μW, b₀ ≤ pMid x := by
    filter_upwards [hpAE,hpLower] with x hx h0
    rw [hx]
    exact h0
  haveI hμFinite : IsFiniteMeasure ((μ₁.prod μ₂).prod μW) :=
    reference_finite_of_positive_density ((μ₁.prod μ₂).prod μW) Phat (p Phat) h_anchor.2.1 b₀ hb₀ hpLower
  haveI hνFinite : IsFiniteMeasure (μ₁.prod μ₂) :=
    reference_finite_of_positive_density (μ₁.prod μ₂) Qhat (q Qhat) h_anchor.2.2.1 b₀ hb₀ hqLower
  have hgSquare : Integrable (fun x => dc.1 x^2) ((μ₁.prod μ₂).prod μW) :=
    bounded_direction_square_integrable ((μ₁.prod μ₂).prod μW) dc.1 hFinite.1 (hgBound.trans_lt ENNReal.ofReal_lt_top)
  have hkSquare : Integrable (fun x => dc.2 x^2) (μ₁.prod μ₂) :=
    bounded_direction_square_integrable (μ₁.prod μ₂) dc.2 hFinite.2.2.1 (hkBound.trans_lt ENNReal.ofReal_lt_top)
  let CLC := (4/b₀)*((∫ x, dc.1 x^2 ∂(μ₁.prod μ₂).prod μW)+(∫ z, dc.2 z^2 ∂μ₁.prod μ₂))
  have hCLC : 0 ≤ CLC := mul_nonneg (div_nonneg (by norm_num) hb₀.le)
    (add_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (integral_nonneg (fun _ => sq_nonneg _)))
  let A := L₁*n+L₂*n^2
  have hA : 0 ≤ A := add_nonneg (mul_nonneg hL₁.le hn) (mul_nonneg hL₂.le (sq_nonneg n))
  let cap := min b (min 1 (min (b₀/(2*(B+1))) (cmin/(4*(A+1)))))
  have hcap : 0 < cap := lt_min hb (lt_min (by norm_num) (lt_min (div_pos hb₀ (by positivity)) (div_pos h_floorConstant (by positivity))))
  let δ := (2*ξ-1)^2/4
  have hδ : 0 < δ := (RateArithmeticComponents.testing_budget_range ξ h_quantile).1
  obtain ⟨c,hc,hcCap,hc1,hcBudget⟩ := positive_confidence_amplitude CLC δ cap hCLC hδ hcap
  have hcBounds : c ≤ b ∧ c ≤ 1 ∧ c ≤ b₀/(2*(B+1)) ∧ c ≤ cmin/(4*(A+1)) := by
    simpa only [cap,le_min_iff] using hcCap
  let f := fun t => χ (signedPathLaw Phat G t) (signedPathLaw Qhat H t)
  have hfNonzero : deriv f 0 ≠ 0 := hNonzero
  obtain ⟨Nsep,hSep⟩ := rootn_target_separation f hfNonzero c hc
  let C := |deriv f 0| *c/2
  have hC : 0 < C := div_pos (mul_pos (abs_pos.mpr hfNonzero) hc) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro εγ εα hFloor
  obtain ⟨_hcmin,Nfloor,hFloor⟩ := hFloor
  refine ⟨max Nfloor Nsep,?_⟩
  intro N hNN hN
  have hFloorN := hFloor N ((le_max_left Nfloor Nsep).trans hNN)
  have hSepN := hSep N ((le_max_right Nfloor Nsep).trans hNN) hN
  let t := c/Real.sqrt (N : ℝ) -- Held realization (not registered): t_N(the positive parametric step at positive sample size, proved by hAmp)
  have hAmp := rootn_confidence_budget N hN CLC c δ cap hc hcCap hcBudget
  have ht : 0 < t := hAmp.1
  have htCap : t ≤ cap := hAmp.2.1
  have htLimits : t ≤ b ∧ t ≤ 1 ∧ t ≤ b₀/(2*(B+1)) ∧ t ≤ cmin/(4*(A+1)) := by
    simpa only [cap,le_min_iff] using htCap
  have htHalf : t*B ≤ b₀/2 := by
    have hprod := (le_div_iff₀ (by positivity : 0 < 2*(B+1))).mp htLimits.2.2.1
    nlinarith
  have hFit (s : ℝ) (hs : |s|=t) :
      (signedPathLaw Phat G s,signedPathLaw Qhat H s) ∈ fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N) := by
    have hsB : |s| ≤ b := hs ▸ htLimits.1
    have hSmall : |s| *B ≤ b₀ := by rw [hs]; linarith
    have hNum := rootn_numeric_accuracy_budget N hN L₁ L₂ n c cmin s hL₁.le hL₂.le hn hc hc1 hcBounds.2.2.2 hs
    have hNumG := hNum.trans hFloorN.1
    have hNumA := hNum.trans hFloorN.2
    have hh := actual_candidate_fitted_of_small_step μ₁ μ₂ μW M p q coupling Phat Qhat pMid qMid normG normK
      γClass αClass Γγ Γα valueγ valueα r ct L₁ L₂ b s b₀ B hL₁.le hL₂.le hb₀ e h_owner hBase (hDom s hsB)
      h_nuisanceBounds h_remainder hpMidLower heGBound hSmall (εγ N) (εα N)
      (by rw [heNorm]; exact hNumG) (by rw [heNorm]; exact hNumA)
    rw [heFinite.2.1,heFinite.2.2] at hh
    exact hh
  have hFitPlus := hFit t (abs_of_pos ht)
  have hFitMinus := hFit (-t) (by rw [abs_neg,abs_of_pos ht])
  have hOrigP (s : ℝ) (hs : |s| ≤ b) : RepresentsDensity ((μ₁.prod μ₂).prod μW) (signedPathLaw Phat G s)
      (Definitions.affineDensity (p Phat) dc.1 s) := by
    have hA := (hAdFamily s (hs.trans hba)).2.1
    apply represents_density_congr_ae ((μ₁.prod μ₂).prod μW) (signedPathLaw Phat G s) _ _ hA
    · change Measurable (fun x => p Phat x+s*dc.1 x)
      exact h_anchor.2.1.1.add (measurable_const.mul hFinite.1)
    · filter_upwards [hpAE,heG] with x hx he
      change p Phat x+s*dc.1 x=pMid x+s*e.1 x
      rw [hx,he]
  have hOrigQ (s : ℝ) (hs : |s| ≤ b) : RepresentsDensity (μ₁.prod μ₂) (signedPathLaw Qhat H s)
      (Definitions.affineDensity (q Qhat) dc.2 s) := by
    have hA := (hAdFamily s (hs.trans hba)).2.2.1
    apply represents_density_congr_ae (μ₁.prod μ₂) (signedPathLaw Qhat H s) _ _ hA
    · change Measurable (fun x => q Qhat x+s*dc.2 x)
      exact h_anchor.2.2.1.1.add (measurable_const.mul hFinite.2.2.1)
    · filter_upwards [hqAE,heK] with x hx he
      change q Qhat x+s*dc.2 x=qMid x+s*e.2 x
      rw [hx,he]
  have hPlusP := hOrigP t (by rw [abs_of_pos ht]; exact htLimits.1)
  have hPlusQ := hOrigQ t (by rw [abs_of_pos ht]; exact htLimits.1)
  have hMinusP : RepresentsDensity ((μ₁.prod μ₂).prod μW) (signedPathLaw Phat G (-t)) (fun x => p Phat x-t*dc.1 x) := by
    have heq : Definitions.affineDensity (p Phat) dc.1 (-t)=(fun x => p Phat x-t*dc.1 x) := by
      funext x; dsimp only [Definitions.affineDensity]; ring
    rw [← heq]
    exact hOrigP (-t) (by rw [abs_neg,abs_of_pos ht]; exact htLimits.1)
  have hMinusQ : RepresentsDensity (μ₁.prod μ₂) (signedPathLaw Qhat H (-t)) (fun x => q Qhat x-t*dc.2 x) := by
    have heq : Definitions.affineDensity (q Qhat) dc.2 (-t)=(fun x => q Qhat x-t*dc.2 x) := by
      funext x; dsimp only [Definitions.affineDensity]; ring
    rw [← heq]
    exact hOrigQ (-t) (by rw [abs_neg,abs_of_pos ht]; exact htLimits.1)
  have hpPositive : ∀ᵐ x ∂(μ₁.prod μ₂).prod μW, 0 < p Phat x+t*dc.1 x := by
    have hh := positive_two_sided_shift ((μ₁.prod μ₂).prod μW) (p Phat) dc.1 b₀ B t hB.le hpLower hgBound (by simpa only [abs_of_pos ht] using htHalf)
    exact hh.mono (fun x hx => lt_of_lt_of_le (by positivity : 0 < b₀/2) hx.1)
  have hqPositive : ∀ᵐ z ∂μ₁.prod μ₂, 0 < q Qhat z+t*dc.2 z := by
    have hh := positive_two_sided_shift (μ₁.prod μ₂) (q Qhat) dc.2 b₀ B t hB.le hqLower hkBound (by simpa only [abs_of_pos ht] using htHalf)
    exact hh.mono (fun z hz => lt_of_lt_of_le (by positivity : 0 < b₀/2) hz.1)
  have hH := two_sided_full_sample_hellinger_bound ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    (signedPathLaw Phat G t) (signedPathLaw Phat G (-t)) (signedPathLaw Qhat H t) (signedPathLaw Qhat H (-t))
    (p Phat) dc.1 (q Qhat) dc.2 t b₀ hb₀ hpLower hqLower hPlusP hMinusP hPlusQ hMinusQ hpPositive hqPositive hgSquare hkSquare N
  have hHbudget : Causalean.Stat.Minimax.hellingerSqMeasure
      (jointSampleLaw (signedPathLaw Phat G t) (signedPathLaw Qhat H t) N)
      (jointSampleLaw (signedPathLaw Phat G (-t)) (signedPathLaw Qhat H (-t)) N) ≤ (2*ξ-1)^2/4 :=
    hH.trans hAmp.2.2
  have hTargetGap : 2*(C/Real.sqrt (N : ℝ)) ≤ |χ (signedPathLaw Phat G (-t)) (signedPathLaw Qhat H (-t))-
      χ (signedPathLaw Phat G t) (signedPathLaw Qhat H t)| := by
    rw [abs_sub_comm]
    change 2*(C/Real.sqrt (N : ℝ)) ≤ |f t-f (-t)|
    have heq : 2*(C/Real.sqrt (N : ℝ))=|deriv f 0| *c/Real.sqrt (N : ℝ) := by dsimp only [C]; ring
    rw [heq]
    simpa only [neg_div] using hSepN
  exact cs_risk_ge_of_two_points χ N hN ξ h_quantile
    (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N))
    (signedPathLaw Phat G t) (signedPathLaw Phat G (-t)) (signedPathLaw Qhat H t) (signedPathLaw Qhat H (-t))
    hFitPlus hFitMinus (C/Real.sqrt (N : ℝ)) hTargetGap hHbudget

end ExplicitTargetParametric

/-! UNCOMPILED source-weighted alpha-axis route. Only the source-used weighted
intercept is globally integrable; no unweighted score L1 assumption is made. -/
section ActualWeightedScoreIntercept
open Filter ProbabilityTheory

/-- For [an actual training law and its conditional kernel](hyp:P,κ,hκ),
[the regression and coefficient functions](hyp:γ,α,νm,νρ),
[the actual population-L2 regression class](hyp:hγ),
[the same bounded functional and Riesz pairing](hyp:L,hPair),
[the negative coefficient identity](hyp:hCoefficient),
[the score and its actual zero-argument kernel mean](hyp:ρ,hInterceptMean), and
[integrability of the source-used weighted score intercept](hyp:hWeighted),
[the extended target equals that weighted intercept expectation](goal).
Only the weighted integrand is passed through the conditional-kernel integral. -/
lemma population_target_eq_weighted_intercept
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W))
    (κ : Kernel Z W) [IsMarkovKernel κ]
    (hκ : (trainingMarginal P : Measure Z).compProd κ = (P : Measure (Z × W)))
    (γ α νm νρ : Z → ℝ)
    (hγ : MemLp γ 2 (trainingMarginal P : Measure Z))
    (L : StrongDual ℝ (PopulationL2 P))
    (hPair : ∀ v : PopulationL2 P, L v =
      ∫ z, (v : Z → ℝ) z * νm z ∂(trainingMarginal P : Measure Z))
    (hCoefficient : ∀ᵐ z ∂(trainingMarginal P : Measure Z), α z * νρ z = -νm z)
    (ρ : Z × W → ℝ → ℝ)
    (hInterceptMean : (fun z => ∫ w, ρ (z,w) 0 ∂κ z)
      =ᵐ[(trainingMarginal P : Measure Z)] (fun z => νρ z * (0 - γ z)))
    (hWeighted : Integrable (fun o => ρ o 0 * α o.1) (P : Measure (Z × W))) :
    L (hγ.toLp γ) = ∫ o, ρ o 0 * α o.1 ∂(P : Measure (Z × W)) := by
  have hProduct : Integrable (fun o => ρ o 0 * α o.1)
      ((trainingMarginal P : Measure Z).compProd κ) := by
    rw [hκ]
    exact hWeighted
  calc
    L (hγ.toLp γ) = ∫ z, γ z * νm z ∂(trainingMarginal P : Measure Z) := by
      rw [hPair]
      apply integral_congr_ae
      filter_upwards [hγ.coeFn_toLp] with z hz
      rw [hz]
    _ = ∫ z, ∫ w, ρ (z,w) 0 * α z ∂κ z ∂(trainingMarginal P : Measure Z) := by
      apply integral_congr_ae
      filter_upwards [hInterceptMean,hCoefficient] with z hm hc
      rw [integral_mul_const,hm]
      calc
        γ z * νm z = -(α z * νρ z) * γ z := by rw [hc]; ring
        _ = (νρ z * (0 - γ z)) * α z := by ring
    _ = ∫ o, ρ o 0 * α o.1 ∂(P : Measure (Z × W)) := by
      rw [← Measure.integral_compProd hProduct,hκ]

/-- For [the actual training law, fixed kernel and coefficient functions](hyp:P,κ,γ,α,νm,νρ),
[the population regression class](hyp:hγ), [the same extension and Riesz pairing](hyp:L,hPair),
[the negative coefficient identity](hyp:hCoefficient),
[the actual score and finite zero kernel moment](hyp:ρ,hMoment),
[the shared score-derivative domain](hyp:hDerivative),
[affineness of that score](hyp:hAffine), and
[integrability of its weighted intercept](hyp:hWeighted),
[derive the source mixed-bias expectation representation of the extended target](goal).
The zero-argument mean is proved from the same kernel, without a global true-score L1 bound. -/
lemma population_affine_target_eq_weighted_intercept
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (κ : Kernel Z W)
    (γ α νm νρ : Z → ℝ)
    (hγ : MemLp γ 2 (trainingMarginal P : Measure Z))
    (L : StrongDual ℝ (PopulationL2 P))
    (hPair : ∀ v : PopulationL2 P, L v =
      ∫ z, (v : Z → ℝ) z * νm z ∂(trainingMarginal P : Measure Z))
    (hCoefficient : ∀ᵐ z ∂(trainingMarginal P : Measure Z), α z * νρ z = -νm z)
    (ρ : Z × W → ℝ → ℝ)
    (hMoment : ConditionalFamilySourceDraft.KernelScoreMoment P κ ρ γ)
    (hDerivative : ConditionalFamilySourceDraft.SharedKernelDerivativeDomain P κ ρ γ νρ)
    (hAffine : Assumptions.MixedBiasAffineScore ρ)
    (hWeighted : Integrable (fun o => ρ o 0 * α o.1) (P : Measure (Z × W))) :
    L (hγ.toLp γ) = ∫ o, ρ o 0 * α o.1 ∂(P : Measure (Z × W)) := by
  let : IsMarkovKernel κ := hMoment.1.1
  have hAll := FixedKernelAffineSourceDraft.affine_kernel_mean_difference P κ ρ γ νρ
    hMoment hDerivative hAffine
  have hInterceptMean : (fun z => ∫ w, ρ (z,w) 0 ∂κ z)
      =ᵐ[(trainingMarginal P : Measure Z)] (fun z => νρ z * (0 - γ z)) := by
    filter_upwards [hAll] with z hz
    exact hz 0
  exact population_target_eq_weighted_intercept P κ hMoment.1.2 γ α νm νρ
    hγ L hPair hCoefficient ρ hInterceptMean hWeighted

end ActualWeightedScoreIntercept

/-! UNCOMPILED alpha-axis geometry from the source weighted-intercept identity.
Only the source-used weighted expectations are integrable. -/
section WeightedAlphaInvariantAxis
open Filter
open scoped Topology

/-- For [an actual affine-density training-law path](hyp:μ,P,p,dp,a,ha,hP),
[the fixed score intercept, auxiliary path and invariant version](hyp:ρ₀,α,w,hInvariant),
[the actual target path](hyp:X), [its weighted expectation identity](hyp:hTarget), and
[integrability of those source-used weighted expectations](hyp:hWeighted),
[the target is affine throughout the same closed path cap](goal).
No unweighted score integral or raw moment-domain membership is used. -/
lemma target_affine_of_weighted_alpha_invariant
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure (Z × W)) (P : ℝ → ProbabilityMeasure (Z × W))
    (p dp : Z × W → ℝ) (a : ℝ) (ha : 0 < a)
    (hP : ∀ t : ℝ, |t| ≤ a → RepresentsDensity μ (P t) (Definitions.affineDensity p dp t))
    (ρ₀ : Z × W → ℝ) (α : ℝ → Z → ℝ) (w : Z → ℝ)
    (hInvariant : ∀ t : ℝ, |t| ≤ a → α t =ᵐ[(trainingMarginal (P t) : Measure Z)] w)
    (X : ℝ → ℝ)
    (hTarget : ∀ t : ℝ, |t| ≤ a → X t = ∫ o, ρ₀ o * α t o.1 ∂(P t : Measure (Z × W)))
    (hWeighted : ∀ t : ℝ, |t| ≤ a →
      Integrable (fun o => ρ₀ o * α t o.1) (P t : Measure (Z × W))) :
    ∃ b : ℝ, ∀ t : ℝ, |t| ≤ a → X t = X 0 + t * b := by
  let F : Z × W → ℝ := fun o => ρ₀ o * w o.1
  have hFixed (t : ℝ) (ht : |t| ≤ a) :
      (fun o => ρ₀ o * α t o.1) =ᵐ[(P t : Measure (Z × W))] F := by
    have hPull := ae_of_ae_map measurable_fst.aemeasurable (hInvariant t ht)
    filter_upwards [hPull] with o ho
    change ρ₀ o * α t o.1 = ρ₀ o * w o.1
    rw [ho]
  have hF (t : ℝ) (ht : |t| ≤ a) : Integrable F (P t : Measure (Z × W)) :=
    (hWeighted t ht).congr (hFixed t ht)
  have hX (t : ℝ) (ht : |t| ≤ a) : X t = ∫ o, F o ∂(P t : Measure (Z × W)) :=
    (hTarget t ht).trans (integral_congr_ae (hFixed t ht))
  have hZero : |(0 : ℝ)| ≤ a := by simpa using ha.le
  have hMinus : |-a| ≤ a := by rw [abs_neg,abs_of_pos ha]
  have hPlus : |a| ≤ a := by rw [abs_of_pos ha]
  have hDensityZero : Definitions.affineDensity p dp 0 = p := by
    funext o
    simp only [Definitions.affineDensity,zero_mul,add_zero]
  have hPZero : RepresentsDensity μ (P 0) p := by
    simpa only [hDensityZero] using hP 0 hZero
  have hDirection := TargetDifferentialComponents.endpoint_integral_difference μ (P (-a)) (P a)
    p dp a ha (hP (-a) hMinus) (hP a hPlus) F (hF (-a) hMinus) (hF a hPlus)
  refine ⟨∫ o, F o * dp o ∂μ,?_⟩
  intro t ht
  rw [hX t ht,hX 0 hZero]
  exact TargetDifferentialComponents.affine_measure_integral μ (P 0) (P t) p dp t
    hPZero (hP t ht) F (hF 0 hZero) hDirection.1

-- keep: Saved declaration target_constant_of_weighted_alpha_invariant retained for
-- earlier verified endpoint/API comparison under the explicit old-proof preservation
-- instruction; no current production caller is claimed.
/-- Under [the same affine-density path](hyp:μ,P,p,dp,a,ha,hP),
[the fixed score intercept and invariant auxiliary versions](hyp:ρ₀,α,w,hInvariant),
[the actual target path and source weighted representation](hyp:X,hTarget,hWeighted),
and [the balanced first derivative equal to zero](hyp:hDerivative),
[the target is constant on the entire original closed cap](goal).
The conclusion follows from the proved weighted affine identity, not a rate assumption. -/
lemma target_constant_of_weighted_alpha_invariant
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure (Z × W)) (P : ℝ → ProbabilityMeasure (Z × W))
    (p dp : Z × W → ℝ) (a : ℝ) (ha : 0 < a)
    (hP : ∀ t : ℝ, |t| ≤ a → RepresentsDensity μ (P t) (Definitions.affineDensity p dp t))
    (ρ₀ : Z × W → ℝ) (α : ℝ → Z → ℝ) (w : Z → ℝ)
    (hInvariant : ∀ t : ℝ, |t| ≤ a → α t =ᵐ[(trainingMarginal (P t) : Measure Z)] w)
    (X : ℝ → ℝ)
    (hTarget : ∀ t : ℝ, |t| ≤ a → X t = ∫ o, ρ₀ o * α t o.1 ∂(P t : Measure (Z × W)))
    (hWeighted : ∀ t : ℝ, |t| ≤ a →
      Integrable (fun o => ρ₀ o * α t o.1) (P t : Measure (Z × W)))
    (hDerivative : HasDerivAt X 0 0) :
    ∀ t : ℝ, |t| ≤ a → X t = X 0 := by
  obtain ⟨b,hAffine⟩ := target_affine_of_weighted_alpha_invariant μ P p dp a ha hP
    ρ₀ α w hInvariant X hTarget hWeighted
  have hLocal : X =ᶠ[𝓝 0] (fun t => X 0 + t * b) := by
    filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with t ht
    exact hAffine t (abs_lt.mpr ht).le
  have hAffineDerivative : HasDerivAt (fun t => X 0 + t * b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add (X 0)
  have hb : b = 0 := (hAffineDerivative.congr_of_eventuallyEq hLocal).unique hDerivative
  intro t ht
  simpa only [hb,mul_zero,add_zero] using hAffine t ht

end WeightedAlphaInvariantAxis

/-! UNCOMPILED internal gap composition. No rate conclusion is assumed.
The sole new internal hook is the actual full-cap invariant-axis affine VALUE
identity; source registration remains held until the weak-extension backend
constructs it from the original source data. -/
section ExplicitTargetCase1Gap
open Filter
open scoped NNReal Topology
open RawCommonVersionsProposal Case1FeasibilityComponents Case1GapComponents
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
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)


omit [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW] in
set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
/-- For [the admissible anchor and its density bounds](hyp:h_anchor,h_density),
[direction norms and modulation bounds](hyp:h_normG,h_normK,h_normModG,h_normModK),
[positive neighborhood constants](hyp:h_neighborhood),
[nuisance derivative and Taylor controls](hyp:h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change),
[target derivatives and Hessian controls](hyp:h_targetC2,h_hessian),
[the nontrivial slicing measure and convex slices](hyp:h_nontrivial,h_convex),
[nuisance slice dependence](hyp:h_slice),
[the actual target's integrable slice representation](hyp:h_representation),
[dominated slice derivatives](hyp:h_dominated),
[finite source directions, class invariance and actual rectangles](hyp:h_directions,h_invariant,h_rectangle),
[the nonzero mixed and parametric derivatives](hyp:h_mixed,h_parametric),
[the selected-version owner](hyp:h_owner), [the testing quantile](hyp:h_quantile),
[the positive floor constant and modulation feasibility](hyp:h_floorConstant,h_modulation),
[a positive cap in the original budgets](hyp:a₀,ha₀,hcap),
[vanishing ordered tolerances](hyp:εγ,εα,hvanish,horder),
[positive paired partitions and their eight balances](hyp:m,hm,B,hB,hpartition),
[the curvature-dependent cap](hyp:hbalance), and
[the local affine target identity on these actual invariant axes](hyp:hAxisAffine),
[prove the original eventual Case1 target separation for every sign vector](goal).
This is an internal analytic composition: the axis identity must be supplied by
the actual extension backend before any public source theorem is instantiated. -/
lemma anchor_case1_gap_of_axis_affine_forχ
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat p0 q0)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat p0 q0 b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model p0 q0
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat p0 q0 normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat p0 q0
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat p0 q0 normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model p0 q0 normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model p0 q0 normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model p0 q0 normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) p0 q0 valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat p0 q0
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
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW p0 q0 Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    (hAxisAffine : ∀ N (signs : Fin (m N) → Bool),
      let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
      let u := modulateRaw ψ dd.1
      ∃ A B : ℝ, ∀ t : ℝ, |t| ≤ a₀ →
        χ (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) t)
          (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) t) = A * t + B)
    : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ signs : Fin (m N) → Bool,
      let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
      let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
      let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2
      χ PQ.1 PQ.2 - χ Phat Qhat ≥ I * ab.1 * ab.2 / 4 := by
  classical
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hLχ₂ : 0 < Lχ₂ := h_neighborhood.2.2.2.2.1
  have hLχ₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  have hcaps : a₀ ≤ 1 ∧ a₀ ≤ r/4 ∧ a₀ ≤ b₀/4 ∧ a₀ ≤ ct/4 := by simpa only [le_min_iff] using hcap
  have hr4 : 4*a₀ ≤ r := by linarith [hcaps.2.1]
  have hct4 : 4*a₀ ≤ ct := by linarith [hcaps.2.2.2]
  have hI : 0 < I := by
    have hd : 0 < 16*(Lχ₃+1) := by positivity
    have hh := (lt_div_iff₀ hd).mp (lt_of_lt_of_le ha₀ hbalance)
    simpa only [zero_mul] using hh
  have hd₀ := h_directions.2 d₀ (by simp)
  have hd₁ := h_directions.2 d₁ (by simp)
  have hdd := oriented_finite_and_norm μ₁ μ₂ μW normG normK h_normG h_normK Phat Qhat χ d₀ d₁ hd₀.1 hd₁.1
  have hn₀ := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.1 hdd.1 hdd.2.2.1
  have hn₁ := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.2 hdd.2.1 hdd.2.2.2
  have hc₀ : RawCentered μ₁ μ₂ μW d₀ := ⟨hd₀.2.density.1,hd₀.2.density.2.1⟩
  have hc₁ : RawCentered μ₁ μ₂ μW d₁ := ⟨hd₁.2.density.1,hd₁.2.density.2.1⟩
  have hcd₀ : RawCentered μ₁ μ₂ μW dd.1 := raw_centered_scale μ₁ μ₂ μW d₀ _ hc₀
  have hcd₁ : RawCentered μ₁ μ₂ μW dd.2 := raw_centered_scale μ₁ μ₂ μW _ _ (raw_centered_scale μ₁ μ₂ μW d₁ _ hc₁)
  have hConstRect := oriented_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK χ d₀ d₁ (fun _ => 1) ct
    (h_rectangle (fun _ => 1) measurable_const (fun _ => by norm_num)).1
    (by simpa only [modulateRaw_one] using And.intro hcd₀ hcd₁) hI
  simp only [modulateRaw_one] at hConstRect
  have hConstDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK dd.1 dd.2 hdd.1 hdd.2.1 hn₀ hn₁
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hConstRect
  have hp00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity p0 d.1 e.1 0 0=p0 := by
    funext x; simp [Definitions.twoParameterDensity]
  have hq00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity q0 d.2 e.2 0 0=q0 := by
    funext x; simp [Definitions.twoParameterDensity]
  rw [hp00,hq00] at hConstDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hConstDom
  have hMixedOriginal := target_second_as_slice_integral_forχ μ₁ μ₂ μW M model p0 q0 normG normK r χ Φ
    h_representation h_dominated Phat Qhat p0 q0 dd.1 dd.2 hConstDom.1 hConstDom.2.1 hConstDom.2.2.1 hConstDom.2.2.2
  refine ⟨0,?_⟩
  intro N _hN signs
  let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
  let u₀ := modulateRaw ψ dd.1
  let u₁ := modulateRaw ψ dd.2
  let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
  let a := ab.1
  let b := ab.2
  have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable (hm N) (B N) (hB N) signs
  have hbψ (z : Z₁) : |ψ z| ≤ 1 := by
    have hh := PairedBumpComponents.bump_square_one (hm N) (B N) (hB N) signs z
    change ψ z^2=1 at hh
    nlinarith [sq_abs (ψ z),abs_nonneg (ψ z)]
  have hu₀ := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK dd.1 hdd.1 hdd.2.2.1 ψ hmψ hbψ
  have hu₁ := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK dd.2 hdd.2.1 hdd.2.2.2 ψ hmψ hbψ
  have hRect := (case1_selected_rectangle μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK χ d₀ d₁ ct Lχ₃ a₀
    hLχ₃ ha₀ hbalance (fun ψ hm hb => (h_rectangle ψ hm hb).1) Φ (hm N) (B N) (hB N) (hpartition N) signs).2
  have hDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hRect
  rw [hp00,hq00] at hDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hDom
  have hSwap := presented_rectangle_swap μ₁ μ₂ μW M model Phat Qhat p0 q0 u₀ u₁ ct hRect
  have hSwapDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK u₁ u₀ hu₁.1 hu₀.1 hu₁.2.2 hu₀.2.2
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hSwap
  rw [hp00,hq00] at hSwapDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hSwapDom
  have hPart : Assumptions.Case1SelectedPartition μ₁ μ₂ μW p0 q0 Φ dd.1 dd.2 (B N) := hpartition N
  have hv₀ := hPart.2.2.2.2 dd.1 (by simp)
  have hv₁ := hPart.2.2.2.2 dd.2 (by simp)
  have hFirst₀ : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u₀=0 := by
    rw [target_first_as_slice_integral_forχ μ₁ μ₂ μW M model p0 q0 normG normK r χ Φ
      h_representation h_dominated Phat Qhat p0 q0 u₁ u₀ hSwapDom.1 hSwapDom.2.1 hSwapDom.2.2.1 hSwapDom.2.2.2]
    exact paired_slice_first_integral_zero μ₁ Φ p0 q0 dd.1 (hm N) (B N) (hB N) signs hv₀.1 hv₀.2
  have hFirst₁ : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u₁=0 := by
    rw [target_first_as_slice_integral_forχ μ₁ μ₂ μW M model p0 q0 normG normK r χ Φ
      h_representation h_dominated Phat Qhat p0 q0 u₀ u₁ hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2]
    exact paired_slice_first_integral_zero μ₁ Φ p0 q0 dd.2 (hm N) (B N) (hB N) signs hv₁.1 hv₁.2
  have hMixed : targetSecondRaw μ₁ μ₂ μW Phat Qhat χ u₀ u₁=I := by
    rw [target_second_as_slice_integral_forχ μ₁ μ₂ μW M model p0 q0 normG normK r χ Φ
      h_representation h_dominated Phat Qhat p0 q0 u₀ u₁ hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2]
    change (∫ z, sliceTargetSecond Φ p0 q0 (modulateRaw ψ dd.1) (modulateRaw ψ dd.2) z ∂μ₁)=I
    simp_rw [slice_second_modulation]
    have hsq (z : Z₁) : ψ z^2=1 := PairedBumpComponents.bump_square_one (hm N) (B N) (hB N) signs z
    simp_rw [hsq,one_mul]
    exact hMixedOriginal.symm
  let G := ((μ₁.prod μ₂).prod μW).withDensityᵥ u₀.1
  let H := (μ₁.prod μ₂).withDensityᵥ u₀.2
  have hct₀ : 0 ≤ ct := by linarith
  have hDerivAxis : HasDerivAt (fun t => χ (signedPathLaw Phat G t) (signedPathLaw Qhat H t)) 0 0 := by
    have hh := (h_targetC2 Phat Qhat p0 q0 hDom.1).1 u₀ hDom.2.1
    simpa only [hFirst₀] using hh
  have hAxis : ∀ t : ℝ, |t| ≤ a₀ →
      χ (signedPathLaw Phat G t) (signedPathLaw Qhat H t) = χ Phat Qhat := by
    obtain ⟨A,B,hAffine⟩ := hAxisAffine N signs
    change ∀ t : ℝ, |t| ≤ a₀ →
      χ (signedPathLaw Phat G t) (signedPathLaw Qhat H t) = A * t + B at hAffine
    have hAtZero := hAffine 0 (by simpa using ha₀.le)
    simp only [signedPathLaw_time_zero,mul_zero,zero_add] at hAtZero
    have hLocal : (fun t => χ (signedPathLaw Phat G t) (signedPathLaw Qhat H t))
        =ᶠ[𝓝 0] (fun t => A * t + B) := by
      filter_upwards [Ioo_mem_nhds (show -a₀ < (0 : ℝ) by linarith) ha₀] with t ht
      exact hAffine t (abs_lt.mpr ht).le
    have hAffineDerivative : HasDerivAt (fun t : ℝ => A * t + B) A 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul A).add_const B
    have hA : A = 0 := (hAffineDerivative.congr_of_eventuallyEq hLocal).unique hDerivAxis
    intro t ht
    rw [hAffine t ht,hA,zero_mul,zero_add]
    exact hAtZero.symm
  have hSc := scale_bounds (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀ hL₁ hL₂ hLχ₂ hI ha₀
  have ha : 0 ≤ a := hSc.1
  have hb : 0 ≤ b := hSc.2.1
  have haa : a ≤ a₀ := hSc.2.2.2.1
  have hbb : b ≤ a₀ := hSc.2.2.1.trans haa
  let F := fun s t => χ
    (signedTwoParameterLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u₀.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ u₁.1) s t)
    (signedTwoParameterLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u₀.2) ((μ₁.prod μ₂).withDensityᵥ u₁.2) s t)
  let J := fun s t => targetSecondRaw μ₁ μ₂ μW
    (signedTwoParameterLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u₀.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ u₁.1) s t)
    (signedTwoParameterLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u₀.2) ((μ₁.prod μ₂).withDensityᵥ u₁.2) s t) χ u₀ u₁
  have hPartial (s t : ℝ) (hs : s ∈ Set.Icc 0 a) (ht : t ∈ Set.Icc 0 b) := actual_target_partial_derivatives μ₁ μ₂ μW M model Phat Qhat p0 q0
    normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2 r ct a₀ s t ha₀
    (by rw [abs_of_nonneg hs.1]; exact hs.2.trans haa) (by rw [abs_of_nonneg ht.1]; exact ht.2.trans hbb) hr4 hct4 hRect χ h_targetC2
  have hCurv (s : ℝ) (hs : s ∈ Set.Icc 0 a) (t : ℝ) (ht : t ∈ Set.Icc 0 b) : I-2*Lχ₃*a₀ ≤ J s t := by
    have hh := actual_hessian_variation μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2
      hu₀.2.1 hu₁.2.1 r ct a₀ s t ha₀ hs.1 ht.1 (hs.2.trans haa) (ht.2.trans hbb) hr4 hct4 hRect χ Lχ₂ Lχ₃ hLχ₃.le h_hessian
    rw [hMixed] at hh
    have hLow := (abs_le.mp hh).1
    change -(Lχ₃*(s+t)) ≤ J s t-I at hLow
    nlinarith [mul_nonneg hLχ₃.le (show 0 ≤ 2*a₀-(s+t) by linarith [hs.2,ht.2])]
  have hF00 : F 0 0=χ Phat Qhat := by simp only [F,signedTwoParameterLaw,signedPathLaw_time_zero]
  have hFaxis : F a 0=F 0 0 := by
    rw [hF00]
    simpa only [F,signedTwoParameterLaw,signedPathLaw_time_zero] using hAxis a (by rw [abs_of_nonneg ha]; exact haa)
  have hError := actual_axis_quadratic_error μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2
    hu₁.2.1 r ct a₀ b ha₀ hb hbb hr4 hct4 hRect χ Lχ₂ Lχ₃ hLχ₂.le h_targetC2 h_hessian hFirst₁
  have hErrLower : -(Lχ₂*b^2) ≤ F 0 b-F 0 0 := by
    simpa only [F,signedTwoParameterLaw,signedPathLaw_time_zero] using (abs_le.mp hError).1
  have hSmall := case1_separation_scale_bounds (εγ N) (εα N) L₁ L₂ Lχ₂ Lχ₃ I a₀ hL₁ hL₂ hLχ₂ hLχ₃.le hI ha₀ hbalance
  have hSep := separation_of_rectangle F (fun s t => deriv (F s) t) J a b I Lχ₂ Lχ₃ a₀ ha hb hI.le
    (fun s hs t ht => (hPartial s t hs ht).1.differentiableAt.hasDerivAt)
    (fun t ht s hs => (hPartial s t hs ht).2) hCurv hFaxis hErrLower hSmall.2.2.1 hSmall.2.2.2
  rw [hF00] at hSep
  exact hSep


end ExplicitTargetCase1Gap

/-! UNCOMPILED internal actual-target Case1 product-rate composition. The
original partition construction, zero-radius cases, testing constants and sample
quantifiers are preserved. Source registration stays held until the actual local
extension backend supplies the invariant-axis value identities. -/
section ExplicitTargetCase1ProductRisk
open Filter
open scoped NNReal Topology
open RawCommonVersionsProposal Case1RiskComponents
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
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- Under [the represented anchor and density bounds](hyp:h_anchor,h_density),
[the direction norm and modulation laws](hyp:h_normG,h_normK,h_normModG,h_normModK),
[positive local constants and nuisance Taylor controls](hyp:h_neighborhood,h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change),
[the actual target derivative and Hessian bounds](hyp:h_targetC2,h_hessian),
[nontrivial slicing and convex integrable slices](hyp:h_nontrivial,h_convex),
[nuisance slice dependence](hyp:h_slice),
[the same target's slice identity and dominated derivatives](hyp:h_representation,h_dominated),
[the feasible directions, invariant classes and actual rectangles](hyp:h_directions,h_invariant,h_rectangle),
[nonzero mixed and parametric derivatives](hyp:h_mixed,h_parametric),
[the selected-version owner](hyp:h_owner), [the testing quantile and positive floor](hyp:h_quantile,h_floorConstant),
[modulation feasibility](hyp:h_modulation), and
[the actual full-cap invariant-axis affine identities](hyp:hAxisAffine),
[prove the original eventual product lower rate for the same fitted candidate class](goal).
The partition, target separation, Hellinger bound and minimax reduction are constructed
inside the proof. This internal analytic composition assumes no statistical rate. -/
lemma anchor_case1_product_risk_of_axis_affine_forχ
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat p0 q0)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat p0 q0 b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model p0 q0
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat p0 q0 normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat p0 q0
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat p0 q0 normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model p0 q0 normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model p0 q0 normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model p0 q0 normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) p0 q0 valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat p0 q0
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)

    (hAxisAffine : ∀ a₀ : ℝ, 0 < a₀ →
      a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))) →
      ∀ (m : ℕ) (hm : 0 < m) (B : Fin m × Bool → Set Z₁)
        (hB : Definitions.IsPairedPartition B),
      let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW p0 q0 Φ dd.1 dd.2 B →
      ∀ signs : Fin m → Bool,
        let ψ := Definitions.GeneralPairedBump m hm B hB signs
        let u := modulateRaw ψ dd.1
        ∃ A B : ℝ, ∀ t : ℝ, |t| ≤ a₀ →
          χ (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) t)
            (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) t) = A * t + B)
    : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα →
      Assumptions.Case1RadiusOrder εγ εα →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ))) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  classical
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
  have hI : 0 < I := oriented_mixed_positive μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁ h_mixed.1
  have hr : 0 < r := h_neighborhood.1
  have hct : 0 < ct := h_neighborhood.2.1
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hLχ₂ : 0 < Lχ₂ := h_neighborhood.2.2.2.2.1
  have hLχ₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  have hb₀ : 0 < b₀ := h_density.2.2.1
  let a₀ := min 1 (min (r/4) (min (b₀/4) (min (ct/4) (I/(16*(Lχ₃+1))))))
  have ha₀ : 0 < a₀ := lt_min (by norm_num) (lt_min (div_pos hr (by norm_num))
    (lt_min (div_pos hb₀ (by norm_num)) (lt_min (div_pos hct (by norm_num)) (div_pos hI (by positivity)))))
  have ha01 : a₀ ≤ 1 := min_le_left _ _
  have ha0r : a₀ ≤ r/4 := (min_le_right _ _).trans (min_le_left _ _)
  have ha0b : a₀ ≤ b₀/4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha0ct : a₀ ≤ ct/4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hbalance : a₀ ≤ I/(16*(Lχ₃+1)) := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hcap : a₀ ≤ min 1 (min (r/4) (min (b₀/4) (ct/4))) := le_min ha01 (le_min ha0r (le_min ha0b ha0ct))
  have hr4 : 4*a₀ ≤ r := by linarith
  have hct4 : 4*a₀ ≤ ct := by linarith
  have hd₀ := h_directions.2 d₀ (by simp)
  have hd₁ := h_directions.2 d₁ (by simp)
  have hdd := Case1FeasibilityComponents.oriented_finite_and_norm μ₁ μ₂ μW normG normK h_normG h_normK Phat Qhat χ d₀ d₁ hd₀.1 hd₁.1
  have hn₀ := Case1FeasibilityComponents.finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.1 hdd.1 hdd.2.2.1
  have hn₁ := Case1FeasibilityComponents.finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.2 hdd.2.1 hdd.2.2.2
  have hc₀ : RawCentered μ₁ μ₂ μW d₀ := ⟨hd₀.2.density.1,hd₀.2.density.2.1⟩
  have hc₁ : RawCentered μ₁ μ₂ μW d₁ := ⟨hd₁.2.density.1,hd₁.2.density.2.1⟩
  have hcd₀ : RawCentered μ₁ μ₂ μW dd.1 := Case1GapComponents.raw_centered_scale μ₁ μ₂ μW d₀ _ hc₀
  have hcd₁ : RawCentered μ₁ μ₂ μW dd.2 := Case1GapComponents.raw_centered_scale μ₁ μ₂ μW _ _ (Case1GapComponents.raw_centered_scale μ₁ μ₂ μW d₁ _ hc₁)
  have hRect := Case1FeasibilityComponents.oriented_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK χ d₀ d₁ (fun _ => 1) ct
    (h_rectangle (fun _ => 1) measurable_const (fun _ => by norm_num)).1
    (by simpa only [Case1GapComponents.modulateRaw_one] using And.intro hcd₀ hcd₁) hI
  simp only [Case1GapComponents.modulateRaw_one] at hRect
  have hDom := Case1GapComponents.actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK dd.1 dd.2 hdd.1 hdd.2.1 hn₀ hn₁
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hRect
  have hp00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity p0 d.1 e.1 0 0=p0 := by funext x; simp [Definitions.twoParameterDensity]
  have hq00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity q0 d.2 e.2 0 0=q0 := by funext x; simp [Definitions.twoParameterDensity]
  rw [hp00,hq00] at hDom
  simp only [signedTwoParameterLaw,Case1GapComponents.signedPathLaw_time_zero] at hDom
  have hSwap := Case1FeasibilityComponents.presented_rectangle_swap μ₁ μ₂ μW M model Phat Qhat p0 q0 dd.1 dd.2 ct hRect
  have hSwapDom := Case1GapComponents.actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK dd.2 dd.1 hdd.2.1 hdd.1 hn₁ hn₀
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hSwap
  rw [hp00,hq00] at hSwapDom
  simp only [signedTwoParameterLaw,Case1GapComponents.signedPathLaw_time_zero] at hSwapDom
  have hv₀ := slice_first_integrable_of_dominated μ₁ μ₂ μW M model p0 q0 normG normK r Φ h_dominated
    Phat Qhat p0 q0 dd.2 dd.1 hSwapDom.1 hSwapDom.2.1 hSwapDom.2.2.1 hSwapDom.2.2.2
  have hv₁ := slice_first_integrable_of_dominated μ₁ μ₂ μW M model p0 q0 normG normK r Φ h_dominated
    Phat Qhat p0 q0 dd.1 dd.2 hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2
  have hpInt := DensityPresentationComponents.represented_density_integrable ((μ₁.prod μ₂).prod μW) Phat p0 h_anchor.2.1
  have hqInt := DensityPresentationComponents.represented_density_integrable (μ₁.prod μ₂) Qhat q0 h_anchor.2.2.1
  let k := fun N : ℕ => ⌈Real.logb 2 (max (2*(N : ℝ)) (2*Real.exp 1*(N : ℝ)^2/((2*ξ-1)^2/4)))⌉₊
  let m := fun N => 2^(k N)
  have hm : ∀ N, 0 < m N := fun N => Nat.pow_pos (by norm_num)
  have hParts : ∀ N, ∃ B : Fin (m N) × Bool → Set Z₁, Assumptions.Case1SelectedPartition μ₁ μ₂ μW p0 q0 Φ dd.1 dd.2 B := fun N =>
    selected_partition_from_integrable_weights μ₁ μ₂ μW h_nontrivial p0 q0 Φ dd.1 dd.2 hpInt hqInt
      hdd.1.2.1 hdd.2.1.2.1 hdd.1.2.2.2.1 hdd.2.1.2.2.2.1 hv₀ hv₁ (k N)
  choose B hPart using hParts
  have hB : ∀ N, Definitions.IsPairedPartition (B N) := fun N => (hPart N).2.1
  have hsize : ∀ N, ∀ hN : 0 < N, m N=(Definitions.TestingParameters N hN ξ h_quantile).2.1 := by intro N hN; rfl
  obtain ⟨K,hK,hScale⟩ := case1_scale_product_rate L₁ L₂ Lχ₂ I a₀ hL₁ hL₂ hLχ₂ hI ha₀
  let Cnp := I*K/8
  have hCnp : 0 < Cnp := div_pos (mul_pos hI hK) (by norm_num)
  refine ⟨Cnp,hCnp,?_⟩
  intro εγ εα hReg hOrder
  have hVanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) := ⟨hReg.2.1,hReg.2.2.1⟩
  obtain ⟨Nprod,hProd⟩ := hScale εγ εα hReg.2.2.1 hOrder
  obtain ⟨Nf,hFeas⟩ := anchor_case1_feasible_forχ
    (χ := χ)
    (p0 := p0) (q0 := q0)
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
    (a₀ := a₀) (ha₀ := ha₀) (hcap := hcap) (εγ := εγ) (εα := εα) (hvanish := hVanish) (horder := hOrder)
    (m := m) (hm := hm) (B := B) (hB := hB) (hpartition := hPart) (hbalance := hbalance)
  obtain ⟨Nh,hHell⟩ := anchor_case1_hellinger_forχ
    (χ := χ)
    (p0 := p0) (q0 := q0)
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
    (a₀ := a₀) (ha₀ := ha₀) (hcap := hcap) (εγ := εγ) (εα := εα) (hvanish := hVanish) (horder := hOrder)
    (m := m) (hm := hm) (B := B) (hB := hB) (hpartition := hPart) (hbalance := hbalance) (hsize := hsize)
  obtain ⟨Ng,hGap⟩ := anchor_case1_gap_of_axis_affine_forχ
    (χ := χ)
    (p0 := p0) (q0 := q0)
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
    (a₀ := a₀) (ha₀ := ha₀) (hcap := hcap) (εγ := εγ) (εα := εα) (hvanish := hVanish) (horder := hOrder)
    (m := m) (hm := hm) (B := B) (hB := hB) (hpartition := hPart) (hbalance := hbalance)
    (hAxisAffine := fun N signs => hAxisAffine a₀ ha₀ hcap (m N) (hm N) (B N) (hB N)
      (hPart N) signs)
  let N₀ := max Nf (max Nh (max Ng Nprod))
  refine ⟨N₀,?_⟩
  intro N hNN hN
  have hNBounds : Nf ≤ N ∧ Nh ≤ N ∧ Ng ≤ N ∧ Nprod ≤ N := by simpa only [N₀,max_le_iff] using hNN
  let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
  let alternatives := fun signs => rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2
    (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) ab.1 ab.2
  let classN := fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)
  have hSelectedAnchor := Case1FeasibilityComponents.feasibleModel_selected_admissible
    μ₁ μ₂ μW M p q coupling Phat Qhat h_anchor.1
  have hMeas := h_owner.selected_measurable Phat Qhat hSelectedAnchor
  have hAnchor : (Phat,Qhat) ∈ classN := by
    refine ⟨h_anchor.1,hMeas.1,hMeas.2,hMeas.1,hMeas.2,?_,?_⟩ <;> simp [l2Error]
  have hAlt : ∀ signs, alternatives signs ∈ classN := fun signs => (hFeas N hNBounds.1 signs).1
  let π : ProbabilityMeasure (Fin (m N) → Bool) := ⟨(PMF.uniformOfFintype (Fin (m N) → Bool)).toMeasure,by infer_instance⟩
  have hH : Causalean.Stat.Minimax.hellingerSqMeasure (jointSampleLaw Phat Qhat N)
      ((π : Measure (Fin (m N) → Bool)).bind (fun signs => jointSampleLaw (alternatives signs).1 (alternatives signs).2 N)) ≤ (2*ξ-1)^2/4 :=
    hHell N hNBounds.2.1 hN
  have hRiskN := cs_risk_ge_of_full_joint_mixture χ N hN ξ h_quantile classN Phat Qhat hAnchor alternatives hAlt π (I*ab.1*ab.2/8)
    (fun signs => by have hg := hGap N hNBounds.2.2.1 signs; linarith) hH
  have hProduct := hProd N hNBounds.2.2.2
  have hReal : Cnp*(εγ N : ℝ)*(εα N : ℝ) ≤ I*ab.1*ab.2/8 := by
    have hmul := mul_le_mul_of_nonneg_left hProduct (show 0 ≤ I/8 by positivity)
    calc
      _ = (I/8)*(K*(εγ N : ℝ)*(εα N : ℝ)) := by dsimp only [Cnp]; ring
      _ ≤ (I/8)*(ab.1*ab.2) := hmul
      _ = _ := by ring
  have hRiskProd := (ENNReal.ofReal_le_ofReal hReal).trans hRiskN
  simpa only [mul_assoc] using hRiskProd


end ExplicitTargetCase1ProductRisk

/-! UNCOMPILED actual-target quadratic branch. Existing constructive proof
retained, with only χ made explicit, unused raw-Riesz inputs removed, and checked
actualχ slice/parametric helpers substituted. No statistical rate is assumed. -/
section ExplicitTargetQuadraticCase2
open Filter
open scoped NNReal Topology
open Case2RiskComponents Case2GapComponents Case1FeasibilityComponents Case1GapComponents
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
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)

set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
-- keep: Saved declaration case2_quadratic_rate_forχ retained for earlier verified
-- endpoint/API comparison under the explicit old-proof preservation instruction; no
-- current production caller is claimed.
/-- From [the represented anchor and density bounds](hyp:h_anchor,h_density),
[direction norm and modulation inequalities](hyp:h_normG,h_normK,h_normModG,h_normModK),
[the positive local regularity constants](hyp:h_neighborhood),
[nuisance derivatives and Taylor controls](hyp:h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change),
[the actual target's derivative and Hessian controls](hyp:h_targetC2,h_hessian),
[nontrivial slicing and convex integrable slices](hyp:h_nontrivial,h_convex),
[nuisance slice dependence](hyp:h_slice),
[the same target's integrable slice identity and dominated derivatives](hyp:h_representation,h_dominated),
[finite feasible directions, invariant nuisance classes and actual rectangles](hyp:h_directions,h_invariant,h_rectangle),
[the nonzero mixed and parametric derivatives](hyp:h_mixed,h_parametric),
[the selected-version owner](hyp:h_owner), [the quantile and positive floor constant](hyp:h_quantile,h_floorConstant),
[modulation feasibility](hyp:h_modulation), and [nonzero diagonal target curvature](hyp:hpure),
[prove the original eventual squared-regression-radius plus inverse-square-root-sample-size
minimax lower rate for the same fitted class and all original radius regimes](goal).
The original actual-law, slice separation, Hellinger, zero-radius and testing
proofs are retained with χ explicit; no Riesz-domain condition is assumed. -/
lemma case2_quadratic_rate_forχ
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
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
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
      Assumptions.Case2RadiusOrder εγ εα →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  classical
  let d := normalizedRawDirection μ₁ μ₂ μW normG normK e₀
  let e := normalizedRawDirection μ₁ μ₂ μW normG normK e₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d
  have hI : I ≠ 0 := Case1RiskComponents.normalized_mixed_nonzero μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₀ hpure
  have hIpos : 0 < |I| := abs_pos.mpr hI
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hL₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  let a₀ := min 1 (min (r/4) (min (ct/4) (|I|/(2*(Lχ₃+1)))))
  let t₀ := min a₀ (b₀/4)
  have ha₀ : 0 < a₀ := lt_min (by norm_num) (lt_min (by linarith [h_neighborhood.1])
    (lt_min (by linarith [h_directions.1]) (div_pos hIpos (by positivity))))
  have ht₀ : 0 < t₀ := lt_min ha₀ (by linarith [h_density.2.2.1])
  have hta : t₀ ≤ a₀ := min_le_left _ _
  have ht1 : t₀ ≤ 1 := hta.trans (min_le_left _ _)
  have htb : t₀ ≤ b₀/4 := min_le_right _ _
  have hr4 : 4*t₀ ≤ r := by
    have hh : a₀ ≤ r/4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hct4 : 4*t₀ ≤ ct := by
    have hh : a₀ ≤ ct/4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hSmall : Lχ₃*t₀ ≤ |I|/2 := by
    have hh : a₀ ≤ |I|/(2*(Lχ₃+1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hh' := (le_div_iff₀ (by positivity : 0 < 2*(Lχ₃+1))).mp hh
    nlinarith
  have hd₀ := h_directions.2 e₀ (by simp)
  have hd₁ := h_directions.2 e₁ (by simp)
  have hd := normalized_finite μ₁ μ₂ μW normG normK h_normG h_normK e₀ hd₀.1
  have he := normalized_finite μ₁ μ₂ μW normG normK h_normG h_normK e₁ hd₁.1
  have hnd := normalized_raw_norm_le_one μ₁ μ₂ μW normG normK h_normG h_normK e₀
  have hne := normalized_raw_norm_le_one μ₁ μ₂ μW normG normK h_normG h_normK e₁
  have hnD := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK d hd hnd
  have hnE := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK e he hne
  have hc₀ : RawCentered μ₁ μ₂ μW e₀ := ⟨hd₀.2.density.1,hd₀.2.density.2.1⟩
  have hc₁ : RawCentered μ₁ μ₂ μW e₁ := ⟨hd₁.2.density.1,hd₁.2.density.2.1⟩
  have hcd : RawCentered μ₁ μ₂ μW d := raw_centered_scale μ₁ μ₂ μW e₀ _ hc₀
  have hce : RawCentered μ₁ μ₂ μW e := raw_centered_scale μ₁ μ₂ μW e₁ _ hc₁
  have hConstRect := normalized_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK e₀ e₁ (fun _ => 1) ct
    (h_rectangle (fun _ => 1) measurable_const (fun _ => by norm_num)).2
    (by simpa only [modulateRaw_one] using hcd) (by simpa only [modulateRaw_one] using hce)
  simp only [modulateRaw_one] at hConstRect
  have hp00 (u v : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity (p Phat) u.1 v.1 0 0=p Phat := by funext x; simp [Definitions.twoParameterDensity]
  have hq00 (u v : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity (q Qhat) u.2 v.2 0 0=q Qhat := by funext x; simp [Definitions.twoParameterDensity]
  have hDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK d e hd he hnD hnE
    r ct t₀ 0 0 ht₀ (by simpa using ht₀.le) (by simpa using ht₀.le) hr4 hct4 hConstRect
  rw [hp00,hq00] at hDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hDom
  obtain ⟨δ,hδ,hSeg⟩ := hDom.2.1.2
  have hDiag := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (p Phat) (q Qhat) (q Qhat) d r δ hδ hSeg
  have hCurvOriginal := target_second_as_slice_integral_forχ μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r χ Φ
    h_representation h_dominated Phat Qhat (p Phat) (q Qhat) d d hDom.1 hDom.2.1 hDom.2.1 hDiag
  have hvD := Case1RiskComponents.slice_first_integrable_of_dominated μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ h_dominated
    Phat Qhat (p Phat) (q Qhat) d d hDom.1 hDom.2.1 hDom.2.1 hDiag
  have hvE := Case1RiskComponents.slice_first_integrable_of_dominated μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ h_dominated
    Phat Qhat (p Phat) (q Qhat) d e hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2
  have hpInt := DensityPresentationComponents.represented_density_integrable ((μ₁.prod μ₂).prod μW) Phat (p Phat) h_anchor.2.1
  have hqInt := DensityPresentationComponents.represented_density_integrable (μ₁.prod μ₂) Qhat (q Qhat) h_anchor.2.2.1
  let Cη := 8*(L₁+L₂+1)
  have hCη : 0 < Cη := by dsimp only [Cη]; positivity
  let Cnp := |I|/(8*Cη^2)
  have hCnp : 0 < Cnp := div_pos hIpos (by positivity)
  obtain ⟨Cp,hCp,hParam⟩ := parametric_rootn_forχ
    (χ := χ)
    (h_anchor := h_anchor) (h_normG := h_normG) (h_normK := h_normK) (h_convex := h_convex)
    (h_density := ⟨b₀,b₁,h_density⟩) (h_neighborhood := h_neighborhood) (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds) (h_remainder := h_remainder) (h_change := h_change) (h_targetC2 := h_targetC2)
    (h_hessian := h_hessian) (h_parametric := ⟨dc,h_parametric⟩) (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant) (h_owner := h_owner)
  let C := min Cnp Cp/2
  have hC : 0 < C := div_pos (lt_min hCnp hCp) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro εγ εα hReg _hOrder
  obtain ⟨Np,hParamN⟩ := hParam εγ εα (Case1RiskComponents.example_floor_for_parametric cmin εγ εα hReg)
  have hsmall : ∀ᶠ N in atTop, (εγ N : ℝ) < t₀*Cη := hReg.2.1.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨Ns,hNs⟩ := eventually_atTop.1 hsmall
  refine ⟨max Ns Np,?_⟩
  intro N hNN hN
  have hNsN : Ns ≤ N := (le_max_left _ _).trans hNN
  have hNpN : Np ≤ N := (le_max_right _ _).trans hNN
  let t := (εγ N : ℝ)/Cη
  have ht : 0 ≤ t := div_nonneg (NNReal.coe_nonneg _) hCη.le
  have htt : t ≤ t₀ := (div_le_iff₀ hCη).mpr (hNs N hNsN).le
  have htct : |t| ≤ ct := by rw [abs_of_nonneg ht]; linarith
  have htOne : t ≤ 1 := htt.trans ht1
  have hCal : Cη*t=(εγ N : ℝ) := by dsimp only [t]; field_simp
  let k := ⌈Real.logb 2 (max (2*(N : ℝ)) (2*Real.exp 1*(N : ℝ)^2/((2*ξ-1)^2/4)))⌉₊
  let m := 2^k
  have hm : 0 < m := Nat.pow_pos (by norm_num)
  have hSize : m=(Definitions.TestingParameters N hN ξ h_quantile).2.1 := rfl
  obtain ⟨B,hPart⟩ := Case1RiskComponents.selected_partition_from_integrable_weights μ₁ μ₂ μW h_nontrivial (p Phat) (q Qhat) Φ d e hpInt hqInt
    hd.2.1 he.2.1 hd.2.2.2.1 he.2.2.2.1 hvD hvE k
  have hB := hPart.2.1
  let bump := fun signs => Definitions.GeneralPairedBump m hm B hB signs
  let alternatives := fun signs =>
    (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw (bump signs) d).1) t,
     signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ (modulateRaw (bump signs) d).2) t)
  let classN := fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)
  have hPacket (signs : Fin m → Bool) :
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model (alternatives signs).1 (alternatives signs).2
        (Definitions.affineDensity (p Phat) (modulateRaw (bump signs) d).1 t)
        (Definitions.affineDensity (q Qhat) (modulateRaw (bump signs) d).2 t) ∧
      alternatives signs ∈ classN ∧
      |I| *t^2/4 ≤ Real.sign I*(χ (alternatives signs).1 (alternatives signs).2-χ Phat Qhat) := by
    let ψ := bump signs
    let u := modulateRaw ψ d
    let v := modulateRaw ψ e
    have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable hm B hB signs
    have hbψ (z : Z₁) : |ψ z| ≤ 1 := by
      have hh : ψ z^2=1 := PairedBumpComponents.bump_square_one hm B hB signs z
      nlinarith [sq_abs (ψ z),abs_nonneg (ψ z)]
    have hu := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK d hd hnd ψ hmψ hbψ
    have hv := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK e he hne ψ hmψ hbψ
    have hc := case1_partition_centered μ₁ μ₂ μW (p Phat) (q Qhat) Φ d e hm B hB hPart signs
    have hRect := normalized_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK e₀ e₁ ψ ct
      (h_rectangle ψ hmψ hbψ).2 hc.1 hc.2
    have hAt := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK u v hu.1 hv.1 hu.2.2 hv.2.2
      r ct t₀ 0 0 ht₀ (by simpa using ht₀.le) (by simpa using ht₀.le) hr4 hct4 hRect
    rw [hp00,hq00] at hAt
    simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hAt
    obtain ⟨_hBase,R,S,_hR,_hS,_hEndBase,hStep,_hOtherStep⟩ := two_coordinate_domains μ₁ μ₂ μW normG normK M model Phat Qhat (p Phat) (q Qhat)
      u v hu.1 hv.1 hu.2.2 hv.2.2 hu.2.1 hv.2.1 r ct t₀ t 0 ht₀ ht (by norm_num) htt ht₀.le hr4 hct4 hRect
    have hCand := ParametricPathComponents.regular_segment_actual_base μ₁ μ₂ μW M model Phat Qhat
      (p Phat) (p Phat) (q Qhat) (q Qhat) u r (2*t₀) t hStep.2.1 hStep.2.2.1
    have hPD : densityDistance ((μ₁.prod μ₂).prod μW) (Definitions.affineDensity (p Phat) u.1 t) (p Phat) ≤ ENNReal.ofReal t := by
      have hh := two_parameter_distance ((μ₁.prod μ₂).prod μW) (p Phat) u.1 v.1 hu.1.1 hv.1.1 hu.2.2.1 hv.2.2.1 t 0
      have heq : Definitions.twoParameterDensity (p Phat) u.1 v.1 t 0=Definitions.affineDensity (p Phat) u.1 t := by
        funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
      rw [heq] at hh
      simpa only [abs_zero,add_zero,abs_of_nonneg ht] using hh
    have hTrain := measure_le_twice ((μ₁.prod μ₂).prod μW) Phat (alternatives signs).1 (p Phat)
      (Definitions.affineDensity (p Phat) u.1 t) h_density.1 hCand.1.2.1 b₀ h_density.2.2.1
      (h_density.2.2.2.2.1.mono fun _ hx => hx.1)
      (hPD.trans (ENNReal.ofReal_le_ofReal (by linarith [h_density.2.2.1])))
    have hAlphaInv := AEInvariantComponents.normalized_alpha_invariant_ae μ₁ μ₂ μW normG normK
      (p Phat) (q Qhat) valueα e₀ ψ
      (AEInvariantComponents.paired_bump_range_finite hm B hB signs)
      t ct hbψ htct (fun s hs => (h_invariant s hs).2)
    let n := rawDirectionNorm μ₁ μ₂ μW normG normK u
    have hn₀ : 0 ≤ n := ENNReal.toReal_nonneg
    have hn₁ : n ≤ 1 := hu.2.1
    have hnt : n*t ≤ t := by nlinarith
    have hn₂ : n^2 ≤ 1 := by nlinarith
    have ht₂ : t^2 ≤ t := by nlinarith
    have hnt₂ : t^2*n^2 ≤ t := by
      calc
        _ ≤ t^2*1 := mul_le_mul_of_nonneg_left hn₂ (sq_nonneg t)
        _ ≤ _ := by simpa only [mul_one] using ht₂
    have hBudget : 2*(L₁*n*|t|+L₂*t^2*n^2) ≤ (εγ N : ℝ) := by
      rw [abs_of_nonneg ht]
      have h₁ := mul_le_mul_of_nonneg_left hnt hL₁.le
      have h₂ := mul_le_mul_of_nonneg_left hnt₂ hL₂.le
      dsimp only [Cη] at hCal
      nlinarith
    have hFit := AECase2RiskComponents.alpha_invariant_fitted_membership_ae μ₁ μ₂ μW M p q coupling Phat Qhat (p Phat) (q Qhat) normG normK
      γClass αClass Γγ Γα valueγ valueα r ct L₁ L₂ (2*t₀) t hL₁.le hL₂.le u h_owner hAt.1 hStep
      h_nuisanceBounds h_remainder hTrain hAlphaInv (εγ N) (εα N) hBudget
    obtain ⟨δu,hδu,hSegu⟩ := hAt.2.1.2
    have hDiagu := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (p Phat) (q Qhat) (q Qhat) u r δu hδu hSegu
    have hFirst : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u=0 := by
      rw [target_first_as_slice_integral_forχ μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r χ Φ
        h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u u hAt.1 hAt.2.1 hAt.2.1 hDiagu]
      have hh := hPart.2.2.2.2 d (by left; rfl)
      exact paired_slice_first_integral_zero μ₁ Φ (p Phat) (q Qhat) d hm B hB signs hh.1 hh.2
    have hSecond : targetSecondRaw μ₁ μ₂ μW Phat Qhat χ u u=I := by
      rw [target_second_as_slice_integral_forχ μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r χ Φ
        h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u u hAt.1 hAt.2.1 hAt.2.1 hDiagu]
      change (∫ z, sliceTargetSecond Φ (p Phat) (q Qhat) (modulateRaw ψ d) (modulateRaw ψ d) z ∂μ₁)=I
      simp_rw [slice_second_modulation]
      have hsq (z : Z₁) : ψ z^2=1 := PairedBumpComponents.bump_square_one hm B hB signs z
      simp_rw [hsq,one_mul]
      exact hCurvOriginal.symm
    have hSwap := presented_rectangle_swap μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) u v ct hRect
    have hGap := quadratic_gap_on_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK v u
      hv.1 hu.1 hv.2.2 hu.2.2 hv.2.1 hu.2.1 r ct t₀ t ht₀ htt hr4 hct4 hSwap χ Lχ₂ Lχ₃ hL₃.le h_targetC2 h_hessian
      I hI ht hFirst hSecond hSmall
    exact ⟨hCand.1,hFit,hGap⟩
  let dg : (Z₁ × Z₂) × W → ℝ := fun x => t*d.1 x
  let dk : Z₁ × Z₂ → ℝ := fun x => t*d.2 x
  have hdg : Integrable dg ((μ₁.prod μ₂).prod μW) := hd.2.1.const_mul t
  have hdk : Integrable dk (μ₁.prod μ₂) := hd.2.2.2.1.const_mul t
  have hdgN : eLpNorm dg ⊤ ((μ₁.prod μ₂).prod μW) ≤ ENNReal.ofReal (b₀/2) := by
    have hh := two_parameter_distance ((μ₁.prod μ₂).prod μW) (fun _ => 0) d.1 e.1 hd.1 he.1 hnD.1 hnE.1 t 0
    have heq : (fun x => Definitions.twoParameterDensity (fun _ => 0) d.1 e.1 t 0 x-0)=dg := by funext x; simp [Definitions.twoParameterDensity,dg]
    change eLpNorm _ ⊤ _ ≤ _ at hh
    rw [heq] at hh
    apply hh.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ht,abs_zero,add_zero]
    linarith [h_density.2.2.1]
  have hdkN : eLpNorm dk ⊤ (μ₁.prod μ₂) ≤ ENNReal.ofReal (b₀/2) := by
    have hh := two_parameter_distance (μ₁.prod μ₂) (fun _ => 0) d.2 e.2 hd.2.2.1 he.2.2.1 hnD.2 hnE.2 t 0
    have heq : (fun x => Definitions.twoParameterDensity (fun _ => 0) d.2 e.2 t 0 x-0)=dk := by funext x; simp [Definitions.twoParameterDensity,dk]
    change eLpNorm _ ⊤ _ ≤ _ at hh
    rw [heq] at hh
    apply hh.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ht,abs_zero,add_zero]
    linarith [h_density.2.2.1]
  have hpB := (hPart.2.2.1 (p Phat) (by left; rfl)).2
  have hqB := (hPart.2.2.2.1 (q Qhat) (by left; rfl)).2
  have hdgB (i : Fin m) : (∫ x in {x | x.1.1 ∈ B (i,true)}, dg x ∂(μ₁.prod μ₂).prod μW)=
      ∫ x in {x | x.1.1 ∈ B (i,false)}, dg x ∂(μ₁.prod μ₂).prod μW := by
    dsimp only [dg]
    rw [integral_const_mul,integral_const_mul]
    congr 1
    exact ((hPart.2.2.1 d.1 (by right; left; rfl)).2 (i,true)).trans ((hPart.2.2.1 d.1 (by right; left; rfl)).2 (i,false)).symm
  have hdkB (i : Fin m) : (∫ x in {x | x.1 ∈ B (i,true)}, dk x ∂μ₁.prod μ₂)=
      ∫ x in {x | x.1 ∈ B (i,false)}, dk x ∂μ₁.prod μ₂ := by
    dsimp only [dk]
    rw [integral_const_mul,integral_const_mul]
    congr 1
    exact ((hPart.2.2.2.1 d.2 (by right; left; rfl)).2 (i,true)).trans ((hPart.2.2.2.1 d.2 (by right; left; rfl)).2 (i,false)).symm
  have hPRep (signs : Fin m → Bool) : RepresentsDensity ((μ₁.prod μ₂).prod μW) (alternatives signs).1
      (fun x => p Phat x+bump signs x.1.1*dg x) := by
    have heq : Definitions.affineDensity (p Phat) (modulateRaw (bump signs) d).1 t=
        (fun x => p Phat x+bump signs x.1.1*dg x) := by
      funext x; dsimp only [Definitions.affineDensity,modulateRaw,dg]; ring
    exact heq ▸ (hPacket signs).1.2.1
  have hQRep (signs : Fin m → Bool) : RepresentsDensity (μ₁.prod μ₂) (alternatives signs).2
      (fun x => q Qhat x+bump signs x.1*dk x) := by
    have heq : Definitions.affineDensity (q Qhat) (modulateRaw (bump signs) d).2 t=
        (fun x => q Qhat x+bump signs x.1*dk x) := by
      funext x; dsimp only [Definitions.affineDensity,modulateRaw,dk]; ring
    exact heq ▸ (hPacket signs).1.2.2.1
  have hsz := Case1HellingerComponents.testing_size_bounds N hN ξ h_quantile
  rw [← hSize] at hsz
  have hbound := Case1HellingerComponents.heterogeneous_paired_bound ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    Phat Qhat (fun signs => (alternatives signs).1) (fun signs => (alternatives signs).2)
    (p Phat) dg (q Qhat) dk (fun x => x.1.1) Prod.fst B hB N hm hsz.2.1 hsz.1
    h_density.1 h_density.2.1 (measurable_fst.comp measurable_fst) measurable_fst hdg hdk hpB hqB hdgB hdkB hPRep hQRep
    b₀ h_density.2.2.1 (h_density.2.2.2.2.1.mono fun _ hx => hx.1) (h_density.2.2.2.2.2.mono fun _ hx => hx.1) hdgN hdkN
  let π : ProbabilityMeasure (Fin m → Bool) := ⟨(PMF.uniformOfFintype (Fin m → Bool)).toMeasure,by infer_instance⟩
  have hH : Causalean.Stat.Minimax.hellingerSqMeasure (jointSampleLaw Phat Qhat N)
      ((π : Measure (Fin m → Bool)).bind (fun signs => jointSampleLaw (alternatives signs).1 (alternatives signs).2 N)) ≤ (2*ξ-1)^2/4 := by
    have hδ : 0 ≤ (2*ξ-1)^2/4 := by positivity
    apply (ENNReal.ofReal_le_ofReal_iff hδ).mp
    exact hbound.trans (ENNReal.ofReal_le_ofReal hsz.2.2.2)
  have hMeas := h_owner.selected_measurable Phat Qhat h_anchor
  have hAnchor : (Phat,Qhat) ∈ classN := by
    refine ⟨h_anchor.1,hMeas.1,hMeas.2,hMeas.1,hMeas.2,?_,?_⟩ <;> simp [l2Error]
  have hAlt : ∀ signs, alternatives signs ∈ classN := fun signs => (hPacket signs).2.1
  have hRiskSigned := Case1RiskComponents.cs_risk_ge_of_full_joint_mixture (fun P Q => Real.sign I*χ P Q) N hN ξ h_quantile
    classN Phat Qhat hAnchor alternatives hAlt π (|I| *t^2/8)
    (fun signs => by have hh := (hPacket signs).2.2; linarith) hH
  have hσ : |Real.sign I|=1 := by
    rcases lt_or_gt_of_ne hI with hneg|hpos
    · rw [Real.sign_of_neg hneg]; norm_num
    · rw [Real.sign_of_pos hpos]; norm_num
  have hRiskQuad := hRiskSigned.trans (cs_minimax_unit_mul_le χ N hN ξ
    ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩ classN (Real.sign I) hσ)
  have hScale : Cnp*(εγ N : ℝ)^2=|I| *t^2/8 := by
    dsimp only [Cnp,t]
    field_simp
  rw [← hScale] at hRiskQuad
  have hRiskParam := hParamN N hNpN hN
  let u := (εγ N : ℝ)^2
  let v := (Real.sqrt (N : ℝ))⁻¹
  have hu : 0 ≤ u := sq_nonneg _
  have hv : 0 ≤ v := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hCombination := Case1RiskComponents.combine_product_and_rootn Cnp Cp u v hu hv
  have hSup : max (ENNReal.ofReal (Cnp*u)) (ENNReal.ofReal (Cp*v)) ≤
      Definitions.CsMinimaxRisk χ N hN ξ ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩ classN :=
    max_le (by simpa only [u] using hRiskQuad) (by simpa only [v,div_eq_mul_inv] using hRiskParam)
  change ENNReal.ofReal (C*(u+v)) ≤ _
  apply (ENNReal.ofReal_le_ofReal hCombination).trans
  rw [ENNReal.ofReal_max]
  exact hSup

end ExplicitTargetQuadraticCase2

end Papers.GeneralFunctional.RieszExtensionTargetBackend
end VerifiedExplicitTargetBackend16Packet


section VerifiedSourceCase1Own3Packet
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.RieszExtensionTargetBackend
/-! UNCOMPILED source gamma-axis realization. This constructs the internal
Case1 affine-value hook from weak Riesz data, actual target VALUE identification,
selected reference-class versions and the existing presented source rectangles. -/
section SourceGammaAxis
open Filter ProbabilityTheory
open scoped NNReal Topology
open RieszExtensionCalculusRepair RawCommonVersionsProposal
open Case1FeasibilityComponents Case1GapComponents Case1RiskComponents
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
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)

variable (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Kernel (Z₁ × Z₂) W)

set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- From [the admissible anchor and density bounds](hyp:hAnchor,hDensity),
[direction norm and modulation laws](hyp:hG,hK,hModG,hModK),
[finite feasible directions and their actual centered rectangles](hyp:hDirections,hRectangle),
[the source regression invariance and nonzero mixed curvature](hyp:hInvariant,hMixed),
[the selected-version owner](hyp:hOwner),
[the weak Riesz family and on-domain moment integrability](hyp:hWeak,hMom),
[the same target's available-class VALUE definition](hyp:hValues),
and [a positive balanced paired partition](hyp:m,hm,B,hB,hPart),
[derive full-source-cap target affinity for every source sign vector](goal).
No target-affinity or rate assumption is supplied. -/
lemma source_gamma_axis_affine_for_partitions
    (hAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat p0 q0)
    (hDensity : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
      Phat Qhat p0 q0 b₀ b₁)
    (hG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (hModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) →
      ∀ g : (Z₁ × Z₂) × W → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) →
        normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1 * g o)) ≤
          ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (hModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) →
      ∀ k : Z₁ × Z₂ → ℝ, Integrable k (μ₁.prod μ₂) →
        normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
          ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (hDirections : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q
      normG normK d₀ d₁ e₀ e₁ ct)
    (hRectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat p0 q0
      d₀ d₁ e₀ e₁ ct)
    (hInvariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) p0 q0
      valueγ valueα d₀ e₀ ct)
    (hMixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (hOwner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (hWeak : WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ domain, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ domain hWeak hMom χ)
    (m : ℕ) (hm : 0 < m) (B : Fin m × Bool → Set Z₁)
    (hB : Definitions.IsPairedPartition B)
    (hPart : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW p0 q0 Φ dd.1 dd.2 B) :
    ∀ signs : Fin m → Bool,
      let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let ψ := Definitions.GeneralPairedBump m hm B hB signs
      let u := modulateRaw ψ dd.1
      ∃ A B : ℝ, ∀ t : ℝ, |t| ≤ ct →
        χ (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) t)
          (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) t) = A * t + B := by
  intro signs
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
  let ψ := Definitions.GeneralPairedBump m hm B hB signs
  let u₀ := modulateRaw ψ dd.1
  let u₁ := modulateRaw ψ dd.2
  have hct : 0 < ct := hDirections.1
  have hI : 0 < targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2 :=
    oriented_mixed_positive μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁ hMixed.1
  have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable hm B hB signs
  have hbψ (z : Z₁) : |ψ z| ≤ 1 := by
    have hh := PairedBumpComponents.bump_square_one hm B hB signs z
    change ψ z ^ 2 = 1 at hh
    nlinarith [sq_abs (ψ z),abs_nonneg (ψ z)]
  have hfd₀ := (hDirections.2 d₀ (by simp)).1
  have hfd₁ := (hDirections.2 d₁ (by simp)).1
  have hdd := oriented_finite_and_norm μ₁ μ₂ μW normG normK hG hK Phat Qhat χ d₀ d₁ hfd₀ hfd₁
  have hu₀ := modulated_unit_direction μ₁ μ₂ μW normG normK hG hK hModG hModK
    dd.1 hdd.1 hdd.2.2.1 ψ hmψ hbψ
  have hu₁ := modulated_unit_direction μ₁ μ₂ μW normG normK hG hK hModG hModK
    dd.2 hdd.2.1 hdd.2.2.2 ψ hmψ hbψ
  have hCenters := case1_partition_centered μ₁ μ₂ μW p0 q0 Φ dd.1 dd.2 hm B hB hPart signs
  have hRect : PresentedRectangle μ₁ μ₂ μW M model Phat Qhat p0 q0 u₀ u₁ ct ct :=
    oriented_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK χ d₀ d₁ ψ ct
      ((hRectangle ψ hmψ hbψ).1) hCenters hI
  let R := localRieszLawRectangle_of_presented_finite μ₁ μ₂ μW M model Phat Qhat p0 q0
    hAnchor normG normK hG hK u₀ u₁ hu₀.1 hu₁.1 b₀ hDensity.2.2.1
      (hDensity.2.2.2.2.1.mono fun _ hx => hx.1) ct ct hct hct hRect
  obtain ⟨c₀,hc₀,hBound₀⟩ := TargetDifferentialComponents.anchor_marginal_reference_domination
    (μ₁.prod μ₂) μW Phat Qhat p0 q0 hAnchor.2.1 hAnchor.2.2.1 b₀ b₁ hDensity.2.2.1
    (hDensity.2.2.2.2.1.mono fun _ hx => hx.1)
    (hDensity.2.2.2.2.1.mono fun _ hx => hx.2)
  have hVersions (s t : ℝ) (hs : |s| ≤ R.a) (ht : |t| ≤ R.b) :
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (γClass (R.Ppath s t)) (γ (R.Ppath s t)) := by
    have hSelected := feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling
      (R.Ppath s t) (R.Qpath s t) (R.in_model s t hs ht)
    exact (hOwner.raw _ _ _ _ hSelected).1
  have hTarget := local_identification_of_available_extension_values (μ₁.prod μ₂) model κ γ γClass
    α νm νρ m₁ ρ domain hWeak hMom χ hValues Phat Qhat R c₀ hc₀ hBound₀ hVersions
  have hClassInvariant (s : ℝ) (hs : |s| ≤ R.a) : γClass (R.Ppath s 0) = γClass Phat := by
    have hAd := rectangle_actual_admissible μ₁ μ₂ μW M model Phat Qhat p0 q0 u₀ u₁
      ct ct s 0 hRect hs (by simpa using hct.le)
    have hLocal := (hOwner.raw _ _ _ _ hAd).1
    have hOrigin := (hOwner.raw _ _ _ _ hAnchor).1
    have hDensity : Definitions.twoParameterDensity p0 u₀.1 u₁.1 s 0 =
        Definitions.affineDensity p0 u₀.1 s := by
      funext o
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    rw [hDensity] at hLocal
    apply (LawInvariantComponents.selected_class_eq_iff (μ₁.prod μ₂) _ _ _ _ hLocal hOrigin).2
    exact AEInvariantComponents.normalized_gamma_invariant_ae μ₁ μ₂ μW normG normK p0 q0 valueγ
      d₀ ψ (AEInvariantComponents.paired_bump_range_finite hm B hB signs) s ct hbψ hs
      (fun t ht => (hInvariant t ht).1)
  obtain ⟨A,B,hAffine⟩ := local_axis_affine_from_reference_identification (μ₁.prod μ₂) model κ γ γClass
    α νm νρ m₁ ρ domain hWeak hMom Phat Qhat R c₀ hc₀ hBound₀ χ hTarget hClassInvariant
  refine ⟨A,B,?_⟩
  intro t ht
  have h := hAffine t ht
  change χ (signedTwoParameterLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u₀.1)
      (((μ₁.prod μ₂).prod μW).withDensityᵥ u₁.1) t 0)
    (signedTwoParameterLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u₀.2)
      ((μ₁.prod μ₂).withDensityᵥ u₁.2) t 0) = A * t + B at h
  simpa only [signedTwoParameterLaw,signedPathLaw_time_zero] using h

end SourceGammaAxis

/-! UNCOMPILED source Case1 product-rate front end. Semantic target values
and original weak source data instantiate the analytic axis hook inside this
proof; no axis-affinity or rate conclusion is assumed. Source tag remains held. -/
section SourceAnchorCase1ProductRate
open Filter ProbabilityTheory
open scoped NNReal Topology
open RawCommonVersionsProposal Case1RiskComponents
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
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)

variable (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Kernel (Z₁ × Z₂) W)

set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- From [the admissible anchor and density bounds](hyp:h_anchor,h_density),
[direction norm and modulation laws](hyp:h_normG,h_normK,h_normModG,h_normModK),
[local nuisance and target regularity](hyp:h_neighborhood,h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change,h_targetC2,h_hessian),
[nontrivial slicing, convex slices and nuisance slice dependence](hyp:h_nontrivial,h_convex,h_slice),
[the same target's slice identity and dominated derivatives](hyp:h_representation,h_dominated),
[the source directions, invariant classes, rectangles and nonzero derivatives](hyp:h_directions,h_invariant,h_rectangle,h_mixed,h_parametric),
[the selected-version owner](hyp:h_owner),
[the quantile, positive floor and modulation feasibility](hyp:h_quantile,h_floorConstant,h_modulation),
[weak fixed-kernel Riesz data and on-domain moment integrability](hyp:hWeak,hMom),
and [the actual target's available-class VALUE definition](hyp:hValues),
[prove the original eventual Case1 product minimax lower rate](goal).
The invariant-axis affinity is derived internally from the actual extension
backend; neither target affinity nor a statistical rate is an input. -/
lemma source_anchor_case1_product_rate_forχ
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat p0 q0)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat p0 q0 b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model p0 q0
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat p0 q0 normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat p0 q0
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat p0 q0 normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model p0 q0 normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model p0 q0 normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model p0 q0 normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) p0 q0 valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat p0 q0
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)

    (hWeak : RieszExtensionCalculusRepair.WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ domain, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ domain hWeak hMom χ)
    : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα →
      Assumptions.Case1RadiusOrder εγ εα →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ))) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  apply anchor_case1_product_risk_of_axis_affine_forχ
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK)
    (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα)
    (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (d₀ := d₀) (d₁ := d₁) (e₀ := e₀) (e₁ := e₁)
    (dc := dc) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (b₀ := b₀) (b₁ := b₁) (cmin := cmin) (ξ := ξ)
    (χ := χ) (p0 := p0) (q0 := q0)
    (h_anchor := h_anchor) (h_normG := h_normG) (h_normK := h_normK)
    (h_normModG := h_normModG) (h_normModK := h_normModK)
    (h_density := h_density) (h_neighborhood := h_neighborhood)
    (h_nuisanceC2 := h_nuisanceC2) (h_nuisanceBounds := h_nuisanceBounds)
    (h_remainder := h_remainder) (h_change := h_change)
    (h_targetC2 := h_targetC2) (h_hessian := h_hessian)
    (h_nontrivial := h_nontrivial) (h_convex := h_convex) (h_slice := h_slice)
    (h_representation := h_representation) (h_dominated := h_dominated)
    (h_directions := h_directions) (h_invariant := h_invariant) (h_rectangle := h_rectangle)
    (h_mixed := h_mixed) (h_parametric := h_parametric) (h_owner := h_owner)
    (h_quantile := h_quantile) (h_floorConstant := h_floorConstant) (h_modulation := h_modulation)
  intro a₀ ha₀ hcap m hm B hB
  dsimp only
  intro hPart signs
  obtain ⟨A,D,hAffine⟩ := source_gamma_axis_affine_for_partitions
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK)
    (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα)
    (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (d₀ := d₀) (d₁ := d₁) (e₀ := e₀) (e₁ := e₁)
    (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain)
    (ct := ct) (b₀ := b₀) (b₁ := b₁)
    (χ := χ) (p0 := p0) (q0 := q0) (κ := κ)
    (hAnchor := h_anchor) (hDensity := h_density) (hG := h_normG) (hK := h_normK)
    (hModG := h_normModG) (hModK := h_normModK)
    (hDirections := h_directions) (hRectangle := h_rectangle) (hInvariant := h_invariant)
    (hMixed := h_mixed) (hOwner := h_owner) (hWeak := hWeak) (hMom := hMom) (hValues := hValues)
    (m := m) (hm := hm) (B := B) (hB := hB) (hPart := hPart) signs
  refine ⟨A,D,?_⟩
  intro t ht
  have hcaps : a₀ ≤ 1 ∧ a₀ ≤ r / 4 ∧ a₀ ≤ b₀ / 4 ∧ a₀ ≤ ct / 4 := by
    simpa only [le_min_iff] using hcap
  have haCt : a₀ ≤ ct := by linarith [hcaps.2.2.2,h_directions.1]
  exact hAffine t (ht.trans haCt)

end SourceAnchorCase1ProductRate

/-! UNCOMPILED source actualχ Case1 rate. Reuses the existing common-frame
and scalar/statistical composition, replacing the strong raw-Riesz call by the
source weak-extension product front end. No axis-affinity/rate hypothesis. -/
section SourceActualCase1Rate
open Filter ProbabilityTheory
open scoped NNReal Topology
open RawCommonVersionsProposal Case1RiskComponents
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
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)

variable (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Kernel (Z₁ × Z₂) W)

set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- Given [the actual statistical anchor and density bounds](hyp:h_anchor,h_density),
[the source direction norms and modulation controls](hyp:h_normG,h_normK,h_normModG,h_normModK),
[local nuisance and target regularity](hyp:h_neighborhood,h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change,h_targetC2,h_hessian),
[nontrivial slicing, convex slices and nuisance slice dependence](hyp:h_nontrivial,h_convex,h_slice),
[the actual target's integrable slice identity and dominated derivatives](hyp:h_representation,h_dominated),
[finite feasible directions, law-class invariance and actual two-step rectangles](hyp:h_directions,h_invariant,h_rectangle),
[the nonzero mixed and parametric derivatives](hyp:h_mixed,h_parametric),
[the selected-version owner](hyp:h_owner),
[the quantile, positive floor and modulation feasibility](hyp:h_quantile,h_floorConstant,h_modulation),
[the weak Riesz family and on-domain integrability](hyp:hWeak,hMom), and
[the same target's available-class VALUE definition](hyp:hValues),
[prove the original eventual product-plus-parametric lower rate in Case1 on the
unchanged fitted candidate class](goal). The common raw frame, its compatibility
transfers, both hard families and the rate combination are constructed in the proof. -/
lemma source_case1_rate_forχ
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
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : LawInvariantComponents.LawInvariantDirections μ₁ μ₂ μW Phat Qhat γClass αClass d₀ e₀ ct)
    (h_rectangle : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)

    (hWeak : RieszExtensionCalculusRepair.WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ domain, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ domain hWeak hMom χ)
    : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα →
      Assumptions.Case1RadiusOrder εγ εα →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  classical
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
    γClass αClass Γγ Γα valueγ valueα h_owner h_invariant
  have hRectangleNew := commonMain_rectangles μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
  have hMixedNew := commonMain_mixed_curvature μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle χ h_mixed
  have hModulationNew := commonMain_modulation μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle dc h_modulation
  obtain ⟨Cnp,hCnp,hProduct⟩ := source_anchor_case1_product_rate_forχ
    (χ := χ) (κ := κ)
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (d₀ := C.e 0) (d₁ := C.e 1) (e₀ := C.e 2) (e₁ := C.e 3) (dc := dc)
    (r := r) (ct := c) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (b₀ := b₀) (b₁ := b₁) (cmin := cmin) (ξ := ξ) (p0 := C.p0) (q0 := C.q0)
    C.anchor_admissible h_normG h_normK h_normModG h_normModK hDensityNew hNeighborhoodNew
    hC2New hBoundsNew hTaylorNew hChangeNew hTargetNew hHessianNew h_nontrivial h_convex
    h_slice h_representation hDominatedNew hDirectionsNew hInvariantNew
    hRectangleNew hMixedNew h_parametric h_owner h_quantile h_floorConstant hModulationNew
    hWeak hMom hValues
  obtain ⟨Cp,hCp,hParam⟩ := parametric_rootn_forχ
    (χ := χ)
    (h_anchor := h_anchor) (h_normG := h_normG) (h_normK := h_normK) (h_convex := h_convex)
    (h_density := ⟨b₀,b₁,h_density⟩) (h_neighborhood := h_neighborhood) (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds) (h_remainder := h_remainder) (h_change := h_change)
    (h_targetC2 := h_targetC2) (h_hessian := h_hessian) (h_parametric := ⟨dc,h_parametric⟩)
    (h_quantile := h_quantile) (h_floorConstant := h_floorConstant) (h_owner := h_owner)
  let Cfinal := min Cnp Cp/2
  have hCfinal : 0 < Cfinal := div_pos (lt_min hCnp hCp) (by norm_num)
  refine ⟨Cfinal,hCfinal,?_⟩
  intro εγ εα hReg hOrder
  obtain ⟨Nnp,hProductN⟩ := hProduct εγ εα hReg hOrder
  obtain ⟨Np,hParamN⟩ := hParam εγ εα (Case1RiskComponents.example_floor_for_parametric cmin εγ εα hReg)
  refine ⟨max Nnp Np,?_⟩
  intro N hNN hN
  have hRP := hProductN N ((le_max_left _ _).trans hNN) hN
  have hRR := hParamN N ((le_max_right _ _).trans hNN) hN
  let u := (εγ N : ℝ)*(εα N : ℝ)
  let v := (Real.sqrt (N : ℝ))⁻¹
  have hu : 0 ≤ u := mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  have hv : 0 ≤ v := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hCombine := Case1RiskComponents.combine_product_and_rootn Cnp Cp u v hu hv
  have hMax : max (ENNReal.ofReal (Cnp*u)) (ENNReal.ofReal (Cp*v)) ≤
      Definitions.CsMinimaxRisk χ N hN ξ ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩
        (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) :=
    max_le (by simpa only [u,mul_assoc] using hRP) (by simpa only [v,div_eq_mul_inv] using hRR)
  change ENNReal.ofReal (Cfinal*(u+v)) ≤ _
  apply (ENNReal.ofReal_le_ofReal hCombine).trans
  rw [ENNReal.ofReal_max]
  exact hMax


end SourceActualCase1Rate

end Papers.GeneralFunctional.RieszExtensionTargetBackend
end VerifiedSourceCase1Own3Packet

section VerifiedSourceMainOwn16Packet


set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.RieszExtensionTargetBackend
/-! UNCOMPILED generic raw-anchor quadratic risk. Reuses the checked actualχ
quadratic construction, separates its parametric branch for the existing public
merge, and uses the existing arbitrary-reference owner step-error bridge. -/
section ActualRawAnchorQuadraticRisk
open Filter
open scoped NNReal Topology
open RawCommonVersionsProposal Case2RiskComponents Case2GapComponents
open Case1FeasibilityComponents Case1GapComponents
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
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- From [the actual raw anchor and density bounds](hyp:h_anchor,h_density),
[direction norms and modulation bounds](hyp:h_normG,h_normK,h_normModG,h_normModK),
[positive local nuisance and target controls](hyp:h_neighborhood,h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change,h_targetC2,h_hessian),
[nontrivial slicing, convex slices and nuisance slice dependence](hyp:h_nontrivial,h_convex,h_slice),
[the same actual target's integrable slice identity and dominated derivatives](hyp:h_representation,h_dominated),
[finite feasible directions, invariant versions and actual rectangles](hyp:h_directions,h_invariant,h_rectangle),
[nonzero mixed and parametric derivatives](hyp:h_mixed,h_parametric),
[the source selected-version owner](hyp:h_owner),
[the quantile, floor constant and modulation feasibility](hyp:h_quantile,h_floorConstant,h_modulation),
and [nonzero diagonal curvature](hyp:hpure),
[prove the original quadratic-radius minimax lower bound on the same fitted class
for every pair of vanishing nuisance-radius sequences](goal).
The supplied raw anchor may differ from the statistical selector; existing
owner transfers identify the same actual nuisance classes. No Riesz domain is imposed. -/
lemma anchor_case2_quadratic_risk_forχ
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat p0 q0)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat p0 q0 b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model p0 q0
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat p0 q0 normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat p0 q0
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat p0 q0 normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model p0 q0 normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model p0 q0 normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model p0 q0 normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) p0 q0 valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat p0 q0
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
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * (εγ N : ℝ) ^ 2) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  classical
  let d := normalizedRawDirection μ₁ μ₂ μW normG normK e₀
  let e := normalizedRawDirection μ₁ μ₂ μW normG normK e₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d
  have hI : I ≠ 0 := Case1RiskComponents.normalized_mixed_nonzero μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₀ hpure
  have hIpos : 0 < |I| := abs_pos.mpr hI
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hL₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  let a₀ := min 1 (min (r/4) (min (ct/4) (|I|/(2*(Lχ₃+1)))))
  let t₀ := min a₀ (b₀/4)
  have ha₀ : 0 < a₀ := lt_min (by norm_num) (lt_min (by linarith [h_neighborhood.1])
    (lt_min (by linarith [h_directions.1]) (div_pos hIpos (by positivity))))
  have ht₀ : 0 < t₀ := lt_min ha₀ (by linarith [h_density.2.2.1])
  have hta : t₀ ≤ a₀ := min_le_left _ _
  have ht1 : t₀ ≤ 1 := hta.trans (min_le_left _ _)
  have htb : t₀ ≤ b₀/4 := min_le_right _ _
  have hr4 : 4*t₀ ≤ r := by
    have hh : a₀ ≤ r/4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hct4 : 4*t₀ ≤ ct := by
    have hh : a₀ ≤ ct/4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hSmall : Lχ₃*t₀ ≤ |I|/2 := by
    have hh : a₀ ≤ |I|/(2*(Lχ₃+1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hh' := (le_div_iff₀ (by positivity : 0 < 2*(Lχ₃+1))).mp hh
    nlinarith
  have hd₀ := h_directions.2 e₀ (by simp)
  have hd₁ := h_directions.2 e₁ (by simp)
  have hd := normalized_finite μ₁ μ₂ μW normG normK h_normG h_normK e₀ hd₀.1
  have he := normalized_finite μ₁ μ₂ μW normG normK h_normG h_normK e₁ hd₁.1
  have hnd := normalized_raw_norm_le_one μ₁ μ₂ μW normG normK h_normG h_normK e₀
  have hne := normalized_raw_norm_le_one μ₁ μ₂ μW normG normK h_normG h_normK e₁
  have hnD := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK d hd hnd
  have hnE := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK e he hne
  have hc₀ : RawCentered μ₁ μ₂ μW e₀ := ⟨hd₀.2.density.1,hd₀.2.density.2.1⟩
  have hc₁ : RawCentered μ₁ μ₂ μW e₁ := ⟨hd₁.2.density.1,hd₁.2.density.2.1⟩
  have hcd : RawCentered μ₁ μ₂ μW d := raw_centered_scale μ₁ μ₂ μW e₀ _ hc₀
  have hce : RawCentered μ₁ μ₂ μW e := raw_centered_scale μ₁ μ₂ μW e₁ _ hc₁
  have hConstRect := normalized_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK e₀ e₁ (fun _ => 1) ct
    (h_rectangle (fun _ => 1) measurable_const (fun _ => by norm_num)).2
    (by simpa only [modulateRaw_one] using hcd) (by simpa only [modulateRaw_one] using hce)
  simp only [modulateRaw_one] at hConstRect
  have hp00 (u v : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity p0 u.1 v.1 0 0=p0 := by funext x; simp [Definitions.twoParameterDensity]
  have hq00 (u v : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity q0 u.2 v.2 0 0=q0 := by funext x; simp [Definitions.twoParameterDensity]
  have hDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK d e hd he hnD hnE
    r ct t₀ 0 0 ht₀ (by simpa using ht₀.le) (by simpa using ht₀.le) hr4 hct4 hConstRect
  rw [hp00,hq00] at hDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hDom
  obtain ⟨δ,hδ,hSeg⟩ := hDom.2.1.2
  have hDiag := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat p0 p0 q0 q0 d r δ hδ hSeg
  have hCurvOriginal := target_second_as_slice_integral_forχ μ₁ μ₂ μW M model p0 q0 normG normK r χ Φ
    h_representation h_dominated Phat Qhat p0 q0 d d hDom.1 hDom.2.1 hDom.2.1 hDiag
  have hvD := Case1RiskComponents.slice_first_integrable_of_dominated μ₁ μ₂ μW M model p0 q0 normG normK r Φ h_dominated
    Phat Qhat p0 q0 d d hDom.1 hDom.2.1 hDom.2.1 hDiag
  have hvE := Case1RiskComponents.slice_first_integrable_of_dominated μ₁ μ₂ μW M model p0 q0 normG normK r Φ h_dominated
    Phat Qhat p0 q0 d e hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2
  have hpInt := DensityPresentationComponents.represented_density_integrable ((μ₁.prod μ₂).prod μW) Phat p0 h_anchor.2.1
  have hqInt := DensityPresentationComponents.represented_density_integrable (μ₁.prod μ₂) Qhat q0 h_anchor.2.2.1
  let Cη := 8*(L₁+L₂+1)
  have hCη : 0 < Cη := by dsimp only [Cη]; positivity
  let Cnp := |I|/(8*Cη^2)
  have hCnp : 0 < Cnp := div_pos hIpos (by positivity)
  refine ⟨Cnp,hCnp,?_⟩
  intro εγ εα hVanish
  have hsmall : ∀ᶠ N in atTop, (εγ N : ℝ) < t₀*Cη := hVanish.1.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨Ns,hNs⟩ := eventually_atTop.1 hsmall
  refine ⟨Ns,?_⟩
  intro N hNN hN
  have hNsN : Ns ≤ N := hNN
  let t := (εγ N : ℝ)/Cη
  have ht : 0 ≤ t := div_nonneg (NNReal.coe_nonneg _) hCη.le
  have htt : t ≤ t₀ := (div_le_iff₀ hCη).mpr (hNs N hNsN).le
  have htct : |t| ≤ ct := by rw [abs_of_nonneg ht]; linarith
  have htOne : t ≤ 1 := htt.trans ht1
  have hCal : Cη*t=(εγ N : ℝ) := by dsimp only [t]; field_simp
  let k := ⌈Real.logb 2 (max (2*(N : ℝ)) (2*Real.exp 1*(N : ℝ)^2/((2*ξ-1)^2/4)))⌉₊
  let m := 2^k
  have hm : 0 < m := Nat.pow_pos (by norm_num)
  have hSize : m=(Definitions.TestingParameters N hN ξ h_quantile).2.1 := rfl
  obtain ⟨B,hPart⟩ := Case1RiskComponents.selected_partition_from_integrable_weights μ₁ μ₂ μW h_nontrivial p0 q0 Φ d e hpInt hqInt
    hd.2.1 he.2.1 hd.2.2.2.1 he.2.2.2.1 hvD hvE k
  have hB := hPart.2.1
  let bump := fun signs => Definitions.GeneralPairedBump m hm B hB signs
  let alternatives := fun signs =>
    (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw (bump signs) d).1) t,
     signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ (modulateRaw (bump signs) d).2) t)
  let classN := fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)
  have hPacket (signs : Fin m → Bool) :
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model (alternatives signs).1 (alternatives signs).2
        (Definitions.affineDensity p0 (modulateRaw (bump signs) d).1 t)
        (Definitions.affineDensity q0 (modulateRaw (bump signs) d).2 t) ∧
      alternatives signs ∈ classN ∧
      |I| *t^2/4 ≤ Real.sign I*(χ (alternatives signs).1 (alternatives signs).2-χ Phat Qhat) := by
    let ψ := bump signs
    let u := modulateRaw ψ d
    let v := modulateRaw ψ e
    have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable hm B hB signs
    have hbψ (z : Z₁) : |ψ z| ≤ 1 := by
      have hh : ψ z^2=1 := PairedBumpComponents.bump_square_one hm B hB signs z
      nlinarith [sq_abs (ψ z),abs_nonneg (ψ z)]
    have hu := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK d hd hnd ψ hmψ hbψ
    have hv := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK e he hne ψ hmψ hbψ
    have hc := case1_partition_centered μ₁ μ₂ μW p0 q0 Φ d e hm B hB hPart signs
    have hRect := normalized_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK e₀ e₁ ψ ct
      (h_rectangle ψ hmψ hbψ).2 hc.1 hc.2
    have hAt := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK u v hu.1 hv.1 hu.2.2 hv.2.2
      r ct t₀ 0 0 ht₀ (by simpa using ht₀.le) (by simpa using ht₀.le) hr4 hct4 hRect
    rw [hp00,hq00] at hAt
    simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hAt
    obtain ⟨_hBase,R,S,_hR,_hS,_hEndBase,hStep,_hOtherStep⟩ := two_coordinate_domains μ₁ μ₂ μW normG normK M model Phat Qhat p0 q0
      u v hu.1 hv.1 hu.2.2 hv.2.2 hu.2.1 hv.2.1 r ct t₀ t 0 ht₀ ht (by norm_num) htt ht₀.le hr4 hct4 hRect
    have hCand := ParametricPathComponents.regular_segment_actual_base μ₁ μ₂ μW M model Phat Qhat
      p0 p0 q0 q0 u r (2*t₀) t hStep.2.1 hStep.2.2.1
    have hPD : densityDistance ((μ₁.prod μ₂).prod μW) (Definitions.affineDensity p0 u.1 t) p0 ≤ ENNReal.ofReal t := by
      have hh := two_parameter_distance ((μ₁.prod μ₂).prod μW) p0 u.1 v.1 hu.1.1 hv.1.1 hu.2.2.1 hv.2.2.1 t 0
      have heq : Definitions.twoParameterDensity p0 u.1 v.1 t 0=Definitions.affineDensity p0 u.1 t := by
        funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
      rw [heq] at hh
      simpa only [abs_zero,add_zero,abs_of_nonneg ht] using hh
    have hTrain := measure_le_twice ((μ₁.prod μ₂).prod μW) Phat (alternatives signs).1 p0
      (Definitions.affineDensity p0 u.1 t) h_density.1 hCand.1.2.1 b₀ h_density.2.2.1
      (h_density.2.2.2.2.1.mono fun _ hx => hx.1)
      (hPD.trans (ENNReal.ofReal_le_ofReal (by linarith [h_density.2.2.1])))
    have hAlphaInv := AEInvariantComponents.normalized_alpha_invariant_ae μ₁ μ₂ μW normG normK
      p0 q0 valueα e₀ ψ
      (AEInvariantComponents.paired_bump_range_finite hm B hB signs)
      t ct hbψ htct (fun s hs => (h_invariant s hs).2)
    let n := rawDirectionNorm μ₁ μ₂ μW normG normK u
    have hn₀ : 0 ≤ n := ENNReal.toReal_nonneg
    have hn₁ : n ≤ 1 := hu.2.1
    have hnt : n*t ≤ t := by nlinarith
    have hn₂ : n^2 ≤ 1 := by nlinarith
    have ht₂ : t^2 ≤ t := by nlinarith
    have hnt₂ : t^2*n^2 ≤ t := by
      calc
        _ ≤ t^2*1 := mul_le_mul_of_nonneg_left hn₂ (sq_nonneg t)
        _ ≤ _ := by simpa only [mul_one] using ht₂
    have hBudget : 2*(L₁*n*|t|+L₂*t^2*n^2) ≤ (εγ N : ℝ) := by
      rw [abs_of_nonneg ht]
      have h₁ := mul_le_mul_of_nonneg_left hnt hL₁.le
      have h₂ := mul_le_mul_of_nonneg_left hnt₂ hL₂.le
      dsimp only [Cη] at hCal
      nlinarith
    have hFit := RawCommonVersionsProposal.GenericAnchorAlphaInvariantFittedMembershipAE μ₁ μ₂ μW M p q coupling Phat Qhat p0 q0 p0 q0 normG normK
      γClass αClass Γγ Γα valueγ valueα r ct L₁ L₂ (2*t₀) t hL₁.le hL₂.le u h_owner hAt.1 hStep
      h_nuisanceBounds h_remainder hTrain hAlphaInv (εγ N) (εα N) hBudget
    obtain ⟨δu,hδu,hSegu⟩ := hAt.2.1.2
    have hDiagu := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat p0 p0 q0 q0 u r δu hδu hSegu
    have hFirst : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u=0 := by
      rw [target_first_as_slice_integral_forχ μ₁ μ₂ μW M model p0 q0 normG normK r χ Φ
        h_representation h_dominated Phat Qhat p0 q0 u u hAt.1 hAt.2.1 hAt.2.1 hDiagu]
      have hh := hPart.2.2.2.2 d (by left; rfl)
      exact paired_slice_first_integral_zero μ₁ Φ p0 q0 d hm B hB signs hh.1 hh.2
    have hSecond : targetSecondRaw μ₁ μ₂ μW Phat Qhat χ u u=I := by
      rw [target_second_as_slice_integral_forχ μ₁ μ₂ μW M model p0 q0 normG normK r χ Φ
        h_representation h_dominated Phat Qhat p0 q0 u u hAt.1 hAt.2.1 hAt.2.1 hDiagu]
      change (∫ z, sliceTargetSecond Φ p0 q0 (modulateRaw ψ d) (modulateRaw ψ d) z ∂μ₁)=I
      simp_rw [slice_second_modulation]
      have hsq (z : Z₁) : ψ z^2=1 := PairedBumpComponents.bump_square_one hm B hB signs z
      simp_rw [hsq,one_mul]
      exact hCurvOriginal.symm
    have hSwap := presented_rectangle_swap μ₁ μ₂ μW M model Phat Qhat p0 q0 u v ct hRect
    have hGap := quadratic_gap_on_rectangle μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK v u
      hv.1 hu.1 hv.2.2 hu.2.2 hv.2.1 hu.2.1 r ct t₀ t ht₀ htt hr4 hct4 hSwap χ Lχ₂ Lχ₃ hL₃.le h_targetC2 h_hessian
      I hI ht hFirst hSecond hSmall
    exact ⟨hCand.1,hFit,hGap⟩
  let dg : (Z₁ × Z₂) × W → ℝ := fun x => t*d.1 x
  let dk : Z₁ × Z₂ → ℝ := fun x => t*d.2 x
  have hdg : Integrable dg ((μ₁.prod μ₂).prod μW) := hd.2.1.const_mul t
  have hdk : Integrable dk (μ₁.prod μ₂) := hd.2.2.2.1.const_mul t
  have hdgN : eLpNorm dg ⊤ ((μ₁.prod μ₂).prod μW) ≤ ENNReal.ofReal (b₀/2) := by
    have hh := two_parameter_distance ((μ₁.prod μ₂).prod μW) (fun _ => 0) d.1 e.1 hd.1 he.1 hnD.1 hnE.1 t 0
    have heq : (fun x => Definitions.twoParameterDensity (fun _ => 0) d.1 e.1 t 0 x-0)=dg := by funext x; simp [Definitions.twoParameterDensity,dg]
    change eLpNorm _ ⊤ _ ≤ _ at hh
    rw [heq] at hh
    apply hh.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ht,abs_zero,add_zero]
    linarith [h_density.2.2.1]
  have hdkN : eLpNorm dk ⊤ (μ₁.prod μ₂) ≤ ENNReal.ofReal (b₀/2) := by
    have hh := two_parameter_distance (μ₁.prod μ₂) (fun _ => 0) d.2 e.2 hd.2.2.1 he.2.2.1 hnD.2 hnE.2 t 0
    have heq : (fun x => Definitions.twoParameterDensity (fun _ => 0) d.2 e.2 t 0 x-0)=dk := by funext x; simp [Definitions.twoParameterDensity,dk]
    change eLpNorm _ ⊤ _ ≤ _ at hh
    rw [heq] at hh
    apply hh.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ht,abs_zero,add_zero]
    linarith [h_density.2.2.1]
  have hpB := (hPart.2.2.1 p0 (by left; rfl)).2
  have hqB := (hPart.2.2.2.1 q0 (by left; rfl)).2
  have hdgB (i : Fin m) : (∫ x in {x | x.1.1 ∈ B (i,true)}, dg x ∂(μ₁.prod μ₂).prod μW)=
      ∫ x in {x | x.1.1 ∈ B (i,false)}, dg x ∂(μ₁.prod μ₂).prod μW := by
    dsimp only [dg]
    rw [integral_const_mul,integral_const_mul]
    congr 1
    exact ((hPart.2.2.1 d.1 (by right; left; rfl)).2 (i,true)).trans ((hPart.2.2.1 d.1 (by right; left; rfl)).2 (i,false)).symm
  have hdkB (i : Fin m) : (∫ x in {x | x.1 ∈ B (i,true)}, dk x ∂μ₁.prod μ₂)=
      ∫ x in {x | x.1 ∈ B (i,false)}, dk x ∂μ₁.prod μ₂ := by
    dsimp only [dk]
    rw [integral_const_mul,integral_const_mul]
    congr 1
    exact ((hPart.2.2.2.1 d.2 (by right; left; rfl)).2 (i,true)).trans ((hPart.2.2.2.1 d.2 (by right; left; rfl)).2 (i,false)).symm
  have hPRep (signs : Fin m → Bool) : RepresentsDensity ((μ₁.prod μ₂).prod μW) (alternatives signs).1
      (fun x => p0 x+bump signs x.1.1*dg x) := by
    have heq : Definitions.affineDensity p0 (modulateRaw (bump signs) d).1 t=
        (fun x => p0 x+bump signs x.1.1*dg x) := by
      funext x; dsimp only [Definitions.affineDensity,modulateRaw,dg]; ring
    exact heq ▸ (hPacket signs).1.2.1
  have hQRep (signs : Fin m → Bool) : RepresentsDensity (μ₁.prod μ₂) (alternatives signs).2
      (fun x => q0 x+bump signs x.1*dk x) := by
    have heq : Definitions.affineDensity q0 (modulateRaw (bump signs) d).2 t=
        (fun x => q0 x+bump signs x.1*dk x) := by
      funext x; dsimp only [Definitions.affineDensity,modulateRaw,dk]; ring
    exact heq ▸ (hPacket signs).1.2.2.1
  have hsz := Case1HellingerComponents.testing_size_bounds N hN ξ h_quantile
  rw [← hSize] at hsz
  have hbound := Case1HellingerComponents.heterogeneous_paired_bound ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    Phat Qhat (fun signs => (alternatives signs).1) (fun signs => (alternatives signs).2)
    p0 dg q0 dk (fun x => x.1.1) Prod.fst B hB N hm hsz.2.1 hsz.1
    h_density.1 h_density.2.1 (measurable_fst.comp measurable_fst) measurable_fst hdg hdk hpB hqB hdgB hdkB hPRep hQRep
    b₀ h_density.2.2.1 (h_density.2.2.2.2.1.mono fun _ hx => hx.1) (h_density.2.2.2.2.2.mono fun _ hx => hx.1) hdgN hdkN
  let π : ProbabilityMeasure (Fin m → Bool) := ⟨(PMF.uniformOfFintype (Fin m → Bool)).toMeasure,by infer_instance⟩
  have hH : Causalean.Stat.Minimax.hellingerSqMeasure (jointSampleLaw Phat Qhat N)
      ((π : Measure (Fin m → Bool)).bind (fun signs => jointSampleLaw (alternatives signs).1 (alternatives signs).2 N)) ≤ (2*ξ-1)^2/4 := by
    have hδ : 0 ≤ (2*ξ-1)^2/4 := by positivity
    apply (ENNReal.ofReal_le_ofReal_iff hδ).mp
    exact hbound.trans (ENNReal.ofReal_le_ofReal hsz.2.2.2)
  have hSelectedAnchor := Case1FeasibilityComponents.feasibleModel_selected_admissible
    μ₁ μ₂ μW M p q coupling Phat Qhat h_anchor.1
  have hMeas := h_owner.selected_measurable Phat Qhat hSelectedAnchor
  have hAnchor : (Phat,Qhat) ∈ classN := by
    refine ⟨h_anchor.1,hMeas.1,hMeas.2,hMeas.1,hMeas.2,?_,?_⟩ <;> simp [l2Error]
  have hAlt : ∀ signs, alternatives signs ∈ classN := fun signs => (hPacket signs).2.1
  have hRiskSigned := Case1RiskComponents.cs_risk_ge_of_full_joint_mixture (fun P Q => Real.sign I*χ P Q) N hN ξ h_quantile
    classN Phat Qhat hAnchor alternatives hAlt π (|I| *t^2/8)
    (fun signs => by have hh := (hPacket signs).2.2; linarith) hH
  have hσ : |Real.sign I|=1 := by
    rcases lt_or_gt_of_ne hI with hneg|hpos
    · rw [Real.sign_of_neg hneg]; norm_num
    · rw [Real.sign_of_pos hpos]; norm_num
  have hRiskQuad := hRiskSigned.trans (cs_minimax_unit_mul_le χ N hN ξ
    ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩ classN (Real.sign I) hσ)
  have hScale : Cnp*(εγ N : ℝ)^2=|I| *t^2/8 := by
    dsimp only [Cnp,t]
    field_simp
  rw [← hScale] at hRiskQuad
  exact hRiskQuad

end ActualRawAnchorQuadraticRisk

/-! UNCOMPILED source-law quadratic case. Existing common-frame transport
and exact quadratic/parametric rate merge retained for explicit actualχ. -/
section SourceActualQuadraticRate
open Filter
open scoped NNReal Topology
open RawCommonVersionsProposal Case1RiskComponents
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
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- Under [the statistical anchor and bounded density](hyp:h_anchor,h_density),
[direction norms and modulation controls](hyp:h_normG,h_normK,h_normModG,h_normModK),
[the original local nuisance and target regularity](hyp:h_neighborhood,h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change,h_targetC2,h_hessian),
[nontrivial slicing, convex slices and nuisance slice dependence](hyp:h_nontrivial,h_convex,h_slice),
[the same target's integrable slice identity and dominated derivatives](hyp:h_representation,h_dominated),
[finite directions, law-class invariance and actual rectangles](hyp:h_directions,h_invariant,h_rectangle),
[the nonzero mixed and parametric derivatives](hyp:h_mixed,h_parametric),
[the selected-version owner](hyp:h_owner),
[the quantile, positive floor and modulation feasibility](hyp:h_quantile,h_floorConstant,h_modulation),
and [nonzero diagonal curvature](hyp:hpure),
[prove the original eventual squared-regression-radius plus parametric lower
rate on the same fitted class without an ordering restriction](goal).
Actual common raw presentations and their owner transfers are constructed;
no raw-Riesz membership or supplied rate conclusion is used. -/
lemma source_case2_no_order_rate_forχ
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
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : LawInvariantComponents.LawInvariantDirections μ₁ μ₂ μW Phat Qhat γClass αClass d₀ e₀ ct)
    (h_rectangle : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct)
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
        ENNReal.ofReal (C * ((εγ N : ℝ)^2 + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  classical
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
    γClass αClass Γγ Γα valueγ valueα h_owner h_invariant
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
  obtain ⟨Cnp,hCnp,hQuadratic⟩ := anchor_case2_quadratic_risk_forχ
    (χ := χ)
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK)
    (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (d₀ := C.e 0) (d₁ := C.e 1) (e₀ := C.e 2) (e₁ := C.e 3) (dc := dc)
    (r := r) (ct := c) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (b₀ := b₀) (b₁ := b₁) (cmin := cmin) (ξ := ξ) (p0 := C.p0) (q0 := C.q0)
    C.anchor_admissible h_normG h_normK h_normModG h_normModK hDensityNew hNeighborhoodNew
    hC2New hBoundsNew hTaylorNew hChangeNew hTargetNew hHessianNew h_nontrivial h_convex
    h_slice h_representation hDominatedNew hDirectionsNew hInvariantNew
    hRectangleNew hMixedNew h_parametric h_owner h_quantile h_floorConstant hModulationNew hPureNew
  obtain ⟨Cp,hCp,hParam⟩ := parametric_rootn_forχ
    (χ := χ)
    (h_anchor := h_anchor) (h_normG := h_normG) (h_normK := h_normK) (h_convex := h_convex)
    (h_density := ⟨b₀,b₁,h_density⟩) (h_neighborhood := h_neighborhood) (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds) (h_remainder := h_remainder) (h_change := h_change)
    (h_targetC2 := h_targetC2) (h_hessian := h_hessian) (h_parametric := ⟨dc,h_parametric⟩)
    (h_quantile := h_quantile) (h_floorConstant := h_floorConstant) (h_owner := h_owner)
  let Cfinal := min Cnp Cp/2
  have hCfinal : 0 < Cfinal := div_pos (lt_min hCnp hCp) (by norm_num)
  refine ⟨Cfinal,hCfinal,?_⟩
  intro εγ εα hReg
  obtain ⟨Nnp,hProductN⟩ := hQuadratic εγ εα ⟨hReg.2.1,hReg.2.2.1⟩
  obtain ⟨Np,hParamN⟩ := hParam εγ εα (Case1RiskComponents.example_floor_for_parametric cmin εγ εα hReg)
  refine ⟨max Nnp Np,?_⟩
  intro N hNN hN
  have hRP := hProductN N ((le_max_left _ _).trans hNN) hN
  have hRR := hParamN N ((le_max_right _ _).trans hNN) hN
  let u := (εγ N : ℝ)^2
  let v := (Real.sqrt (N : ℝ))⁻¹
  have hu : 0 ≤ u := sq_nonneg _
  have hv : 0 ≤ v := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hCombine := Case1RiskComponents.combine_product_and_rootn Cnp Cp u v hu hv
  have hMax : max (ENNReal.ofReal (Cnp*u)) (ENNReal.ofReal (Cp*v)) ≤
      Definitions.CsMinimaxRisk χ N hN ξ ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩
        (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) :=
    max_le (by simpa only [u,mul_assoc] using hRP) (by simpa only [v,div_eq_mul_inv] using hRR)
  change ENNReal.ofReal (Cfinal*(u+v)) ≤ _
  apply (ENNReal.ofReal_le_ofReal hCombine).trans
  rw [ENNReal.ofReal_max]
  exact hMax


end SourceActualQuadraticRate

/-! UNCOMPILED actualχ GeneralMain assembly. The old direction-radius
alignment, clipped case partition, candidate-class inclusions and rate merge are
retained. The two case rates are the new source-derived actualχ proofs. -/
section SourceActualGeneralMain
open Filter ProbabilityTheory
open scoped NNReal Topology
open RawCommonVersionsProposal Case1RiskComponents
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
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)

variable (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Kernel (Z₁ × Z₂) W)

set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- From [the admissible anchor and bounded density](hyp:h_anchor,h_density),
[direction norms and modulation controls](hyp:h_normG,h_normK,h_normModG,h_normModK),
[nontrivial slicing, convex slices and nuisance slice dependence](hyp:h_nontrivial,h_convex,h_slice),
[the same actual target's slice identity and dominated derivatives](hyp:h_representation,h_dominated),
[the original nuisance and target regularity](hyp:h_neighborhood,h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change,h_targetC2,h_hessian),
[the complete source direction witnesses](hyp:h_directions),
[the selected-version owner](hyp:h_owner), [the quantile and positive floor](hyp:h_quantile,h_floorConstant),
[the weak Riesz family and on-domain integrability](hyp:hWeak,hMom), and
[the actual target's available-class VALUE definition](hyp:hValues),
[prove the original whole GeneralMain lower rate with product, squared-regression
and parametric terms, on the same fitted candidate class and radius regimes](goal).
Both case lower rates are constructed from their actual hard laws; no case rate,
axis affinity, raw off-domain moment equality or global population nuisance is assumed. -/
theorem source_general_main_forχ
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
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
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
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
    (h_directions : SourceMainDirectionsWithLaw μ₁ μ₂ μW model Phat Qhat p q
      normG normK χ γClass αClass true true)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (hWeak : RieszExtensionCalculusRepair.WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ domain, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ domain hWeak hMom χ)
    : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  classical
  obtain ⟨b₀,b₁,hD⟩ := h_density
  obtain ⟨d₀,d₁,e₀,e₁,dc,c,hcc,hDir,hInv,hRect,hMixed,hParam,hMod,hPure⟩ :=
    sourceMainDirections_bounded_radius μ₁ μ₂ μW model Phat Qhat p q normG normK χ
      γClass αClass true true h_directions ct h_neighborhood.2.1
  have hNeighborhood : Assumptions.RegularityNeighborhood r c L₁ L₂ Lχ₂ Lχ₃ :=
    ⟨h_neighborhood.1,hDir.1,h_neighborhood.2.2⟩
  have hTaylor := MainRateComponents.nuisance_taylor_shrink_ct μ₁ μ₂ μW M model (p Phat) (q Qhat)
    normG normK r c ct Phat valueγ valueα L₂ hcc h_remainder
  have hChange := MainRateComponents.first_change_shrink_ct μ₁ μ₂ μW M model (p Phat) (q Qhat)
    normG normK r c ct Phat valueγ valueα L₁ hcc h_change
  have hHessian := MainRateComponents.target_hessian_shrink_ct μ₁ μ₂ μW M model (p Phat) (q Qhat)
    normG normK r c ct χ Lχ₂ Lχ₃ hcc h_hessian
  obtain ⟨C₁,hC₁,hRate₁⟩ := source_case1_rate_forχ
    (χ := χ) (κ := κ)
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (d₀ := d₀) (d₁ := d₁) (e₀ := e₀) (e₁ := e₁) (dc := dc)
    (r := r) (ct := c) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (b₀ := b₀) (b₁ := b₁) (cmin := cmin) (ξ := ξ)
    h_anchor h_normG h_normK h_normModG h_normModK hD hNeighborhood h_nuisanceC2
    h_nuisanceBounds hTaylor hChange h_targetC2 hHessian h_nontrivial h_convex h_slice
    h_representation h_dominated hDir hInv hRect hMixed hParam
    h_owner h_quantile h_floorConstant (hMod rfl) hWeak hMom hValues
  obtain ⟨C₂,hC₂,hRate₂⟩ := source_case2_no_order_rate_forχ
    (χ := χ)
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK)
    (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (d₀ := d₀) (d₁ := d₁) (e₀ := e₀) (e₁ := e₁) (dc := dc)
    (r := r) (ct := c) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (b₀ := b₀) (b₁ := b₁) (cmin := cmin) (ξ := ξ)
    h_anchor h_normG h_normK h_normModG h_normModK hD hNeighborhood h_nuisanceC2
    h_nuisanceBounds hTaylor hChange h_targetC2 hHessian h_nontrivial h_convex h_slice
    h_representation h_dominated hDir hInv hRect hMixed hParam
    h_owner h_quantile h_floorConstant (hMod rfl) (hPure rfl)
  let C := min C₁ C₂/4
  have hC : 0 < C := div_pos (lt_min hC₁ hC₂) (by norm_num)
  refine ⟨c,hDir.1,C,hC,?_⟩
  intro εγ εα hV hF
  obtain ⟨hReg₁,hOrder₁⟩ := MainRateComponents.clipped_case1_regime cmin εγ εα hV hF
  have hReg : Assumptions.ExampleRadiusRegime cmin εγ εα := by
    obtain ⟨hcmin,N₀,hFloor⟩ := hF
    exact ⟨hcmin,hV.1,hV.2,N₀,fun N hNN _hN => hFloor N hNN⟩
  obtain ⟨N₁,hN₁⟩ := hRate₁ (fun N => min (εγ N) (εα N)) εα hReg₁ hOrder₁
  obtain ⟨N₂,hN₂⟩ := hRate₂ εγ εα hReg
  refine ⟨max N₁ N₂,?_⟩
  intro N hNN hN
  let classN := fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)
  have hSub := MainRateComponents.fitted_class_mono model γ α (γ Phat) (α Phat Qhat)
    (min (εγ N) (εα N)) (εα N) (εγ N) (εα N) (min_le_left _ _) le_rfl
  have hRisk₁ := (hN₁ N ((le_max_left _ _).trans hNN) hN).trans
    (MainRateComponents.cs_minimax_mono_class χ N hN ξ
      ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩ _ classN hSub)
  have hRisk₂ := hN₂ N ((le_max_right _ _).trans hNN) hN
  let w := (Real.sqrt (N : ℝ))⁻¹
  have hw : 0 ≤ w := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hMerge := MainRateComponents.merge_clipped_rates C₁ C₂ (εγ N : ℝ) (εα N : ℝ) w
    hC₁.le hC₂.le (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) hw
  have hMax : max (ENNReal.ofReal (C₁*(min (εγ N : ℝ) (εα N : ℝ)*(εα N : ℝ)+w)))
      (ENNReal.ofReal (C₂*((εγ N : ℝ)^2+w))) ≤
      Definitions.CsMinimaxRisk χ N hN ξ ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩ classN :=
    max_le (by simpa only [NNReal.coe_min,w] using hRisk₁) (by simpa only [w] using hRisk₂)
  change ENNReal.ofReal (C*((εγ N : ℝ)*(εα N : ℝ)+(εγ N : ℝ)^2+w)) ≤ _
  apply (ENNReal.ofReal_le_ofReal hMerge).trans
  rw [ENNReal.ofReal_max]
  exact hMax


end SourceActualGeneralMain

/-! UNCOMPILED source alpha-axis realization through the PRINTED weighted
intercept expectation. Old raw-domain and unweighted-score-L1 proofs stay intact.
Actual local classes and the sameχ value link supply the extension interpretation. -/
section SourceAlphaAxis
open Filter ProbabilityTheory
open scoped NNReal Topology
open RieszExtensionCalculusRepair RawCommonVersionsProposal
open Case1FeasibilityComponents Case1GapComponents Case1RiskComponents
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
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)

variable (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Kernel (Z₁ × Z₂) W)

set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- From [the admitted anchor and density bounds](hyp:hAnchor,hDensity),
[direction norm and modulation laws](hyp:hG,hK,hModG,hModK),
[finite source directions and actual centered rectangles](hyp:hDirections,hRectangle),
[the invariant nuisance versions and nonzero mixed curvatures](hyp:hInvariant,hMixed),
[the selected-version owner](hyp:hOwner),
[weak Riesz data, on-domain moments and the same target VALUE definition](hyp:hWeak,hMom,hValues),
[the affine score and actual finite zero kernel moments](hyp:hAffine,hKernelMoment),
[integrability of weighted score intercepts at supplied actual population classes](hyp:hWeighted), and
[the balanced positive paired partition](hyp:m,hm,B,hB,hPart),
[derive full-cap target affinity along every actual auxiliary-invariant signed axis](goal).
Only the weighted intercept is globally integrable; no true/comparison-score L1,
raw moment-domain membership, target affinity or rate is assumed. -/
lemma source_alpha_axis_affine_for_partitions
    (hAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat p0 q0)
    (hDensity : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
      Phat Qhat p0 q0 b₀ b₁)
    (hG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (hModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) →
      ∀ g : (Z₁ × Z₂) × W → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) →
        normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1 * g o)) ≤
          ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (hModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) →
      ∀ k : Z₁ × Z₂ → ℝ, Integrable k (μ₁.prod μ₂) →
        normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
          ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (hDirections : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q
      normG normK d₀ d₁ e₀ e₁ ct)
    (hRectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat p0 q0
      d₀ d₁ e₀ e₁ ct)
    (hInvariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) p0 q0
      valueγ valueα d₀ e₀ ct)
    (hMixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (hOwner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (hWeak : WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ domain, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ domain hWeak hMom χ)
    (hAffine : Assumptions.MixedBiasAffineScore ρ)
    (hKernelMoment : ∀ PQ ∈ model,
      ConditionalFamilySourceDraft.KernelScoreMoment PQ.1 (κ PQ.1) ρ (γ PQ.1))
    (hWeighted : ∀ PQ ∈ model,
      MemLp (γ PQ.1) 2 (trainingMarginal PQ.1 : Measure _) →
      Integrable (fun o => ρ o 0 * α PQ.1 PQ.2 o.1) (PQ.1 : Measure _))
    (m : ℕ) (hm : 0 < m) (B : Fin m × Bool → Set Z₁)
    (hB : Definitions.IsPairedPartition B)
    (hPart : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW p0 q0 Φ dd.1 dd.2 B) :
    ∀ signs : Fin m → Bool,
      let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      let ψ := Definitions.GeneralPairedBump m hm B hB signs
      let u := modulateRaw ψ dd.1
      ∃ A B : ℝ, ∀ t : ℝ, |t| ≤ ct →
        χ (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) t)
          (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) t) = A * t + B := by
  intro signs
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
  let ψ := Definitions.GeneralPairedBump m hm B hB signs
  let u₀ := modulateRaw ψ dd.1
  let u₁ := modulateRaw ψ dd.2
  have hct : 0 < ct := hDirections.1
  have hI : 0 < targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2 :=
    oriented_mixed_positive μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁ hMixed.2
  have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable hm B hB signs
  have hbψ (z : Z₁) : |ψ z| ≤ 1 := by
    have hh := PairedBumpComponents.bump_square_one hm B hB signs z
    change ψ z ^ 2 = 1 at hh
    nlinarith [sq_abs (ψ z),abs_nonneg (ψ z)]
  have hfd₀ := (hDirections.2 e₀ (by simp)).1
  have hfd₁ := (hDirections.2 e₁ (by simp)).1
  have hdd := oriented_finite_and_norm μ₁ μ₂ μW normG normK hG hK Phat Qhat χ e₀ e₁ hfd₀ hfd₁
  have hu₀ := modulated_unit_direction μ₁ μ₂ μW normG normK hG hK hModG hModK
    dd.1 hdd.1 hdd.2.2.1 ψ hmψ hbψ
  have hu₁ := modulated_unit_direction μ₁ μ₂ μW normG normK hG hK hModG hModK
    dd.2 hdd.2.1 hdd.2.2.2 ψ hmψ hbψ
  have hCenters := case1_partition_centered μ₁ μ₂ μW p0 q0 Φ dd.1 dd.2 hm B hB hPart signs
  have hRect : PresentedRectangle μ₁ μ₂ μW M model Phat Qhat p0 q0 u₀ u₁ ct ct :=
    oriented_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK χ e₀ e₁ ψ ct
      ((hRectangle ψ hmψ hbψ).2) hCenters hI
  let R := localRieszLawRectangle_of_presented_finite μ₁ μ₂ μW M model Phat Qhat p0 q0
    hAnchor normG normK hG hK u₀ u₁ hu₀.1 hu₁.1 b₀ hDensity.2.2.1
      (hDensity.2.2.2.2.1.mono fun _ hx => hx.1) ct ct hct hct hRect
  obtain ⟨c₀,hc₀,hBound₀⟩ := TargetDifferentialComponents.anchor_marginal_reference_domination
    (μ₁.prod μ₂) μW Phat Qhat p0 q0 hAnchor.2.1 hAnchor.2.2.1 b₀ b₁ hDensity.2.2.1
    (hDensity.2.2.2.2.1.mono fun _ hx => hx.1)
    (hDensity.2.2.2.2.1.mono fun _ hx => hx.2)
  have hVersions (s t : ℝ) (hs : |s| ≤ R.a) (ht : |t| ≤ R.b) :
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (γClass (R.Ppath s t)) (γ (R.Ppath s t)) := by
    have hSelected := feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling
      (R.Ppath s t) (R.Qpath s t) (R.in_model s t hs ht)
    exact (hOwner.raw _ _ _ _ hSelected).1
  have hTarget := local_identification_of_available_extension_values (μ₁.prod μ₂) model κ γ γClass
    α νm νρ m₁ ρ domain hWeak hMom χ hValues Phat Qhat R c₀ hc₀ hBound₀ hVersions
  have hAd (t : ℝ) (ht : |t| ≤ ct) :
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model (R.Ppath t 0) (R.Qpath t 0)
        (Definitions.affineDensity p0 u₀.1 t) (Definitions.affineDensity q0 u₀.2 t) := by
    have h := rectangle_actual_admissible μ₁ μ₂ μW M model Phat Qhat p0 q0 u₀ u₁
      ct ct t 0 hRect ht (by simpa only [R,localRieszLawRectangle_of_presented_finite,abs_zero] using hct.le)
    have hp : Definitions.twoParameterDensity p0 u₀.1 u₁.1 t 0 =
        Definitions.affineDensity p0 u₀.1 t := by
      funext o
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    have hq : Definitions.twoParameterDensity q0 u₀.2 u₁.2 t 0 =
        Definitions.affineDensity q0 u₀.2 t := by
      funext z
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    simpa only [hp,hq,R,localRieszLawRectangle_of_presented_finite] using h
  have hAlpha (t : ℝ) (ht : |t| ≤ ct) :
      α (R.Ppath t 0) (R.Qpath t 0) =ᵐ[(trainingMarginal (R.Ppath t 0) : Measure _)]
        α Phat Qhat := by
    have hOwn := actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα
      valueγ valueα hOwner (R.Ppath t 0) (R.Qpath t 0)
      (Definitions.affineDensity p0 u₀.1 t) (Definitions.affineDensity q0 u₀.2 t) (hAd t ht)
    have hOrigin := actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα
      valueγ valueα hOwner Phat Qhat p0 q0 hAnchor
    have hRaw := AEInvariantComponents.normalized_alpha_invariant_ae μ₁ μ₂ μW normG normK
      p0 q0 valueα e₀ ψ (AEInvariantComponents.paired_bump_range_finite hm B hB signs)
      t ct hbψ ht (fun s hs => (hInvariant s hs).2)
    have hRef : α (R.Ppath t 0) (R.Qpath t 0) =ᵐ[μ₁.prod μ₂] α Phat Qhat :=
      hOwn.2.2.2.2.2.symm.trans (hRaw.trans hOrigin.2.2.2.2.2)
    have hMarginal := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW
      (R.Ppath t 0) (Definitions.affineDensity p0 u₀.1 t) (hAd t ht).2.1
    have hAC : (trainingMarginal (R.Ppath t 0) : Measure _) ≪ μ₁.prod μ₂ := by
      rw [← hMarginal.2.2]
      exact withDensity_absolutelyContinuous _ _
    exact hRef.filter_mono hAC.ae_le
  have hTargetWeighted (t : ℝ) (ht : |t| ≤ ct) :
      χ (R.Ppath t 0) (R.Qpath t 0) =
        ∫ o, ρ o 0 * α (R.Ppath t 0) (R.Qpath t 0) o.1 ∂(R.Ppath t 0 : Measure _) := by
    have hZero : |(0 : ℝ)| ≤ R.b := by simpa only [R,localRieszLawRectangle_of_presented_finite,abs_zero] using hct.le
    have hMember := R.in_model t 0 ht hZero
    have hWeakAt := hWeak _ hMember
    let core := hWeakAt.1
    obtain ⟨_hν,L,hPair,hAgree⟩ := core.representation
    have hExtension := TargetDifferentialComponents.extends_domain_of_witnesses
      (R.Ppath t 0) domain (fun f => ∫ z, m₁ z f ∂(R.Qpath t 0 : Measure _)) L hAgree
    have hIdentification := hTarget t 0 ht hZero
    obtain ⟨_hMeas,hPopulation,hClass⟩ := hIdentification.1
    have hValue := hIdentification.2 L hExtension
    rw [← hClass] at hValue
    have hCoefficient : ∀ᵐ z ∂(trainingMarginal (R.Ppath t 0) : Measure _),
        α (R.Ppath t 0) (R.Qpath t 0) z * νρ (R.Ppath t 0) z =
          -νm (R.Ppath t 0) (R.Qpath t 0) z := by
      filter_upwards [core.auxiliary_quotient,core.derivative_nonzero] with z ha hn
      rw [ha]
      field_simp
    have hDerivative : ConditionalFamilySourceDraft.SharedKernelDerivativeDomain
        (R.Ppath t 0) (κ (R.Ppath t 0)) ρ (γ (R.Ppath t 0)) (νρ (R.Ppath t 0)) :=
      by
      refine ⟨⟨hWeakAt.2.1,hWeakAt.2.2.1⟩,?_⟩
      filter_upwards [hWeakAt.2.2.2,core.derivative_nonzero] with z hz hn
      exact ⟨hz.1,hz.2,hn⟩
    exact hValue.trans (population_affine_target_eq_weighted_intercept (R.Ppath t 0)
      (κ (R.Ppath t 0)) (γ (R.Ppath t 0)) (α (R.Ppath t 0) (R.Qpath t 0))
      (νm (R.Ppath t 0) (R.Qpath t 0)) (νρ (R.Ppath t 0)) hPopulation L hPair hCoefficient
      ρ (hKernelMoment _ hMember) hDerivative hAffine (hWeighted _ hMember hPopulation))
  have hPathDensity (t : ℝ) (ht : |t| ≤ ct) : RepresentsDensity ((μ₁.prod μ₂).prod μW)
      (R.Ppath t 0) (Definitions.affineDensity p0 u₀.1 t) := (hAd t ht).2.1
  obtain ⟨b,hAff⟩ := target_affine_of_weighted_alpha_invariant ((μ₁.prod μ₂).prod μW)
    (fun t => R.Ppath t 0) p0 u₀.1 ct hct hPathDensity (fun o => ρ o 0)
    (fun t => α (R.Ppath t 0) (R.Qpath t 0)) (α Phat Qhat) hAlpha
    (fun t => χ (R.Ppath t 0) (R.Qpath t 0)) hTargetWeighted
    (fun t ht => by
      have hAt := (hTarget t 0 ht (by simpa only [R,localRieszLawRectangle_of_presented_finite,abs_zero] using hct.le)).1
      obtain ⟨_hMeas,hPopulation,_hClass⟩ := hAt
      exact hWeighted _ (R.in_model t 0 ht (by simpa only [R,localRieszLawRectangle_of_presented_finite,abs_zero] using hct.le)) hPopulation)
  refine ⟨b,χ (R.Ppath 0 0) (R.Qpath 0 0),?_⟩
  intro t ht
  have h := hAff t ht
  change χ (signedTwoParameterLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u₀.1)
      (((μ₁.prod μ₂).prod μW).withDensityᵥ u₁.1) t 0)
    (signedTwoParameterLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u₀.2)
      ((μ₁.prod μ₂).withDensityᵥ u₁.2) t 0) =
        χ (R.Ppath 0 0) (R.Qpath 0 0) + t * b at h
  simpa only [signedTwoParameterLaw,signedPathLaw_time_zero,mul_comm,add_comm] using h

end SourceAlphaAxis

/-! UNCOMPILED actualχ auxiliary-invariant geometry/Hellinger ports.
Old proof bodies retained; only unused strong raw-Riesz inputs are omitted
from these new signatures. Source model, classes, scales and regimes are unchanged. -/
section ExplicitTargetAffineCase2Geometry
open Filter
open scoped NNReal Topology
open RawCommonVersionsProposal Case1FeasibilityComponents Case1GapComponents
open Case1RiskComponents Case1HellingerComponents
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
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- Given [the admitted anchor and density bounds](hyp:h_anchor,h_density),
[direction norms and modulation controls](hyp:h_normG,h_normK,h_normModG,h_normModK),
[positive local radii and nuisance Taylor controls](hyp:h_neighborhood,h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change),
[target derivative and Hessian controls](hyp:h_targetC2,h_hessian),
[nontrivial slicing, convex slices and nuisance slice dependence](hyp:h_nontrivial,h_convex,h_slice),
[dominated slice derivatives](hyp:h_dominated),
[finite source directions, invariant versions and actual rectangles](hyp:h_directions,h_invariant,h_rectangle),
[nonzero mixed and parametric derivatives](hyp:h_mixed,h_parametric),
[the selected-version owner](hyp:h_owner), [the testing quantile and positive floor](hyp:h_quantile,h_floorConstant),
[modulation feasibility](hyp:h_modulation), [a positive cap in the source budgets](hyp:a₀,ha₀,hcap),
[vanishing tolerances with auxiliary radius no larger than regression radius](hyp:εγ,εα,hvanish,horder),
[positive paired measurable partitions and their balances](hyp:m,hm,B,hB,hpartition),
and [the curvature-dependent cap](hyp:hbalance),
[prove eventual fitted-class membership and the original density-distance budget
for the unchanged auxiliary-invariant Case2 alternatives](goal).
The geometry proof uses no raw-Riesz membership or target-integral identity. -/
lemma anchor_case2_affine_feasible_forχ
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p0) (q0))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p0) (q0) b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p0) (q0)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p0) (q0) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p0) (q0)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p0) (q0) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p0) (q0) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p0) (q0) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p0) (q0) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) (p0) (q0) valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p0) (q0)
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
    (horder : Assumptions.Case1RadiusOrder εα εγ)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p0) (q0) Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ signs : Fin (m N) → Bool,
      let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
      let ab := Definitions.Case1Scales (εα N) (εγ N) L₁ L₂ Lχ₂ I a₀
      let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2
      PQ ∈ fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N) ∧
        densityDistance ((μ₁.prod μ₂).prod μW)
          (Definitions.Case1Alternatives (p0) (q0) dd.1 dd.2 ψ ab.1 ab.2).1
          (p0) ≤ ENNReal.ofReal (r / 2) ∧
        densityDistance (μ₁.prod μ₂)
          (Definitions.Case1Alternatives (p0) (q0) dd.1 dd.2 ψ ab.1 ab.2).2
          (q0) ≤ ENNReal.ofReal (r / 2) := by
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hLχ₂ : 0 < Lχ₂ := h_neighborhood.2.2.2.2.1
  have hLχ₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  have hcaps : a₀ ≤ 1 ∧ a₀ ≤ r/4 ∧ a₀ ≤ b₀/4 ∧ a₀ ≤ ct/4 := by simpa only [le_min_iff] using hcap
  have hr4 : 4*a₀ ≤ r := by linarith [hcaps.2.1]
  have hct4 : 4*a₀ ≤ ct := by linarith [hcaps.2.2.2]
  have hfd₀ := (h_directions.2 e₀ (by simp)).1
  have hfd₁ := (h_directions.2 e₁ (by simp)).1
  have hdd := oriented_finite_and_norm μ₁ μ₂ μW normG normK h_normG h_normK Phat Qhat χ e₀ e₁ hfd₀ hfd₁
  refine ⟨0,?_⟩
  intro N _hN signs
  let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
  let ab := Definitions.Case1Scales (εα N) (εγ N) L₁ L₂ Lχ₂ I a₀
  let a := ab.1
  let b := ab.2
  let u₀ := modulateRaw ψ dd.1
  let u₁ := modulateRaw ψ dd.2
  let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ a b
  have hRect := case1_selected_rectangle μ₁ μ₂ μW M model Phat Qhat (p0) (q0) normG normK χ e₀ e₁ ct Lχ₃ a₀
    hLχ₃ ha₀ hbalance (fun ψ hm hb => (h_rectangle ψ hm hb).2) Φ (hm N) (B N) (hB N) (hpartition N) signs
  have hSc := scale_bounds (εα N) (εγ N) L₁ L₂ Lχ₂ I a₀ hL₁ hL₂ hLχ₂ hRect.1 ha₀
  have ha : 0 ≤ a := hSc.1
  have hb : 0 ≤ b := hSc.2.1
  have hba : b ≤ a := hSc.2.2.1
  have haa : a ≤ a₀ := hSc.2.2.2.1
  have hbb : b ≤ a₀ := hba.trans haa
  have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable (hm N) (B N) (hB N) signs
  have hbψ (x : Z₁) : |ψ x| ≤ 1 := by
    have hh := PairedBumpComponents.bump_square_one (hm N) (B N) (hB N) signs x
    change ψ x^2=1 at hh
    nlinarith [sq_abs (ψ x),abs_nonneg (ψ x)]
  have hu₀ := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK
    dd.1 hdd.1 hdd.2.2.1 ψ hmψ hbψ
  have hu₁ := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK
    dd.2 hdd.2.1 hdd.2.2.2 ψ hmψ hbψ
  obtain ⟨hBaseA,R,S,_hR,_hS,hBaseM,hDom₀,hDom₁⟩ := two_coordinate_domains μ₁ μ₂ μW normG normK M model Phat Qhat
    (p0) (q0) u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2 hu₀.2.1 hu₁.2.1 r ct a₀ a b ha₀ ha hb haa hbb hr4 hct4 hRect.2
  have hs : |a| ≤ ct := by rw [abs_of_nonneg ha]; linarith
  have ht : |b| ≤ ct := by rw [abs_of_nonneg hb]; linarith
  let pM := Definitions.affineDensity (p0) u₀.1 a
  let qM := Definitions.affineDensity (q0) u₀.2 a
  let pF := Definitions.twoParameterDensity (p0) u₀.1 u₁.1 a b
  let qF := Definitions.twoParameterDensity (q0) u₀.2 u₁.2 a b
  have hFinalAd : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model PQ.1 PQ.2 pF qF :=
    rawAlternativeLaws_admissible μ₁ μ₂ μW M model Phat Qhat (p0) (q0) dd.1 dd.2 ψ ct hRect.2 a b hs ht
  have hOwnA := actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
    Phat Qhat (p0) (q0) h_anchor
  have hOwnM := actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner R S pM qM hBaseM.1
  have hOwnF := actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner PQ.1 PQ.2 pF qF hFinalAd
  let gA := rawGamma valueγ (p0) (q0)
  let gM := rawGamma valueγ pM qM
  let gF := rawGamma valueγ pF qF
  let aA := rawAlpha valueα (p0) (q0)
  let aM := rawAlpha valueα pM qM
  let aF := rawAlpha valueα pF qF
  have hgA : AEStronglyMeasurable gA (μ₁.prod μ₂) := hOwnA.2.2.1
  have haA : AEStronglyMeasurable aA (μ₁.prod μ₂) := hOwnA.2.2.2.1
  have hRepMarg := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW Phat (p0) h_anchor.2.1
  have hACa : (trainingMarginal Phat : Measure _) ≪ μ₁.prod μ₂ := by
    rw [← hRepMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hgM : AEStronglyMeasurable gM (trainingMarginal Phat : Measure _) := (hOwnM.2.2.1).mono_ac hACa
  have haM : AEStronglyMeasurable aM (trainingMarginal Phat : Measure _) := (hOwnM.2.2.2.1).mono_ac hACa
  have hgF : AEStronglyMeasurable gF (trainingMarginal Phat : Measure _) := (hOwnF.2.2.1).mono_ac hACa
  have haF : AEStronglyMeasurable aF (trainingMarginal Phat : Measure _) := (hOwnF.2.2.2.1).mono_ac hACa
  let Dg₀ := l2First (μ₁.prod μ₂) (rawGamma valueγ) (p0) (q0) u₀
  let Da₀ := l2First (μ₁.prod μ₂) (rawAlpha valueα) (p0) (q0) u₀
  let Dg₁ := l2First (μ₁.prod μ₂) (rawGamma valueγ) pM qM u₁
  let Da₁ := l2First (μ₁.prod μ₂) (rawAlpha valueα) pM qM u₁
  have hDg₀ : AEStronglyMeasurable Dg₀ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p0) (q0) u₀)).aestronglyMeasurable
  have hDa₀ : AEStronglyMeasurable Da₀ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawAlpha valueα) (p0) (q0) u₀)).aestronglyMeasurable
  have hDg₁ : AEStronglyMeasurable Dg₁ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) pM qM u₁)).aestronglyMeasurable
  have hDa₁ : AEStronglyMeasurable Da₁ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawAlpha valueα) pM qM u₁)).aestronglyMeasurable
  have hBound₀ := (h_nuisanceBounds Phat Qhat (p0) (q0) hBaseA).1 u₀ hDom₀.1
  have hBound₁ := (h_nuisanceBounds R S pM qM hBaseM).1 u₁ hDom₁.1
  have hRem₀ := h_remainder Phat Qhat (p0) (q0) hBaseA u₀ (2*a₀) a hDom₀
  have hRem₁ := h_remainder R S pM qM hBaseM u₁ (2*a₀) b hDom₁
  have hpF : Definitions.affineDensity pM u₁.1 b = pF := by funext x; rfl
  have hqF : Definitions.affineDensity qM u₁.2 b = qF := by funext x; rfl
  rw [hpF,hqF] at hRem₁
  have hStep₀ := paired_unit_step_error (trainingMarginal Phat) gA gM aA aM Dg₀ Da₀
    (hgA.mono_ac hACa) hgM (haA.mono_ac hACa) haM hDg₀ hDa₀
    a L₁ L₂ (rawDirectionNorm μ₁ μ₂ μW normG normK u₀) hL₁.le hL₂.le ⟨ENNReal.toReal_nonneg,hu₀.2.1⟩ hBound₀ hRem₀
  have hStep₁ := paired_unit_step_error (trainingMarginal Phat) gM gF aM aF Dg₁ Da₁
    hgM hgF haM haF hDg₁ hDa₁
    b L₁ L₂ (rawDirectionNorm μ₁ μ₂ μW normG normK u₁) hL₁.le hL₂.le ⟨ENNReal.toReal_nonneg,hu₁.2.1⟩ hBound₁ hRem₁
  have haInv : aM =ᵐ[μ₁.prod μ₂] aA :=
    AEInvariantComponents.normalized_alpha_invariant_ae μ₁ μ₂ μW normG normK
      (p0) (q0) valueα e₀ ψ
      (AEInvariantComponents.paired_bump_range_finite (hm N) (B N) (hB N) signs)
      a ct hbψ hs (fun t ht => (h_invariant t ht).2)
  have haInvActual : aM =ᵐ[(trainingMarginal Phat : Measure _)] aA := hACa.ae_le haInv
  let Cg := L₁*(a+b)+L₂*(a+b)^2
  let Ca := L₁*b+L₂*b^2
  have hGamma : eLpNorm (fun z => gF z-gA z) 2 (trainingMarginal Phat : Measure _) ≤ ENNReal.ofReal Cg := by
    have h0 : eLpNorm (fun z => gM z-gA z) 2 (trainingMarginal Phat : Measure _) ≤ ENNReal.ofReal (L₁*a+L₂*a^2) := by
      simpa only [abs_of_nonneg ha] using hStep₀.1
    have h1 : eLpNorm (fun z => gF z-gM z) 2 (trainingMarginal Phat : Measure _) ≤ ENNReal.ofReal (L₁*b+L₂*b^2) := by
      simpa only [abs_of_nonneg hb] using hStep₁.1
    have hC0 : 0 ≤ L₁*a+L₂*a^2 := add_nonneg (mul_nonneg hL₁.le ha) (mul_nonneg hL₂.le (sq_nonneg a))
    have hC1 : 0 ≤ L₁*b+L₂*b^2 := add_nonneg (mul_nonneg hL₁.le hb) (mul_nonneg hL₂.le (sq_nonneg b))
    have hTwo := two_step_error (trainingMarginal Phat : Measure _) gA gM gF (hgA.mono_ac hACa) hgM hgF
      (L₁*a+L₂*a^2) (L₁*b+L₂*b^2) hC0 hC1 h0 h1
    apply hTwo.trans
    apply ENNReal.ofReal_le_ofReal
    dsimp only [Cg]
    nlinarith [mul_nonneg hL₂.le (mul_nonneg ha hb)]
  have hAlpha : eLpNorm (fun z => aF z-aA z) 2 (trainingMarginal Phat : Measure _) ≤ ENNReal.ofReal Ca := by
    have hNorm : eLpNorm (fun z => aF z-aA z) 2 (trainingMarginal Phat : Measure _) =
        eLpNorm (fun z => aF z-aM z) 2 (trainingMarginal Phat : Measure _) :=
      eLpNorm_congr_ae (haInvActual.mono fun z hz => by
        change aF z-aA z = aF z-aM z
        rw [hz])
    rw [hNorm]
    simpa only [abs_of_nonneg hb] using hStep₁.2
  have hDP := two_parameter_distance ((μ₁.prod μ₂).prod μW) (p0) u₀.1 u₁.1 hu₀.1.1 hu₁.1.1 hu₀.2.2.1 hu₁.2.2.1 a b
  have hDQ := two_parameter_distance (μ₁.prod μ₂) (q0) u₀.2 u₁.2 hu₀.1.2.2.1 hu₁.1.2.2.1 hu₀.2.2.2 hu₁.2.2.2 a b
  have hDPr : densityDistance ((μ₁.prod μ₂).prod μW) pF (p0) ≤ ENNReal.ofReal (r/2) := by
    apply hDP.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.1]
  have hDQr : densityDistance (μ₁.prod μ₂) qF (q0) ≤ ENNReal.ofReal (r/2) := by
    apply hDQ.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.1]
  have hb₀ : 0 < b₀ := h_density.2.2.1
  have hDPb : densityDistance ((μ₁.prod μ₂).prod μW) pF (p0) ≤ ENNReal.ofReal b₀ := by
    apply hDP.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.2.1]
  have hJoint := measure_le_twice ((μ₁.prod μ₂).prod μW) Phat PQ.1 (p0) pF h_density.1 hFinalAd.2.1 b₀ hb₀
    (h_density.2.2.2.2.1.mono fun _ hz => hz.1) hDPb
  have hMarg := training_marginal_domination Phat PQ.1 hJoint
  have hAC : (trainingMarginal PQ.1 : Measure _) ≪ μ₁.prod μ₂ :=
    (Measure.absolutelyContinuous_of_le_smul hMarg).trans hACa
  have hGc := l2_transfer_twice (trainingMarginal PQ.1 : Measure _) (trainingMarginal Phat : Measure _) hMarg (fun z => gF z-gA z) Cg hGamma
  have hAc := l2_transfer_twice (trainingMarginal PQ.1 : Measure _) (trainingMarginal Phat : Measure _) hMarg (fun z => aF z-aA z) Ca hAlpha
  have hCal := error_calibration a b L₁ L₂ ha hb hba (haa.trans hcaps.1) hL₁.le hL₂.le
  have hGbudget : 2*Cg ≤ (εγ N : ℝ) := hCal.2.trans hSc.2.2.2.2.1
  have hAbudget : 2*Ca ≤ (εα N : ℝ) := hCal.1.trans hSc.2.2.2.2.2.1
  have hGe : eLpNorm (fun z => gA z-gF z) 2 (trainingMarginal PQ.1 : Measure _) ≤ (εγ N : ℝ≥0∞) := by
    have heq : (fun z => gA z-gF z) = -(fun z => gF z-gA z) := by funext z; simp only [Pi.neg_apply]; ring
    rw [heq,eLpNorm_neg]
    simpa using hGc.trans (ENNReal.ofReal_le_ofReal hGbudget)
  have hAe : eLpNorm (fun z => aA z-aF z) 2 (trainingMarginal PQ.1 : Measure _) ≤ (εα N : ℝ≥0∞) := by
    have heq : (fun z => aA z-aF z) = -(fun z => aF z-aA z) := by funext z; simp only [Pi.neg_apply]; ring
    rw [heq,eLpNorm_neg]
    simpa using hAc.trans (ENNReal.ofReal_le_ofReal hAbudget)
  have hAnchorG : gA =ᵐ[(trainingMarginal PQ.1 : Measure _)] γ Phat :=
    hAC.ae_le hOwnA.2.2.2.2.1
  have hAnchorA : aA =ᵐ[(trainingMarginal PQ.1 : Measure _)] α Phat Qhat :=
    hAC.ae_le hOwnA.2.2.2.2.2
  have hGeStat : eLpNorm (fun z => γ Phat z-gF z) 2 (trainingMarginal PQ.1 : Measure _) ≤
      (εγ N : ℝ≥0∞) := by
    have hEq : (fun z => γ Phat z-gF z) =ᵐ[(trainingMarginal PQ.1 : Measure _)] (fun z => gA z-gF z) := by
      filter_upwards [hAnchorG] with z hz
      rw [hz]
    rw [eLpNorm_congr_ae hEq]
    exact hGe
  have hAeStat : eLpNorm (fun z => α Phat Qhat z-aF z) 2 (trainingMarginal PQ.1 : Measure _) ≤
      (εα N : ℝ≥0∞) := by
    have hEq : (fun z => α Phat Qhat z-aF z) =ᵐ[(trainingMarginal PQ.1 : Measure _)] (fun z => aA z-aF z) := by
      filter_upwards [hAnchorA] with z hz
      rw [hz]
    rw [eLpNorm_congr_ae hEq]
    exact hAe
  have hClass := fitted_membership_of_raw_errors μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
    PQ.1 PQ.2 pF qF hFinalAd (γ Phat) (α Phat Qhat) hOwnA.1 hOwnA.2.1
    (εγ N) (εα N) hAC hGeStat hAeStat
  exact ⟨hClass,hDPr,hDQr⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- Under [the represented anchor and bounded density](hyp:h_anchor,h_density),
[direction norm and modulation inequalities](hyp:h_normG,h_normK,h_normModG,h_normModK),
[positive local constants and nuisance controls](hyp:h_neighborhood,h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change),
[target derivative and Hessian bounds](hyp:h_targetC2,h_hessian),
[the nontrivial slicing and convex slice hypotheses](hyp:h_nontrivial,h_convex),
[nuisance slice dependence and dominated derivatives](hyp:h_slice,h_dominated),
[the actual source directions, invariance and rectangles](hyp:h_directions,h_invariant,h_rectangle),
[nonzero target derivatives](hyp:h_mixed,h_parametric),
[the selected-version owner](hyp:h_owner), [the quantile and positive floor](hyp:h_quantile,h_floorConstant),
[modulation closure](hyp:h_modulation), [a positive cap within the original radii](hyp:a₀,ha₀,hcap),
[vanishing tolerances in auxiliary-before-regression order](hyp:εγ,εα,hvanish,horder),
[positive balanced paired partitions](hyp:m,hm,B,hB,hpartition),
and [the curvature cap and prescribed testing size](hyp:hbalance,hsize),
[prove the unchanged eventual joint-sample Hellinger bound for the Case2 family](goal).
The target χ appears only in the original orientation and amplitude choices. -/
lemma anchor_case2_affine_hellinger_forχ
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p0) (q0))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p0) (q0) b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p0) (q0)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p0) (q0) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p0) (q0)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p0) (q0) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p0) (q0) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p0) (q0) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p0) (q0) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) (p0) (q0) valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p0) (q0)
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
    (horder : Assumptions.Case1RadiusOrder εα εγ)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p0) (q0) Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    (hsize : ∀ N, ∀ hN : 0 < N, m N = (Definitions.TestingParameters N hN ξ h_quantile).2.1)
    :
    let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 0 < N →
      let ab := Definitions.Case1Scales (εα N) (εγ N) L₁ L₂ Lχ₂ I a₀
      let alternatives := fun signs =>
        let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
        rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2
      
      let prior := (PMF.uniformOfFintype (Fin (m N) → Bool)).toMeasure
      let μ := jointSampleLaw Phat Qhat N
      let mix := Measure.bind prior (fun signs =>
        jointSampleLaw (alternatives signs).1 (alternatives signs).2 N)
      Causalean.Stat.hellingerSqDensity (μ + mix)
        (fun x => (μ.rnDeriv (μ + mix) x).toReal)
        (fun x => (mix.rnDeriv (μ + mix) x).toReal) ≤ (2 * ξ - 1) ^ 2 / 4 := by
  classical
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hLχ₂ : 0 < Lχ₂ := h_neighborhood.2.2.2.2.1
  have hLχ₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  have hcaps : a₀ ≤ 1 ∧ a₀ ≤ r/4 ∧ a₀ ≤ b₀/4 ∧ a₀ ≤ ct/4 := by simpa only [le_min_iff] using hcap
  have hfd₀ := (h_directions.2 e₀ (by simp)).1
  have hfd₁ := (h_directions.2 e₁ (by simp)).1
  have hdd := oriented_finite_and_norm μ₁ μ₂ μW normG normK h_normG h_normK Phat Qhat χ e₀ e₁ hfd₀ hfd₁
  have hdn₀ := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.1 hdd.1 hdd.2.2.1
  have hdn₁ := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.2 hdd.2.1 hdd.2.2.2
  have hI : 0 < I := by
    have hden : 0 < 16*(Lχ₃+1) := by positivity
    have hh := (lt_div_iff₀ hden).mp (lt_of_lt_of_le ha₀ hbalance)
    simpa only [zero_mul] using hh
  refine ⟨0,?_⟩
  intro N _ hN
  let ab := Definitions.Case1Scales (εα N) (εγ N) L₁ L₂ Lχ₂ I a₀
  let a := ab.1
  let b := ab.2
  let d : (Z₁ × Z₂) × W → ℝ := fun x => a*dd.1.1 x+b*dd.2.1 x
  let e : Z₁ × Z₂ → ℝ := fun x => a*dd.1.2 x+b*dd.2.2 x
  let alternatives := fun signs => rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2
    (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b
  have hSc := scale_bounds (εα N) (εγ N) L₁ L₂ Lχ₂ I a₀ hL₁ hL₂ hLχ₂ hI ha₀
  have ha : 0 ≤ a := hSc.1
  have hb : 0 ≤ b := hSc.2.1
  have haa : a ≤ a₀ := hSc.2.2.2.1
  have hbb : b ≤ a₀ := hSc.2.2.1.trans haa
  have hd : Integrable d ((μ₁.prod μ₂).prod μW) := (hdd.1.2.1.const_mul a).add (hdd.2.1.2.1.const_mul b)
  have he : Integrable e (μ₁.prod μ₂) := (hdd.1.2.2.2.1.const_mul a).add (hdd.2.1.2.2.2.1.const_mul b)
  have hdN : eLpNorm d ⊤ ((μ₁.prod μ₂).prod μW) ≤ ENNReal.ofReal (b₀/2) := by
    have ht := two_parameter_distance ((μ₁.prod μ₂).prod μW) (fun _ => 0) dd.1.1 dd.2.1 hdd.1.1 hdd.2.1.1 hdn₀.1 hdn₁.1 a b
    have heq : (fun x => Definitions.twoParameterDensity (fun _ => 0) dd.1.1 dd.2.1 a b x - 0) = d := by funext x; simp [Definitions.twoParameterDensity,d]
    change eLpNorm _ ⊤ _ ≤ _ at ht
    rw [heq] at ht
    apply ht.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.2.1]
  have heN : eLpNorm e ⊤ (μ₁.prod μ₂) ≤ ENNReal.ofReal (b₀/2) := by
    have ht := two_parameter_distance (μ₁.prod μ₂) (fun _ => 0) dd.1.2 dd.2.2 hdd.1.2.2.1 hdd.2.1.2.2.1 hdn₀.2 hdn₁.2 a b
    have heq : (fun x => Definitions.twoParameterDensity (fun _ => 0) dd.1.2 dd.2.2 a b x - 0) = e := by funext x; simp [Definitions.twoParameterDensity,e]
    change eLpNorm _ ⊤ _ ≤ _ at ht
    rw [heq] at ht
    apply ht.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.2.1]
  have hpart : Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p0) (q0) Φ dd.1 dd.2 (B N) := hpartition N
  have hpB := (hpart.2.2.1 (p0) (by simp)).2
  have hqB := (hpart.2.2.2.1 (q0) (by simp)).2
  have hdB (i : Fin (m N)) : (∫ x in {x | x.1.1 ∈ B N (i,true)}, d x ∂(μ₁.prod μ₂).prod μW) =
      ∫ x in {x | x.1.1 ∈ B N (i,false)}, d x ∂(μ₁.prod μ₂).prod μW := by
    apply balanced_linear_combination _ _ _ dd.1.1 dd.2.1 hdd.1.2.1 hdd.2.1.2.1
    · exact ((hpart.2.2.1 dd.1.1 (by simp)).2 (i,true)).trans ((hpart.2.2.1 dd.1.1 (by simp)).2 (i,false)).symm
    · exact ((hpart.2.2.1 dd.2.1 (by simp)).2 (i,true)).trans ((hpart.2.2.1 dd.2.1 (by simp)).2 (i,false)).symm
  have heB (i : Fin (m N)) : (∫ x in {x | x.1 ∈ B N (i,true)}, e x ∂μ₁.prod μ₂) =
      ∫ x in {x | x.1 ∈ B N (i,false)}, e x ∂μ₁.prod μ₂ := by
    apply balanced_linear_combination _ _ _ dd.1.2 dd.2.2 hdd.1.2.2.2.1 hdd.2.1.2.2.2.1
    · exact ((hpart.2.2.2.1 dd.1.2 (by simp)).2 (i,true)).trans ((hpart.2.2.2.1 dd.1.2 (by simp)).2 (i,false)).symm
    · exact ((hpart.2.2.2.1 dd.2.2 (by simp)).2 (i,true)).trans ((hpart.2.2.2.1 dd.2.2 (by simp)).2 (i,false)).symm
  have hAd (signs : Fin (m N) → Bool) := case1_scaled_laws_admissible μ₁ μ₂ μW M model Phat Qhat (p0) (q0) normG normK χ e₀ e₁ ct Lχ₃ a₀
    hLχ₃ ha₀ hbalance (fun ψ hm hb => (h_rectangle ψ hm hb).2) Φ (hm N) (B N) (hB N) (hpartition N) signs L₁ L₂ Lχ₂ hL₁ hL₂ hLχ₂ (εα N) (εγ N) hcaps.2.2.2
  have hPRep (signs : Fin (m N) → Bool) : RepresentsDensity ((μ₁.prod μ₂).prod μW) (alternatives signs).1
      (fun x => p0 x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1.1*d x) := by
    have heq : (Definitions.Case1Alternatives (p0) (q0) dd.1 dd.2
      (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).1 =
      (fun x => p0 x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1.1*d x) := by
      funext x
      simp only [Definitions.Case1Alternatives,Definitions.twoParameterDensity,modulateRaw,d]
      ring
    exact heq ▸ (hAd signs).2.1
  have hQRep (signs : Fin (m N) → Bool) : RepresentsDensity (μ₁.prod μ₂) (alternatives signs).2
      (fun x => q0 x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1*e x) := by
    have heq : (Definitions.Case1Alternatives (p0) (q0) dd.1 dd.2
      (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).2 =
      (fun x => q0 x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1*e x) := by
      funext x
      simp only [Definitions.Case1Alternatives,Definitions.twoParameterDensity,modulateRaw,e]
      ring
    exact heq ▸ (hAd signs).2.2.1
  have hsz := testing_size_bounds N hN ξ h_quantile
  rw [← hsize N hN] at hsz
  have hbound := Case1HellingerComponents.heterogeneous_paired_bound ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    Phat Qhat (fun signs => (alternatives signs).1) (fun signs => (alternatives signs).2)
    (p0) d (q0) e (fun x => x.1.1) Prod.fst (B N) (hB N) N (hm N) hsz.2.1 hsz.1
    h_density.1 h_density.2.1 (measurable_fst.comp measurable_fst) measurable_fst hd he hpB hqB hdB heB hPRep hQRep
    b₀ h_density.2.2.1 (h_density.2.2.2.2.1.mono fun _ hx => hx.1) (h_density.2.2.2.2.2.mono fun _ hx => hx.1) hdN heN
  have hδ : 0 ≤ (2*ξ-1)^2/4 := by positivity
  have hfinal := hbound.trans (ENNReal.ofReal_le_ofReal hsz.2.2.2)
  apply (ENNReal.ofReal_le_ofReal_iff hδ).mp
  exact hfinal

end ExplicitTargetAffineCase2Geometry

/-! UNCOMPILED internal mixed-Case2 gap. The old scalar separation body
is retained; the raw-H/unweighted-score axis call is replaced by an explicit
analytic value identity, not a rate assumption. Source registration remains held. -/
section ActualTargetAffineCase2Gap
open Filter
open scoped NNReal Topology
open RawCommonVersionsProposal Case1FeasibilityComponents Case1GapComponents Case1RiskComponents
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
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)


omit [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW] in
set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- With [the admitted anchor and bounded density](hyp:h_anchor,h_density),
[direction norm and modulation laws](hyp:h_normG,h_normK,h_normModG,h_normModK),
[positive local constants and nuisance controls](hyp:h_neighborhood,h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change),
[target derivatives and Hessian bounds](hyp:h_targetC2,h_hessian),
[the nontrivial slicing, convex slices and nuisance slice dependence](hyp:h_nontrivial,h_convex,h_slice),
[the same target's slice identity and dominated derivatives](hyp:h_representation,h_dominated),
[finite feasible directions, invariant versions and actual rectangles](hyp:h_directions,h_invariant,h_rectangle),
[nonzero mixed and parametric derivatives](hyp:h_mixed,h_parametric),
[the selected-version owner](hyp:h_owner), [the quantile and positive floor](hyp:h_quantile,h_floorConstant),
[modulation feasibility](hyp:h_modulation), [a positive cap in the original budgets](hyp:a₀,ha₀,hcap),
[vanishing ordered nuisance radii](hyp:εγ,εα,hvanish,horder),
[positive paired partitions and their balances](hyp:m,hm,B,hB,hpartition),
[the curvature-dependent cap](hyp:hbalance), and
[the actual auxiliary-invariant axes' affine value identities](hyp:hAxisAffine),
[prove the original eventual Case2 product-amplitude target separation for every sign vector](goal).
This is an internal analytic composition; the source weighted-intercept backend
must derive the affine identities before a public source theorem is instantiated. -/
lemma anchor_case2_affine_gap_of_axis_affine_forχ
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat p0 q0)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat p0 q0 b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model p0 q0
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat p0 q0 normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat p0 q0
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat p0 q0 normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model p0 q0 normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model p0 q0 normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model p0 q0 normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) p0 q0 valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat p0 q0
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
    (horder : Assumptions.Case1RadiusOrder εα εγ)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW p0 q0 Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    (hAxisAffine : ∀ N (signs : Fin (m N) → Bool),
      let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
      let u := modulateRaw ψ dd.1
      ∃ A B : ℝ, ∀ t : ℝ, |t| ≤ a₀ →
        χ (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) t)
          (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) t) = A * t + B)
    : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ signs : Fin (m N) → Bool,
      let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
      let ab := Definitions.Case1Scales (εα N) (εγ N) L₁ L₂ Lχ₂ I a₀
      let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2
      χ PQ.1 PQ.2 - χ Phat Qhat ≥ I * ab.1 * ab.2 / 4 := by
  classical
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hLχ₂ : 0 < Lχ₂ := h_neighborhood.2.2.2.2.1
  have hLχ₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  have hcaps : a₀ ≤ 1 ∧ a₀ ≤ r/4 ∧ a₀ ≤ b₀/4 ∧ a₀ ≤ ct/4 := by simpa only [le_min_iff] using hcap
  have hr4 : 4*a₀ ≤ r := by linarith [hcaps.2.1]
  have hct4 : 4*a₀ ≤ ct := by linarith [hcaps.2.2.2]
  have hI : 0 < I := by
    have hd : 0 < 16*(Lχ₃+1) := by positivity
    have hh := (lt_div_iff₀ hd).mp (lt_of_lt_of_le ha₀ hbalance)
    simpa only [zero_mul] using hh
  have hd₀ := h_directions.2 e₀ (by simp)
  have hd₁ := h_directions.2 e₁ (by simp)
  have hdd := oriented_finite_and_norm μ₁ μ₂ μW normG normK h_normG h_normK Phat Qhat χ e₀ e₁ hd₀.1 hd₁.1
  have hn₀ := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.1 hdd.1 hdd.2.2.1
  have hn₁ := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.2 hdd.2.1 hdd.2.2.2
  have hc₀ : RawCentered μ₁ μ₂ μW e₀ := ⟨hd₀.2.density.1,hd₀.2.density.2.1⟩
  have hc₁ : RawCentered μ₁ μ₂ μW e₁ := ⟨hd₁.2.density.1,hd₁.2.density.2.1⟩
  have hcd₀ : RawCentered μ₁ μ₂ μW dd.1 := raw_centered_scale μ₁ μ₂ μW e₀ _ hc₀
  have hcd₁ : RawCentered μ₁ μ₂ μW dd.2 := raw_centered_scale μ₁ μ₂ μW _ _ (raw_centered_scale μ₁ μ₂ μW e₁ _ hc₁)
  have hConstRect := oriented_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK χ e₀ e₁ (fun _ => 1) ct
    (h_rectangle (fun _ => 1) measurable_const (fun _ => by norm_num)).2
    (by simpa only [modulateRaw_one] using And.intro hcd₀ hcd₁) hI
  simp only [modulateRaw_one] at hConstRect
  have hConstDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK dd.1 dd.2 hdd.1 hdd.2.1 hn₀ hn₁
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hConstRect
  have hp00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity p0 d.1 e.1 0 0=p0 := by
    funext x; simp [Definitions.twoParameterDensity]
  have hq00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity q0 d.2 e.2 0 0=q0 := by
    funext x; simp [Definitions.twoParameterDensity]
  rw [hp00,hq00] at hConstDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hConstDom
  have hMixedOriginal := target_second_as_slice_integral_forχ μ₁ μ₂ μW M model p0 q0 normG normK r χ Φ
    h_representation h_dominated Phat Qhat p0 q0 dd.1 dd.2 hConstDom.1 hConstDom.2.1 hConstDom.2.2.1 hConstDom.2.2.2
  refine ⟨0,?_⟩
  intro N _hN signs
  let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
  let u₀ := modulateRaw ψ dd.1
  let u₁ := modulateRaw ψ dd.2
  let ab := Definitions.Case1Scales (εα N) (εγ N) L₁ L₂ Lχ₂ I a₀
  let a := ab.1
  let b := ab.2
  have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable (hm N) (B N) (hB N) signs
  have hbψ (z : Z₁) : |ψ z| ≤ 1 := by
    have hh := PairedBumpComponents.bump_square_one (hm N) (B N) (hB N) signs z
    change ψ z^2=1 at hh
    nlinarith [sq_abs (ψ z),abs_nonneg (ψ z)]
  have hu₀ := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK dd.1 hdd.1 hdd.2.2.1 ψ hmψ hbψ
  have hu₁ := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK dd.2 hdd.2.1 hdd.2.2.2 ψ hmψ hbψ
  have hRect := (case1_selected_rectangle μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK χ e₀ e₁ ct Lχ₃ a₀
    hLχ₃ ha₀ hbalance (fun ψ hm hb => (h_rectangle ψ hm hb).2) Φ (hm N) (B N) (hB N) (hpartition N) signs).2
  have hDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hRect
  rw [hp00,hq00] at hDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hDom
  have hSwap := presented_rectangle_swap μ₁ μ₂ μW M model Phat Qhat p0 q0 u₀ u₁ ct hRect
  have hSwapDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK u₁ u₀ hu₁.1 hu₀.1 hu₁.2.2 hu₀.2.2
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hSwap
  rw [hp00,hq00] at hSwapDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hSwapDom
  have hPart : Assumptions.Case1SelectedPartition μ₁ μ₂ μW p0 q0 Φ dd.1 dd.2 (B N) := hpartition N
  have hv₀ := hPart.2.2.2.2 dd.1 (by simp)
  have hv₁ := hPart.2.2.2.2 dd.2 (by simp)
  have hFirst₀ : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u₀=0 := by
    rw [target_first_as_slice_integral_forχ μ₁ μ₂ μW M model p0 q0 normG normK r χ Φ
      h_representation h_dominated Phat Qhat p0 q0 u₁ u₀ hSwapDom.1 hSwapDom.2.1 hSwapDom.2.2.1 hSwapDom.2.2.2]
    exact paired_slice_first_integral_zero μ₁ Φ p0 q0 dd.1 (hm N) (B N) (hB N) signs hv₀.1 hv₀.2
  have hFirst₁ : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u₁=0 := by
    rw [target_first_as_slice_integral_forχ μ₁ μ₂ μW M model p0 q0 normG normK r χ Φ
      h_representation h_dominated Phat Qhat p0 q0 u₀ u₁ hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2]
    exact paired_slice_first_integral_zero μ₁ Φ p0 q0 dd.2 (hm N) (B N) (hB N) signs hv₁.1 hv₁.2
  have hMixed : targetSecondRaw μ₁ μ₂ μW Phat Qhat χ u₀ u₁=I := by
    rw [target_second_as_slice_integral_forχ μ₁ μ₂ μW M model p0 q0 normG normK r χ Φ
      h_representation h_dominated Phat Qhat p0 q0 u₀ u₁ hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2]
    change (∫ z, sliceTargetSecond Φ p0 q0 (modulateRaw ψ dd.1) (modulateRaw ψ dd.2) z ∂μ₁)=I
    simp_rw [slice_second_modulation]
    have hsq (z : Z₁) : ψ z^2=1 := PairedBumpComponents.bump_square_one (hm N) (B N) (hB N) signs z
    simp_rw [hsq,one_mul]
    exact hMixedOriginal.symm
  let G := ((μ₁.prod μ₂).prod μW).withDensityᵥ u₀.1
  let H := (μ₁.prod μ₂).withDensityᵥ u₀.2
  have hDerivAxis : HasDerivAt (fun t => χ (signedPathLaw Phat G t) (signedPathLaw Qhat H t)) 0 0 := by
    have hh := (h_targetC2 Phat Qhat p0 q0 hDom.1).1 u₀ hDom.2.1
    simpa only [hFirst₀] using hh
  have hAxis : ∀ t : ℝ, |t| ≤ a₀ →
      χ (signedPathLaw Phat G t) (signedPathLaw Qhat H t) = χ Phat Qhat := by
    obtain ⟨A,B,hAffine⟩ := hAxisAffine N signs
    change ∀ t : ℝ, |t| ≤ a₀ →
      χ (signedPathLaw Phat G t) (signedPathLaw Qhat H t) = A * t + B at hAffine
    have hAtZero := hAffine 0 (by simpa using ha₀.le)
    simp only [signedPathLaw_time_zero,mul_zero,zero_add] at hAtZero
    have hLocal : (fun t => χ (signedPathLaw Phat G t) (signedPathLaw Qhat H t))
        =ᶠ[𝓝 0] (fun t => A * t + B) := by
      filter_upwards [Ioo_mem_nhds (show -a₀ < (0 : ℝ) by linarith) ha₀] with t ht
      exact hAffine t (abs_lt.mpr ht).le
    have hAffineDerivative : HasDerivAt (fun t : ℝ => A * t + B) A 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul A).add_const B
    have hA : A = 0 := (hAffineDerivative.congr_of_eventuallyEq hLocal).unique hDerivAxis
    intro t ht
    rw [hAffine t ht,hA,zero_mul,zero_add]
    exact hAtZero.symm
  have hSc := scale_bounds (εα N) (εγ N) L₁ L₂ Lχ₂ I a₀ hL₁ hL₂ hLχ₂ hI ha₀
  have ha : 0 ≤ a := hSc.1
  have hb : 0 ≤ b := hSc.2.1
  have haa : a ≤ a₀ := hSc.2.2.2.1
  have hbb : b ≤ a₀ := hSc.2.2.1.trans haa
  let F := fun s t => χ
    (signedTwoParameterLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u₀.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ u₁.1) s t)
    (signedTwoParameterLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u₀.2) ((μ₁.prod μ₂).withDensityᵥ u₁.2) s t)
  let J := fun s t => targetSecondRaw μ₁ μ₂ μW
    (signedTwoParameterLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u₀.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ u₁.1) s t)
    (signedTwoParameterLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u₀.2) ((μ₁.prod μ₂).withDensityᵥ u₁.2) s t) χ u₀ u₁
  have hPartial (s t : ℝ) (hs : s ∈ Set.Icc 0 a) (ht : t ∈ Set.Icc 0 b) := actual_target_partial_derivatives μ₁ μ₂ μW M model Phat Qhat p0 q0
    normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2 r ct a₀ s t ha₀
    (by rw [abs_of_nonneg hs.1]; exact hs.2.trans haa) (by rw [abs_of_nonneg ht.1]; exact ht.2.trans hbb) hr4 hct4 hRect χ h_targetC2
  have hCurv (s : ℝ) (hs : s ∈ Set.Icc 0 a) (t : ℝ) (ht : t ∈ Set.Icc 0 b) : I-2*Lχ₃*a₀ ≤ J s t := by
    have hh := actual_hessian_variation μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2
      hu₀.2.1 hu₁.2.1 r ct a₀ s t ha₀ hs.1 ht.1 (hs.2.trans haa) (ht.2.trans hbb) hr4 hct4 hRect χ Lχ₂ Lχ₃ hLχ₃.le h_hessian
    rw [hMixed] at hh
    have hLow := (abs_le.mp hh).1
    change -(Lχ₃*(s+t)) ≤ J s t-I at hLow
    nlinarith [mul_nonneg hLχ₃.le (show 0 ≤ 2*a₀-(s+t) by linarith [hs.2,ht.2])]
  have hF00 : F 0 0=χ Phat Qhat := by simp only [F,signedTwoParameterLaw,signedPathLaw_time_zero]
  have hFaxis : F a 0=F 0 0 := by
    rw [hF00]
    simpa only [F,signedTwoParameterLaw,signedPathLaw_time_zero] using hAxis a (by rw [abs_of_nonneg ha]; exact haa)
  have hError := actual_axis_quadratic_error μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2
    hu₁.2.1 r ct a₀ b ha₀ hb hbb hr4 hct4 hRect χ Lχ₂ Lχ₃ hLχ₂.le h_targetC2 h_hessian hFirst₁
  have hErrLower : -(Lχ₂*b^2) ≤ F 0 b-F 0 0 := by
    simpa only [F,signedTwoParameterLaw,signedPathLaw_time_zero] using (abs_le.mp hError).1
  have hSmall := case1_separation_scale_bounds (εα N) (εγ N) L₁ L₂ Lχ₂ Lχ₃ I a₀ hL₁ hL₂ hLχ₂ hLχ₃.le hI ha₀ hbalance
  have hSep := separation_of_rectangle F (fun s t => deriv (F s) t) J a b I Lχ₂ Lχ₃ a₀ ha hb hI.le
    (fun s hs t ht => (hPartial s t hs ht).1.differentiableAt.hasDerivAt)
    (fun t ht s hs => (hPartial s t hs ht).2) hCurv hFaxis hErrLower hSmall.2.2.1 hSmall.2.2.2
  rw [hF00] at hSep
  exact hSep

end ActualTargetAffineCase2Gap

/-! UNCOMPILED internal mixed-Case2 product-rate composition. It uses
actualχ geometry, scalar separation and testing. The source weighted-intercept
front end must derive its sole analytic axis-value hook before public use. -/
section ActualTargetAffineCase2ProductRisk
open Filter
open scoped NNReal Topology
open RawCommonVersionsProposal Case1RiskComponents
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
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- Under [the represented anchor and density bounds](hyp:h_anchor,h_density),
[direction norms and modulation controls](hyp:h_normG,h_normK,h_normModG,h_normModK),
[positive local nuisance and target controls](hyp:h_neighborhood,h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change,h_targetC2,h_hessian),
[nontrivial slicing, convex slices and nuisance slice dependence](hyp:h_nontrivial,h_convex,h_slice),
[the same target's slice identity and dominated derivatives](hyp:h_representation,h_dominated),
[finite feasible directions, invariant versions and actual rectangles](hyp:h_directions,h_invariant,h_rectangle),
[nonzero mixed and parametric derivatives](hyp:h_mixed,h_parametric),
[the selected-version owner](hyp:h_owner), [the quantile and positive floor](hyp:h_quantile,h_floorConstant),
[modulation closure](hyp:h_modulation), and
[actual full-cap auxiliary-invariant-axis affine values](hyp:hAxisAffine),
[construct the original eventual mixed-Case2 product minimax lower rate](goal).
The partitions, hard laws, gap, Hellinger bound and zero-radius branches are
proved within the unchanged candidate class; no statistical rate is assumed. -/
lemma anchor_case2_affine_product_risk_of_axis_affine_forχ
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p0) (q0))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p0) (q0) b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p0) (q0)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p0) (q0) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p0) (q0)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p0) (q0) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p0) (q0) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p0) (q0) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p0) (q0) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) (p0) (q0) valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p0) (q0)
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)

    (hAxisAffine : ∀ a₀ : ℝ, 0 < a₀ →
      a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))) →
      ∀ (m : ℕ) (hm : 0 < m) (B : Fin m × Bool → Set Z₁)
        (hB : Definitions.IsPairedPartition B),
      let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW p0 q0 Φ dd.1 dd.2 B →
      ∀ signs : Fin m → Bool,
        let ψ := Definitions.GeneralPairedBump m hm B hB signs
        let u := modulateRaw ψ dd.1
        ∃ A B : ℝ, ∀ t : ℝ, |t| ≤ a₀ →
          χ (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) t)
            (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) t) = A * t + B)
    : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα →
      Assumptions.Case1RadiusOrder εα εγ →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ))) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  classical
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
  have hI : 0 < I := oriented_mixed_positive μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁ h_mixed.2
  have hr : 0 < r := h_neighborhood.1
  have hct : 0 < ct := h_neighborhood.2.1
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hLχ₂ : 0 < Lχ₂ := h_neighborhood.2.2.2.2.1
  have hLχ₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  have hb₀ : 0 < b₀ := h_density.2.2.1
  let a₀ := min 1 (min (r/4) (min (b₀/4) (min (ct/4) (I/(16*(Lχ₃+1))))))
  have ha₀ : 0 < a₀ := lt_min (by norm_num) (lt_min (div_pos hr (by norm_num))
    (lt_min (div_pos hb₀ (by norm_num)) (lt_min (div_pos hct (by norm_num)) (div_pos hI (by positivity)))))
  have ha01 : a₀ ≤ 1 := min_le_left _ _
  have ha0r : a₀ ≤ r/4 := (min_le_right _ _).trans (min_le_left _ _)
  have ha0b : a₀ ≤ b₀/4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha0ct : a₀ ≤ ct/4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hbalance : a₀ ≤ I/(16*(Lχ₃+1)) := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hcap : a₀ ≤ min 1 (min (r/4) (min (b₀/4) (ct/4))) := le_min ha01 (le_min ha0r (le_min ha0b ha0ct))
  have hr4 : 4*a₀ ≤ r := by linarith
  have hct4 : 4*a₀ ≤ ct := by linarith
  have hd₀ := h_directions.2 e₀ (by simp)
  have hd₁ := h_directions.2 e₁ (by simp)
  have hdd := Case1FeasibilityComponents.oriented_finite_and_norm μ₁ μ₂ μW normG normK h_normG h_normK Phat Qhat χ e₀ e₁ hd₀.1 hd₁.1
  have hn₀ := Case1FeasibilityComponents.finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.1 hdd.1 hdd.2.2.1
  have hn₁ := Case1FeasibilityComponents.finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.2 hdd.2.1 hdd.2.2.2
  have hc₀ : RawCentered μ₁ μ₂ μW e₀ := ⟨hd₀.2.density.1,hd₀.2.density.2.1⟩
  have hc₁ : RawCentered μ₁ μ₂ μW e₁ := ⟨hd₁.2.density.1,hd₁.2.density.2.1⟩
  have hcd₀ : RawCentered μ₁ μ₂ μW dd.1 := Case1GapComponents.raw_centered_scale μ₁ μ₂ μW e₀ _ hc₀
  have hcd₁ : RawCentered μ₁ μ₂ μW dd.2 := Case1GapComponents.raw_centered_scale μ₁ μ₂ μW _ _ (Case1GapComponents.raw_centered_scale μ₁ μ₂ μW e₁ _ hc₁)
  have hRect := Case1FeasibilityComponents.oriented_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat (p0) (q0) normG normK χ e₀ e₁ (fun _ => 1) ct
    (h_rectangle (fun _ => 1) measurable_const (fun _ => by norm_num)).2
    (by simpa only [Case1GapComponents.modulateRaw_one] using And.intro hcd₀ hcd₁) hI
  simp only [Case1GapComponents.modulateRaw_one] at hRect
  have hDom := Case1GapComponents.actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p0) (q0) normG normK dd.1 dd.2 hdd.1 hdd.2.1 hn₀ hn₁
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hRect
  have hp00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity (p0) d.1 e.1 0 0=p0 := by funext x; simp [Definitions.twoParameterDensity]
  have hq00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity (q0) d.2 e.2 0 0=q0 := by funext x; simp [Definitions.twoParameterDensity]
  rw [hp00,hq00] at hDom
  simp only [signedTwoParameterLaw,Case1GapComponents.signedPathLaw_time_zero] at hDom
  have hSwap := Case1FeasibilityComponents.presented_rectangle_swap μ₁ μ₂ μW M model Phat Qhat (p0) (q0) dd.1 dd.2 ct hRect
  have hSwapDom := Case1GapComponents.actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p0) (q0) normG normK dd.2 dd.1 hdd.2.1 hdd.1 hn₁ hn₀
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hSwap
  rw [hp00,hq00] at hSwapDom
  simp only [signedTwoParameterLaw,Case1GapComponents.signedPathLaw_time_zero] at hSwapDom
  have hv₀ := slice_first_integrable_of_dominated μ₁ μ₂ μW M model (p0) (q0) normG normK r Φ h_dominated
    Phat Qhat (p0) (q0) dd.2 dd.1 hSwapDom.1 hSwapDom.2.1 hSwapDom.2.2.1 hSwapDom.2.2.2
  have hv₁ := slice_first_integrable_of_dominated μ₁ μ₂ μW M model (p0) (q0) normG normK r Φ h_dominated
    Phat Qhat (p0) (q0) dd.1 dd.2 hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2
  have hpInt := DensityPresentationComponents.represented_density_integrable ((μ₁.prod μ₂).prod μW) Phat (p0) h_anchor.2.1
  have hqInt := DensityPresentationComponents.represented_density_integrable (μ₁.prod μ₂) Qhat (q0) h_anchor.2.2.1
  let k := fun N : ℕ => ⌈Real.logb 2 (max (2*(N : ℝ)) (2*Real.exp 1*(N : ℝ)^2/((2*ξ-1)^2/4)))⌉₊
  let m := fun N => 2^(k N)
  have hm : ∀ N, 0 < m N := fun N => Nat.pow_pos (by norm_num)
  have hParts : ∀ N, ∃ B : Fin (m N) × Bool → Set Z₁, Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p0) (q0) Φ dd.1 dd.2 B := fun N =>
    selected_partition_from_integrable_weights μ₁ μ₂ μW h_nontrivial (p0) (q0) Φ dd.1 dd.2 hpInt hqInt
      hdd.1.2.1 hdd.2.1.2.1 hdd.1.2.2.2.1 hdd.2.1.2.2.2.1 hv₀ hv₁ (k N)
  choose B hPart using hParts
  have hB : ∀ N, Definitions.IsPairedPartition (B N) := fun N => (hPart N).2.1
  have hsize : ∀ N, ∀ hN : 0 < N, m N=(Definitions.TestingParameters N hN ξ h_quantile).2.1 := by intro N hN; rfl
  obtain ⟨K,hK,hScale⟩ := case1_scale_product_rate L₁ L₂ Lχ₂ I a₀ hL₁ hL₂ hLχ₂ hI ha₀
  let Cnp := I*K/8
  have hCnp : 0 < Cnp := div_pos (mul_pos hI hK) (by norm_num)
  refine ⟨Cnp,hCnp,?_⟩
  intro εγ εα hReg hOrder
  have hVanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) := ⟨hReg.2.1,hReg.2.2.1⟩
  obtain ⟨Nprod,hProd⟩ := hScale εα εγ hReg.2.1 hOrder
  obtain ⟨Nf,hFeas⟩ := anchor_case2_affine_feasible_forχ
    (χ := χ)
    (p0 := p0) (q0 := q0)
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
    (a₀ := a₀) (ha₀ := ha₀) (hcap := hcap) (εγ := εγ) (εα := εα) (hvanish := hVanish) (horder := hOrder)
    (m := m) (hm := hm) (B := B) (hB := hB) (hpartition := hPart) (hbalance := hbalance)
  obtain ⟨Nh,hHell⟩ := anchor_case2_affine_hellinger_forχ
    (χ := χ)
    (p0 := p0) (q0 := q0)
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
    (a₀ := a₀) (ha₀ := ha₀) (hcap := hcap) (εγ := εγ) (εα := εα) (hvanish := hVanish) (horder := hOrder)
    (m := m) (hm := hm) (B := B) (hB := hB) (hpartition := hPart) (hbalance := hbalance) (hsize := hsize)
  obtain ⟨Ng,hGap⟩ := anchor_case2_affine_gap_of_axis_affine_forχ
    (χ := χ)
    (p0 := p0) (q0 := q0)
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
    (a₀ := a₀) (ha₀ := ha₀) (hcap := hcap) (εγ := εγ) (εα := εα) (hvanish := hVanish) (horder := hOrder)
    (m := m) (hm := hm) (B := B) (hB := hB) (hpartition := hPart) (hbalance := hbalance)
    (hAxisAffine := fun N signs => hAxisAffine a₀ ha₀ hcap (m N) (hm N) (B N) (hB N)
      (hPart N) signs)
  let N₀ := max Nf (max Nh (max Ng Nprod))
  refine ⟨N₀,?_⟩
  intro N hNN hN
  have hNBounds : Nf ≤ N ∧ Nh ≤ N ∧ Ng ≤ N ∧ Nprod ≤ N := by simpa only [N₀,max_le_iff] using hNN
  let ab := Definitions.Case1Scales (εα N) (εγ N) L₁ L₂ Lχ₂ I a₀
  let alternatives := fun signs => rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2
    (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) ab.1 ab.2
  let classN := fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)
  have hSelectedAnchor := Case1FeasibilityComponents.feasibleModel_selected_admissible
    μ₁ μ₂ μW M p q coupling Phat Qhat h_anchor.1
  have hMeas := h_owner.selected_measurable Phat Qhat hSelectedAnchor
  have hAnchor : (Phat,Qhat) ∈ classN := by
    refine ⟨h_anchor.1,hMeas.1,hMeas.2,hMeas.1,hMeas.2,?_,?_⟩ <;> simp [l2Error]
  have hAlt : ∀ signs, alternatives signs ∈ classN := fun signs => (hFeas N hNBounds.1 signs).1
  let π : ProbabilityMeasure (Fin (m N) → Bool) := ⟨(PMF.uniformOfFintype (Fin (m N) → Bool)).toMeasure,by infer_instance⟩
  have hH : Causalean.Stat.Minimax.hellingerSqMeasure (jointSampleLaw Phat Qhat N)
      ((π : Measure (Fin (m N) → Bool)).bind (fun signs => jointSampleLaw (alternatives signs).1 (alternatives signs).2 N)) ≤ (2*ξ-1)^2/4 :=
    hHell N hNBounds.2.1 hN
  have hRiskN := cs_risk_ge_of_full_joint_mixture χ N hN ξ h_quantile classN Phat Qhat hAnchor alternatives hAlt π (I*ab.1*ab.2/8)
    (fun signs => by have hg := hGap N hNBounds.2.2.1 signs; linarith) hH
  have hProduct := hProd N hNBounds.2.2.2
  have hReal : Cnp*(εγ N : ℝ)*(εα N : ℝ) ≤ I*ab.1*ab.2/8 := by
    have hmul := mul_le_mul_of_nonneg_left hProduct (show 0 ≤ I/8 by positivity)
    calc
      _ = (I/8)*(K*(εα N : ℝ)*(εγ N : ℝ)) := by dsimp only [Cnp]; ring
      _ ≤ (I/8)*(ab.1*ab.2) := hmul
      _ = _ := by ring
  have hRiskProd := (ENNReal.ofReal_le_ofReal hReal).trans hRiskN
  simpa only [mul_assoc] using hRiskProd

end ActualTargetAffineCase2ProductRisk

/-! UNCOMPILED source mixed-Case2 product front end with the SAME actualχ.
Only the source weighted intercept is globally integrated at admitted local
classes; no unweighted true/comparison-score L1 or rawγ membership is added. -/
section SourceAnchorMixedCase2ProductRate
open Filter ProbabilityTheory
open scoped NNReal Topology
open RawCommonVersionsProposal Case1RiskComponents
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
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)

variable (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Kernel (Z₁ × Z₂) W)

set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- From [the admitted anchor and bounded density](hyp:h_anchor,h_density),
[direction norms and modulation controls](hyp:h_normG,h_normK,h_normModG,h_normModK),
[the local nuisance and target controls](hyp:h_neighborhood,h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change,h_targetC2,h_hessian),
[nontrivial slicing, convex slices and nuisance dependence](hyp:h_nontrivial,h_convex,h_slice),
[the same target's slice representation and dominated derivatives](hyp:h_representation,h_dominated),
[finite feasible directions, invariant versions, rectangles and nonzero derivatives](hyp:h_directions,h_invariant,h_rectangle,h_mixed,h_parametric),
[the selected-version owner](hyp:h_owner), [the quantile, floor and modulation feasibility](hyp:h_quantile,h_floorConstant,h_modulation),
[weak Riesz data and on-domain moments](hyp:hWeak,hMom),
[the available-class target VALUE definition](hyp:hValues),
[the affine score and finite zero kernel moments](hyp:hAffine,hKernelMoment), and
[weighted-intercept integrability at actual available classes](hyp:hWeighted),
[prove the original mixed-Case2 product lower rate on the same fitted class](goal).
The weighted source identity constructs axis affinity inside the proof; no rate
or affinity conclusion is an input. -/
lemma source_anchor_case2_affine_product_rate_forχ
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p0) (q0))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p0) (q0) b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p0) (q0)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p0) (q0) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p0) (q0)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p0) (q0) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p0) (q0) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p0) (q0) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p0) (q0) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) (p0) (q0) valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p0) (q0)
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)

    (hWeak : RieszExtensionCalculusRepair.WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ domain, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ domain hWeak hMom χ)
    (hAffine : Assumptions.MixedBiasAffineScore ρ)
    (hKernelMoment : ∀ PQ ∈ model,
      ConditionalFamilySourceDraft.KernelScoreMoment PQ.1 (κ PQ.1) ρ (γ PQ.1))
    (hWeighted : ∀ PQ ∈ model,
      MemLp (γ PQ.1) 2 (trainingMarginal PQ.1 : Measure _) →
      Integrable (fun o => ρ o 0 * α PQ.1 PQ.2 o.1) (PQ.1 : Measure _))
    : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα →
      Assumptions.Case1RadiusOrder εα εγ →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ))) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  apply anchor_case2_affine_product_risk_of_axis_affine_forχ
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK)
    (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα)
    (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (d₀ := d₀) (d₁ := d₁) (e₀ := e₀) (e₁ := e₁)
    (dc := dc) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (b₀ := b₀) (b₁ := b₁) (cmin := cmin) (ξ := ξ) (χ := χ) (p0 := p0) (q0 := q0)
    (h_anchor := h_anchor) (h_normG := h_normG) (h_normK := h_normK)
    (h_normModG := h_normModG) (h_normModK := h_normModK)
    (h_density := h_density) (h_neighborhood := h_neighborhood)
    (h_nuisanceC2 := h_nuisanceC2) (h_nuisanceBounds := h_nuisanceBounds)
    (h_remainder := h_remainder) (h_change := h_change)
    (h_targetC2 := h_targetC2) (h_hessian := h_hessian)
    (h_nontrivial := h_nontrivial) (h_convex := h_convex) (h_slice := h_slice)
    (h_representation := h_representation) (h_dominated := h_dominated)
    (h_directions := h_directions) (h_invariant := h_invariant) (h_rectangle := h_rectangle)
    (h_mixed := h_mixed) (h_parametric := h_parametric) (h_owner := h_owner)
    (h_quantile := h_quantile) (h_floorConstant := h_floorConstant) (h_modulation := h_modulation)
  intro a₀ ha₀ hcap m hm B hB
  dsimp only
  intro hPart signs
  obtain ⟨A,D,hAffineAxis⟩ := source_alpha_axis_affine_for_partitions
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK)
    (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα)
    (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (d₀ := d₀) (d₁ := d₁) (e₀ := e₀) (e₁ := e₁)
    (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain)
    (ct := ct) (b₀ := b₀) (b₁ := b₁) (χ := χ) (p0 := p0) (q0 := q0) (κ := κ)
    (hAnchor := h_anchor) (hDensity := h_density) (hG := h_normG) (hK := h_normK)
    (hModG := h_normModG) (hModK := h_normModK)
    (hDirections := h_directions) (hRectangle := h_rectangle) (hInvariant := h_invariant)
    (hMixed := h_mixed) (hOwner := h_owner) (hWeak := hWeak) (hMom := hMom) (hValues := hValues)
    (hAffine := hAffine) (hKernelMoment := hKernelMoment) (hWeighted := hWeighted)
    (m := m) (hm := hm) (B := B) (hB := hB) (hPart := hPart) signs
  refine ⟨A,D,?_⟩
  intro t ht
  have hcaps : a₀ ≤ 1 ∧ a₀ ≤ r / 4 ∧ a₀ ≤ b₀ / 4 ∧ a₀ ≤ ct / 4 := by
    simpa only [le_min_iff] using hcap
  have haCt : a₀ ≤ ct := by linarith [hcaps.2.2.2,h_directions.1]
  exact hAffineAxis t (ht.trans haCt)

end SourceAnchorMixedCase2ProductRate

/-! UNCOMPILED source actualχ mixed-Case2 law rate. Source common-frame
transfers and the exact original product/parametric merge are retained. The
weighted extension front end replaces the strong raw-H/ordinary-score call. -/
section SourceActualAffineCase2Rate
open Filter ProbabilityTheory
open scoped NNReal Topology
open RawCommonVersionsProposal Case1RiskComponents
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
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)

variable (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Kernel (Z₁ × Z₂) W)

set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- From [the statistical anchor and density bounds](hyp:h_anchor,h_density),
[direction norms and modulation controls](hyp:h_normG,h_normK,h_normModG,h_normModK),
[the original nuisance and target regularity](hyp:h_neighborhood,h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change,h_targetC2,h_hessian),
[nontrivial slicing, convex slices and nuisance dependence](hyp:h_nontrivial,h_convex,h_slice),
[the actual target's slice identity and dominated derivatives](hyp:h_representation,h_dominated),
[finite directions, law-class invariance and actual rectangles](hyp:h_directions,h_invariant,h_rectangle),
[nonzero mixed and parametric derivatives](hyp:h_mixed,h_parametric),
[the selected-version owner](hyp:h_owner), [the testing level, positive floor and modulation closure](hyp:h_quantile,h_floorConstant,h_modulation),
[weak Riesz data, on-domain moments and the same target VALUE definition](hyp:hWeak,hMom,hValues),
[the affine score and actual zero kernel moments](hyp:hAffine,hKernelMoment), and
[the weighted-intercept integrability at supplied population classes](hyp:hWeighted),
[construct the original auxiliary-before-regression product-plus-parametric
minimax rate on the same fitted class](goal). Both hard families and the common
presentation are constructed; no rate or invariant-axis affinity is assumed. -/
lemma source_case2_affine_rate_forχ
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
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : LawInvariantComponents.LawInvariantDirections μ₁ μ₂ μW Phat Qhat γClass αClass d₀ e₀ ct)
    (h_rectangle : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)

    (hWeak : RieszExtensionCalculusRepair.WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ domain, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ domain hWeak hMom χ)
    (hAffine : Assumptions.MixedBiasAffineScore ρ)
    (hKernelMoment : ∀ PQ ∈ model,
      ConditionalFamilySourceDraft.KernelScoreMoment PQ.1 (κ PQ.1) ρ (γ PQ.1))
    (hWeighted : ∀ PQ ∈ model,
      MemLp (γ PQ.1) 2 (trainingMarginal PQ.1 : Measure _) →
      Integrable (fun o => ρ o 0 * α PQ.1 PQ.2 o.1) (PQ.1 : Measure _))
    : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα →
      Assumptions.Case1RadiusOrder εα εγ →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  classical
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
    γClass αClass Γγ Γα valueγ valueα h_owner h_invariant
  have hRectangleNew := commonMain_rectangles μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
  have hMixedNew := commonMain_mixed_curvature μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle χ h_mixed
  have hModulationNew := commonMain_modulation μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle dc h_modulation
  obtain ⟨Cnp,hCnp,hProduct⟩ := source_anchor_case2_affine_product_rate_forχ
    (χ := χ) (κ := κ)
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (d₀ := C.e 0) (d₁ := C.e 1) (e₀ := C.e 2) (e₁ := C.e 3) (dc := dc)
    (r := r) (ct := c) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (b₀ := b₀) (b₁ := b₁) (cmin := cmin) (ξ := ξ) (p0 := C.p0) (q0 := C.q0)
    C.anchor_admissible h_normG h_normK h_normModG h_normModK hDensityNew hNeighborhoodNew
    hC2New hBoundsNew hTaylorNew hChangeNew hTargetNew hHessianNew h_nontrivial h_convex
    h_slice h_representation hDominatedNew hDirectionsNew hInvariantNew
    hRectangleNew hMixedNew h_parametric h_owner h_quantile h_floorConstant hModulationNew hWeak hMom hValues hAffine hKernelMoment hWeighted
  obtain ⟨Cp,hCp,hParam⟩ := parametric_rootn_forχ
    (χ := χ)
    (h_anchor := h_anchor) (h_normG := h_normG) (h_normK := h_normK) (h_convex := h_convex)
    (h_density := ⟨b₀,b₁,h_density⟩) (h_neighborhood := h_neighborhood) (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds) (h_remainder := h_remainder) (h_change := h_change)
    (h_targetC2 := h_targetC2) (h_hessian := h_hessian) (h_parametric := ⟨dc,h_parametric⟩)
    (h_quantile := h_quantile) (h_floorConstant := h_floorConstant) (h_owner := h_owner)
  let Cfinal := min Cnp Cp/2
  have hCfinal : 0 < Cfinal := div_pos (lt_min hCnp hCp) (by norm_num)
  refine ⟨Cfinal,hCfinal,?_⟩
  intro εγ εα hReg hOrder
  obtain ⟨Nnp,hProductN⟩ := hProduct εγ εα hReg hOrder
  obtain ⟨Np,hParamN⟩ := hParam εγ εα (Case1RiskComponents.example_floor_for_parametric cmin εγ εα hReg)
  refine ⟨max Nnp Np,?_⟩
  intro N hNN hN
  have hRP := hProductN N ((le_max_left _ _).trans hNN) hN
  have hRR := hParamN N ((le_max_right _ _).trans hNN) hN
  let u := (εγ N : ℝ)*(εα N : ℝ)
  let v := (Real.sqrt (N : ℝ))⁻¹
  have hu : 0 ≤ u := mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  have hv : 0 ≤ v := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hCombine := Case1RiskComponents.combine_product_and_rootn Cnp Cp u v hu hv
  have hMax : max (ENNReal.ofReal (Cnp*u)) (ENNReal.ofReal (Cp*v)) ≤
      Definitions.CsMinimaxRisk χ N hN ξ ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩
        (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) :=
    max_le (by simpa only [u,mul_assoc] using hRP) (by simpa only [v,div_eq_mul_inv] using hRR)
  change ENNReal.ofReal (Cfinal*(u+v)) ≤ _
  apply (ENNReal.ofReal_le_ofReal hCombine).trans
  rw [ENNReal.ofReal_max]
  exact hMax

end SourceActualAffineCase2Rate

/-! UNCOMPILED SAME-χ MixedMain assembly. The original radius alignment,
clipped regimes, pointwise case split and rate constants are retained. New weak
source front ends derive both gamma/alpha axes with the same value contract. -/
section SourceActualMixedMain
open Filter ProbabilityTheory
open scoped NNReal Topology
open RawCommonVersionsProposal MainRateComponents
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
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)

variable (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Kernel (Z₁ × Z₂) W)

set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- From [the admissible anchor and bounded density](hyp:h_anchor,h_density),
[direction norms and modulation controls](hyp:h_normG,h_normK,h_normModG,h_normModK),
[nontrivial slicing, convex slices and nuisance dependence](hyp:h_nontrivial,h_convex,h_slice),
[the same target's slice identity and dominated derivatives](hyp:h_representation,h_dominated),
[the original nuisance and target regularity](hyp:h_neighborhood,h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change,h_targetC2,h_hessian),
[the actual mixed-bias direction witnesses](hyp:h_directions),
[the selected-version owner](hyp:h_owner), [the quantile and positive floor](hyp:h_quantile,h_floorConstant),
[weak Riesz data and on-domain moment integrability](hyp:hWeak,hMom),
[the same available-class target VALUE definition](hyp:hValues),
[the affine score and actual zero kernel moments](hyp:hAffine,hKernelMoment), and
[the used weighted-intercept integrability at available classes](hyp:hWeighted),
[prove the complete original MixedMain product-plus-parametric lower rate for
all original tolerance regimes on the same fitted candidate classes](goal).
The two source-derived case rates, including their invariant axes and zero-radius
branches, are assembled inside this proof; no rate or affinity conclusion is assumed. -/
theorem source_mixed_main_forχ
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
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
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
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
    (h_directions : SourceMainDirectionsWithLaw μ₁ μ₂ μW model Phat Qhat p q
      normG normK χ γClass αClass true false)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (hWeak : RieszExtensionCalculusRepair.WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ domain, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ domain hWeak hMom χ)
    (hAffine : Assumptions.MixedBiasAffineScore ρ)
    (hKernelMoment : ∀ PQ ∈ model,
      ConditionalFamilySourceDraft.KernelScoreMoment PQ.1 (κ PQ.1) ρ (γ PQ.1))
    (hWeighted : ∀ PQ ∈ model,
      MemLp (γ PQ.1) 2 (trainingMarginal PQ.1 : Measure _) →
      Integrable (fun o => ρ o 0 * α PQ.1 PQ.2 o.1) (PQ.1 : Measure _))
    : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainMixedBiasToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  classical
  obtain ⟨b₀,b₁,hD⟩ := h_density
  obtain ⟨d₀,d₁,e₀,e₁,dc,c,hcc,hDir,hInv,hRect,hMixed,hParam,hMod,_hPure⟩ :=
    sourceMainDirections_bounded_radius μ₁ μ₂ μW model Phat Qhat p q normG normK χ
      γClass αClass true false h_directions ct h_neighborhood.2.1
  have hNeighborhood : Assumptions.RegularityNeighborhood r c L₁ L₂ Lχ₂ Lχ₃ :=
    ⟨h_neighborhood.1,hDir.1,h_neighborhood.2.2⟩
  have hTaylor := MainRateComponents.nuisance_taylor_shrink_ct μ₁ μ₂ μW M model (p Phat) (q Qhat)
    normG normK r c ct Phat valueγ valueα L₂ hcc h_remainder
  have hChange := MainRateComponents.first_change_shrink_ct μ₁ μ₂ μW M model (p Phat) (q Qhat)
    normG normK r c ct Phat valueγ valueα L₁ hcc h_change
  have hHessian := MainRateComponents.target_hessian_shrink_ct μ₁ μ₂ μW M model (p Phat) (q Qhat)
    normG normK r c ct χ Lχ₂ Lχ₃ hcc h_hessian
  obtain ⟨C₁,hC₁,hRate₁⟩ := source_case1_rate_forχ
    (χ := χ) (κ := κ)
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (d₀ := d₀) (d₁ := d₁) (e₀ := e₀) (e₁ := e₁) (dc := dc)
    (r := r) (ct := c) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (b₀ := b₀) (b₁ := b₁) (cmin := cmin) (ξ := ξ)
    h_anchor h_normG h_normK h_normModG h_normModK hD hNeighborhood h_nuisanceC2
    h_nuisanceBounds hTaylor hChange h_targetC2 hHessian h_nontrivial h_convex h_slice
    h_representation h_dominated hDir hInv hRect hMixed hParam
    h_owner h_quantile h_floorConstant (hMod rfl) hWeak hMom hValues
  obtain ⟨C₂,hC₂,hRate₂⟩ := source_case2_affine_rate_forχ
    (χ := χ) (κ := κ)
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (d₀ := d₀) (d₁ := d₁) (e₀ := e₀) (e₁ := e₁) (dc := dc)
    (r := r) (ct := c) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (b₀ := b₀) (b₁ := b₁) (cmin := cmin) (ξ := ξ)
    h_anchor h_normG h_normK h_normModG h_normModK hD hNeighborhood h_nuisanceC2
    h_nuisanceBounds hTaylor hChange h_targetC2 hHessian h_nontrivial h_convex h_slice
    h_representation h_dominated hDir hInv hRect hMixed hParam
    h_owner h_quantile h_floorConstant (hMod rfl) hWeak hMom hValues hAffine hKernelMoment hWeighted
  let C := min C₁ C₂
  have hC : 0 < C := lt_min hC₁ hC₂
  refine ⟨c,hDir.1,C,hC,?_⟩
  intro εγ εα hV hF
  obtain ⟨hReg₁,hOrder₁⟩ := MainRateComponents.clipped_case1_regime cmin εγ εα hV hF
  obtain ⟨hReg₂,hOrder₂⟩ := clipped_case2_nonstrict_regime cmin εγ εα hV hF
  obtain ⟨N₁,hN₁⟩ := hRate₁ (fun N => min (εγ N) (εα N)) εα hReg₁ hOrder₁
  obtain ⟨N₂,hN₂⟩ := hRate₂ εγ (fun N => min (εα N) (εγ N)) hReg₂ hOrder₂
  refine ⟨max N₁ N₂,?_⟩
  intro N hNN hN
  let w := (Real.sqrt (N : ℝ))⁻¹
  have hw : 0 ≤ w := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hRateNonneg : 0 ≤ (εγ N : ℝ)*(εα N : ℝ)+w :=
    add_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) hw
  by_cases hCase : εγ N ≤ εα N
  · have hRisk := hN₁ N ((le_max_left _ _).trans hNN) hN
    have hOrig : ENNReal.ofReal (C₁*((εγ N : ℝ)*(εα N : ℝ)+w)) ≤
        Definitions.CsMinimaxRisk χ N hN ξ ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩
          (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
      simpa only [min_eq_left hCase,w] using hRisk
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left C₁ C₂) hRateNonneg)).trans hOrig
  · have hCase₂ : εα N ≤ εγ N := (lt_of_not_ge hCase).le
    have hRisk := hN₂ N ((le_max_right _ _).trans hNN) hN
    have hOrig : ENNReal.ofReal (C₂*((εγ N : ℝ)*(εα N : ℝ)+w)) ≤
        Definitions.CsMinimaxRisk χ N hN ξ ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩
          (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
      simpa only [min_eq_left hCase₂,w] using hRisk
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right C₁ C₂) hRateNonneg)).trans hOrig


end SourceActualMixedMain

/-! UNCOMPILED source-law facade retaining the ORIGINAL complete owner
contract. The underlying actualχ Main theorem is derived from weak source data;
no arbitrary raw-model closure or weakened-owner Main claim is introduced. -/
section CompleteOwnerGeneralMainLaw
open Filter ProbabilityTheory
open scoped NNReal Topology
open RawCommonVersionsProposal Case1RiskComponents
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
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)

variable (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Kernel (Z₁ × Z₂) W)

set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- From [the admissible anchor and bounded density](hyp:h_anchor,h_density),
[direction norms and modulation controls](hyp:h_normG,h_normK,h_normModG,h_normModK),
[nontrivial slicing, convex slices and nuisance slice dependence](hyp:h_nontrivial,h_convex,h_slice),
[the same actual target's slice identity and dominated derivatives](hyp:h_representation,h_dominated),
[the original nuisance and target regularity](hyp:h_neighborhood,h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change,h_targetC2,h_hessian),
[the complete source direction witnesses](hyp:h_directions),
[the original complete selected-version owner](hyp:h_owner), [the quantile and positive floor](hyp:h_quantile,h_floorConstant),
[the weak Riesz family and on-domain integrability](hyp:hWeak,hMom), and
[the actual target's available-class VALUE definition](hyp:hValues),
[prove the original source-law GeneralMain lower rate with product, squared-regression
and parametric terms, on the same fitted candidate class and radius regimes](goal).
Both case lower rates are constructed from their actual hard laws; no case rate,
axis affinity, raw off-domain moment equality or global population nuisance is assumed. -/
theorem source_general_main_law_forχ
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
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
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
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
    (h_directions : SourceMainDirectionsWithLaw μ₁ μ₂ μW model Phat Qhat p q
      normG normK χ γClass αClass true true)
    (h_owner : SourceOwnerComplete μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (hWeak : RieszExtensionCalculusRepair.WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ domain, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ domain hWeak hMom χ)
    : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  exact source_general_main_forχ
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ)
    (h_anchor := h_anchor)
    (h_normG := h_normG)
    (h_normK := h_normK)
    (h_normModG := h_normModG)
    (h_normModK := h_normModK)
    (h_density := h_density)
    (h_nontrivial := h_nontrivial)
    (h_convex := h_convex)
    (h_slice := h_slice)
    (h_representation := h_representation)
    (h_dominated := h_dominated)
    (h_neighborhood := h_neighborhood)
    (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds)
    (h_remainder := h_remainder)
    (h_change := h_change)
    (h_targetC2 := h_targetC2)
    (h_hessian := h_hessian)
    (h_directions := h_directions)
    (h_owner := h_owner.1)
    (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant)
    (hWeak := hWeak)
    (hMom := hMom)
    (hValues := hValues)

end CompleteOwnerGeneralMainLaw

/-! UNCOMPILED source-law facade retaining the ORIGINAL complete owner
contract. The underlying actualχ Main theorem is derived from weak source data;
no arbitrary raw-model closure or weakened-owner Main claim is introduced. -/
section CompleteOwnerMixedMainLaw
open Filter ProbabilityTheory
open scoped NNReal Topology
open RawCommonVersionsProposal Case1RiskComponents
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
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)

variable (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Kernel (Z₁ × Z₂) W)

set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- From [the admissible anchor and bounded density](hyp:h_anchor,h_density),
[direction norms and modulation controls](hyp:h_normG,h_normK,h_normModG,h_normModK),
[nontrivial slicing, convex slices and nuisance dependence](hyp:h_nontrivial,h_convex,h_slice),
[the same target's slice identity and dominated derivatives](hyp:h_representation,h_dominated),
[the original nuisance and target regularity](hyp:h_neighborhood,h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change,h_targetC2,h_hessian),
[the actual mixed-bias direction witnesses](hyp:h_directions),
[the original complete selected-version owner](hyp:h_owner), [the quantile and positive floor](hyp:h_quantile,h_floorConstant),
[weak Riesz data and on-domain moment integrability](hyp:hWeak,hMom),
[the same available-class target VALUE definition](hyp:hValues),
[the affine score and actual zero kernel moments](hyp:hAffine,hKernelMoment), and
[the used weighted-intercept integrability at available classes](hyp:hWeighted),
[prove the complete source-law MixedMain product-plus-parametric lower rate for
all original tolerance regimes on the same fitted candidate classes](goal).
The two source-derived case rates, including their invariant axes and zero-radius
branches, are assembled inside this proof; no rate or affinity conclusion is assumed. -/
theorem source_mixed_main_law_forχ
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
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
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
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
    (h_directions : SourceMainDirectionsWithLaw μ₁ μ₂ μW model Phat Qhat p q
      normG normK χ γClass αClass true false)
    (h_owner : SourceOwnerComplete μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (hWeak : RieszExtensionCalculusRepair.WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ domain, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ domain hWeak hMom χ)
    (hAffine : Assumptions.MixedBiasAffineScore ρ)
    (hKernelMoment : ∀ PQ ∈ model,
      ConditionalFamilySourceDraft.KernelScoreMoment PQ.1 (κ PQ.1) ρ (γ PQ.1))
    (hWeighted : ∀ PQ ∈ model,
      MemLp (γ PQ.1) 2 (trainingMarginal PQ.1 : Measure _) →
      Integrable (fun o => ρ o 0 * α PQ.1 PQ.2 o.1) (PQ.1 : Measure _))
    : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainMixedBiasToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  exact source_mixed_main_forχ
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ)
    (h_anchor := h_anchor)
    (h_normG := h_normG)
    (h_normK := h_normK)
    (h_normModG := h_normModG)
    (h_normModK := h_normModK)
    (h_density := h_density)
    (h_nontrivial := h_nontrivial)
    (h_convex := h_convex)
    (h_slice := h_slice)
    (h_representation := h_representation)
    (h_dominated := h_dominated)
    (h_neighborhood := h_neighborhood)
    (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds)
    (h_remainder := h_remainder)
    (h_change := h_change)
    (h_targetC2 := h_targetC2)
    (h_hessian := h_hessian)
    (h_directions := h_directions)
    (h_owner := h_owner.1)
    (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant)
    (hWeak := hWeak)
    (hMom := hMom)
    (hValues := hValues)
    (hAffine := hAffine)
    (hKernelMoment := hKernelMoment)
    (hWeighted := hWeighted)

end CompleteOwnerMixedMainLaw

/-! UNCOMPILED intrinsic source-class facade. Existing exact carrier
identities are reused with the SAMEχ. The full owner and its measurable selected
operational encoding are retained; no H-membership or m1 AE-extensionality is used. -/
section CompleteOwnerGeneralMainIntrinsic
open Filter ProbabilityTheory
open scoped NNReal Topology
open RawCommonVersionsProposal Case1RiskComponents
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
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)

variable (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Kernel (Z₁ × Z₂) W)

set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
-- keep: Saved declaration source_general_main_class_forχ retained for earlier
-- verified endpoint/API comparison under the explicit old-proof preservation
-- instruction; no current production caller is claimed.
/-- From [the admissible anchor and bounded density](hyp:h_anchor,h_density),
[direction norms and modulation controls](hyp:h_normG,h_normK,h_normModG,h_normModK),
[nontrivial slicing, convex slices and nuisance slice dependence](hyp:h_nontrivial,h_convex,h_slice),
[the same actual target's slice identity and dominated derivatives](hyp:h_representation,h_dominated),
[the original nuisance and target regularity](hyp:h_neighborhood,h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change,h_targetC2,h_hessian),
[the complete source direction witnesses](hyp:h_directions),
[the original complete selected-version owner](hyp:h_owner), [the quantile and positive floor](hyp:h_quantile,h_floorConstant),
[the weak Riesz family and on-domain integrability](hyp:hWeak,hMom), and
[the actual target's available-class VALUE definition](hyp:hValues),
[prove the original intrinsic-class GeneralMain lower rate with product, squared-regression
and parametric terms, on the same intrinsic fitted candidate class and radius regimes](goal).
Both case lower rates are constructed from their actual hard laws; no case rate,
axis affinity, raw off-domain moment equality or global population nuisance is assumed. -/
theorem source_general_main_class_forχ
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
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
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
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
    (h_directions : SourceMainDirectionsWithLaw μ₁ μ₂ μW model Phat Qhat p q
      normG normK χ γClass αClass true true)
    (h_owner : SourceOwnerComplete μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (hWeak : RieszExtensionCalculusRepair.WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ domain, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ domain hWeak hMom χ)
    : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (LateOwnerSpaceCandidate.classFittedClass (μ₁.prod μ₂) model γClass αClass
              (γClass Phat) (αClass Phat Qhat) (εγ N) (εα N)) := by
  obtain ⟨δ,hδ,C,hC,hRate⟩ := source_general_main_law_forχ
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ)
    (h_anchor := h_anchor)
    (h_normG := h_normG)
    (h_normK := h_normK)
    (h_normModG := h_normModG)
    (h_normModK := h_normModK)
    (h_density := h_density)
    (h_nontrivial := h_nontrivial)
    (h_convex := h_convex)
    (h_slice := h_slice)
    (h_representation := h_representation)
    (h_dominated := h_dominated)
    (h_neighborhood := h_neighborhood)
    (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds)
    (h_remainder := h_remainder)
    (h_change := h_change)
    (h_targetC2 := h_targetC2)
    (h_hessian := h_hessian)
    (h_directions := h_directions)
    (h_owner := h_owner)
    (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant)
    (hWeak := hWeak)
    (hMom := hMom)
    (hValues := hValues)
  refine ⟨δ,hδ,C,hC,?_⟩
  intro εγ εα hVanish hFloor
  obtain ⟨N₀,hN₀⟩ := hRate εγ εα hVanish hFloor
  refine ⟨N₀,?_⟩
  intro N hNN hN
  rw [intrinsic_eq_raw_at_owner_anchor (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW)
    (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat)
    (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα)
    (valueγ := valueγ) (valueα := valueα) h_anchor h_owner (εγ N) (εα N)]
  rw [← strict_eq_norm_at_owner_anchor (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW)
    (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat)
    (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα)
    (valueγ := valueγ) (valueα := valueα) h_anchor h_owner (εγ N) (εα N)]
  exact hN₀ N hNN hN

end CompleteOwnerGeneralMainIntrinsic

/-! UNCOMPILED intrinsic source-class facade. Existing exact carrier
identities are reused with the SAMEχ. The full owner and its measurable selected
operational encoding are retained; no H-membership or m1 AE-extensionality is used. -/
section CompleteOwnerMixedMainIntrinsic
open Filter ProbabilityTheory
open scoped NNReal Topology
open RawCommonVersionsProposal Case1RiskComponents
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
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)

variable (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Kernel (Z₁ × Z₂) W)

set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
-- keep: Saved declaration source_mixed_main_class_forχ retained for earlier verified
-- endpoint/API comparison under the explicit old-proof preservation instruction; no
-- current production caller is claimed.
/-- From [the admissible anchor and bounded density](hyp:h_anchor,h_density),
[direction norms and modulation controls](hyp:h_normG,h_normK,h_normModG,h_normModK),
[nontrivial slicing, convex slices and nuisance dependence](hyp:h_nontrivial,h_convex,h_slice),
[the same target's slice identity and dominated derivatives](hyp:h_representation,h_dominated),
[the original nuisance and target regularity](hyp:h_neighborhood,h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change,h_targetC2,h_hessian),
[the actual mixed-bias direction witnesses](hyp:h_directions),
[the original complete selected-version owner](hyp:h_owner), [the quantile and positive floor](hyp:h_quantile,h_floorConstant),
[weak Riesz data and on-domain moment integrability](hyp:hWeak,hMom),
[the same available-class target VALUE definition](hyp:hValues),
[the affine score and actual zero kernel moments](hyp:hAffine,hKernelMoment), and
[the used weighted-intercept integrability at available classes](hyp:hWeighted),
[prove the complete intrinsic-class MixedMain product-plus-parametric lower rate for
all original tolerance regimes on the same intrinsic fitted candidate classes](goal).
The two source-derived case rates, including their invariant axes and zero-radius
branches, are assembled inside this proof; no rate or affinity conclusion is assumed. -/
theorem source_mixed_main_class_forχ
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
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
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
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
    (h_directions : SourceMainDirectionsWithLaw μ₁ μ₂ μW model Phat Qhat p q
      normG normK χ γClass αClass true false)
    (h_owner : SourceOwnerComplete μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (hWeak : RieszExtensionCalculusRepair.WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ domain, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ domain hWeak hMom χ)
    (hAffine : Assumptions.MixedBiasAffineScore ρ)
    (hKernelMoment : ∀ PQ ∈ model,
      ConditionalFamilySourceDraft.KernelScoreMoment PQ.1 (κ PQ.1) ρ (γ PQ.1))
    (hWeighted : ∀ PQ ∈ model,
      MemLp (γ PQ.1) 2 (trainingMarginal PQ.1 : Measure _) →
      Integrable (fun o => ρ o 0 * α PQ.1 PQ.2 o.1) (PQ.1 : Measure _))
    : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainMixedBiasToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (LateOwnerSpaceCandidate.classFittedClass (μ₁.prod μ₂) model γClass αClass
              (γClass Phat) (αClass Phat Qhat) (εγ N) (εα N)) := by
  obtain ⟨δ,hδ,C,hC,hRate⟩ := source_mixed_main_law_forχ
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ)
    (h_anchor := h_anchor)
    (h_normG := h_normG)
    (h_normK := h_normK)
    (h_normModG := h_normModG)
    (h_normModK := h_normModK)
    (h_density := h_density)
    (h_nontrivial := h_nontrivial)
    (h_convex := h_convex)
    (h_slice := h_slice)
    (h_representation := h_representation)
    (h_dominated := h_dominated)
    (h_neighborhood := h_neighborhood)
    (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds)
    (h_remainder := h_remainder)
    (h_change := h_change)
    (h_targetC2 := h_targetC2)
    (h_hessian := h_hessian)
    (h_directions := h_directions)
    (h_owner := h_owner)
    (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant)
    (hWeak := hWeak)
    (hMom := hMom)
    (hValues := hValues)
    (hAffine := hAffine)
    (hKernelMoment := hKernelMoment)
    (hWeighted := hWeighted)
  refine ⟨δ,hδ,C,hC,?_⟩
  intro εγ εα hVanish hFloor
  obtain ⟨N₀,hN₀⟩ := hRate εγ εα hVanish hFloor
  refine ⟨N₀,?_⟩
  intro N hNN hN
  rw [intrinsic_eq_raw_at_owner_anchor (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW)
    (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat)
    (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα)
    (valueγ := valueγ) (valueα := valueα) h_anchor h_owner (εγ N) (εα N)]
  rw [← strict_eq_norm_at_owner_anchor (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW)
    (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat)
    (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα)
    (valueγ := valueγ) (valueα := valueα) h_anchor h_owner (εγ N) (εα N)]
  exact hN₀ N hNN hN

end CompleteOwnerMixedMainIntrinsic

/-! UNCOMPILED actual law-model MixedMain facade preserving the ORIGINAL
BkOwner1 scope. The chosen-density model equals the source law model; one whole
Main function is transported before applying its dependent semantic inputs. -/
section ActualMixedMainLawModel
open Filter ProbabilityTheory
open scoped NNReal Topology
open RawCommonVersionsProposal
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityTheory.Kernel (Z₁ × Z₂) W)
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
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

local notation "pChosen" => AdmissibleDensityChoices.training μ₁ μ₂ μW M
local notation "qChosen" => AdmissibleDensityChoices.target μ₁ μ₂
local notation "model" => FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (pChosen P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (pChosen P) (qChosen Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
-- keep: Saved declaration source_mixed_main_law_model_forχ retained for earlier
-- verified endpoint/API comparison under the explicit old-proof preservation
-- instruction; no current production caller is claimed.
/-- From [membership of the anchor in the law-defined feasible model](hyp:h_anchor),
[direction norms and modulation controls](hyp:h_normG,h_normK,h_normModG,h_normModK),
[bounded anchor density, nontrivial slicing and convex slices](hyp:h_density,h_nontrivial,h_convex),
[nuisance slice dependence](hyp:h_slice), [the same target's slice identity and dominated derivatives](hyp:h_representation,h_dominated),
[the original nuisance and target regularity](hyp:h_neighborhood,h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change,h_targetC2,h_hessian),
[the source directions and original selected-version owner](hyp:h_directions,h_owner),
[the quantile and positive floor](hyp:h_quantile,h_floorConstant),
[weak Riesz data, on-domain moments and the actual target VALUE definition](hyp:hWeak,hMom,hValues),
[the affine score and actual kernel moments](hyp:hAffine,hKernelMoment), and
[weighted-intercept integrability at available population classes](hyp:hWeighted),
[prove the exact original MixedMain law-model minimax rate with canonical
admissible density choices and the same candidate class](goal).
No complete-owner strengthening, raw-H membership or rate conclusion is added. -/
theorem source_mixed_main_law_model_forχ
    (h_anchor : (Phat,Qhat) ∈ model)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (pChosen
      Phat) (qChosen Qhat))
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (pChosen Phat) (qChosen
      Qhat) normG normK r Φ)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen
      Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_directions : SourceMainDirectionsWithLaw μ₁ μ₂ μW model Phat Qhat pChosen qChosen
      normG normK χ γClass αClass true false)
    (h_owner : Assumptions.SourceBkOwner1AtAnchor μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα pChosen qChosen Phat Qhat)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (hWeak : RieszExtensionCalculusRepair.WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ domain, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ domain hWeak hMom χ)
    (hAffine : Assumptions.MixedBiasAffineScore ρ)
    (hKernelMoment : ∀ PQ ∈ model,
      ConditionalFamilySourceDraft.KernelScoreMoment PQ.1 (κ PQ.1) ρ (γ PQ.1))
    (hWeighted : ∀ PQ ∈ model,
      MemLp (γ PQ.1) 2 (trainingMarginal PQ.1 : Measure _) →
      Integrable (fun o => ρ o 0 * α PQ.1 PQ.2 o.1) (PQ.1 : Measure _))
    : ∃ δ : ℝ, 0 < δ ∧
      ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainMixedBiasToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  have hModel := AdmissibleDensityChoices.selected_model_eq_law_model μ₁ μ₂ μW M coupling
  have hMain := source_mixed_main_forχ
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := pChosen) (q := qChosen) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ)
  rw [hModel] at hMain
  have hSelectedMember : (Phat,Qhat) ∈ feasibleModel μ₁ μ₂ μW M pChosen qChosen coupling := by
    simpa only [hModel] using h_anchor
  have hSelectedAnchor := Case1FeasibilityComponents.feasibleModel_selected_admissible
    μ₁ μ₂ μW M pChosen qChosen coupling Phat Qhat hSelectedMember
  have hAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat
      (pChosen Phat) (qChosen Qhat) := by
    simpa only [hModel] using hSelectedAnchor
  exact hMain hAnchor h_normG h_normK h_normModG h_normModK h_density h_nontrivial h_convex h_slice
    h_representation h_dominated h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder h_change
    h_targetC2 h_hessian h_directions h_owner.1 h_quantile h_floorConstant
    hWeak hMom hValues hAffine hKernelMoment hWeighted

end ActualMixedMainLawModel

end Papers.GeneralFunctional.RieszExtensionTargetBackend

end VerifiedSourceMainOwn16Packet

section ResumedRieszSourceBindings
open MeasureTheory ProbabilityTheory
namespace Papers.GeneralFunctional.RieszExtensionSourceBindings
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- For [the training and target laws](hyp:P,Q), [the moment map and its raw domain](hyp:m₁,H),
[the statistical regression family](hyp:γ), [a continuous extension of the integrated moment](hyp:hExtension),
and [square integrability of the actual regression under this training marginal](hyp:hγ),
[the target evaluates that extension at the actual regression class](goal).
No fitted regression or membership of the true regression in the raw moment domain is required. -/
-- @node: def:cs-target-functional
noncomputable def SourceExtendedCsTargetAtGamma
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (m₁ : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (hExtension : ∃ L : StrongDual ℝ (PopulationL2 P),
      RieszMomentComponents.IsTargetMomentExtension P Q m₁ H L)
    (hγ : MemLp (γ P) 2 (trainingMarginal P : Measure Z)) : ℝ :=
  RieszTrueDomainExtensionRepair.extendedTarget P Q m₁ H hExtension (hγ.toLp (γ P))

/-- For [the law-pair model](hyp:model), [the shared conditional kernels](hyp:κ),
[the regression, auxiliary and representer families](hyp:γ,α,νm),
[the conditional score derivative](hyp:νρ), [the moment and score maps](hyp:m₁,ρ),
[the dense raw moment domain](hyp:H), and [the actual fitted functions](hyp:fits),
[the source Riesz condition combines the continuous-extension core with the existing finite shared-kernel sections at every used scalar argument](goal).
The raw domain constrains moment linearity and extension agreement; it does not require the true regression to belong to that domain. -/
def SourceWeakRieszObjectsOnUsedArguments
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (νρ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (H : Set (Z → ℝ))
    (fits : ProbabilityMeasure (Z × W) → Set (Z → ℝ)) : Prop :=
  RieszExtensionCalculusRepair.WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ H ∧
    Current13SharedPredicateReview.FiniteUsedKernelSections model κ γ ρ fits

/-- For [the law-pair model](hyp:model), [the shared conditional kernels](hyp:κ),
[the regression, auxiliary and moment-representer families](hyp:γ,α,νm),
[the moment and score maps](hyp:m₁,ρ), [the raw moment domain](hyp:H),
and [the used fitted functions](hyp:fits), [the source expectation condition retains exactly the existing absolute-integrability and finite-kernel clauses on those arguments](goal).
Only the expectations in the stated identities and mixed-bias representation are required to be absolutely integrable. -/
def SourceExpectationsWithAffineIntercept
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (H : Set (Z → ℝ))
    (fits : ProbabilityMeasure (Z × W) → Set (Z → ℝ)) : Prop :=
  Current13SharedPredicateReview.SourceExpectationsIntegrableOnUsedArguments
    model κ γ α νm m₁ ρ H fits

end Papers.GeneralFunctional.RieszExtensionSourceBindings
end ResumedRieszSourceBindings

section BkOnlyGeneralMainPacket
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.RieszExtensionTargetBackend
section BkOnlyGeneralMainIntrinsic
open Filter ProbabilityTheory
open scoped NNReal Topology
open RawCommonVersionsProposal Case1RiskComponents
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
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)

variable (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Kernel (Z₁ × Z₂) W)

/-- Given [an admissible anchor](hyp:h_anchor), [the existing selected-version owner](hyp:h_owner),
and [both nuisance error tolerances](hyp:εγ,εα), [the intrinsic fitted class equals
its measurable raw statistical encoding](goal). The proof uses the owner's raw L²
versions and measurability at the admitted operational selectors; it needs no
additional compatible presentations along arbitrary model-law paths. -/
lemma intrinsic_eq_strict_at_bk_anchor
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (εγ εα : ℝ≥0) :
    LateOwnerSpaceCandidate.classFittedClass (μ₁.prod μ₂) model γClass αClass
      (γClass Phat) (αClass Phat Qhat) εγ εα =
      fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) εγ εα := by
  have hChosen (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
      (hPQ : (P,Q) ∈ model) :=
    Case1FeasibilityComponents.feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling P Q hPQ
  have hIntrinsic : LateOwnerSpaceCandidate.classFittedClass (μ₁.prod μ₂) model γClass αClass
      (γClass Phat) (αClass Phat Qhat) εγ εα =
      LateOwnerSpaceCandidate.normFittedClass model γ α (γ Phat) (α Phat Qhat) εγ εα := by
    apply LateOwnerSpaceCandidate.classFittedClass_eq_raw (μ₁.prod μ₂) model γClass αClass
      (γClass Phat) (αClass Phat Qhat) γ α (γ Phat) (α Phat Qhat) εγ εα
    · intro P Q hPQ
      have hMarg := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW P (p P)
        (hChosen P Q hPQ).2.1
      rw [← hMarg.2.2]
      exact withDensity_absolutelyContinuous _ _
    · exact (h_owner.raw Phat Qhat (p Phat) (q Qhat) h_anchor).1
    · exact (h_owner.raw Phat Qhat (p Phat) (q Qhat) h_anchor).2.1
    · intro P Q hPQ
      exact (h_owner.raw P Q (p P) (q Q) (hChosen P Q hPQ)).1
    · intro P Q hPQ
      exact (h_owner.raw P Q (p P) (q Q) (hChosen P Q hPQ)).2.1
  have hStrict : fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) εγ εα =
      LateOwnerSpaceCandidate.normFittedClass model γ α (γ Phat) (α Phat Qhat) εγ εα := by
    have hAnchorMeas := h_owner.selected_measurable Phat Qhat h_anchor
    apply LateOwnerSpaceCandidate.strict_eq_norm_of_measurable model γ α _ _ εγ εα
      hAnchorMeas.1 hAnchorMeas.2
    intro P Q hPQ
    exact h_owner.selected_measurable P Q (hChosen P Q hPQ)
  exact hIntrinsic.trans hStrict.symm

set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- From [the admissible anchor and bounded density](hyp:h_anchor,h_density),
[direction norms and modulation controls](hyp:h_normG,h_normK,h_normModG,h_normModK),
[nontrivial slicing, convex slices and nuisance slice dependence](hyp:h_nontrivial,h_convex,h_slice),
[the same actual target's slice identity and dominated derivatives](hyp:h_representation,h_dominated),
[the original nuisance and target regularity](hyp:h_neighborhood,h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change,h_targetC2,h_hessian),
[the complete source direction witnesses](hyp:h_directions),
[the source selected-version owner](hyp:h_owner), [the quantile and positive floor](hyp:h_quantile,h_floorConstant),
[the weak Riesz family and on-domain integrability](hyp:hWeak,hMom), and
[the actual target's available-class VALUE definition](hyp:hValues),
[prove the original intrinsic-class GeneralMain lower rate with product, squared-regression
and parametric terms, on the same intrinsic fitted candidate class and radius regimes](goal).
Both case lower rates are constructed from their actual hard laws; no case rate,
axis affinity, raw off-domain moment equality or global population nuisance is assumed. -/
-- keep: Legacy source_general_main_class_bk_forχ API; preserve its signature and
-- proof.
-- Canonical Main now uses AELawMain.source_general_main_law_class_ae_forχ with the AE owner.
theorem source_general_main_class_bk_forχ
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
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
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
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
    (h_directions : SourceMainDirectionsWithLaw μ₁ μ₂ μW model Phat Qhat p q
      normG normK χ γClass αClass true true)
    (h_owner : Assumptions.SourceBkOwner1AtAnchor μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα p q Phat Qhat)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (hWeak : RieszExtensionCalculusRepair.WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ domain, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ domain hWeak hMom χ)
    : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (LateOwnerSpaceCandidate.classFittedClass (μ₁.prod μ₂) model γClass αClass
              (γClass Phat) (αClass Phat Qhat) (εγ N) (εα N)) := by
  obtain ⟨δ,hδ,C,hC,hRate⟩ := source_general_main_forχ
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ)
    (h_anchor := h_anchor)
    (h_normG := h_normG)
    (h_normK := h_normK)
    (h_normModG := h_normModG)
    (h_normModK := h_normModK)
    (h_density := h_density)
    (h_nontrivial := h_nontrivial)
    (h_convex := h_convex)
    (h_slice := h_slice)
    (h_representation := h_representation)
    (h_dominated := h_dominated)
    (h_neighborhood := h_neighborhood)
    (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds)
    (h_remainder := h_remainder)
    (h_change := h_change)
    (h_targetC2 := h_targetC2)
    (h_hessian := h_hessian)
    (h_directions := h_directions)
    (h_owner := h_owner.1)
    (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant)
    (hWeak := hWeak)
    (hMom := hMom)
    (hValues := hValues)
  refine ⟨δ,hδ,C,hC,?_⟩
  intro εγ εα hVanish hFloor
  obtain ⟨N₀,hN₀⟩ := hRate εγ εα hVanish hFloor
  refine ⟨N₀,?_⟩
  intro N hNN hN
  rw [intrinsic_eq_strict_at_bk_anchor (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW)
    (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat)
    (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα)
    (valueγ := valueγ) (valueα := valueα) h_anchor h_owner.1 (εγ N) (εα N)]
  exact hN₀ N hNN hN


end BkOnlyGeneralMainIntrinsic
end Papers.GeneralFunctional.RieszExtensionTargetBackend
end BkOnlyGeneralMainPacket

section DisplayedExpectationMainPacket
set_option autoImplicit false
section DisplayedExpectationSourcePackage
open MeasureTheory ProbabilityTheory
namespace Papers.GeneralFunctional.RieszExtensionSourceBindings
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- For [the model and shared kernels](hyp:model,κ), [the nuisance and representer families](hyp:γ,α,νm),
[the moment and score maps](hyp:m₁,ρ), [their raw domain](hyp:H), and [the used fits](hyp:fits),
[the source expectation condition includes every expectation in the displayed identities](goal).
The frozen assumption in structure-agnostic-general.tex, line 236, explicitly includes the
mixed-bias representation. Equation expectation-m2 in first-order-debiasing-general.tex,
lines 224–227, is χ(P,Q) = E_P[ρ(O,0)α(Z;P,Q)] for an affine score; sec_main_proof.tex,
lines 449–452, explicitly calls this equation the mixed-bias representation.
Thus its absolute integrability is an existing source condition, including when
unweighted fibrewise cancellation would otherwise hide an infinite absolute moment. -/
def SourceExpectationsForDisplayedIdentities
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (H : Set (Z → ℝ))
    (fits : ProbabilityMeasure (Z × W) → Set (Z → ℝ)) : Prop :=
  SourceExpectationsWithAffineIntercept model κ γ α νm m₁ ρ H fits ∧
    (Assumptions.MixedBiasAffineScore ρ → ∀ PQ ∈ model,
      Integrable (fun o => ρ o 0 * α PQ.1 PQ.2 o.1) (PQ.1 : Measure (Z × W)))

/-- [The source expectation condition](hyp:hExpected), [the affine score](hyp:hAffine),
and [an admitted law pair](hyp:PQ,hPQ) [supply absolute integrability of the weighted
intercept in the displayed second linear representation](goal). This is a projection
of the explicitly encoded standing condition, not a consequence of conditional cancellation. -/
lemma weighted_intercept_of_displayed_expectations
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (H : Set (Z → ℝ))
    (fits : ProbabilityMeasure (Z × W) → Set (Z → ℝ))
    (hExpected : SourceExpectationsForDisplayedIdentities model κ γ α νm m₁ ρ H fits)
    (hAffine : Assumptions.MixedBiasAffineScore ρ)
    (PQ : ProbabilityMeasure (Z × W) × ProbabilityMeasure Z) (hPQ : PQ ∈ model) :
    Integrable (fun o => ρ o 0 * α PQ.1 PQ.2 o.1) (PQ.1 : Measure (Z × W)) :=
  hExpected.2 hAffine PQ hPQ

end Papers.GeneralFunctional.RieszExtensionSourceBindings
end DisplayedExpectationSourcePackage

open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.RieszExtensionTargetBackend
section MixedMainDisplayedExpectations
open Filter ProbabilityTheory
open scoped NNReal Topology
open RawCommonVersionsProposal
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityTheory.Kernel (Z₁ × Z₂) W)
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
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

local notation "pChosen" => AdmissibleDensityChoices.training μ₁ μ₂ μW M
local notation "qChosen" => AdmissibleDensityChoices.target μ₁ μ₂
local notation "model" => FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (pChosen P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (pChosen P) (qChosen Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
-- keep: Saved declaration source_mixed_main_from_displayed_expectations retained for
-- earlier verified endpoint/API comparison under the explicit old-proof preservation
-- instruction; no current production caller is claimed.
/-- From [membership of the anchor in the law-defined feasible model](hyp:h_anchor),
[direction norms and modulation controls](hyp:h_normG,h_normK,h_normModG,h_normModK),
[bounded anchor density, nontrivial slicing and convex slices](hyp:h_density,h_nontrivial,h_convex),
[nuisance slice dependence](hyp:h_slice), [the same target's slice identity and dominated derivatives](hyp:h_representation,h_dominated),
[the original nuisance and target regularity](hyp:h_neighborhood,h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change,h_targetC2,h_hessian),
[the source directions and original selected-version owner](hyp:h_directions,h_owner),
[the quantile and positive floor](hyp:h_quantile,h_floorConstant),
[weak Riesz data, on-domain moments and the actual target VALUE definition](hyp:hWeak,hMom,hValues),
[the affine score and actual kernel moments](hyp:hAffine,hKernelMoment), and
[the source integrability of all displayed identities, including the affine second representation](hyp:hExpected),
[prove the exact original MixedMain law-model minimax rate with canonical
admissible density choices and the same candidate class](goal).
No complete-owner strengthening, raw-H membership or rate conclusion is added. -/
theorem source_mixed_main_from_displayed_expectations
    (h_anchor : (Phat,Qhat) ∈ model)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (pChosen
      Phat) (qChosen Qhat))
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (pChosen Phat) (qChosen
      Qhat) normG normK r Φ)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen
      Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_directions : SourceMainDirectionsWithLaw μ₁ μ₂ μW model Phat Qhat pChosen qChosen
      normG normK χ γClass αClass true false)
    (h_owner : Assumptions.SourceBkOwner1AtAnchor μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα pChosen qChosen Phat Qhat)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (hWeak : RieszExtensionCalculusRepair.WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ domain, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ domain hWeak hMom χ)
    (hAffine : Assumptions.MixedBiasAffineScore ρ)
    (hKernelMoment : ∀ PQ ∈ model,
      ConditionalFamilySourceDraft.KernelScoreMoment PQ.1 (κ PQ.1) ρ (γ PQ.1))
    (hExpected : RieszExtensionSourceBindings.SourceExpectationsForDisplayedIdentities
      model κ γ α νm m₁ ρ domain (fun _ => (∅ : Set (Z₁ × Z₂ → ℝ))))
    : ∃ δ : ℝ, 0 < δ ∧
      ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainMixedBiasToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  have hWeighted : ∀ PQ ∈ model,
      MemLp (γ PQ.1) 2 (trainingMarginal PQ.1 : Measure _) →
      Integrable (fun o => ρ o 0 * α PQ.1 PQ.2 o.1) (PQ.1 : Measure _) := by
    intro PQ hPQ _hPopulation
    exact RieszExtensionSourceBindings.weighted_intercept_of_displayed_expectations
      model κ γ α νm m₁ ρ domain (fun _ => (∅ : Set (Z₁ × Z₂ → ℝ)))
      hExpected hAffine PQ hPQ

  have hModel := AdmissibleDensityChoices.selected_model_eq_law_model μ₁ μ₂ μW M coupling
  have hMain := source_mixed_main_forχ
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := pChosen) (q := qChosen) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ)
  rw [hModel] at hMain
  have hSelectedMember : (Phat,Qhat) ∈ feasibleModel μ₁ μ₂ μW M pChosen qChosen coupling := by
    simpa only [hModel] using h_anchor
  have hSelectedAnchor := Case1FeasibilityComponents.feasibleModel_selected_admissible
    μ₁ μ₂ μW M pChosen qChosen coupling Phat Qhat hSelectedMember
  have hAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat
      (pChosen Phat) (qChosen Qhat) := by
    simpa only [hModel] using hSelectedAnchor
  exact hMain hAnchor h_normG h_normK h_normModG h_normModK h_density h_nontrivial h_convex h_slice
    h_representation h_dominated h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder h_change
    h_targetC2 h_hessian h_directions h_owner.1 h_quantile h_floorConstant
    hWeak hMom hValues hAffine hKernelMoment hWeighted


end MixedMainDisplayedExpectations
end Papers.GeneralFunctional.RieszExtensionTargetBackend
end DisplayedExpectationMainPacket

section DisplayedExpectationMainPacket
set_option autoImplicit false
section DisplayedExpectationSourcePackage
open MeasureTheory ProbabilityTheory
namespace Papers.GeneralFunctional.RieszExtensionSourceBindings
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- For [the model and shared kernels](hyp:model,κ), [the nuisance and representer families](hyp:γ,α,νm),
[the moment and score maps](hyp:m₁,ρ), [their raw domain](hyp:H), and [the used fits](hyp:fits),
[the source moment condition records the displayed target/Riesz moments and the affine second representation](goal).
The frozen assumption in structure-agnostic-general.tex, line 236, explicitly includes the
mixed-bias representation. Equation expectation-m2 in first-order-debiasing-general.tex,
lines 224–227, is χ(P,Q) = E_P[ρ(O,0)α(Z;P,Q)] for an affine score; sec_main_proof.tex,
lines 449–452, explicitly calls this equation the mixed-bias representation.
Its absolute integrability is therefore an existing source condition. The other
joint clauses concern the displayed on-domain target and representer products;
conditional score definitions use exactly the finite shared-kernel sections.
No unconditional true-score moment or contrast with arbitrary other model laws
is assumed. Actual fitted-score, bias and remainder expectations for the upper
estimator retain their separate stated bounded-fit and moment hypotheses. -/
-- @node: ass:expectations-integrable
def SourceDisplayedMomentConditions
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (H : Set (Z → ℝ))
    (fits : ProbabilityMeasure (Z × W) → Set (Z → ℝ)) : Prop :=
  ((∀ PQ ∈ model, ∀ h ∈ H,
      Integrable (fun z => m₁ z h) (PQ.2 : Measure Z) ∧
      Integrable (fun z => h z * νm PQ.1 PQ.2 z) (trainingMarginal PQ.1 : Measure Z)) ∧
    Current13SharedPredicateReview.FiniteUsedKernelSections model κ γ ρ fits) ∧
    (Assumptions.MixedBiasAffineScore ρ → ∀ PQ ∈ model,
      Integrable (fun o => ρ o 0 * α PQ.1 PQ.2 o.1) (PQ.1 : Measure (Z × W)))

/-- [The source expectation condition](hyp:hExpected), [the affine score](hyp:hAffine),
and [an admitted law pair](hyp:PQ,hPQ) [supply absolute integrability of the weighted
intercept in the displayed second linear representation](goal). This is a projection
of the explicitly encoded standing condition, not a consequence of conditional cancellation. -/
lemma weighted_intercept_of_displayed_moments
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (H : Set (Z → ℝ))
    (fits : ProbabilityMeasure (Z × W) → Set (Z → ℝ))
    (hExpected : SourceDisplayedMomentConditions model κ γ α νm m₁ ρ H fits)
    (hAffine : Assumptions.MixedBiasAffineScore ρ)
    (PQ : ProbabilityMeasure (Z × W) × ProbabilityMeasure Z) (hPQ : PQ ∈ model) :
    Integrable (fun o => ρ o 0 * α PQ.1 PQ.2 o.1) (PQ.1 : Measure (Z × W)) :=
  hExpected.2 hAffine PQ hPQ

end Papers.GeneralFunctional.RieszExtensionSourceBindings
end DisplayedExpectationSourcePackage

open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.RieszExtensionTargetBackend
section MixedMainDisplayedExpectations
open Filter ProbabilityTheory
open scoped NNReal Topology
open RawCommonVersionsProposal
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityTheory.Kernel (Z₁ × Z₂) W)
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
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

local notation "pChosen" => AdmissibleDensityChoices.training μ₁ μ₂ μW M
local notation "qChosen" => AdmissibleDensityChoices.target μ₁ μ₂
local notation "model" => FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (pChosen P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (pChosen P) (qChosen Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- From [membership of the anchor in the law-defined feasible model](hyp:h_anchor),
[direction norms and modulation controls](hyp:h_normG,h_normK,h_normModG,h_normModK),
[bounded anchor density, nontrivial slicing and convex slices](hyp:h_density,h_nontrivial,h_convex),
[nuisance slice dependence](hyp:h_slice), [the same target's slice identity and dominated derivatives](hyp:h_representation,h_dominated),
[the original nuisance and target regularity](hyp:h_neighborhood,h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change,h_targetC2,h_hessian),
[the source directions and original selected-version owner](hyp:h_directions,h_owner),
[the quantile and positive floor](hyp:h_quantile,h_floorConstant),
[weak Riesz data, on-domain moments and the actual target VALUE definition](hyp:hWeak,hMom,hValues),
[the affine score and actual kernel moments](hyp:hAffine,hKernelMoment), and
[the displayed same-law moments, finite conditional sections and affine second representation](hyp:hExpected),
[prove the exact original MixedMain law-model minimax rate with canonical
admissible density choices and the same candidate class](goal).
No complete-owner strengthening, raw-H membership or rate conclusion is added. -/
theorem source_mixed_main_from_displayed_moments
    (h_anchor : (Phat,Qhat) ∈ model)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (pChosen
      Phat) (qChosen Qhat))
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (pChosen Phat) (qChosen
      Qhat) normG normK r Φ)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen
      Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_directions : SourceMainDirectionsWithLaw μ₁ μ₂ μW model Phat Qhat pChosen qChosen
      normG normK χ γClass αClass true false)
    (h_owner : Assumptions.SourceBkOwner1AtAnchor μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα pChosen qChosen Phat Qhat)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (hWeak : RieszExtensionCalculusRepair.WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ domain, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ domain hWeak hMom χ)
    (hAffine : Assumptions.MixedBiasAffineScore ρ)
    (hKernelMoment : ∀ PQ ∈ model,
      ConditionalFamilySourceDraft.KernelScoreMoment PQ.1 (κ PQ.1) ρ (γ PQ.1))
    (hExpected : RieszExtensionSourceBindings.SourceDisplayedMomentConditions
      model κ γ α νm m₁ ρ domain (fun _ => (∅ : Set (Z₁ × Z₂ → ℝ))))
    : ∃ δ : ℝ, 0 < δ ∧
      ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainMixedBiasToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  have hWeighted : ∀ PQ ∈ model,
      MemLp (γ PQ.1) 2 (trainingMarginal PQ.1 : Measure _) →
      Integrable (fun o => ρ o 0 * α PQ.1 PQ.2 o.1) (PQ.1 : Measure _) := by
    intro PQ hPQ _hPopulation
    exact RieszExtensionSourceBindings.weighted_intercept_of_displayed_moments
      model κ γ α νm m₁ ρ domain (fun _ => (∅ : Set (Z₁ × Z₂ → ℝ)))
      hExpected hAffine PQ hPQ

  have hModel := AdmissibleDensityChoices.selected_model_eq_law_model μ₁ μ₂ μW M coupling
  have hMain := source_mixed_main_forχ
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := pChosen) (q := qChosen) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ)
  rw [hModel] at hMain
  have hSelectedMember : (Phat,Qhat) ∈ feasibleModel μ₁ μ₂ μW M pChosen qChosen coupling := by
    simpa only [hModel] using h_anchor
  have hSelectedAnchor := Case1FeasibilityComponents.feasibleModel_selected_admissible
    μ₁ μ₂ μW M pChosen qChosen coupling Phat Qhat hSelectedMember
  have hAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat
      (pChosen Phat) (qChosen Qhat) := by
    simpa only [hModel] using hSelectedAnchor
  exact hMain hAnchor h_normG h_normK h_normModG h_normModK h_density h_nontrivial h_convex h_slice
    h_representation h_dominated h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder h_change
    h_targetC2 h_hessian h_directions h_owner.1 h_quantile h_floorConstant
    hWeak hMom hValues hAffine hKernelMoment hWeighted


end MixedMainDisplayedExpectations
end Papers.GeneralFunctional.RieszExtensionTargetBackend
end DisplayedExpectationMainPacket
