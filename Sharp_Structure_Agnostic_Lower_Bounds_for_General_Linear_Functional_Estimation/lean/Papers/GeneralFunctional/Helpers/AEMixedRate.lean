module

public import Papers.GeneralFunctional.Helpers.AEAffineAxis
public import Papers.GeneralFunctional.Helpers.AEAffineProduct
public import Papers.GeneralFunctional.Helpers.AECase1SourceRate
public import Papers.GeneralFunctional.Helpers.AEParametricRate

/-! Source mixed-bias lower rate with almost-everywhere nuisance versions.
The existing original-rate merge and all eventual sample regimes are retained. -/

@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.AEMixedRate
open RieszExtensionTargetBackend

section Port0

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
    (h_owner : AENuisanceVersions.RawOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα)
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
            (LateOwnerSpaceCandidate.normFittedClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  apply AEAffineProduct.anchor_case2_affine_product_risk_of_axis_affine_forχ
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
  obtain ⟨A,D,hAffineAxis⟩ := AEAffineAxis.source_alpha_axis_affine_for_partitions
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

end Port0

section Port1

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
    (h_owner : AENuisanceVersions.RawOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα)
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
            (LateOwnerSpaceCandidate.normFittedClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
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
  have hInvariantNew := AERawInvariance.commonMain_raw_invariance μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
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
  obtain ⟨Cp,hCp,hParam⟩ := AEParametricRate.parametric_rootn_forχ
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
        (LateOwnerSpaceCandidate.normFittedClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) :=
    max_le (by simpa only [u,mul_assoc] using hRP) (by simpa only [v,div_eq_mul_inv] using hRR)
  change ENNReal.ofReal (Cfinal*(u+v)) ≤ _
  apply (ENNReal.ofReal_le_ofReal hCombine).trans
  rw [ENNReal.ofReal_max]
  exact hMax

end Port1

section Port2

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
    (h_owner : AENuisanceVersions.RawOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα)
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
            (LateOwnerSpaceCandidate.normFittedClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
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
  obtain ⟨C₁,hC₁,hRate₁⟩ := AECase1SourceRate.source_case1_rate_forχ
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
          (LateOwnerSpaceCandidate.normFittedClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
      simpa only [min_eq_left hCase,w] using hRisk
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left C₁ C₂) hRateNonneg)).trans hOrig
  · have hCase₂ : εα N ≤ εγ N := (lt_of_not_ge hCase).le
    have hRisk := hN₂ N ((le_max_right _ _).trans hNN) hN
    have hOrig : ENNReal.ofReal (C₂*((εγ N : ℝ)*(εα N : ℝ)+w)) ≤
        Definitions.CsMinimaxRisk χ N hN ξ ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩
          (LateOwnerSpaceCandidate.normFittedClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
      simpa only [min_eq_left hCase₂,w] using hRisk
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right C₁ C₂) hRateNonneg)).trans hOrig

end Port2

end Papers.GeneralFunctional.AEMixedRate
