module

public import Papers.GeneralFunctional.Helpers.AECase1SourceRate
public import Papers.GeneralFunctional.Helpers.AEGeneralRate
public import Papers.GeneralFunctional.Helpers.AdmissibleDensityChoices

/-! Supporting rates on the full feasible-law model and intrinsic L2 candidate class. -/

@[expose] public section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.LawClassCaseRates
open RieszExtensionTargetBackend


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
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

local notation "pChosen" => AdmissibleDensityChoices.training μ₁ μ₂ μW M
local notation "qChosen" => AdmissibleDensityChoices.target μ₁ μ₂
local notation "model" => FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (pChosen P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (pChosen P) (qChosen Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)



variable (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)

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
-- keep: Earlier arbitrary-target Case1 law-class lower-rate assembly retained as a
-- compatibility endpoint.
lemma source_case1_rate_forχ_law_class
    (h_anchor : (Phat,Qhat) ∈ model)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (pChosen Phat) (qChosen Qhat) b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat pChosen qChosen normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : LawInvariantComponents.LawInvariantDirections μ₁ μ₂ μW Phat Qhat γClass αClass d₀ e₀ ct)
    (h_rectangle : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat pChosen qChosen normG
      normK χ dc)
    (h_owner : AENuisanceVersions.RawOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα)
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
            (LateOwnerSpaceCandidate.classFittedClass (μ₁.prod μ₂) model γClass αClass
              (γClass Phat) (αClass Phat Qhat) (εγ N) (εα N)) := by
  have hModel := AdmissibleDensityChoices.selected_model_eq_law_model μ₁ μ₂ μW M coupling
  have hSelected (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
      (hPQ : (P,Q) ∈ model) :
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q (pChosen P) (qChosen Q) := by
    have hm : (P,Q) ∈ feasibleModel μ₁ μ₂ μW M pChosen qChosen coupling := by
      simpa only [hModel] using hPQ
    simpa only [hModel] using Case1FeasibilityComponents.feasibleModel_selected_admissible
      μ₁ μ₂ μW M pChosen qChosen coupling P Q hm
  have hAC (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
      (hPQ : (P,Q) ∈ model) : (trainingMarginal P : Measure _) ≪ μ₁.prod μ₂ := by
    have hMarg := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW P (pChosen P)
      (hSelected P Q hPQ).2.1
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hClassEq (εγ εα : ℝ≥0) := AENuisanceVersions.intrinsic_eq_norm_of_raw_owner
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) («model» := model)
    (p := pChosen) (q := qChosen) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα)
    h_owner Phat Qhat (hSelected Phat Qhat h_anchor) hSelected hAC εγ εα
  have hRate := AECase1SourceRate.source_case1_rate_forχ
    (p := pChosen) (q := qChosen) (μ₁ := μ₁) (μ₂ := μ₂)
    (μW := μW) (M := M) (coupling := coupling) (Phat := Phat)
    (Qhat := Qhat) (normG := normG) (normK := normK) (γClass := γClass)
    (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ)
    (valueα := valueα) (Φ := Φ) (d₀ := d₀) (d₁ := d₁)
    (e₀ := e₀) (e₁ := e₁) (dc := dc) (r := r)
    (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂)
    (Lχ₃ := Lχ₃) (b₀ := b₀) (b₁ := b₁) (cmin := cmin)
    (ξ := ξ) (χ := χ) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (κ := κ)
  rw [hModel] at hRate
  have hBound := hRate
    (hSelected Phat Qhat h_anchor) h_normG h_normK h_normModG h_normModK h_density
    h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder h_change h_targetC2
    h_hessian h_nontrivial h_convex h_slice h_representation h_dominated
    h_directions h_invariant h_rectangle h_mixed h_parametric h_owner
    h_quantile h_floorConstant h_modulation hWeak hMom hValues
  simpa only [← hClassEq] using hBound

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
rate on the intrinsic fitted class over the full feasible-law model without an ordering restriction](goal).
Actual common raw presentations and their owner transfers are constructed;
no raw-Riesz membership or supplied rate conclusion is used. -/
-- keep: Earlier no-order Case2 law-class lower-rate assembly retained with its
-- distinct public construction interface.
lemma source_case2_no_order_rate_forχ_law_class
    (h_anchor : (Phat,Qhat) ∈ model)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (pChosen Phat) (qChosen Qhat) b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat pChosen qChosen normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : LawInvariantComponents.LawInvariantDirections μ₁ μ₂ μW Phat Qhat γClass αClass d₀ e₀ ct)
    (h_rectangle : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat pChosen qChosen normG
      normK χ dc)
    (h_owner : AENuisanceVersions.RawOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα)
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
            (LateOwnerSpaceCandidate.classFittedClass (μ₁.prod μ₂) model γClass αClass
              (γClass Phat) (αClass Phat Qhat) (εγ N) (εα N)) := by
  have hModel := AdmissibleDensityChoices.selected_model_eq_law_model μ₁ μ₂ μW M coupling
  have hSelected (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
      (hPQ : (P,Q) ∈ model) :
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q (pChosen P) (qChosen Q) := by
    have hm : (P,Q) ∈ feasibleModel μ₁ μ₂ μW M pChosen qChosen coupling := by
      simpa only [hModel] using hPQ
    simpa only [hModel] using Case1FeasibilityComponents.feasibleModel_selected_admissible
      μ₁ μ₂ μW M pChosen qChosen coupling P Q hm
  have hAC (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
      (hPQ : (P,Q) ∈ model) : (trainingMarginal P : Measure _) ≪ μ₁.prod μ₂ := by
    have hMarg := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW P (pChosen P)
      (hSelected P Q hPQ).2.1
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hClassEq (εγ εα : ℝ≥0) := AENuisanceVersions.intrinsic_eq_norm_of_raw_owner
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) («model» := model)
    (p := pChosen) (q := qChosen) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα)
    h_owner Phat Qhat (hSelected Phat Qhat h_anchor) hSelected hAC εγ εα
  have hRate := AEGeneralRate.source_case2_no_order_rate_forχ
    (p := pChosen) (q := qChosen) (μ₁ := μ₁) (μ₂ := μ₂)
    (μW := μW) (M := M) (coupling := coupling) (Phat := Phat)
    (Qhat := Qhat) (normG := normG) (normK := normK) (γClass := γClass)
    (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ)
    (valueα := valueα) (Φ := Φ) (d₀ := d₀) (d₁ := d₁)
    (e₀ := e₀) (e₁ := e₁) (dc := dc) (r := r)
    (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂)
    (Lχ₃ := Lχ₃) (b₀ := b₀) (b₁ := b₁) (cmin := cmin)
    (ξ := ξ) (χ := χ)
  rw [hModel] at hRate
  have hBound := hRate
    (hSelected Phat Qhat h_anchor) h_normG h_normK h_normModG h_normModK h_density
    h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder h_change h_targetC2
    h_hessian h_nontrivial h_convex h_slice h_representation h_dominated
    h_directions h_invariant h_rectangle h_mixed h_parametric h_owner
    h_quantile h_floorConstant h_modulation hpure
  simpa only [← hClassEq] using hBound

end Papers.GeneralFunctional.LawClassCaseRates
