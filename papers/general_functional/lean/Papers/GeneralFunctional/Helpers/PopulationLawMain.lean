module
public import Papers.GeneralFunctional.Helpers.PopulationMainRate
public import Papers.GeneralFunctional.Helpers.PopulationMixedMainRate
public import Papers.GeneralFunctional.Helpers.AdmissibleDensityChoices

/-! Full-law Main rates and source wrappers with full-interval anchor invariance. -/
public section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.PopulationLawMain
open RieszExtensionTargetBackend RawCommonVersionsProposal PopulationModelRestriction

section general
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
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
  (αClass : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P)
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "pChosen" => AdmissibleDensityChoices.training μ₁ μ₂ μW M
local notation "qChosen" => AdmissibleDensityChoices.target μ₁ μ₂
local notation "model" => FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (pChosen P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (pChosen P) (qChosen Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)

variable (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Kernel (Z₁ × Z₂) W)


set_option maxHeartbeats 12000000 in
/-- Assume [the fixed anchor belongs to the full feasible-law model and has bounded canonical densities](hyp:h_anchor,h_density), [direction gauges, their axioms and bounded-modulation bounds](hyp:h_normG,h_normK,h_normModG,h_normModK), [nontrivial slicing and convex integrable slices](hyp:h_nontrivial,h_convex), [the actual target's slice formula and dominated integral differentiation](hyp:h_representation,h_dominated), [positive regularity constants](hyp:h_neighborhood), [nuisance differentiability and derivative, Taylor and change bounds](hyp:h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change), [target differentiability and Hessian controls](hyp:h_targetC2,h_hessian), [the complete population direction package with modulation and nonzero diagonal curvature](hyp:h_directions), [reference regression, population auxiliary and raw fibre version agreement](hyp:h_owner), [the fixed interior quantile and positive floor constant](hyp:h_quantile,h_floorConstant), [weak conditional-kernel Riesz data with finite on-domain moments](hyp:hWeak,hMom), and [the target's available-class extension values](hyp:hValues). Then [fixed positive constants precede all vanishing radius sequences satisfying the original eventual floors, and the eventual positive-sample minimax quantile risk over the full feasible-law population fitted class has the original product-plus-squared-regression-plus-inverse-square-root lower rate](goal). -/
theorem population_general_main_law_forχ
    (h_anchor : (Phat,Qhat) ∈ model)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (pChosen Phat) (qChosen Qhat))
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK r Φ)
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
    (h_directions : PopulationMainDirectionsWithLaw μ₁ μ₂ μW model Phat Qhat pChosen qChosen
      normG normK χ γClass αClass true true)
    (h_owner : PopulationNuisanceVersions.RawOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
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
            (PopulationAlphaClasses.FittedClass (μ₁.prod μ₂) model γClass αClass Phat
              (γClass Phat) (αClass Phat Qhat) (εγ N) (εα N)) := by
  have hModel := AdmissibleDensityChoices.selected_model_eq_law_model μ₁ μ₂ μW M coupling
  have hMain := population_general_main_forχ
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
  exact hMain hAnchor h_normG h_normK h_normModG h_normModK h_density h_nontrivial h_convex
    h_representation h_dominated h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder h_change
    h_targetC2 h_hessian h_directions h_owner h_quantile h_floorConstant hWeak hMom hValues

/-- Assume [the anchor belongs to the full feasible-law model](hyp:h_anchor), [valid training and target direction norms](hyp:h_normG,h_normK), [their bounded-modulation inequalities](hyp:h_normModG,h_normModK), [bounded canonical anchor densities](hyp:h_density), [a nontrivial conditioning space](hyp:h_nontrivial), [convex integrable conditional slices](hyp:h_convex), [a slice-integral target formula](hyp:h_representation), [differentiation under that integral](hyp:h_dominated), and [positive neighborhood constants](hyp:h_neighborhood). Under [twice differentiable nuisance maps with operator certificates](hyp:h_nuisanceC2), [bounded nuisance derivatives](hyp:h_nuisanceBounds), [controlled Taylor remainders](hyp:h_remainder), [controlled changes in first derivatives](hyp:h_change), [twice differentiable target paths with operator certificates](hyp:h_targetC2), [target Hessian bounds](hyp:h_hessian), [source directions with compatible anchor invariance, modulation and nonzero diagonal curvature](hyp:h_directions), [compatible population and raw nuisance versions](hyp:h_owner), [a quantile strictly between one half and one](hyp:h_quantile), [a positive tolerance-floor constant](hyp:h_floorConstant), [weak conditional-kernel Riesz data](hyp:hWeak), [integrable target moments on the domain](hyp:hMom), and [agreement of the target with its extension on available classes](hyp:hValues), [positive constants can be chosen before all vanishing tolerance sequences satisfying the eventual floors, giving an eventual minimax quantile-risk lower bound over the full population fitted class proportional to the tolerance product plus squared regression tolerance plus inverse square root of sample size](goal). -/
theorem source_population_general_main_law_forχ
    (h_anchor : (Phat,Qhat) ∈ model)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (pChosen Phat) (qChosen Qhat))
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK r Φ)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_directions : SourceMainDirectionsAnchorWithLaw μ₁ μ₂ μW M model Phat Qhat pChosen qChosen
      normG normK χ γClass αClass valueγ valueα true true)
    (h_owner : PopulationNuisanceVersions.CompatibleOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα pChosen qChosen Phat Qhat)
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
            (PopulationAlphaClasses.FittedClass (μ₁.prod μ₂) model γClass αClass Phat
              (γClass Phat) (αClass Phat Qhat) (εγ N) (εα N)) := by
  obtain ⟨b₀,b₁,hBounds⟩ := h_density
  have hμν := BumpReferenceComponents.positive_joint_marginal_reference_ac
    (μ₁.prod μ₂) μW Phat (pChosen Phat) hBounds.1
    (hBounds.2.2.2.2.1.mono fun _ h => lt_of_lt_of_le hBounds.2.2.1 h.1)
  have hDirections := sourceMainDirectionsAnchor_to_population μ₁ μ₂ μW M model
    Phat Qhat pChosen qChosen normG normK χ γClass αClass valueγ valueα
    true true hμν h_directions
  exact population_general_main_law_forχ
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ)
    h_anchor h_normG h_normK h_normModG h_normModK ⟨b₀,b₁,hBounds⟩ h_nontrivial h_convex h_representation h_dominated h_neighborhood h_nuisanceC2.1 h_nuisanceBounds h_remainder h_change h_targetC2.1 h_hessian hDirections h_owner.1 h_quantile h_floorConstant hWeak hMom hValues
end general

section mixed
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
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
  (αClass : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P)
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "pChosen" => AdmissibleDensityChoices.training μ₁ μ₂ μW M
local notation "qChosen" => AdmissibleDensityChoices.target μ₁ μ₂
local notation "model" => FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (pChosen P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (pChosen P) (qChosen Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)

variable (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Kernel (Z₁ × Z₂) W)


set_option maxHeartbeats 12000000 in
/-- Assume [full feasible-law anchor membership and bounded canonical densities](hyp:h_anchor,h_density), [direction gauges, their axioms and bounded-modulation inequalities](hyp:h_normG,h_normK,h_normModG,h_normModK), [nontrivial slicing and convex integrable slices](hyp:h_nontrivial,h_convex), [the target slice identity and dominated integral differentiation](hyp:h_representation,h_dominated), [positive regularity constants](hyp:h_neighborhood), [nuisance differentiability and derivative, Taylor and change bounds](hyp:h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change), [target differentiability and Hessian controls](hyp:h_targetC2,h_hessian), [the complete modulated population direction package](hyp:h_directions), [reference regression, population auxiliary and raw fibre version agreement](hyp:h_owner), [the fixed interior quantile and positive floor constant](hyp:h_quantile,h_floorConstant), [weak conditional-kernel Riesz data and finite on-domain moments](hyp:hWeak,hMom), [the actual target's available-class extension values](hyp:hValues), [an affine score](hyp:hAffine), [finite centered conditional score sections](hyp:hKernelMoment), and [finite same-law weighted intercept moments whenever the regression is population-square-integrable](hyp:hWeighted). Then [positive constants are fixed before every vanishing radius sequence satisfying the original eventual floors, and the full feasible-law population fitted class has the original eventual radius-product-plus-inverse-square-root minimax lower rate](goal). -/
theorem population_mixed_main_law_forχ
    (h_anchor : (Phat,Qhat) ∈ model)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (pChosen Phat) (qChosen Qhat))
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK r Φ)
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
    (h_directions : PopulationMainDirectionsWithLaw μ₁ μ₂ μW model Phat Qhat pChosen qChosen
      normG normK χ γClass αClass true false)
    (h_owner : PopulationNuisanceVersions.RawOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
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
            (PopulationAlphaClasses.FittedClass (μ₁.prod μ₂) model γClass αClass Phat
              (γClass Phat) (αClass Phat Qhat) (εγ N) (εα N)) := by
  have hModel := AdmissibleDensityChoices.selected_model_eq_law_model μ₁ μ₂ μW M coupling
  have hMain := population_mixed_main_forχ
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
  exact hMain hAnchor h_normG h_normK h_normModG h_normModK h_density h_nontrivial h_convex
    h_representation h_dominated h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder h_change
    h_targetC2 h_hessian h_directions h_owner h_quantile h_floorConstant hWeak hMom hValues hAffine hKernelMoment hWeighted

set_option maxHeartbeats 12000000 in
/-- Assume [full feasible-law anchor membership and bounded canonical densities](hyp:h_anchor,h_density), [direction gauges, their axioms and bounded-modulation inequalities](hyp:h_normG,h_normK,h_normModG,h_normModK), [nontrivial slicing and convex integrable slices](hyp:h_nontrivial,h_convex), [the target slice identity and dominated integral differentiation](hyp:h_representation,h_dominated), [positive regularity constants](hyp:h_neighborhood), [nuisance differentiability and derivative, Taylor and change bounds](hyp:h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change), [target differentiability and Hessian controls](hyp:h_targetC2,h_hessian), [the complete modulated population direction package](hyp:h_directions), [reference regression, population auxiliary and raw fibre version agreement](hyp:h_owner), [the fixed interior quantile and positive floor constant](hyp:h_quantile,h_floorConstant), [weak conditional-kernel Riesz data and finite on-domain moments](hyp:hWeak,hMom), [the actual target's available-class extension values](hyp:hValues), [an affine score](hyp:hAffine), [finite centered conditional score sections](hyp:hKernelMoment), and [the original displayed-identity moment conditions with their prescribed finite conditional sections](hyp:hExpected). Then [fixed positive constants precede all vanishing radius sequences with the original eventual floors, and the full feasible-law population fitted class has the original eventual radius-product-plus-inverse-square-root minimax lower rate, with the required weighted intercept moment derived internally](goal). -/
theorem population_mixed_main_law_displayed_forχ
    (h_anchor : (Phat,Qhat) ∈ model)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (pChosen Phat) (qChosen Qhat))
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK r Φ)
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
    (h_directions : PopulationMainDirectionsWithLaw μ₁ μ₂ μW model Phat Qhat pChosen qChosen
      normG normK χ γClass αClass true false)
    (h_owner : PopulationNuisanceVersions.RawOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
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
    : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainMixedBiasToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (PopulationAlphaClasses.FittedClass (μ₁.prod μ₂) model γClass αClass Phat
              (γClass Phat) (αClass Phat Qhat) (εγ N) (εα N)) := by
  have hWeighted : ∀ PQ ∈ model,
      MemLp (γ PQ.1) 2 (trainingMarginal PQ.1 : Measure _) →
      Integrable (fun o => ρ o 0 * α PQ.1 PQ.2 o.1) (PQ.1 : Measure _) := by
    intro PQ hPQ _hPopulation
    exact RieszExtensionSourceBindings.weighted_intercept_of_displayed_moments
      model κ γ α νm m₁ ρ domain (fun _ => (∅ : Set (Z₁ × Z₂ → ℝ)))
      hExpected hAffine PQ hPQ
  exact population_mixed_main_law_forχ
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ)
    h_anchor h_normG h_normK h_normModG h_normModK h_density h_nontrivial h_convex
    h_representation h_dominated h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder h_change
    h_targetC2 h_hessian h_directions h_owner h_quantile h_floorConstant hWeak hMom hValues
    hAffine hKernelMoment hWeighted

/-- Suppose [the anchor belongs to the full feasible-law model](hyp:h_anchor), [both direction norms satisfy their axioms](hyp:h_normG,h_normK) and [bounded-modulation inequalities](hyp:h_normModG,h_normModK), [canonical anchor densities are bounded](hyp:h_density), [the conditioning space is nontrivial](hyp:h_nontrivial), [conditional slices form a convex integrable class](hyp:h_convex), and [the target has a slice-integral formula](hyp:h_representation) with [valid differentiation under the integral](hyp:h_dominated). Assume [positive regularity constants](hyp:h_neighborhood), [twice differentiable nuisance maps with operator certificates](hyp:h_nuisanceC2), [bounded nuisance derivatives](hyp:h_nuisanceBounds), [nuisance Taylor bounds](hyp:h_remainder), [first-derivative change bounds](hyp:h_change), [twice differentiable target paths with operator certificates](hyp:h_targetC2), [target Hessian bounds](hyp:h_hessian), [modulated source directions with compatible anchor invariance](hyp:h_directions), [compatible nuisance versions](hyp:h_owner), [a quantile strictly between one half and one](hyp:h_quantile), [a positive tolerance-floor constant](hyp:h_floorConstant), [weak conditional-kernel Riesz data](hyp:hWeak), [integrable on-domain target moments](hyp:hMom), [the target's extension identity on available classes](hyp:hValues), [an affine score](hyp:hAffine), [finite centered conditional score moments](hyp:hKernelMoment), and [the displayed moment identities with their finite conditional sections](hyp:hExpected). Then [positive constants chosen before the tolerance sequences give, for every vanishing pair satisfying the eventual mixed-bias floors, an eventual minimax quantile-risk lower bound over the full population fitted class proportional to the tolerance product plus inverse square root of sample size](goal). -/
theorem source_population_mixed_main_law_displayed_forχ
    (h_anchor : (Phat,Qhat) ∈ model)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (pChosen Phat) (qChosen Qhat))
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK r Φ)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_directions : SourceMainDirectionsAnchorWithLaw μ₁ μ₂ μW M model Phat Qhat pChosen qChosen
      normG normK χ γClass αClass valueγ valueα true false)
    (h_owner : PopulationNuisanceVersions.CompatibleOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα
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
    : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainMixedBiasToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (PopulationAlphaClasses.FittedClass (μ₁.prod μ₂) model γClass αClass Phat
              (γClass Phat) (αClass Phat Qhat) (εγ N) (εα N)) := by
  obtain ⟨b₀,b₁,hBounds⟩ := h_density
  have hμν := BumpReferenceComponents.positive_joint_marginal_reference_ac
    (μ₁.prod μ₂) μW Phat (pChosen Phat) hBounds.1
    (hBounds.2.2.2.2.1.mono fun _ h => lt_of_lt_of_le hBounds.2.2.1 h.1)
  have hDirections := sourceMainDirectionsAnchor_to_population μ₁ μ₂ μW M model
    Phat Qhat pChosen qChosen normG normK χ γClass αClass valueγ valueα
    true false hμν h_directions
  exact population_mixed_main_law_displayed_forχ
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ)
    h_anchor h_normG h_normK h_normModG h_normModK ⟨b₀,b₁,hBounds⟩ h_nontrivial h_convex h_representation h_dominated h_neighborhood h_nuisanceC2.1 h_nuisanceBounds h_remainder h_change h_targetC2.1 h_hessian hDirections h_owner.1 h_quantile h_floorConstant hWeak hMom hValues hAffine hKernelMoment hExpected
namespace Physical

/-- Assume [the physical nuisance families represent their regression reference and auxiliary population classes](hyp:h_versions), [the anchor belongs to the full feasible-law model](hyp:h_anchor), [valid direction norms](hyp:h_normG,h_normK), [bounded-modulation norm inequalities](hyp:h_normModG,h_normModK), [bounded canonical anchor densities](hyp:h_density), [a nontrivial conditioning space](hyp:h_nontrivial), [convex integrable conditional slices](hyp:h_convex), [a slice-integral target representation](hyp:h_representation), and [valid integral differentiation](hyp:h_dominated). Under [positive regularity constants](hyp:h_neighborhood), [twice differentiable nuisance maps with operator certificates](hyp:h_nuisanceC2), [bounded nuisance derivatives](hyp:h_nuisanceBounds), [controlled nuisance Taylor remainders](hyp:h_remainder), [controlled first-derivative changes](hyp:h_change), [twice differentiable target paths with operator certificates](hyp:h_targetC2), [target Hessian bounds](hyp:h_hessian), [physical source directions with anchor invariance, modulation and nonzero diagonal curvature](hyp:h_directions), [a compatible nuisance owner](hyp:h_owner), [a quantile strictly between one half and one](hyp:h_quantile), [a positive tolerance-floor constant](hyp:h_floorConstant), [weak conditional-kernel Riesz data for the physical nuisances](hyp:hWeak), [integrable on-domain target moments](hyp:hMom), and [the target's extension values on available physical regression classes](hyp:hValues), [positive constants fixed before all vanishing tolerance sequences satisfying the eventual floors yield an eventual minimax quantile-risk lower bound on the full population fitted class proportional to the tolerance product plus squared regression tolerance plus inverse square root of sample size](goal). -/
-- @node: thm:main
theorem source_population_general_main_law_forχ
    (γRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
    (αRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (h_versions : PhysicalSource.NuisanceVersions (μ₁.prod μ₂) model γClass αClass γRaw αRaw)
    (h_anchor : (Phat,Qhat) ∈ model)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (pChosen Phat) (qChosen Qhat))
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK r Φ)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_directions : SourceMainDirectionsPhysicalWithLaw μ₁ μ₂ μW model Phat Qhat pChosen qChosen
      normG normK χ γRaw αRaw true true)
    (h_owner : PopulationNuisanceVersions.CompatibleOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα pChosen qChosen Phat Qhat)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (hWeak : RieszExtensionCalculusRepair.WeakFixedKernelRieszObjects model κ γRaw αRaw νm νρ m₁ ρ domain)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ domain, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γRaw αRaw νm νρ m₁ ρ domain hWeak hMom χ)
    : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (PopulationAlphaClasses.FittedClass (μ₁.prod μ₂) model γClass αClass Phat
              (γClass Phat) (αClass Phat Qhat) (εγ N) (εα N)) := by
  have hSelected (A B) (hAB : (A,B) ∈ model) :
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model A B (pChosen A) (qChosen B) := by
    have hAd := Case1FeasibilityComponents.feasibleModel_selected_admissible
      μ₁ μ₂ μW M pChosen qChosen coupling A B
      (by rwa [AdmissibleDensityChoices.selected_model_eq_law_model])
    simpa only [AdmissibleDensityChoices.selected_model_eq_law_model] using hAd
  have hAC (A B) (hAB : (A,B) ∈ model) :
      (trainingMarginal A : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂ := by
    have hMarg := GeneralUpperBiasComponents.marginal_represents
      (μ₁.prod μ₂) μW A (pChosen A) (hSelected A B hAB).2.1
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hAgree (A B) (hAB : (A,B) ∈ model) :
      γRaw A =ᵐ[(trainingMarginal A : Measure _)] γ A ∧
      αRaw A B =ᵐ[(trainingMarginal A : Measure _)] α A B := by
    have hOwn := h_owner.1 A B _ _ (hSelected A B hAB)
    have hPhys := h_versions A B hAB
    exact ⟨(selectedVersions_ae_eq (γClass A) _ _ hPhys.1 hOwn.1).filter_mono (hAC A B hAB).ae_le,
      selectedVersions_ae_eq (αClass A B) _ _ hPhys.2 hOwn.2.1⟩
  have hWeakSelected :
      RieszExtensionCalculusRepair.WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain := by
    intro AB hAB
    obtain ⟨hCore,hMarkov,hDisint,hScore⟩ := hWeak AB hAB
    have hEq := hAgree AB.1 AB.2 hAB
    refine ⟨{ hCore with auxiliary_quotient := hEq.2.symm.trans hCore.auxiliary_quotient },
      hMarkov,hDisint,?_⟩
    filter_upwards [hScore,hEq.1] with z hz heq
    simpa only [← heq] using hz
  have hValuesSelected : EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ domain
      hWeakSelected hMom χ := by
    intro A B hAB hg
    have heq := (hAgree A B hAB).1
    have hgRaw := (memLp_congr_ae heq).mpr hg
    have hClass := hgRaw.toLp_congr hg heq
    have hv := hValues A B hAB hgRaw
    simpa only [hClass] using hv
  obtain ⟨b₀,b₁,hBounds⟩ := h_density
  have hRef := BumpReferenceComponents.positive_joint_marginal_reference_ac
    (μ₁.prod μ₂) μW Phat (pChosen Phat) hBounds.1
    (hBounds.2.2.2.2.1.mono fun _ hz => lt_of_lt_of_le hBounds.2.2.1 hz.1)
  have hDirections := sourceMainDirectionsPhysical_to_population μ₁ μ₂ μW model Phat Qhat
    pChosen qChosen normG normK χ γClass αClass γRaw αRaw true true
    h_anchor h_versions hRef hAC h_directions
  exact PopulationLawMain.population_general_main_law_forχ
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK)
    (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain)
    (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα)
    (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct)
    (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ)
    h_anchor h_normG h_normK h_normModG h_normModK ⟨b₀,b₁,hBounds⟩ h_nontrivial h_convex
    h_representation h_dominated h_neighborhood h_nuisanceC2.1 h_nuisanceBounds h_remainder
    h_change h_targetC2.1 h_hessian hDirections h_owner.1 h_quantile h_floorConstant
    hWeakSelected hMom hValuesSelected

/-- Suppose [the physical nuisance functions represent the reference regression and population auxiliary classes](hyp:h_versions), [the anchor lies in the full feasible-law model](hyp:h_anchor), [the direction norms obey their axioms](hyp:h_normG,h_normK) and [bounded-modulation bounds](hyp:h_normModG,h_normModK), [the canonical anchor densities are bounded](hyp:h_density), [conditioning is nontrivial](hyp:h_nontrivial), [the slice class is convex and integrable](hyp:h_convex), and [the target has a slice-integral formula](hyp:h_representation) admitting [differentiation under the integral](hyp:h_dominated). Assume [positive neighborhood constants](hyp:h_neighborhood), [twice differentiable nuisance maps with operator certificates](hyp:h_nuisanceC2), [bounded nuisance derivatives](hyp:h_nuisanceBounds), [nuisance Taylor remainder bounds](hyp:h_remainder), [first-derivative change bounds](hyp:h_change), [twice differentiable target paths with operator certificates](hyp:h_targetC2), [target Hessian bounds](hyp:h_hessian), [modulated physical source directions with direct anchor invariance](hyp:h_directions), [compatible nuisance versions](hyp:h_owner), [a quantile strictly between one half and one](hyp:h_quantile), [a positive tolerance-floor constant](hyp:h_floorConstant), [weak conditional-kernel Riesz data for those physical functions](hyp:hWeak), [finite on-domain target moments](hyp:hMom), [the target's extension identity on available regression classes](hyp:hValues), [an affine score](hyp:hAffine), [finite centered conditional score moments](hyp:hKernelMoment), and [the displayed moment conditions for the physical nuisances](hyp:hExpected). Then [positive constants chosen before all vanishing tolerance sequences satisfying the eventual mixed-bias floors give an eventual minimax quantile-risk lower bound over the full population fitted class proportional to the tolerance product plus inverse square root of sample size](goal). -/
-- @node: thm:main-mixed-bias
theorem source_population_mixed_main_law_displayed_forχ
    (γRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
    (αRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (h_versions : PhysicalSource.NuisanceVersions (μ₁.prod μ₂) model γClass αClass γRaw αRaw)
    (h_anchor : (Phat,Qhat) ∈ model)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (pChosen Phat) (qChosen Qhat))
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK r Φ)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_directions : SourceMainDirectionsPhysicalWithLaw μ₁ μ₂ μW model Phat Qhat pChosen qChosen
      normG normK χ γRaw αRaw true false)
    (h_owner : PopulationNuisanceVersions.CompatibleOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα pChosen qChosen Phat Qhat)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (hWeak : RieszExtensionCalculusRepair.WeakFixedKernelRieszObjects model κ γRaw αRaw νm νρ m₁ ρ domain)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ domain, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γRaw αRaw νm νρ m₁ ρ domain hWeak hMom χ)
    (hAffine : Assumptions.MixedBiasAffineScore ρ)
    (hKernelMoment : ∀ PQ ∈ model,
      ConditionalFamilySourceDraft.KernelScoreMoment PQ.1 (κ PQ.1) ρ (γRaw PQ.1))
    (hExpected : RieszExtensionSourceBindings.SourceDisplayedMomentConditions
      model κ γRaw αRaw νm m₁ ρ domain (fun _ => (∅ : Set (Z₁ × Z₂ → ℝ))))
    : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainMixedBiasToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (PopulationAlphaClasses.FittedClass (μ₁.prod μ₂) model γClass αClass Phat
              (γClass Phat) (αClass Phat Qhat) (εγ N) (εα N)) := by
  have hSelected (A B) (hAB : (A,B) ∈ model) :
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model A B (pChosen A) (qChosen B) := by
    have hAd := Case1FeasibilityComponents.feasibleModel_selected_admissible
      μ₁ μ₂ μW M pChosen qChosen coupling A B
      (by rwa [AdmissibleDensityChoices.selected_model_eq_law_model])
    simpa only [AdmissibleDensityChoices.selected_model_eq_law_model] using hAd
  have hAC (A B) (hAB : (A,B) ∈ model) :
      (trainingMarginal A : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂ := by
    have hMarg := GeneralUpperBiasComponents.marginal_represents
      (μ₁.prod μ₂) μW A (pChosen A) (hSelected A B hAB).2.1
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hAgree (A B) (hAB : (A,B) ∈ model) :
      γRaw A =ᵐ[(trainingMarginal A : Measure _)] γ A ∧
      αRaw A B =ᵐ[(trainingMarginal A : Measure _)] α A B := by
    have hOwn := h_owner.1 A B _ _ (hSelected A B hAB)
    have hPhys := h_versions A B hAB
    exact ⟨(selectedVersions_ae_eq (γClass A) _ _ hPhys.1 hOwn.1).filter_mono (hAC A B hAB).ae_le,
      selectedVersions_ae_eq (αClass A B) _ _ hPhys.2 hOwn.2.1⟩
  have hWeakSelected :
      RieszExtensionCalculusRepair.WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain := by
    intro AB hAB
    obtain ⟨hCore,hMarkov,hDisint,hScore⟩ := hWeak AB hAB
    have hEq := hAgree AB.1 AB.2 hAB
    refine ⟨{ hCore with auxiliary_quotient := hEq.2.symm.trans hCore.auxiliary_quotient },
      hMarkov,hDisint,?_⟩
    filter_upwards [hScore,hEq.1] with z hz heq
    simpa only [← heq] using hz
  have hValuesSelected : EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ domain
      hWeakSelected hMom χ := by
    intro A B hAB hg
    have heq := (hAgree A B hAB).1
    have hgRaw := (memLp_congr_ae heq).mpr hg
    have hClass := hgRaw.toLp_congr hg heq
    have hv := hValues A B hAB hgRaw
    simpa only [hClass] using hv
  have hKernelSelected : ∀ PQ ∈ model,
      ConditionalFamilySourceDraft.KernelScoreMoment PQ.1 (κ PQ.1) ρ (γ PQ.1) := by
    intro PQ hPQ
    obtain ⟨hConditional,hSections⟩ := hKernelMoment PQ hPQ
    refine ⟨hConditional, ?_⟩
    filter_upwards [hSections, (hAgree PQ.1 PQ.2 hPQ).1] with z hz heq
    simpa only [← heq] using hz
  have hWeightedSelected : ∀ PQ ∈ model,
      MemLp (γ PQ.1) 2 (trainingMarginal PQ.1 : Measure _) →
      Integrable (fun o => ρ o 0 * α PQ.1 PQ.2 o.1) (PQ.1 : Measure _) := by
    intro PQ hPQ _
    have hWeighted := hExpected.2 hAffine PQ hPQ
    have hPull := ae_of_ae_map measurable_fst.aemeasurable (hAgree PQ.1 PQ.2 hPQ).2
    apply hWeighted.congr
    filter_upwards [hPull] with o ho
    exact congrArg (fun a => ρ o 0 * a) ho
  obtain ⟨b₀,b₁,hBounds⟩ := h_density
  have hRef := BumpReferenceComponents.positive_joint_marginal_reference_ac
    (μ₁.prod μ₂) μW Phat (pChosen Phat) hBounds.1
    (hBounds.2.2.2.2.1.mono fun _ hz => lt_of_lt_of_le hBounds.2.2.1 hz.1)
  have hDirections := sourceMainDirectionsPhysical_to_population μ₁ μ₂ μW model Phat Qhat
    pChosen qChosen normG normK χ γClass αClass γRaw αRaw true false
    h_anchor h_versions hRef hAC h_directions
  exact PopulationLawMain.population_mixed_main_law_forχ
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK)
    (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain)
    (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα)
    (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct)
    (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ)
    h_anchor h_normG h_normK h_normModG h_normModK ⟨b₀,b₁,hBounds⟩ h_nontrivial h_convex
    h_representation h_dominated h_neighborhood h_nuisanceC2.1 h_nuisanceBounds h_remainder
    h_change h_targetC2.1 h_hessian hDirections h_owner.1 h_quantile h_floorConstant
    hWeakSelected hMom hValuesSelected hAffine hKernelSelected hWeightedSelected

end Physical

end mixed
end Papers.GeneralFunctional.PopulationLawMain
