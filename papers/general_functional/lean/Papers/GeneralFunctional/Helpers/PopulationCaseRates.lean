module
public import Papers.GeneralFunctional.Helpers.PopulationCase1Reduction
public import Papers.GeneralFunctional.Helpers.PopulationCase2Reduction
public import Papers.GeneralFunctional.Helpers.RadiusOrderReadings

/-! The two case rates retain the full population fitted class and source anchor invariance. -/
public section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.PopulationCaseRates
open RieszExtensionTargetBackend RawCommonVersionsProposal PopulationModelRestriction
section
-- @env: S3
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
  (αClass : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) → PopulationL2
    P)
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



/-- Assume [the anchor is in the model](hyp:h_anchor), [valid training and target direction norms](hyp:h_normG,h_normK) with [bounded-modulation inequalities](hyp:h_normModG,h_normModK), [bounded anchor densities](hyp:h_density), [a nontrivial conditioning space](hyp:h_nontrivial), [convex integrable conditional slices](hyp:h_convex), [a slice-integral target representation](hyp:h_representation), [differentiation under its integral](hyp:h_dominated), and [positive regularity constants](hyp:h_neighborhood). Under [twice differentiable nuisance maps with operator certificates](hyp:h_nuisanceC2), [bounded nuisance derivatives](hyp:h_nuisanceBounds), [nuisance Taylor remainder bounds](hyp:h_remainder), [bounds on changes in first derivatives](hyp:h_change), [twice differentiable target paths with operator certificates](hyp:h_targetC2), [target Hessian bounds](hyp:h_hessian), [the modulated Case 1 source direction package with fixed-anchor invariance](hyp:h_directions), [compatible raw and population nuisance versions](hyp:h_owner), [a quantile strictly between one half and one](hyp:h_quantile), [a positive tolerance-floor constant](hyp:h_floorConstant), [weak conditional-kernel Riesz objects](hyp:hWeak), [integrable target moments on the function domain](hyp:hMom), and [agreement of the target with its extension on available regression classes](hyp:hValues), [a positive constant, fixed before the tolerance sequences, lower-bounds the eventual minimax quantile risk on the full population fitted class by that constant times the sum of the tolerance product and inverse square root of sample size, whenever the radius regime and Case 1 radius ordering hold](goal). -/
-- @node: lem:case1-asymptotic-separation
lemma population_case1_rate_law_forχ
    (h_anchor : (Phat, Qhat) ∈ model)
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
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (pChosen Phat)
      (qChosen Qhat) normG normK r Φ)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen
      Phat) (qChosen Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (pChosen
      Phat) (qChosen Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (pChosen Phat)
      (qChosen Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen
      Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen
      Phat) (qChosen Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat)
      normG normK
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
    : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        SourceLawReadings.Case1RadiusOrderAtIndex εγ εα N →
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (PopulationAlphaClasses.FittedClass (μ₁.prod μ₂) model γClass αClass Phat
              (γClass Phat) (αClass Phat Qhat) (εγ N) (εα N)) := by
  have hModel := AdmissibleDensityChoices.selected_model_eq_law_model μ₁ μ₂ μW M coupling
  have hRate := PopulationModelRestriction.population_case1_reduction
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := pChosen) (q := qChosen)
    (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK)
    (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα)
    (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (cmin := cmin) (ξ := ξ) (χ := χ)
    (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (κ := κ)
  rw [hModel] at hRate
  have hSelected : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat
      (pChosen Phat) (qChosen Qhat) := by
    simpa only [hModel] using Case1FeasibilityComponents.feasibleModel_selected_admissible
      μ₁ μ₂ μW M pChosen qChosen coupling Phat Qhat (hModel.symm ▸ h_anchor)
  obtain ⟨C,hC,hBound⟩ := hRate hSelected
    h_normG h_normK h_normModG h_normModK h_density h_nontrivial h_convex
    h_representation h_dominated h_neighborhood h_nuisanceC2.1 h_nuisanceBounds
    h_remainder h_change h_targetC2.1 h_hessian h_directions h_owner.1
    h_quantile h_floorConstant hWeak hMom hValues
  refine ⟨C,hC,?_⟩
  intro εγ εα hReg
  let εg : ℕ → ℝ≥0 := fun N => min (εγ N) (εα N)
  have hMinV : Assumptions.TolerancesVanish (fun N => (εg N : ℝ)) (fun N => (εα N : ℝ)) := by
    constructor
    · have ht := hReg.2.1.min hReg.2.2.1
      simpa only [εg,min_self,NNReal.coe_min] using ht
    · exact hReg.2.2.1
  have hMinF : Assumptions.ExampleRadiusRegime cmin εg εα := by
    obtain ⟨N₀,hN₀⟩ := hReg.2.2.2
    refine ⟨hReg.1,hMinV.1,hMinV.2,N₀,?_⟩
    intro N hN hpos
    exact ⟨by simpa only [εg,NNReal.coe_min] using le_min (hN₀ N hN hpos).1 (hN₀ N hN hpos).2,
      (hN₀ N hN hpos).2⟩
  obtain ⟨N₀,hN₀⟩ := hBound εg εα hMinF (fun N => min_le_right _ _)
  refine ⟨N₀,?_⟩
  intro N hN hpos hOrder
  have heq : εg N = εγ N := min_eq_left hOrder
  simpa only [heq] using hN₀ N hN hpos

/-- Suppose [the anchor belongs to the model](hyp:h_anchor), [the two direction norms satisfy their axioms](hyp:h_normG,h_normK) and [bounded-modulation bounds](hyp:h_normModG,h_normModK), [anchor densities are bounded](hyp:h_density), [the conditioning space is nontrivial](hyp:h_nontrivial), [the conditional slice class is convex and integrable](hyp:h_convex), [the target has a slice-integral representation](hyp:h_representation) allowing [differentiation under the integral](hyp:h_dominated), and [the regularity constants are positive](hyp:h_neighborhood). If [nuisance maps are twice differentiable with operator certificates](hyp:h_nuisanceC2), [their derivatives are bounded](hyp:h_nuisanceBounds), [their Taylor remainders are controlled](hyp:h_remainder), [their first derivatives have controlled changes](hyp:h_change), [the target is twice differentiable with operator certificates](hyp:h_targetC2) and [has bounded Hessian variation](hyp:h_hessian), [the source direction package includes modulation, fixed-anchor invariance and nonzero diagonal curvature](hyp:h_directions), [the nuisance versions are compatible](hyp:h_owner), [the quantile lies strictly between one half and one](hyp:h_quantile), and [the tolerance-floor constant is positive](hyp:h_floorConstant), then [one positive constant works for every tolerance sequence in the radius regime: eventually the minimax quantile risk over the full population fitted class is at least that constant times the squared regression tolerance plus inverse square root of sample size](goal). -/
-- @node: lem:case2-asymptotic-separation
lemma population_case2_rate_law_forχ
    (h_anchor : (Phat, Qhat) ∈ model)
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
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (pChosen Phat)
      (qChosen Qhat) normG normK r Φ)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen
      Phat) (qChosen Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (pChosen
      Phat) (qChosen Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (pChosen Phat)
      (qChosen Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen
      Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen
      Phat) (qChosen Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat)
      normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_directions : SourceMainDirectionsAnchorWithLaw μ₁ μ₂ μW M model Phat Qhat pChosen qChosen
      normG normK χ γClass αClass valueγ valueα true true)
    (h_owner : PopulationNuisanceVersions.CompatibleOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα pChosen qChosen Phat Qhat)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (PopulationAlphaClasses.FittedClass (μ₁.prod μ₂) model γClass αClass Phat
              (γClass Phat) (αClass Phat Qhat) (εγ N) (εα N)) := by
  have hModel := AdmissibleDensityChoices.selected_model_eq_law_model μ₁ μ₂ μW M coupling
  have hRate := PopulationModelRestriction.population_case2_reduction
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := pChosen) (q := qChosen)
    (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK)
    (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα)
    (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (cmin := cmin) (ξ := ξ) (χ := χ)
  rw [hModel] at hRate
  have hSelected : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat
      (pChosen Phat) (qChosen Qhat) := by
    simpa only [hModel] using Case1FeasibilityComponents.feasibleModel_selected_admissible
      μ₁ μ₂ μW M pChosen qChosen coupling Phat Qhat (hModel.symm ▸ h_anchor)
  obtain ⟨C,hC,hBound⟩ := hRate hSelected
    h_normG h_normK h_normModG h_normModK h_density h_nontrivial h_convex
    h_representation h_dominated h_neighborhood h_nuisanceC2.1 h_nuisanceBounds
    h_remainder h_change h_targetC2.1 h_hessian h_directions h_owner.1
    h_quantile h_floorConstant
  refine ⟨C,hC,?_⟩
  exact hBound

end
end Papers.GeneralFunctional.PopulationCaseRates
