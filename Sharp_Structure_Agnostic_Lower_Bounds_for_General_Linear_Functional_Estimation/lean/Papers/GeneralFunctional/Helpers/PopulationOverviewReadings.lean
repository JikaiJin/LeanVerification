module
public import Papers.GeneralFunctional.Helpers.PopulationLawMain
public import Papers.GeneralFunctional.FixedKernelCanonicalSourceComponents
public import Papers.GeneralFunctional.AlignmentV2NaturalOverviewComponents

/-! Separately conditional population Main rates and class-uniform upper bounds. -/
@[expose] public section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.PopulationOverviewReadings
open RieszExtensionTargetBackend PopulationModelRestriction
section general
-- @env: S1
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
  (αClass : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P) -- @realizes \alpha(population L2 carrier)
  (Γγ : Z₁ → (Z₂ × W → ℝ) →
      Lp ℝ 2 μ₂) -- @realizes \Gamma_\gamma(fibre L2 carrier)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) →
      Lp ℝ 2 μ₂) -- @realizes \Gamma_\alpha(fibre L2 carrier)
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



/-- For [the reference measures](hyp:μ₁,μ₂,μW), [the slice class and law-coupling condition](hyp:M,coupling),
[the anchor laws](hyp:Phat,Qhat), [the direction gauges](hyp:normG,normK),
[the moment functional and score](hyp:m₁,ρ), [their representing functions](hyp:νm,νρ),
[the candidate function domain](hyp:domain), [the population nuisance classes](hyp:γClass,αClass),
[their fibre maps](hyp:Γγ,Γα), [their selected pointwise versions](hyp:valueγ,valueα),
[the slice target functional](hyp:Φ), [the neighborhood radius and time cap](hyp:r,ct),
[the nuisance and target derivative bounds](hyp:L₁,L₂,Lχ₂,Lχ₃),
[the tolerance-floor constant and risk quantile](hyp:cmin,ξ), [the target](hyp:χ), and
[the conditional kernels](hyp:κ), [the general population lower-bound assertion](goal)
says that feasible bounded anchor densities, direction-norm and modulation conditions,
nontrivial slicing, convexity, slice representation, differentiation and remainder bounds,
compatible nuisance versions, general-case directions, and valid kernel moment and target
extension conditions imply an eventual minimax quantile lower bound proportional to the
tolerance product plus the squared regression tolerance plus the inverse square root of sample
size, uniformly over vanishing tolerance sequences satisfying the floor condition. -/
def GeneralPopulationLowerStatement : Prop :=
  ∀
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
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ domain hWeak hMom χ),
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (PopulationAlphaClasses.FittedClass (μ₁.prod μ₂) model γClass αClass Phat
              (γClass Phat) (αClass Phat Qhat) (εγ N) (εα N))

/-- [Under the general branch's anchor, regularity, direction, nuisance-version and kernel moment
conditions, fixed positive constants give the eventual population minimax quantile lower bound
proportional to the nuisance-tolerance product plus the squared regression tolerance plus the inverse
square root of sample size, for every vanishing tolerance sequence satisfying the floor condition](goal). -/
lemma generalPopulationLowerStatement :
    GeneralPopulationLowerStatement (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ) := by
  exact PopulationLawMain.source_population_general_main_law_forχ (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ)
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
  (αClass : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P) -- @realizes \alpha(population L2 carrier)
  (Γγ : Z₁ → (Z₂ × W → ℝ) →
      Lp ℝ 2 μ₂) -- @realizes \Gamma_\gamma(fibre L2 carrier)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) →
      Lp ℝ 2 μ₂) -- @realizes \Gamma_\alpha(fibre L2 carrier)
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



/-- With [the reference measures](hyp:μ₁,μ₂,μW), [the slice class and coupling condition](hyp:M,coupling),
[the anchor laws](hyp:Phat,Qhat), [the direction gauges](hyp:normG,normK),
[the moment functional and score](hyp:m₁,ρ), [their representing functions](hyp:νm,νρ),
[the candidate domain](hyp:domain), [the population nuisance classes](hyp:γClass,αClass),
[the fibre nuisance maps](hyp:Γγ,Γα), [their pointwise versions](hyp:valueγ,valueα),
[the slice target functional](hyp:Φ), [the neighborhood radius and time cap](hyp:r,ct),
[the nuisance and target derivative bounds](hyp:L₁,L₂,Lχ₂,Lχ₃),
[the tolerance-floor constant and risk quantile](hyp:cmin,ξ), [the target](hyp:χ), and
[the conditional kernels](hyp:κ), [the mixed population lower-bound assertion](goal)
requires that the mixed branch's anchor, norm, modulation, slice, regularity, direction,
compatible-version and extension conditions, together with an affine score and its kernel and
displayed moment conditions, imply an eventual minimax quantile lower bound proportional to the
nuisance-tolerance product plus the inverse square root of sample size, for every pair of vanishing
tolerance sequences satisfying the mixed floor condition. -/
def MixedPopulationLowerStatement : Prop :=
  ∀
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
      model κ γ α νm m₁ ρ domain (fun _ => (∅ : Set (Z₁ × Z₂ → ℝ)))),
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainMixedBiasToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (PopulationAlphaClasses.FittedClass (μ₁.prod μ₂) model γClass αClass Phat
              (γClass Phat) (αClass Phat Qhat) (εγ N) (εα N))

/-- [The mixed branch's anchor, regularity, direction, compatible-version and extension conditions,
together with an affine score and its kernel and displayed moment conditions, imply fixed positive
constants giving the eventual population minimax quantile lower bound proportional to the
nuisance-tolerance product plus the inverse square root of sample size for every pair of vanishing
tolerance sequences satisfying the mixed floor condition](goal). -/
lemma mixedPopulationLowerStatement :
    MixedPopulationLowerStatement (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ) := by
  exact PopulationLawMain.source_population_mixed_main_law_displayed_forχ (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ)

/-- For [the reference measures](hyp:μ₁,μ₂,μW), [the slice class and coupling condition](hyp:M,coupling),
[the anchor laws](hyp:Phat,Qhat), [the direction gauges](hyp:normG,normK),
[the moment functional and score](hyp:m₁,ρ), [their representing functions](hyp:νm,νρ),
[the candidate domain](hyp:domain), [the population nuisance classes](hyp:γClass,αClass),
[the fibre maps](hyp:Γγ,Γα), [the selected nuisance versions](hyp:valueγ,valueα),
[the slice target functional](hyp:Φ), [the neighborhood radius and time cap](hyp:r,ct),
[the derivative bounds](hyp:L₁,L₂,Lχ₂,Lχ₃), [the tolerance-floor constant and risk quantile](hyp:cmin,ξ),
[the target](hyp:χ), and [the conditional kernels](hyp:κ), [the conditional rate overview](goal)
combines [the mixed population lower bound under its own assumptions](step:1),
[the general population lower bound under its own assumptions](step:2),
[the conditional fixed-kernel upper guarantee](step:3),
[the conditional upper guarantee uniform over candidate classes](step:4), and
[the conditional upper guarantee for sequences of candidate classes](step:5). -/
def SourcePin108ConditionalOverview : Prop :=
  MixedPopulationLowerStatement (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ) ∧
  GeneralPopulationLowerStatement (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ) ∧
  FixedKernelLowerCanonicalSource.SourceOverviewUpperStatement (Z₁ × Z₂) W κ ∧
  NaturalOverviewProposal.NaturalClassUpperStatement (Z₁ × Z₂) W κ ∧
  NaturalOverviewProposal.NaturalSequenceUpperStatement (Z₁ × Z₂) W κ

/-- [The mixed and general population minimax lower bounds each hold under their respective
assumptions, together with the conditional fixed-kernel upper guarantee and the conditional upper
guarantees for arbitrary candidate classes and sequences of candidate classes](goal). -/
lemma sourcePin108ConditionalOverview :
    SourcePin108ConditionalOverview (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ) := by
  exact ⟨mixedPopulationLowerStatement (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ),
    generalPopulationLowerStatement (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ),
    FixedKernelLowerCanonicalSource.sourceOverviewUpperStatement κ,
    NaturalOverviewProposal.naturalClassUpperStatement κ,
    NaturalOverviewProposal.naturalSequenceUpperStatement κ⟩
end mixed
end Papers.GeneralFunctional.PopulationOverviewReadings
