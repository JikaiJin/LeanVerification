module
public import Papers.GeneralFunctional.Helpers.PopulationOverviewReadings
public import Papers.GeneralFunctional.Helpers.PopulationSourceContracts

/-! The two separately conditional lower rates and matching conditional DML upper bounds. -/
@[expose] public section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.PopulationOverview
open PopulationOverviewReadings RieszExtensionTargetBackend PopulationModelRestriction
section mixed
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



/-- [The mixed and general branches each imply their own eventual minimax lower rate on the full
population class under their respective assumptions, and the conditional fixed-kernel, class-uniform
and sequence upper guarantees also hold](goal). -/
theorem SourceTheorem1PopulationLaw :
    SourcePin108ConditionalOverview (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ) :=
  sourcePin108ConditionalOverview (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ)

namespace Physical
variable (γRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
  (αRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)

/-- For [the reference measures](hyp:μ₁,μ₂,μW), [the slice class and law-coupling condition](hyp:M,coupling),
[the anchor laws](hyp:Phat,Qhat), [the direction gauges](hyp:normG,normK),
[the moment functional and score](hyp:m₁,ρ), [their representing functions](hyp:νm,νρ),
[the candidate function domain](hyp:domain), [the population nuisance classes](hyp:γClass,αClass),
[the fibre nuisance maps](hyp:Γγ,Γα), [their selected pointwise versions](hyp:valueγ,valueα),
[the slice target functional](hyp:Φ), [the neighborhood radius and time cap](hyp:r,ct),
[the nuisance and target derivative bounds](hyp:L₁,L₂,Lχ₂,Lχ₃),
[the tolerance-floor constant and risk quantile](hyp:cmin,ξ), [the target](hyp:χ),
[the conditional kernels](hyp:κ), and [the raw regression and auxiliary functions](hyp:γRaw,αRaw),
[the general lower-bound assertion for raw nuisance versions](goal) says that agreement with the
population classes, feasible bounded anchor densities, norm and modulation conditions, nontrivial
slicing, convexity, slice representation, regularity and remainder bounds, general-case directions,
ownership of the selected versions, and valid kernel moment and target extension conditions imply
an eventual population minimax quantile lower bound proportional to the tolerance product plus
the squared regression tolerance plus the inverse square root of sample size, for every pair of
vanishing tolerance sequences satisfying the general floor condition. -/
def GeneralPhysicalLowerStatement : Prop :=
  PhysicalSource.NuisanceVersions (μ₁.prod μ₂) model γClass αClass γRaw αRaw →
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
    (h_directions : SourceMainDirectionsPhysicalWithLaw μ₁ μ₂ μW model Phat Qhat pChosen qChosen
      normG normK χ γRaw αRaw true true)
    (h_owner : PopulationNuisanceVersions.RawOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (hWeak : RieszExtensionCalculusRepair.WeakFixedKernelRieszObjects model κ γRaw αRaw νm νρ m₁ ρ domain)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ domain, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γRaw αRaw νm νρ m₁ ρ domain hWeak hMom χ),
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

/-- Given [the reference measures](hyp:μ₁,μ₂,μW), [the slice class and coupling condition](hyp:M,coupling),
[the anchor laws](hyp:Phat,Qhat), [the direction gauges](hyp:normG,normK),
[the moment functional and score](hyp:m₁,ρ), [their representing functions](hyp:νm,νρ),
[the candidate domain](hyp:domain), [the population nuisance classes](hyp:γClass,αClass),
[the fibre maps](hyp:Γγ,Γα), [the selected pointwise nuisance versions](hyp:valueγ,valueα),
[the slice target functional](hyp:Φ), [the neighborhood radius and time cap](hyp:r,ct),
[the nuisance and target derivative bounds](hyp:L₁,L₂,Lχ₂,Lχ₃),
[the tolerance-floor constant and risk quantile](hyp:cmin,ξ), [the target](hyp:χ),
[the conditional kernels](hyp:κ), and [the raw regression and auxiliary functions](hyp:γRaw,αRaw),
[the mixed lower-bound assertion for raw nuisance versions](goal) requires that agreement with the
population classes and the mixed branch's anchor, norm, modulation, slice, regularity, direction,
version-ownership and extension conditions, together with an affine score and its kernel and
displayed moment conditions, imply an eventual population minimax quantile lower bound proportional
to the nuisance-tolerance product plus the inverse square root of sample size, for every pair of
vanishing tolerance sequences satisfying the mixed floor condition. -/
def MixedPhysicalLowerStatement : Prop :=
  PhysicalSource.NuisanceVersions (μ₁.prod μ₂) model γClass αClass γRaw αRaw →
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
    (h_directions : SourceMainDirectionsPhysicalWithLaw μ₁ μ₂ μW model Phat Qhat pChosen qChosen
      normG normK χ γRaw αRaw true false)
    (h_owner : PopulationNuisanceVersions.RawOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (hWeak : RieszExtensionCalculusRepair.WeakFixedKernelRieszObjects model κ γRaw αRaw νm νρ m₁ ρ domain)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ domain, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γRaw αRaw νm νρ m₁ ρ domain hWeak hMom χ)
    (hAffine : Assumptions.MixedBiasAffineScore ρ)
    (hKernelMoment : ∀ PQ ∈ model,
      ConditionalFamilySourceDraft.KernelScoreMoment PQ.1 (κ PQ.1) ρ (γRaw PQ.1))
    (hExpected : RieszExtensionSourceBindings.SourceDisplayedMomentConditions
      model κ γRaw αRaw νm m₁ ρ domain (fun _ => (∅ : Set (Z₁ × Z₂ → ℝ)))),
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

/-- For [the reference measures](hyp:μ₁,μ₂,μW), [the slice class and coupling condition](hyp:M,coupling),
[the anchor laws](hyp:Phat,Qhat), [the direction gauges](hyp:normG,normK),
[the moment functional and score](hyp:m₁,ρ), [their representing functions](hyp:νm,νρ),
[the candidate domain](hyp:domain), [the population nuisance classes](hyp:γClass,αClass),
[the fibre maps](hyp:Γγ,Γα), [the selected pointwise nuisance versions](hyp:valueγ,valueα),
[the slice target functional](hyp:Φ), [the neighborhood radius and time cap](hyp:r,ct),
[the derivative bounds](hyp:L₁,L₂,Lχ₂,Lχ₃), [the tolerance-floor constant and risk quantile](hyp:cmin,ξ),
[the target](hyp:χ), [the conditional kernels](hyp:κ), and [the raw nuisance functions](hyp:γRaw,αRaw),
[the conditional overview for raw nuisance versions](goal) combines
[the mixed lower bound under its own assumptions](step:1),
[the general lower bound under its own assumptions](step:2),
[the conditional fixed-kernel upper guarantee](step:3),
[the conditional upper guarantee uniform over candidate classes](step:4), and
[the conditional upper guarantee for sequences of candidate classes](step:5). -/
-- Legacy support: Papers.GeneralFunctional.PopulationOverview.Physical.SourcePin108ConditionalOverview
def SourcePin108ConditionalOverview : Prop :=
  MixedPhysicalLowerStatement (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ) (γRaw := γRaw) (αRaw := αRaw) ∧
  GeneralPhysicalLowerStatement (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ) (γRaw := γRaw) (αRaw := αRaw) ∧
  FixedKernelLowerCanonicalSource.SourceOverviewUpperStatement (Z₁ × Z₂) W κ ∧
  NaturalOverviewProposal.NaturalClassUpperStatement (Z₁ × Z₂) W κ ∧
  NaturalOverviewProposal.NaturalSequenceUpperStatement (Z₁ × Z₂) W κ

-- Legacy support: Papers.GeneralFunctional.PopulationOverview.Physical.SourceTheorem1PopulationLaw
/-- [For raw nuisance functions agreeing with their population classes, the mixed and general
minimax lower bounds hold under their respective assumptions, together with the conditional
fixed-kernel upper guarantee and the conditional upper guarantees for arbitrary candidate classes
and sequences of candidate classes](goal). -/
theorem SourceTheorem1PopulationLaw :
    SourcePin108ConditionalOverview (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ) (γRaw := γRaw) (αRaw := αRaw) := by
  refine ⟨?_, ?_, FixedKernelLowerCanonicalSource.sourceOverviewUpperStatement κ,
    NaturalOverviewProposal.naturalClassUpperStatement κ,
    NaturalOverviewProposal.naturalSequenceUpperStatement κ⟩
  · intro h_versions h_anchor h_normG h_normK h_normModG h_normModK h_density h_nontrivial h_convex h_representation h_dominated h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder h_change h_targetC2 h_hessian h_directions h_owner h_quantile h_floorConstant hWeak hMom hValues hAffine hKernelMoment hExpected
    have hCommon := PhysicalSource.compatibleOwner_of_source_law_model
      μ₁ μ₂ μW M coupling γClass αClass Γγ Γα valueγ valueα Phat Qhat h_convex h_owner
    exact PopulationLawMain.Physical.source_population_mixed_main_law_displayed_forχ (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ) (γRaw := γRaw) (αRaw := αRaw)
      h_versions h_anchor h_normG h_normK h_normModG h_normModK h_density h_nontrivial h_convex h_representation h_dominated h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder h_change h_targetC2 h_hessian h_directions hCommon h_quantile h_floorConstant hWeak hMom hValues hAffine hKernelMoment hExpected
  · intro h_versions h_anchor h_normG h_normK h_normModG h_normModK h_density h_nontrivial h_convex h_representation h_dominated h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder h_change h_targetC2 h_hessian h_directions h_owner h_quantile h_floorConstant hWeak hMom hValues
    have hCommon := PhysicalSource.compatibleOwner_of_source_law_model
      μ₁ μ₂ μW M coupling γClass αClass Γγ Γα valueγ valueα Phat Qhat h_convex h_owner
    exact PopulationLawMain.Physical.source_population_general_main_law_forχ (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ) (γRaw := γRaw) (αRaw := αRaw)
      h_versions h_anchor h_normG h_normK h_normModG h_normModK h_density h_nontrivial h_convex h_representation h_dominated h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder h_change h_targetC2 h_hessian h_directions hCommon h_quantile h_floorConstant hWeak hMom hValues
end Physical

end mixed
end Papers.GeneralFunctional.PopulationOverview
