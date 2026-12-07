module

public import Papers.GeneralFunctional.SourcePin70Components
public import Papers.GeneralFunctional.EqdJointFamilyComponents
public import Papers.GeneralFunctional.SourceApplicationBindingsDraft

/-!
# AcceptedSourceRegistrationComponents

Existing source interfaces and checked proofs, exported through the module system.
-/

@[expose] public section

/-! Additive registration carriers for accepted core d28ecaa5.
The existing supplying-input data and complete literal joint slice domain are unchanged.
No canonical annotations or production files are modified. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.SourceAssumptionReadings
open Papers.GeneralFunctional
open FixedKernelPin70SourceDraft FixedKernelUniformSourceDraft FixedKernelAffineSourceDraft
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

/-- [The substantive source lower-branch conditions and the uniform fixed-kernel upper conditions admit a supplying package with its six numeric constants, chosen before all candidate laws and nuisance radii](goal). This proposition requires only an inhabitant of the existing input-data type; it contains no lower-rate or attainability conclusion. The overview's separately conditioned lower theorems do not take this combined reading as an additional premise. -/
def SourcePin90 : Prop :=
  Nonempty (SourceFixedKernelPin70SupplyingInputs (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) κ mean)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint sourcePin90_iff_nonempty in AcceptedSourceRegistrationComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [The source Pin90 proposition is exactly nonemptiness of the unchanged supplying-input data type, retaining the same functions, fixed kernel family, lower alternatives and uniform upper constants](goal). -/
lemma sourcePin90_iff_nonempty :
    SourcePin90 (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) κ mean ↔ Nonempty (SourceFixedKernelPin70SupplyingInputs (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) κ mean) :=
  Iff.rfl

-- keep: Currently unused saved-checkpoint/API compatibility endpoint sourcePin90_has_checked_overview in AcceptedSourceRegistrationComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Given [existence of substantive lower-branch inputs and uniform fixed-kernel upper inputs with the same source parameters](hyp:h90), [there is such an input package for which the already proved branch-specific lower rate and matching uniform quantile upper guarantee hold, with every original radius and sample quantifier](goal). The existential witness retains its own six upper constants; eliminating nonemptiness here has a proposition as its target. -/
theorem sourcePin90_has_checked_overview
    (h90 : SourcePin90 (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) κ mean) :
    ∃ S : SourceFixedKernelPin70SupplyingInputs (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) κ mean,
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
  obtain ⟨S⟩ := h90
  exact ⟨S, source_fixed_kernel_pin70_supplied_overview (S := S)⟩

end Papers.GeneralFunctional.SourceAssumptionReadings

namespace Papers.GeneralFunctional.Definitions
open Papers.GeneralFunctional
open EqdJointSliceScopeProposal

/-- For [the density lower parameter](hyp:l), [the density upper parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY₁), [the second outcome-derivative budget](hyp:CY₂) and [the raw real dose-outcome slice](hyp:f), [the slice is integrable and physically positive, satisfies the almost-everywhere density box, has C1 dose and C2 outcome sections with all three doubled derivative budgets, and has jointly continuous dose, first-outcome and second-outcome derivative maps on the closed unit square](goal). The single field is the entire existing source joint-domain predicate. -/
-- @node: def:eqd-slice-class
structure SourceEqdSliceClass (l u CX CY₁ CY₂ : ℝ) (f : ℝ × ℝ → ℝ) : Prop where
  complete_domain : sourceCanonicalJointSliceDomain l u CX CY₁ CY₂ f

/-- For [the density lower parameter](hyp:l), [the density upper parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY₁), [the second outcome-derivative budget](hyp:CY₂) and [the raw real dose-outcome slice](hyp:f), [the registered proposition holds exactly when the complete existing joint source slice condition holds](goal). -/
lemma sourceEqdSliceClass_iff_domain (l u CX CY₁ CY₂ : ℝ) (f : ℝ × ℝ → ℝ) :
    SourceEqdSliceClass l u CX CY₁ CY₂ f ↔
      sourceCanonicalJointSliceDomain l u CX CY₁ CY₂ f := by
  constructor
  · intro hf
    exact hf.complete_domain
  · intro hf
    exact ⟨hf⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint sourceEqdSliceClass_toCarrier in AcceptedSourceRegistrationComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the density lower parameter](hyp:l), [the density upper parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY₁), [the second outcome-derivative budget](hyp:CY₂), [the raw real dose-outcome slice](hyp:f) and [its complete registered joint source slice property](hyp:hf), [return that same raw function in the unchanged constrained source slice carrier, preserving every domain requirement](goal). -/
def sourceEqdSliceClass_toCarrier (l u CX CY₁ CY₂ : ℝ) (f : ℝ × ℝ → ℝ)
    (hf : SourceEqdSliceClass l u CX CY₁ CY₂ f) :
    SourceJointSliceCarrier l u CX CY₁ CY₂ :=
  ⟨f,hf.complete_domain⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint sourceEqdSliceClass_ofCarrier in AcceptedSourceRegistrationComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the density lower parameter](hyp:l), [the density upper parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY₁), [the second outcome-derivative budget](hyp:CY₂) and [a raw slice carrying the complete joint source domain](hyp:f), [the carrier's original raw function satisfies the registered source slice proposition](goal). -/
lemma sourceEqdSliceClass_ofCarrier (l u CX CY₁ CY₂ : ℝ)
    (f : SourceJointSliceCarrier l u CX CY₁ CY₂) :
    SourceEqdSliceClass l u CX CY₁ CY₂ f.val :=
  ⟨f.property⟩

/-- For [the density lower parameter](hyp:l), [the density upper parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY₁), [the second outcome-derivative budget](hyp:CY₂) and [the raw real dose-outcome slice](hyp:f), [the registered proposition is equivalent to genuine membership in the unchanged literal source joint-slice set](goal). -/
lemma sourceEqdSliceClass_iff_mem_source (l u CX CY₁ CY₂ : ℝ) (f : ℝ × ℝ → ℝ) :
    SourceEqdSliceClass l u CX CY₁ CY₂ f ↔
      f ∈ EqdJointFamilyBridge.sourceJointSliceClass l u CX CY₁ CY₂ :=
  sourceEqdSliceClass_iff_domain l u CX CY₁ CY₂ f

-- keep: Currently unused saved-checkpoint/API compatibility endpoint sourceEqdSliceClass_set_eq in AcceptedSourceRegistrationComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the density lower parameter](hyp:l), [the density upper parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY₁) and [the second outcome-derivative budget](hyp:CY₂), [the set of raw functions satisfying the registered proposition equals the existing literal joint source slice class, without any extra member or missing domain condition](goal). -/
lemma sourceEqdSliceClass_set_eq (l u CX CY₁ CY₂ : ℝ) :
    {f | SourceEqdSliceClass l u CX CY₁ CY₂ f} =
      EqdJointFamilyBridge.sourceJointSliceClass l u CX CY₁ CY₂ := by
  ext f
  exact sourceEqdSliceClass_iff_mem_source l u CX CY₁ CY₂ f

end Papers.GeneralFunctional.Definitions


/-!
# Accepted almost-everywhere EQD auxiliary nondegeneracy

Additive source registration candidate for accepted source d28ecaa5. The original
positive-measure helper and complete joint source theorem remain unchanged.
The new theorem only specializes the existing broader proof; no equivalence
between positive measure and almost-everywhere nonzero is asserted.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.Assumptions

/-- For [the outer reference measure](hyp:μX), [the raw training density](hyp:p), [the conditional quantile level](hyp:q), and [the covariate-dose weight](hyp:w), [the actual raw EQD auxiliary is nonzero for almost every full covariate-dose point under μX.prod intervalReference](goal). -/
-- @node: ass:eqd-alpha-nonzero
def SourceEqdAlphaNonzeroAE {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (p : (X × ℝ) × ℝ → ℝ) (q : ℝ) (w : X × ℝ → ℝ) : Prop :=
  ∀ᵐ z ∂μX.prod intervalReference, eqdAlphaRaw p q w z ≠ 0

/-- For [the outer reference measure](hyp:μX), [the raw training density](hyp:p), [the conditional quantile level](hyp:q), and [the covariate-dose weight](hyp:w), [the accepted pin98 condition is definitionally the same almost-everywhere nonzero raw EQD auxiliary condition as SourceEqdAlphaNonzeroAE](goal). -/
-- @node: ass:pin-98
abbrev SourceEqdAlphaNonzeroPin98 {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (p : (X × ℝ) × ℝ → ℝ) (q : ℝ) (w : X × ℝ → ℝ) : Prop :=
  SourceEqdAlphaNonzeroAE μX p q w

end Papers.GeneralFunctional.Assumptions

namespace Papers.GeneralFunctional.AcceptedEqdAlphaRegistration

/-- For [the outer probability reference](hyp:μX), [the raw training density](hyp:p), [the conditional quantile level](hyp:q), and [the covariate-dose weight](hyp:w), assume [the actual raw EQD auxiliary is nonzero almost everywhere under the full covariate-dose reference](hyp:hAE). Then [the original weaker positive-measure nonzero condition holds on that same reference](goal). -/
lemma source_alpha_ae_implies_positive {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (p : (X × ℝ) × ℝ → ℝ) (q : ℝ) (w : X × ℝ → ℝ)
    (hAE : Assumptions.SourceEqdAlphaNonzeroAE μX p q w) :
    Assumptions.EqdAlphaNonzero μX p q w := by
  let : IsProbabilityMeasure intervalReference := by constructor; simp [intervalReference]
  change ∀ᵐ z ∂μX.prod intervalReference, eqdAlphaRaw p q w z ≠ 0 at hAE
  have hSet : {z : X × ℝ | eqdAlphaRaw p q w z ≠ 0} =ᵐ[μX.prod intervalReference] Set.univ :=
    Filter.eventuallyEq_univ.mpr hAE
  have hMass : (μX.prod intervalReference) {z : X × ℝ | eqdAlphaRaw p q w z ≠ 0} = 1 :=
    (measure_congr hSet).trans (by simp)
  change 0 < (μX.prod intervalReference) {z : X × ℝ | eqdAlphaRaw p q w z ≠ 0}
  rw [hMass]
  exact zero_lt_one

end Papers.GeneralFunctional.AcceptedEqdAlphaRegistration

namespace Papers.GeneralFunctional.SourceApplicationBindingsDraft
open EqdJointFamilyBridge

/-- [On the literal compact-uniform control support of dimension K−1, the literal joint source slice framework, joint-to-weak inclusion and full weak-class lower rate hold at the exact radius l/4](goal). All original source regularity, actual derivative slack, curvature and quantile conditions are retained; the final weak law class is not narrowed to its smooth proof subclass. Use [the source covariate dimension](hyp:K), [the source dimension condition](hyp:hK), [the literal source support](hyp:S), [the covariate reference](hyp:μX), [the anchor training law](hyp:Phat), [the fixed anchor density](hyp:phat), [the density representation](hyp:hp), [the EQD weight](hyp:w), [the source weight bound](hyp:W), [the weight derivative budget](hyp:CW), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the treatment-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY₁), [the second outcome-derivative budget](hyp:CY₂), [the interior quantile level](hyp:q), [the quantile level](hyp:ξ), [the nuisance-radius floor coefficient](hyp:cmin), [the interior quantile level](hyp:hq), [the source weight smoothness and bounds](hyp:hw), [the joint weight measurability](hyp:hwmeas), [the weight boundary condition](hyp:hboundary), [the source density differentiability condition](hyp:hc), [the anchor density bounds](hyp:hb), [the source derivative-budget condition](hyp:hd), [the source mixed-density derivatives](hyp:hmixed), [the actual anchor derivative slack](hyp:hslack), [the source slicing nondegeneracy](hyp:hnondeg), [the actual raw anchor auxiliary being nonzero almost everywhere under μX.prod intervalReference](hyp:hnonzero), [the nonzero target curvature condition](hyp:hcurvature), [the source quantile range](hyp:hξ), [the positive floor coefficient](hyp:hfloor). -/
theorem SourceEqdQuarterAE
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
    let pa := eqdAnchorDensity μX Phat l u CX CY₁ CY₂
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
              (εγ n) (εα n))) := by
  have hPositive := AcceptedEqdAlphaRegistration.source_alpha_ae_implies_positive μX phat q w hnonzero
  have hGeneric := CompactUniformReferenceComponents.eqd_source_to_generic S μX hnondeg
  have hQuarter := SourceEqdQuarter K hK S μX Phat phat hp w W CW l u CX CY₁ CY₂ q ξ cmin
    hq hw hwmeas hboundary hc hb hd hmixed hslack hnondeg hPositive hcurvature hξ hfloor
  dsimp only at hQuarter
  have hResult :
    let pa := eqdAnchorDensity μX Phat l u CX CY₁ CY₂
    let r := l / 4
    0 < r ∧ r ≤ l / 2 ∧
    let p := anchoredApplicationDensity ((μX.prod intervalReference).prod intervalReference)
      (EqdSmoothDomain l u CX CY₁ CY₂) Phat pa
    let qdens := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let smooth := applicationLawClass ((μX.prod intervalReference).prod intervalReference)
      (jointSmoothDensityDomain l u CX CY₁ CY₂) pa r (l / 2) (2 * u)
    let model := noShiftLocalModel smooth
    let χ := fun P (_Q : ProbabilityMeasure (S × ℝ)) => Definitions.EqdTarget μX P q w
    ApplicationFramework μX intervalReference intervalReference (jointSmoothSliceClass l u CX CY₁ CY₂)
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
              (εγ n) (εα n))) := by
    classical
    let : IsProbabilityMeasure intervalReference := by constructor; simp [intervalReference]
    dsimp only
    let pa := eqdAnchorDensity μX Phat l u CX CY₁ CY₂
    let r := l/4
    have hr : 0 < r := hQuarter.1
    refine ⟨hr,hQuarter.2.1,?_⟩
    let pSel := anchoredApplicationDensity ((μX.prod intervalReference).prod intervalReference)
      (EqdSmoothDomain l u CX CY₁ CY₂) Phat pa
    let qSel := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let smooth := applicationLawClass ((μX.prod intervalReference).prod intervalReference)
      (jointSmoothDensityDomain l u CX CY₁ CY₂) pa r (l/2) (2*u)
    let model := noShiftLocalModel smooth
    let γ := fun P => Definitions.selectedGamma (fun x h => eqdGammaSlice x h q) (pSel P)
    let α := fun P Q => Definitions.selectedAlpha (eqdAlphaSlice q w) (pSel P) (qSel Q)
    let χ := fun P (_ : ProbabilityMeasure (S × ℝ)) => Definitions.EqdTarget μX P q w
    have hData := EqdLawPopulationDraft.original_anchor_in_smooth_laws μX Phat phat l u CX CY₁ CY₂ r hp hc hb hd hmixed
    have hpa := hData.1
    have hs := hData.2.1
    have hFrame := original_joint_application_framework μX Phat phat l u CX CY₁ CY₂ W CW q r w hr hq hp hc hb hd hmixed hw hwmeas hboundary hPositive hcurvature
    have hSubset : ∀ P ∈ smooth, P ∈ applicationLawClass ((μX.prod intervalReference).prod intervalReference)
        (EqdWeakDomain μX l u CX CY₁ CY₂) pa r (l/2) (2*u) := by
      intro P hP
      obtain ⟨p,hp,hs,hDist,hBox⟩ := hP
      exact ⟨p,hp,eqd_smooth_domain_subset_weak μX l u CX CY₁ CY₂ p hp.1 hs.1,hDist,hBox⟩
    refine ⟨hFrame,hSubset,?_⟩
    obtain ⟨C,hC,hRate⟩ := original_joint_smooth_lower_rate μX Phat phat l u CX CY₁ CY₂ W CW q r w hr hq hp hc hb hd hmixed hw hwmeas hboundary hPositive hcurvature hGeneric ξ cmin hξ hfloor
    refine ⟨C,hC,?_⟩
    intro εγ εα hRegime
    obtain ⟨N,hLarge⟩ := hRate εγ εα hRegime
    refine ⟨N,?_⟩
    intro n hn hN
    have hBound := hLarge n hn hN
    let small := fittedUncertaintyClass model γ α (γ Phat) (α Phat (trainingMarginal Phat)) (εγ n) (εα n)
    let large := noShiftLocalModel (eqdUncertaintyClass μX Phat pa q w r l u CX CY₁ CY₂ (εγ n) (εα n))
    have hSub : small ⊆ large := by
      intro PQ hPQ
      apply AEGeneration.EqdWeakClassDraft.smooth_fitted_subset_weak μX Phat pa hpa w
        l u CX CY₁ CY₂ W CW q r hs hb.1 hq hw hwmeas (εγ n) (εα n)
      exact ⟨joint_noShift_model_subset_existing μX l u CX CY₁ CY₂ r pa hPQ.1,hPQ.2⟩
    have hMono : csRiskAt χ ξ ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ n small ≤
        csRiskAt χ ξ ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ n large := by
      simp only [csRiskAt,dif_pos hN]
      exact MainRateComponents.cs_minimax_mono_class χ n hN ξ _ small large hSub
    apply le_trans _ hMono
    simpa only [ite_true,add_comm ((εγ n : ℝ)*(εα n : ℝ)) ((εγ n : ℝ)^2)] using hBound

  dsimp only at hResult ⊢
  have hSlice := joint_slice_class_eq_source l u CX CY₁ CY₂ hb.1
  have hLaws := joint_application_laws_eq_source μX l u CX CY₁ CY₂ (l/4) hb.1
    (eqdAnchorDensity μX Phat l u CX CY₁ CY₂)
  simpa only [hSlice,hLaws] using hResult

end Papers.GeneralFunctional.SourceApplicationBindingsDraft

