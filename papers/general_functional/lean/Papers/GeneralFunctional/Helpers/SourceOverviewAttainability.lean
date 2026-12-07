module
public import Papers.GeneralFunctional.Helpers.PopulationNormOverview
/-! Exact fixed-quantile attainability with uniform existential constants and the conditional overview. -/
@[expose] public section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.NormUpperSourceAttainability
open NormUpperRepair
/-- For [the covariate and outcome spaces](hyp:Z,W) and [the conditional-kernel family](hyp:κ),
[matching fixed-quantile upper attainability](goal) means that, for every quantile level
strictly between one half and one and every fixed-radius uniform analytic input package, one
positive quantile constant bounds the DML error uniformly over all norm-class candidates and
positive sample sizes. The general formula retains product, quadratic and sampling terms; the
affine-score formula omits the quadratic term. -/
-- @node: ClassUpperAttainability
def ClassUpperAttainability (Z W : Type*) [MeasurableSpace Z] [MeasurableSpace W]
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
    (E : NormSixConstantKernelClassInputs μZ μW model p κ ρ γ α a mean m₁ domain γhat ahat εd εa)
    (ξ : ℝ), 1 / 2 < ξ → ξ < 1 →
    ∃ Cξ : ℝ, 0 < Cξ ∧
    (∀ PQ ∈ LateOwnerSpaceCandidate.normFittedClass model γ α γhat ahat εd εa, ∀ n : ℕ, ∀ hn : 0 < n,
      ENNReal.ofReal (absoluteErrorQuantile (jointSampleLaw PQ.1 PQ.2 n)
        (fun sample => Definitions.DmlEstimator n hn m₁ ρ γhat ahat sample.1 sample.2)
        (∫ z, m₁ z (γ PQ.1) ∂(PQ.2 : Measure Z)) ξ) ≤
      ENNReal.ofReal (Cξ *
        (E.C*(εa : ℝ)*(εd : ℝ) + E.A*E.C2*(εd : ℝ)^2 +
          (E.Cm+E.A*E.Cρ)*(Real.sqrt n)⁻¹))) ∧
    (Assumptions.UpperAffineSubcase ρ →
      ∀ PQ ∈ LateOwnerSpaceCandidate.normFittedClass model γ α γhat ahat εd εa, ∀ n : ℕ, ∀ hn : 0 < n,
      ENNReal.ofReal (absoluteErrorQuantile (jointSampleLaw PQ.1 PQ.2 n)
        (fun sample => Definitions.DmlEstimator n hn m₁ ρ γhat ahat sample.1 sample.2)
        (∫ z, m₁ z (γ PQ.1) ∂(PQ.2 : Measure Z)) ξ) ≤
      ENNReal.ofReal (Cξ *
        (E.C*(εa : ℝ)*(εd : ℝ) + (E.Cm+E.A*E.Cρ)*(Real.sqrt n)⁻¹)))

/-- For [the conditional-kernel family](hyp:κ), [the fixed-radius attainability statement
holds](goal). The existing explicit upper proof supplies one positive quantile constant before
all candidates and sample indices, while keeping the same general and affine formulas. -/
-- @node: classUpperAttainability
lemma classUpperAttainability {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W) : ClassUpperAttainability Z W κ := by
  intro μZ μW _ _ model p ρ m₁ γ α a mean γhat ahat domain εd εa E ξ hξ hξ1
  refine ⟨Real.sqrt (2 / (1 - ξ)), Real.sqrt_pos.2 (div_pos (by norm_num)
    (sub_pos.mpr hξ1)), ?_⟩
  exact normNaturalClassUpperStatement κ μZ μW model p ρ m₁ γ α a mean γhat ahat domain εd εa E ξ (lt_trans (by norm_num) hξ) hξ1


/-- For [the covariate and outcome spaces](hyp:Z,W) and [the conditional-kernel family](hyp:κ),
[matching fixed-quantile upper attainability](goal) means that, for every quantile level
strictly between one half and one and every sample-indexed uniform analytic input family, one
positive quantile constant bounds the DML error uniformly over all norm-class candidates and
positive sample sizes. The same constant covers every indexed radius pair. The general formula
retains product, quadratic and sampling terms; the affine-score formula omits the quadratic
term. -/
-- @node: SequenceUpperAttainability
def SequenceUpperAttainability (Z W : Type*) [MeasurableSpace Z] [MeasurableSpace W]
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
    (E : NormSixConstantKernelClassFamilyInputs μZ μW model p κ ρ γ α a mean m₁ domain γhat ahat εd εa)
    (ξ : ℝ), 1 / 2 < ξ → ξ < 1 →
    ∃ Cξ : ℝ, 0 < Cξ ∧
    (∀ n : ℕ, ∀ hn : 0 < n, ∀ PQ ∈ LateOwnerSpaceCandidate.normFittedClass model γ α γhat ahat (εd n) (εa n),
      ENNReal.ofReal (absoluteErrorQuantile (jointSampleLaw PQ.1 PQ.2 n)
        (fun sample => Definitions.DmlEstimator n hn m₁ ρ γhat ahat sample.1 sample.2)
        (∫ z, m₁ z (γ PQ.1) ∂(PQ.2 : Measure Z)) ξ) ≤
      ENNReal.ofReal (Cξ *
        (E.C*(εa n : ℝ)*(εd n : ℝ) + E.A*E.C2*(εd n : ℝ)^2 +
          (E.Cm+E.A*E.Cρ)*(Real.sqrt n)⁻¹))) ∧
    (Assumptions.UpperAffineSubcase ρ →
      ∀ n : ℕ, ∀ hn : 0 < n, ∀ PQ ∈ LateOwnerSpaceCandidate.normFittedClass model γ α γhat ahat (εd n) (εa n),
      ENNReal.ofReal (absoluteErrorQuantile (jointSampleLaw PQ.1 PQ.2 n)
        (fun sample => Definitions.DmlEstimator n hn m₁ ρ γhat ahat sample.1 sample.2)
        (∫ z, m₁ z (γ PQ.1) ∂(PQ.2 : Measure Z)) ξ) ≤
      ENNReal.ofReal (Cξ *
        (E.C*(εa n : ℝ)*(εd n : ℝ) + (E.Cm+E.A*E.Cρ)*(Real.sqrt n)⁻¹)))

/-- For [the conditional-kernel family](hyp:κ), [the sequence attainability statement holds](goal).
The existing explicit upper proof supplies one positive quantile constant before all candidates
and sample indices, while keeping the same general and affine formulas. -/
-- @node: sequenceUpperAttainability
lemma sequenceUpperAttainability {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W) : SequenceUpperAttainability Z W κ := by
  intro μZ μW _ _ model p ρ m₁ γ α a mean γhat ahat domain εd εa E ξ hξ hξ1
  refine ⟨Real.sqrt (2 / (1 - ξ)), Real.sqrt_pos.2 (div_pos (by norm_num)
    (sub_pos.mpr hξ1)), ?_⟩
  exact normNaturalSequenceUpperStatement κ μZ μW model p ρ m₁ γ α a mean γhat ahat domain εd εa E ξ (lt_trans (by norm_num) hξ) hξ1

end Papers.GeneralFunctional.NormUpperSourceAttainability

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



namespace PhysicalAttainability
open PhysicalNormRepair
variable (γRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
  (αRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)

/-- [The exact conditional overview](goal) combines the separately conditioned general and mixed
population-class lower rates with matching fixed-quantile upper attainability on the same norm
candidate classes. The upper constants are existential, with one positive constant chosen before
all candidates and sample indices; additional probability and remainder identities remain
separate supporting results. -/
-- @node: ass:pin-108
def SourcePin108ConditionalOverview : Prop :=
  MixedPhysicalLowerStatement (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ) (γRaw := γRaw) (αRaw := αRaw) ∧
  GeneralPhysicalLowerStatement (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ) (γRaw := γRaw) (αRaw := αRaw) ∧
  NormUpperSourceAttainability.ClassUpperAttainability (Z₁ × Z₂) W κ ∧
  NormUpperSourceAttainability.SequenceUpperAttainability (Z₁ × Z₂) W κ

-- @node: thm:theorem-1
/-- [The exact conditional source overview holds](goal): the unchanged general and mixed lower
branches combine with uniform fixed-quantile upper attainability, preserving the complete rate
formulas, full candidate classes, eventual sample regimes and affine removal of the quadratic
term.

The mixed lower branch's weighted-intercept moment is an explicit standing source
condition, not an inference from finite conditional sections or L² membership.
In pipeline_input/sections/main/structure-agnostic-general.tex:236, all expectations
in the mixed-bias representation are required to be absolutely integrable.
The affine score in first-order-debiasing-general.tex:198–201 has rho(o,0)=rho0(o),
and its equation expectation-m2 at lines224–227 is the expectation of rho0(O)
times alpha(Z;P,Q) under that same P. The appendix sec_main_proof.tex:449–452
explicitly names expectation-m2 the mixed-bias representation. Accordingly,
SourceDisplayedMomentConditions contributes exactly this same-law integrability
for admitted model pairs in the affine branch; it assumes no arbitrary cross-law
product and does not derive it from conditional cancellation.

For direct inspection, formalization/checks/OVERVIEW_REVIEW_EVIDENCE_20261104.md
collects hashed exact definitions of the active four conjuncts, the two complete
upper input structures, the per-candidate FixedKernelUpperSourceInputs fields,
and the norm-class equality. The active upper conclusions here are
ClassUpperAttainability and SequenceUpperAttainability. The retained older
SourceOverviewUpperStatement belongs to the stronger support theorem; this proof
uses only that theorem's first two lower conjuncts, hOld.1 and hOld.2.1.
The class is model membership plus the two candidate-training-marginal L² error
bounds. PopulationAlphaClasses.FittedClass is definitionally this set on its
canonical representatives; fittedClass_eq_norm gives both inclusions for the
source physical versions under the existing density and version conditions.
The same packet displays the complete per-candidate input fields on that class;
it does not infer them from error bounds or change any supplied raw function. -/
theorem SourceTheorem1PopulationLaw :
    SourcePin108ConditionalOverview (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ) (γRaw := γRaw) (αRaw := αRaw) := by
  have hOld := PhysicalNormRepair.SourceTheorem1PopulationLaw (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ) (γRaw := γRaw) (αRaw := αRaw)
  exact ⟨hOld.1, hOld.2.1, NormUpperSourceAttainability.classUpperAttainability κ,
    NormUpperSourceAttainability.sequenceUpperAttainability κ⟩
end PhysicalAttainability
end mixed
end Papers.GeneralFunctional.PopulationOverview
