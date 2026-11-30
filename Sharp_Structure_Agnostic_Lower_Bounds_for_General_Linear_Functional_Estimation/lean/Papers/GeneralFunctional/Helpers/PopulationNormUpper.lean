module
public import Papers.GeneralFunctional.AlignmentV2NaturalOverviewComponents
/-! Full norm-class upper packages; all primitive analytic inputs and
six constants are retained. No representative or raw-domain transport is assumed. -/
@[expose] public section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.NormUpperRepair
open ConditionalFamilySourceDraft FixedKernelPin70SourceDraft FixedKernelUniformSourceDraft
open FixedKernelUpperLowerLinkage FixedKernelLowerConsumerProposal
open FixedKernelAffineSourceDraft FixedSourceKernelCompatibilityDraft

/-- For [the covariate and outcome reference measures](hyp:μZ,μW), [the law model](hyp:model),
[training density versions](hyp:p), [conditional kernels](hyp:κ), [the score](hyp:ρ),
[regression and auxiliary families](hyp:γ,α), [conditional-score derivative versions](hyp:a), [conditional
score means](hyp:mean), [the linear target map and its domain](hyp:m₁,domain), [the fitted
regression and auxiliary](hyp:γhat,ahat), and [the error radii](hyp:εd,εa), [the uniform
norm-class analytic inputs](goal) provide six common constants, density representations, target
extensions, weights and the full per-candidate upper-proof assumptions on the same norm
candidate class. -/
-- @node: NormSixConstantKernelClassInputs
structure NormSixConstantKernelClassInputs
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (ρ : Z × W → ℝ → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (a : ProbabilityMeasure (Z × W) → Z → ℝ)
    (mean : ProbabilityMeasure (Z × W) → Z → ℝ → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (domain : Set (Z → ℝ))
    (γhat ahat : Z → ℝ) (εd εa : ℝ≥0) where
  A : ℝ
  Cm : ℝ
  Cρ : ℝ
  C : ℝ
  C2 : ℝ
  r2 : ℝ
  radius_positive : 0 < r2
  density : ∀ PQ ∈ LateOwnerSpaceCandidate.normFittedClass model γ α γhat ahat εd εa, RepresentsDensity (μZ.prod μW) PQ.1 (p PQ.1)
  extension : ∀ PQ : ProbabilityMeasure (Z × W) × ProbabilityMeasure Z,
    StrongDual ℝ (PopulationL2 PQ.1)
  target_extension : ∀ PQ ∈ LateOwnerSpaceCandidate.normFittedClass model γ α γhat ahat εd εa,
    RieszMomentComponents.IsTargetMomentExtension PQ.1 PQ.2 m₁ domain (extension PQ)
  weight : (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z) → Z → ℝ
  radius_admitted : (εd : ℝ) ≤ r2
  per_candidate :
    ∀ PQ, ∀ hPQ : PQ ∈ LateOwnerSpaceCandidate.normFittedClass model γ α γhat ahat εd εa,
      FixedKernelUpperSourceInputs μZ μW PQ.1 (κ PQ.1) PQ.2 m₁
        (extension PQ) domain (p PQ.1) ρ (γ PQ.1) γhat (a PQ.1) ahat (weight PQ) (mean PQ.1)
        A C C2 Cm Cρ (density PQ hPQ) r2 εd εa

/-- For [the covariate and outcome reference measures](hyp:μZ,μW), [the law model](hyp:model), [its
training density versions](hyp:p), [the conditional kernels](hyp:κ), [the score](hyp:ρ), [the
regression and auxiliary families](hyp:γ,α), [conditional-score derivative versions](hyp:a), [the
conditional score means](hyp:mean), [the linear target map](hyp:m₁), [its function
domain](hyp:domain), [the fitted regression and auxiliary](hyp:γhat,ahat), [the two error
radii](hyp:εd,εa), and [uniform analytic inputs with six common constants](hyp:E), [the
arbitrary-candidate uniform package is realized on the same norm class](goal). The construction
copies its density representations, target extensions, weights and per-candidate analytic data
without replacing any raw function. -/
-- @node: norm_class_to_uniform
def norm_class_to_uniform
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (ρ : Z × W → ℝ → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (a : ProbabilityMeasure (Z × W) → Z → ℝ)
    (mean : ProbabilityMeasure (Z × W) → Z → ℝ → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (domain : Set (Z → ℝ)) (γhat ahat : Z → ℝ)
    (εd εa : ℝ≥0)
    (E : NormSixConstantKernelClassInputs μZ μW model p κ ρ γ α a mean m₁ domain γhat ahat εd εa) :
    FixedKernelCandidateUniformInputs μZ μW
      (LateOwnerSpaceCandidate.normFittedClass model γ α γhat ahat εd εa) p κ ρ m₁ γ γhat ahat domain εd εa where
  A := E.A
  Cm := E.Cm
  Cρ := E.Cρ
  C := E.C
  C2 := E.C2
  r2 := E.r2
  density := fun PQ hPQ => E.density PQ hPQ
  extension := E.extension
  derivative := a
  weight := E.weight
  mean := mean
  per_candidate := E.per_candidate

-- keep: Currently unused saved-checkpoint/API compatibility endpoint envelope_to_class in AlignmentV2SupportComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.

/-- For [the covariate and outcome reference measures](hyp:μZ,μW), [the law model](hyp:model), [its
training density versions](hyp:p), [the conditional kernels](hyp:κ), [the score](hyp:ρ), [the
regression and auxiliary families](hyp:γ,α), [conditional-score derivative versions](hyp:a), [the
conditional score means](hyp:mean), [the linear target map](hyp:m₁), [its function
domain](hyp:domain), [the fitted regression and auxiliary](hyp:γhat,ahat), [the two error
radii](hyp:εd,εa), and [uniform analytic inputs with six common constants](hyp:E), for [the
quantile level](hyp:ξ) with [positive level](hyp:hξ) and [level below one](hyp:hξ1), [every
candidate in the norm class satisfies the displayed DML absolute-error quantile bound at each
positive sample size](goal). The explicit bound retains the product, quadratic and sampling
terms and the square-root quantile factor. -/
-- @node: norm_class_uniform_quantile
theorem norm_class_uniform_quantile
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (ρ : Z × W → ℝ → ℝ) (m₁ : Z → (Z → ℝ) → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (a : ProbabilityMeasure (Z × W) → Z → ℝ)
    (mean : ProbabilityMeasure (Z × W) → Z → ℝ → ℝ)
    (γhat ahat : Z → ℝ) (domain : Set (Z → ℝ)) (εd εa : ℝ≥0)
    (E : NormSixConstantKernelClassInputs μZ μW model p κ ρ γ α a mean m₁ domain γhat ahat εd εa)
    (ξ : ℝ) (hξ : 0 < ξ) (hξ1 : ξ < 1) :
    ∀ PQ ∈ LateOwnerSpaceCandidate.normFittedClass model γ α γhat ahat εd εa, ∀ n : ℕ, ∀ hn : 0 < n,
      ENNReal.ofReal (absoluteErrorQuantile (jointSampleLaw PQ.1 PQ.2 n)
        (fun sample => Definitions.DmlEstimator n hn m₁ ρ γhat ahat sample.1 sample.2)
        (∫ z, m₁ z (γ PQ.1) ∂(PQ.2 : Measure Z)) ξ) ≤
      ENNReal.ofReal (Real.sqrt (2/(1-ξ)) *
        (E.C*(εa : ℝ)*(εd : ℝ) + E.A*E.C2*(εd : ℝ)^2 +
          (E.Cm+E.A*E.Cρ)*(Real.sqrt n)⁻¹)) := by
  exact fixed_kernel_candidate_uniform_quantile μZ μW
    (LateOwnerSpaceCandidate.normFittedClass model γ α γhat ahat εd εa) p κ ρ m₁ γ γhat ahat domain
    εd εa (norm_class_to_uniform μZ μW model p κ ρ γ α a mean m₁ domain γhat ahat εd εa E)
    ξ hξ hξ1

/-- For [the covariate and outcome reference measures](hyp:μZ,μW), [the law model](hyp:model),
[training density versions](hyp:p), [conditional kernels](hyp:κ), [the score](hyp:ρ),
[regression and auxiliary families](hyp:γ,α), [conditional-score derivative versions](hyp:a), [conditional
score means](hyp:mean), [the linear target map and its domain](hyp:m₁,domain), [the fitted
regression and auxiliary](hyp:γhat,ahat), and [the error radii](hyp:εd,εa), [the uniform
norm-class analytic inputs](goal) provide six common constants, density representations, target
extensions, weights and the full per-candidate upper-proof assumptions on the same norm
candidate class. The radii vary with the family index while the six constants are shared by the
whole family. -/
-- @node: NormSixConstantKernelClassFamilyInputs
structure NormSixConstantKernelClassFamilyInputs
    {ι Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (ρ : Z × W → ℝ → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (a : ProbabilityMeasure (Z × W) → Z → ℝ)
    (mean : ProbabilityMeasure (Z × W) → Z → ℝ → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (domain : Set (Z → ℝ))
    (γhat ahat : Z → ℝ) (εd εa : ι → ℝ≥0) where
  A : ℝ
  Cm : ℝ
  Cρ : ℝ
  C : ℝ
  C2 : ℝ
  r2 : ℝ
  radius_positive : 0 < r2
  density : ∀ i, ∀ PQ ∈ LateOwnerSpaceCandidate.normFittedClass model γ α γhat ahat (εd i) (εa i), RepresentsDensity (μZ.prod μW) PQ.1 (p PQ.1)
  extension : ∀ PQ : ProbabilityMeasure (Z × W) × ProbabilityMeasure Z,
    StrongDual ℝ (PopulationL2 PQ.1)
  target_extension : ∀ i, ∀ PQ ∈ LateOwnerSpaceCandidate.normFittedClass model γ α γhat ahat (εd i) (εa i),
    RieszMomentComponents.IsTargetMomentExtension PQ.1 PQ.2 m₁ domain (extension PQ)
  weight : (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z) → Z → ℝ
  radius_admitted : ∀ i, (εd i : ℝ) ≤ r2
  per_candidate :
    ∀ i, ∀ PQ, ∀ hPQ : PQ ∈ LateOwnerSpaceCandidate.normFittedClass model γ α γhat ahat (εd i) (εa i),
      FixedKernelUpperSourceInputs μZ μW PQ.1 (κ PQ.1) PQ.2 m₁
        (extension PQ) domain (p PQ.1) ρ (γ PQ.1) γhat (a PQ.1) ahat (weight PQ) (mean PQ.1)
        A C C2 Cm Cρ (density i PQ hPQ) r2 (εd i) (εa i)

/-- For [the covariate and outcome reference measures](hyp:μZ,μW), [the law model](hyp:model), [its
training density versions](hyp:p), [the conditional kernels](hyp:κ), [the score](hyp:ρ), [the
regression and auxiliary families](hyp:γ,α), [conditional-score derivative versions](hyp:a), [the
conditional score means](hyp:mean), [the linear target map](hyp:m₁), [its function
domain](hyp:domain), [the fitted regression and auxiliary](hyp:γhat,ahat), [the two error
radii](hyp:εd,εa), and [uniform analytic inputs with six common constants](hyp:E), and [a
family index](hyp:i), [the family inputs provide the single-radius package at that
index](goal), using the same six constants and the same candidate class and analytic data. -/
-- @node: norm_family_at_index
def norm_family_at_index
    {ι Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (ρ : Z × W → ℝ → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (a : ProbabilityMeasure (Z × W) → Z → ℝ)
    (mean : ProbabilityMeasure (Z × W) → Z → ℝ → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (domain : Set (Z → ℝ)) (γhat ahat : Z → ℝ)
    (εd εa : ι → ℝ≥0)
    (E : NormSixConstantKernelClassFamilyInputs μZ μW model p κ ρ γ α a mean m₁ domain γhat ahat εd εa)
    (i : ι) :
    NormSixConstantKernelClassInputs μZ μW model p κ ρ γ α a mean m₁ domain γhat ahat (εd i) (εa i) where
  A := E.A
  Cm := E.Cm
  Cρ := E.Cρ
  C := E.C
  C2 := E.C2
  r2 := E.r2
  radius_positive := E.radius_positive
  radius_admitted := E.radius_admitted i
  density := E.density i
  extension := E.extension
  target_extension := E.target_extension i
  weight := E.weight
  per_candidate := E.per_candidate i

/-- For [the covariate and outcome spaces](hyp:Z,W) and [the family of conditional kernels](hyp:κ),
[the uniform fixed-radius upper statement](goal) asserts the explicit DML quantile inequalities
for all norm-class candidates under their uniform analytic inputs. A single input package covers
the fixed radius pair and every positive sample size. The general bound contains the product,
quadratic and sampling terms; the affine-score branch removes the quadratic term. -/
-- @node: NormNaturalClassUpperStatement
def NormNaturalClassUpperStatement (Z W : Type*) [MeasurableSpace Z] [MeasurableSpace W]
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
    (ξ : ℝ), 0 < ξ → ξ < 1 →
    (∀ PQ ∈ LateOwnerSpaceCandidate.normFittedClass model γ α γhat ahat εd εa, ∀ n : ℕ, ∀ hn : 0 < n,
      ENNReal.ofReal (absoluteErrorQuantile (jointSampleLaw PQ.1 PQ.2 n)
        (fun sample => Definitions.DmlEstimator n hn m₁ ρ γhat ahat sample.1 sample.2)
        (∫ z, m₁ z (γ PQ.1) ∂(PQ.2 : Measure Z)) ξ) ≤
      ENNReal.ofReal (Real.sqrt (2/(1-ξ)) *
        (E.C*(εa : ℝ)*(εd : ℝ) + E.A*E.C2*(εd : ℝ)^2 +
          (E.Cm+E.A*E.Cρ)*(Real.sqrt n)⁻¹))) ∧
    (Assumptions.UpperAffineSubcase ρ →
      ∀ PQ ∈ LateOwnerSpaceCandidate.normFittedClass model γ α γhat ahat εd εa, ∀ n : ℕ, ∀ hn : 0 < n,
      ENNReal.ofReal (absoluteErrorQuantile (jointSampleLaw PQ.1 PQ.2 n)
        (fun sample => Definitions.DmlEstimator n hn m₁ ρ γhat ahat sample.1 sample.2)
        (∫ z, m₁ z (γ PQ.1) ∂(PQ.2 : Measure Z)) ξ) ≤
      ENNReal.ofReal (Real.sqrt (2/(1-ξ)) *
        (E.C*(εa : ℝ)*(εd : ℝ) + (E.Cm+E.A*E.Cρ)*(Real.sqrt n)⁻¹)))

/-- For [the conditional-kernel family](hyp:κ), [the complete fixed-radius norm-class upper
statement holds](goal), including its general and affine-score quantile bounds with the same
analytic inputs and constants. -/
-- @node: normNaturalClassUpperStatement
lemma normNaturalClassUpperStatement {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W) : NormNaturalClassUpperStatement Z W κ := by
  intro μZ μW _ _ model p ρ m₁ γ α a mean γhat ahat domain εd εa E ξ hξ hξ1
  constructor
  · exact norm_class_uniform_quantile μZ μW model p κ ρ m₁ γ α a mean γhat ahat domain εd εa E ξ hξ hξ1
  · intro hAffine
    exact affine_fixed_kernel_candidate_quantile μZ μW
      (LateOwnerSpaceCandidate.normFittedClass model γ α γhat ahat εd εa) p κ ρ m₁ γ γhat ahat domain εd εa
      (norm_class_to_uniform μZ μW model p κ ρ γ α a mean m₁ domain γhat ahat εd εa E) hAffine ξ hξ hξ1

/-- For [the covariate and outcome spaces](hyp:Z,W) and [the family of conditional kernels](hyp:κ),
[the uniform sequence upper statement](goal) asserts the explicit DML quantile inequalities for
all norm-class candidates under their uniform analytic inputs. One six-constant input family
covers all sample-indexed radius pairs. The general bound contains the product, quadratic and
sampling terms; the affine-score branch removes the quadratic term. -/
-- @node: NormNaturalSequenceUpperStatement
def NormNaturalSequenceUpperStatement (Z W : Type*) [MeasurableSpace Z] [MeasurableSpace W]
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
    (ξ : ℝ), 0 < ξ → ξ < 1 →
    (∀ n : ℕ, ∀ hn : 0 < n, ∀ PQ ∈ LateOwnerSpaceCandidate.normFittedClass model γ α γhat ahat (εd n) (εa n),
      ENNReal.ofReal (absoluteErrorQuantile (jointSampleLaw PQ.1 PQ.2 n)
        (fun sample => Definitions.DmlEstimator n hn m₁ ρ γhat ahat sample.1 sample.2)
        (∫ z, m₁ z (γ PQ.1) ∂(PQ.2 : Measure Z)) ξ) ≤
      ENNReal.ofReal (Real.sqrt (2/(1-ξ)) *
        (E.C*(εa n : ℝ)*(εd n : ℝ) + E.A*E.C2*(εd n : ℝ)^2 +
          (E.Cm+E.A*E.Cρ)*(Real.sqrt n)⁻¹))) ∧
    (Assumptions.UpperAffineSubcase ρ →
      ∀ n : ℕ, ∀ hn : 0 < n, ∀ PQ ∈ LateOwnerSpaceCandidate.normFittedClass model γ α γhat ahat (εd n) (εa n),
      ENNReal.ofReal (absoluteErrorQuantile (jointSampleLaw PQ.1 PQ.2 n)
        (fun sample => Definitions.DmlEstimator n hn m₁ ρ γhat ahat sample.1 sample.2)
        (∫ z, m₁ z (γ PQ.1) ∂(PQ.2 : Measure Z)) ξ) ≤
      ENNReal.ofReal (Real.sqrt (2/(1-ξ)) *
        (E.C*(εa n : ℝ)*(εd n : ℝ) + (E.Cm+E.A*E.Cρ)*(Real.sqrt n)⁻¹)))

/-- For [the conditional-kernel family](hyp:κ), [the complete sample-indexed norm-class upper
statement holds](goal), including its general and affine-score quantile bounds with the same
analytic inputs and constants. -/
-- @node: normNaturalSequenceUpperStatement
lemma normNaturalSequenceUpperStatement {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W) : NormNaturalSequenceUpperStatement Z W κ := by
  intro μZ μW _ _ model p ρ m₁ γ α a mean γhat ahat domain εd εa E ξ hξ hξ1
  constructor
  · intro n hn PQ hPQ
    exact (normNaturalClassUpperStatement κ μZ μW model p ρ m₁ γ α a mean γhat ahat domain
      (εd n) (εa n) (norm_family_at_index μZ μW model p κ ρ γ α a mean m₁ domain γhat ahat εd εa E n)
      ξ hξ hξ1).1 PQ hPQ n hn
  · intro hAffine n hn PQ hPQ
    exact (normNaturalClassUpperStatement κ μZ μW model p ρ m₁ γ α a mean γhat ahat domain
      (εd n) (εa n) (norm_family_at_index μZ μW model p κ ρ γ α a mean m₁ domain γhat ahat εd εa E n)
      ξ hξ hξ1).2 hAffine PQ hPQ n hn

end Papers.GeneralFunctional.NormUpperRepair
