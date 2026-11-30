module

public import Papers.GeneralFunctional.LawMixedBias
public import Papers.GeneralFunctional.LawMain
public import Papers.GeneralFunctional.RieszMomentComponents
public import Papers.GeneralFunctional.GeneralUpperBiasComponents
public import Papers.GeneralFunctional.UpperQuantileComponents
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Papers.GeneralFunctional.AffineScoreComponents
public import Papers.GeneralFunctional.TargetDifferentialComponents
public import Papers.GeneralFunctional.TargetDifferentialLawComponents
public import Papers.GeneralFunctional.PartitionGapScopeComponents
public import Papers.GeneralFunctional.AECase2RiskComponents
public import Papers.GeneralFunctional.CertifiedCase2AlternativesDraft
public import Papers.GeneralFunctional.Case2SourceInvariantBindingDraft
public import Papers.GeneralFunctional.AECase1FeasibilityComponents
public import Papers.GeneralFunctional.AECase1GapComponents
public import Papers.GeneralFunctional.AECase1HellingerComponents
public import Papers.GeneralFunctional.AECase1RateComponents
public import Papers.GeneralFunctional.CaseRadiusScopeComponents
public import Papers.GeneralFunctional.T21
public import Papers.GeneralFunctional.TargetDifferentialLaw
public import Papers.GeneralFunctional.Helpers.Case1Feasibility
public import Papers.GeneralFunctional.Helpers.Case1Gap
public import Papers.GeneralFunctional.Helpers.Case1Hellinger
public import Papers.GeneralFunctional.Helpers.Case1Risk
public import Papers.GeneralFunctional.Helpers.Case2Gap
public import Papers.GeneralFunctional.Helpers.Case2Risk
public import Papers.GeneralFunctional.AffineAxisComponents
public import Papers.GeneralFunctional.AffineCase2GapComponents
public import Papers.GeneralFunctional.AffineCase2TestingComponents
public import Papers.GeneralFunctional.AffineCase2RateComponents
public import Papers.GeneralFunctional.AEAffineAxisComponents
public import Papers.GeneralFunctional.AEAffineCase2FeasibilityComponents
public import Papers.GeneralFunctional.AEAffineCase2GapComponents
public import Papers.GeneralFunctional.AEAffineCase2HellingerComponents
public import Papers.GeneralFunctional.AEAffineCase2RateComponents
public import Papers.GeneralFunctional.AEMixedBias
public import Papers.GeneralFunctional.AEMain
public import Papers.GeneralFunctional.FixedKernelSourceComponents

/-!
# FixedKernelLowerSourceComponents

Existing source interfaces and checked proofs, exported through the module system.
-/

@[expose] public section

-- VERIFIED COMPOSITION INPUT formalization/checks/conditional_family_source_repair/verification/CheckedFixedKernelSource42.lean
section LowerComposePart0

-- BEGIN formalization/checks/conditional_family_source_repair/ConditionalFamilySourceDraft.lean
section MinimalGenericPart1

/-!
Not a canonical source binding.
Author approved one shared conditional kernel (receipt 20261030).
Kernel moments use finite FIBRE integrals only. Global score L1 is optional
for the legacy ordinary condExp bridge, not a prerequisite of the kernel moment.
No all-competitor unconditional L1 neighborhood is required here.
-/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.ConditionalFamilySourceDraft
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]













end Papers.GeneralFunctional.ConditionalFamilySourceDraft


end MinimalGenericPart1
-- END formalization/checks/conditional_family_source_repair/ConditionalFamilySourceDraft.lean

-- BEGIN formalization/checks/conditional_family_source_repair/KernelUpperBiasDraft.lean
section MinimalGenericPart2

/-! analytic upper bridge. Reuses existing bias proof after
replacing true-score ordinary-condExp subtraction by an ACTUAL integrable
kernel remainder. No true-score globalL1 and no all-competitor scoreL1. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.ConditionalFamilySourceDraft
open GeneralUpperBiasComponents
set_option maxHeartbeats 1000000

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]










end Papers.GeneralFunctional.ConditionalFamilySourceDraft






end MinimalGenericPart2
-- END formalization/checks/conditional_family_source_repair/KernelUpperBiasDraft.lean

-- BEGIN formalization/checks/conditional_family_source_repair/KernelWeightedRieszSourceDraft.lean
section MinimalGenericPart3

/-! additive canonical source carriers. Frozen43/group2's48 stay.
The source derivative version is measurable, as required by conditional-prob-
functional(2); no derivation from an arbitrary nonjointmeasurable score is claimed.
The actual target extension certificate is preserved separately, never replaced
by an arbitrary raw nu_m. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.KernelWeightedRieszSourceDraft
open ConditionalFamilySourceDraft
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]















end Papers.GeneralFunctional.KernelWeightedRieszSourceDraft


end MinimalGenericPart3
-- END formalization/checks/conditional_family_source_repair/KernelWeightedRieszSourceDraft.lean

-- BEGIN formalization/checks/conditional_family_source_repair/FixedSourceKernelCompatibilityAddendum.lean
section MinimalGenericPart4

/-! source-scope correction. The SOURCE fixes κ with actual
ConditionalKernelOf P κ. No equality between arbitrary disintegrations and the
canonical density kernel is asserted. Only actual fitted-score L1 is used. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.FixedSourceKernelCompatibilityDraft
open ConditionalFamilySourceDraft
open GeneralUpperBiasComponents
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]















end Papers.GeneralFunctional.FixedSourceKernelCompatibilityDraft







end MinimalGenericPart4
-- END formalization/checks/conditional_family_source_repair/FixedSourceKernelCompatibilityAddendum.lean

-- BEGIN formalization/checks/grounded_statement_source_repairs/fixed_kernel_uniform_addendum/FixedKernelUniformSource5.historical.fragment.lean
section MinimalGenericPart5
/-! ADDENDUM ONLY: append after stable fixed-source endpoint11 and kernel62. The source kernel family is explicitly supplied, training-law-indexed and fixed before Q/scalar/fitted substitutions. No historical cache or production dependency is installed. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.FixedKernelUniformSourceDraft
open ConditionalFamilySourceDraft FixedSourceKernelCompatibilityDraft
section KernelUpperInputs

end KernelUpperInputs
end Papers.GeneralFunctional.FixedKernelUniformSourceDraft

namespace Papers.GeneralFunctional.FixedKernelUniformSourceDraft
open ConditionalFamilySourceDraft FixedSourceKernelCompatibilityDraft
section KernelCandidateInputs


end KernelCandidateInputs
end Papers.GeneralFunctional.FixedKernelUniformSourceDraft

end MinimalGenericPart5
-- END formalization/checks/grounded_statement_source_repairs/fixed_kernel_uniform_addendum/FixedKernelUniformSource5.historical.fragment.lean


section Pin70SourcePart0
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional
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


end Papers.GeneralFunctional

end Pin70SourcePart0

section Pin70SourcePart1
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional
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


end Papers.GeneralFunctional

end Pin70SourcePart1

section Pin70SourcePart2
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.FixedKernelAffineSourceDraft
open ConditionalFamilySourceDraft FixedKernelUniformSourceDraft




end Papers.GeneralFunctional.FixedKernelAffineSourceDraft

end Pin70SourcePart2

section Pin70SourcePart3
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.FixedKernelAffineSourceDraft
open ConditionalFamilySourceDraft FixedKernelUniformSourceDraft

end Papers.GeneralFunctional.FixedKernelAffineSourceDraft

end Pin70SourcePart3

section Pin70SourcePart4
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.FixedKernelPin70SourceDraft
open ConditionalFamilySourceDraft FixedKernelUniformSourceDraft


end Papers.GeneralFunctional.FixedKernelPin70SourceDraft

end Pin70SourcePart4

section Pin70SourcePart5
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.FixedKernelPin70SourceDraft
open FixedKernelUniformSourceDraft FixedKernelAffineSourceDraft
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
  (a : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
  (mean : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ → ℝ)



end Papers.GeneralFunctional.FixedKernelPin70SourceDraft

end Pin70SourcePart5


end LowerComposePart0

-- VERIFIED COMPOSITION INPUT formalization/checks/conditional_family_source_repair/AEIntegrableFixedKernelCompatibilityAddendum.lean
section LowerComposePart1

/-! AE-integrable fixed-score bridge. Root stages the immutable
MinimalFixedSourceKernel30.lean as MinimalFixedSourceKernel30.lean
or composites bodies. No new explicit Measurable F, joint-rho measurability,
coefficient L1, kernel uniqueness or StandardBorel assumption is introduced. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.FixedSourceKernelCompatibilityDraft
open ConditionalFamilySourceDraft
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- [For an actual integrable observation function, its conditional expectation agrees almost everywhere with integration against the fixed source kernel. Almost-everywhere strong measurability suffices; no separately measurable raw function is required.](goal) Use [the training probability law](hyp:P), [the actual fixed conditional kernel](hyp:κ), [the actual disintegration identity](hyp:hκ), [the actual observation integrand](hyp:F), [integrability of the actual observation function](hyp:hF). -/
lemma conditional_expectation_of_fixed_kernel_integrable
    (P : ProbabilityMeasure (Z × W)) (κ : Kernel Z W)
    (hκ : ConditionalKernelOf P κ) (F : Z × W → ℝ)
    (hF : Integrable F (P : Measure (Z × W))) :
    ((P : Measure (Z × W))[F |
      MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)])
      =ᵐ[(P : Measure (Z × W))]
        (fun o => ∫ w, F (o.1,w) ∂κ o.1) := by
  let : IsMarkovKernel κ := hκ.1
  let G := hF.aestronglyMeasurable.mk F
  have hFG : F =ᵐ[(P : Measure (Z × W))] G := hF.aestronglyMeasurable.ae_eq_mk
  have hG : Measurable G := hF.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hGI : Integrable G (P : Measure (Z × W)) := hF.congr hFG
  have hGCE := conditional_expectation_of_fixed_kernel P κ hκ G hG hGI
  have hJoint : F =ᵐ[(trainingMarginal P : Measure Z).compProd κ] G := by
    rw [hκ.2]
    exact hFG
  have hFibre := Measure.ae_ae_of_ae_compProd hJoint
  have hMeans : (fun z => ∫ w, F (z,w) ∂κ z)
      =ᵐ[(trainingMarginal P : Measure Z)] (fun z => ∫ w, G (z,w) ∂κ z) :=
    hFibre.mono fun z hz => integral_congr_ae hz
  have hPull := ae_of_ae_map measurable_fst.aemeasurable hMeans.symm
  exact (condExp_congr_ae hFG).trans (hGCE.trans hPull)

/-- [A measurable integrable covariate function factors the actual conditional expectation and agrees almost everywhere with the original integrand’s fixed-kernel conditional mean.](goal) Use [the training probability law](hyp:P), [the actual fixed conditional kernel](hyp:κ), [the actual disintegration identity](hyp:hκ), [the actual observation integrand](hyp:F), [integrability of the actual observation function](hyp:hF). -/
lemma fixed_kernel_conditional_factor_integrable
    (P : ProbabilityMeasure (Z × W)) (κ : Kernel Z W)
    (hκ : ConditionalKernelOf P κ) (F : Z × W → ℝ)
    (hF : Integrable F (P : Measure (Z × W))) :
    ∃ g : Z → ℝ, Measurable g ∧ Integrable g (trainingMarginal P : Measure Z) ∧
      ((P : Measure (Z × W))[F |
        MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)])
        =ᵐ[(P : Measure (Z × W))] (fun o => g o.1) ∧
      g =ᵐ[(trainingMarginal P : Measure Z)] (fun z => ∫ w, F (z,w) ∂κ z) := by
  let : IsMarkovKernel κ := hκ.1
  let G := hF.aestronglyMeasurable.mk F
  have hFG : F =ᵐ[(P : Measure (Z × W))] G := hF.aestronglyMeasurable.ae_eq_mk
  have hG : Measurable G := hF.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hGI : Integrable G (P : Measure (Z × W)) := hF.congr hFG
  let g : Z → ℝ := fun z => ∫ w, G (z,w) ∂κ z
  have hg : Measurable g := hG.stronglyMeasurable.integral_kernel_prod_right'.measurable
  have hGCE := conditional_expectation_of_fixed_kernel P κ hκ G hG hGI
  have hCg : ((P : Measure (Z × W))[F |
      MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)])
      =ᵐ[(P : Measure (Z × W))] (fun o => g o.1) :=
    (condExp_congr_ae hFG).trans hGCE
  have hgiJoint : Integrable (fun o : Z × W => g o.1) (P : Measure (Z × W)) :=
    (integrable_condExp (μ := (P : Measure (Z × W))) (m :=
      MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)) (f := F)).congr hCg
  have hgi : Integrable g (trainingMarginal P : Measure Z) :=
    (integrable_map_measure hg.aestronglyMeasurable measurable_fst.aemeasurable).mpr hgiJoint
  have hJoint : F =ᵐ[(trainingMarginal P : Measure Z).compProd κ] G := by
    rw [hκ.2]
    exact hFG
  have hFibre := Measure.ae_ae_of_ae_compProd hJoint
  have hgEq : g =ᵐ[(trainingMarginal P : Measure Z)]
      (fun z => ∫ w, F (z,w) ∂κ z) :=
    hFibre.mono fun z hz => (integral_congr_ae hz).symm
  exact ⟨g,hg,hgi,hCg,hgEq⟩

end Papers.GeneralFunctional.FixedSourceKernelCompatibilityDraft

end LowerComposePart1

-- VERIFIED COMPOSITION INPUT formalization/checks/fixed_kernel_lower_consumer_audit/FixedKernelLowerRieszProposal.lean
section LowerComposePart2

-- REQUIRED composition dependency: AEIntegrableFixedKernelCompatibilityAddendum.lean
-- after its fixed-kernel substrate; no standalone compilation claim.

/-! additive proposal. No source tags. No kernel uniqueness or
all-shift joint L1 assumption. The affine mean premise in the last bridge is a
local derived-lemma input, supplied by group2's actual-kernel affine mean lemma;
it is not proposed as an extra source assumption. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.FixedKernelLowerConsumerProposal

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- [At one actual law pair, the source Riesz data specify the dense linear nuisance domain, measurable nonzero score derivative, negative auxiliary quotient and bounded target-moment extension. No identity with a totalized raw-density derivative is imposed.](goal) Use [the actual training and target laws](hyp:P,Q), [the true regression version](hyp:γ), [the auxiliary version](hyp:α), [the target representer](hyp:νm), [the conditional-score derivative](hyp:νρ), [the target moment map](hyp:m₁), [the nuisance function domain](hyp:H). -/
structure SourceRieszAt (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (γ α νm νρ : Z → ℝ) (m₁ : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ)) : Prop where
  dense : Assumptions.IsDenseFunctionDomain P H
  true_mem : γ ∈ H
  linear : ∀ z, LinearOnDomain H (m₁ z)
  derivative_measurable : Measurable νρ
  derivative_nonzero : ∀ᵐ z ∂(trainingMarginal P : Measure Z), νρ z ≠ 0
  auxiliary_quotient : ∀ᵐ z ∂(trainingMarginal P : Measure Z), α z = -νm z / νρ z
  representation : ∃ _hν : MemLp νm 2 (trainingMarginal P : Measure Z),
    ∃ L : StrongDual ℝ (PopulationL2 P),
      (∀ h : PopulationL2 P, L h = ∫ z, (h : Z → ℝ) z * νm z
        ∂(trainingMarginal P : Measure Z)) ∧
      (∀ h ∈ H, ∃ hh : MemLp h 2 (trainingMarginal P : Measure Z),
        L (hh.toLp h) = ∫ z, m₁ z h ∂(Q : Measure Z))

/-- [Every model law pair has the source Riesz data, and the same training-law-indexed conditional kernel gives the genuine local shifted-score derivative. Finite conditional score integrals are required only on the stated local domains.](goal) Use [the law-pair model](hyp:model), [the actual fixed conditional kernel](hyp:κ), [the true regression version](hyp:γ), [the auxiliary version](hyp:α), [the target representer](hyp:νm), [the conditional-score derivative](hyp:νρ), [the target moment map](hyp:m₁), [the observation score](hyp:ρ), [the nuisance function domain](hyp:H). -/
def SourceFixedKernelRieszObjects
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (νρ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (H : Set (Z → ℝ)) : Prop :=
  ∀ PQ ∈ model,
    SourceRieszAt PQ.1 PQ.2 (γ PQ.1) (α PQ.1 PQ.2) (νm PQ.1 PQ.2) (νρ PQ.1) m₁ H ∧
    IsMarkovKernel (κ PQ.1) ∧
    (trainingMarginal PQ.1 : Measure Z).compProd (κ PQ.1) = (PQ.1 : Measure (Z × W)) ∧
    ∀ᵐ z ∂(trainingMarginal PQ.1 : Measure Z),
      (∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Ioo (-δ) δ,
        Integrable (fun w => ρ (z,w) (γ PQ.1 z+a)) (κ PQ.1 z)) ∧
      HasDerivAt (fun a => ∫ w, ρ (z,w) (γ PQ.1 z+a) ∂κ PQ.1 z) (νρ PQ.1 z) 0

-- keep: Currently unused saved-checkpoint/API compatibility endpoint legacy_riesz_to_source_core in FixedKernelLowerSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [The stronger legacy raw-density Riesz interface supplies the source Riesz core at the same model law pair. No converse raw-derivative identity is asserted.](goal) Use [the actual training and target laws](hyp:P,Q), [the outcome reference](hyp:μW), [the law-pair model](hyp:model), [the training density presentation](hyp:p), [the true regression version](hyp:γ), [the auxiliary version](hyp:α), [the target representer](hyp:νm), [the conditional-score derivative](hyp:νρ), [the target moment map](hyp:m₁), [the observation score](hyp:ρ), [the nuisance function domain](hyp:H), [the stronger legacy raw-density Riesz data](hyp:h), [membership of the actual law pair in the model](hyp:hPQ). -/
lemma legacy_riesz_to_source_core
    (μW : Measure W) (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (νρ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (H : Set (Z → ℝ))
    (h : Assumptions.LinearRieszObjects μW model p γ α νm νρ m₁ ρ H)
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z) (hPQ : (P,Q) ∈ model) :
    SourceRieszAt P Q (γ P) (α P Q) (νm P Q) (νρ P) m₁ H := by
  obtain ⟨hD,hγ,hLin,hMeas,hNZ,_hRaw,hA,hν,L,hRep,hAgree⟩ := h (P,Q) hPQ
  exact ⟨hD,hγ,hLin,hMeas,hNZ,hA,hν,L,hRep,hAgree⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint source_core_target_extension in FixedKernelLowerSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [The source Riesz core supplies true-nuisance domain membership and a bounded extension agreeing with the target moment on every domain function.](goal) Use [the actual training and target laws](hyp:P,Q), [the true regression version](hyp:γ), [the auxiliary version](hyp:α), [the target representer](hyp:νm), [the conditional-score derivative](hyp:νρ), [the target moment map](hyp:m₁), [the nuisance function domain](hyp:H), [the fixed-kernel source Riesz data](hyp:h). -/
lemma source_core_target_extension
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (γ α νm νρ : Z → ℝ) (m₁ : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ))
    (h : SourceRieszAt P Q γ α νm νρ m₁ H) :
    γ ∈ H ∧ ∃ L : StrongDual ℝ (PopulationL2 P),
      ∀ f ∈ H, ∃ hf : MemLp f 2 (trainingMarginal P : Measure Z),
        L (hf.toLp f) = ∫ z, m₁ z f ∂(Q : Measure Z) := by
  obtain ⟨_hν,L,_hRep,hAgree⟩ := h.representation
  exact ⟨h.true_mem,L,hAgree⟩

/-- [The actual conditional mean identity and negative Riesz quotient give the population target correction and its genuine integrability. The conditional mean identity is a derived affine-mean input, not a newly assumed source rate.](goal) Use [the actual training and target laws](hyp:P,Q), [the true regression version](hyp:γ), [the auxiliary version](hyp:α), [the target representer](hyp:νm), [the conditional-score derivative](hyp:νρ), [the selected bounded regression derivative](hyp:βg), [the target moment map](hyp:m₁), [the nuisance function domain](hyp:H), [the fixed-kernel source Riesz data](hyp:h), [the comparison nuisance](hyp:g), [the comparison’s domain membership](hyp:hg), [the actual fixed-kernel affine mean identity](hyp:hMean). -/
lemma source_core_target_correction_from_mean
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (γ α νm νρ βg : Z → ℝ) (m₁ : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ))
    (h : SourceRieszAt P Q γ α νm νρ m₁ H) (g : Z → ℝ) (hg : g ∈ H)
    (hMean : βg =ᵐ[(trainingMarginal P : Measure Z)] fun z => νρ z * (g z-γ z)) :
    Integrable (fun z => α z*βg z) (trainingMarginal P : Measure Z) ∧
      (∫ z, m₁ z γ ∂(Q : Measure Z)) = (∫ z, m₁ z g ∂(Q : Measure Z)) +
        ∫ z, α z*βg z ∂(trainingMarginal P : Measure Z) := by
  obtain ⟨hν,L,hRep,hExt⟩ := h.representation
  have hDrift := AffineScoreComponents.domain_target_difference P Q m₁ H νm L hν hRep hExt
    γ g h.true_mem hg
  have hA : (fun z => α z*βg z) =ᵐ[(trainingMarginal P : Measure Z)]
      -(fun z => νm z*(g z-γ z)) := by
    filter_upwards [hMean,h.auxiliary_quotient,h.derivative_nonzero] with z hm ha hn
    change α z*βg z = -(νm z*(g z-γ z))
    rw [hm,ha]
    field_simp
  refine ⟨hDrift.1.neg.congr hA.symm, ?_⟩
  have hIA : (∫ z, α z*βg z ∂(trainingMarginal P : Measure Z)) =
      -(∫ z, νm z*(g z-γ z) ∂(trainingMarginal P : Measure Z)) := by
    rw [integral_congr_ae hA]
    exact integral_neg _
  rw [hIA]
  linarith [hDrift.2]

/-- [A known measurable mean of this actual integrable score under the source kernel is a conditional-expectation version. The raw integrand need only be integrable, not pointwise measurable.](goal) Use [the training probability law](hyp:P), [the actual fixed conditional kernel](hyp:κ), [the actual disintegration identity](hyp:hκ), [the actual observation integrand](hyp:F), [integrability of the actual observation function](hyp:hF), [the target moment map](hyp:m), [the moment-integrability witness](hyp:_hm), [the known measurable conditional mean identity](hyp:hKnown). -/
lemma conditional_expectation_of_known_fixed_kernel_mean
    (P : ProbabilityMeasure (Z × W)) (κ : Kernel Z W) [IsMarkovKernel κ]
    (hκ : (trainingMarginal P : Measure Z).compProd κ = (P : Measure (Z × W)))
    (F : Z × W → ℝ) (hF : Integrable F (P : Measure (Z × W)))
    (m : Z → ℝ) (_hm : Measurable m)
    (hKnown : (fun z => ∫ w, F (z,w) ∂κ z) =ᵐ[(trainingMarginal P : Measure Z)] m) :
    ((P : Measure (Z × W))[F |
      MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)])
      =ᵐ[(P : Measure (Z × W))] (fun o => m o.1) := by
  have hCE := FixedSourceKernelCompatibilityDraft.conditional_expectation_of_fixed_kernel_integrable
    P κ ⟨inferInstance,hκ⟩ F hF
  have hPull := ae_of_ae_map measurable_fst.aemeasurable hKnown
  exact hCE.trans hPull

/-- [For this one actual integrable observation function, the represented-density conditional ratio equals its known fixed-kernel mean almost everywhere. No whole-family kernel uniqueness is inferred.](goal) Use [the reference measures](hyp:μZ,μW), [the training probability law](hyp:P), [the training density presentation](hyp:p), [the training density representation](hyp:hp), [the actual fixed conditional kernel](hyp:κ), [the actual disintegration identity](hyp:hκ), [the actual observation integrand](hyp:F), [integrability of the actual observation function](hyp:hF), [the target moment map](hyp:m), [measurability of the known conditional mean](hyp:hm), [the known measurable conditional mean identity](hyp:hKnown). -/
lemma density_ratio_eq_known_fixed_kernel_mean
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (p : Z × W → ℝ)
    (hp : RepresentsDensity (μZ.prod μW) P p)
    (κ : Kernel Z W) [IsMarkovKernel κ]
    (hκ : (trainingMarginal P : Measure Z).compProd κ = (P : Measure (Z × W)))
    (F : Z × W → ℝ) (hF : Integrable F (P : Measure (Z × W)))
    (m : Z → ℝ) (hm : Measurable m)
    (hKnown : (fun z => ∫ w, F (z,w) ∂κ z) =ᵐ[(trainingMarginal P : Measure Z)] m) :
    (fun z => (∫ w, F (z,w)*p (z,w) ∂μW)/marginalDensity μW p z)
      =ᵐ[(trainingMarginal P : Measure Z)] m := by
  obtain ⟨v,hv,_hvi,hFactor,_hWeighted,hRatio⟩ :=
    AffineScoreComponents.conditional_ratio_factor μZ μW P p F hp hF
  have hCE := conditional_expectation_of_known_fixed_kernel_mean P κ hκ F hF m hm hKnown
  rw [hFactor] at hCE
  have hEq : v =ᵐ[(trainingMarginal P : Measure Z)] m := by
    change ∀ᵐ z ∂(P : Measure (Z × W)).map Prod.fst, v z=m z
    exact (ae_map_iff measurable_fst.aemeasurable (measurableSet_eq_fun hv hm)).mpr hCE
  filter_upwards [hRatio,hEq] with z hr he
  exact hr.trans he

/-- [The fixed-kernel affine mean identity yields the same raw-presentation target correction used by the lower proof, with integrability for the actual score and target moment preserved.](goal) Use [the reference measures](hyp:μZ,μW), [the actual training and target laws](hyp:P,Q), [the true regression version](hyp:γ), [the auxiliary version](hyp:α), [the target representer](hyp:νm), [the conditional-score derivative](hyp:νρ), [the target moment map](hyp:m₁), [the nuisance function domain](hyp:H), [the fixed-kernel source Riesz data](hyp:h), [the actual fixed conditional kernel](hyp:κ), [the actual disintegration identity](hyp:hκ), [the observation score](hyp:ρ), [the comparison nuisance](hyp:g), [the comparison’s domain membership](hyp:hg), [the actual fixed-kernel affine mean identity](hyp:hMean), [the actual raw training density](hyp:pRaw), [the admissible literal density presentation](hyp:hRaw), [integrability of the actual observation function](hyp:hF), [the score-derivative version](hyp:a), [the nonnegative auxiliary bound](hyp:hA). -/
lemma source_affine_target_raw_correction_from_kernel_mean
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (γ α νm νρ : Z → ℝ) (m₁ : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ))
    (h : SourceRieszAt P Q γ α νm νρ m₁ H)
    (κ : Kernel Z W) [IsMarkovKernel κ]
    (hκ : (trainingMarginal P : Measure Z).compProd κ = (P : Measure (Z × W)))
    (ρ : Z × W → ℝ → ℝ) (g : Z → ℝ) (hg : g ∈ H)
    (hMean : (fun z => ∫ w, ρ (z,w) (g z) ∂κ z)
      =ᵐ[(trainingMarginal P : Measure Z)] (fun z => νρ z*(g z-γ z)))
    (pRaw : Z × W → ℝ) (hRaw : RepresentsDensity (μZ.prod μW) P pRaw)
    (hF : Integrable (fun o => ρ o (g o.1)) (P : Measure (Z × W)))
    (a : Z → ℝ) (hA : α =ᵐ[(trainingMarginal P : Measure Z)] a) :
    Integrable (fun z => a z*(∫ w, ρ (z,w) (g z)*pRaw (z,w) ∂μW)) μZ ∧
      (∫ z, m₁ z γ ∂(Q : Measure Z)) = (∫ z, m₁ z g ∂(Q : Measure Z)) +
        ∫ z, a z*(∫ w, ρ (z,w) (g z)*pRaw (z,w) ∂μW) ∂μZ := by
  have hgMeas := (h.dense.2.2.2.1 g hg).1
  have hγMeas := (h.dense.2.2.2.1 γ h.true_mem).1
  have hm : Measurable (fun z => νρ z*(g z-γ z)) := h.derivative_measurable.mul (hgMeas.sub hγMeas)
  have hRatio := density_ratio_eq_known_fixed_kernel_mean μZ μW P pRaw hRaw κ hκ
    (fun o => ρ o (g o.1)) hF _ hm hMean
  have hBase := source_core_target_correction_from_mean P Q γ α νm νρ
    (fun z => conditionalScoreMean μW pRaw ρ z (g z)) m₁ H h g hg hRatio
  have hAE : (fun z => α z*conditionalScoreMean μW pRaw ρ z (g z))
      =ᵐ[(trainingMarginal P : Measure Z)] (fun z => a z*conditionalScoreMean μW pRaw ρ z (g z)) := by
    filter_upwards [hA] with z hz
    rw [hz]
  have hOut := AffineScoreComponents.weighted_conditional_integral μZ μW P pRaw
    (fun o => ρ o (g o.1)) a hRaw hF (hBase.1.congr hAE)
  refine ⟨hOut.1, ?_⟩
  have hI := (integral_congr_ae hAE).trans hOut.2
  exact hBase.2.trans (congrArg (fun x => (∫ z, m₁ z g ∂(Q : Measure Z))+x) hI)

end Papers.GeneralFunctional.FixedKernelLowerConsumerProposal

end LowerComposePart2

-- VERIFIED COMPOSITION INPUT formalization/checks/fixed_kernel_lower_consumer_audit/LowerRieszInput.fragment.lean
section LowerComposePart3
/-! Append after FixedKernelLowerRieszProposal and group2's actual-kernel affine
mean lemma. This retains the old tuple shape for unchanged extension
proof bodies, replacing the raw derivative equality slot by actual kernel data. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.FixedKernelLowerConsumerProposal
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- [The lower source data retain the Riesz core and one genuine conditional kernel and derivative domain at each model law pair, without requiring equality to the totalized raw-density derivative.](goal) Use [the outcome reference](hyp:_μW), [the law-pair model](hyp:model), [the density argument](hyp:_p), [the true regression version](hyp:γ), [the auxiliary version](hyp:α), [the target representer](hyp:νm), [the conditional-score derivative](hyp:νρ), [the target moment map](hyp:m₁), [the observation score](hyp:ρ), [the nuisance function domain](hyp:H). -/
def SourceLowerRieszObjects
    (_μW : Measure W) (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (_p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (νρ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (H : Set (Z → ℝ)) : Prop :=
  ∀ PQ ∈ model,
    Assumptions.IsDenseFunctionDomain PQ.1 H ∧ γ PQ.1 ∈ H ∧
    (∀ z, LinearOnDomain H (m₁ z)) ∧ Measurable (νρ PQ.1) ∧
    (∀ᵐ z ∂(trainingMarginal PQ.1 : Measure Z), νρ PQ.1 z ≠ 0) ∧
    (∃ κ : Kernel Z W,
      ConditionalFamilySourceDraft.SharedKernelDerivativeDomain PQ.1 κ ρ (γ PQ.1) (νρ PQ.1)) ∧
    (∀ᵐ z ∂(trainingMarginal PQ.1 : Measure Z),
      α PQ.1 PQ.2 z = -νm PQ.1 PQ.2 z / νρ PQ.1 z) ∧
    ∃ _hν : MemLp (νm PQ.1 PQ.2) 2 (trainingMarginal PQ.1 : Measure Z),
    ∃ L : StrongDual ℝ (PopulationL2 PQ.1),
      (∀ h : PopulationL2 PQ.1, L h = ∫ z, (h : Z → ℝ) z * νm PQ.1 PQ.2 z
        ∂(trainingMarginal PQ.1 : Measure Z)) ∧
      (∀ h ∈ H, ∃ hh : MemLp h 2 (trainingMarginal PQ.1 : Measure Z),
        L (hh.toLp h) = ∫ z, m₁ z h ∂(PQ.2 : Measure Z))

/-- [The author-fixed conditional kernel and full source Riesz data supply the lower consumer interface at each actual model pair.](goal) Use [the outcome reference](hyp:μW), [the law-pair model](hyp:model), [the training density presentation](hyp:p), [the actual fixed conditional kernel](hyp:κ), [the true regression version](hyp:γ), [the auxiliary version](hyp:α), [the target representer](hyp:νm), [the conditional-score derivative](hyp:νρ), [the target moment map](hyp:m₁), [the observation score](hyp:ρ), [the nuisance function domain](hyp:H), [the fixed-kernel source Riesz data](hyp:hSource). -/
lemma fixed_source_riesz_to_lower
    (μW : Measure W) (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (νρ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (H : Set (Z → ℝ))
    (hSource : SourceFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ H) :
    SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ H := by
  intro PQ hPQ
  obtain ⟨h,hMarkov,hκ,hDer⟩ := hSource PQ hPQ
  obtain ⟨hν,L,hRep,hAgree⟩ := h.representation
  refine ⟨h.dense,h.true_mem,h.linear,h.derivative_measurable,h.derivative_nonzero,
    ⟨κ PQ.1,⟨⟨hMarkov,hκ⟩,?_⟩⟩,h.auxiliary_quotient,hν,L,hRep,hAgree⟩
  filter_upwards [hDer,h.derivative_nonzero] with z hd hn
  exact ⟨hd.1,hd.2,hn⟩

/-- [The lower fixed-kernel Riesz interface contains the same source Riesz core at the selected model law pair.](goal) Use [the actual training and target laws](hyp:P,Q), [the outcome reference](hyp:μW), [the law-pair model](hyp:model), [the training density presentation](hyp:p), [the true regression version](hyp:γ), [the auxiliary version](hyp:α), [the target representer](hyp:νm), [the conditional-score derivative](hyp:νρ), [the target moment map](hyp:m₁), [the observation score](hyp:ρ), [the nuisance function domain](hyp:H), [the fixed-kernel source Riesz data](hyp:hRiesz), [membership of the actual law pair in the model](hyp:hPQ). -/
lemma lower_riesz_core
    (μW : Measure W) (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (νρ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (H : Set (Z → ℝ))
    (hRiesz : SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ H)
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z) (hPQ : (P,Q) ∈ model) :
    SourceRieszAt P Q (γ P) (α P Q) (νm P Q) (νρ P) m₁ H := by
  obtain ⟨hD,hγ,hLin,hMeas,hNZ,_hKernel,hA,hν,L,hRep,hAgree⟩ := hRiesz (P,Q) hPQ
  exact ⟨hD,hγ,hLin,hMeas,hNZ,hA,hν,L,hRep,hAgree⟩

/-- [For the actual integrable true score, the existing zero conditional-moment condition implies zero mean under the same fixed conditional kernel. This does not add moment zero as an independent lower-theorem premise.](goal) Use [the training probability law](hyp:P), [the actual fixed conditional kernel](hyp:κ), [the observation score](hyp:ρ), [the true regression version](hyp:γ), [the conditional-score derivative](hyp:νρ), [the genuine local kernel derivative domain](hyp:hDerivative), [integrability of the actual observation function](hyp:hF), [the actual zero score-moment condition](hyp:hScore). -/
lemma legacy_true_moment_to_fixed_kernel
    (P : ProbabilityMeasure (Z × W)) (κ : Kernel Z W)
    (ρ : Z × W → ℝ → ℝ) (γ νρ : Z → ℝ)
    (hDerivative : ConditionalFamilySourceDraft.SharedKernelDerivativeDomain P κ ρ γ νρ)
    (hF : Integrable (fun o => ρ o (γ o.1)) (P : Measure (Z × W)))
    (hScore : Definitions.ScoreMoment P (fun _ => γ) ρ) :
    ConditionalFamilySourceDraft.KernelScoreMoment P κ ρ γ := by
  let : IsMarkovKernel κ := hDerivative.1.1
  obtain ⟨v,hv,_hvInt,hCE,hMean⟩ :=
    FixedSourceKernelCompatibilityDraft.fixed_kernel_conditional_factor_integrable
      P κ hDerivative.1 (fun o => ρ o (γ o.1)) hF
  have hZeroJoint : (fun o : Z × W => v o.1) =ᵐ[(P : Measure (Z × W))] 0 :=
    hCE.symm.trans hScore
  have hZero : v =ᵐ[(trainingMarginal P : Measure Z)] 0 := by
    change ∀ᵐ z ∂(P : Measure (Z × W)).map Prod.fst, v z=0
    exact (ae_map_iff measurable_fst.aemeasurable
      (measurableSet_eq_fun hv measurable_const)).mpr hZeroJoint
  have hKnown := hMean.symm.trans hZero
  have hFprod : Integrable (fun o => ρ o (γ o.1))
      ((trainingMarginal P : Measure Z).compProd κ) := by
    rw [hDerivative.1.2]
    exact hF
  have hFibres := ((Measure.integrable_compProd_iff hFprod.aestronglyMeasurable).mp hFprod).1
  refine ⟨hDerivative.1, ?_⟩
  filter_upwards [hFibres,hKnown] with z hz h0
  exact ⟨hz,h0⟩

/-- [The source lower Riesz data, actual integrable score and affine fixed-kernel mean identity yield the original population correction on the supplied raw density presentation.](goal) Use [the reference measures](hyp:μZ,μW), [the actual training and target laws](hyp:P,Q), [the law-pair model](hyp:model), [the training density presentation](hyp:p), [the true regression version](hyp:γ), [the auxiliary version](hyp:α), [the target representer](hyp:νm), [the conditional-score derivative](hyp:νρ), [the target moment map](hyp:m₁), [the observation score](hyp:ρ), [the nuisance function domain](hyp:H), [the fixed-kernel source Riesz data](hyp:hRiesz), [the required integrability certificate](hyp:hInt), [the affine-score representation](hyp:hAffine), [membership in the actual function domain](hyp:hMember), [the represented joint density](hyp:_hp), [the actual zero score-moment condition](hyp:hScore), [the comparison nuisance](hyp:g), [the comparison’s domain membership](hyp:hg), [the actual raw training density](hyp:pRaw), [the admissible literal density presentation](hyp:hRaw), [integrability of the actual observation function](hyp:hF), [the score-derivative version](hyp:a), [the nonnegative auxiliary bound](hyp:hA). -/
lemma lower_affine_target_raw_correction
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (νρ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (H : Set (Z → ℝ))
    (hRiesz : SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ H)
    (hInt : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ H)
    (hAffine : Assumptions.MixedBiasAffineScore ρ)
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z) (hMember : (P,Q) ∈ model)
    (_hp : RepresentsDensity (μZ.prod μW) P (p P))
    (hScore : Definitions.ScoreMoment P γ ρ) (g : Z → ℝ) (hg : g ∈ H)
    (pRaw : Z × W → ℝ) (hRaw : RepresentsDensity (μZ.prod μW) P pRaw)
    (hF : Integrable (fun o => ρ o (g o.1)) (P : Measure (Z × W)))
    (a : Z → ℝ) (hA : α P Q =ᵐ[(trainingMarginal P : Measure Z)] a) :
    Integrable (fun z => a z*(∫ w, ρ (z,w) (g z)*pRaw (z,w) ∂μW)) μZ ∧
      Definitions.CsTargetFunctional m₁ γ P Q = (∫ z, m₁ z g ∂(Q : Measure Z)) +
        ∫ z, a z*(∫ w, ρ (z,w) (g z)*pRaw (z,w) ∂μW) ∂μZ := by
  have hCore := lower_riesz_core μW model p γ α νm νρ m₁ ρ H hRiesz P Q hMember
  obtain ⟨κ,hDerivative⟩ := (hRiesz (P,Q) hMember).2.2.2.2.2.1
  let : IsMarkovKernel κ := hDerivative.1.1
  have hMoment := legacy_true_moment_to_fixed_kernel P κ ρ (γ P) (νρ P) hDerivative
    (hInt (P,Q) hMember).2.1 hScore
  have hAll := FixedKernelAffineSourceDraft.affine_kernel_mean_difference P κ ρ (γ P) (νρ P)
    hMoment hDerivative hAffine
  have hMean : (fun z => ∫ w, ρ (z,w) (g z) ∂κ z)
      =ᵐ[(trainingMarginal P : Measure Z)] (fun z => νρ P z*(g z-γ P z)) := by
    filter_upwards [hAll] with z hz
    exact hz (g z)
  exact source_affine_target_raw_correction_from_kernel_mean μZ μW P Q
    (γ P) (α P Q) (νm P Q) (νρ P) m₁ H hCore κ hMoment.1.2 ρ g hg hMean pRaw hRaw hF a hA
end Papers.GeneralFunctional.FixedKernelLowerConsumerProposal

end LowerComposePart3

-- VERIFIED COMPOSITION INPUT formalization/checks/fixed_kernel_lower_consumer_audit/PublicLowerRebase.historical.fragment.lean
section LowerComposePart4
/-! additive lower rebase, generated from exact current production
proof bodies. No source tags, no model/result premises, no kernel uniqueness.
Compose after the owned core proposal, LowerRieszInput.fragment, and group2
actual-kernel affine helper. This is not a verified public endpoint yet. -/

-- SOURCE MODULE: AffinePathFactory

set_option autoImplicit true
open Papers.GeneralFunctional
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.FixedKernelLowerRebased.AffineScoreComponents
/-- [Along the admitted auxiliary-invariant path, the actual target is affine in the path parameter with the displayed intercept and slope.](goal) Use [the reference spaces](hyp:Z,W), [the reference measures](hyp:μZ,μW), [the actual training and target laws](hyp:P,Q), [the law-pair model](hyp:model), [the training density presentation](hyp:p), [the true regression version](hyp:γ), [the auxiliary version](hyp:α), [the target representer](hyp:νm), [the conditional-score derivative](hyp:νρ), [the target moment map](hyp:m₁), [the observation score](hyp:ρ), [the nuisance function domain](hyp:H), [the fixed-kernel source Riesz data](hyp:hRiesz), [the required integrability certificate](hyp:hInt), [the affine-score representation](hyp:hAffine), [the anchor training density](hyp:p₀), [the training raw-density increment](hyp:dp), [the anchor target density](hyp:q₀), [the target raw-density increment](hyp:dq), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [membership in the actual function domain](hyp:hMember), [the selected class-version certificate](hyp:hSel), [the represented training law identity](hyp:hP), [the represented target law identity](hyp:hQ), [the actual zero score-moment condition](hyp:hScore), [the comparison nuisance](hyp:g), [the comparison’s domain membership](hyp:hg), [integrability of the actual observation function](hyp:hF), [the bounded auxiliary version](hyp:w), [the nonnegative auxiliary bound](hyp:hA). -/
lemma target_affine_on_alpha_invariant_path {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (νρ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (H : Set (Z → ℝ))
    (hRiesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ H)
    (hInt : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ H)
    (hAffine : Assumptions.MixedBiasAffineScore ρ)
    (P : ℝ → ProbabilityMeasure (Z × W)) (Q : ℝ → ProbabilityMeasure Z)
    (p₀ dp : Z × W → ℝ) (q₀ dq : Z → ℝ) (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hMember : ∀ t : ℝ, |t| ≤ a₀ → (P t,Q t) ∈ model)
    (hSel : ∀ t : ℝ, |t| ≤ a₀ → RepresentsDensity (μZ.prod μW) (P t) (p (P t)))
    (hP : ∀ t : ℝ, |t| ≤ a₀ → RepresentsDensity (μZ.prod μW) (P t) (Definitions.affineDensity p₀ dp t))
    (hQ : ∀ t : ℝ, |t| ≤ a₀ → RepresentsDensity μZ (Q t) (Definitions.affineDensity q₀ dq t))
    (hScore : ∀ t : ℝ, |t| ≤ a₀ → Definitions.ScoreMoment (P t) γ ρ)
    (g : Z → ℝ) (hg : g ∈ H)
    (hF : ∀ t : ℝ, |t| ≤ a₀ → Integrable (fun o => ρ o (g o.1)) (P t : Measure (Z × W)))
    (w : Z → ℝ) (hA : ∀ t : ℝ, |t| ≤ a₀ → α (P t) (Q t) =ᵐ[(trainingMarginal (P t) : Measure Z)] w) :
    ∃ A B : ℝ, ∀ t : ℝ, |t| ≤ a₀ → Definitions.CsTargetFunctional m₁ γ (P t) (Q t)=A*t+B := by
  let F := fun o : Z × W => ρ o (g o.1)
  let X := fun t => Definitions.CsTargetFunctional m₁ γ (P t) (Q t)
  let M := fun t => ∫ z, m₁ z g ∂(Q t : Measure Z)
  let R := fun t => ∫ z, w z*(∫ v, F (z,v)*Definitions.affineDensity p₀ dp t (z,v) ∂μW) ∂μZ
  have hCorr (t : ℝ) (ht : |t| ≤ a₀) := Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.lower_affine_target_raw_correction μZ μW model p γ α νm νρ m₁ ρ H
    hRiesz hInt hAffine (P t) (Q t) (hMember t ht) (hSel t ht) (hScore t ht) g hg
    (Definitions.affineDensity p₀ dp t) (hP t ht) (hF t ht) w (hA t ht)
  have hId (t : ℝ) (ht : |t| ≤ a₀) : X t=M t+R t := (hCorr t ht).2
  have hm : |(-a₀)| ≤ a₀ := by rw [abs_neg,abs_of_pos ha₀]
  have hp : |a₀| ≤ a₀ := by rw [abs_of_pos ha₀]
  let pm := Definitions.affineDensity p₀ dp (-a₀)
  let pp := Definitions.affineDensity p₀ dp a₀
  let qm := Definitions.affineDensity q₀ dq (-a₀)
  let qp := Definitions.affineDensity q₀ dq a₀
  have hFm : Integrable (fun o => F o*pm o) (μZ.prod μW) :=
    (GeneralUpperBiasComponents.represented_integrable_iff (μZ.prod μW) (P (-a₀)) pm F (hP (-a₀) hm)).mp (hF (-a₀) hm)
  have hFp : Integrable (fun o => F o*pp o) (μZ.prod μW) :=
    (GeneralUpperBiasComponents.represented_integrable_iff (μZ.prod μW) (P a₀) pp F (hP a₀ hp)).mp (hF a₀ hp)
  have hGm := (GeneralUpperBiasComponents.represented_integrable_iff μZ (Q (-a₀)) qm (fun z => m₁ z g) (hQ (-a₀) hm)).mp
    (((hInt (P (-a₀),Q (-a₀)) (hMember (-a₀) hm)).1 g hg).1)
  have hGp := (GeneralUpperBiasComponents.represented_integrable_iff μZ (Q a₀) qp (fun z => m₁ z g) (hQ a₀ hp)).mp
    (((hInt (P a₀,Q a₀) (hMember a₀ hp)).1 g hg).1)
  refine ⟨(X a₀-X (-a₀))/(2*a₀),(X a₀+X (-a₀))/2,?_⟩
  intro t ht
  let c := (a₀-t)/(2*a₀)
  let d := (a₀+t)/(2*a₀)
  have hPeq : (fun o => c*pm o+d*pp o)=Definitions.affineDensity p₀ dp t := by
    funext o
    dsimp only [c,d,pm,pp,Definitions.affineDensity]
    field_simp [ha₀.ne']
    ring
  have hQeq : (fun z => c*qm z+d*qp z)=Definitions.affineDensity q₀ dq t := by
    funext z
    dsimp only [c,d,qm,qp,Definitions.affineDensity]
    field_simp [ha₀.ne']
    ring
  have hLin := Papers.GeneralFunctional.AffineScoreComponents.iterated_density_linear μZ μW F pm pp w c d hFm hFp (hCorr (-a₀) hm).1 (hCorr a₀ hp).1
  have hReplace : (fun z => w z*(∫ v, F (z,v)*(c*pm (z,v)+d*pp (z,v)) ∂μW))=
      (fun z => w z*(∫ v, F (z,v)*Definitions.affineDensity p₀ dp t (z,v) ∂μW)) := by
    funext z
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun v => congrArg (fun x => F (z,v)*x) (congrFun hPeq (z,v)))
  rw [hReplace] at hLin
  have hR : R t=c*R (-a₀)+d*R a₀ := hLin.2
  have hLQ : (∫ z, m₁ z g*Definitions.affineDensity q₀ dq t z ∂μZ)=
      c*(∫ z, m₁ z g*qm z ∂μZ)+d*(∫ z, m₁ z g*qp z ∂μZ) := by
    calc
      _ = ∫ z, m₁ z g*(c*qm z+d*qp z) ∂μZ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun z => congrArg (fun x => m₁ z g*x) (congrFun hQeq z).symm)
      _ = ∫ z, c*(m₁ z g*qm z)+d*(m₁ z g*qp z) ∂μZ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun z => by ring)
      _ = _ := by rw [integral_add (hGm.const_mul c) (hGp.const_mul d),integral_const_mul,integral_const_mul]
  have hM : M t=c*M (-a₀)+d*M a₀ := by
    dsimp only [M]
    rw [GeneralUpperBiasComponents.represented_integral μZ (Q t) (Definitions.affineDensity q₀ dq t) (fun z => m₁ z g) (hQ t ht),
      GeneralUpperBiasComponents.represented_integral μZ (Q (-a₀)) qm (fun z => m₁ z g) (hQ (-a₀) hm),
      GeneralUpperBiasComponents.represented_integral μZ (Q a₀) qp (fun z => m₁ z g) (hQ a₀ hp)]
    exact hLQ
  have hX : X t=c*X (-a₀)+d*X a₀ := by
    rw [hId t ht,hM,hR,hId (-a₀) hm,hId a₀ hp]
    ring
  change X t=_
  rw [hX]
  dsimp only [c,d]
  field_simp [ha₀.ne']
  ring

end Papers.GeneralFunctional.FixedKernelLowerRebased.AffineScoreComponents

-- SOURCE MODULE: TargetDifferentialComponents

set_option autoImplicit true
open Papers.GeneralFunctional
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialComponents




/-- [A scalar function agreeing locally with an affine function has zero second derivative at the anchor.](goal) Use [the scalar path function](hyp:F), [the affine slope](hyp:A), [the affine intercept](hyp:B), [the local path radius](hyp:a), [positivity of the local interval radius](hyp:ha), [the local affine identity](hyp:hF). -/
lemma local_affine_second_zero (F : ℝ → ℝ) (A B a : ℝ) (ha : 0 < a)
    (hF : ∀ t : ℝ, |t| ≤ a → F t=A*t+B) :
    HasDerivAt (deriv F) 0 0 := by
  have hD (t : ℝ) (ht : |t| < a) : HasDerivAt F A t := by
    have hAffine : HasDerivAt (fun x : ℝ => A*x+B) A t := by
      simpa only [Function.id_def,mul_one] using ((hasDerivAt_id t).const_mul A).add_const B
    apply hAffine.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (abs_lt.mp ht).1 (abs_lt.mp ht).2] with x hx
    exact hF x (abs_lt.mpr hx).le
  have hEq : deriv F =ᶠ[𝓝 (0 : ℝ)] (fun _ => A) := by
    filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with t ht
    exact (hD t (abs_lt.mpr ht)).deriv
  exact (hasDerivAt_const (0 : ℝ) A).congr_of_eventuallyEq hEq


/-- [Local affine dependence of the actual target along the diagonal path forces its diagonal second directional derivative to vanish.](goal) Use [the reference spaces](hyp:X,Y), [the actual training and target laws](hyp:P,Q), [the training signed direction](hyp:G), [the target signed direction](hyp:K), [the target functional](hyp:χ), [the local path radius](hyp:a), [the affine slope](hyp:A), [the affine intercept](hyp:B), [the regression path derivative](hyp:D), [positivity of the local interval radius](hyp:ha), [the represented training law identity](hyp:hP), [the represented target law identity](hyp:hQ), [the affine-score representation](hyp:hAffine), [the second derivative identity](hyp:hSecond). -/
lemma diagonal_second_zero_of_affine {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : ProbabilityMeasure X) (Q : ProbabilityMeasure Y) (G : SignedMeasure X) (K : SignedMeasure Y)
    (χ : ProbabilityMeasure X → ProbabilityMeasure Y → ℝ) (a A B D : ℝ) (ha : 0 < a)
    (hP : ∀ s : ℝ, |s| ≤ a → ∃ R : ProbabilityMeasure X,
      (R : Measure X).toSignedMeasure=(P : Measure X).toSignedMeasure+s • G)
    (hQ : ∀ s : ℝ, |s| ≤ a → ∃ S : ProbabilityMeasure Y,
      (S : Measure Y).toSignedMeasure=(Q : Measure Y).toSignedMeasure+s • K)
    (hAffine : ∀ t : ℝ, |t| ≤ a → χ (signedPathLaw P G t) (signedPathLaw Q K t)=A*t+B)
    (hSecond : HasDerivAt (fun u => deriv (fun v => χ (signedTwoParameterLaw P G G u v)
      (signedTwoParameterLaw Q K K u v)) 0) D 0) : D=0 := by
  have hDiag := Case1GapComponents.diagonal_scalar_second_derivative P Q G K χ (a/4) a 0 D
    (by positivity) (by simpa using (show 0 ≤ a/4 by positivity)) (by linarith) hP hQ
    (by simpa only [Case1GapComponents.signedPathLaw_time_zero] using hSecond)
  exact hDiag.unique (local_affine_second_zero _ A B a ha hAffine)

end Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialComponents

namespace Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialComponents
open Case1GapComponents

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


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in

/-- [The target’s diagonal second derivative vanishes along the admitted invariant direction. The nuisance invariance is interpreted on the same statistical classes and fixed path presentations used by the stated interface.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the fixed-version and class-compatibility owner](hyp:h_owner), [the raw signed-density direction](hyp:d), [the finite raw-direction certificate](hyp:hd), [the actual fixed-time invariance](hyp:hInv). -/
lemma invariant_target_diagonal_zero
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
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
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsExist μ₁ μ₂ μW M model Phat Qhat p q
      (p Phat) (q Qhat) normG normK χ valueγ valueα)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)

    (d : RawDirection (Z₁ × Z₂) W)
    (hd : LocalDirection μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Phat Qhat (p Phat) (q Qhat) d)
    (hInv : Assumptions.TargetInvariantSubcase (p Phat) ct valueγ d.1) :
    targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d=0 := by
  classical
  obtain ⟨δ,hδ,hSeg⟩ := hd.2
  let b := min δ ct
  have hb : 0 < b := lt_min hδ h_neighborhood.2.1
  have hbδ : b ≤ δ := min_le_left _ _
  have hbct : b ≤ ct := min_le_right _ _
  let G := ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1
  let K := (μ₁.prod μ₂).withDensityᵥ d.2
  let PF := fun t => signedPathLaw Phat G t
  let QF := fun t => signedPathLaw Qhat K t
  have hBase := Case1FeasibilityComponents.regular_base_of_segment μ₁ μ₂ μW M model Phat Qhat
    (p Phat) (p Phat) (q Qhat) (q Qhat) d r δ hδ.le hSeg
  have hAt (t : ℝ) (ht : |t| ≤ b) : RegularBase μ₁ μ₂ μW M model (p Phat) (q Qhat) r
      (PF t) (QF t) (Definitions.affineDensity (p Phat) d.1 t) (Definitions.affineDensity (q Qhat) d.2 t) :=
    ParametricPathComponents.regular_segment_actual_base μ₁ μ₂ μW M model Phat Qhat
      (p Phat) (p Phat) (q Qhat) (q Qhat) d r δ t hSeg (ht.trans hbδ)
  have hInvAE (t : ℝ) (ht : |t| ≤ b) : γ (PF t) =ᵐ[(trainingMarginal (PF t) : Measure (Z₁ × Z₂))] γ Phat := by
    apply actual_invariant_gamma_ae μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
      (PF t) (QF t) (Definitions.affineDensity (p Phat) d.1 t) (Definitions.affineDensity (q Qhat) d.2 t) (γ Phat) (hAt t ht).1
    exact hInv t (ht.trans hbct)
  have hγAnchor : γ Phat ∈ domain := (h_riesz (Phat,Qhat) h_anchor.1).2.1
  have hFixed (t : ℝ) (ht : |t| ≤ b) : χ (PF t) (QF t)=∫ z, m₁ z (γ Phat) ∂(QF t : Measure (Z₁ × Z₂)) := by
    obtain ⟨_hDense,hγt,_hLin,_hMeas,_hNZ,_hNuEq,_hAeq,_hNu,L,_hLν,hExt⟩ := h_riesz (PF t,QF t) (hAt t ht).1.1
    exact target_integral_of_domain_ae (PF t) (QF t) m₁ γ (γ Phat) domain L hExt hγt hγAnchor (hInvAE t ht)
  have hP (t : ℝ) (ht : |t| ≤ b) : ∃ R : ProbabilityMeasure ((Z₁ × Z₂) × W),
      (R : Measure _).toSignedMeasure=(Phat : Measure _).toSignedMeasure+t • G := by
    obtain ⟨R,S,hR,_hS,_hBase⟩ := hSeg t (ht.trans hbδ)
    exact ⟨R,hR⟩
  have hQ (t : ℝ) (ht : |t| ≤ b) : ∃ S : ProbabilityMeasure (Z₁ × Z₂),
      (S : Measure _).toSignedMeasure=(Qhat : Measure _).toSignedMeasure+t • K := by
    obtain ⟨R,S,_hR,hS,_hBase⟩ := hSeg t (ht.trans hbδ)
    exact ⟨S,hS⟩
  have hm : |(-b)| ≤ b := by rw [abs_neg,abs_of_pos hb]
  have hp : |b| ≤ b := by rw [abs_of_pos hb]
  have hMinus : Integrable (fun z => m₁ z (γ Phat)) (QF (-b) : Measure (Z₁ × Z₂)) :=
    ((h_integrable (PF (-b),QF (-b)) (hAt (-b) hm).1.1).1 _ hγAnchor).1
  have hPlus : Integrable (fun z => m₁ z (γ Phat)) (QF b : Measure (Z₁ × Z₂)) :=
    ((h_integrable (PF b,QF b) (hAt b hp).1.1).1 _ hγAnchor).1
  let Eminus := ∫ z, m₁ z (γ Phat) ∂(QF (-b) : Measure (Z₁ × Z₂))
  let Eplus := ∫ z, m₁ z (γ Phat) ∂(QF b : Measure (Z₁ × Z₂))
  let A := (Eplus-Eminus)/(2*b)
  let B := (Eplus+Eminus)/2
  have hAffine (t : ℝ) (ht : |t| ≤ b) : χ (PF t) (QF t)=A*t+B := by
    rw [hFixed t ht,signed_path_expectation_affine Qhat K b hb hQ (fun z => m₁ z (γ Phat)) hMinus hPlus t ht]
    dsimp only [A,B,Eminus,Eplus,QF]
    field_simp
    ring
  have hDiag := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat
    (p Phat) (p Phat) (q Qhat) (q Qhat) d r δ hδ hSeg
  have hSecond := (h_targetC2 Phat Qhat (p Phat) (q Qhat) hBase).2 d hd d hd hDiag
  exact diagonal_second_zero_of_affine Phat Qhat G K χ b A B
    (targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d) hb hP hQ hAffine hSecond

end Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialComponents

namespace Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialComponents




/-- [Two bounded linear functionals agreeing with the same moment on the dense nuisance domain are equal on the whole population L2 space.](goal) Use [the reference spaces](hyp:Z,W), [the training probability law](hyp:P), [the nuisance function domain](hyp:H), [the domain integral functional](hyp:I), [the measurable dense linear domain](hyp:hDense), [the bounded linear extension](hyp:L), [the second bounded target extension](hyp:K), [the first extension agreement](hyp:hL), [the second extension agreement](hyp:hK). -/
lemma domain_extension_unique {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (H : Set (Z → ℝ)) (I : (Z → ℝ) → ℝ)
    (hDense : Assumptions.IsDenseFunctionDomain P H)
    (L K : StrongDual ℝ (PopulationL2 P))
    (hL : ExtendsDomainIntegral P H I L) (hK : ExtendsDomainIntegral P H I K) : L=K := by
  apply DFunLike.ext'
  apply Continuous.ext_on hDense.2.2.2.2 L.continuous K.continuous
  intro v hv
  obtain ⟨f,hf,hF,rfl⟩ := hv
  exact (hL f hf hF).trans (hK f hf hF).symm




/-- [Per-function L2 witnesses and extension agreement give the full domain-extension predicate on the same function domain.](goal) Use [the reference spaces](hyp:Z,W), [the training probability law](hyp:P), [the nuisance function domain](hyp:H), [the domain integral functional](hyp:I), [the bounded linear extension](hyp:L), [the first extension agreement](hyp:hL). -/
lemma extends_domain_of_witnesses {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (H : Set (Z → ℝ)) (I : (Z → ℝ) → ℝ)
    (L : StrongDual ℝ (PopulationL2 P))
    (hL : ∀ f ∈ H, ∃ hf : MemLp f 2 (trainingMarginal P : Measure Z), L (hf.toLp f)=I f) :
    ExtendsDomainIntegral P H I L := by
  intro f hf hF
  obtain ⟨hG,hGVal⟩ := hL f hf
  exact hGVal


/-- [The extended domain integral equals the certified bounded functional applied to the function’s population-L2 presentation.](goal) Use [the reference spaces](hyp:Z,W), [the training probability law](hyp:P), [the nuisance function domain](hyp:H), [the domain integral functional](hyp:I), [the measurable dense linear domain](hyp:hDense), [the bounded linear extension](hyp:L), [the first extension agreement](hyp:hL), [the function being integrated](hyp:f). -/
lemma extended_domain_integral_eq {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (H : Set (Z → ℝ)) (I : (Z → ℝ) → ℝ)
    (hDense : Assumptions.IsDenseFunctionDomain P H)
    (L : StrongDual ℝ (PopulationL2 P)) (hL : ExtendsDomainIntegral P H I L) (f : Z → ℝ) :
    extendedDomainIntegral P H I f=L (presentationL2 (trainingMarginal P : Measure Z) f) := by
  classical
  have hex : ∃ K : StrongDual ℝ (PopulationL2 P), ExtendsDomainIntegral P H I K := ⟨L,hL⟩
  have hChoose : Classical.choose hex=L :=
    domain_extension_unique P H I hDense _ L (Classical.choose_spec hex) hL
  unfold extendedDomainIntegral
  simp only [dif_pos hex,hChoose]

end Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialComponents

namespace Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialComponents




/-- [The transferred L2 presentation equals the class obtained from the supplied square-integrability witness.](goal) Use [the ambient type](hyp:X), [the underlying measure](hyp:μ), [the comparison measure](hyp:ν), [the scaling constant](hyp:c), [the scaling-factor bound](hyp:hc), [the multiplier’s absolute bound](hyp:hBound), [the function being integrated](hyp:f), [the target-measure integrability certificate](hyp:hν), [the measure-domination bound](hyp:hμ). -/
lemma lp_transfer_toLp {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (c : ℝ≥0∞) (hc : c ≠ ⊤) (hBound : μ ≤ c • ν)
    (f : X → ℝ) (hν : MemLp f 2 ν) (hμ : MemLp f 2 μ) :
    Lp.LpToLpOfMeasureLeSMul hc hBound (hν.toLp f)=hμ.toLp f := by
  have hAC : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul hBound
  apply Lp.ext
  exact (Lp.coeFn_LpToLpOfMeasureLeSMul hc hBound (hν.toLp f)).trans
    ((hν.coeFn_toLp.filter_mono hAC.ae_le).trans hμ.coeFn_toLp.symm)


/-- [The transfer operator agrees with the function’s actual population-L2 presentation on the stated domain.](goal) Use [the ambient type](hyp:X), [the underlying measure](hyp:μ), [the comparison measure](hyp:ν), [the scaling constant](hyp:c), [the scaling-factor bound](hyp:hc), [the multiplier’s absolute bound](hyp:hBound), [the function being integrated](hyp:f), [the target-measure integrability certificate](hyp:hν). -/
lemma lp_transfer_presentation {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (c : ℝ≥0∞) (hc : c ≠ ⊤) (hBound : μ ≤ c • ν)
    (f : X → ℝ) (hν : MemLp f 2 ν) :
    Lp.LpToLpOfMeasureLeSMul hc hBound (presentationL2 ν f)=presentationL2 μ f := by
  have hμ : MemLp f 2 μ := hν.of_measure_le_smul hc hBound
  simp only [presentationL2,dif_pos hν,dif_pos hμ]
  exact lp_transfer_toLp μ ν c hc hBound f hν hμ


/-- [A represented density bound gives the stated measure domination by the reference law.](goal) Use [the ambient type](hyp:X), [the underlying measure](hyp:μ), [the training probability law](hyp:P), [the training density presentation](hyp:p), [the training density representation](hyp:hp), [the density domination bound](hyp:C), [the upper functional bound](hyp:hUpper). -/
lemma measure_domination_of_density_upper {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (P : ProbabilityMeasure X) (p : X → ℝ)
    (hp : RepresentsDensity μ P p) (C : ℝ) (hUpper : ∀ᵐ x ∂μ, p x ≤ C) :
    (P : Measure X) ≤ ENNReal.ofReal C • μ := by
  calc
    _ = μ.withDensity (fun x => ENNReal.ofReal (p x)) := hp.2.2.symm
    _ ≤ μ.withDensity (fun _ => ENNReal.ofReal C) := withDensity_mono (hUpper.mono fun _ hx => ENNReal.ofReal_le_ofReal hx)
    _ = _ := withDensity_const _




/-- [The bounded anchor density gives the stated domination between the actual anchor covariate marginal and its reference measure.](goal) Use [the reference spaces](hyp:Z,W), [the reference measures](hyp:μZ,μW), [the actual training and target laws](hyp:P,Q), [the training density presentation](hyp:p), [the target density presentation](hyp:q), [the training density representation](hyp:hp), [the target density representation](hyp:hq), [the anchor density lower bound](hyp:b₀), [the anchor density upper bound](hyp:b₁), [the positive density floor](hyp:hb₀), [the lower functional bound](hyp:hLower), [the upper functional bound](hyp:hUpper). -/
lemma anchor_marginal_reference_domination {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z) (p : Z × W → ℝ) (q : Z → ℝ)
    (hp : RepresentsDensity (μZ.prod μW) P p) (hq : RepresentsDensity μZ Q q)
    (b₀ b₁ : ℝ) (hb₀ : 0 < b₀) (hLower : ∀ᵐ o ∂μZ.prod μW, b₀ ≤ p o)
    (hUpper : ∀ᵐ o ∂μZ.prod μW, p o ≤ b₁) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ (trainingMarginal P : Measure Z) ≤ C • μZ := by
  let : IsFiniteMeasure (μZ.prod μW) := ParametricPathComponents.reference_finite_of_positive_density (μZ.prod μW) P p hp b₀ hb₀ hLower
  have hZ : μZ univ ≠ 0 := by
    intro hz
    have hμ : μZ=0 := Measure.measure_univ_eq_zero.mp hz
    have hmass := GeneralUpperBiasComponents.represented_density_mass μZ Q q hq
    rw [hμ,integral_zero_measure] at hmass
    norm_num at hmass
  have hProd : μZ univ*μW univ < ⊤ := by
    have hh : (μZ.prod μW) (univ ×ˢ univ) < ⊤ := measure_lt_top _ _
    simpa only [Measure.prod_prod] using hh
  have hW : μW univ ≠ ⊤ := by
    intro hw
    rw [hw,ENNReal.mul_top hZ] at hProd
    exact lt_irrefl _ hProd
  let C := ENNReal.ofReal b₁*μW univ
  have hc : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW
  have hJoint := measure_domination_of_density_upper (μZ.prod μW) P p hp b₁ hUpper
  have hMarg := Measure.map_mono hJoint (measurable_fst : Measurable (Prod.fst : Z × W → Z))
  refine ⟨C,hc,?_⟩
  change Measure.map Prod.fst (P : Measure (Z × W)) ≤ C • μZ
  simpa only [Measure.map_smul,Measure.map_fst_prod,smul_smul] using hMarg

end Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialComponents

namespace Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialComponents


/-- [The target integral difference along the actual affine law path equals the path parameter times the signed-density integral.](goal) Use [the covariate type](hyp:Z), [the underlying measure](hyp:μ), [the negative-time target law](hyp:Qminus), [the positive-time target law](hyp:Qplus), [the target density presentation](hyp:q), [the target density direction](hyp:k), [the local path radius](hyp:a), [positivity of the local interval radius](hyp:ha), [the negative-time admissible presentation](hyp:hMinus), [the positive-time admissible presentation](hyp:hPlus), [the actual observation integrand](hyp:F), [the negative-endpoint integrability](hyp:hFm), [the positive-endpoint integrability](hyp:hFp). -/
lemma endpoint_integral_difference {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (Qminus Qplus : ProbabilityMeasure Z) (q k : Z → ℝ) (a : ℝ) (ha : 0 < a)
    (hMinus : RepresentsDensity μ Qminus (Definitions.affineDensity q k (-a)))
    (hPlus : RepresentsDensity μ Qplus (Definitions.affineDensity q k a))
    (F : Z → ℝ) (hFm : Integrable F (Qminus : Measure Z)) (hFp : Integrable F (Qplus : Measure Z)) :
    Integrable (fun z => F z*k z) μ ∧
      (∫ z, F z ∂(Qplus : Measure Z))-(∫ z, F z ∂(Qminus : Measure Z))=
        (2*a)*(∫ z, F z*k z ∂μ) := by
  have hM := (GeneralUpperBiasComponents.represented_integrable_iff μ Qminus _ F hMinus).mp hFm
  have hP := (GeneralUpperBiasComponents.represented_integrable_iff μ Qplus _ F hPlus).mp hFp
  have hDiff (z : Z) : F z*Definitions.affineDensity q k a z-F z*Definitions.affineDensity q k (-a) z=(2*a)*(F z*k z) := by
    dsimp only [Definitions.affineDensity]
    ring
  have hKI : Integrable (fun z => F z*k z) μ := by
    apply ((hP.sub hM).div_const (2*a)).congr
    apply Filter.Eventually.of_forall
    intro z
    change (F z*Definitions.affineDensity q k a z-F z*Definitions.affineDensity q k (-a) z)/(2*a)=F z*k z
    rw [hDiff]
    field_simp
  refine ⟨hKI,?_⟩
  have hSub : (∫ z, F z*Definitions.affineDensity q k a z ∂μ)-
      (∫ z, F z*Definitions.affineDensity q k (-a) z ∂μ)=
      ∫ z, F z*Definitions.affineDensity q k a z-F z*Definitions.affineDensity q k (-a) z ∂μ :=
    (integral_sub hP hM).symm
  rw [GeneralUpperBiasComponents.represented_integral μ Qplus _ F hPlus,
    GeneralUpperBiasComponents.represented_integral μ Qminus _ F hMinus,hSub]
  calc
    _ = ∫ z, (2*a)*(F z*k z) ∂μ := integral_congr_ae (Filter.Eventually.of_forall hDiff)
    _ = _ := by rw [integral_const_mul]

end Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialComponents

namespace Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialComponents

/-- [The two integrable endpoint functionals determine a bounded linear extension of the directional target integral on the same L2 space.](goal) Use [the reference spaces](hyp:Z,W), [the underlying measure](hyp:μ), [the base training law](hyp:P₀), [the negative-time training law](hyp:Pminus), [the positive-time training law](hyp:Pplus), [the negative-time target law](hyp:Qminus), [the positive-time target law](hyp:Qplus), [the target density presentation](hyp:q), [the target density direction](hyp:k), [the local path radius](hyp:a), [positivity of the local interval radius](hyp:ha), [the negative target representation](hyp:hQminus), [the positive target representation](hyp:hQplus), [the nuisance function domain](hyp:H), [the target moment map](hyp:m₁), [the negative-endpoint functional](hyp:Lminus), [the positive-endpoint functional](hyp:Lplus), [the negative-endpoint extension](hyp:hLminus), [the positive-endpoint extension](hyp:hLplus), [integrability at the negative endpoint](hyp:hIminus), [integrability at the positive endpoint](hyp:hIplus), [the target-moment bound](hyp:Cm), [the parametric lower-rate constant](hyp:Cp), [the moment bound](hyp:hCm), [the positive parametric constant](hyp:hCp), [the negative endpoint bound](hyp:hBm), [the positive endpoint bound](hyp:hBp). -/
lemma directional_extension_from_endpoints {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure Z) (P₀ Pminus Pplus : ProbabilityMeasure (Z × W))
    (Qminus Qplus : ProbabilityMeasure Z) (q k : Z → ℝ) (a : ℝ) (ha : 0 < a)
    (hQminus : RepresentsDensity μ Qminus (Definitions.affineDensity q k (-a)))
    (hQplus : RepresentsDensity μ Qplus (Definitions.affineDensity q k a))
    (H : Set (Z → ℝ)) (m₁ : Z → (Z → ℝ) → ℝ)
    (Lminus : StrongDual ℝ (PopulationL2 Pminus)) (Lplus : StrongDual ℝ (PopulationL2 Pplus))
    (hLminus : ExtendsDomainIntegral Pminus H (fun f => ∫ z, m₁ z f ∂(Qminus : Measure Z)) Lminus)
    (hLplus : ExtendsDomainIntegral Pplus H (fun f => ∫ z, m₁ z f ∂(Qplus : Measure Z)) Lplus)
    (hIminus : ∀ f ∈ H, Integrable (fun z => m₁ z f) (Qminus : Measure Z))
    (hIplus : ∀ f ∈ H, Integrable (fun z => m₁ z f) (Qplus : Measure Z))
    (Cm Cp : ℝ≥0∞) (hCm : Cm ≠ ⊤) (hCp : Cp ≠ ⊤)
    (hBm : (trainingMarginal Pminus : Measure Z) ≤ Cm • (trainingMarginal P₀ : Measure Z))
    (hBp : (trainingMarginal Pplus : Measure Z) ≤ Cp • (trainingMarginal P₀ : Measure Z)) :
    ∃ L : StrongDual ℝ (PopulationL2 P₀),
      ExtendsDomainIntegral P₀ H (fun f => ∫ z, m₁ z f*k z ∂μ) L := by
  let Tm : PopulationL2 P₀ →L[ℝ] PopulationL2 Pminus := Lp.LpToLpOfMeasureLeSMul hCm hBm
  let Tp : PopulationL2 P₀ →L[ℝ] PopulationL2 Pplus := Lp.LpToLpOfMeasureLeSMul hCp hBp
  let L : StrongDual ℝ (PopulationL2 P₀) := (2*a)⁻¹ • (Lplus.comp Tp-Lminus.comp Tm)
  refine ⟨L,?_⟩
  intro f hf hF₀
  have hFm : MemLp f 2 (trainingMarginal Pminus : Measure Z) := hF₀.of_measure_le_smul hCm hBm
  have hFp : MemLp f 2 (trainingMarginal Pplus : Measure Z) := hF₀.of_measure_le_smul hCp hBp
  have hVm : Lminus (Tm (hF₀.toLp f))=∫ z, m₁ z f ∂(Qminus : Measure Z) := by
    rw [show Tm (hF₀.toLp f)=hFm.toLp f from lp_transfer_toLp _ _ Cm hCm hBm f hF₀ hFm]
    exact hLminus f hf hFm
  have hVp : Lplus (Tp (hF₀.toLp f))=∫ z, m₁ z f ∂(Qplus : Measure Z) := by
    rw [show Tp (hF₀.toLp f)=hFp.toLp f from lp_transfer_toLp _ _ Cp hCp hBp f hF₀ hFp]
    exact hLplus f hf hFp
  have hDiff := endpoint_integral_difference μ Qminus Qplus q k a ha hQminus hQplus (fun z => m₁ z f) (hIminus f hf) (hIplus f hf)
  change (2*a)⁻¹*(Lplus (Tp (hF₀.toLp f))-Lminus (Tm (hF₀.toLp f)))=∫ z, m₁ z f*k z ∂μ
  rw [hVm,hVp,hDiff.2]
  field_simp
end Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialComponents

namespace Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialComponents


/-- [The derivative of the displayed affine combination of bounded linear functionals is the stated first-order expression.](goal) Use [the ambient type](hyp:E), [the first bounded linear functional](hyp:A), [the second bounded linear functional](hyp:B), [the vector-valued path](hyp:g), [the other derivative vector](hyp:v), [the actual path derivative](hyp:hg). -/
lemma affine_functional_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : StrongDual ℝ E) (g : ℝ → E) (v : E) (hg : HasDerivAt g v 0) :
    HasDerivAt (fun t => A (g t)+t*B (g t)) (A v+B (g 0)) 0 := by
  let : NormedAlgebra ℝ ℝ := NormedAlgebra.id ℝ
  have hA : HasDerivAt (fun t => A (g t)) (A v) 0 := A.hasFDerivAt.comp_hasDerivAt 0 hg
  have hB : HasDerivAt (fun t => B (g t)) (B v) 0 := B.hasFDerivAt.comp_hasDerivAt 0 hg
  have hSum : HasDerivAt (fun t => A (g t)+t*B (g t))
      (A v+(1*B (g 0)+0*B v)) 0 := hA.add ((hasDerivAt_id (0 : ℝ)).mul hB)
  simpa only [one_mul,zero_mul,add_zero] using hSum


/-- [The iterated mixed derivative of the displayed bounded-functional expression is the sum of the three stated derivative pairings.](goal) Use [the ambient type](hyp:E), [the first bounded linear functional](hyp:A), [the second bounded linear functional](hyp:B), [the third bounded linear functional](hyp:C), [the vector-valued path](hyp:g), [the first derivative vector](hyp:u), [the mixed derivative vector](hyp:du), [the other derivative vector](hyp:v), [the local path radius](hyp:a), [positivity of the local interval radius](hyp:ha), [the inner path derivative identities](hyp:hInner), [the outer path derivative identity](hyp:hOuter), [the admitted regular base](hyp:hBase). -/
lemma affine_functional_mixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B C : StrongDual ℝ E) (g : ℝ → ℝ → E) (u : ℝ → E) (du v : E)
    (a : ℝ) (ha : 0 < a)
    (hInner : ∀ s : ℝ, |s| < a → HasDerivAt (g s) (u s) 0)
    (hOuter : HasDerivAt u du 0) (hBase : HasDerivAt (fun s => g s 0) v 0) :
    HasDerivAt (fun s => deriv (fun t => A (g s t)+s*B (g s t)+t*C (g s t)) 0)
      (A du+B (u 0)+C v) 0 := by
  let : NormedAlgebra ℝ ℝ := NormedAlgebra.id ℝ
  have hValue (s : ℝ) (hs : |s| < a) :
      HasDerivAt (fun t => A (g s t)+s*B (g s t)+t*C (g s t))
        (A (u s)+s*B (u s)+C (g s 0)) 0 := by
    have hA : HasDerivAt (fun t => A (g s t)) (A (u s)) 0 := A.hasFDerivAt.comp_hasDerivAt 0 (hInner s hs)
    have hB : HasDerivAt (fun t => B (g s t)) (B (u s)) 0 := B.hasFDerivAt.comp_hasDerivAt 0 (hInner s hs)
    have hC : HasDerivAt (fun t => C (g s t)) (C (u s)) 0 := C.hasFDerivAt.comp_hasDerivAt 0 (hInner s hs)
    have hSum : HasDerivAt (fun t => A (g s t)+s*B (g s t)+t*C (g s t))
        (A (u s)+s*B (u s)+(1*C (g s 0)+0*C (u s))) 0 :=
      (hA.add (hB.const_mul s)).add ((hasDerivAt_id (0 : ℝ)).mul hC)
    simpa only [one_mul,zero_mul,add_zero] using hSum
  have hA : HasDerivAt (fun s => A (u s)) (A du) 0 := A.hasFDerivAt.comp_hasDerivAt 0 hOuter
  have hB : HasDerivAt (fun s => B (u s)) (B du) 0 := B.hasFDerivAt.comp_hasDerivAt 0 hOuter
  have hC : HasDerivAt (fun s => C (g s 0)) (C v) 0 := C.hasFDerivAt.comp_hasDerivAt 0 hBase
  have hDerivative : HasDerivAt (fun s => A (u s)+s*B (u s)+C (g s 0))
      (A du+B (u 0)+C v) 0 := by
    have hSum : HasDerivAt (fun s => A (u s)+s*B (u s)+C (g s 0))
        (A du+(1*B (u 0)+0*B du)+C v) 0 :=
      (hA.add ((hasDerivAt_id (0 : ℝ)).mul hB)).add hC
    simpa only [one_mul,zero_mul,add_zero] using hSum
  apply hDerivative.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with s hs
  exact (hValue s (abs_lt.mpr hs)).deriv

end Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialComponents

namespace Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialComponents


/-- [The reference-essential supremum of a finite signed direction’s density is bounded by its stated direction norm.](goal) Use [the reference spaces](hyp:Z₁,Z₂,W), [the reference measures](hyp:μW,μ₁,μ₂), [the direction-norm functionals](hyp:normG,normK), [the direction-norm axioms](hyp:hG), [the direction-norm axioms](hyp:hK), [the raw signed-density direction](hyp:d), [the finite raw-direction certificate](hyp:hd). -/
lemma finite_direction_density_le_norm {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG) (hK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d) :
    eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ ENNReal.ofReal (rawDirectionNorm μ₁ μ₂ μW normG normK d) ∧
      eLpNorm d.2 ⊤ (μ₁.prod μ₂) ≤ ENNReal.ofReal (rawDirectionNorm μ₁ μ₂ μW normG normK d) := by
  have hSum : ENNReal.ofReal (rawDirectionNorm μ₁ μ₂ μW normG normK d)=
      normG (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)+normK ((μ₁.prod μ₂).withDensityᵥ d.2) :=
    ENNReal.ofReal_toReal hd.2.2.2.2.ne
  rw [hSum]
  exact ⟨(hG.2.2.2.2 d.1 hd.2.1).trans (le_add_right le_rfl),
    (hK.2.2.2.2 d.2 hd.2.2.2.1).trans (le_add_left le_rfl)⟩




/-- [The density distance along the represented one-direction affine path is bounded by the parameter magnitude times the direction bound.](goal) Use [the ambient type](hyp:X), [the underlying measure](hyp:μ), [the training density presentation](hyp:p), [the literal training-density direction](hyp:g), [the sample count](hyp:n), [the path time](hyp:t), [the finite direction-norm bound](hyp:hNorm). -/
lemma single_density_distance_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p g : X → ℝ) (n t : ℝ) (hNorm : eLpNorm g ⊤ μ ≤ ENNReal.ofReal n) :
    densityDistance μ (Definitions.affineDensity p g t) p ≤ ENNReal.ofReal (|t| *n) := by
  have heq : (fun x => Definitions.affineDensity p g t x-p x)=t • g := by
    funext x
    dsimp only [Definitions.affineDensity,Pi.smul_apply,smul_eq_mul]
    ring
  unfold densityDistance
  rw [heq,eLpNorm_const_smul,Real.enorm_eq_ofReal_abs]
  exact (mul_le_mul' le_rfl hNorm).trans_eq (ENNReal.ofReal_mul (abs_nonneg t)).symm

end Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialComponents

namespace Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialComponents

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


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
omit [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW] in



/-- [An admitted local direction has a bounded extension of its directional target-moment integral on the actual population L2 space.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the fixed-version and class-compatibility owner](hyp:h_owner), [the raw signed-density direction](hyp:d), [the finite raw-direction certificate](hyp:hd). -/
lemma local_direction_integral_extension
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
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
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsExist μ₁ μ₂ μW M model Phat Qhat p q
      (p Phat) (q Qhat) normG normK χ valueγ valueα)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)

    (d : RawDirection (Z₁ × Z₂) W)
    (hd : LocalDirection μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Phat Qhat (p Phat) (q Qhat) d) :
    ∃ L : StrongDual ℝ (PopulationL2 Phat),
      ExtendsDomainIntegral Phat domain (fun f => ∫ z, m₁ z f*d.2 z ∂μ₁.prod μ₂) L ∧
      ∀ f ∈ domain, Integrable (fun z => m₁ z f*d.2 z) (μ₁.prod μ₂) := by
  classical
  obtain ⟨b₀,b₁,hDens⟩ := h_density
  obtain ⟨δ,hδ,hSeg⟩ := hd.2
  let n := rawDirectionNorm μ₁ μ₂ μW normG normK d
  have hn : 0 ≤ n := ENNReal.toReal_nonneg
  let C := max 1 n
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let a := min δ (b₀/(2*C))
  have ha : 0 < a := lt_min hδ (div_pos hDens.2.2.1 (by positivity))
  have haδ : a ≤ δ := min_le_left _ _
  have haCap : a ≤ b₀/(2*C) := min_le_right _ _
  let G := ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1
  let K := (μ₁.prod μ₂).withDensityᵥ d.2
  let PF := fun t => signedPathLaw Phat G t
  let QF := fun t => signedPathLaw Qhat K t
  have hAt (t : ℝ) (ht : |t| ≤ a) : RegularBase μ₁ μ₂ μW M model (p Phat) (q Qhat) r
      (PF t) (QF t) (Definitions.affineDensity (p Phat) d.1 t) (Definitions.affineDensity (q Qhat) d.2 t) :=
    ParametricPathComponents.regular_segment_actual_base μ₁ μ₂ μW M model Phat Qhat
      (p Phat) (p Phat) (q Qhat) (q Qhat) d r δ t hSeg (ht.trans haδ)
  have hDir := finite_direction_density_le_norm μ₁ μ₂ μW normG normK h_normG h_normK d hd.1
  have hTrain (t : ℝ) (ht : |t| ≤ a) : (PF t : Measure ((Z₁ × Z₂) × W)) ≤ (2 : ℝ≥0∞) • (Phat : Measure _) := by
    have hStep := single_density_distance_le ((μ₁.prod μ₂).prod μW) (p Phat) d.1 n t hDir.1
    have htn : |t| *n ≤ b₀ := by
      have htC := mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) n) (abs_nonneg t)
      have haC := (le_div_iff₀ (by positivity : 0 < 2*C)).mp haCap
      have htt := mul_le_mul_of_nonneg_right ht hC.le
      change |t| *n ≤ |t| *C at htC
      nlinarith [hDens.2.2.1]
    exact Case1FeasibilityComponents.measure_le_twice ((μ₁.prod μ₂).prod μW) Phat (PF t) (p Phat)
      (Definitions.affineDensity (p Phat) d.1 t) hDens.1 (hAt t ht).1.2.1 b₀ hDens.2.2.1
      (hDens.2.2.2.2.1.mono fun _ hx => hx.1) (hStep.trans (ENNReal.ofReal_le_ofReal htn))
  have hm : |(-a)| ≤ a := by rw [abs_neg,abs_of_pos ha]
  have hp : |a| ≤ a := by rw [abs_of_pos ha]
  obtain ⟨_hDenseM,_hγM,_hLinearM,_hMeasM,_hNZM,_hEqM,_hAM,_hνM,Lm,_hRepM,hExtM⟩ :=
    h_riesz (PF (-a),QF (-a)) (hAt (-a) hm).1.1
  obtain ⟨_hDenseP,_hγP,_hLinearP,_hMeasP,_hNZP,_hEqP,_hAP,_hνP,Lp,_hRepP,hExtP⟩ :=
    h_riesz (PF a,QF a) (hAt a hp).1.1
  have hLm := extends_domain_of_witnesses (PF (-a)) domain (fun f => ∫ z, m₁ z f ∂(QF (-a) : Measure _)) Lm hExtM
  have hLp := extends_domain_of_witnesses (PF a) domain (fun f => ∫ z, m₁ z f ∂(QF a : Measure _)) Lp hExtP
  have hIm (f : Z₁ × Z₂ → ℝ) (hf : f ∈ domain) : Integrable (fun z => m₁ z f) (QF (-a) : Measure _) :=
    ((h_integrable (PF (-a),QF (-a)) (hAt (-a) hm).1.1).1 f hf).1
  have hIp (f : Z₁ × Z₂ → ℝ) (hf : f ∈ domain) : Integrable (fun z => m₁ z f) (QF a : Measure _) :=
    ((h_integrable (PF a,QF a) (hAt a hp).1.1).1 f hf).1
  have hQm := (hAt (-a) hm).1.2.2.1
  have hQp := (hAt a hp).1.2.2.1
  obtain ⟨L,hL⟩ := directional_extension_from_endpoints (μ₁.prod μ₂) Phat (PF (-a)) (PF a) (QF (-a)) (QF a)
    (q Qhat) d.2 a ha hQm hQp domain m₁ Lm Lp hLm hLp hIm hIp 2 2 (by norm_num) (by norm_num)
    (Case1FeasibilityComponents.training_marginal_domination Phat (PF (-a)) (hTrain (-a) hm))
    (Case1FeasibilityComponents.training_marginal_domination Phat (PF a) (hTrain a hp))
  refine ⟨L,hL,?_⟩
  intro f hf
  exact (endpoint_integral_difference (μ₁.prod μ₂) (QF (-a)) (QF a) (q Qhat) d.2 a ha hQm hQp
    (fun z => m₁ z f) (hIm f hf) (hIp f hf)).1

end Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialComponents

namespace Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialComponents


/-- [The transferred canonical L2 representative gives the same class in the target population L2 space.](goal) Use [the ambient type](hyp:X), [the underlying measure](hyp:μ), [the comparison measure](hyp:ν), [the scaling constant](hyp:c), [the scaling-factor bound](hyp:hc), [the multiplier’s absolute bound](hyp:hBound), [the other derivative vector](hyp:v). -/
lemma lp_transfer_coe_class {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (c : ℝ≥0∞) (hc : c ≠ ⊤) (hBound : μ ≤ c • ν) (v : Lp ℝ 2 ν) :
    Lp.LpToLpOfMeasureLeSMul hc hBound v=presentationL2 μ (v : X → ℝ) := by
  have hf : MemLp (v : X → ℝ) 2 ν := Lp.memLp v
  have heq : presentationL2 ν (v : X → ℝ)=v := by
    simp only [presentationL2,dif_pos hf]
    exact Lp.toLp_coeFn v hf
  have h := Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialComponents.lp_transfer_presentation μ ν c hc hBound (v : X → ℝ) hf
  rwa [heq] at h




/-- [Integration against the represented affine law path splits into the anchor integral and the parameter times the direction integral, on the stated integrability domain.](goal) Use [the covariate type](hyp:Z), [the underlying measure](hyp:μ), [the base target law](hyp:Q₀), [the target law at the chosen endpoint](hyp:Qt), [the target density presentation](hyp:q), [the target density direction](hyp:k), [the path time](hyp:t), [the base target representation](hyp:hQ₀), [the endpoint target representation](hyp:hQt), [the actual observation integrand](hyp:F), [integrability of the actual observation function](hyp:hF), [integrability under the target signed direction](hyp:hK). -/
lemma affine_measure_integral {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (Q₀ Qt : ProbabilityMeasure Z) (q k : Z → ℝ) (t : ℝ)
    (hQ₀ : RepresentsDensity μ Q₀ q) (hQt : RepresentsDensity μ Qt (Definitions.affineDensity q k t))
    (F : Z → ℝ) (hF : Integrable F (Q₀ : Measure Z)) (hK : Integrable (fun z => F z*k z) μ) :
    (∫ z, F z ∂(Qt : Measure Z))=(∫ z, F z ∂(Q₀ : Measure Z))+t*(∫ z, F z*k z ∂μ) := by
  have hBase := (GeneralUpperBiasComponents.represented_integrable_iff μ Q₀ q F hQ₀).mp hF
  rw [GeneralUpperBiasComponents.represented_integral μ Qt _ F hQt,
    GeneralUpperBiasComponents.represented_integral μ Q₀ q F hQ₀]
  have heq : (fun z => F z*Definitions.affineDensity q k t z)=(fun z => F z*q z+t*(F z*k z)) := by
    funext z
    dsimp only [Definitions.affineDensity]
    ring
  rw [heq,integral_add hBase (hK.const_mul t),integral_const_mul]


/-- [Integration against the represented two-direction law path splits into the anchor term and the two linear direction terms.](goal) Use [the covariate type](hyp:Z), [the underlying measure](hyp:μ), [the base target law](hyp:Q₀), [the target law on the rectangle](hyp:Qst), [the target density presentation](hyp:q), [the target density direction](hyp:k), [the lower density parameter](hyp:l), [the other path parameter](hyp:s), [the path time](hyp:t), [the base target representation](hyp:hQ₀), [the two-parameter target representation](hyp:hQst), [the actual observation integrand](hyp:F), [integrability of the actual observation function](hyp:hF), [integrability under the target signed direction](hyp:hK), [the first extension agreement](hyp:hL). -/
lemma rectangle_measure_integral {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (Q₀ Qst : ProbabilityMeasure Z) (q k l : Z → ℝ) (s t : ℝ)
    (hQ₀ : RepresentsDensity μ Q₀ q) (hQst : RepresentsDensity μ Qst (Definitions.twoParameterDensity q k l s t))
    (F : Z → ℝ) (hF : Integrable F (Q₀ : Measure Z))
    (hK : Integrable (fun z => F z*k z) μ) (hL : Integrable (fun z => F z*l z) μ) :
    (∫ z, F z ∂(Qst : Measure Z))=(∫ z, F z ∂(Q₀ : Measure Z))+
      s*(∫ z, F z*k z ∂μ)+t*(∫ z, F z*l z ∂μ) := by
  have hBase := (GeneralUpperBiasComponents.represented_integrable_iff μ Q₀ q F hQ₀).mp hF
  rw [GeneralUpperBiasComponents.represented_integral μ Qst _ F hQst,
    GeneralUpperBiasComponents.represented_integral μ Q₀ q F hQ₀]
  have heq : (fun z => F z*Definitions.twoParameterDensity q k l s t z)=
      (fun z => F z*q z+s*(F z*k z)+t*(F z*l z)) := by
    funext z
    dsimp only [Definitions.twoParameterDensity]
    ring
  have hFirst : Integrable (fun z => F z*q z+s*(F z*k z)) μ := hBase.add (hK.const_mul s)
  rw [heq,integral_add hFirst (hL.const_mul t),
    integral_add hBase (hK.const_mul s),integral_const_mul,integral_const_mul]

end Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialComponents

namespace Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialComponents



/-- [The transfer of an admissible raw nuisance version equals the transfer of its designated statistical L2 class.](goal) Use [the ambient type](hyp:X), [the underlying measure](hyp:μ), [the comparison measure](hyp:ν), [the scaling constant](hyp:c), [the scaling-factor bound](hyp:hc), [the multiplier’s absolute bound](hyp:hBound), [the function being integrated](hyp:f), [the statistical function representative](hyp:g), [integrability of the actual observation function](hyp:hF), [square integrability of the compared version](hyp:hG), [almost-everywhere equality of the raw and statistical versions](hyp:hAE). -/
lemma lp_transfer_raw_version {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (c : ℝ≥0∞) (hc : c ≠ ⊤) (hBound : μ ≤ c • ν)
    (f g : X → ℝ) (hF : MemLp f 2 ν) (hG : MemLp g 2 μ) (hAE : f =ᵐ[ν] g) :
    Lp.LpToLpOfMeasureLeSMul hc hBound (presentationL2 ν f)=hG.toLp g := by
  have hFμ : MemLp f 2 μ := hF.of_measure_le_smul hc hBound
  have hAC : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul hBound
  have hT : Lp.LpToLpOfMeasureLeSMul hc hBound (presentationL2 ν f)=hFμ.toLp f := by
    rw [presentationL2,dif_pos hF]
    exact Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialComponents.lp_transfer_toLp μ ν c hc hBound f hF hFμ
  exact hT.trans (hFμ.toLp_congr hG (hAE.filter_mono hAC.ae_le))




/-- [The certified domain operator applied to an admissible raw nuisance agrees with its declared class-level operator value.](goal) Use [the reference spaces](hyp:Z,W), [the training probability law](hyp:P), [the nuisance function domain](hyp:H), [the domain integral functional](hyp:I), [the measurable dense linear domain](hyp:hDense), [the bounded linear extension](hyp:L), [the first extension agreement](hyp:hL), [the comparison measure](hyp:ν), [the scaling constant](hyp:c), [the scaling-factor bound](hyp:hc), [the multiplier’s absolute bound](hyp:hBound), [the function being integrated](hyp:f), [the comparison nuisance](hyp:g), [integrability of the actual observation function](hyp:hF), [the comparison’s domain membership](hyp:hg), [almost-everywhere equality of the raw and statistical versions](hyp:hAE). -/
lemma domain_operator_raw_presentation {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (H : Set (Z → ℝ)) (I : (Z → ℝ) → ℝ)
    (hDense : Assumptions.IsDenseFunctionDomain P H)
    (L : StrongDual ℝ (PopulationL2 P)) (hL : ExtendsDomainIntegral P H I L)
    (ν : Measure Z) (c : ℝ≥0∞) (hc : c ≠ ⊤) (hBound : (trainingMarginal P : Measure Z) ≤ c • ν)
    (f g : Z → ℝ) (hF : MemLp f 2 ν) (hg : g ∈ H) (hAE : f =ᵐ[ν] g) :
    (L.comp (Lp.LpToLpOfMeasureLeSMul hc hBound)) (presentationL2 ν f)=I g := by
  have hG : MemLp g 2 (trainingMarginal P : Measure Z) := (hDense.2.2.2.1 g hg).2
  change L (Lp.LpToLpOfMeasureLeSMul hc hBound (presentationL2 ν f))=I g
  rw [lp_transfer_raw_version _ ν c hc hBound f g hF hG hAE]
  exact hL g hg hG




/-- [The extended target integral agrees on the referenced L2 class and its admissible raw presentation.](goal) Use [the reference spaces](hyp:Z,W), [the training probability law](hyp:P), [the nuisance function domain](hyp:H), [the domain integral functional](hyp:I), [the measurable dense linear domain](hyp:hDense), [the bounded linear extension](hyp:L), [the first extension agreement](hyp:hL), [the comparison measure](hyp:ν), [the scaling constant](hyp:c), [the scaling-factor bound](hyp:hc), [the multiplier’s absolute bound](hyp:hBound), [the other derivative vector](hyp:v). -/
lemma extended_integral_ref_class {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (H : Set (Z → ℝ)) (I : (Z → ℝ) → ℝ)
    (hDense : Assumptions.IsDenseFunctionDomain P H)
    (L : StrongDual ℝ (PopulationL2 P)) (hL : ExtendsDomainIntegral P H I L)
    (ν : Measure Z) (c : ℝ≥0∞) (hc : c ≠ ⊤) (hBound : (trainingMarginal P : Measure Z) ≤ c • ν)
    (v : Lp ℝ 2 ν) :
    extendedDomainIntegral P H I (v : Z → ℝ)=(L.comp (Lp.LpToLpOfMeasureLeSMul hc hBound)) v := by
  rw [Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialComponents.extended_domain_integral_eq P H I hDense L hL]
  change L (presentationL2 _ (v : Z → ℝ))=L (Lp.LpToLpOfMeasureLeSMul hc hBound v)
  rw [lp_transfer_coe_class _ ν c hc hBound v]
end Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialComponents

namespace Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialComponents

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


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in



/-- [The actual first target derivative equals the target-law pairing with the regression derivative plus the target-direction moment term, on the declared support and domain.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the fixed-version and class-compatibility owner](hyp:h_owner), [the raw signed-density direction](hyp:d), [the finite raw-direction certificate](hyp:hd). -/
lemma actual_target_first
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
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
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsExist μ₁ μ₂ μW M model Phat Qhat p q
      (p Phat) (q Qhat) normG normK χ valueγ valueα)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)

    (d : RawDirection (Z₁ × Z₂) W)
    (hd : LocalDirection μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Phat Qhat (p Phat) (q Qhat) d) :
    targetFirstRaw μ₁ μ₂ μW Phat Qhat χ d =
      extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f ∂(Qhat : Measure _))
        (l2First (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d)+
      ∫ z, m₁ z (γ Phat)*d.2 z ∂μ₁.prod μ₂ := by
  classical
  obtain ⟨δ,hδ,hSeg⟩ := hd.2
  have hBase := Case1FeasibilityComponents.regular_base_of_segment μ₁ μ₂ μW M model Phat Qhat
    (p Phat) (p Phat) (q Qhat) (q Qhat) d r δ hδ.le hSeg
  have hC2 := (h_nuisanceC2 Phat Qhat (p Phat) (q Qhat) hBase).1
  obtain ⟨⟨a,ha,hMem⟩,hg⟩ := hC2.2.1 d hd
  have hDensityCopy := h_density
  obtain ⟨b₀,b₁,hDens⟩ := hDensityCopy
  obtain ⟨C,hC,hBound⟩ := anchor_marginal_reference_domination (μ₁.prod μ₂) μW Phat Qhat
    (p Phat) (q Qhat) hDens.1 hDens.2.1 b₀ b₁ hDens.2.2.1
    (hDens.2.2.2.2.1.mono fun _ hz => hz.1) (hDens.2.2.2.2.1.mono fun _ hz => hz.2)
  obtain ⟨hDense,hγ₀,_hLin,_hMeas,_hNZ,_hNuEq,_hAeq,_hNu,L₀,_hLν,hExt₀⟩ := h_riesz (Phat,Qhat) h_anchor.1
  have hL₀ := extends_domain_of_witnesses Phat domain _ L₀ hExt₀
  obtain ⟨Ld,hLd,hIntd⟩ := local_direction_integral_extension μ₁ μ₂ μW M p q coupling Phat Qhat
    normG normK m₁ ρ νm νρ domain γClass αClass Γγ Γα valueγ valueα Φ r ct L₁ L₂ Lχ₂ Lχ₃
    h_anchor h_normG h_normK h_density h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder
    h_change h_targetC2 h_hessian h_convex h_slice h_riesz h_integrable h_representation h_dominated h_directions h_owner d hd
  let T : Lp ℝ 2 (μ₁.prod μ₂) →L[ℝ] PopulationL2 Phat := Lp.LpToLpOfMeasureLeSMul hC hBound
  let A := L₀.comp T
  let B := Ld.comp T
  let g := fun t => presentationL2 (μ₁.prod μ₂) (rawGamma valueγ
    (Definitions.affineDensity (p Phat) d.1 t) (Definitions.affineDensity (q Qhat) d.2 t))
  let G := ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1
  let K := (μ₁.prod μ₂).withDensityᵥ d.2
  let PF := fun t => signedPathLaw Phat G t
  let QF := fun t => signedPathLaw Qhat K t
  let b := min δ a
  have hb : 0 < b := lt_min hδ ha
  have hAt (t : ℝ) (ht : |t| < b) : RegularBase μ₁ μ₂ μW M model (p Phat) (q Qhat) r
      (PF t) (QF t) (Definitions.affineDensity (p Phat) d.1 t) (Definitions.affineDensity (q Qhat) d.2 t) :=
    ParametricPathComponents.regular_segment_actual_base μ₁ μ₂ μW M model Phat Qhat
      (p Phat) (p Phat) (q Qhat) (q Qhat) d r δ t hSeg (ht.le.trans (min_le_left _ _))
  have hEq (t : ℝ) (ht : |t| < b) : χ (PF t) (QF t)=A (g t)+t*B (g t) := by
    have hRaw := (hAt t ht).1
    have hγ : γ (PF t) ∈ domain := (h_riesz (PF t,QF t) hRaw.1).2.1
    have hAE := (Case1FeasibilityComponents.actual_nuisance_versions μ₁ μ₂ μW M p q coupling
      γClass αClass Γγ Γα valueγ valueα h_owner (PF t) (QF t) _ _ hRaw).2.2.2.2.1
    have hM := hMem t (ht.trans_le (min_le_right _ _))
    have hA := domain_operator_raw_presentation Phat domain _ hDense L₀ hL₀
      (μ₁.prod μ₂) C hC hBound _ (γ (PF t)) hM hγ hAE
    have hB := domain_operator_raw_presentation Phat domain _ hDense Ld hLd
      (μ₁.prod μ₂) C hC hBound _ (γ (PF t)) hM hγ hAE
    have hF := ((h_integrable (Phat,Qhat) h_anchor.1).1 _ hγ).1
    change (∫ z, m₁ z (γ (PF t)) ∂(QF t : Measure _))=A (g t)+t*B (g t)
    rw [affine_measure_integral (μ₁.prod μ₂) Qhat (QF t) (q Qhat) d.2 t hDens.2.1 hRaw.2.2.1
      _ hF (hIntd _ hγ)]
    exact congrArg₂ (fun x y : ℝ => x+t*y) hA.symm hB.symm
  have hProxy := affine_functional_first A B g _ hg
  have hActual : HasDerivAt (fun t => χ (PF t) (QF t))
      (A (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d)+B (g 0)) 0 := by
    apply hProxy.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (show -b < (0 : ℝ) by linarith) hb] with t ht
    exact hEq t (abs_lt.mpr ht)
  have hE := extended_integral_ref_class Phat domain _ hDense L₀ hL₀ (μ₁.prod μ₂) C hC hBound
    (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d)
  have hZero : rawGamma valueγ (Definitions.affineDensity (p Phat) d.1 0)
      (Definitions.affineDensity (q Qhat) d.2 0)=γ Phat := by
    have hpZero : Definitions.affineDensity (p Phat) d.1 0=p Phat := by
      funext o
      simp only [Definitions.affineDensity,zero_mul,add_zero]
    rw [hpZero]
    rfl
  have hB₀ : B (g 0)=∫ z, m₁ z (γ Phat)*d.2 z ∂μ₁.prod μ₂ := by
    apply domain_operator_raw_presentation Phat domain _ hDense Ld hLd (μ₁.prod μ₂) C hC hBound
      _ (γ Phat) (hMem 0 (by simpa using ha)) hγ₀
    exact Filter.EventuallyEq.of_eq hZero
  exact hActual.deriv.trans (congrArg₂ (fun x y : ℝ => x+y) hE.symm hB₀)
end Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialComponents
namespace Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialComponents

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


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in



/-- [The actual mixed target derivative equals the regression mixed-derivative pairing plus both target-direction cross terms on the admitted rectangle and domain.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the fixed-version and class-compatibility owner](hyp:h_owner), [the raw signed-density direction](hyp:d), [the finite raw-direction certificate](hyp:hd), [the second raw direction](hyp:e), [the companion finite-direction certificate](hyp:he), [the regularity of the stated local path](hyp:hReg). -/
lemma actual_target_mixed
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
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
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsExist μ₁ μ₂ μW M model Phat Qhat p q
      (p Phat) (q Qhat) normG normK χ valueγ valueα)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)

    (d : RawDirection (Z₁ × Z₂) W)
    (hd : LocalDirection μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Phat Qhat (p Phat) (q Qhat) d)
    (e : RawDirection (Z₁ × Z₂) W)
    (he : LocalDirection μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Phat Qhat (p Phat) (q Qhat) e)
    (hReg : RegularRectangle μ₁ μ₂ μW M model (p Phat) (q Qhat) r Phat Qhat (p Phat) (q Qhat) d e) :
    targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d e =
      extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f ∂(Qhat : Measure _))
        (l2Second (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d e)+
      extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f*d.2 z ∂μ₁.prod μ₂)
        (l2First (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) e)+
      extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f*e.2 z ∂μ₁.prod μ₂)
        (l2First (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d) := by
  classical
  obtain ⟨δ,hδ,hSeg⟩ := hd.2
  have hBase := Case1FeasibilityComponents.regular_base_of_segment μ₁ μ₂ μW M model Phat Qhat
    (p Phat) (p Phat) (q Qhat) (q Qhat) d r δ hδ.le hSeg
  have hC2 := (h_nuisanceC2 Phat Qhat (p Phat) (q Qhat) hBase).1
  obtain ⟨⟨aG,bG,haG,hbG,hGamma⟩,hOuter⟩ := hC2.2.2.1 d hd e he hReg
  have hDensityCopy := h_density
  obtain ⟨b₀,b₁,hDens⟩ := hDensityCopy
  obtain ⟨C,hC,hBound⟩ := anchor_marginal_reference_domination (μ₁.prod μ₂) μW Phat Qhat
    (p Phat) (q Qhat) hDens.1 hDens.2.1 b₀ b₁ hDens.2.2.1
    (hDens.2.2.2.2.1.mono fun _ hz => hz.1) (hDens.2.2.2.2.1.mono fun _ hz => hz.2)
  obtain ⟨hDense,hγ₀,_hLin,_hMeas,_hNZ,_hNuEq,_hAeq,_hNu,L₀,_hLν,hExt₀⟩ := h_riesz (Phat,Qhat) h_anchor.1
  have hL₀ := extends_domain_of_witnesses Phat domain _ L₀ hExt₀
  obtain ⟨Ld,hLd,hIntd⟩ := local_direction_integral_extension μ₁ μ₂ μW M p q coupling Phat Qhat
    normG normK m₁ ρ νm νρ domain γClass αClass Γγ Γα valueγ valueα Φ r ct L₁ L₂ Lχ₂ Lχ₃
    h_anchor h_normG h_normK h_density h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder
    h_change h_targetC2 h_hessian h_convex h_slice h_riesz h_integrable h_representation h_dominated h_directions h_owner d hd
  obtain ⟨Le,hLe,hInte⟩ := local_direction_integral_extension μ₁ μ₂ μW M p q coupling Phat Qhat
    normG normK m₁ ρ νm νρ domain γClass αClass Γγ Γα valueγ valueα Φ r ct L₁ L₂ Lχ₂ Lχ₃
    h_anchor h_normG h_normK h_density h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder
    h_change h_targetC2 h_hessian h_convex h_slice h_riesz h_integrable h_representation h_dominated h_directions h_owner e he
  let T : Lp ℝ 2 (μ₁.prod μ₂) →L[ℝ] PopulationL2 Phat := Lp.LpToLpOfMeasureLeSMul hC hBound
  let A := L₀.comp T
  let B := Ld.comp T
  let COp := Le.comp T
  let g := fun s t => presentationL2 (μ₁.prod μ₂) (rawGamma valueγ
    (Definitions.twoParameterDensity (p Phat) d.1 e.1 s t)
    (Definitions.twoParameterDensity (q Qhat) d.2 e.2 s t))
  let u := fun s => nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ)
    (Definitions.affineDensity (p Phat) d.1 s) (Definitions.affineDensity (q Qhat) d.2 s) e
  let PF := fun s t => signedTwoParameterLaw Phat
    (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) s t
  let QF := fun s t => signedTwoParameterLaw Qhat
    ((μ₁.prod μ₂).withDensityᵥ d.2) ((μ₁.prod μ₂).withDensityᵥ e.2) s t
  obtain ⟨aR,bR,haR,hbR,hRect,_hDist⟩ := hReg
  let a := min aR aG
  let b := min bR bG
  have ha : 0 < a := lt_min haR haG
  have hb : 0 < b := lt_min hbR hbG
  have hAt (s t : ℝ) (hs : |s| < a) (ht : |t| < b) :
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model (PF s t) (QF s t)
        (Definitions.twoParameterDensity (p Phat) d.1 e.1 s t)
        (Definitions.twoParameterDensity (q Qhat) d.2 e.2 s t) :=
    Case1GapComponents.rectangle_actual_admissible μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
      d e aR bR s t hRect (hs.le.trans (min_le_left _ _)) (ht.le.trans (min_le_left _ _))
  have hEq (s t : ℝ) (hs : |s| < a) (ht : |t| < b) :
      χ (PF s t) (QF s t)=A (g s t)+s*B (g s t)+t*COp (g s t) := by
    have hRaw := hAt s t hs ht
    have hγ : γ (PF s t) ∈ domain := (h_riesz (PF s t,QF s t) hRaw.1).2.1
    have hAE := (Case1FeasibilityComponents.actual_nuisance_versions μ₁ μ₂ μW M p q coupling
      γClass αClass Γγ Γα valueγ valueα h_owner (PF s t) (QF s t) _ _ hRaw).2.2.2.2.1
    have hM := (hGamma s t (hs.trans_le (min_le_right _ _)) (ht.trans_le (min_le_right _ _))).1
    have hA := domain_operator_raw_presentation Phat domain _ hDense L₀ hL₀
      (μ₁.prod μ₂) C hC hBound _ (γ (PF s t)) hM hγ hAE
    have hB := domain_operator_raw_presentation Phat domain _ hDense Ld hLd
      (μ₁.prod μ₂) C hC hBound _ (γ (PF s t)) hM hγ hAE
    have hE := domain_operator_raw_presentation Phat domain _ hDense Le hLe
      (μ₁.prod μ₂) C hC hBound _ (γ (PF s t)) hM hγ hAE
    have hF := ((h_integrable (Phat,Qhat) h_anchor.1).1 _ hγ).1
    change (∫ z, m₁ z (γ (PF s t)) ∂(QF s t : Measure _))=A (g s t)+s*B (g s t)+t*COp (g s t)
    rw [rectangle_measure_integral (μ₁.prod μ₂) Qhat (QF s t) (q Qhat) d.2 e.2 s t
      hDens.2.1 hRaw.2.2.1 _ hF (hIntd _ hγ) (hInte _ hγ)]
    rw [show A (g s t)=_ from hA,show B (g s t)=_ from hB,show COp (g s t)=_ from hE]
  have hInner (s : ℝ) (hs : |s| < a) : HasDerivAt (g s) (u s) 0 := by
    have h := (hGamma s 0 (hs.trans_le (min_le_right _ _)) (by simpa using hbG)).2
    convert h using 1
    rfl
  have hBaseG : HasDerivAt (fun s => g s 0)
      (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d) 0 := by
    have hpZero (s : ℝ) : Definitions.twoParameterDensity (p Phat) d.1 e.1 s 0=
        Definitions.affineDensity (p Phat) d.1 s := by
      funext o
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    have hqZero (s : ℝ) : Definitions.twoParameterDensity (q Qhat) d.2 e.2 s 0=
        Definitions.affineDensity (q Qhat) d.2 s := by
      funext z
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    have hCurve : (fun s => g s 0)=(fun s => presentationL2 (μ₁.prod μ₂) (rawGamma valueγ
        (Definitions.affineDensity (p Phat) d.1 s) (Definitions.affineDensity (q Qhat) d.2 s))) := by
      funext s
      dsimp only [g]
      rw [hpZero,hqZero]
    rw [hCurve]
    exact (hC2.2.1 d hd).2
  have hProxy := affine_functional_mixed A B COp g u _ _ a ha hInner hOuter hBaseG
  have hActual : HasDerivAt (fun s => deriv (fun t => χ (PF s t) (QF s t)) 0)
      (A (nuisanceSecond (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d e)+
        B (u 0)+COp (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d)) 0 := by
    apply hProxy.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with s hs
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds (show -b < (0 : ℝ) by linarith) hb] with t ht
    exact hEq s t (abs_lt.mpr hs) (abs_lt.mpr ht)
  have hA := extended_integral_ref_class Phat domain _ hDense L₀ hL₀ (μ₁.prod μ₂) C hC hBound
    (nuisanceSecond (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d e)
  have hB := extended_integral_ref_class Phat domain _ hDense Ld hLd (μ₁.prod μ₂) C hC hBound
    (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) e)
  have hE := extended_integral_ref_class Phat domain _ hDense Le hLe (μ₁.prod μ₂) C hC hBound
    (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d)
  have hu : u 0=nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) e := by
    have hpZero : Definitions.affineDensity (p Phat) d.1 0=p Phat := by
      funext o
      simp only [Definitions.affineDensity,zero_mul,add_zero]
    have hqZero : Definitions.affineDensity (q Qhat) d.2 0=q Qhat := by
      funext z
      simp only [Definitions.affineDensity,zero_mul,add_zero]
    dsimp only [u]
    rw [hpZero,hqZero]
  rw [hu] at hActual
  exact hActual.deriv.trans (congrArg₂ (fun x y : ℝ => x+y) (congrArg₂ (fun x y : ℝ => x+y) hA.symm hB.symm) hE.symm)
end Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialComponents
-- SOURCE MODULE: TargetDifferentialLawComponents

set_option autoImplicit true
open Papers.GeneralFunctional
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialLawComponents
open Case1GapComponents TargetDifferentialComponents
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


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in

/-- [The target’s diagonal second derivative vanishes along the admitted invariant direction. The nuisance invariance is interpreted on the same statistical classes and fixed path presentations used by the stated interface.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the fixed-version and class-compatibility owner](hyp:h_owner), [the raw signed-density direction](hyp:d), [the finite raw-direction certificate](hyp:hd), [the actual fixed-time invariance](hyp:hInv). -/
lemma invariant_target_diagonal_zero
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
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
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)

    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)

    (d : RawDirection (Z₁ × Z₂) W)
    (hd : LocalDirection μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Phat Qhat (p Phat) (q Qhat) d)
    (hInv : ∀ t : ℝ, |t| ≤ ct →
      γClass (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t) = γClass Phat) :
    targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d=0 := by
  classical
  obtain ⟨δ,hδ,hSeg⟩ := hd.2
  let b := min δ ct
  have hb : 0 < b := lt_min hδ h_neighborhood.2.1
  have hbδ : b ≤ δ := min_le_left _ _
  have hbct : b ≤ ct := min_le_right _ _
  let G := ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1
  let K := (μ₁.prod μ₂).withDensityᵥ d.2
  let PF := fun t => signedPathLaw Phat G t
  let QF := fun t => signedPathLaw Qhat K t
  have hBase := Case1FeasibilityComponents.regular_base_of_segment μ₁ μ₂ μW M model Phat Qhat
    (p Phat) (p Phat) (q Qhat) (q Qhat) d r δ hδ.le hSeg
  have hAt (t : ℝ) (ht : |t| ≤ b) : RegularBase μ₁ μ₂ μW M model (p Phat) (q Qhat) r
      (PF t) (QF t) (Definitions.affineDensity (p Phat) d.1 t) (Definitions.affineDensity (q Qhat) d.2 t) :=
    ParametricPathComponents.regular_segment_actual_base μ₁ μ₂ μW M model Phat Qhat
      (p Phat) (p Phat) (q Qhat) (q Qhat) d r δ t hSeg (ht.trans hbδ)
  have hInvAE (t : ℝ) (ht : |t| ≤ b) : γ (PF t) =ᵐ[(trainingMarginal (PF t) : Measure (Z₁ × Z₂))] γ Phat := by
    have hAd := (hAt t ht).1
    have hStat := Case1FeasibilityComponents.feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling
      (PF t) (QF t) hAd.1
    have hV := (h_owner (PF t) (QF t) (p (PF t)) (q (QF t)) hStat).1
    have hA := (h_owner Phat Qhat (p Phat) (q Qhat) h_anchor).1
    have hClass : γClass (PF t) = γClass Phat := hInv t (ht.trans hbct)
    rw [hClass] at hV
    have hRef := selectedVersions_ae_eq (γClass Phat) _ _ hV hA
    have hMarg := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW (PF t)
      (Definitions.affineDensity (p Phat) d.1 t) hAd.2.1
    have hAC : (trainingMarginal (PF t) : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂ := by
      rw [← hMarg.2.2]
      exact withDensity_absolutelyContinuous _ _
    exact hRef.filter_mono hAC.ae_le
  have hγAnchor : γ Phat ∈ domain := (h_riesz (Phat,Qhat) h_anchor.1).2.1
  have hFixed (t : ℝ) (ht : |t| ≤ b) : χ (PF t) (QF t)=∫ z, m₁ z (γ Phat) ∂(QF t : Measure (Z₁ × Z₂)) := by
    obtain ⟨_hDense,hγt,_hLin,_hMeas,_hNZ,_hNuEq,_hAeq,_hNu,L,_hLν,hExt⟩ := h_riesz (PF t,QF t) (hAt t ht).1.1
    exact target_integral_of_domain_ae (PF t) (QF t) m₁ γ (γ Phat) domain L hExt hγt hγAnchor (hInvAE t ht)
  have hP (t : ℝ) (ht : |t| ≤ b) : ∃ R : ProbabilityMeasure ((Z₁ × Z₂) × W),
      (R : Measure _).toSignedMeasure=(Phat : Measure _).toSignedMeasure+t • G := by
    obtain ⟨R,S,hR,_hS,_hBase⟩ := hSeg t (ht.trans hbδ)
    exact ⟨R,hR⟩
  have hQ (t : ℝ) (ht : |t| ≤ b) : ∃ S : ProbabilityMeasure (Z₁ × Z₂),
      (S : Measure _).toSignedMeasure=(Qhat : Measure _).toSignedMeasure+t • K := by
    obtain ⟨R,S,_hR,hS,_hBase⟩ := hSeg t (ht.trans hbδ)
    exact ⟨S,hS⟩
  have hm : |(-b)| ≤ b := by rw [abs_neg,abs_of_pos hb]
  have hp : |b| ≤ b := by rw [abs_of_pos hb]
  have hMinus : Integrable (fun z => m₁ z (γ Phat)) (QF (-b) : Measure (Z₁ × Z₂)) :=
    ((h_integrable (PF (-b),QF (-b)) (hAt (-b) hm).1.1).1 _ hγAnchor).1
  have hPlus : Integrable (fun z => m₁ z (γ Phat)) (QF b : Measure (Z₁ × Z₂)) :=
    ((h_integrable (PF b,QF b) (hAt b hp).1.1).1 _ hγAnchor).1
  let Eminus := ∫ z, m₁ z (γ Phat) ∂(QF (-b) : Measure (Z₁ × Z₂))
  let Eplus := ∫ z, m₁ z (γ Phat) ∂(QF b : Measure (Z₁ × Z₂))
  let A := (Eplus-Eminus)/(2*b)
  let B := (Eplus+Eminus)/2
  have hAffine (t : ℝ) (ht : |t| ≤ b) : χ (PF t) (QF t)=A*t+B := by
    rw [hFixed t ht,signed_path_expectation_affine Qhat K b hb hQ (fun z => m₁ z (γ Phat)) hMinus hPlus t ht]
    dsimp only [A,B,Eminus,Eplus,QF]
    field_simp
    ring
  have hDiag := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat
    (p Phat) (p Phat) (q Qhat) (q Qhat) d r δ hδ hSeg
  have hSecond := (h_targetC2 Phat Qhat (p Phat) (q Qhat) hBase).2 d hd d hd hDiag
  exact Papers.GeneralFunctional.TargetDifferentialComponents.diagonal_second_zero_of_affine Phat Qhat G K χ b A B
    (targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d) hb hP hQ hAffine hSecond

omit [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW] in
set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in

/-- [An admitted local direction has a bounded extension of its directional target-moment integral on the actual population L2 space.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the fixed-version and class-compatibility owner](hyp:h_owner), [the raw signed-density direction](hyp:d), [the finite raw-direction certificate](hyp:hd). -/
lemma local_direction_integral_extension
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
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
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)

    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)

    (d : RawDirection (Z₁ × Z₂) W)
    (hd : LocalDirection μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Phat Qhat (p Phat) (q Qhat) d) :
    ∃ L : StrongDual ℝ (PopulationL2 Phat),
      ExtendsDomainIntegral Phat domain (fun f => ∫ z, m₁ z f*d.2 z ∂μ₁.prod μ₂) L ∧
      ∀ f ∈ domain, Integrable (fun z => m₁ z f*d.2 z) (μ₁.prod μ₂) := by
  classical
  obtain ⟨b₀,b₁,hDens⟩ := h_density
  obtain ⟨δ,hδ,hSeg⟩ := hd.2
  let n := rawDirectionNorm μ₁ μ₂ μW normG normK d
  have hn : 0 ≤ n := ENNReal.toReal_nonneg
  let C := max 1 n
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let a := min δ (b₀/(2*C))
  have ha : 0 < a := lt_min hδ (div_pos hDens.2.2.1 (by positivity))
  have haδ : a ≤ δ := min_le_left _ _
  have haCap : a ≤ b₀/(2*C) := min_le_right _ _
  let G := ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1
  let K := (μ₁.prod μ₂).withDensityᵥ d.2
  let PF := fun t => signedPathLaw Phat G t
  let QF := fun t => signedPathLaw Qhat K t
  have hAt (t : ℝ) (ht : |t| ≤ a) : RegularBase μ₁ μ₂ μW M model (p Phat) (q Qhat) r
      (PF t) (QF t) (Definitions.affineDensity (p Phat) d.1 t) (Definitions.affineDensity (q Qhat) d.2 t) :=
    ParametricPathComponents.regular_segment_actual_base μ₁ μ₂ μW M model Phat Qhat
      (p Phat) (p Phat) (q Qhat) (q Qhat) d r δ t hSeg (ht.trans haδ)
  have hDir := Papers.GeneralFunctional.TargetDifferentialComponents.finite_direction_density_le_norm μ₁ μ₂ μW normG normK h_normG h_normK d hd.1
  have hTrain (t : ℝ) (ht : |t| ≤ a) : (PF t : Measure ((Z₁ × Z₂) × W)) ≤ (2 : ℝ≥0∞) • (Phat : Measure _) := by
    have hStep := Papers.GeneralFunctional.TargetDifferentialComponents.single_density_distance_le ((μ₁.prod μ₂).prod μW) (p Phat) d.1 n t hDir.1
    have htn : |t| *n ≤ b₀ := by
      have htC := mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) n) (abs_nonneg t)
      have haC := (le_div_iff₀ (by positivity : 0 < 2*C)).mp haCap
      have htt := mul_le_mul_of_nonneg_right ht hC.le
      change |t| *n ≤ |t| *C at htC
      nlinarith [hDens.2.2.1]
    exact Case1FeasibilityComponents.measure_le_twice ((μ₁.prod μ₂).prod μW) Phat (PF t) (p Phat)
      (Definitions.affineDensity (p Phat) d.1 t) hDens.1 (hAt t ht).1.2.1 b₀ hDens.2.2.1
      (hDens.2.2.2.2.1.mono fun _ hx => hx.1) (hStep.trans (ENNReal.ofReal_le_ofReal htn))
  have hm : |(-a)| ≤ a := by rw [abs_neg,abs_of_pos ha]
  have hp : |a| ≤ a := by rw [abs_of_pos ha]
  obtain ⟨_hDenseM,_hγM,_hLinearM,_hMeasM,_hNZM,_hEqM,_hAM,_hνM,Lm,_hRepM,hExtM⟩ :=
    h_riesz (PF (-a),QF (-a)) (hAt (-a) hm).1.1
  obtain ⟨_hDenseP,_hγP,_hLinearP,_hMeasP,_hNZP,_hEqP,_hAP,_hνP,Lp,_hRepP,hExtP⟩ :=
    h_riesz (PF a,QF a) (hAt a hp).1.1
  have hLm := Papers.GeneralFunctional.TargetDifferentialComponents.extends_domain_of_witnesses (PF (-a)) domain (fun f => ∫ z, m₁ z f ∂(QF (-a) : Measure _)) Lm hExtM
  have hLp := Papers.GeneralFunctional.TargetDifferentialComponents.extends_domain_of_witnesses (PF a) domain (fun f => ∫ z, m₁ z f ∂(QF a : Measure _)) Lp hExtP
  have hIm (f : Z₁ × Z₂ → ℝ) (hf : f ∈ domain) : Integrable (fun z => m₁ z f) (QF (-a) : Measure _) :=
    ((h_integrable (PF (-a),QF (-a)) (hAt (-a) hm).1.1).1 f hf).1
  have hIp (f : Z₁ × Z₂ → ℝ) (hf : f ∈ domain) : Integrable (fun z => m₁ z f) (QF a : Measure _) :=
    ((h_integrable (PF a,QF a) (hAt a hp).1.1).1 f hf).1
  have hQm := (hAt (-a) hm).1.2.2.1
  have hQp := (hAt a hp).1.2.2.1
  obtain ⟨L,hL⟩ := Papers.GeneralFunctional.TargetDifferentialComponents.directional_extension_from_endpoints (μ₁.prod μ₂) Phat (PF (-a)) (PF a) (QF (-a)) (QF a)
    (q Qhat) d.2 a ha hQm hQp domain m₁ Lm Lp hLm hLp hIm hIp 2 2 (by norm_num) (by norm_num)
    (Case1FeasibilityComponents.training_marginal_domination Phat (PF (-a)) (hTrain (-a) hm))
    (Case1FeasibilityComponents.training_marginal_domination Phat (PF a) (hTrain a hp))
  refine ⟨L,hL,?_⟩
  intro f hf
  exact (Papers.GeneralFunctional.TargetDifferentialComponents.endpoint_integral_difference (μ₁.prod μ₂) (QF (-a)) (QF a) (q Qhat) d.2 a ha hQm hQp
    (fun z => m₁ z f) (hIm f hf) (hIp f hf)).1

set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in

/-- [The actual first target derivative equals the target-law pairing with the regression derivative plus the target-direction moment term, on the declared support and domain.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the fixed-version and class-compatibility owner](hyp:h_owner), [the raw signed-density direction](hyp:d), [the finite raw-direction certificate](hyp:hd). -/
lemma actual_target_first
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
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
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)

    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)

    (d : RawDirection (Z₁ × Z₂) W)
    (hd : LocalDirection μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Phat Qhat (p Phat) (q Qhat) d) :
    targetFirstRaw μ₁ μ₂ μW Phat Qhat χ d =
      extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f ∂(Qhat : Measure _))
        (l2First (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d)+
      ∫ z, m₁ z (γ Phat)*d.2 z ∂μ₁.prod μ₂ := by
  classical
  obtain ⟨δ,hδ,hSeg⟩ := hd.2
  have hBase := Case1FeasibilityComponents.regular_base_of_segment μ₁ μ₂ μW M model Phat Qhat
    (p Phat) (p Phat) (q Qhat) (q Qhat) d r δ hδ.le hSeg
  have hC2 := (h_nuisanceC2 Phat Qhat (p Phat) (q Qhat) hBase).1
  obtain ⟨⟨a,ha,hMem⟩,hg⟩ := hC2.2.1 d hd
  have hDensityCopy := h_density
  obtain ⟨b₀,b₁,hDens⟩ := hDensityCopy
  obtain ⟨C,hC,hBound⟩ := Papers.GeneralFunctional.TargetDifferentialComponents.anchor_marginal_reference_domination (μ₁.prod μ₂) μW Phat Qhat
    (p Phat) (q Qhat) hDens.1 hDens.2.1 b₀ b₁ hDens.2.2.1
    (hDens.2.2.2.2.1.mono fun _ hz => hz.1) (hDens.2.2.2.2.1.mono fun _ hz => hz.2)
  obtain ⟨hDense,hγ₀,_hLin,_hMeas,_hNZ,_hNuEq,_hAeq,_hNu,L₀,_hLν,hExt₀⟩ := h_riesz (Phat,Qhat) h_anchor.1
  have hL₀ := Papers.GeneralFunctional.TargetDifferentialComponents.extends_domain_of_witnesses Phat domain _ L₀ hExt₀
  obtain ⟨Ld,hLd,hIntd⟩ := local_direction_integral_extension μ₁ μ₂ μW M p q coupling Phat Qhat
    normG normK m₁ ρ νm νρ domain γClass αClass Γγ Γα valueγ valueα Φ r ct L₁ L₂ Lχ₂ Lχ₃
    h_anchor h_normG h_normK h_density h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder
    h_change h_targetC2 h_hessian h_convex h_slice h_riesz h_integrable h_representation h_dominated h_owner d hd
  let T : Lp ℝ 2 (μ₁.prod μ₂) →L[ℝ] PopulationL2 Phat := Lp.LpToLpOfMeasureLeSMul hC hBound
  let A := L₀.comp T
  let B := Ld.comp T
  let g := fun t => presentationL2 (μ₁.prod μ₂) (rawGamma valueγ
    (Definitions.affineDensity (p Phat) d.1 t) (Definitions.affineDensity (q Qhat) d.2 t))
  let G := ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1
  let K := (μ₁.prod μ₂).withDensityᵥ d.2
  let PF := fun t => signedPathLaw Phat G t
  let QF := fun t => signedPathLaw Qhat K t
  let b := min δ a
  have hb : 0 < b := lt_min hδ ha
  have hAt (t : ℝ) (ht : |t| < b) : RegularBase μ₁ μ₂ μW M model (p Phat) (q Qhat) r
      (PF t) (QF t) (Definitions.affineDensity (p Phat) d.1 t) (Definitions.affineDensity (q Qhat) d.2 t) :=
    ParametricPathComponents.regular_segment_actual_base μ₁ μ₂ μW M model Phat Qhat
      (p Phat) (p Phat) (q Qhat) (q Qhat) d r δ t hSeg (ht.le.trans (min_le_left _ _))
  have hEq (t : ℝ) (ht : |t| < b) : χ (PF t) (QF t)=A (g t)+t*B (g t) := by
    have hRaw := (hAt t ht).1
    have hγ : γ (PF t) ∈ domain := (h_riesz (PF t,QF t) hRaw.1).2.1
    have hAE := (Case1FeasibilityComponents.actual_nuisance_versions μ₁ μ₂ μW M p q coupling
      γClass αClass Γγ Γα valueγ valueα h_owner (PF t) (QF t) _ _ hRaw).2.2.2.2.1
    have hM := hMem t (ht.trans_le (min_le_right _ _))
    have hA := Papers.GeneralFunctional.TargetDifferentialComponents.domain_operator_raw_presentation Phat domain _ hDense L₀ hL₀
      (μ₁.prod μ₂) C hC hBound _ (γ (PF t)) hM hγ hAE
    have hB := Papers.GeneralFunctional.TargetDifferentialComponents.domain_operator_raw_presentation Phat domain _ hDense Ld hLd
      (μ₁.prod μ₂) C hC hBound _ (γ (PF t)) hM hγ hAE
    have hF := ((h_integrable (Phat,Qhat) h_anchor.1).1 _ hγ).1
    change (∫ z, m₁ z (γ (PF t)) ∂(QF t : Measure _))=A (g t)+t*B (g t)
    rw [Papers.GeneralFunctional.TargetDifferentialComponents.affine_measure_integral (μ₁.prod μ₂) Qhat (QF t) (q Qhat) d.2 t hDens.2.1 hRaw.2.2.1
      _ hF (hIntd _ hγ)]
    exact congrArg₂ (fun x y : ℝ => x+t*y) hA.symm hB.symm
  have hProxy := Papers.GeneralFunctional.TargetDifferentialComponents.affine_functional_first A B g _ hg
  have hActual : HasDerivAt (fun t => χ (PF t) (QF t))
      (A (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d)+B (g 0)) 0 := by
    apply hProxy.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (show -b < (0 : ℝ) by linarith) hb] with t ht
    exact hEq t (abs_lt.mpr ht)
  have hE := Papers.GeneralFunctional.TargetDifferentialComponents.extended_integral_ref_class Phat domain _ hDense L₀ hL₀ (μ₁.prod μ₂) C hC hBound
    (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d)
  have hZero : rawGamma valueγ (Definitions.affineDensity (p Phat) d.1 0)
      (Definitions.affineDensity (q Qhat) d.2 0)=γ Phat := by
    have hpZero : Definitions.affineDensity (p Phat) d.1 0=p Phat := by
      funext o
      simp only [Definitions.affineDensity,zero_mul,add_zero]
    rw [hpZero]
    rfl
  have hB₀ : B (g 0)=∫ z, m₁ z (γ Phat)*d.2 z ∂μ₁.prod μ₂ := by
    apply Papers.GeneralFunctional.TargetDifferentialComponents.domain_operator_raw_presentation Phat domain _ hDense Ld hLd (μ₁.prod μ₂) C hC hBound
      _ (γ Phat) (hMem 0 (by simpa using ha)) hγ₀
    exact Filter.EventuallyEq.of_eq hZero
  exact hActual.deriv.trans (congrArg₂ (fun x y : ℝ => x+y) hE.symm hB₀)

set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in

/-- [The actual mixed target derivative equals the regression mixed-derivative pairing plus both target-direction cross terms on the admitted rectangle and domain.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the fixed-version and class-compatibility owner](hyp:h_owner), [the raw signed-density direction](hyp:d), [the finite raw-direction certificate](hyp:hd), [the second raw direction](hyp:e), [the companion finite-direction certificate](hyp:he), [the regularity of the stated local path](hyp:hReg). -/
lemma actual_target_mixed
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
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
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)

    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)

    (d : RawDirection (Z₁ × Z₂) W)
    (hd : LocalDirection μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Phat Qhat (p Phat) (q Qhat) d)
    (e : RawDirection (Z₁ × Z₂) W)
    (he : LocalDirection μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Phat Qhat (p Phat) (q Qhat) e)
    (hReg : RegularRectangle μ₁ μ₂ μW M model (p Phat) (q Qhat) r Phat Qhat (p Phat) (q Qhat) d e) :
    targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d e =
      extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f ∂(Qhat : Measure _))
        (l2Second (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d e)+
      extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f*d.2 z ∂μ₁.prod μ₂)
        (l2First (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) e)+
      extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f*e.2 z ∂μ₁.prod μ₂)
        (l2First (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d) := by
  classical
  obtain ⟨δ,hδ,hSeg⟩ := hd.2
  have hBase := Case1FeasibilityComponents.regular_base_of_segment μ₁ μ₂ μW M model Phat Qhat
    (p Phat) (p Phat) (q Qhat) (q Qhat) d r δ hδ.le hSeg
  have hC2 := (h_nuisanceC2 Phat Qhat (p Phat) (q Qhat) hBase).1
  obtain ⟨⟨aG,bG,haG,hbG,hGamma⟩,hOuter⟩ := hC2.2.2.1 d hd e he hReg
  have hDensityCopy := h_density
  obtain ⟨b₀,b₁,hDens⟩ := hDensityCopy
  obtain ⟨C,hC,hBound⟩ := Papers.GeneralFunctional.TargetDifferentialComponents.anchor_marginal_reference_domination (μ₁.prod μ₂) μW Phat Qhat
    (p Phat) (q Qhat) hDens.1 hDens.2.1 b₀ b₁ hDens.2.2.1
    (hDens.2.2.2.2.1.mono fun _ hz => hz.1) (hDens.2.2.2.2.1.mono fun _ hz => hz.2)
  obtain ⟨hDense,hγ₀,_hLin,_hMeas,_hNZ,_hNuEq,_hAeq,_hNu,L₀,_hLν,hExt₀⟩ := h_riesz (Phat,Qhat) h_anchor.1
  have hL₀ := Papers.GeneralFunctional.TargetDifferentialComponents.extends_domain_of_witnesses Phat domain _ L₀ hExt₀
  obtain ⟨Ld,hLd,hIntd⟩ := local_direction_integral_extension μ₁ μ₂ μW M p q coupling Phat Qhat
    normG normK m₁ ρ νm νρ domain γClass αClass Γγ Γα valueγ valueα Φ r ct L₁ L₂ Lχ₂ Lχ₃
    h_anchor h_normG h_normK h_density h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder
    h_change h_targetC2 h_hessian h_convex h_slice h_riesz h_integrable h_representation h_dominated h_owner d hd
  obtain ⟨Le,hLe,hInte⟩ := local_direction_integral_extension μ₁ μ₂ μW M p q coupling Phat Qhat
    normG normK m₁ ρ νm νρ domain γClass αClass Γγ Γα valueγ valueα Φ r ct L₁ L₂ Lχ₂ Lχ₃
    h_anchor h_normG h_normK h_density h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder
    h_change h_targetC2 h_hessian h_convex h_slice h_riesz h_integrable h_representation h_dominated h_owner e he
  let T : Lp ℝ 2 (μ₁.prod μ₂) →L[ℝ] PopulationL2 Phat := Lp.LpToLpOfMeasureLeSMul hC hBound
  let A := L₀.comp T
  let B := Ld.comp T
  let COp := Le.comp T
  let g := fun s t => presentationL2 (μ₁.prod μ₂) (rawGamma valueγ
    (Definitions.twoParameterDensity (p Phat) d.1 e.1 s t)
    (Definitions.twoParameterDensity (q Qhat) d.2 e.2 s t))
  let u := fun s => nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ)
    (Definitions.affineDensity (p Phat) d.1 s) (Definitions.affineDensity (q Qhat) d.2 s) e
  let PF := fun s t => signedTwoParameterLaw Phat
    (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) s t
  let QF := fun s t => signedTwoParameterLaw Qhat
    ((μ₁.prod μ₂).withDensityᵥ d.2) ((μ₁.prod μ₂).withDensityᵥ e.2) s t
  obtain ⟨aR,bR,haR,hbR,hRect,_hDist⟩ := hReg
  let a := min aR aG
  let b := min bR bG
  have ha : 0 < a := lt_min haR haG
  have hb : 0 < b := lt_min hbR hbG
  have hAt (s t : ℝ) (hs : |s| < a) (ht : |t| < b) :
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model (PF s t) (QF s t)
        (Definitions.twoParameterDensity (p Phat) d.1 e.1 s t)
        (Definitions.twoParameterDensity (q Qhat) d.2 e.2 s t) :=
    Case1GapComponents.rectangle_actual_admissible μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
      d e aR bR s t hRect (hs.le.trans (min_le_left _ _)) (ht.le.trans (min_le_left _ _))
  have hEq (s t : ℝ) (hs : |s| < a) (ht : |t| < b) :
      χ (PF s t) (QF s t)=A (g s t)+s*B (g s t)+t*COp (g s t) := by
    have hRaw := hAt s t hs ht
    have hγ : γ (PF s t) ∈ domain := (h_riesz (PF s t,QF s t) hRaw.1).2.1
    have hAE := (Case1FeasibilityComponents.actual_nuisance_versions μ₁ μ₂ μW M p q coupling
      γClass αClass Γγ Γα valueγ valueα h_owner (PF s t) (QF s t) _ _ hRaw).2.2.2.2.1
    have hM := (hGamma s t (hs.trans_le (min_le_right _ _)) (ht.trans_le (min_le_right _ _))).1
    have hA := Papers.GeneralFunctional.TargetDifferentialComponents.domain_operator_raw_presentation Phat domain _ hDense L₀ hL₀
      (μ₁.prod μ₂) C hC hBound _ (γ (PF s t)) hM hγ hAE
    have hB := Papers.GeneralFunctional.TargetDifferentialComponents.domain_operator_raw_presentation Phat domain _ hDense Ld hLd
      (μ₁.prod μ₂) C hC hBound _ (γ (PF s t)) hM hγ hAE
    have hE := Papers.GeneralFunctional.TargetDifferentialComponents.domain_operator_raw_presentation Phat domain _ hDense Le hLe
      (μ₁.prod μ₂) C hC hBound _ (γ (PF s t)) hM hγ hAE
    have hF := ((h_integrable (Phat,Qhat) h_anchor.1).1 _ hγ).1
    change (∫ z, m₁ z (γ (PF s t)) ∂(QF s t : Measure _))=A (g s t)+s*B (g s t)+t*COp (g s t)
    rw [Papers.GeneralFunctional.TargetDifferentialComponents.rectangle_measure_integral (μ₁.prod μ₂) Qhat (QF s t) (q Qhat) d.2 e.2 s t
      hDens.2.1 hRaw.2.2.1 _ hF (hIntd _ hγ) (hInte _ hγ)]
    rw [show A (g s t)=_ from hA,show B (g s t)=_ from hB,show COp (g s t)=_ from hE]
  have hInner (s : ℝ) (hs : |s| < a) : HasDerivAt (g s) (u s) 0 := by
    have h := (hGamma s 0 (hs.trans_le (min_le_right _ _)) (by simpa using hbG)).2
    convert h using 1
    rfl
  have hBaseG : HasDerivAt (fun s => g s 0)
      (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d) 0 := by
    have hpZero (s : ℝ) : Definitions.twoParameterDensity (p Phat) d.1 e.1 s 0=
        Definitions.affineDensity (p Phat) d.1 s := by
      funext o
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    have hqZero (s : ℝ) : Definitions.twoParameterDensity (q Qhat) d.2 e.2 s 0=
        Definitions.affineDensity (q Qhat) d.2 s := by
      funext z
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    have hCurve : (fun s => g s 0)=(fun s => presentationL2 (μ₁.prod μ₂) (rawGamma valueγ
        (Definitions.affineDensity (p Phat) d.1 s) (Definitions.affineDensity (q Qhat) d.2 s))) := by
      funext s
      dsimp only [g]
      rw [hpZero,hqZero]
    rw [hCurve]
    exact (hC2.2.1 d hd).2
  have hProxy := Papers.GeneralFunctional.TargetDifferentialComponents.affine_functional_mixed A B COp g u _ _ a ha hInner hOuter hBaseG
  have hActual : HasDerivAt (fun s => deriv (fun t => χ (PF s t) (QF s t)) 0)
      (A (nuisanceSecond (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d e)+
        B (u 0)+COp (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d)) 0 := by
    apply hProxy.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with s hs
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds (show -b < (0 : ℝ) by linarith) hb] with t ht
    exact hEq s t (abs_lt.mpr hs) (abs_lt.mpr ht)
  have hA := Papers.GeneralFunctional.TargetDifferentialComponents.extended_integral_ref_class Phat domain _ hDense L₀ hL₀ (μ₁.prod μ₂) C hC hBound
    (nuisanceSecond (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d e)
  have hB := Papers.GeneralFunctional.TargetDifferentialComponents.extended_integral_ref_class Phat domain _ hDense Ld hLd (μ₁.prod μ₂) C hC hBound
    (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) e)
  have hE := Papers.GeneralFunctional.TargetDifferentialComponents.extended_integral_ref_class Phat domain _ hDense Le hLe (μ₁.prod μ₂) C hC hBound
    (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d)
  have hu : u 0=nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) e := by
    have hpZero : Definitions.affineDensity (p Phat) d.1 0=p Phat := by
      funext o
      simp only [Definitions.affineDensity,zero_mul,add_zero]
    have hqZero : Definitions.affineDensity (q Qhat) d.2 0=q Qhat := by
      funext z
      simp only [Definitions.affineDensity,zero_mul,add_zero]
    dsimp only [u]
    rw [hpZero,hqZero]
  rw [hu] at hActual
  exact hActual.deriv.trans (congrArg₂ (fun x y : ℝ => x+y) (congrArg₂ (fun x y : ℝ => x+y) hA.symm hB.symm) hE.symm)

end Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialLawComponents

-- SOURCE MODULE: PartitionGapScopeComponents

set_option autoImplicit true
open Papers.GeneralFunctional
set_option autoImplicit false
open MeasureTheory
namespace Papers.GeneralFunctional.FixedKernelLowerRebased.PartitionGapScopeComponents.SignPresentation


/-- [A sign modulation uses one of the two admissible endpoint presentations on each fibre and therefore gives the stated admissible raw presentation for the actual candidate laws.](goal) Use [the reference spaces](hyp:Z₁,Z₂,W), [the reference measures](hyp:μW,μ₁,μ₂), [the actual training and target laws](hyp:P,Q), [the raw slice class](hyp:M), [the law-pair model](hyp:model), [the training density presentation](hyp:p), [the target density presentation](hyp:q), [the raw signed-density direction](hyp:d), [the first-coordinate multiplier](hyp:ψ), [the path time](hyp:t), [the multiplier’s sign-valued range](hyp:hSign), [the positive-time training law](hyp:Pplus), [the negative-time training law](hyp:Pminus), [the positive-time target law](hyp:Qplus), [the negative-time target law](hyp:Qminus), [the positive-time admissible presentation](hyp:hPlus), [the negative-time admissible presentation](hyp:hMinus), [membership of the actual law pair in the model](hyp:hPQ), [the training density representation](hyp:hp), [the target density representation](hyp:hq). -/
lemma admissible_sign_modulation_of_two_presentations {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (ψ : Z₁ → ℝ) (t : ℝ)
    (hSign : ∀ z,ψ z=1 ∨ ψ z=-1)
    (Pplus Pminus P : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (Qplus Qminus Q : ProbabilityMeasure (Z₁ × Z₂))
    (hPlus : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Pplus Qplus
      (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t))
    (hMinus : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Pminus Qminus
      (Definitions.affineDensity p d.1 (-t)) (Definitions.affineDensity q d.2 (-t)))
    (hPQ : (P,Q) ∈ model)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P
      (Definitions.affineDensity p (modulateRaw ψ d).1 t))
    (hq : RepresentsDensity (μ₁.prod μ₂) Q
      (Definitions.affineDensity q (modulateRaw ψ d).2 t)) :
    Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q
      (Definitions.affineDensity p (modulateRaw ψ d).1 t)
      (Definitions.affineDensity q (modulateRaw ψ d).2 t) := by
  refine ⟨hPQ,hp,hq,?_⟩
  filter_upwards [hPlus.2.2.2,hMinus.2.2.2] with z₁ hPos hNeg
  rcases hSign z₁ with hz | hz
  · simpa [Definitions.ConditionalDensitySlices,Definitions.affineDensity,modulateRaw,hz] using hPos
  · have hP : (fun zw : Z₂ × W => Definitions.affineDensity p (modulateRaw ψ d).1 t ((z₁,zw.1),zw.2)) =
        (fun zw : Z₂ × W => Definitions.affineDensity p d.1 (-t) ((z₁,zw.1),zw.2)) := by
      funext zw
      dsimp only [Definitions.affineDensity,modulateRaw]
      rw [hz]
      ring
    have hQ : (fun z₂ => Definitions.affineDensity q (modulateRaw ψ d).2 t (z₁,z₂)) =
        (fun z₂ => Definitions.affineDensity q d.2 (-t) (z₁,z₂)) := by
      funext z₂
      dsimp only [Definitions.affineDensity,modulateRaw]
      rw [hz]
      ring
    change (fun zw : Z₂ × W => Definitions.affineDensity p (modulateRaw ψ d).1 t ((z₁,zw.1),zw.2)) ∈ M ∧
      Integrable (fun zw : Z₂ × W => Definitions.affineDensity p (modulateRaw ψ d).1 t ((z₁,zw.1),zw.2)) (μ₂.prod μW) ∧
      Integrable (fun z₂ => Definitions.affineDensity q (modulateRaw ψ d).2 t (z₁,z₂)) μ₂
    rw [hP,hQ]
    exact hNeg


/-- [An admitted represented affine segment supplies the diagonal two-parameter rectangle at half its radius by adding the two parameters.](goal) Use [the reference spaces](hyp:Z₁,Z₂,W), [the reference measures](hyp:μW,μ₁,μ₂), [the actual training and target laws](hyp:P,Q), [the raw slice class](hyp:M), [the law-pair model](hyp:model), [the training density presentation](hyp:p), [the target density presentation](hyp:q), [the raw signed-density direction](hyp:d), [the density-neighborhood radius](hyp:r), [the admitted one-direction segment](hyp:hSegment). -/
lemma presented_diagonal_rectangle_of_affine_segment {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (r : ℝ)
    (hSegment : ∀ u : ℝ,|u| ≤ r → ∃ R : ProbabilityMeasure ((Z₁ × Z₂) × W),
      ∃ S : ProbabilityMeasure (Z₁ × Z₂),
      (R : Measure ((Z₁ × Z₂) × W)).toSignedMeasure =
        (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure + u • (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) ∧
      (S : Measure (Z₁ × Z₂)).toSignedMeasure =
        (Q : Measure (Z₁ × Z₂)).toSignedMeasure + u • ((μ₁.prod μ₂).withDensityᵥ d.2) ∧
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model R S
        (Definitions.affineDensity p d.1 u) (Definitions.affineDensity q d.2 u)) :
    PresentedRectangle μ₁ μ₂ μW M model P Q p q d d (r/2) (r/2) := by
  intro s t hs ht
  have hst : |s+t| ≤ r := (abs_add_le s t).trans (by linarith)
  obtain ⟨R,S,hR,hS,hA⟩ := hSegment (s+t) hst
  refine ⟨R,S,?_,?_,?_⟩
  · simpa only [add_smul,add_assoc] using hR
  · simpa only [add_smul,add_assoc] using hS
  · have hpEq : Definitions.twoParameterDensity p d.1 d.1 s t = Definitions.affineDensity p d.1 (s+t) := by
      funext o
      dsimp only [Definitions.twoParameterDensity,Definitions.affineDensity]
      ring
    have hqEq : Definitions.twoParameterDensity q d.2 d.2 s t = Definitions.affineDensity q d.2 (s+t) := by
      funext z
      dsimp only [Definitions.twoParameterDensity,Definitions.affineDensity]
      ring
    rw [hpEq,hqEq]
    exact hA


/-- [The standing modulation path and original admissible endpoints give an actual presented sign-modulated diagonal rectangle with the stated common radius.](goal) Use [the reference spaces](hyp:Z₁,Z₂,W), [the reference measures](hyp:μW,μ₁,μ₂), [the fixed anchor laws](hyp:Phat,Qhat), [the raw slice class](hyp:M), [the law-pair model](hyp:model), [the training density presentation](hyp:p), [the target density presentation](hyp:q), [the training density representation](hyp:hp), [the target density representation](hyp:hq), [the model’s density representation certificates](hyp:hrep), [the raw signed-density direction](hyp:d), [the density-neighborhood radius](hyp:r), [the modulation radius](hyp:rmod), [the positive path radius](hyp:hr), [the training-direction measurability and integrability](hyp:hdg), [the target-direction measurability and integrability](hyp:hdk), [the original admissible affine endpoints](hyp:hOriginal), [the law modulation condition at the chosen radius](hyp:hmod), [the first-coordinate multiplier](hyp:ψ), [the multiplier’s measurability](hyp:hψ), [the multiplier’s sign-valued range](hyp:hSign), [the centered modulated raw directions](hyp:hCenter). -/
lemma presented_sign_diagonal_rectangle {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) Phat (p Phat))
    (hq : RepresentsDensity (μ₁.prod μ₂) Qhat (q Qhat))
    (hrep : ∀ PQ ∈ model,RepresentsDensity ((μ₁.prod μ₂).prod μW) PQ.1 (p PQ.1) ∧
      RepresentsDensity (μ₁.prod μ₂) PQ.2 (q PQ.2))
    (d : RawDirection (Z₁ × Z₂) W) (r rmod : ℝ) (hr : 0 < r)
    (hdg : Measurable d.1 ∧ Integrable d.1 ((μ₁.prod μ₂).prod μW) ∧
      eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) < ⊤)
    (hdk : Measurable d.2 ∧ Integrable d.2 (μ₁.prod μ₂) ∧ eLpNorm d.2 ⊤ (μ₁.prod μ₂) < ⊤)
    (hOriginal : ∀ u : ℝ,|u| ≤ r → ∃ P : ProbabilityMeasure ((Z₁ × Z₂) × W),
      ∃ Q : ProbabilityMeasure (Z₁ × Z₂),Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q
        (Definitions.affineDensity (p Phat) d.1 u) (Definitions.affineDensity (q Qhat) d.2 u))
    (hmod : ModulationAtRadius μ₁ μ₂ μW model Phat Qhat d rmod)
    (ψ : Z₁ → ℝ) (hψ : Measurable ψ) (hSign : ∀ z,ψ z=1 ∨ ψ z=-1)
    (hCenter : RawCentered μ₁ μ₂ μW (modulateRaw ψ d)) :
    0 < min r rmod ∧ PresentedRectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
      (modulateRaw ψ d) (modulateRaw ψ d) ((min r rmod)/2) ((min r rmod)/2) := by
  have hBound : Assumptions.BumpFunctionBounded ψ 1 := by
    refine ⟨hψ,by norm_num,?_⟩
    intro z
    rcases hSign z with hz | hz <;> rw [hz] <;> norm_num
  have hSeg : ∀ u : ℝ,|u| ≤ min r rmod → ∃ P : ProbabilityMeasure ((Z₁ × Z₂) × W),
      ∃ Q : ProbabilityMeasure (Z₁ × Z₂),
      (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure =
        (Phat : Measure ((Z₁ × Z₂) × W)).toSignedMeasure + u • (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) ∧
      (Q : Measure (Z₁ × Z₂)).toSignedMeasure =
        (Qhat : Measure (Z₁ × Z₂)).toSignedMeasure + u • ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) ∧
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q
        (Definitions.affineDensity (p Phat) (modulateRaw ψ d).1 u)
        (Definitions.affineDensity (q Qhat) (modulateRaw ψ d).2 u) := by
    intro u hu
    have hru : |u| ≤ r := hu.trans (min_le_left _ _)
    obtain ⟨Pplus,Qplus,hPlus⟩ := hOriginal u hru
    obtain ⟨Pminus,Qminus,hMinus⟩ := hOriginal (-u) (by simpa only [abs_neg] using hru)
    obtain ⟨P,Q,hP,hQ,hPQ,hpP,hqQ,_hFiniteP,_hFiniteQ⟩ :=
      BumpPathComponents.full_modulated_endpoint_laws μ₁ μ₂ μW model p q Phat Qhat hp hq hrep d rmod
        hdg hdk hmod ψ 1 hBound hCenter u (by simpa using hu.trans (min_le_right _ _))
    exact ⟨P,Q,hP,hQ,admissible_sign_modulation_of_two_presentations μ₁ μ₂ μW M model
      (p Phat) (q Qhat) d ψ u hSign Pplus Pminus P Qplus Qminus Q hPlus hMinus hPQ hpP hqQ⟩
  exact ⟨lt_min hr hmod.1,presented_diagonal_rectangle_of_affine_segment μ₁ μ₂ μW M model
    Phat Qhat (p Phat) (q Qhat) (modulateRaw ψ d) (min r rmod) hSeg⟩


/-- [The standing law-level modulation path yields one positive radius valid for every admitted bounded centered multiplier.](goal) Use [the reference spaces](hyp:Z₁,Z₂,W), [the reference measures](hyp:μW,μ₁,μ₂), [the fixed anchor laws](hyp:Phat,Qhat), [the law-pair model](hyp:model), [the raw signed-density direction](hyp:d), [the actual represented path identity](hyp:hPath). -/
lemma modulation_at_radius_of_standing_path {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (d : RawDirection (Z₁ × Z₂) W)
    (hPath : Assumptions.Z1ModulationPath μ₁ μ₂ μW model Phat Qhat d.1 d.2) :
    ∃ rmod : ℝ,ModulationAtRadius μ₁ μ₂ μW model Phat Qhat d rmod := by
  obtain ⟨rmod,hr,h⟩ := hPath
  refine ⟨rmod,hr,?_⟩
  intro ψ hMeas hBound hCentered t ht
  exact h ψ hMeas hBound hCentered.1 hCentered.2 t ht


/-- [Scaling a raw direction by a factor of magnitude at most one preserves its law-level modulation radius and actual signed-law identities.](goal) Use [the reference spaces](hyp:Z₁,Z₂,W), [the reference measures](hyp:μW,μ₁,μ₂), [the fixed anchor laws](hyp:Phat,Qhat), [the law-pair model](hyp:model), [the raw signed-density direction](hyp:d), [the modulation radius](hyp:rmod), [the scaling constant](hyp:c), [the scaling-factor bound](hyp:hc), [the standing law modulation condition](hyp:hMod). -/
lemma modulation_radius_preserved_by_small_scaling {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (d : RawDirection (Z₁ × Z₂) W) (rmod c : ℝ) (hc : |c| ≤ 1)
    (hMod : ModulationAtRadius μ₁ μ₂ μW model Phat Qhat d rmod) :
    ModulationAtRadius μ₁ μ₂ μW model Phat Qhat (scaleRaw c d) rmod := by
  refine ⟨hMod.1,?_⟩
  intro ψ hMeas hBound hCentered t ht
  have hEq : modulateRaw (fun z => ψ z*c) d = modulateRaw ψ (scaleRaw c d) := by
    apply Prod.ext
    · funext o
      dsimp only [modulateRaw,scaleRaw]
      ring
    · funext z
      dsimp only [modulateRaw,scaleRaw]
      ring
  have hB : ∀ z,|ψ z*c| ≤ 1 := by
    intro z
    simpa only [abs_mul,one_mul] using mul_le_mul (hBound z) hc (abs_nonneg c) (by norm_num : (0 : ℝ) ≤ 1)
  have hC : RawCentered μ₁ μ₂ μW (modulateRaw (fun z => ψ z*c) d) := by
    rw [hEq]
    exact hCentered
  obtain ⟨P,Q,hP,hQ,hPQ⟩ := hMod.2 (fun z => ψ z*c) (hMeas.mul measurable_const) hB hC t ht
  rw [hEq] at hP hQ
  exact ⟨P,Q,hP,hQ,hPQ⟩

end Papers.GeneralFunctional.FixedKernelLowerRebased.PartitionGapScopeComponents.SignPresentation
namespace Papers.GeneralFunctional.FixedKernelLowerRebased.PartitionGapScopeComponents
open Filter
open scoped ENNReal NNReal Topology
open Case2GapComponents Case1FeasibilityComponents Case1GapComponents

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
local notation "χ" => Definitions.CsTargetFunctional m₁ γ




set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in

/-- [One positive cap gives the curvature-oriented quadratic target gap for every supplied paired partition satisfying the five specified balances, every nonnegative regression radius and every sign vector. The direction is the actual normalized source direction.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the nonzero diagonal target curvature](hyp:hpure). -/
lemma case2_gap_any_partition_without_invariance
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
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
    :
    let d := normalizedRawDirection μ₁ μ₂ μW normG normK e₀
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ m : ℕ, ∀ hm : 0 < m,
      ∀ B : Fin m × Bool → Set Z₁, ∀ hB : Definitions.IsPairedPartition B,
      (∀ f ∈ ({p Phat, d.1} : Set (((Z₁ × Z₂) × W) → ℝ)), ∀ j,
        (∫ o in {o | o.1.1 ∈ B j}, f o ∂(μ₁.prod μ₂).prod μW) =
          ((2 * m : ℕ) : ℝ)⁻¹ * ∫ o, f o ∂(μ₁.prod μ₂).prod μW) →
      (∀ f ∈ ({q Qhat, d.2} : Set ((Z₁ × Z₂) → ℝ)), ∀ j,
        (∫ z in {z | z.1 ∈ B j}, f z ∂μ₁.prod μ₂) =
          ((2 * m : ℕ) : ℝ)⁻¹ * ∫ z, f z ∂μ₁.prod μ₂) →
      (∀ j, (∫ z₁ in B j, sliceTargetFirst Φ (p Phat) (q Qhat) d z₁ ∂μ₁) =
        ((2 * m : ℕ) : ℝ)⁻¹ * ∫ z₁, sliceTargetFirst Φ (p Phat) (q Qhat) d z₁ ∂μ₁) →
      ∀ εγ : ℝ≥0, ∀ signs : Fin m → Bool,
        let ψ := Definitions.GeneralPairedBump m hm B hB signs
        let t := min ((εγ : ℝ) / (8 * (L₁ + L₂ + 1))) t₀
        let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat d d ψ t 0
        Real.sign I * (χ PQ.1 PQ.2 - χ Phat Qhat) ≥ |I| *t ^ 2 / 4 := by
  classical
  let d := normalizedRawDirection μ₁ μ₂ μW normG normK e₀
  let e := normalizedRawDirection μ₁ μ₂ μW normG normK e₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d
  have hI : I ≠ 0 := Case1RiskComponents.normalized_mixed_nonzero μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₀ hpure
  have hIpos : 0 < |I| := abs_pos.mpr hI
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hL₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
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
  obtain ⟨rmod,hModOriginal⟩ := Papers.GeneralFunctional.FixedKernelLowerRebased.PartitionGapScopeComponents.SignPresentation.modulation_at_radius_of_standing_path
    μ₁ μ₂ μW model Phat Qhat e₀ (h_modulation e₀ (by simp))
  let c := (max 1 (rawDirectionNorm μ₁ μ₂ μW normG normK e₀))⁻¹
  have hc : |c| ≤ 1 := by
    rw [abs_of_pos (normalization_factor μ₁ μ₂ μW normG normK e₀).1]
    exact (normalization_factor μ₁ μ₂ μW normG normK e₀).2
  have hMod : ModulationAtRadius μ₁ μ₂ μW model Phat Qhat d rmod :=
    Papers.GeneralFunctional.FixedKernelLowerRebased.PartitionGapScopeComponents.SignPresentation.modulation_radius_preserved_by_small_scaling
      μ₁ μ₂ μW model Phat Qhat e₀ rmod c hc hModOriginal
  have hOriginal : ∀ s : ℝ, |s| ≤ ct → ∃ P : ProbabilityMeasure ((Z₁ × Z₂) × W),
      ∃ Q : ProbabilityMeasure (Z₁ × Z₂),Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q
        (Definitions.affineDensity (p Phat) d.1 s) (Definitions.affineDensity (q Qhat) d.2 s) := by
    intro s hs
    obtain ⟨P,Q,_hP,_hQ,hA⟩ := hConstRect s 0 hs (by simpa using h_directions.1.le)
    have hpEq : Definitions.twoParameterDensity (p Phat) d.1 e.1 s 0 = Definitions.affineDensity (p Phat) d.1 s := by
      funext o
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    have hqEq : Definitions.twoParameterDensity (q Qhat) d.2 e.2 s 0 = Definitions.affineDensity (q Qhat) d.2 s := by
      funext z
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    change Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q
      (Definitions.twoParameterDensity (p Phat) d.1 e.1 s 0)
      (Definitions.twoParameterDensity (q Qhat) d.2 e.2 s 0) at hA
    rw [hpEq,hqEq] at hA
    exact ⟨P,Q,hA⟩
  have hRep : ∀ PQ ∈ model,RepresentsDensity ((μ₁.prod μ₂).prod μW) PQ.1 (p PQ.1) ∧
      RepresentsDensity (μ₁.prod μ₂) PQ.2 (q PQ.2) := by
    rintro PQ ⟨hp,hq,_hPair,_hCoupling⟩
    exact ⟨hp,hq⟩
  let ctSmall := (min ct rmod)/2
  have hctSmall : 0 < ctSmall := half_pos (lt_min h_directions.1 hMod.1)
  have hctLe : ctSmall ≤ ct := (half_le_self (lt_min h_directions.1 hMod.1).le).trans (min_le_left _ _)
  have hHSmall := MainRateComponents.target_hessian_shrink_ct μ₁ μ₂ μW M model (p Phat) (q Qhat)
    normG normK r ctSmall ct χ Lχ₂ Lχ₃ hctLe h_hessian
  let t₀ := min 1 (min (r/4) (min (ctSmall/4) (|I|/(2*(Lχ₃+1)))))
  have ht₀ : 0 < t₀ := lt_min (by norm_num) (lt_min (by linarith [h_neighborhood.1])
    (lt_min (by linarith [h_directions.1]) (div_pos hIpos (by positivity))))
  have hr4 : 4*t₀ ≤ r := by
    have hh : t₀ ≤ r/4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hct4 : 4*t₀ ≤ ctSmall := by
    have hh : t₀ ≤ ctSmall/4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hSmall : Lχ₃*t₀ ≤ |I|/2 := by
    have hh : t₀ ≤ |I|/(2*(Lχ₃+1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hh' := (le_div_iff₀ (by positivity : 0 < 2*(Lχ₃+1))).mp hh
    nlinarith
  have hDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK d e hd he hnD hnE
    r ct t₀ 0 0 ht₀ (by simpa using ht₀.le) (by simpa using ht₀.le) hr4 (hct4.trans hctLe) hConstRect
  rw [hp00,hq00] at hDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hDom
  obtain ⟨δ,hδ,hSeg⟩ := hDom.2.1.2
  have hDiag := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (p Phat) (q Qhat) (q Qhat) d r δ hδ hSeg
  have hCurvOriginal := target_second_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
    h_representation h_dominated Phat Qhat (p Phat) (q Qhat) d d hDom.1 hDom.2.1 hDom.2.1 hDiag
  have hvD := Case1RiskComponents.slice_first_integrable_of_dominated μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ h_dominated
    Phat Qhat (p Phat) (q Qhat) d d hDom.1 hDom.2.1 hDom.2.1 hDiag
  have hvE := Case1RiskComponents.slice_first_integrable_of_dominated μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ h_dominated
    Phat Qhat (p Phat) (q Qhat) d e hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2
  have hpInt := DensityPresentationComponents.represented_density_integrable ((μ₁.prod μ₂).prod μW) Phat (p Phat) h_anchor.2.1
  have hqInt := DensityPresentationComponents.represented_density_integrable (μ₁.prod μ₂) Qhat (q Qhat) h_anchor.2.2.1
  refine ⟨t₀,ht₀,?_⟩
  intro m hm B hB hTraining hTarget hSlice εγ signs
  let ψ := Definitions.GeneralPairedBump m hm B hB signs
  let u := modulateRaw ψ d
  let t := min ((εγ : ℝ)/(8*(L₁+L₂+1))) t₀
  have ht : 0 ≤ t := le_min (div_nonneg εγ.coe_nonneg (by positivity)) ht₀.le
  have htt : t ≤ t₀ := min_le_right _ _
  have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable hm B hB signs
  have hSign (z : Z₁) : ψ z=1 ∨ ψ z=-1 :=
    sq_eq_one_iff.mp (PairedBumpComponents.bump_square_one hm B hB signs z)
  have hbψ (z : Z₁) : |ψ z| ≤ 1 := by
    rcases hSign z with hz | hz <;> rw [hz] <;> norm_num
  have hu := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK d hd hnd ψ hmψ hbψ
  have hc : RawCentered μ₁ μ₂ μW u := partition_direction_centered μ₁ μ₂ μW d hm B hB signs
    hd.2.1 hd.2.2.2.1 (hTraining d.1 (by right; rfl)) (hTarget d.2 (by right; rfl))
  have hRectData := Papers.GeneralFunctional.FixedKernelLowerRebased.PartitionGapScopeComponents.SignPresentation.presented_sign_diagonal_rectangle
    μ₁ μ₂ μW M model p q Phat Qhat h_anchor.2.1 h_anchor.2.2.1 hRep d ct rmod h_directions.1
    ⟨hd.1,hd.2.1,hnD.1.trans_lt (by norm_num)⟩ ⟨hd.2.2.1,hd.2.2.2.1,hnD.2.trans_lt (by norm_num)⟩
    hOriginal hMod ψ hmψ hSign hc
  have hRect : PresentedRectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) u u ctSmall ctSmall := hRectData.2
  have hAt := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK u u hu.1 hu.1 hu.2.2 hu.2.2
    r ctSmall t₀ 0 0 ht₀ (by simpa using ht₀.le) (by simpa using ht₀.le) hr4 hct4 hRect
  rw [hp00,hq00] at hAt
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hAt
  obtain ⟨δu,hδu,hSegu⟩ := hAt.2.1.2
  have hDiagu := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (p Phat) (q Qhat) (q Qhat) u r δu hδu hSegu
  have hFirst : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u=0 := by
    rw [target_first_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u u hAt.1 hAt.2.1 hAt.2.1 hDiagu]
    exact paired_slice_first_integral_zero μ₁ Φ (p Phat) (q Qhat) d hm B hB signs hvD hSlice
  have hSecond : targetSecondRaw μ₁ μ₂ μW Phat Qhat χ u u=I := by
    rw [target_second_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u u hAt.1 hAt.2.1 hAt.2.1 hDiagu]
    change (∫ z, sliceTargetSecond Φ (p Phat) (q Qhat) (modulateRaw ψ d) (modulateRaw ψ d) z ∂μ₁)=I
    simp_rw [slice_second_modulation]
    have hsq (z : Z₁) : ψ z^2=1 := PairedBumpComponents.bump_square_one hm B hB signs z
    simp_rw [hsq,one_mul]
    exact hCurvOriginal.symm
  let f := fun s => χ (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) s)
    (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) s)
  let H := fun s => targetSecondRaw μ₁ μ₂ μW
    (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) s)
    (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) s) χ u u
  have hData := actual_axis_derivative_data μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK u u
    hu.1 hu.1 hu.2.2 hu.2.2 hu.2.1 hu.2.1 r ctSmall t₀ t ht₀ htt hr4 hct4 hRect χ Lχ₂ Lχ₃ hL₃.le h_targetC2 hHSmall
  have hz : deriv f 0=0 := by
    have hh := (hData 0 ⟨le_rfl,ht⟩).1.deriv
    simpa only [signedPathLaw_time_zero,hFirst] using hh
  have hLower := signed_quadratic_lower f (deriv f) H t I ht hI
    (fun s hs => (hData s hs).1.differentiableAt.hasDerivAt)
    (fun s hs => (hData s hs).2.1) hz
    (fun s hs => by
      have hh := (hData s hs).2.2
      rw [hSecond] at hh
      exact hh.trans ((mul_le_mul_of_nonneg_left (hs.2.trans htt) hL₃.le).trans hSmall))
  have hZero : f 0=χ Phat Qhat := by simp only [f,signedPathLaw_time_zero]
  rw [hZero] at hLower
  dsimp only
  simp only [rawAlternativeLaws,signedTwoParameterLaw,signedPathLaw_time_zero]
  change |I| *t^2/4 ≤ Real.sign I*(f t-χ Phat Qhat)
  exact hLower

end Papers.GeneralFunctional.FixedKernelLowerRebased.PartitionGapScopeComponents

set_option autoImplicit false

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.FixedKernelLowerRebased.PartitionGapScopeComponents.Case1
open Case1FeasibilityComponents Case1HellingerComponents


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
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


set_option linter.unusedVariables false in
set_option maxHeartbeats 1600000 in

/-- [The same original mixtures and testing-size regime satisfy the displayed squared Hellinger bound eventually. The result uses the specified balanced partition and feasible alternatives without an extra nuisance-invariance premise.](goal) Use [the nuisance-radius sequences](hyp:εγ,εα), [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the target moment map](hyp:m), [measurability of the conditional mean](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the complete balanced-partition certificate](hyp:hpartition), [the curvature-dependent balancing cap](hyp:hbalance), [the prescribed testing-size relation](hyp:hsize). -/
lemma case1_hellinger_without_invariance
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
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
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    (hsize : ∀ N, ∀ hN : 0 < N, m N = (Definitions.TestingParameters N hN ξ h_quantile).2.1)
    :
    let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∀ N : ℕ, 0 < N →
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
  dsimp only
  intro N hN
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
  have hpart : Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N) := hpartition N
  have hpB := (hpart.2.2.1 (p Phat) (by simp)).2
  have hqB := (hpart.2.2.2.1 (q Qhat) (by simp)).2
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
  have hAd (signs : Fin (m N) → Bool) := case1_scaled_laws_admissible μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK χ d₀ d₁ ct Lχ₃ a₀
    hLχ₃ ha₀ hbalance (fun ψ hm hb => (h_rectangle ψ hm hb).1) Φ (hm N) (B N) (hB N) (hpartition N) signs L₁ L₂ Lχ₂ hL₁ hL₂ hLχ₂ (εγ N) (εα N) hcaps.2.2.2
  have hPRep (signs : Fin (m N) → Bool) : RepresentsDensity ((μ₁.prod μ₂).prod μW) (alternatives signs).1
      (fun x => p Phat x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1.1*d x) := by
    have heq : (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2
      (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).1 =
      (fun x => p Phat x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1.1*d x) := by
      funext x
      simp only [Definitions.Case1Alternatives,Definitions.twoParameterDensity,modulateRaw,d]
      ring
    exact heq ▸ (hAd signs).2.1
  have hQRep (signs : Fin (m N) → Bool) : RepresentsDensity (μ₁.prod μ₂) (alternatives signs).2
      (fun x => q Qhat x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1*e x) := by
    have heq : (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2
      (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).2 =
      (fun x => q Qhat x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1*e x) := by
      funext x
      simp only [Definitions.Case1Alternatives,Definitions.twoParameterDensity,modulateRaw,e]
      ring
    exact heq ▸ (hAd signs).2.2.1
  have hsz := testing_size_bounds N hN ξ h_quantile
  rw [← hsize N hN] at hsz
  have hbound := Case1HellingerComponents.heterogeneous_paired_bound ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    Phat Qhat (fun signs => (alternatives signs).1) (fun signs => (alternatives signs).2)
    (p Phat) d (q Qhat) e (fun x => x.1.1) Prod.fst (B N) (hB N) N (hm N) hsz.2.1 hsz.1
    h_density.1 h_density.2.1 (measurable_fst.comp measurable_fst) measurable_fst hd he hpB hqB hdB heB hPRep hQRep
    b₀ h_density.2.2.1 (h_density.2.2.2.2.1.mono fun _ hx => hx.1) (h_density.2.2.2.2.2.mono fun _ hx => hx.1) hdN heN
  have hδ : 0 ≤ (2*ξ-1)^2/4 := by positivity
  have hfinal := hbound.trans (ENNReal.ofReal_le_ofReal hsz.2.2.2)
  apply (ENNReal.ofReal_le_ofReal_iff hδ).mp
  exact hfinal




end Papers.GeneralFunctional.FixedKernelLowerRebased.PartitionGapScopeComponents.Case1

-- SOURCE MODULE: AECase2RiskComponents

set_option autoImplicit true
open Papers.GeneralFunctional








open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.FixedKernelLowerRebased.AECase2RiskComponents



/-- [The actual auxiliary-invariant path belongs to the anchored fitted uncertainty class under the stated regression budget, using almost-everywhere invariance and the same candidate-marginal error norms.](goal) Use [the reference spaces](hyp:Z₁,Z₂,W), [the reference measures](hyp:μW,μ₁,μ₂), [the actual training and target laws](hyp:P,Q), [the statistical nuisance classes](hyp:γClass,αClass), [the fixed slice-class maps](hyp:Γγ,Γα), [the fixed raw slice-value maps](hyp:valueγ,valueα), [the direction-norm functionals](hyp:normG,normK), [the nuisance derivative and Hessian constants](hyp:L₁,L₂), [the nuisance-radius sequences](hyp:εγ,εα), [the raw slice class](hyp:M), [the training density presentation](hyp:p), [the target density presentation](hyp:q), [the relation between training and target laws](hyp:coupling), [the actual raw training density](hyp:pRaw), [the actual raw target density](hyp:qRaw), [the density-neighborhood radius](hyp:r), [the common path radius](hyp:ct), [the companion path time](hyp:b), [the path time](hyp:t), [the positive first-derivative constant](hyp:hL₁), [the positive second-derivative constant](hyp:hL₂), [the raw signed-density direction](hyp:d), [the fixed-version owner certificate](hyp:hOwner), [the admitted regular base](hyp:hBase), [the feasible regular path domain](hyp:hDom), [the nuisance derivative estimates](hyp:hBounds), [the nuisance Taylor estimate](hyp:hTaylor), [the training-law domination](hyp:hTrain), [the actual auxiliary invariance](hyp:hAlphaInv), [the regression perturbation budget](hyp:hBudget). -/
lemma alpha_invariant_fitted_membership_ae {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (pRaw : (Z₁ × Z₂) × W → ℝ) (qRaw : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (r ct L₁ L₂ b t : ℝ) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (d : RawDirection (Z₁ × Z₂) W)
    (hOwner : Assumptions.BkOwner1 μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) γClass αClass Γγ Γα valueγ valueα p q)
    (hBase : RegularBase μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q) r P Q pRaw qRaw)
    (hDom : Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q)
      normG normK r ct P Q pRaw qRaw d b t)
    (hBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P (p P) (q Q)
      normG normK r valueγ valueα L₁ L₂)
    (hTaylor : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P (p P) (q Q)
      normG normK r ct valueγ valueα L₂)
    (hTrain : (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t : Measure ((Z₁ × Z₂) × W)) ≤
      (2 : ℝ≥0∞) • (P : Measure ((Z₁ × Z₂) × W)))
    (hAlphaInv : rawAlpha valueα (Definitions.affineDensity pRaw d.1 t)
      (Definitions.affineDensity qRaw d.2 t) =ᵐ[μ₁.prod μ₂] rawAlpha valueα pRaw qRaw)
    (εγ εα : ℝ≥0)
    (hBudget : 2*(L₁*rawDirectionNorm μ₁ μ₂ μW normG normK d*|t|+
      L₂*t^2*(rawDirectionNorm μ₁ μ₂ μW normG normK d)^2) ≤ (εγ : ℝ)) :
    (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t,
      signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t) ∈
      fittedUncertaintyClass (feasibleModel μ₁ μ₂ μW M p q coupling)
        (fun U => Definitions.selectedGamma valueγ (p U))
        (fun U V => Definitions.selectedAlpha valueα (p U) (q V))
        (Definitions.selectedGamma valueγ (p P)) (Definitions.selectedAlpha valueα (p P) (q Q)) εγ εα := by
  have hAt := ParametricPathComponents.regular_segment_actual_base μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q
    (p P) pRaw (q Q) qRaw d r b t hDom.2.1 hDom.2.2.1
  have hErr := ParametricPathComponents.actual_nuisance_step_error μ₁ μ₂ μW M p q coupling P Q pRaw qRaw normG normK
    γClass αClass Γγ Γα valueγ valueα r ct L₁ L₂ b t hL₁ hL₂ d hOwner hBase hDom hBounds hTaylor
  apply ParametricPathComponents.fitted_member_of_transferred_step_errors μ₁ μ₂ μW M p q coupling P _ Q _ pRaw _ qRaw _
    γClass αClass Γγ Γα valueγ valueα hOwner hBase.1 hAt.1 hTrain
    (L₁*rawDirectionNorm μ₁ μ₂ μW normG normK d*|t|+L₂*t^2*(rawDirectionNorm μ₁ μ₂ μW normG normK d)^2)
    0 εγ εα hErr.1 _ hBudget
  · simpa only [mul_zero] using (NNReal.coe_nonneg εα)
  · have hMarg := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW P pRaw hBase.1.2.1
    have hAC : (trainingMarginal P : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂ := by
      rw [← hMarg.2.2]
      exact withDensity_absolutelyContinuous _ _
    have hZero : (fun z => rawAlpha valueα (Definitions.affineDensity pRaw d.1 t)
        (Definitions.affineDensity qRaw d.2 t) z - rawAlpha valueα pRaw qRaw z) =ᵐ[(trainingMarginal P : Measure _)]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [hAlphaInv.filter_mono hAC.ae_le] with z hz
      rw [hz, sub_self]
    rw [eLpNorm_congr_ae hZero]
    simp


end Papers.GeneralFunctional.FixedKernelLowerRebased.AECase2RiskComponents

namespace Papers.GeneralFunctional.FixedKernelLowerRebased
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
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in



/-- [The original non-affine Case2 fitted-class risk has the squared-regression-error plus inverse-square-root sample lower bound under the stated source curvature and radius regime.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the nonzero diagonal target curvature](hyp:hpure). -/
lemma Case2AsymptoticSeparationAE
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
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
  have hCurvOriginal := target_second_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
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
  obtain ⟨Cp,hCp,hParam⟩ := ParametricRateComponents.parametric_rootn_convex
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
    have hFit := Papers.GeneralFunctional.FixedKernelLowerRebased.AECase2RiskComponents.alpha_invariant_fitted_membership_ae μ₁ μ₂ μW M p q coupling Phat Qhat (p Phat) (q Qhat) normG normK
      γClass αClass Γγ Γα valueγ valueα r ct L₁ L₂ (2*t₀) t hL₁.le hL₂.le u h_owner hAt.1 hStep
      h_nuisanceBounds h_remainder hTrain hAlphaInv (εγ N) (εα N) hBudget
    obtain ⟨δu,hδu,hSegu⟩ := hAt.2.1.2
    have hDiagu := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (p Phat) (q Qhat) (q Qhat) u r δu hδu hSegu
    have hFirst : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u=0 := by
      rw [target_first_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
        h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u u hAt.1 hAt.2.1 hAt.2.1 hDiagu]
      have hh := hPart.2.2.2.2 d (by left; rfl)
      exact paired_slice_first_integral_zero μ₁ Φ (p Phat) (q Qhat) d hm B hB signs hh.1 hh.2
    have hSecond : targetSecondRaw μ₁ μ₂ μW Phat Qhat χ u u=I := by
      rw [target_second_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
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

end Papers.GeneralFunctional.FixedKernelLowerRebased



-- SOURCE MODULE: CertifiedCase2AlternativesDraft

set_option autoImplicit true
open Papers.GeneralFunctional





open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.FixedKernelLowerRebased.CertifiedCase2AlternativesDraft
open Case2GapComponents Case1FeasibilityComponents Case1GapComponents


/-- [The certified alternative retains the exact legacy curvature, capped time and raw density tuple together with the same actual laws, admissibility, density representations and signed quadratic gap.](goal) Use [the reference spaces](hyp:Z₁,Z₂,W), [the reference measures](hyp:μW,μ₁,μ₂), [the actual training and target laws](hyp:P,Q), [the nuisance derivative and Hessian constants](hyp:L₁,L₂), [the raw slice class](hyp:M), [the law-pair model](hyp:model), [the training density presentation](hyp:p), [the target density presentation](hyp:q), [the target functional](hyp:χ), [the raw signed-density direction](hyp:d), [the first-coordinate multiplier](hyp:ψ), [the regression radius sequence](hyp:εγ), [the common alternative amplitude cap](hyp:t₀). -/
structure CertifiedCase2Alternative {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (ψ : Z₁ → ℝ)
    (εγ : ℝ≥0) (L₁ L₂ t₀ : ℝ) where
  value : ℝ × ℝ × (((Z₁ × Z₂) × W) → ℝ) × ((Z₁ × Z₂) → ℝ)
  laws : ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)
  value_eq : value = Definitions.Case2Alternatives μ₁ μ₂ μW P Q χ p q d ψ εγ L₁ L₂ t₀
  laws_eq : laws = rawAlternativeLaws μ₁ μ₂ μW P Q d d ψ
    (min ((εγ : ℝ)/(8*(L₁+L₂+1))) t₀) 0
  admissible : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model laws.1 laws.2
    value.2.2.1 value.2.2.2
  training_represents : RepresentsDensity ((μ₁.prod μ₂).prod μW) laws.1 value.2.2.1
  target_represents : RepresentsDensity (μ₁.prod μ₂) laws.2 value.2.2.2
  gap : Real.sign value.1 * (χ laws.1 laws.2 - χ P Q) ≥ |value.1| * value.2.1^2 / 4


/-- [The factory fixes the actual normalized source direction, nonzero diagonal curvature and one positive cap before partitions, radii and signs, then builds the original alternatives for every supplied partition satisfying the five balances.](goal) Use [the reference spaces](hyp:Z₁,Z₂,W), [the reference measures](hyp:μW,μ₁,μ₂), [the actual training and target laws](hyp:P,Q), [the direction-norm functionals](hyp:normG,normK), [the nuisance derivative and Hessian constants](hyp:L₁,L₂,Lχ₃), [the raw slice class](hyp:M), [the law-pair model](hyp:model), [the training density presentation](hyp:p), [the target density presentation](hyp:q), [the auxiliary-invariant source direction](hyp:e₀), [the target functional](hyp:χ), [the slice target integrand](hyp:Φ), [the density-neighborhood radius](hyp:r), [the common path radius](hyp:ct), [the anchor density lower bound](hyp:b₀). -/
structure CertifiedCase2SourceFactory {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (e₀ : RawDirection (Z₁ × Z₂) W)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
    (r ct L₁ L₂ Lχ₃ b₀ : ℝ) where
  direction : RawDirection (Z₁ × Z₂) W
  direction_eq : direction = normalizedRawDirection μ₁ μ₂ μW normG normK e₀
  anchorTraining : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p
  anchorTarget : RepresentsDensity (μ₁.prod μ₂) Q q
  curvature_ne : targetSecondRaw μ₁ μ₂ μW P Q χ direction direction ≠ 0
  modulationRadius : ℝ
  modulation_valid : ModulationAtRadius μ₁ μ₂ μW model P Q direction modulationRadius
  cap : ℝ
  cap_eq :
    let I := targetSecondRaw μ₁ μ₂ μW P Q χ direction direction
    let ctSmall := (min ct modulationRadius)/2
    cap = min (min 1 (min (r/4) (min (ctSmall/4) (|I|/(2*(Lχ₃+1)))))) (b₀/4)
  cap_pos : 0 < cap
  cap_one : cap ≤ 1
  cap_density : cap ≤ b₀/4
  cap_neighborhood : 4*cap ≤ r
  cap_modulus : 4*cap ≤ (min ct modulationRadius)/2
  cap_curvature : Lχ₃*cap ≤ |targetSecondRaw μ₁ μ₂ μW P Q χ direction direction|/2
  build : ∀ m : ℕ, ∀ hm : 0 < m,
    ∀ B : Fin m × Bool → Set Z₁, ∀ hB : Definitions.IsPairedPartition B,
    (∀ f ∈ ({p, direction.1} : Set (((Z₁ × Z₂) × W) → ℝ)), ∀ j,
      (∫ o in {o | o.1.1 ∈ B j}, f o ∂(μ₁.prod μ₂).prod μW) =
        ((2*m : ℕ) : ℝ)⁻¹ * ∫ o, f o ∂(μ₁.prod μ₂).prod μW) →
    (∀ f ∈ ({q, direction.2} : Set ((Z₁ × Z₂) → ℝ)), ∀ j,
      (∫ z in {z | z.1 ∈ B j}, f z ∂μ₁.prod μ₂) =
        ((2*m : ℕ) : ℝ)⁻¹ * ∫ z, f z ∂μ₁.prod μ₂) →
    (∀ j, (∫ z₁ in B j, sliceTargetFirst Φ p q direction z₁ ∂μ₁) =
      ((2*m : ℕ) : ℝ)⁻¹ * ∫ z₁, sliceTargetFirst Φ p q direction z₁ ∂μ₁) →
    ∀ εγ : ℝ≥0, ∀ signs : Fin m → Bool,
      CertifiedCase2Alternative μ₁ μ₂ μW M model P Q p q χ direction
        (Definitions.GeneralPairedBump m hm B hB signs) εγ L₁ L₂ cap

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
local notation "χ" => Definitions.CsTargetFunctional m₁ γ




omit [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW] in
set_option maxHeartbeats 12000000 in

/-- [The substantive source inputs produce a factory of the exact normalized Case2 alternatives, deriving represented laws, admissibility and the signed gap internally for every five-balance partition.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the nonzero diagonal target curvature](hyp:hpure). -/
theorem source_case2_factory_nonempty
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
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

    : Nonempty (CertifiedCase2SourceFactory μ₁ μ₂ μW M model Phat Qhat
      (p Phat) (q Qhat) normG normK e₀ χ Φ r ct L₁ L₂ Lχ₃ b₀) := by
  have _source_h_nuisanceC2 := h_nuisanceC2
  have _source_h_nuisanceBounds := h_nuisanceBounds
  have _source_h_remainder := h_remainder
  have _source_h_change := h_change
  have _source_h_nontrivial := h_nontrivial
  have _source_h_convex := h_convex
  have _source_h_slice := h_slice
  have _source_h_riesz := h_riesz
  have _source_h_integrable := h_integrable
  have _source_h_mixed := h_mixed
  have _source_h_parametric := h_parametric
  have _source_h_owner := h_owner
  have _source_h_quantile := h_quantile
  have _source_h_floorConstant := h_floorConstant

  classical
  let d := normalizedRawDirection μ₁ μ₂ μW normG normK e₀
  let e := normalizedRawDirection μ₁ μ₂ μW normG normK e₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d
  have hI : I ≠ 0 := Case1RiskComponents.normalized_mixed_nonzero μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₀ hpure
  have hIpos : 0 < |I| := abs_pos.mpr hI
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hL₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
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
  obtain ⟨rmod,hModOriginal⟩ := Papers.GeneralFunctional.FixedKernelLowerRebased.PartitionGapScopeComponents.SignPresentation.modulation_at_radius_of_standing_path
    μ₁ μ₂ μW model Phat Qhat e₀ (h_modulation e₀ (by simp))
  let c := (max 1 (rawDirectionNorm μ₁ μ₂ μW normG normK e₀))⁻¹
  have hc : |c| ≤ 1 := by
    rw [abs_of_pos (normalization_factor μ₁ μ₂ μW normG normK e₀).1]
    exact (normalization_factor μ₁ μ₂ μW normG normK e₀).2
  have hMod : ModulationAtRadius μ₁ μ₂ μW model Phat Qhat d rmod :=
    Papers.GeneralFunctional.FixedKernelLowerRebased.PartitionGapScopeComponents.SignPresentation.modulation_radius_preserved_by_small_scaling
      μ₁ μ₂ μW model Phat Qhat e₀ rmod c hc hModOriginal
  have hOriginal : ∀ s : ℝ, |s| ≤ ct → ∃ P : ProbabilityMeasure ((Z₁ × Z₂) × W),
      ∃ Q : ProbabilityMeasure (Z₁ × Z₂),Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q
        (Definitions.affineDensity (p Phat) d.1 s) (Definitions.affineDensity (q Qhat) d.2 s) := by
    intro s hs
    obtain ⟨P,Q,_hP,_hQ,hA⟩ := hConstRect s 0 hs (by simpa using h_directions.1.le)
    have hpEq : Definitions.twoParameterDensity (p Phat) d.1 e.1 s 0 = Definitions.affineDensity (p Phat) d.1 s := by
      funext o
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    have hqEq : Definitions.twoParameterDensity (q Qhat) d.2 e.2 s 0 = Definitions.affineDensity (q Qhat) d.2 s := by
      funext z
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    change Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q
      (Definitions.twoParameterDensity (p Phat) d.1 e.1 s 0)
      (Definitions.twoParameterDensity (q Qhat) d.2 e.2 s 0) at hA
    rw [hpEq,hqEq] at hA
    exact ⟨P,Q,hA⟩
  have hRep : ∀ PQ ∈ model,RepresentsDensity ((μ₁.prod μ₂).prod μW) PQ.1 (p PQ.1) ∧
      RepresentsDensity (μ₁.prod μ₂) PQ.2 (q PQ.2) := by
    rintro PQ ⟨hp,hq,_hPair,_hCoupling⟩
    exact ⟨hp,hq⟩
  let ctSmall := (min ct rmod)/2
  have hctSmall : 0 < ctSmall := half_pos (lt_min h_directions.1 hMod.1)
  have hctLe : ctSmall ≤ ct := (half_le_self (lt_min h_directions.1 hMod.1).le).trans (min_le_left _ _)
  have hHSmall := MainRateComponents.target_hessian_shrink_ct μ₁ μ₂ μW M model (p Phat) (q Qhat)
    normG normK r ctSmall ct χ Lχ₂ Lχ₃ hctLe h_hessian
  let a₀ := min 1 (min (r/4) (min (ctSmall/4) (|I|/(2*(Lχ₃+1)))))
  let t₀ := min a₀ (b₀/4)
  have ha₀ : 0 < a₀ := lt_min (by norm_num) (lt_min (by linarith [h_neighborhood.1])
    (lt_min (by linarith [h_directions.1]) (div_pos hIpos (by positivity))))
  have ht₀ : 0 < t₀ := lt_min ha₀ (by linarith [h_density.2.2.1])
  have hta : t₀ ≤ a₀ := min_le_left _ _
  have ht1 : t₀ ≤ 1 := hta.trans (min_le_left _ _)
  have htb : t₀ ≤ b₀/4 := min_le_right _ _
  have hr4 : 4*t₀ ≤ r := by
    have hh : t₀ ≤ r/4 := hta.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hct4 : 4*t₀ ≤ ctSmall := by
    have hh : t₀ ≤ ctSmall/4 := hta.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hSmall : Lχ₃*t₀ ≤ |I|/2 := by
    have hh : t₀ ≤ |I|/(2*(Lχ₃+1)) := hta.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hh' := (le_div_iff₀ (by positivity : 0 < 2*(Lχ₃+1))).mp hh
    nlinarith
  have hDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK d e hd he hnD hnE
    r ct t₀ 0 0 ht₀ (by simpa using ht₀.le) (by simpa using ht₀.le) hr4 (hct4.trans hctLe) hConstRect
  rw [hp00,hq00] at hDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hDom
  obtain ⟨δ,hδ,hSeg⟩ := hDom.2.1.2
  have hDiag := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (p Phat) (q Qhat) (q Qhat) d r δ hδ hSeg
  have hCurvOriginal := target_second_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
    h_representation h_dominated Phat Qhat (p Phat) (q Qhat) d d hDom.1 hDom.2.1 hDom.2.1 hDiag
  have hvD := Case1RiskComponents.slice_first_integrable_of_dominated μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ h_dominated
    Phat Qhat (p Phat) (q Qhat) d d hDom.1 hDom.2.1 hDom.2.1 hDiag
  have hvE := Case1RiskComponents.slice_first_integrable_of_dominated μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ h_dominated
    Phat Qhat (p Phat) (q Qhat) d e hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2
  have hpInt := DensityPresentationComponents.represented_density_integrable ((μ₁.prod μ₂).prod μW) Phat (p Phat) h_anchor.2.1
  have hqInt := DensityPresentationComponents.represented_density_integrable (μ₁.prod μ₂) Qhat (q Qhat) h_anchor.2.2.1
  refine ⟨{
    direction := d
    direction_eq := rfl
    anchorTraining := h_anchor.2.1
    anchorTarget := h_anchor.2.2.1
    curvature_ne := hI
    modulationRadius := rmod
    modulation_valid := hMod
    cap := t₀
    cap_eq := rfl
    cap_pos := ht₀
    cap_one := ht1
    cap_density := htb
    cap_neighborhood := hr4
    cap_modulus := hct4
    cap_curvature := hSmall
    build := ?_
  }⟩
  intro m hm B hB hTraining hTarget hSlice εγ signs
  apply Classical.choice
  change Nonempty (CertifiedCase2Alternative μ₁ μ₂ μW M model Phat Qhat
    (p Phat) (q Qhat) χ d (Definitions.GeneralPairedBump m hm B hB signs) εγ L₁ L₂ t₀)
  let ψ := Definitions.GeneralPairedBump m hm B hB signs
  let u := modulateRaw ψ d
  let t := min ((εγ : ℝ)/(8*(L₁+L₂+1))) t₀
  have ht : 0 ≤ t := le_min (div_nonneg εγ.coe_nonneg (by positivity)) ht₀.le
  have htt : t ≤ t₀ := min_le_right _ _
  have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable hm B hB signs
  have hSign (z : Z₁) : ψ z=1 ∨ ψ z=-1 :=
    sq_eq_one_iff.mp (PairedBumpComponents.bump_square_one hm B hB signs z)
  have hbψ (z : Z₁) : |ψ z| ≤ 1 := by
    rcases hSign z with hz | hz <;> rw [hz] <;> norm_num
  have hu := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK d hd hnd ψ hmψ hbψ
  have hc : RawCentered μ₁ μ₂ μW u := partition_direction_centered μ₁ μ₂ μW d hm B hB signs
    hd.2.1 hd.2.2.2.1 (hTraining d.1 (by right; rfl)) (hTarget d.2 (by right; rfl))
  have hRectData := Papers.GeneralFunctional.FixedKernelLowerRebased.PartitionGapScopeComponents.SignPresentation.presented_sign_diagonal_rectangle
    μ₁ μ₂ μW M model p q Phat Qhat h_anchor.2.1 h_anchor.2.2.1 hRep d ct rmod h_directions.1
    ⟨hd.1,hd.2.1,hnD.1.trans_lt (by norm_num)⟩ ⟨hd.2.2.1,hd.2.2.2.1,hnD.2.trans_lt (by norm_num)⟩
    hOriginal hMod ψ hmψ hSign hc
  have hRect : PresentedRectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) u u ctSmall ctSmall := hRectData.2
  have hAt := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK u u hu.1 hu.1 hu.2.2 hu.2.2
    r ctSmall t₀ 0 0 ht₀ (by simpa using ht₀.le) (by simpa using ht₀.le) hr4 hct4 hRect
  rw [hp00,hq00] at hAt
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hAt
  obtain ⟨δu,hδu,hSegu⟩ := hAt.2.1.2
  have hDiagu := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (p Phat) (q Qhat) (q Qhat) u r δu hδu hSegu
  have hFirst : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u=0 := by
    rw [target_first_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u u hAt.1 hAt.2.1 hAt.2.1 hDiagu]
    exact paired_slice_first_integral_zero μ₁ Φ (p Phat) (q Qhat) d hm B hB signs hvD hSlice
  have hSecond : targetSecondRaw μ₁ μ₂ μW Phat Qhat χ u u=I := by
    rw [target_second_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u u hAt.1 hAt.2.1 hAt.2.1 hDiagu]
    change (∫ z, sliceTargetSecond Φ (p Phat) (q Qhat) (modulateRaw ψ d) (modulateRaw ψ d) z ∂μ₁)=I
    simp_rw [slice_second_modulation]
    have hsq (z : Z₁) : ψ z^2=1 := PairedBumpComponents.bump_square_one hm B hB signs z
    simp_rw [hsq,one_mul]
    exact hCurvOriginal.symm
  let f := fun s => χ (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) s)
    (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) s)
  let H := fun s => targetSecondRaw μ₁ μ₂ μW
    (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) s)
    (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) s) χ u u
  have hData := actual_axis_derivative_data μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK u u
    hu.1 hu.1 hu.2.2 hu.2.2 hu.2.1 hu.2.1 r ctSmall t₀ t ht₀ htt hr4 hct4 hRect χ Lχ₂ Lχ₃ hL₃.le h_targetC2 hHSmall
  have hz : deriv f 0=0 := by
    have hh := (hData 0 ⟨le_rfl,ht⟩).1.deriv
    simpa only [signedPathLaw_time_zero,hFirst] using hh
  have hLower := signed_quadratic_lower f (deriv f) H t I ht hI
    (fun s hs => (hData s hs).1.differentiableAt.hasDerivAt)
    (fun s hs => (hData s hs).2.1) hz
    (fun s hs => by
      have hh := (hData s hs).2.2
      rw [hSecond] at hh
      exact hh.trans ((mul_le_mul_of_nonneg_left (hs.2.trans htt) hL₃.le).trans hSmall))
  have hZero : f 0=χ Phat Qhat := by simp only [f,signedPathLaw_time_zero]
  rw [hZero] at hLower
  have hGap :
      Real.sign I *
        (χ (rawAlternativeLaws μ₁ μ₂ μW Phat Qhat d d ψ t 0).1
          (rawAlternativeLaws μ₁ μ₂ μW Phat Qhat d d ψ t 0).2 - χ Phat Qhat)
      ≥ |I| *t^2/4 := by
    simp only [rawAlternativeLaws,signedTwoParameterLaw,signedPathLaw_time_zero]
    change |I| *t^2/4 ≤ Real.sign I*(f t-χ Phat Qhat)
    exact hLower
  have htRect : |t| ≤ ctSmall := by
    rw [abs_of_nonneg ht]
    linarith [htt, hct4, ht₀]
  have hAd := Case1FeasibilityComponents.rawAlternativeLaws_admissible
    μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) d d ψ ctSmall hRect t 0
    htRect (by simpa only [abs_zero] using hctSmall.le)
  have hAdAffine :
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
        (rawAlternativeLaws μ₁ μ₂ μW Phat Qhat d d ψ t 0).1
        (rawAlternativeLaws μ₁ μ₂ μW Phat Qhat d d ψ t 0).2
        (Definitions.affineDensity (p Phat) (modulateRaw ψ d).1 t)
        (Definitions.affineDensity (q Qhat) (modulateRaw ψ d).2 t) := by
    have hpZero : Definitions.twoParameterDensity (p Phat) (modulateRaw ψ d).1
        (modulateRaw ψ d).1 t 0 = Definitions.affineDensity (p Phat) (modulateRaw ψ d).1 t := by
      funext o
      change (p Phat) o + t * (modulateRaw ψ d).1 o + 0 * (modulateRaw ψ d).1 o =
        (p Phat) o + t * (modulateRaw ψ d).1 o
      ring
    have hqZero : Definitions.twoParameterDensity (q Qhat) (modulateRaw ψ d).2
        (modulateRaw ψ d).2 t 0 = Definitions.affineDensity (q Qhat) (modulateRaw ψ d).2 t := by
      funext z
      change (q Qhat) z + t * (modulateRaw ψ d).2 z + 0 * (modulateRaw ψ d).2 z =
        (q Qhat) z + t * (modulateRaw ψ d).2 z
      ring
    rw [hpZero,hqZero] at hAd
    exact hAd
  exact ⟨{
    value := Definitions.Case2Alternatives μ₁ μ₂ μW Phat Qhat χ
      (p Phat) (q Qhat) d ψ εγ L₁ L₂ t₀
    laws := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat d d ψ t 0
    value_eq := rfl
    laws_eq := rfl
    admissible := hAdAffine
    training_represents := hAdAffine.2.1
    target_represents := hAdAffine.2.2.1
    gap := hGap
  }⟩



/-- [The same source data select a certified factory of the original Case2 alternatives. Alpha invariance and fitted membership are separate source qualifications.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the nonzero diagonal target curvature](hyp:hpure). -/
noncomputable def sourceCase2AlternativesFactory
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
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

    : CertifiedCase2SourceFactory μ₁ μ₂ μW M model Phat Qhat
      (p Phat) (q Qhat) normG normK e₀ χ Φ r ct L₁ L₂ Lχ₃ b₀ := by
  classical
  exact Classical.choice (source_case2_factory_nonempty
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
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
    (h_representation := h_representation)
    (h_dominated := h_dominated)
    (h_directions := h_directions)
    (h_rectangle := h_rectangle)
    (h_mixed := h_mixed)
    (h_parametric := h_parametric)
    (h_owner := h_owner)
    (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant)
    (h_modulation := h_modulation)
    (hpure := hpure)
  )

end Papers.GeneralFunctional.FixedKernelLowerRebased.CertifiedCase2AlternativesDraft


-- SOURCE MODULE: Case2SourceInvariantBindingDraft

set_option autoImplicit true
open Papers.GeneralFunctional





open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.FixedKernelLowerRebased.Case2SourceInvariantBindingDraft
open Papers.GeneralFunctional.CertifiedCase2AlternativesDraft
open Case1FeasibilityComponents Case1GapComponents Case2GapComponents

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
local notation "χ" => Definitions.CsTargetFunctional m₁ γ




set_option maxHeartbeats 12000000 in


/-- [The same actual source invariant direction qualifies the unchanged alternative factory and supplies normalized bumped auxiliary invariance and fitted-class membership for every supplied five-balance packet, including zero radii.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the nonzero diagonal target curvature](hyp:hpure). -/
noncomputable def sourceCase2AlternativesFactoryWithInvariant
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂)
      (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct)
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

    :
    let original :=
      Papers.GeneralFunctional.FixedKernelLowerRebased.CertifiedCase2AlternativesDraft.sourceCase2AlternativesFactory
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
        (h_riesz := h_riesz)
        (h_integrable := h_integrable)
        (h_representation := h_representation)
        (h_dominated := h_dominated)
        (h_directions := h_directions)
        (h_rectangle := h_rectangle)
        (h_mixed := h_mixed)
        (h_parametric := h_parametric)
        (h_owner := h_owner)
        (h_quantile := h_quantile)
        (h_floorConstant := h_floorConstant)
        (h_modulation := h_modulation)
        (hpure := hpure)
    {F : Papers.GeneralFunctional.FixedKernelLowerRebased.CertifiedCase2AlternativesDraft.CertifiedCase2SourceFactory μ₁ μ₂ μW M model Phat Qhat
      (p Phat) (q Qhat) normG normK e₀ χ Φ r ct L₁ L₂ Lχ₃ b₀ //
      F = original ∧
      AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂)
        (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct ∧
      (∀ m : ℕ, ∀ hm : 0 < m, ∀ B : Fin m × Bool → Set Z₁,
        ∀ hB : Definitions.IsPairedPartition B, ∀ εγ : ℝ≥0, ∀ signs : Fin m → Bool,
          let ψ := Definitions.GeneralPairedBump m hm B hB signs
          let t := min ((εγ : ℝ)/(8*(L₁+L₂+1))) F.cap
          rawAlpha valueα
            (Definitions.affineDensity (p Phat) (modulateRaw ψ F.direction).1 t)
            (Definitions.affineDensity (q Qhat) (modulateRaw ψ F.direction).2 t)
            =ᵐ[μ₁.prod μ₂] rawAlpha valueα (p Phat) (q Qhat)) ∧
      ∀ m : ℕ, ∀ hm : 0 < m, ∀ B : Fin m × Bool → Set Z₁,
        ∀ hB : Definitions.IsPairedPartition B,
        ∀ hTraining : (∀ f ∈ ({p Phat, F.direction.1} : Set (((Z₁ × Z₂) × W) → ℝ)), ∀ j,
          (∫ o in {o | o.1.1 ∈ B j}, f o ∂(μ₁.prod μ₂).prod μW) =
            ((2*m : ℕ) : ℝ)⁻¹ * ∫ o, f o ∂(μ₁.prod μ₂).prod μW),
        ∀ hTarget : (∀ f ∈ ({q Qhat, F.direction.2} : Set ((Z₁ × Z₂) → ℝ)), ∀ j,
          (∫ z in {z | z.1 ∈ B j}, f z ∂μ₁.prod μ₂) =
            ((2*m : ℕ) : ℝ)⁻¹ * ∫ z, f z ∂μ₁.prod μ₂),
        ∀ hSlice : (∀ j, (∫ z₁ in B j, sliceTargetFirst Φ (p Phat) (q Qhat) F.direction z₁ ∂μ₁) =
          ((2*m : ℕ) : ℝ)⁻¹ * ∫ z₁, sliceTargetFirst Φ (p Phat) (q Qhat) F.direction z₁ ∂μ₁),
        ∀ εγ εα : ℝ≥0, ∀ signs : Fin m → Bool,
          (F.build m hm B hB hTraining hTarget hSlice εγ signs).laws ∈
            fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) εγ εα} := by
  classical
  let F := Papers.GeneralFunctional.FixedKernelLowerRebased.CertifiedCase2AlternativesDraft.sourceCase2AlternativesFactory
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
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
    (h_representation := h_representation)
    (h_dominated := h_dominated)
    (h_directions := h_directions)
    (h_rectangle := h_rectangle)
    (h_mixed := h_mixed)
    (h_parametric := h_parametric)
    (h_owner := h_owner)
    (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant)
    (h_modulation := h_modulation)
    (hpure := hpure)
  have hAlphaAll : ∀ m : ℕ, ∀ hm : 0 < m, ∀ B : Fin m × Bool → Set Z₁,
      ∀ hB : Definitions.IsPairedPartition B, ∀ εγ : ℝ≥0, ∀ signs : Fin m → Bool,
        let ψ := Definitions.GeneralPairedBump m hm B hB signs
        let t := min ((εγ : ℝ)/(8*(L₁+L₂+1))) F.cap
        rawAlpha valueα
          (Definitions.affineDensity (p Phat) (modulateRaw ψ F.direction).1 t)
          (Definitions.affineDensity (q Qhat) (modulateRaw ψ F.direction).2 t)
          =ᵐ[μ₁.prod μ₂] rawAlpha valueα (p Phat) (q Qhat) := by
    intro m hm B hB εγ signs
    let ψ := Definitions.GeneralPairedBump m hm B hB signs
    let t := min ((εγ : ℝ)/(8*(L₁+L₂+1))) F.cap
    have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
    have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
    have ht : 0 ≤ t := le_min (div_nonneg εγ.coe_nonneg (by positivity)) F.cap_pos.le
    have hCapCt : F.cap ≤ ct := by
      have hCap := F.cap_modulus
      have hMin : min ct F.modulationRadius ≤ ct := min_le_left _ _
      linarith [F.cap_pos]
    have htct : |t| ≤ ct := by
      rw [abs_of_nonneg ht]
      exact (min_le_right _ _).trans hCapCt
    have hbψ : ∀ z, |ψ z| ≤ 1 := by
      intro z
      have hh : ψ z^2=1 := PairedBumpComponents.bump_square_one hm B hB signs z
      nlinarith [sq_abs (ψ z), abs_nonneg (ψ z)]
    change rawAlpha valueα
        (Definitions.affineDensity (p Phat) (modulateRaw ψ F.direction).1 t)
        (Definitions.affineDensity (q Qhat) (modulateRaw ψ F.direction).2 t)
        =ᵐ[μ₁.prod μ₂] rawAlpha valueα (p Phat) (q Qhat)
    rw [F.direction_eq]
    exact AEInvariantComponents.normalized_alpha_invariant_ae
      μ₁ μ₂ μW normG normK (p Phat) (q Qhat) valueα e₀ ψ
      (AEInvariantComponents.paired_bump_range_finite hm B hB signs)
      t ct hbψ htct (fun s hs => (h_invariant s hs).2)
  refine ⟨F, rfl, h_invariant, hAlphaAll, ?_⟩
  intro m hm B hB hTraining hTarget hSlice εγ εα signs
  let d := normalizedRawDirection μ₁ μ₂ μW normG normK e₀
  let e := normalizedRawDirection μ₁ μ₂ μW normG normK e₁
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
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
  let rmod := F.modulationRadius
  have hMod : ModulationAtRadius μ₁ μ₂ μW model Phat Qhat d rmod := by
    simpa only [F.direction_eq] using F.modulation_valid
  have hOriginal : ∀ s : ℝ, |s| ≤ ct → ∃ P : ProbabilityMeasure ((Z₁ × Z₂) × W),
      ∃ Q : ProbabilityMeasure (Z₁ × Z₂),Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q
        (Definitions.affineDensity (p Phat) d.1 s) (Definitions.affineDensity (q Qhat) d.2 s) := by
    intro s hs
    obtain ⟨P,Q,_hP,_hQ,hA⟩ := hConstRect s 0 hs (by simpa using h_directions.1.le)
    have hpEq : Definitions.twoParameterDensity (p Phat) d.1 e.1 s 0 = Definitions.affineDensity (p Phat) d.1 s := by
      funext o
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    have hqEq : Definitions.twoParameterDensity (q Qhat) d.2 e.2 s 0 = Definitions.affineDensity (q Qhat) d.2 s := by
      funext z
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    change Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q
      (Definitions.twoParameterDensity (p Phat) d.1 e.1 s 0)
      (Definitions.twoParameterDensity (q Qhat) d.2 e.2 s 0) at hA
    rw [hpEq,hqEq] at hA
    exact ⟨P,Q,hA⟩
  have hRep : ∀ PQ ∈ model,RepresentsDensity ((μ₁.prod μ₂).prod μW) PQ.1 (p PQ.1) ∧
      RepresentsDensity (μ₁.prod μ₂) PQ.2 (q PQ.2) := by
    rintro PQ ⟨hp,hq,_hPair,_hCoupling⟩
    exact ⟨hp,hq⟩
  let ctSmall := (min ct rmod)/2
  have hctSmall : 0 < ctSmall := half_pos (lt_min h_directions.1 hMod.1)
  have hctLe : ctSmall ≤ ct :=
    (half_le_self (lt_min h_directions.1 hMod.1).le).trans (min_le_left _ _)
  have hTaylorSmall := MainRateComponents.nuisance_taylor_shrink_ct
    μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r ctSmall ct
    Phat valueγ valueα L₂ hctLe h_remainder
  let t₀ := F.cap
  have ht₀ : 0 < t₀ := F.cap_pos
  have ht1 : t₀ ≤ 1 := F.cap_one
  have htb : t₀ ≤ b₀/4 := F.cap_density
  have hr4 : 4*t₀ ≤ r := F.cap_neighborhood
  have hct4 : 4*t₀ ≤ ctSmall := F.cap_modulus
  let ψ := Definitions.GeneralPairedBump m hm B hB signs
  let u := modulateRaw ψ d
  let t := min ((εγ : ℝ)/(8*(L₁+L₂+1))) t₀
  have ht : 0 ≤ t := le_min (div_nonneg εγ.coe_nonneg (by positivity)) ht₀.le
  have htt : t ≤ t₀ := min_le_right _ _
  have htct : |t| ≤ ct := by
    rw [abs_of_nonneg ht]
    linarith [hct4, hctLe, ht₀]
  have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable hm B hB signs
  have hSign (z : Z₁) : ψ z=1 ∨ ψ z=-1 :=
    sq_eq_one_iff.mp (PairedBumpComponents.bump_square_one hm B hB signs z)
  have hbψ (z : Z₁) : |ψ z| ≤ 1 := by
    rcases hSign z with hz | hz <;> rw [hz] <;> norm_num
  have hu := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK
    h_normModG h_normModK d hd hnd ψ hmψ hbψ
  have hTrainingD : ∀ f ∈ ({p Phat, d.1} : Set (((Z₁ × Z₂) × W) → ℝ)), ∀ j,
      (∫ o in {o | o.1.1 ∈ B j}, f o ∂(μ₁.prod μ₂).prod μW) =
        ((2*m : ℕ) : ℝ)⁻¹ * ∫ o, f o ∂(μ₁.prod μ₂).prod μW := by
    simpa only [F.direction_eq] using hTraining
  have hTargetD : ∀ f ∈ ({q Qhat, d.2} : Set ((Z₁ × Z₂) → ℝ)), ∀ j,
      (∫ z in {z | z.1 ∈ B j}, f z ∂μ₁.prod μ₂) =
        ((2*m : ℕ) : ℝ)⁻¹ * ∫ z, f z ∂μ₁.prod μ₂ := by
    simpa only [F.direction_eq] using hTarget
  have hc : RawCentered μ₁ μ₂ μW u := partition_direction_centered μ₁ μ₂ μW d hm B hB signs
    hd.2.1 hd.2.2.2.1 (hTrainingD d.1 (by right; rfl)) (hTargetD d.2 (by right; rfl))
  have hRectData := Papers.GeneralFunctional.FixedKernelLowerRebased.PartitionGapScopeComponents.SignPresentation.presented_sign_diagonal_rectangle
    μ₁ μ₂ μW M model p q Phat Qhat h_anchor.2.1 h_anchor.2.2.1 hRep d ct rmod h_directions.1
    ⟨hd.1, hd.2.1, hnD.1.trans_lt (by norm_num)⟩
    ⟨hd.2.2.1, hd.2.2.2.1, hnD.2.trans_lt (by norm_num)⟩
    hOriginal hMod ψ hmψ hSign hc
  have hRect : PresentedRectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
      u u ctSmall ctSmall := hRectData.2
  have hAt := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
    normG normK u u hu.1 hu.1 hu.2.2 hu.2.2 r ctSmall t₀ 0 0 ht₀
    (by simpa using ht₀.le) (by simpa using ht₀.le) hr4 hct4 hRect
  rw [hp00,hq00] at hAt
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hAt
  obtain ⟨_hBase, R, S, _hR, _hS, _hEndBase, hStep, _hOtherStep⟩ :=
    two_coordinate_domains μ₁ μ₂ μW normG normK M model Phat Qhat (p Phat) (q Qhat)
      u u hu.1 hu.1 hu.2.2 hu.2.2 hu.2.1 hu.2.1 r ctSmall t₀ t 0 ht₀ ht
      (by norm_num) htt ht₀.le hr4 hct4 hRect
  have hCand := ParametricPathComponents.regular_segment_actual_base μ₁ μ₂ μW M model Phat Qhat
    (p Phat) (p Phat) (q Qhat) (q Qhat) u r (2*t₀) t hStep.2.1 hStep.2.2.1
  have hPD : densityDistance ((μ₁.prod μ₂).prod μW)
      (Definitions.affineDensity (p Phat) u.1 t) (p Phat) ≤ ENNReal.ofReal t := by
    have hh := two_parameter_distance ((μ₁.prod μ₂).prod μW) (p Phat)
      u.1 u.1 hu.1.1 hu.1.1 hu.2.2.1 hu.2.2.1 t 0
    have heq : Definitions.twoParameterDensity (p Phat) u.1 u.1 t 0 =
        Definitions.affineDensity (p Phat) u.1 t := by
      funext x
      simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    rw [heq] at hh
    simpa only [abs_zero,add_zero,abs_of_nonneg ht] using hh
  have hTrain := measure_le_twice ((μ₁.prod μ₂).prod μW) Phat
    (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) t)
    (p Phat) (Definitions.affineDensity (p Phat) u.1 t) h_density.1 hCand.1.2.1
    b₀ h_density.2.2.1 (h_density.2.2.2.2.1.mono fun _ hx => hx.1)
    (hPD.trans (ENNReal.ofReal_le_ofReal (by linarith [h_density.2.2.1])))
  have hAlphaInv := hAlphaAll m hm B hB εγ signs
  rw [F.direction_eq] at hAlphaInv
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
  have hCη : 0 < 8*(L₁+L₂+1) := by positivity
  have hCal : t*(8*(L₁+L₂+1)) ≤ (εγ : ℝ) :=
    (le_div_iff₀ hCη).mp (min_le_left _ _)
  have hBudget : 2*(L₁*n*|t|+L₂*t^2*n^2) ≤ (εγ : ℝ) := by
    rw [abs_of_nonneg ht]
    have h₁ := mul_le_mul_of_nonneg_left hnt hL₁.le
    have h₂ := mul_le_mul_of_nonneg_left hnt₂ hL₂.le
    nlinarith
  have hFit := Papers.GeneralFunctional.FixedKernelLowerRebased.AECase2RiskComponents.alpha_invariant_fitted_membership_ae
    μ₁ μ₂ μW M p q coupling Phat Qhat (p Phat) (q Qhat) normG normK
    γClass αClass Γγ Γα valueγ valueα r ctSmall L₁ L₂ (2*t₀) t hL₁.le hL₂.le u
    h_owner hAt.1 hStep h_nuisanceBounds hTaylorSmall hTrain hAlphaInv εγ εα hBudget
  rw [(F.build m hm B hB hTraining hTarget hSlice εγ signs).laws_eq, F.direction_eq]
  simpa only [rawAlternativeLaws,signedTwoParameterLaw,signedPathLaw_time_zero] using hFit

end Papers.GeneralFunctional.FixedKernelLowerRebased.Case2SourceInvariantBindingDraft


-- SOURCE MODULE: AECase1FeasibilityComponents

set_option autoImplicit true
open Papers.GeneralFunctional








open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.FixedKernelLowerRebased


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
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


open Case1FeasibilityComponents

set_option maxHeartbeats 1000000 in
set_option linter.unusedVariables false in





/-- [The original Case1 alternatives eventually belong to the anchored fitted class uniformly over signs, with both training and target density distances at most half the prescribed radius.](goal) Use [the nuisance-radius sequences](hyp:εγ,εα), [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the vanishing nuisance radii](hyp:hvanish), [the nuisance-radius ordering condition](hyp:horder), [the target moment map](hyp:m), [measurability of the conditional mean](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the complete balanced-partition certificate](hyp:hpartition), [the curvature-dependent balancing cap](hyp:hbalance). -/
lemma Case1BumpPerturbationsFeasibleAE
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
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
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)))
    (horder : Assumptions.Case1RadiusOrder εγ εα)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N))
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
          (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2 ψ ab.1 ab.2).1
          (p Phat) ≤ ENNReal.ofReal (r / 2) ∧
        densityDistance (μ₁.prod μ₂)
          (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2 ψ ab.1 ab.2).2
          (q Qhat) ≤ ENNReal.ofReal (r / 2) := by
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
  have hRect := case1_selected_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK χ d₀ d₁ ct Lχ₃ a₀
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
    (p Phat) (q Qhat) u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2 hu₀.2.1 hu₁.2.1 r ct a₀ a b ha₀ ha hb haa hbb hr4 hct4 hRect.2
  have hs : |a| ≤ ct := by rw [abs_of_nonneg ha]; linarith
  have ht : |b| ≤ ct := by rw [abs_of_nonneg hb]; linarith
  let pM := Definitions.affineDensity (p Phat) u₀.1 a
  let qM := Definitions.affineDensity (q Qhat) u₀.2 a
  let pF := Definitions.twoParameterDensity (p Phat) u₀.1 u₁.1 a b
  let qF := Definitions.twoParameterDensity (q Qhat) u₀.2 u₁.2 a b
  have hFinalAd : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model PQ.1 PQ.2 pF qF :=
    rawAlternativeLaws_admissible μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) dd.1 dd.2 ψ ct hRect.2 a b hs ht
  have hOwnA := actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
    Phat Qhat (p Phat) (q Qhat) h_anchor
  have hOwnM := actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner R S pM qM hBaseM.1
  have hOwnF := actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner PQ.1 PQ.2 pF qF hFinalAd
  let gA := rawGamma valueγ (p Phat) (q Qhat)
  let gM := rawGamma valueγ pM qM
  let gF := rawGamma valueγ pF qF
  let aA := rawAlpha valueα (p Phat) (q Qhat)
  let aM := rawAlpha valueα pM qM
  let aF := rawAlpha valueα pF qF
  have hgA : Measurable gA := hOwnA.1
  have haA : Measurable aA := hOwnA.2.1
  have hRepMarg := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW Phat (p Phat) h_anchor.2.1
  have hACa : (trainingMarginal Phat : Measure _) ≪ μ₁.prod μ₂ := by
    rw [← hRepMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hgM : AEStronglyMeasurable gM (trainingMarginal Phat : Measure _) := (hOwnM.2.2.1).mono_ac hACa
  have haM : AEStronglyMeasurable aM (trainingMarginal Phat : Measure _) := (hOwnM.2.2.2.1).mono_ac hACa
  have hgF : AEStronglyMeasurable gF (trainingMarginal Phat : Measure _) := (hOwnF.2.2.1).mono_ac hACa
  have haF : AEStronglyMeasurable aF (trainingMarginal Phat : Measure _) := (hOwnF.2.2.2.1).mono_ac hACa
  let Dg₀ := l2First (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) u₀
  let Da₀ := l2First (μ₁.prod μ₂) (rawAlpha valueα) (p Phat) (q Qhat) u₀
  let Dg₁ := l2First (μ₁.prod μ₂) (rawGamma valueγ) pM qM u₁
  let Da₁ := l2First (μ₁.prod μ₂) (rawAlpha valueα) pM qM u₁
  have hDg₀ : AEStronglyMeasurable Dg₀ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) u₀)).aestronglyMeasurable
  have hDa₀ : AEStronglyMeasurable Da₀ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawAlpha valueα) (p Phat) (q Qhat) u₀)).aestronglyMeasurable
  have hDg₁ : AEStronglyMeasurable Dg₁ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) pM qM u₁)).aestronglyMeasurable
  have hDa₁ : AEStronglyMeasurable Da₁ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawAlpha valueα) pM qM u₁)).aestronglyMeasurable
  have hBound₀ := (h_nuisanceBounds Phat Qhat (p Phat) (q Qhat) hBaseA).1 u₀ hDom₀.1
  have hBound₁ := (h_nuisanceBounds R S pM qM hBaseM).1 u₁ hDom₁.1
  have hRem₀ := h_remainder Phat Qhat (p Phat) (q Qhat) hBaseA u₀ (2*a₀) a hDom₀
  have hRem₁ := h_remainder R S pM qM hBaseM u₁ (2*a₀) b hDom₁
  have hpF : Definitions.affineDensity pM u₁.1 b = pF := by funext x; rfl
  have hqF : Definitions.affineDensity qM u₁.2 b = qF := by funext x; rfl
  rw [hpF,hqF] at hRem₁
  have hStep₀ := paired_unit_step_error (trainingMarginal Phat) gA gM aA aM Dg₀ Da₀
    hgA.aestronglyMeasurable hgM haA.aestronglyMeasurable haM hDg₀ hDa₀
    a L₁ L₂ (rawDirectionNorm μ₁ μ₂ μW normG normK u₀) hL₁.le hL₂.le ⟨ENNReal.toReal_nonneg,hu₀.2.1⟩ hBound₀ hRem₀
  have hStep₁ := paired_unit_step_error (trainingMarginal Phat) gM gF aM aF Dg₁ Da₁
    hgM hgF haM haF hDg₁ hDa₁
    b L₁ L₂ (rawDirectionNorm μ₁ μ₂ μW normG normK u₁) hL₁.le hL₂.le ⟨ENNReal.toReal_nonneg,hu₁.2.1⟩ hBound₁ hRem₁
  have hgInv : gM =ᵐ[μ₁.prod μ₂] gA :=
    AEInvariantComponents.normalized_gamma_invariant_ae μ₁ μ₂ μW normG normK
      (p Phat) (q Qhat) valueγ d₀ ψ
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
    have hTwo := two_step_error (trainingMarginal Phat : Measure _) aA aM aF haA.aestronglyMeasurable haM haF
      (L₁*a+L₂*a^2) (L₁*b+L₂*b^2) hC0 hC1 h0 h1
    apply hTwo.trans
    apply ENNReal.ofReal_le_ofReal
    dsimp only [Ca]
    nlinarith [mul_nonneg hL₂.le (mul_nonneg ha hb)]
  have hDP := two_parameter_distance ((μ₁.prod μ₂).prod μW) (p Phat) u₀.1 u₁.1 hu₀.1.1 hu₁.1.1 hu₀.2.2.1 hu₁.2.2.1 a b
  have hDQ := two_parameter_distance (μ₁.prod μ₂) (q Qhat) u₀.2 u₁.2 hu₀.1.2.2.1 hu₁.1.2.2.1 hu₀.2.2.2 hu₁.2.2.2 a b
  have hDPr : densityDistance ((μ₁.prod μ₂).prod μW) pF (p Phat) ≤ ENNReal.ofReal (r/2) := by
    apply hDP.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.1]
  have hDQr : densityDistance (μ₁.prod μ₂) qF (q Qhat) ≤ ENNReal.ofReal (r/2) := by
    apply hDQ.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.1]
  have hb₀ : 0 < b₀ := h_density.2.2.1
  have hDPb : densityDistance ((μ₁.prod μ₂).prod μW) pF (p Phat) ≤ ENNReal.ofReal b₀ := by
    apply hDP.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.2.1]
  have hJoint := measure_le_twice ((μ₁.prod μ₂).prod μW) Phat PQ.1 (p Phat) pF h_density.1 hFinalAd.2.1 b₀ hb₀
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
  have hClass := fitted_membership_of_raw_errors μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
    PQ.1 PQ.2 pF qF hFinalAd gA aA hgA haA (εγ N) (εα N) hAC hGe hAe
  exact ⟨hClass,hDPr,hDQr⟩

end Papers.GeneralFunctional.FixedKernelLowerRebased


-- SOURCE MODULE: AECase1GapComponents

set_option autoImplicit true
open Papers.GeneralFunctional








open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.FixedKernelLowerRebased.AECase1GapComponents

/-- [Almost-everywhere raw-path regression invariance transfers to the actual law-indexed regression class under the same owner and presentation certificates.](goal) Use [the reference spaces](hyp:Z₁,Z₂,W), [the reference measures](hyp:μW,μ₁,μ₂), [the actual training and target laws](hyp:P,Q), [the statistical nuisance classes](hyp:γClass,αClass), [the fixed slice-class maps](hyp:Γγ,Γα), [the fixed raw slice-value maps](hyp:valueγ,valueα), [the raw slice class](hyp:M), [the training density presentation](hyp:p), [the target density presentation](hyp:q), [the relation between training and target laws](hyp:coupling), [the fixed-version owner certificate](hyp:hOwner), [the actual raw training density](hyp:pRaw), [the actual raw target density](hyp:qRaw), [the literal training-density direction](hyp:g), [the admissible literal density presentation](hyp:hRaw), [the actual fixed-time invariance](hyp:hInv). -/
lemma actual_invariant_gamma_ae_of_raw_ae {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hOwner : Assumptions.BkOwner1 μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling)
      γClass αClass Γγ Γα valueγ valueα p q)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (pRaw : (Z₁ × Z₂) × W → ℝ) (qRaw : Z₁ × Z₂ → ℝ) (g : Z₁ × Z₂ → ℝ)
    (hRaw : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q pRaw qRaw)
    (hInv : Definitions.selectedGamma valueγ pRaw =ᵐ[μ₁.prod μ₂] g) :
    Definitions.selectedGamma valueγ (p P) =ᵐ[(trainingMarginal P : Measure (Z₁ × Z₂))] g := by
  have hVersions := Case1FeasibilityComponents.actual_nuisance_versions μ₁ μ₂ μW M p q coupling
    γClass αClass Γγ Γα valueγ valueα hOwner P Q pRaw qRaw hRaw
  have hRef : Definitions.selectedGamma valueγ (p P) =ᵐ[μ₁.prod μ₂] g :=
    hVersions.2.2.2.2.1.symm.trans hInv
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW P pRaw hRaw.2.1
  have hAC : (trainingMarginal P : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂ := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  exact hRef.filter_mono hAC.ae_le

end Papers.GeneralFunctional.FixedKernelLowerRebased.AECase1GapComponents

namespace Papers.GeneralFunctional.FixedKernelLowerRebased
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

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ



set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in




/-- [The original oriented two-step alternatives have target separation at least the mixed curvature times both prescribed amplitudes divided by four, eventually and uniformly over signs.](goal) Use [the nuisance-radius sequences](hyp:εγ,εα), [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the vanishing nuisance radii](hyp:hvanish), [the nuisance-radius ordering condition](hyp:horder), [the target moment map](hyp:m), [measurability of the conditional mean](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the complete balanced-partition certificate](hyp:hpartition), [the curvature-dependent balancing cap](hyp:hbalance). -/
lemma Case1FunctionalValueGapAE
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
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
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)))
    (horder : Assumptions.Case1RadiusOrder εγ εα)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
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
  have hConstRect := oriented_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK χ d₀ d₁ (fun _ => 1) ct
    (h_rectangle (fun _ => 1) measurable_const (fun _ => by norm_num)).1
    (by simpa only [modulateRaw_one] using And.intro hcd₀ hcd₁) hI
  simp only [modulateRaw_one] at hConstRect
  have hConstDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK dd.1 dd.2 hdd.1 hdd.2.1 hn₀ hn₁
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hConstRect
  have hp00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity (p Phat) d.1 e.1 0 0=p Phat := by
    funext x; simp [Definitions.twoParameterDensity]
  have hq00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity (q Qhat) d.2 e.2 0 0=q Qhat := by
    funext x; simp [Definitions.twoParameterDensity]
  rw [hp00,hq00] at hConstDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hConstDom
  have hMixedOriginal := target_second_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
    h_representation h_dominated Phat Qhat (p Phat) (q Qhat) dd.1 dd.2 hConstDom.1 hConstDom.2.1 hConstDom.2.2.1 hConstDom.2.2.2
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
  have hRect := (case1_selected_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK χ d₀ d₁ ct Lχ₃ a₀
    hLχ₃ ha₀ hbalance (fun ψ hm hb => (h_rectangle ψ hm hb).1) Φ (hm N) (B N) (hB N) (hpartition N) signs).2
  have hDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hRect
  rw [hp00,hq00] at hDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hDom
  have hSwap := presented_rectangle_swap μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) u₀ u₁ ct hRect
  have hSwapDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK u₁ u₀ hu₁.1 hu₀.1 hu₁.2.2 hu₀.2.2
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hSwap
  rw [hp00,hq00] at hSwapDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hSwapDom
  have hPart : Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N) := hpartition N
  have hv₀ := hPart.2.2.2.2 dd.1 (by simp)
  have hv₁ := hPart.2.2.2.2 dd.2 (by simp)
  have hFirst₀ : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u₀=0 := by
    rw [target_first_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u₁ u₀ hSwapDom.1 hSwapDom.2.1 hSwapDom.2.2.1 hSwapDom.2.2.2]
    exact paired_slice_first_integral_zero μ₁ Φ (p Phat) (q Qhat) dd.1 (hm N) (B N) (hB N) signs hv₀.1 hv₀.2
  have hFirst₁ : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u₁=0 := by
    rw [target_first_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u₀ u₁ hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2]
    exact paired_slice_first_integral_zero μ₁ Φ (p Phat) (q Qhat) dd.2 (hm N) (B N) (hB N) signs hv₁.1 hv₁.2
  have hMixed : targetSecondRaw μ₁ μ₂ μW Phat Qhat χ u₀ u₁=I := by
    rw [target_second_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u₀ u₁ hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2]
    change (∫ z, sliceTargetSecond Φ (p Phat) (q Qhat) (modulateRaw ψ dd.1) (modulateRaw ψ dd.2) z ∂μ₁)=I
    simp_rw [slice_second_modulation]
    have hsq (z : Z₁) : ψ z^2=1 := PairedBumpComponents.bump_square_one (hm N) (B N) (hB N) signs z
    simp_rw [hsq,one_mul]
    exact hMixedOriginal.symm
  let G := ((μ₁.prod μ₂).prod μW).withDensityᵥ u₀.1
  let H := (μ₁.prod μ₂).withDensityᵥ u₀.2
  have hct₀ : 0 ≤ ct := by linarith
  have hAdAxis (t : ℝ) (ht : |t| ≤ a₀) : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
      (signedPathLaw Phat G t) (signedPathLaw Qhat H t)
      (Definitions.affineDensity (p Phat) u₀.1 t) (Definitions.affineDensity (q Qhat) u₀.2 t) := by
    have htct : |t| ≤ ct := ht.trans (by linarith)
    have hh := rectangle_actual_admissible μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) u₀ u₁ ct ct t 0 hRect htct (by simpa using hct₀)
    have hp : Definitions.twoParameterDensity (p Phat) u₀.1 u₁.1 t 0=Definitions.affineDensity (p Phat) u₀.1 t := by funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    have hq : Definitions.twoParameterDensity (q Qhat) u₀.2 u₁.2 t 0=Definitions.affineDensity (q Qhat) u₀.2 t := by funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    rw [hp,hq] at hh
    simpa only [signedTwoParameterLaw,signedPathLaw_time_zero] using hh
  have hPathQ (t : ℝ) (ht : |t| ≤ a₀) : ∃ S : ProbabilityMeasure (Z₁ × Z₂),
      (S : Measure _).toSignedMeasure=(Qhat : Measure _).toSignedMeasure+t • H := by
    obtain ⟨R,S,_hR,hS,_hAd⟩ := hRect t 0 (ht.trans (by linarith)) (by simpa using hct₀)
    exact ⟨S,by simpa only [zero_smul,add_zero] using hS⟩
  have hγAnchor : γ Phat ∈ domain := (h_riesz (Phat,Qhat) h_anchor.1).2.1
  have hExtAxis (t : ℝ) (ht : |t| ≤ a₀) : (γ (signedPathLaw Phat G t) ∈ domain) ∧
      ∃ L : StrongDual ℝ (PopulationL2 (signedPathLaw Phat G t)), ∀ h ∈ domain,
        ∃ hh : MemLp h 2 (trainingMarginal (signedPathLaw Phat G t) : Measure _),
          L (hh.toLp h)=∫ z, m₁ z h ∂(signedPathLaw Qhat H t : Measure _) := by
    obtain ⟨_hDomain,hγt,_hLinear,_hMeas,_hPos,_hScore,_hAlpha,_hMem,L,_hRiesz,hExt⟩ :=
      h_riesz (signedPathLaw Phat G t,signedPathLaw Qhat H t) (hAdAxis t ht).1
    exact ⟨hγt,L,hExt⟩
  have hInvAxis (t : ℝ) (ht : |t| ≤ a₀) : γ (signedPathLaw Phat G t) =ᵐ[(trainingMarginal (signedPathLaw Phat G t) : Measure _)] γ Phat := by
    apply Papers.GeneralFunctional.FixedKernelLowerRebased.AECase1GapComponents.actual_invariant_gamma_ae_of_raw_ae μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
      (signedPathLaw Phat G t) (signedPathLaw Qhat H t)
      (Definitions.affineDensity (p Phat) u₀.1 t) (Definitions.affineDensity (q Qhat) u₀.2 t) (γ Phat) (hAdAxis t ht)
    exact AEInvariantComponents.normalized_gamma_invariant_ae μ₁ μ₂ μW normG normK
      (p Phat) (q Qhat) valueγ d₀ ψ
      (AEInvariantComponents.paired_bump_range_finite (hm N) (B N) (hB N) signs)
      t ct hbψ (ht.trans (by linarith)) (fun v hv => (h_invariant v hv).1)
  have hMinus : Integrable (fun z => m₁ z (γ Phat)) (signedPathLaw Qhat H (-a₀) : Measure _) :=
    ((h_integrable (signedPathLaw Phat G (-a₀),signedPathLaw Qhat H (-a₀)) (hAdAxis (-a₀) (by rw [abs_neg,abs_of_pos ha₀])).1).1 _ hγAnchor).1
  have hPlus : Integrable (fun z => m₁ z (γ Phat)) (signedPathLaw Qhat H a₀ : Measure _) :=
    ((h_integrable (signedPathLaw Phat G a₀,signedPathLaw Qhat H a₀) (hAdAxis a₀ (by rw [abs_of_pos ha₀])).1).1 _ hγAnchor).1
  have hDerivAxis : HasDerivAt (fun t => χ (signedPathLaw Phat G t) (signedPathLaw Qhat H t)) 0 0 := by
    have hh := (h_targetC2 Phat Qhat (p Phat) (q Qhat) hDom.1).1 u₀ hDom.2.1
    simpa only [hFirst₀] using hh
  have hAxis := target_constant_of_invariant_gamma Phat Qhat G H m₁ γ domain a₀ ha₀ hγAnchor hPathQ hExtAxis hInvAxis hMinus hPlus hDerivAxis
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
  have hPartial (s t : ℝ) (hs : s ∈ Set.Icc 0 a) (ht : t ∈ Set.Icc 0 b) := actual_target_partial_derivatives μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
    normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2 r ct a₀ s t ha₀
    (by rw [abs_of_nonneg hs.1]; exact hs.2.trans haa) (by rw [abs_of_nonneg ht.1]; exact ht.2.trans hbb) hr4 hct4 hRect χ h_targetC2
  have hCurv (s : ℝ) (hs : s ∈ Set.Icc 0 a) (t : ℝ) (ht : t ∈ Set.Icc 0 b) : I-2*Lχ₃*a₀ ≤ J s t := by
    have hh := actual_hessian_variation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2
      hu₀.2.1 hu₁.2.1 r ct a₀ s t ha₀ hs.1 ht.1 (hs.2.trans haa) (ht.2.trans hbb) hr4 hct4 hRect χ Lχ₂ Lχ₃ hLχ₃.le h_hessian
    rw [hMixed] at hh
    have hLow := (abs_le.mp hh).1
    change -(Lχ₃*(s+t)) ≤ J s t-I at hLow
    nlinarith [mul_nonneg hLχ₃.le (show 0 ≤ 2*a₀-(s+t) by linarith [hs.2,ht.2])]
  have hF00 : F 0 0=χ Phat Qhat := by simp only [F,signedTwoParameterLaw,signedPathLaw_time_zero]
  have hFaxis : F a 0=F 0 0 := by
    rw [hF00]
    simpa only [F,signedTwoParameterLaw,signedPathLaw_time_zero] using hAxis a (by rw [abs_of_nonneg ha]; exact haa)
  have hError := actual_axis_quadratic_error μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2
    hu₁.2.1 r ct a₀ b ha₀ hb hbb hr4 hct4 hRect χ Lχ₂ Lχ₃ hLχ₂.le h_targetC2 h_hessian hFirst₁
  have hErrLower : -(Lχ₂*b^2) ≤ F 0 b-F 0 0 := by
    simpa only [F,signedTwoParameterLaw,signedPathLaw_time_zero] using (abs_le.mp hError).1
  have hSmall := case1_separation_scale_bounds (εγ N) (εα N) L₁ L₂ Lχ₂ Lχ₃ I a₀ hL₁ hL₂ hLχ₂ hLχ₃.le hI ha₀ hbalance
  have hSep := separation_of_rectangle F (fun s t => deriv (F s) t) J a b I Lχ₂ Lχ₃ a₀ ha hb hI.le
    (fun s hs t ht => (hPartial s t hs ht).1.differentiableAt.hasDerivAt)
    (fun t ht s hs => (hPartial s t hs ht).2) hCurv hFaxis hErrLower hSmall.2.2.1 hSmall.2.2.2
  rw [hF00] at hSep
  exact hSep

end Papers.GeneralFunctional.FixedKernelLowerRebased



-- SOURCE MODULE: AECase1HellingerComponents

set_option autoImplicit true
open Papers.GeneralFunctional








open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.FixedKernelLowerRebased
open Case1FeasibilityComponents Case1HellingerComponents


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
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


set_option linter.unusedVariables false in
set_option maxHeartbeats 1600000 in



/-- [The original sign-mixture experiment satisfies the displayed squared Hellinger bound at all sufficiently large positive sample counts under its stated radius and testing-size regime.](goal) Use [the nuisance-radius sequences](hyp:εγ,εα), [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the vanishing nuisance radii](hyp:hvanish), [the nuisance-radius ordering condition](hyp:horder), [the target moment map](hyp:m), [measurability of the conditional mean](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the complete balanced-partition certificate](hyp:hpartition), [the curvature-dependent balancing cap](hyp:hbalance), [the prescribed testing-size relation](hyp:hsize). -/
lemma Case1HellingerBoundEventualAE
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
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
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)))
    (horder : Assumptions.Case1RadiusOrder εγ εα)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N))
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
  have hpart : Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N) := hpartition N
  have hpB := (hpart.2.2.1 (p Phat) (by simp)).2
  have hqB := (hpart.2.2.2.1 (q Qhat) (by simp)).2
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
  have hAd (signs : Fin (m N) → Bool) := case1_scaled_laws_admissible μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK χ d₀ d₁ ct Lχ₃ a₀
    hLχ₃ ha₀ hbalance (fun ψ hm hb => (h_rectangle ψ hm hb).1) Φ (hm N) (B N) (hB N) (hpartition N) signs L₁ L₂ Lχ₂ hL₁ hL₂ hLχ₂ (εγ N) (εα N) hcaps.2.2.2
  have hPRep (signs : Fin (m N) → Bool) : RepresentsDensity ((μ₁.prod μ₂).prod μW) (alternatives signs).1
      (fun x => p Phat x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1.1*d x) := by
    have heq : (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2
      (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).1 =
      (fun x => p Phat x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1.1*d x) := by
      funext x
      simp only [Definitions.Case1Alternatives,Definitions.twoParameterDensity,modulateRaw,d]
      ring
    exact heq ▸ (hAd signs).2.1
  have hQRep (signs : Fin (m N) → Bool) : RepresentsDensity (μ₁.prod μ₂) (alternatives signs).2
      (fun x => q Qhat x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1*e x) := by
    have heq : (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2
      (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).2 =
      (fun x => q Qhat x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1*e x) := by
      funext x
      simp only [Definitions.Case1Alternatives,Definitions.twoParameterDensity,modulateRaw,e]
      ring
    exact heq ▸ (hAd signs).2.2.1
  have hsz := testing_size_bounds N hN ξ h_quantile
  rw [← hsize N hN] at hsz
  have hbound := Case1HellingerComponents.heterogeneous_paired_bound ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    Phat Qhat (fun signs => (alternatives signs).1) (fun signs => (alternatives signs).2)
    (p Phat) d (q Qhat) e (fun x => x.1.1) Prod.fst (B N) (hB N) N (hm N) hsz.2.1 hsz.1
    h_density.1 h_density.2.1 (measurable_fst.comp measurable_fst) measurable_fst hd he hpB hqB hdB heB hPRep hQRep
    b₀ h_density.2.2.1 (h_density.2.2.2.2.1.mono fun _ hx => hx.1) (h_density.2.2.2.2.2.mono fun _ hx => hx.1) hdN heN
  have hδ : 0 ≤ (2*ξ-1)^2/4 := by positivity
  have hfinal := hbound.trans (ENNReal.ofReal_le_ofReal hsz.2.2.2)
  apply (ENNReal.ofReal_le_ofReal_iff hδ).mp
  exact hfinal





set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in

-- keep: Currently unused saved-checkpoint/API compatibility endpoint Case1HellingerBoundAE in FixedKernelLowerSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [The original sign-mixture experiment satisfies the displayed squared Hellinger bound at all sufficiently large positive sample counts under its stated radius and testing-size regime.](goal) Use [the nuisance-radius sequences](hyp:εγ,εα), [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the target moment map](hyp:m), [measurability of the conditional mean](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the complete balanced-partition certificate](hyp:hpartition), [the curvature-dependent balancing cap](hyp:hbalance), [the prescribed testing-size relation](hyp:hsize). -/
lemma Case1HellingerBoundAE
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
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
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    (hsize : ∀ N, ∀ hN : 0 < N, m N = (Definitions.TestingParameters N hN ξ h_quantile).2.1)
    :
    let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∀ N : ℕ, 0 < N →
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
        (fun x => (mix.rnDeriv (μ + mix) x).toReal) ≤ (2 * ξ - 1) ^ 2 / 4  := by
  exact Papers.GeneralFunctional.FixedKernelLowerRebased.PartitionGapScopeComponents.Case1.case1_hellinger_without_invariance
    (Z₁ := Z₁) (Z₂ := Z₂) (W := W) (μ₁ := μ₁)
    (μ₂ := μ₂) (μW := μW) (M := M) (p := p)
    (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat)
    (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass)
    (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ)
    (valueα := valueα) (Φ := Φ) (d₀ := d₀) (d₁ := d₁)
    (e₀ := e₀) (e₁ := e₁) (dc := dc) (r := r)
    (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂)
    (Lχ₃ := Lχ₃) (b₀ := b₀) (b₁ := b₁) (cmin := cmin)
    (ξ := ξ) (h_anchor := h_anchor) (h_normG := h_normG) (h_normK := h_normK)
    (h_normModG := h_normModG) (h_normModK := h_normModK) (h_density := h_density) (h_neighborhood := h_neighborhood)
    (h_nuisanceC2 := h_nuisanceC2) (h_nuisanceBounds := h_nuisanceBounds) (h_remainder := h_remainder) (h_change := h_change)
    (h_targetC2 := h_targetC2) (h_hessian := h_hessian) (h_nontrivial := h_nontrivial) (h_convex := h_convex)
    (h_slice := h_slice) (h_riesz := h_riesz) (h_integrable := h_integrable) (h_representation := h_representation)
    (h_dominated := h_dominated) (h_directions := h_directions) (h_rectangle := h_rectangle) (h_mixed := h_mixed)
    (h_parametric := h_parametric) (h_owner := h_owner) (h_quantile := h_quantile) (h_floorConstant := h_floorConstant)
    (h_modulation := h_modulation) (a₀ := a₀) (ha₀ := ha₀) (hcap := hcap)
    (εγ := εγ) (εα := εα) (m := m) (hm := hm)
    (B := B) (hB := hB) (hpartition := hpartition) (hbalance := hbalance)
    (hsize := hsize)

end Papers.GeneralFunctional.FixedKernelLowerRebased


-- SOURCE MODULE: AECase1RateComponents

set_option autoImplicit true
open Papers.GeneralFunctional








open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.FixedKernelLowerRebased
open Case1RiskComponents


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
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in

/-- [The original fitted-class minimax risk has the nuisance-error-product plus inverse-square-root sample lower bound, with one constant before the radius sequences and an eventual threshold for each sequence pair.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation). -/
lemma Case1AsymptoticSeparationAE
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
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

    : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα →
      Assumptions.Case1RadiusOrder εγ εα →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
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
  have hRect := Case1FeasibilityComponents.oriented_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK χ d₀ d₁ (fun _ => 1) ct
    (h_rectangle (fun _ => 1) measurable_const (fun _ => by norm_num)).1
    (by simpa only [Case1GapComponents.modulateRaw_one] using And.intro hcd₀ hcd₁) hI
  simp only [Case1GapComponents.modulateRaw_one] at hRect
  have hDom := Case1GapComponents.actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK dd.1 dd.2 hdd.1 hdd.2.1 hn₀ hn₁
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hRect
  have hp00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity (p Phat) d.1 e.1 0 0=p Phat := by funext x; simp [Definitions.twoParameterDensity]
  have hq00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity (q Qhat) d.2 e.2 0 0=q Qhat := by funext x; simp [Definitions.twoParameterDensity]
  rw [hp00,hq00] at hDom
  simp only [signedTwoParameterLaw,Case1GapComponents.signedPathLaw_time_zero] at hDom
  have hSwap := Case1FeasibilityComponents.presented_rectangle_swap μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) dd.1 dd.2 ct hRect
  have hSwapDom := Case1GapComponents.actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK dd.2 dd.1 hdd.2.1 hdd.1 hn₁ hn₀
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hSwap
  rw [hp00,hq00] at hSwapDom
  simp only [signedTwoParameterLaw,Case1GapComponents.signedPathLaw_time_zero] at hSwapDom
  have hv₀ := slice_first_integrable_of_dominated μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ h_dominated
    Phat Qhat (p Phat) (q Qhat) dd.2 dd.1 hSwapDom.1 hSwapDom.2.1 hSwapDom.2.2.1 hSwapDom.2.2.2
  have hv₁ := slice_first_integrable_of_dominated μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ h_dominated
    Phat Qhat (p Phat) (q Qhat) dd.1 dd.2 hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2
  have hpInt := DensityPresentationComponents.represented_density_integrable ((μ₁.prod μ₂).prod μW) Phat (p Phat) h_anchor.2.1
  have hqInt := DensityPresentationComponents.represented_density_integrable (μ₁.prod μ₂) Qhat (q Qhat) h_anchor.2.2.1
  let k := fun N : ℕ => ⌈Real.logb 2 (max (2*(N : ℝ)) (2*Real.exp 1*(N : ℝ)^2/((2*ξ-1)^2/4)))⌉₊
  let m := fun N => 2^(k N)
  have hm : ∀ N, 0 < m N := fun N => Nat.pow_pos (by norm_num)
  have hParts : ∀ N, ∃ B : Fin (m N) × Bool → Set Z₁, Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 B := fun N =>
    selected_partition_from_integrable_weights μ₁ μ₂ μW h_nontrivial (p Phat) (q Qhat) Φ dd.1 dd.2 hpInt hqInt
      hdd.1.2.1 hdd.2.1.2.1 hdd.1.2.2.2.1 hdd.2.1.2.2.2.1 hv₀ hv₁ (k N)
  choose B hPart using hParts
  have hB : ∀ N, Definitions.IsPairedPartition (B N) := fun N => (hPart N).2.1
  have hsize : ∀ N, ∀ hN : 0 < N, m N=(Definitions.TestingParameters N hN ξ h_quantile).2.1 := by intro N hN; rfl
  obtain ⟨K,hK,hScale⟩ := case1_scale_product_rate L₁ L₂ Lχ₂ I a₀ hL₁ hL₂ hLχ₂ hI ha₀
  obtain ⟨Cp,hCp,hParam⟩ := ParametricRateComponents.parametric_rootn_convex
    (h_anchor := h_anchor) (h_normG := h_normG) (h_normK := h_normK) (h_convex := h_convex)
    (h_density := ⟨b₀,b₁,h_density⟩) (h_neighborhood := h_neighborhood) (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds) (h_remainder := h_remainder) (h_change := h_change) (h_targetC2 := h_targetC2)
    (h_hessian := h_hessian) (h_parametric := ⟨dc,h_parametric⟩) (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant) (h_owner := h_owner)
  let Cnp := I*K/8
  let C := min Cnp Cp/2
  have hCnp : 0 < Cnp := div_pos (mul_pos hI hK) (by norm_num)
  have hC : 0 < C := div_pos (lt_min hCnp hCp) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro εγ εα hReg hOrder
  have hVanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) := ⟨hReg.2.1,hReg.2.2.1⟩
  obtain ⟨Nprod,hProd⟩ := hScale εγ εα hReg.2.2.1 hOrder
  obtain ⟨Np,hParamN⟩ := hParam εγ εα (example_floor_for_parametric cmin εγ εα hReg)
  obtain ⟨Nf,hFeas⟩ := Case1BumpPerturbationsFeasibleAE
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
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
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
  obtain ⟨Nh,hHell⟩ := Case1HellingerBoundEventualAE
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
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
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
    (m := m) (hm := hm) (B := B) (hB := hB) (hpartition := hPart) (hbalance := hbalance) (hsize := hsize)
  obtain ⟨Ng,hGap⟩ := Case1FunctionalValueGapAE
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
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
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
  let N₀ := max Nf (max Nh (max Ng (max Nprod Np)))
  refine ⟨N₀,?_⟩
  intro N hNN hN
  have hNBounds : Nf ≤ N ∧ Nh ≤ N ∧ Ng ≤ N ∧ Nprod ≤ N ∧ Np ≤ N := by simpa only [N₀,max_le_iff] using hNN
  let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
  let alternatives := fun signs => rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2
    (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) ab.1 ab.2
  let classN := fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)
  have hMeas := h_owner.selected_measurable Phat Qhat h_anchor
  have hAnchor : (Phat,Qhat) ∈ classN := by
    refine ⟨h_anchor.1,hMeas.1,hMeas.2,hMeas.1,hMeas.2,?_,?_⟩ <;> simp [l2Error]
  have hAlt : ∀ signs, alternatives signs ∈ classN := fun signs => (hFeas N hNBounds.1 signs).1
  let π : ProbabilityMeasure (Fin (m N) → Bool) := ⟨(PMF.uniformOfFintype (Fin (m N) → Bool)).toMeasure,by infer_instance⟩
  have hH : Causalean.Stat.Minimax.hellingerSqMeasure (jointSampleLaw Phat Qhat N)
      ((π : Measure (Fin (m N) → Bool)).bind (fun signs => jointSampleLaw (alternatives signs).1 (alternatives signs).2 N)) ≤ (2*ξ-1)^2/4 :=
    hHell N hNBounds.2.1 hN
  have hRiskN := cs_risk_ge_of_full_joint_mixture χ N hN ξ h_quantile classN Phat Qhat hAnchor alternatives hAlt π (I*ab.1*ab.2/8)
    (fun signs => by have hg := hGap N hNBounds.2.2.1 signs; linarith) hH
  have hProduct := hProd N hNBounds.2.2.2.1
  have hReal : Cnp*(εγ N : ℝ)*(εα N : ℝ) ≤ I*ab.1*ab.2/8 := by
    have hmul := mul_le_mul_of_nonneg_left hProduct (show 0 ≤ I/8 by positivity)
    calc
      _ = (I/8)*(K*(εγ N : ℝ)*(εα N : ℝ)) := by dsimp only [Cnp]; ring
      _ ≤ (I/8)*(ab.1*ab.2) := hmul
      _ = _ := by ring
  have hRiskProd := (ENNReal.ofReal_le_ofReal hReal).trans hRiskN
  have hRiskParam := hParamN N hNBounds.2.2.2.2 hN
  let u := (εγ N : ℝ)*(εα N : ℝ)
  let v := (Real.sqrt (N : ℝ))⁻¹
  have hu : 0 ≤ u := mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  have hv : 0 ≤ v := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hCombination := combine_product_and_rootn Cnp Cp u v hu hv
  have hSup : max (ENNReal.ofReal (Cnp*u)) (ENNReal.ofReal (Cp*v)) ≤
      Definitions.CsMinimaxRisk χ N hN ξ ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩ classN :=
    max_le (by simpa only [u,mul_assoc] using hRiskProd) (by simpa only [v,div_eq_mul_inv] using hRiskParam)
  change ENNReal.ofReal (C*(u+v)) ≤ _
  apply (ENNReal.ofReal_le_ofReal hCombination).trans
  rw [ENNReal.ofReal_max]
  exact hSup

end Papers.GeneralFunctional.FixedKernelLowerRebased





-- SOURCE MODULE: CaseRadiusScopeComponents

set_option autoImplicit true
open Papers.GeneralFunctional
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.FixedKernelLowerRebased.CaseRadiusScopeComponents




/-- [The example-radius regime supplies the vanishing and eventual parametric lower-floor conditions required by the two main lower proofs.](goal) Use [the fixed parametric floor coefficient](hyp:cmin), [the regression radius sequence](hyp:g), [the auxiliary radius sequence](hyp:a), [the vanishing and parametric-floor radius regime](hyp:h). -/
lemma example_regime_components (cmin : ℝ) (g a : ℕ → ℝ≥0)
    (h : Assumptions.ExampleRadiusRegime cmin g a) :
    Assumptions.TolerancesVanish (fun N => (g N : ℝ)) (fun N => (a N : ℝ)) ∧
      Assumptions.MainToleranceFloor cmin (fun N => (g N : ℝ)) (fun N => (a N : ℝ)) := by
  obtain ⟨hc,hg,ha,N₀,hFloor⟩ := h
  refine ⟨⟨hg,ha⟩,hc,max N₀ 1,?_⟩
  intro N hN
  exact hFloor N ((le_max_left N₀ 1).trans hN)
    (lt_of_lt_of_le (by norm_num : 0 < 1) ((le_max_right N₀ 1).trans hN))

end Papers.GeneralFunctional.FixedKernelLowerRebased.CaseRadiusScopeComponents

namespace Papers.GeneralFunctional.FixedKernelLowerRebased.CaseRadiusScopeComponents
open Case1RiskComponents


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
local notation "χ" => Definitions.CsTargetFunctional m₁ γ



















/-- [The original fitted-class minimax risk has the nuisance-error-product plus inverse-square-root sample lower bound, with one constant before the radius sequences and an eventual threshold for each sequence pair. The ordering is required at the current sufficiently large index, not at every sequence index.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation). -/
lemma Case1AsymptoticSeparationAtIndex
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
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

    : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        εγ N ≤ εα N →
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  obtain ⟨C,hC,hRate⟩ := Papers.GeneralFunctional.FixedKernelLowerRebased.Case1AsymptoticSeparationAE
    (Z₁ := Z₁)
    (Z₂ := Z₂)
    (W := W)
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
    (d₀ := d₀)
    (d₁ := d₁)
    (e₀ := e₀)
    (e₁ := e₁)
    (dc := dc)
    (r := r)
    (ct := ct)
    (L₁ := L₁)
    (L₂ := L₂)
    (Lχ₂ := Lχ₂)
    (Lχ₃ := Lχ₃)
    (b₀ := b₀)
    (b₁ := b₁)
    (cmin := cmin)
    (ξ := ξ)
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
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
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
  refine ⟨C,hC,?_⟩
  intro eg ea hReg
  have hComp := example_regime_components cmin eg ea hReg
  have hClip := MainRateComponents.clipped_case1_regime cmin eg ea hComp.1 hComp.2
  obtain ⟨N₀,hN₀⟩ := hRate (fun N => min (eg N) (ea N)) ea hClip.1 hClip.2
  refine ⟨N₀,?_⟩
  intro N hNN hN hCase
  have hBound := hN₀ N hNN hN
  simpa only [min_eq_left hCase] using hBound

end Papers.GeneralFunctional.FixedKernelLowerRebased.CaseRadiusScopeComponents

namespace Papers.GeneralFunctional.FixedKernelLowerRebased.CaseRadiusScopeComponents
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
local notation "χ" => Definitions.CsTargetFunctional m₁ γ




















/-- [The original non-affine Case2 fitted-class risk has the squared-regression-error plus inverse-square-root sample lower bound under the stated source curvature and radius regime. Only the current-index strict ordering is used.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the nonzero diagonal target curvature](hyp:hpure). -/
lemma Case2AsymptoticSeparationAtIndex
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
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
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        εα N < εγ N →
        ENNReal.ofReal (C * ((εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  obtain ⟨C,hC,hRate⟩ := Papers.GeneralFunctional.FixedKernelLowerRebased.Case2AsymptoticSeparationAE
    (Z₁ := Z₁)
    (Z₂ := Z₂)
    (W := W)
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
    (d₀ := d₀)
    (d₁ := d₁)
    (e₀ := e₀)
    (e₁ := e₁)
    (dc := dc)
    (r := r)
    (ct := ct)
    (L₁ := L₁)
    (L₂ := L₂)
    (Lχ₂ := Lχ₂)
    (Lχ₃ := Lχ₃)
    (b₀ := b₀)
    (b₁ := b₁)
    (cmin := cmin / 2)
    (ξ := ξ)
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
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
    (h_representation := h_representation)
    (h_dominated := h_dominated)
    (h_directions := h_directions)
    (h_invariant := h_invariant)
    (h_rectangle := h_rectangle)
    (h_mixed := h_mixed)
    (h_parametric := h_parametric)
    (h_owner := h_owner)
    (h_quantile := h_quantile)
    (h_floorConstant := (half_pos h_floorConstant))
    (h_modulation := h_modulation)
    (hpure := hpure)
  refine ⟨C,hC,?_⟩
  intro eg ea hReg
  have hComp := example_regime_components cmin eg ea hReg
  obtain ⟨cut,g₂,a₂,hReg₂,hOrder₂,hMatch⟩ := MainRateComponents.strict_case2_regime cmin eg ea hComp.1 hComp.2
  obtain ⟨N₀,hN₀⟩ := hRate g₂ a₂ hReg₂ hOrder₂
  refine ⟨max N₀ cut,?_⟩
  intro N hNN hN _hCase
  have hBound := hN₀ N ((le_max_left N₀ cut).trans hNN) hN
  obtain ⟨hg,ha⟩ := hMatch N ((le_max_right N₀ cut).trans hNN)
  have hSub := MainRateComponents.fitted_class_mono model γ α (γ Phat) (α Phat Qhat)
    (g₂ N) (a₂ N) (eg N) (ea N) (le_of_eq hg) ha
  have hFinal := hBound.trans (MainRateComponents.cs_minimax_mono_class χ N hN ξ
    ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩ _ _ hSub)
  simpa only [hg] using hFinal

end Papers.GeneralFunctional.FixedKernelLowerRebased.CaseRadiusScopeComponents


-- SOURCE MODULE: T21

set_option autoImplicit true
open Papers.GeneralFunctional





open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.FixedKernelLowerRebased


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


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in

-- keep: Currently unused saved-checkpoint/API compatibility endpoint Compute2ndOrderDifferential in FixedKernelLowerSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [The complete first, mixed and diagonal target derivative formulas hold on their admitted support and nuisance domains, and the invariant subcase has zero diagonal curvature. The actual target and all cross terms are retained.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the fixed-version and class-compatibility owner](hyp:h_owner). -/
theorem Compute2ndOrderDifferential
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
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
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsExist μ₁ μ₂ μW M model Phat Qhat p q
      (p Phat) (q Qhat) normG normK χ valueγ valueα)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)

    :
    let S := {d | LocalDirection μ₁ μ₂ μW M model (p Phat) (q Qhat)
      normG normK r Phat Qhat (p Phat) (q Qhat) d}
    (∀ d ∈ S,
      Assumptions.TargetDerivativeSupport μ₁ μ₂ Qhat (marginalDensity μW (p Phat)) {d} →
      targetFirstRaw μ₁ μ₂ μW Phat Qhat χ d =
        (extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f ∂(Qhat : Measure _))
          (l2First (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d)) +
        ∫ z, m₁ z (γ Phat) * d.2 z ∂μ₁.prod μ₂) ∧
    (∀ d ∈ S, ∀ e ∈ S,
      RegularRectangle μ₁ μ₂ μW M model (p Phat) (q Qhat) r Phat Qhat (p Phat) (q Qhat) d e →
      Assumptions.TargetDerivativeSupport μ₁ μ₂ Qhat (marginalDensity μW (p Phat)) {d, e} →
      targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d e =
        (extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f ∂(Qhat : Measure _))
          (l2Second (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d e)) +
        (extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f * d.2 z ∂μ₁.prod μ₂)
          (l2First (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) e)) +
        extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f * e.2 z ∂μ₁.prod μ₂)
          (l2First (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d)) ∧
    (∀ d ∈ S,
      RegularRectangle μ₁ μ₂ μW M model (p Phat) (q Qhat) r Phat Qhat (p Phat) (q Qhat) d d →
      Assumptions.TargetDerivativeSupport μ₁ μ₂ Qhat (marginalDensity μW (p Phat)) {d} →
      targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d =
        (extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f ∂(Qhat : Measure _))
          (l2Second (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d d)) +
        2 * (extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f * d.2 z ∂μ₁.prod μ₂)
          (l2First (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d))) ∧
    (∀ d ∈ S,
      Assumptions.TargetInvariantSubcase (p Phat) ct valueγ d.1 →
      targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d = 0) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro d hd _hSupport
    exact Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialComponents.actual_target_first μ₁ μ₂ μW M p q coupling Phat Qhat normG normK m₁ ρ νm νρ domain γClass αClass Γγ Γα valueγ valueα Φ r ct L₁ L₂ Lχ₂ Lχ₃
      h_anchor h_normG h_normK h_density h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder
      h_change h_targetC2 h_hessian h_convex h_slice h_riesz h_integrable h_representation h_dominated h_directions h_owner d hd
  · intro d hd e he hReg _hSupport
    exact Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialComponents.actual_target_mixed μ₁ μ₂ μW M p q coupling Phat Qhat normG normK m₁ ρ νm νρ domain γClass αClass Γγ Γα valueγ valueα Φ r ct L₁ L₂ Lχ₂ Lχ₃
      h_anchor h_normG h_normK h_density h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder
      h_change h_targetC2 h_hessian h_convex h_slice h_riesz h_integrable h_representation h_dominated h_directions h_owner d hd e he hReg
  · intro d hd hReg _hSupport
    have h := Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialComponents.actual_target_mixed μ₁ μ₂ μW M p q coupling Phat Qhat normG normK m₁ ρ νm νρ domain γClass αClass Γγ Γα valueγ valueα Φ r ct L₁ L₂ Lχ₂ Lχ₃
      h_anchor h_normG h_normK h_density h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder
      h_change h_targetC2 h_hessian h_convex h_slice h_riesz h_integrable h_representation h_dominated h_directions h_owner d hd d hd hReg
    rw [h]
    ring
  · intro d hd hInv
    exact Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialComponents.invariant_target_diagonal_zero μ₁ μ₂ μW M p q coupling Phat Qhat normG normK m₁ ρ νm νρ domain γClass αClass Γγ Γα valueγ valueα Φ r ct L₁ L₂ Lχ₂ Lχ₃
      h_anchor h_normG h_normK h_density h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder
      h_change h_targetC2 h_hessian h_convex h_slice h_riesz h_integrable h_representation h_dominated h_directions h_owner d hd hInv

end Papers.GeneralFunctional.FixedKernelLowerRebased

-- SOURCE MODULE: TargetDifferentialLaw

set_option autoImplicit true
open Papers.GeneralFunctional
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.FixedKernelLowerRebased
open Case1GapComponents TargetDifferentialComponents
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


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in


/-- [The complete first, mixed and diagonal target derivative formulas hold on their admitted support and nuisance domains, and the invariant subcase has zero diagonal curvature. The actual target and all cross terms are retained.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the fixed-version and class-compatibility owner](hyp:h_owner). -/
theorem Compute2ndOrderDifferentialLaw
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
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
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)

    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)

    :
    let S := {d | LocalDirection μ₁ μ₂ μW M model (p Phat) (q Qhat)
      normG normK r Phat Qhat (p Phat) (q Qhat) d}
    (∀ d ∈ S,
      Assumptions.TargetDerivativeSupport μ₁ μ₂ Qhat (marginalDensity μW (p Phat)) {d} →
      targetFirstRaw μ₁ μ₂ μW Phat Qhat χ d =
        (extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f ∂(Qhat : Measure _))
          (l2First (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d)) +
        ∫ z, m₁ z (γ Phat) * d.2 z ∂μ₁.prod μ₂) ∧
    (∀ d ∈ S, ∀ e ∈ S,
      RegularRectangle μ₁ μ₂ μW M model (p Phat) (q Qhat) r Phat Qhat (p Phat) (q Qhat) d e →
      Assumptions.TargetDerivativeSupport μ₁ μ₂ Qhat (marginalDensity μW (p Phat)) {d, e} →
      targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d e =
        (extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f ∂(Qhat : Measure _))
          (l2Second (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d e)) +
        (extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f * d.2 z ∂μ₁.prod μ₂)
          (l2First (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) e)) +
        extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f * e.2 z ∂μ₁.prod μ₂)
          (l2First (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d)) ∧
    (∀ d ∈ S,
      RegularRectangle μ₁ μ₂ μW M model (p Phat) (q Qhat) r Phat Qhat (p Phat) (q Qhat) d d →
      Assumptions.TargetDerivativeSupport μ₁ μ₂ Qhat (marginalDensity μW (p Phat)) {d} →
      targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d =
        (extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f ∂(Qhat : Measure _))
          (l2Second (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d d)) +
        2 * (extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f * d.2 z ∂μ₁.prod μ₂)
          (l2First (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d))) ∧
    (∀ d ∈ S,
      (∀ t : ℝ, |t| ≤ ct → γClass (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t) = γClass Phat) →
      targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d = 0) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro d hd _hSupport
    exact Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialLawComponents.actual_target_first μ₁ μ₂ μW M p q coupling Phat Qhat normG normK m₁ ρ νm νρ domain γClass αClass Γγ Γα valueγ valueα Φ r ct L₁ L₂ Lχ₂ Lχ₃
      h_anchor h_normG h_normK h_density h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder
      h_change h_targetC2 h_hessian h_convex h_slice h_riesz h_integrable h_representation h_dominated h_owner d hd
  · intro d hd e he hReg _hSupport
    exact Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialLawComponents.actual_target_mixed μ₁ μ₂ μW M p q coupling Phat Qhat normG normK m₁ ρ νm νρ domain γClass αClass Γγ Γα valueγ valueα Φ r ct L₁ L₂ Lχ₂ Lχ₃
      h_anchor h_normG h_normK h_density h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder
      h_change h_targetC2 h_hessian h_convex h_slice h_riesz h_integrable h_representation h_dominated h_owner d hd e he hReg
  · intro d hd hReg _hSupport
    have h := Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialLawComponents.actual_target_mixed μ₁ μ₂ μW M p q coupling Phat Qhat normG normK m₁ ρ νm νρ domain γClass αClass Γγ Γα valueγ valueα Φ r ct L₁ L₂ Lχ₂ Lχ₃
      h_anchor h_normG h_normK h_density h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder
      h_change h_targetC2 h_hessian h_convex h_slice h_riesz h_integrable h_representation h_dominated h_owner d hd d hd hReg
    rw [h]
    ring
  · intro d hd hInv
    exact Papers.GeneralFunctional.FixedKernelLowerRebased.TargetDifferentialLawComponents.invariant_target_diagonal_zero μ₁ μ₂ μW M p q coupling Phat Qhat normG normK m₁ ρ νm νρ domain γClass αClass Γγ Γα valueγ valueα Φ r ct L₁ L₂ Lχ₂ Lχ₃
      h_anchor h_normG h_normK h_density h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder
      h_change h_targetC2 h_hessian h_convex h_slice h_riesz h_integrable h_representation h_dominated h_owner d hd hInv
end Papers.GeneralFunctional.FixedKernelLowerRebased

-- SOURCE MODULE: Helpers/Case1Feasibility

set_option autoImplicit true
open Papers.GeneralFunctional





open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.FixedKernelLowerRebased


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
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


open Case1FeasibilityComponents

set_option maxHeartbeats 1000000 in
set_option linter.unusedVariables false in

/-- [The original Case1 alternatives eventually belong to the anchored fitted class uniformly over signs, with both training and target density distances at most half the prescribed radius.](goal) Use [the nuisance-radius sequences](hyp:εγ,εα), [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the vanishing nuisance radii](hyp:hvanish), [the nuisance-radius ordering condition](hyp:horder), [the target moment map](hyp:m), [measurability of the conditional mean](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the complete balanced-partition certificate](hyp:hpartition), [the curvature-dependent balancing cap](hyp:hbalance). -/
lemma Case1BumpPerturbationsFeasible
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : Assumptions.InvariantDirections (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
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
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N))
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
          (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2 ψ ab.1 ab.2).1
          (p Phat) ≤ ENNReal.ofReal (r / 2) ∧
        densityDistance (μ₁.prod μ₂)
          (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2 ψ ab.1 ab.2).2
          (q Qhat) ≤ ENNReal.ofReal (r / 2) := by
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
  have hRect := case1_selected_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK χ d₀ d₁ ct Lχ₃ a₀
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
    (p Phat) (q Qhat) u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2 hu₀.2.1 hu₁.2.1 r ct a₀ a b ha₀ ha hb haa hbb hr4 hct4 hRect.2
  have hs : |a| ≤ ct := by rw [abs_of_nonneg ha]; linarith
  have ht : |b| ≤ ct := by rw [abs_of_nonneg hb]; linarith
  let pM := Definitions.affineDensity (p Phat) u₀.1 a
  let qM := Definitions.affineDensity (q Qhat) u₀.2 a
  let pF := Definitions.twoParameterDensity (p Phat) u₀.1 u₁.1 a b
  let qF := Definitions.twoParameterDensity (q Qhat) u₀.2 u₁.2 a b
  have hFinalAd : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model PQ.1 PQ.2 pF qF :=
    rawAlternativeLaws_admissible μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) dd.1 dd.2 ψ ct hRect.2 a b hs ht
  have hOwnA := actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
    Phat Qhat (p Phat) (q Qhat) h_anchor
  have hOwnM := actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner R S pM qM hBaseM.1
  have hOwnF := actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner PQ.1 PQ.2 pF qF hFinalAd
  let gA := rawGamma valueγ (p Phat) (q Qhat)
  let gM := rawGamma valueγ pM qM
  let gF := rawGamma valueγ pF qF
  let aA := rawAlpha valueα (p Phat) (q Qhat)
  let aM := rawAlpha valueα pM qM
  let aF := rawAlpha valueα pF qF
  have hgA : Measurable gA := hOwnA.1
  have haA : Measurable aA := hOwnA.2.1
  have hRepMarg := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW Phat (p Phat) h_anchor.2.1
  have hACa : (trainingMarginal Phat : Measure _) ≪ μ₁.prod μ₂ := by
    rw [← hRepMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hgM : AEStronglyMeasurable gM (trainingMarginal Phat : Measure _) := (hOwnM.2.2.1).mono_ac hACa
  have haM : AEStronglyMeasurable aM (trainingMarginal Phat : Measure _) := (hOwnM.2.2.2.1).mono_ac hACa
  have hgF : AEStronglyMeasurable gF (trainingMarginal Phat : Measure _) := (hOwnF.2.2.1).mono_ac hACa
  have haF : AEStronglyMeasurable aF (trainingMarginal Phat : Measure _) := (hOwnF.2.2.2.1).mono_ac hACa
  let Dg₀ := l2First (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) u₀
  let Da₀ := l2First (μ₁.prod μ₂) (rawAlpha valueα) (p Phat) (q Qhat) u₀
  let Dg₁ := l2First (μ₁.prod μ₂) (rawGamma valueγ) pM qM u₁
  let Da₁ := l2First (μ₁.prod μ₂) (rawAlpha valueα) pM qM u₁
  have hDg₀ : AEStronglyMeasurable Dg₀ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) u₀)).aestronglyMeasurable
  have hDa₀ : AEStronglyMeasurable Da₀ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawAlpha valueα) (p Phat) (q Qhat) u₀)).aestronglyMeasurable
  have hDg₁ : AEStronglyMeasurable Dg₁ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) pM qM u₁)).aestronglyMeasurable
  have hDa₁ : AEStronglyMeasurable Da₁ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawAlpha valueα) pM qM u₁)).aestronglyMeasurable
  have hBound₀ := (h_nuisanceBounds Phat Qhat (p Phat) (q Qhat) hBaseA).1 u₀ hDom₀.1
  have hBound₁ := (h_nuisanceBounds R S pM qM hBaseM).1 u₁ hDom₁.1
  have hRem₀ := h_remainder Phat Qhat (p Phat) (q Qhat) hBaseA u₀ (2*a₀) a hDom₀
  have hRem₁ := h_remainder R S pM qM hBaseM u₁ (2*a₀) b hDom₁
  have hpF : Definitions.affineDensity pM u₁.1 b = pF := by funext x; rfl
  have hqF : Definitions.affineDensity qM u₁.2 b = qF := by funext x; rfl
  rw [hpF,hqF] at hRem₁
  have hStep₀ := paired_unit_step_error (trainingMarginal Phat) gA gM aA aM Dg₀ Da₀
    hgA.aestronglyMeasurable hgM haA.aestronglyMeasurable haM hDg₀ hDa₀
    a L₁ L₂ (rawDirectionNorm μ₁ μ₂ μW normG normK u₀) hL₁.le hL₂.le ⟨ENNReal.toReal_nonneg,hu₀.2.1⟩ hBound₀ hRem₀
  have hStep₁ := paired_unit_step_error (trainingMarginal Phat) gM gF aM aF Dg₁ Da₁
    hgM hgF haM haF hDg₁ hDa₁
    b L₁ L₂ (rawDirectionNorm μ₁ μ₂ μW normG normK u₁) hL₁.le hL₂.le ⟨ENNReal.toReal_nonneg,hu₁.2.1⟩ hBound₁ hRem₁
  have hgInv : gM=gA := funext (normalized_bump_gamma_invariant μ₁ μ₂ μW normG normK (p Phat) (q Qhat) valueγ d₀ ψ a ct
    hbψ hs (fun t ht => (h_invariant t ht).1))
  let Cg := L₁*b+L₂*b^2
  let Ca := L₁*(a+b)+L₂*(a+b)^2
  have hGamma : eLpNorm (fun z => gF z-gA z) 2 (trainingMarginal Phat : Measure _) ≤ ENNReal.ofReal Cg := by
    simpa only [hgInv,abs_of_nonneg hb] using hStep₁.1
  have hAlpha : eLpNorm (fun z => aF z-aA z) 2 (trainingMarginal Phat : Measure _) ≤ ENNReal.ofReal Ca := by
    have h0 : eLpNorm (fun z => aM z-aA z) 2 (trainingMarginal Phat : Measure _) ≤ ENNReal.ofReal (L₁*a+L₂*a^2) := by
      simpa only [abs_of_nonneg ha] using hStep₀.2
    have h1 : eLpNorm (fun z => aF z-aM z) 2 (trainingMarginal Phat : Measure _) ≤ ENNReal.ofReal (L₁*b+L₂*b^2) := by
      simpa only [abs_of_nonneg hb] using hStep₁.2
    have hC0 : 0 ≤ L₁*a+L₂*a^2 := add_nonneg (mul_nonneg hL₁.le ha) (mul_nonneg hL₂.le (sq_nonneg a))
    have hC1 : 0 ≤ L₁*b+L₂*b^2 := add_nonneg (mul_nonneg hL₁.le hb) (mul_nonneg hL₂.le (sq_nonneg b))
    have hTwo := two_step_error (trainingMarginal Phat : Measure _) aA aM aF haA.aestronglyMeasurable haM haF
      (L₁*a+L₂*a^2) (L₁*b+L₂*b^2) hC0 hC1 h0 h1
    apply hTwo.trans
    apply ENNReal.ofReal_le_ofReal
    dsimp only [Ca]
    nlinarith [mul_nonneg hL₂.le (mul_nonneg ha hb)]
  have hDP := two_parameter_distance ((μ₁.prod μ₂).prod μW) (p Phat) u₀.1 u₁.1 hu₀.1.1 hu₁.1.1 hu₀.2.2.1 hu₁.2.2.1 a b
  have hDQ := two_parameter_distance (μ₁.prod μ₂) (q Qhat) u₀.2 u₁.2 hu₀.1.2.2.1 hu₁.1.2.2.1 hu₀.2.2.2 hu₁.2.2.2 a b
  have hDPr : densityDistance ((μ₁.prod μ₂).prod μW) pF (p Phat) ≤ ENNReal.ofReal (r/2) := by
    apply hDP.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.1]
  have hDQr : densityDistance (μ₁.prod μ₂) qF (q Qhat) ≤ ENNReal.ofReal (r/2) := by
    apply hDQ.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.1]
  have hb₀ : 0 < b₀ := h_density.2.2.1
  have hDPb : densityDistance ((μ₁.prod μ₂).prod μW) pF (p Phat) ≤ ENNReal.ofReal b₀ := by
    apply hDP.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.2.1]
  have hJoint := measure_le_twice ((μ₁.prod μ₂).prod μW) Phat PQ.1 (p Phat) pF h_density.1 hFinalAd.2.1 b₀ hb₀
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
  have hClass := fitted_membership_of_raw_errors μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
    PQ.1 PQ.2 pF qF hFinalAd gA aA hgA haA (εγ N) (εα N) hAC hGe hAe
  exact ⟨hClass,hDPr,hDQr⟩

end Papers.GeneralFunctional.FixedKernelLowerRebased

-- SOURCE MODULE: Helpers/Case1Gap

set_option autoImplicit true
open Papers.GeneralFunctional





open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.FixedKernelLowerRebased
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

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in

/-- [The original oriented two-step alternatives have target separation at least the mixed curvature times both prescribed amplitudes divided by four, eventually and uniformly over signs.](goal) Use [the nuisance-radius sequences](hyp:εγ,εα), [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the vanishing nuisance radii](hyp:hvanish), [the nuisance-radius ordering condition](hyp:horder), [the target moment map](hyp:m), [measurability of the conditional mean](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the complete balanced-partition certificate](hyp:hpartition), [the curvature-dependent balancing cap](hyp:hbalance). -/
lemma Case1FunctionalValueGap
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : Assumptions.InvariantDirections (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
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
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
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
  have hConstRect := oriented_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK χ d₀ d₁ (fun _ => 1) ct
    (h_rectangle (fun _ => 1) measurable_const (fun _ => by norm_num)).1
    (by simpa only [modulateRaw_one] using And.intro hcd₀ hcd₁) hI
  simp only [modulateRaw_one] at hConstRect
  have hConstDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK dd.1 dd.2 hdd.1 hdd.2.1 hn₀ hn₁
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hConstRect
  have hp00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity (p Phat) d.1 e.1 0 0=p Phat := by
    funext x; simp [Definitions.twoParameterDensity]
  have hq00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity (q Qhat) d.2 e.2 0 0=q Qhat := by
    funext x; simp [Definitions.twoParameterDensity]
  rw [hp00,hq00] at hConstDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hConstDom
  have hMixedOriginal := target_second_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
    h_representation h_dominated Phat Qhat (p Phat) (q Qhat) dd.1 dd.2 hConstDom.1 hConstDom.2.1 hConstDom.2.2.1 hConstDom.2.2.2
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
  have hRect := (case1_selected_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK χ d₀ d₁ ct Lχ₃ a₀
    hLχ₃ ha₀ hbalance (fun ψ hm hb => (h_rectangle ψ hm hb).1) Φ (hm N) (B N) (hB N) (hpartition N) signs).2
  have hDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hRect
  rw [hp00,hq00] at hDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hDom
  have hSwap := presented_rectangle_swap μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) u₀ u₁ ct hRect
  have hSwapDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK u₁ u₀ hu₁.1 hu₀.1 hu₁.2.2 hu₀.2.2
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hSwap
  rw [hp00,hq00] at hSwapDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hSwapDom
  have hPart : Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N) := hpartition N
  have hv₀ := hPart.2.2.2.2 dd.1 (by simp)
  have hv₁ := hPart.2.2.2.2 dd.2 (by simp)
  have hFirst₀ : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u₀=0 := by
    rw [target_first_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u₁ u₀ hSwapDom.1 hSwapDom.2.1 hSwapDom.2.2.1 hSwapDom.2.2.2]
    exact paired_slice_first_integral_zero μ₁ Φ (p Phat) (q Qhat) dd.1 (hm N) (B N) (hB N) signs hv₀.1 hv₀.2
  have hFirst₁ : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u₁=0 := by
    rw [target_first_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u₀ u₁ hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2]
    exact paired_slice_first_integral_zero μ₁ Φ (p Phat) (q Qhat) dd.2 (hm N) (B N) (hB N) signs hv₁.1 hv₁.2
  have hMixed : targetSecondRaw μ₁ μ₂ μW Phat Qhat χ u₀ u₁=I := by
    rw [target_second_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u₀ u₁ hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2]
    change (∫ z, sliceTargetSecond Φ (p Phat) (q Qhat) (modulateRaw ψ dd.1) (modulateRaw ψ dd.2) z ∂μ₁)=I
    simp_rw [slice_second_modulation]
    have hsq (z : Z₁) : ψ z^2=1 := PairedBumpComponents.bump_square_one (hm N) (B N) (hB N) signs z
    simp_rw [hsq,one_mul]
    exact hMixedOriginal.symm
  let G := ((μ₁.prod μ₂).prod μW).withDensityᵥ u₀.1
  let H := (μ₁.prod μ₂).withDensityᵥ u₀.2
  have hct₀ : 0 ≤ ct := by linarith
  have hAdAxis (t : ℝ) (ht : |t| ≤ a₀) : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
      (signedPathLaw Phat G t) (signedPathLaw Qhat H t)
      (Definitions.affineDensity (p Phat) u₀.1 t) (Definitions.affineDensity (q Qhat) u₀.2 t) := by
    have htct : |t| ≤ ct := ht.trans (by linarith)
    have hh := rectangle_actual_admissible μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) u₀ u₁ ct ct t 0 hRect htct (by simpa using hct₀)
    have hp : Definitions.twoParameterDensity (p Phat) u₀.1 u₁.1 t 0=Definitions.affineDensity (p Phat) u₀.1 t := by funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    have hq : Definitions.twoParameterDensity (q Qhat) u₀.2 u₁.2 t 0=Definitions.affineDensity (q Qhat) u₀.2 t := by funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    rw [hp,hq] at hh
    simpa only [signedTwoParameterLaw,signedPathLaw_time_zero] using hh
  have hPathQ (t : ℝ) (ht : |t| ≤ a₀) : ∃ S : ProbabilityMeasure (Z₁ × Z₂),
      (S : Measure _).toSignedMeasure=(Qhat : Measure _).toSignedMeasure+t • H := by
    obtain ⟨R,S,_hR,hS,_hAd⟩ := hRect t 0 (ht.trans (by linarith)) (by simpa using hct₀)
    exact ⟨S,by simpa only [zero_smul,add_zero] using hS⟩
  have hγAnchor : γ Phat ∈ domain := (h_riesz (Phat,Qhat) h_anchor.1).2.1
  have hExtAxis (t : ℝ) (ht : |t| ≤ a₀) : (γ (signedPathLaw Phat G t) ∈ domain) ∧
      ∃ L : StrongDual ℝ (PopulationL2 (signedPathLaw Phat G t)), ∀ h ∈ domain,
        ∃ hh : MemLp h 2 (trainingMarginal (signedPathLaw Phat G t) : Measure _),
          L (hh.toLp h)=∫ z, m₁ z h ∂(signedPathLaw Qhat H t : Measure _) := by
    obtain ⟨_hDomain,hγt,_hLinear,_hMeas,_hPos,_hScore,_hAlpha,_hMem,L,_hRiesz,hExt⟩ :=
      h_riesz (signedPathLaw Phat G t,signedPathLaw Qhat H t) (hAdAxis t ht).1
    exact ⟨hγt,L,hExt⟩
  have hInvAxis (t : ℝ) (ht : |t| ≤ a₀) : γ (signedPathLaw Phat G t) =ᵐ[(trainingMarginal (signedPathLaw Phat G t) : Measure _)] γ Phat := by
    apply actual_invariant_gamma_ae μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
      (signedPathLaw Phat G t) (signedPathLaw Qhat H t)
      (Definitions.affineDensity (p Phat) u₀.1 t) (Definitions.affineDensity (q Qhat) u₀.2 t) (γ Phat) (hAdAxis t ht)
    exact normalized_bump_gamma_invariant μ₁ μ₂ μW normG normK (p Phat) (q Qhat) valueγ d₀ ψ t ct hbψ
      (ht.trans (by linarith)) (fun v hv => (h_invariant v hv).1)
  have hMinus : Integrable (fun z => m₁ z (γ Phat)) (signedPathLaw Qhat H (-a₀) : Measure _) :=
    ((h_integrable (signedPathLaw Phat G (-a₀),signedPathLaw Qhat H (-a₀)) (hAdAxis (-a₀) (by rw [abs_neg,abs_of_pos ha₀])).1).1 _ hγAnchor).1
  have hPlus : Integrable (fun z => m₁ z (γ Phat)) (signedPathLaw Qhat H a₀ : Measure _) :=
    ((h_integrable (signedPathLaw Phat G a₀,signedPathLaw Qhat H a₀) (hAdAxis a₀ (by rw [abs_of_pos ha₀])).1).1 _ hγAnchor).1
  have hDerivAxis : HasDerivAt (fun t => χ (signedPathLaw Phat G t) (signedPathLaw Qhat H t)) 0 0 := by
    have hh := (h_targetC2 Phat Qhat (p Phat) (q Qhat) hDom.1).1 u₀ hDom.2.1
    simpa only [hFirst₀] using hh
  have hAxis := target_constant_of_invariant_gamma Phat Qhat G H m₁ γ domain a₀ ha₀ hγAnchor hPathQ hExtAxis hInvAxis hMinus hPlus hDerivAxis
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
  have hPartial (s t : ℝ) (hs : s ∈ Set.Icc 0 a) (ht : t ∈ Set.Icc 0 b) := actual_target_partial_derivatives μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
    normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2 r ct a₀ s t ha₀
    (by rw [abs_of_nonneg hs.1]; exact hs.2.trans haa) (by rw [abs_of_nonneg ht.1]; exact ht.2.trans hbb) hr4 hct4 hRect χ h_targetC2
  have hCurv (s : ℝ) (hs : s ∈ Set.Icc 0 a) (t : ℝ) (ht : t ∈ Set.Icc 0 b) : I-2*Lχ₃*a₀ ≤ J s t := by
    have hh := actual_hessian_variation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2
      hu₀.2.1 hu₁.2.1 r ct a₀ s t ha₀ hs.1 ht.1 (hs.2.trans haa) (ht.2.trans hbb) hr4 hct4 hRect χ Lχ₂ Lχ₃ hLχ₃.le h_hessian
    rw [hMixed] at hh
    have hLow := (abs_le.mp hh).1
    change -(Lχ₃*(s+t)) ≤ J s t-I at hLow
    nlinarith [mul_nonneg hLχ₃.le (show 0 ≤ 2*a₀-(s+t) by linarith [hs.2,ht.2])]
  have hF00 : F 0 0=χ Phat Qhat := by simp only [F,signedTwoParameterLaw,signedPathLaw_time_zero]
  have hFaxis : F a 0=F 0 0 := by
    rw [hF00]
    simpa only [F,signedTwoParameterLaw,signedPathLaw_time_zero] using hAxis a (by rw [abs_of_nonneg ha]; exact haa)
  have hError := actual_axis_quadratic_error μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2
    hu₁.2.1 r ct a₀ b ha₀ hb hbb hr4 hct4 hRect χ Lχ₂ Lχ₃ hLχ₂.le h_targetC2 h_hessian hFirst₁
  have hErrLower : -(Lχ₂*b^2) ≤ F 0 b-F 0 0 := by
    simpa only [F,signedTwoParameterLaw,signedPathLaw_time_zero] using (abs_le.mp hError).1
  have hSmall := case1_separation_scale_bounds (εγ N) (εα N) L₁ L₂ Lχ₂ Lχ₃ I a₀ hL₁ hL₂ hLχ₂ hLχ₃.le hI ha₀ hbalance
  have hSep := separation_of_rectangle F (fun s t => deriv (F s) t) J a b I Lχ₂ Lχ₃ a₀ ha hb hI.le
    (fun s hs t ht => (hPartial s t hs ht).1.differentiableAt.hasDerivAt)
    (fun t ht s hs => (hPartial s t hs ht).2) hCurv hFaxis hErrLower hSmall.2.2.1 hSmall.2.2.2
  rw [hF00] at hSep
  exact hSep

end Papers.GeneralFunctional.FixedKernelLowerRebased

-- SOURCE MODULE: Helpers/Case1Hellinger

set_option autoImplicit true
open Papers.GeneralFunctional






open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.FixedKernelLowerRebased
open Case1FeasibilityComponents Case1HellingerComponents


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
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


set_option linter.unusedVariables false in
set_option maxHeartbeats 1600000 in

/-- [The original sign-mixture experiment satisfies the displayed squared Hellinger bound at all sufficiently large positive sample counts under its stated radius and testing-size regime.](goal) Use [the nuisance-radius sequences](hyp:εγ,εα), [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the vanishing nuisance radii](hyp:hvanish), [the nuisance-radius ordering condition](hyp:horder), [the target moment map](hyp:m), [measurability of the conditional mean](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the complete balanced-partition certificate](hyp:hpartition), [the curvature-dependent balancing cap](hyp:hbalance), [the prescribed testing-size relation](hyp:hsize). -/
lemma Case1HellingerBoundEventual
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : Assumptions.InvariantDirections (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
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
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N))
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
  have hpart : Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N) := hpartition N
  have hpB := (hpart.2.2.1 (p Phat) (by simp)).2
  have hqB := (hpart.2.2.2.1 (q Qhat) (by simp)).2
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
  have hAd (signs : Fin (m N) → Bool) := case1_scaled_laws_admissible μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK χ d₀ d₁ ct Lχ₃ a₀
    hLχ₃ ha₀ hbalance (fun ψ hm hb => (h_rectangle ψ hm hb).1) Φ (hm N) (B N) (hB N) (hpartition N) signs L₁ L₂ Lχ₂ hL₁ hL₂ hLχ₂ (εγ N) (εα N) hcaps.2.2.2
  have hPRep (signs : Fin (m N) → Bool) : RepresentsDensity ((μ₁.prod μ₂).prod μW) (alternatives signs).1
      (fun x => p Phat x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1.1*d x) := by
    have heq : (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2
      (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).1 =
      (fun x => p Phat x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1.1*d x) := by
      funext x
      simp only [Definitions.Case1Alternatives,Definitions.twoParameterDensity,modulateRaw,d]
      ring
    exact heq ▸ (hAd signs).2.1
  have hQRep (signs : Fin (m N) → Bool) : RepresentsDensity (μ₁.prod μ₂) (alternatives signs).2
      (fun x => q Qhat x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1*e x) := by
    have heq : (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2
      (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).2 =
      (fun x => q Qhat x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1*e x) := by
      funext x
      simp only [Definitions.Case1Alternatives,Definitions.twoParameterDensity,modulateRaw,e]
      ring
    exact heq ▸ (hAd signs).2.2.1
  have hsz := testing_size_bounds N hN ξ h_quantile
  rw [← hsize N hN] at hsz
  have hbound := Case1HellingerComponents.heterogeneous_paired_bound ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    Phat Qhat (fun signs => (alternatives signs).1) (fun signs => (alternatives signs).2)
    (p Phat) d (q Qhat) e (fun x => x.1.1) Prod.fst (B N) (hB N) N (hm N) hsz.2.1 hsz.1
    h_density.1 h_density.2.1 (measurable_fst.comp measurable_fst) measurable_fst hd he hpB hqB hdB heB hPRep hQRep
    b₀ h_density.2.2.1 (h_density.2.2.2.2.1.mono fun _ hx => hx.1) (h_density.2.2.2.2.2.mono fun _ hx => hx.1) hdN heN
  have hδ : 0 ≤ (2*ξ-1)^2/4 := by positivity
  have hfinal := hbound.trans (ENNReal.ofReal_le_ofReal hsz.2.2.2)
  apply (ENNReal.ofReal_le_ofReal_iff hδ).mp
  exact hfinal






set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in

/-- [The original sign-mixture experiment satisfies the displayed squared Hellinger bound at all sufficiently large positive sample counts under its stated radius and testing-size regime.](goal) Use [the nuisance-radius sequences](hyp:εγ,εα), [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the target moment map](hyp:m), [measurability of the conditional mean](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the complete balanced-partition certificate](hyp:hpartition), [the curvature-dependent balancing cap](hyp:hbalance), [the prescribed testing-size relation](hyp:hsize). -/
lemma Case1HellingerBound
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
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
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    (hsize : ∀ N, ∀ hN : 0 < N, m N = (Definitions.TestingParameters N hN ξ h_quantile).2.1)
    :
    let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∀ N : ℕ, 0 < N →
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
        (fun x => (mix.rnDeriv (μ + mix) x).toReal) ≤ (2 * ξ - 1) ^ 2 / 4  := by
  exact Papers.GeneralFunctional.FixedKernelLowerRebased.PartitionGapScopeComponents.Case1.case1_hellinger_without_invariance
    (Z₁ := Z₁) (Z₂ := Z₂) (W := W) (μ₁ := μ₁)
    (μ₂ := μ₂) (μW := μW) (M := M) (p := p)
    (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat)
    (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass)
    (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ)
    (valueα := valueα) (Φ := Φ) (d₀ := d₀) (d₁ := d₁)
    (e₀ := e₀) (e₁ := e₁) (dc := dc) (r := r)
    (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂)
    (Lχ₃ := Lχ₃) (b₀ := b₀) (b₁ := b₁) (cmin := cmin)
    (ξ := ξ) (h_anchor := h_anchor) (h_normG := h_normG) (h_normK := h_normK)
    (h_normModG := h_normModG) (h_normModK := h_normModK) (h_density := h_density) (h_neighborhood := h_neighborhood)
    (h_nuisanceC2 := h_nuisanceC2) (h_nuisanceBounds := h_nuisanceBounds) (h_remainder := h_remainder) (h_change := h_change)
    (h_targetC2 := h_targetC2) (h_hessian := h_hessian) (h_nontrivial := h_nontrivial) (h_convex := h_convex)
    (h_slice := h_slice) (h_riesz := h_riesz) (h_integrable := h_integrable) (h_representation := h_representation)
    (h_dominated := h_dominated) (h_directions := h_directions) (h_rectangle := h_rectangle) (h_mixed := h_mixed)
    (h_parametric := h_parametric) (h_owner := h_owner) (h_quantile := h_quantile) (h_floorConstant := h_floorConstant)
    (h_modulation := h_modulation) (a₀ := a₀) (ha₀ := ha₀) (hcap := hcap)
    (εγ := εγ) (εα := εα) (m := m) (hm := hm)
    (B := B) (hB := hB) (hpartition := hpartition) (hbalance := hbalance)
    (hsize := hsize)

end Papers.GeneralFunctional.FixedKernelLowerRebased

-- SOURCE MODULE: Helpers/Case1Risk

set_option autoImplicit true
open Papers.GeneralFunctional





open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.FixedKernelLowerRebased
open Case1RiskComponents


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
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in



/-- [The original fitted-class minimax risk has the nuisance-error-product plus inverse-square-root sample lower bound, with one constant before the radius sequences and an eventual threshold for each sequence pair.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation). -/
lemma Case1AsymptoticSeparation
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : Assumptions.InvariantDirections (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)

    : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα →
      Assumptions.Case1RadiusOrder εγ εα →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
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
  have hRect := Case1FeasibilityComponents.oriented_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK χ d₀ d₁ (fun _ => 1) ct
    (h_rectangle (fun _ => 1) measurable_const (fun _ => by norm_num)).1
    (by simpa only [Case1GapComponents.modulateRaw_one] using And.intro hcd₀ hcd₁) hI
  simp only [Case1GapComponents.modulateRaw_one] at hRect
  have hDom := Case1GapComponents.actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK dd.1 dd.2 hdd.1 hdd.2.1 hn₀ hn₁
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hRect
  have hp00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity (p Phat) d.1 e.1 0 0=p Phat := by funext x; simp [Definitions.twoParameterDensity]
  have hq00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity (q Qhat) d.2 e.2 0 0=q Qhat := by funext x; simp [Definitions.twoParameterDensity]
  rw [hp00,hq00] at hDom
  simp only [signedTwoParameterLaw,Case1GapComponents.signedPathLaw_time_zero] at hDom
  have hSwap := Case1FeasibilityComponents.presented_rectangle_swap μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) dd.1 dd.2 ct hRect
  have hSwapDom := Case1GapComponents.actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK dd.2 dd.1 hdd.2.1 hdd.1 hn₁ hn₀
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hSwap
  rw [hp00,hq00] at hSwapDom
  simp only [signedTwoParameterLaw,Case1GapComponents.signedPathLaw_time_zero] at hSwapDom
  have hv₀ := slice_first_integrable_of_dominated μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ h_dominated
    Phat Qhat (p Phat) (q Qhat) dd.2 dd.1 hSwapDom.1 hSwapDom.2.1 hSwapDom.2.2.1 hSwapDom.2.2.2
  have hv₁ := slice_first_integrable_of_dominated μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ h_dominated
    Phat Qhat (p Phat) (q Qhat) dd.1 dd.2 hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2
  have hpInt := DensityPresentationComponents.represented_density_integrable ((μ₁.prod μ₂).prod μW) Phat (p Phat) h_anchor.2.1
  have hqInt := DensityPresentationComponents.represented_density_integrable (μ₁.prod μ₂) Qhat (q Qhat) h_anchor.2.2.1
  let k := fun N : ℕ => ⌈Real.logb 2 (max (2*(N : ℝ)) (2*Real.exp 1*(N : ℝ)^2/((2*ξ-1)^2/4)))⌉₊
  let m := fun N => 2^(k N)
  have hm : ∀ N, 0 < m N := fun N => Nat.pow_pos (by norm_num)
  have hParts : ∀ N, ∃ B : Fin (m N) × Bool → Set Z₁, Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 B := fun N =>
    selected_partition_from_integrable_weights μ₁ μ₂ μW h_nontrivial (p Phat) (q Qhat) Φ dd.1 dd.2 hpInt hqInt
      hdd.1.2.1 hdd.2.1.2.1 hdd.1.2.2.2.1 hdd.2.1.2.2.2.1 hv₀ hv₁ (k N)
  choose B hPart using hParts
  have hB : ∀ N, Definitions.IsPairedPartition (B N) := fun N => (hPart N).2.1
  have hsize : ∀ N, ∀ hN : 0 < N, m N=(Definitions.TestingParameters N hN ξ h_quantile).2.1 := by intro N hN; rfl
  obtain ⟨K,hK,hScale⟩ := case1_scale_product_rate L₁ L₂ Lχ₂ I a₀ hL₁ hL₂ hLχ₂ hI ha₀
  obtain ⟨Cp,hCp,hParam⟩ := ParametricRateComponents.parametric_rootn_convex
    (h_anchor := h_anchor) (h_normG := h_normG) (h_normK := h_normK) (h_convex := h_convex)
    (h_density := ⟨b₀,b₁,h_density⟩) (h_neighborhood := h_neighborhood) (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds) (h_remainder := h_remainder) (h_change := h_change) (h_targetC2 := h_targetC2)
    (h_hessian := h_hessian) (h_parametric := ⟨dc,h_parametric⟩) (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant) (h_owner := h_owner)
  let Cnp := I*K/8
  let C := min Cnp Cp/2
  have hCnp : 0 < Cnp := div_pos (mul_pos hI hK) (by norm_num)
  have hC : 0 < C := div_pos (lt_min hCnp hCp) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro εγ εα hReg hOrder
  have hVanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) := ⟨hReg.2.1,hReg.2.2.1⟩
  obtain ⟨Nprod,hProd⟩ := hScale εγ εα hReg.2.2.1 hOrder
  obtain ⟨Np,hParamN⟩ := hParam εγ εα (example_floor_for_parametric cmin εγ εα hReg)
  obtain ⟨Nf,hFeas⟩ := Case1BumpPerturbationsFeasible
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
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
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
  obtain ⟨Nh,hHell⟩ := Case1HellingerBoundEventual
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
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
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
    (m := m) (hm := hm) (B := B) (hB := hB) (hpartition := hPart) (hbalance := hbalance) (hsize := hsize)
  obtain ⟨Ng,hGap⟩ := Case1FunctionalValueGap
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
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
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
  let N₀ := max Nf (max Nh (max Ng (max Nprod Np)))
  refine ⟨N₀,?_⟩
  intro N hNN hN
  have hNBounds : Nf ≤ N ∧ Nh ≤ N ∧ Ng ≤ N ∧ Nprod ≤ N ∧ Np ≤ N := by simpa only [N₀,max_le_iff] using hNN
  let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
  let alternatives := fun signs => rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2
    (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) ab.1 ab.2
  let classN := fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)
  have hMeas := h_owner.selected_measurable Phat Qhat h_anchor
  have hAnchor : (Phat,Qhat) ∈ classN := by
    refine ⟨h_anchor.1,hMeas.1,hMeas.2,hMeas.1,hMeas.2,?_,?_⟩ <;> simp [l2Error]
  have hAlt : ∀ signs, alternatives signs ∈ classN := fun signs => (hFeas N hNBounds.1 signs).1
  let π : ProbabilityMeasure (Fin (m N) → Bool) := ⟨(PMF.uniformOfFintype (Fin (m N) → Bool)).toMeasure,by infer_instance⟩
  have hH : Causalean.Stat.Minimax.hellingerSqMeasure (jointSampleLaw Phat Qhat N)
      ((π : Measure (Fin (m N) → Bool)).bind (fun signs => jointSampleLaw (alternatives signs).1 (alternatives signs).2 N)) ≤ (2*ξ-1)^2/4 :=
    hHell N hNBounds.2.1 hN
  have hRiskN := cs_risk_ge_of_full_joint_mixture χ N hN ξ h_quantile classN Phat Qhat hAnchor alternatives hAlt π (I*ab.1*ab.2/8)
    (fun signs => by have hg := hGap N hNBounds.2.2.1 signs; linarith) hH
  have hProduct := hProd N hNBounds.2.2.2.1
  have hReal : Cnp*(εγ N : ℝ)*(εα N : ℝ) ≤ I*ab.1*ab.2/8 := by
    have hmul := mul_le_mul_of_nonneg_left hProduct (show 0 ≤ I/8 by positivity)
    calc
      _ = (I/8)*(K*(εγ N : ℝ)*(εα N : ℝ)) := by dsimp only [Cnp]; ring
      _ ≤ (I/8)*(ab.1*ab.2) := hmul
      _ = _ := by ring
  have hRiskProd := (ENNReal.ofReal_le_ofReal hReal).trans hRiskN
  have hRiskParam := hParamN N hNBounds.2.2.2.2 hN
  let u := (εγ N : ℝ)*(εα N : ℝ)
  let v := (Real.sqrt (N : ℝ))⁻¹
  have hu : 0 ≤ u := mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  have hv : 0 ≤ v := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hCombination := combine_product_and_rootn Cnp Cp u v hu hv
  have hSup : max (ENNReal.ofReal (Cnp*u)) (ENNReal.ofReal (Cp*v)) ≤
      Definitions.CsMinimaxRisk χ N hN ξ ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩ classN :=
    max_le (by simpa only [u,mul_assoc] using hRiskProd) (by simpa only [v,div_eq_mul_inv] using hRiskParam)
  change ENNReal.ofReal (C*(u+v)) ≤ _
  apply (ENNReal.ofReal_le_ofReal hCombination).trans
  rw [ENNReal.ofReal_max]
  exact hSup

end Papers.GeneralFunctional.FixedKernelLowerRebased

-- SOURCE MODULE: Helpers/Case2Gap

set_option autoImplicit true
open Papers.GeneralFunctional






open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.FixedKernelLowerRebased
open Case2GapComponents Case1FeasibilityComponents Case1GapComponents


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
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in

-- keep: Currently unused saved-checkpoint/API compatibility endpoint Case2QuadraticGapSelectedPartition in FixedKernelLowerSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [The actual normalized Case2 alternatives have the stated curvature-oriented quadratic target separation at the original capped amplitude, uniformly over signs on the specified balanced partitions.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the nonzero diagonal target curvature](hyp:hpure). -/
lemma Case2QuadraticGapSelectedPartition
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : Assumptions.InvariantDirections (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct)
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
    :
    let d := normalizedRawDirection μ₁ μ₂ μW normG normK e₀
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ N : ℕ, ∀ hN : 0 < N,
      let m := (Definitions.TestingParameters N hN ξ h_quantile).2.1
      ∃ hm : 0 < m,
      ∃ B : Fin m × Bool → Set Z₁, ∃ hB : Definitions.IsPairedPartition B,
      (∀ f ∈ ({p Phat, d.1} : Set (((Z₁ × Z₂) × W) → ℝ)), ∀ j,
        (∫ o in {o | o.1.1 ∈ B j}, f o ∂(μ₁.prod μ₂).prod μW) =
          ((2 * m : ℕ) : ℝ)⁻¹ * ∫ o, f o ∂(μ₁.prod μ₂).prod μW) ∧
      (∀ f ∈ ({q Qhat, d.2} : Set ((Z₁ × Z₂) → ℝ)), ∀ j,
        (∫ z in {z | z.1 ∈ B j}, f z ∂μ₁.prod μ₂) =
          ((2 * m : ℕ) : ℝ)⁻¹ * ∫ z, f z ∂μ₁.prod μ₂) ∧
      (∀ j, (∫ z₁ in B j, sliceTargetFirst Φ (p Phat) (q Qhat) d z₁ ∂μ₁) =
        ((2 * m : ℕ) : ℝ)⁻¹ * ∫ z₁, sliceTargetFirst Φ (p Phat) (q Qhat) d z₁ ∂μ₁) ∧
      ∀ εγ : ℝ≥0, ∀ signs : Fin m → Bool,
        let ψ := Definitions.GeneralPairedBump m hm B hB signs
        let t := min ((εγ : ℝ) / (8 * (L₁ + L₂ + 1))) t₀
        let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat d d ψ t 0
        Real.sign I * (χ PQ.1 PQ.2 - χ Phat Qhat) ≥ |I| *t ^ 2 / 4 := by
  classical
  let d := normalizedRawDirection μ₁ μ₂ μW normG normK e₀
  let e := normalizedRawDirection μ₁ μ₂ μW normG normK e₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d
  have hI : I ≠ 0 := Case1RiskComponents.normalized_mixed_nonzero μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₀ hpure
  have hIpos : 0 < |I| := abs_pos.mpr hI
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hL₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  let t₀ := min 1 (min (r/4) (min (ct/4) (|I|/(2*(Lχ₃+1)))))
  have ht₀ : 0 < t₀ := lt_min (by norm_num) (lt_min (by linarith [h_neighborhood.1])
    (lt_min (by linarith [h_directions.1]) (div_pos hIpos (by positivity))))
  have hr4 : 4*t₀ ≤ r := by
    have hh : t₀ ≤ r/4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hct4 : 4*t₀ ≤ ct := by
    have hh : t₀ ≤ ct/4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hSmall : Lχ₃*t₀ ≤ |I|/2 := by
    have hh : t₀ ≤ |I|/(2*(Lχ₃+1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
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
  have hCurvOriginal := target_second_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
    h_representation h_dominated Phat Qhat (p Phat) (q Qhat) d d hDom.1 hDom.2.1 hDom.2.1 hDiag
  have hvD := Case1RiskComponents.slice_first_integrable_of_dominated μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ h_dominated
    Phat Qhat (p Phat) (q Qhat) d d hDom.1 hDom.2.1 hDom.2.1 hDiag
  have hvE := Case1RiskComponents.slice_first_integrable_of_dominated μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ h_dominated
    Phat Qhat (p Phat) (q Qhat) d e hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2
  have hpInt := DensityPresentationComponents.represented_density_integrable ((μ₁.prod μ₂).prod μW) Phat (p Phat) h_anchor.2.1
  have hqInt := DensityPresentationComponents.represented_density_integrable (μ₁.prod μ₂) Qhat (q Qhat) h_anchor.2.2.1
  refine ⟨t₀,ht₀,?_⟩
  intro N hN
  let k := ⌈Real.logb 2 (max (2*(N : ℝ)) (2*Real.exp 1*(N : ℝ)^2/((2*ξ-1)^2/4)))⌉₊
  let m := 2^k
  have hm : 0 < m := Nat.pow_pos (by norm_num)
  obtain ⟨B,hPart⟩ := Case1RiskComponents.selected_partition_from_integrable_weights μ₁ μ₂ μW h_nontrivial (p Phat) (q Qhat) Φ d e hpInt hqInt
    hd.2.1 he.2.1 hd.2.2.2.1 he.2.2.2.1 hvD hvE k
  have hB := hPart.2.1
  refine ⟨hm,B,hB,?_,?_,?_,?_⟩
  · intro f hf
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hf
    rcases hf with rfl|rfl
    · exact (hPart.2.2.1 _ (by simp)).2
    · exact (hPart.2.2.1 _ (by right; left; rfl)).2
  · intro f hf
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hf
    rcases hf with rfl|rfl
    · exact (hPart.2.2.2.1 _ (by simp)).2
    · exact (hPart.2.2.2.1 _ (by right; left; rfl)).2
  · exact (hPart.2.2.2.2 d (by simp)).2
  · intro εγ signs
    let ψ := Definitions.GeneralPairedBump m hm B hB signs
    let u := modulateRaw ψ d
    let v := modulateRaw ψ e
    let t := min ((εγ : ℝ)/(8*(L₁+L₂+1))) t₀
    have ht : 0 ≤ t := le_min (div_nonneg εγ.coe_nonneg (by positivity)) ht₀.le
    have htt : t ≤ t₀ := min_le_right _ _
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
    obtain ⟨δu,hδu,hSegu⟩ := hAt.2.1.2
    have hDiagu := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (p Phat) (q Qhat) (q Qhat) u r δu hδu hSegu
    have hFirst : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u=0 := by
      rw [target_first_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
        h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u u hAt.1 hAt.2.1 hAt.2.1 hDiagu]
      have hh := hPart.2.2.2.2 d (by simp)
      exact paired_slice_first_integral_zero μ₁ Φ (p Phat) (q Qhat) d hm B hB signs hh.1 hh.2
    have hSecond : targetSecondRaw μ₁ μ₂ μW Phat Qhat χ u u=I := by
      rw [target_second_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
        h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u u hAt.1 hAt.2.1 hAt.2.1 hDiagu]
      change (∫ z, sliceTargetSecond Φ (p Phat) (q Qhat) (modulateRaw ψ d) (modulateRaw ψ d) z ∂μ₁)=I
      simp_rw [slice_second_modulation]
      have hsq (z : Z₁) : ψ z^2=1 := PairedBumpComponents.bump_square_one hm B hB signs z
      simp_rw [hsq,one_mul]
      exact hCurvOriginal.symm
    have hSwap := presented_rectangle_swap μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) u v ct hRect
    let f := fun s => χ (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) s)
      (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) s)
    let H := fun s => targetSecondRaw μ₁ μ₂ μW
      (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) s)
      (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) s) χ u u
    have hData := actual_axis_derivative_data μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK v u
      hv.1 hu.1 hv.2.2 hu.2.2 hv.2.1 hu.2.1 r ct t₀ t ht₀ htt hr4 hct4 hSwap χ Lχ₂ Lχ₃ hL₃.le h_targetC2 h_hessian
    have hz : deriv f 0=0 := by
      have hh := (hData 0 ⟨le_rfl,ht⟩).1.deriv
      simpa only [signedPathLaw_time_zero,hFirst] using hh
    have hLower := signed_quadratic_lower f (deriv f) H t I ht hI
      (fun s hs => (hData s hs).1.differentiableAt.hasDerivAt)
      (fun s hs => (hData s hs).2.1) hz
      (fun s hs => by
        have hh := (hData s hs).2.2
        rw [hSecond] at hh
        exact hh.trans ((mul_le_mul_of_nonneg_left (hs.2.trans htt) hL₃.le).trans hSmall))
    have hZero : f 0=χ Phat Qhat := by simp only [f,signedPathLaw_time_zero]
    rw [hZero] at hLower
    dsimp only
    simp only [rawAlternativeLaws,signedTwoParameterLaw,signedPathLaw_time_zero]
    change |I| *t^2/4 ≤ Real.sign I*(f t-χ Phat Qhat)
    exact hLower



set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in

/-- [The actual normalized Case2 alternatives have the stated curvature-oriented quadratic target separation at the original capped amplitude, uniformly over signs on the specified balanced partitions.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the nonzero diagonal target curvature](hyp:hpure). -/
lemma Case2QuadraticGap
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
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
    :
    let d := normalizedRawDirection μ₁ μ₂ μW normG normK e₀
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ m : ℕ, ∀ hm : 0 < m,
      ∀ B : Fin m × Bool → Set Z₁, ∀ hB : Definitions.IsPairedPartition B,
      (∀ f ∈ ({p Phat, d.1} : Set (((Z₁ × Z₂) × W) → ℝ)), ∀ j,
        (∫ o in {o | o.1.1 ∈ B j}, f o ∂(μ₁.prod μ₂).prod μW) =
          ((2 * m : ℕ) : ℝ)⁻¹ * ∫ o, f o ∂(μ₁.prod μ₂).prod μW) →
      (∀ f ∈ ({q Qhat, d.2} : Set ((Z₁ × Z₂) → ℝ)), ∀ j,
        (∫ z in {z | z.1 ∈ B j}, f z ∂μ₁.prod μ₂) =
          ((2 * m : ℕ) : ℝ)⁻¹ * ∫ z, f z ∂μ₁.prod μ₂) →
      (∀ j, (∫ z₁ in B j, sliceTargetFirst Φ (p Phat) (q Qhat) d z₁ ∂μ₁) =
        ((2 * m : ℕ) : ℝ)⁻¹ * ∫ z₁, sliceTargetFirst Φ (p Phat) (q Qhat) d z₁ ∂μ₁) →
      ∀ εγ : ℝ≥0, ∀ signs : Fin m → Bool,
        let ψ := Definitions.GeneralPairedBump m hm B hB signs
        let t := min ((εγ : ℝ) / (8 * (L₁ + L₂ + 1))) t₀
        let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat d d ψ t 0
        Real.sign I * (χ PQ.1 PQ.2 - χ Phat Qhat) ≥ |I| *t ^ 2 / 4  := by
  exact Papers.GeneralFunctional.FixedKernelLowerRebased.PartitionGapScopeComponents.case2_gap_any_partition_without_invariance
    (Z₁ := Z₁) (Z₂ := Z₂) (W := W) (μ₁ := μ₁)
    (μ₂ := μ₂) (μW := μW) (M := M) (p := p)
    (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat)
    (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass)
    (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ)
    (valueα := valueα) (Φ := Φ) (d₀ := d₀) (d₁ := d₁)
    (e₀ := e₀) (e₁ := e₁) (dc := dc) (r := r)
    (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂)
    (Lχ₃ := Lχ₃) (b₀ := b₀) (b₁ := b₁) (cmin := cmin)
    (ξ := ξ) (h_anchor := h_anchor) (h_normG := h_normG) (h_normK := h_normK)
    (h_normModG := h_normModG) (h_normModK := h_normModK) (h_density := h_density) (h_neighborhood := h_neighborhood)
    (h_nuisanceC2 := h_nuisanceC2) (h_nuisanceBounds := h_nuisanceBounds) (h_remainder := h_remainder) (h_change := h_change)
    (h_targetC2 := h_targetC2) (h_hessian := h_hessian) (h_nontrivial := h_nontrivial) (h_convex := h_convex)
    (h_slice := h_slice) (h_riesz := h_riesz) (h_integrable := h_integrable) (h_representation := h_representation)
    (h_dominated := h_dominated) (h_directions := h_directions) (h_rectangle := h_rectangle) (h_mixed := h_mixed)
    (h_parametric := h_parametric) (h_owner := h_owner) (h_quantile := h_quantile) (h_floorConstant := h_floorConstant)
    (h_modulation := h_modulation) (hpure := hpure)

end Papers.GeneralFunctional.FixedKernelLowerRebased

-- SOURCE MODULE: Helpers/Case2Risk

set_option autoImplicit true
open Papers.GeneralFunctional





open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.FixedKernelLowerRebased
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
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in

/-- [The original non-affine Case2 fitted-class risk has the squared-regression-error plus inverse-square-root sample lower bound under the stated source curvature and radius regime.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the nonzero diagonal target curvature](hyp:hpure). -/
lemma Case2AsymptoticSeparation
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : Assumptions.InvariantDirections (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct)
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
  have hCurvOriginal := target_second_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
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
  obtain ⟨Cp,hCp,hParam⟩ := ParametricRateComponents.parametric_rootn_convex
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
    have hAlphaInv := normalized_bump_alpha_invariant μ₁ μ₂ μW normG normK (p Phat) (q Qhat) valueα e₀ ψ t ct hbψ htct
      (fun s hs => (h_invariant s hs).2)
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
    have hFit := alpha_invariant_fitted_membership μ₁ μ₂ μW M p q coupling Phat Qhat (p Phat) (q Qhat) normG normK
      γClass αClass Γγ Γα valueγ valueα r ct L₁ L₂ (2*t₀) t hL₁.le hL₂.le u h_owner hAt.1 hStep
      h_nuisanceBounds h_remainder hTrain hAlphaInv (εγ N) (εα N) hBudget
    obtain ⟨δu,hδu,hSegu⟩ := hAt.2.1.2
    have hDiagu := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (p Phat) (q Qhat) (q Qhat) u r δu hδu hSegu
    have hFirst : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u=0 := by
      rw [target_first_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
        h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u u hAt.1 hAt.2.1 hAt.2.1 hDiagu]
      have hh := hPart.2.2.2.2 d (by left; rfl)
      exact paired_slice_first_integral_zero μ₁ Φ (p Phat) (q Qhat) d hm B hB signs hh.1 hh.2
    have hSecond : targetSecondRaw μ₁ μ₂ μW Phat Qhat χ u u=I := by
      rw [target_second_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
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

end Papers.GeneralFunctional.FixedKernelLowerRebased

-- SOURCE MODULE: AffineAxisComponents

set_option autoImplicit true
open Papers.GeneralFunctional
open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.FixedKernelLowerRebased.AffineAxisComponents
open Case1FeasibilityComponents Case1GapComponents Case2RiskComponents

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
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in



/-- [The target is constant along the balanced auxiliary-invariant axis under the displayed actual source and path conditions.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the affine score condition](hyp:h_affine), [the source zero conditional score moment](hyp:h_score), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the curvature-dependent balancing cap](hyp:hbalance), [the target moment map](hyp:m), [measurability of the conditional mean](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the required paired-partition balances](hyp:hPart), [the partition signs](hyp:signs). -/
lemma alpha_invariant_axis_constant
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : Assumptions.InvariantDirections (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)
    (h_affine : Assumptions.MixedBiasAffineScore ρ)
    (h_score : ∀ PQ ∈ model, Definitions.ScoreMoment PQ.1 γ ρ)
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r/4) (min (b₀/4) (ct/4))))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      a₀ ≤ targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2/(16*(Lχ₃+1)))
    (m : ℕ) (hm : 0 < m) (B : Fin m × Bool → Set Z₁) (hB : Definitions.IsPairedPartition B)
    (hPart : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 B)
    (signs : Fin m → Bool) :
    let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
    let ψ := Definitions.GeneralPairedBump m hm B hB signs
    let u := modulateRaw ψ dd.1
    ∀ t : ℝ, |t| ≤ a₀ → χ
      (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) t)
      (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) t)=χ Phat Qhat := by
  classical
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
  let ψ := Definitions.GeneralPairedBump m hm B hB signs
  let u := modulateRaw ψ dd.1
  let v := modulateRaw ψ dd.2
  let PF := fun t => signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) t
  let QF := fun t => signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) t
  have hL₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  have hCaps : a₀ ≤ 1 ∧ a₀ ≤ r/4 ∧ a₀ ≤ b₀/4 ∧ a₀ ≤ ct/4 := by simpa only [le_min_iff] using hcap
  have hr4 : 4*a₀ ≤ r := by linarith [hCaps.2.1]
  have hct4 : 4*a₀ ≤ ct := by linarith [hCaps.2.2.2]
  have hct₀ : 0 ≤ ct := by linarith
  have hd₀ := h_directions.2 e₀ (by simp)
  have hd₁ := h_directions.2 e₁ (by simp)
  have hdd := oriented_finite_and_norm μ₁ μ₂ μW normG normK h_normG h_normK Phat Qhat χ e₀ e₁ hd₀.1 hd₁.1
  have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable hm B hB signs
  have hbψ (z : Z₁) : |ψ z| ≤ 1 := by
    have hh : ψ z^2=1 := PairedBumpComponents.bump_square_one hm B hB signs z
    nlinarith [sq_abs (ψ z),abs_nonneg (ψ z)]
  have hu := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK dd.1 hdd.1 hdd.2.2.1 ψ hmψ hbψ
  have hv := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK dd.2 hdd.2.1 hdd.2.2.2 ψ hmψ hbψ
  have hRect := (case1_selected_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK χ e₀ e₁ ct Lχ₃ a₀
    hL₃ ha₀ hbalance (fun ψ hm hb => (h_rectangle ψ hm hb).2) Φ hm B hB hPart signs).2
  have hAd (t : ℝ) (ht : |t| ≤ a₀) : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model (PF t) (QF t)
      (Definitions.affineDensity (p Phat) u.1 t) (Definitions.affineDensity (q Qhat) u.2 t) := by
    have hh := rectangle_actual_admissible μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) u v ct ct t 0 hRect
      (ht.trans (by linarith)) (by simpa using hct₀)
    have heqp : Definitions.twoParameterDensity (p Phat) u.1 v.1 t 0=Definitions.affineDensity (p Phat) u.1 t := by
      funext o; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    have heqq : Definitions.twoParameterDensity (q Qhat) u.2 v.2 t 0=Definitions.affineDensity (q Qhat) u.2 t := by
      funext z; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    rw [heqp,heqq] at hh
    simpa only [signedTwoParameterLaw,signedPathLaw_time_zero] using hh
  have hFixed : ∀ t : ℝ, |t| ≤ a₀ → Integrable (fun o => ρ o (γ Phat o.1)) (PF t : Measure ((Z₁ × Z₂) × W)) := by
    intro t ht
    have hDist : densityDistance ((μ₁.prod μ₂).prod μW) (Definitions.affineDensity (p Phat) u.1 t) (p Phat) ≤ ENNReal.ofReal |t| := by
      have hh := two_parameter_distance ((μ₁.prod μ₂).prod μW) (p Phat) u.1 v.1 hu.1.1 hv.1.1 hu.2.2.1 hv.2.2.1 t 0
      have heq : Definitions.twoParameterDensity (p Phat) u.1 v.1 t 0=Definitions.affineDensity (p Phat) u.1 t := by
        funext o; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
      rw [heq] at hh
      simpa only [abs_zero,add_zero] using hh
    have hTrain := measure_le_twice ((μ₁.prod μ₂).prod μW) Phat (PF t) (p Phat) (Definitions.affineDensity (p Phat) u.1 t)
      h_density.1 (hAd t ht).2.1 b₀ h_density.2.2.1 (h_density.2.2.2.2.1.mono fun _ hx => hx.1)
      (hDist.trans (ENNReal.ofReal_le_ofReal (by linarith [hCaps.2.2.1,h_density.2.2.1])))
    have hF₀ := (h_integrable (Phat,Qhat) h_anchor.1).2.1
    exact (hF₀.smul_measure (c := (2 : ℝ≥0∞)) (by norm_num)).mono_measure hTrain
  have hAlpha (t : ℝ) (ht : |t| ≤ a₀) : α (PF t) (QF t) =ᵐ[(trainingMarginal (PF t) : Measure (Z₁ × Z₂))] α Phat Qhat := by
    have hRaw := normalized_bump_alpha_invariant μ₁ μ₂ μW normG normK (p Phat) (q Qhat) valueα e₀ ψ t ct hbψ
      (ht.trans (by linarith)) (fun s hs => (h_invariant s hs).2)
    have hOwn := actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
      (PF t) (QF t) (Definitions.affineDensity (p Phat) u.1 t) (Definitions.affineDensity (q Qhat) u.2 t) (hAd t ht)
    have hMarg := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW (PF t) (Definitions.affineDensity (p Phat) u.1 t) (hAd t ht).2.1
    have hAC : (trainingMarginal (PF t) : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂ := by
      rw [← hMarg.2.2]
      exact withDensity_absolutelyContinuous _ _
    filter_upwards [hOwn.2.2.2.2.2.filter_mono hAC.ae_le] with z hz
    rw [← hz]
    exact hRaw z
  have hγAnchor : γ Phat ∈ domain := (h_riesz (Phat,Qhat) h_anchor.1).2.1
  obtain ⟨A,B₀,hAff⟩ := Papers.GeneralFunctional.FixedKernelLowerRebased.AffineScoreComponents.target_affine_on_alpha_invariant_path (μ₁.prod μ₂) μW model p γ α νm νρ m₁ ρ domain
    h_riesz h_integrable h_affine PF QF (p Phat) u.1 (q Qhat) u.2 a₀ ha₀
    (fun t ht => (hAd t ht).1)
    (fun t ht => (feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling (PF t) (QF t) (hAd t ht).1).2.1)
    (fun t ht => (hAd t ht).2.1) (fun t ht => (hAd t ht).2.2.1)
    (fun t ht => h_score (PF t,QF t) (hAd t ht).1) (γ Phat) hγAnchor hFixed (α Phat Qhat) hAlpha
  have hAt := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK u v hu.1 hv.1 hu.2.2 hv.2.2
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hRect
  have hp00 : Definitions.twoParameterDensity (p Phat) u.1 v.1 0 0=p Phat := by funext o; simp [Definitions.twoParameterDensity]
  have hq00 : Definitions.twoParameterDensity (q Qhat) u.2 v.2 0 0=q Qhat := by funext z; simp [Definitions.twoParameterDensity]
  rw [hp00,hq00] at hAt
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hAt
  obtain ⟨δ,hδ,hSeg⟩ := hAt.2.1.2
  have hDiag := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (p Phat) (q Qhat) (q Qhat) u r δ hδ hSeg
  have hFirst : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u=0 := by
    rw [target_first_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u u hAt.1 hAt.2.1 hAt.2.1 hDiag]
    have hh := hPart.2.2.2.2 dd.1 (by left; rfl)
    exact paired_slice_first_integral_zero μ₁ Φ (p Phat) (q Qhat) dd.1 hm B hB signs hh.1 hh.2
  have hD : HasDerivAt (fun t => χ (PF t) (QF t)) 0 0 := by
    have hh := (h_targetC2 Phat Qhat (p Phat) (q Qhat) hAt.1).1 u hAt.2.1
    simpa only [hFirst] using hh
  have hConst := constant_of_local_affine_zero_derivative (fun t => χ (PF t) (QF t)) A B₀ a₀ ha₀ hAff hD
  change ∀ t : ℝ, |t| ≤ a₀ → χ (PF t) (QF t)=χ Phat Qhat
  intro t ht
  simpa only [PF,QF,signedPathLaw_time_zero] using hConst t ht

end Papers.GeneralFunctional.FixedKernelLowerRebased.AffineAxisComponents

-- SOURCE MODULE: AffineCase2GapComponents

set_option autoImplicit true
open Papers.GeneralFunctional





open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.FixedKernelLowerRebased.AffineCase2GapComponents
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

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in

/-- [The affine-score Case2 alternatives have the prescribed mixed-curvature product separation on the original two-step rectangle, eventually and uniformly over signs.](goal) Use [the nuisance-radius sequences](hyp:εγ,εα), [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the affine score condition](hyp:h_affine), [the source zero conditional score moment](hyp:h_score), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the vanishing nuisance radii](hyp:hvanish), [the nuisance-radius ordering condition](hyp:horder), [the target moment map](hyp:m), [measurability of the conditional mean](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the complete balanced-partition certificate](hyp:hpartition), [the curvature-dependent balancing cap](hyp:hbalance). -/
lemma case2_affine_functional_gap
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : Assumptions.InvariantDirections (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)
    (h_affine : Assumptions.MixedBiasAffineScore ρ)
    (h_score : ∀ PQ ∈ model, Definitions.ScoreMoment PQ.1 γ ρ)
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)))
    (horder : Assumptions.Case2RadiusOrder εγ εα)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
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
  have hConstRect := oriented_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK χ e₀ e₁ (fun _ => 1) ct
    (h_rectangle (fun _ => 1) measurable_const (fun _ => by norm_num)).2
    (by simpa only [modulateRaw_one] using And.intro hcd₀ hcd₁) hI
  simp only [modulateRaw_one] at hConstRect
  have hConstDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK dd.1 dd.2 hdd.1 hdd.2.1 hn₀ hn₁
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hConstRect
  have hp00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity (p Phat) d.1 e.1 0 0=p Phat := by
    funext x; simp [Definitions.twoParameterDensity]
  have hq00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity (q Qhat) d.2 e.2 0 0=q Qhat := by
    funext x; simp [Definitions.twoParameterDensity]
  rw [hp00,hq00] at hConstDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hConstDom
  have hMixedOriginal := target_second_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
    h_representation h_dominated Phat Qhat (p Phat) (q Qhat) dd.1 dd.2 hConstDom.1 hConstDom.2.1 hConstDom.2.2.1 hConstDom.2.2.2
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
  have hRect := (case1_selected_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK χ e₀ e₁ ct Lχ₃ a₀
    hLχ₃ ha₀ hbalance (fun ψ hm hb => (h_rectangle ψ hm hb).2) Φ (hm N) (B N) (hB N) (hpartition N) signs).2
  have hDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hRect
  rw [hp00,hq00] at hDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hDom
  have hSwap := presented_rectangle_swap μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) u₀ u₁ ct hRect
  have hSwapDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK u₁ u₀ hu₁.1 hu₀.1 hu₁.2.2 hu₀.2.2
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hSwap
  rw [hp00,hq00] at hSwapDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hSwapDom
  have hPart : Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N) := hpartition N
  have hv₀ := hPart.2.2.2.2 dd.1 (by simp)
  have hv₁ := hPart.2.2.2.2 dd.2 (by simp)
  have hFirst₀ : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u₀=0 := by
    rw [target_first_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u₁ u₀ hSwapDom.1 hSwapDom.2.1 hSwapDom.2.2.1 hSwapDom.2.2.2]
    exact paired_slice_first_integral_zero μ₁ Φ (p Phat) (q Qhat) dd.1 (hm N) (B N) (hB N) signs hv₀.1 hv₀.2
  have hFirst₁ : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u₁=0 := by
    rw [target_first_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u₀ u₁ hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2]
    exact paired_slice_first_integral_zero μ₁ Φ (p Phat) (q Qhat) dd.2 (hm N) (B N) (hB N) signs hv₁.1 hv₁.2
  have hMixed : targetSecondRaw μ₁ μ₂ μW Phat Qhat χ u₀ u₁=I := by
    rw [target_second_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u₀ u₁ hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2]
    change (∫ z, sliceTargetSecond Φ (p Phat) (q Qhat) (modulateRaw ψ dd.1) (modulateRaw ψ dd.2) z ∂μ₁)=I
    simp_rw [slice_second_modulation]
    have hsq (z : Z₁) : ψ z^2=1 := PairedBumpComponents.bump_square_one (hm N) (B N) (hB N) signs z
    simp_rw [hsq,one_mul]
    exact hMixedOriginal.symm
  have hAxis := Papers.GeneralFunctional.FixedKernelLowerRebased.AffineAxisComponents.alpha_invariant_axis_constant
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
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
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
    (h_affine := h_affine)
    (h_score := h_score)
    (a₀ := a₀) (ha₀ := ha₀) (hcap := hcap) (hbalance := hbalance)
    (m := m N) (hm := hm N) (B := B N) (hB := hB N) (hPart := hpartition N) (signs := signs)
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
  have hPartial (s t : ℝ) (hs : s ∈ Set.Icc 0 a) (ht : t ∈ Set.Icc 0 b) := actual_target_partial_derivatives μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
    normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2 r ct a₀ s t ha₀
    (by rw [abs_of_nonneg hs.1]; exact hs.2.trans haa) (by rw [abs_of_nonneg ht.1]; exact ht.2.trans hbb) hr4 hct4 hRect χ h_targetC2
  have hCurv (s : ℝ) (hs : s ∈ Set.Icc 0 a) (t : ℝ) (ht : t ∈ Set.Icc 0 b) : I-2*Lχ₃*a₀ ≤ J s t := by
    have hh := actual_hessian_variation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2
      hu₀.2.1 hu₁.2.1 r ct a₀ s t ha₀ hs.1 ht.1 (hs.2.trans haa) (ht.2.trans hbb) hr4 hct4 hRect χ Lχ₂ Lχ₃ hLχ₃.le h_hessian
    rw [hMixed] at hh
    have hLow := (abs_le.mp hh).1
    change -(Lχ₃*(s+t)) ≤ J s t-I at hLow
    nlinarith [mul_nonneg hLχ₃.le (show 0 ≤ 2*a₀-(s+t) by linarith [hs.2,ht.2])]
  have hF00 : F 0 0=χ Phat Qhat := by simp only [F,signedTwoParameterLaw,signedPathLaw_time_zero]
  have hFaxis : F a 0=F 0 0 := by
    rw [hF00]
    simpa only [F,signedTwoParameterLaw,signedPathLaw_time_zero] using hAxis a (by rw [abs_of_nonneg ha]; exact haa)
  have hError := actual_axis_quadratic_error μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2
    hu₁.2.1 r ct a₀ b ha₀ hb hbb hr4 hct4 hRect χ Lχ₂ Lχ₃ hLχ₂.le h_targetC2 h_hessian hFirst₁
  have hErrLower : -(Lχ₂*b^2) ≤ F 0 b-F 0 0 := by
    simpa only [F,signedTwoParameterLaw,signedPathLaw_time_zero] using (abs_le.mp hError).1
  have hSmall := case1_separation_scale_bounds (εα N) (εγ N) L₁ L₂ Lχ₂ Lχ₃ I a₀ hL₁ hL₂ hLχ₂ hLχ₃.le hI ha₀ hbalance
  have hSep := separation_of_rectangle F (fun s t => deriv (F s) t) J a b I Lχ₂ Lχ₃ a₀ ha hb hI.le
    (fun s hs t ht => (hPartial s t hs ht).1.differentiableAt.hasDerivAt)
    (fun t ht s hs => (hPartial s t hs ht).2) hCurv hFaxis hErrLower hSmall.2.2.1 hSmall.2.2.2
  rw [hF00] at hSep
  exact hSep

end Papers.GeneralFunctional.FixedKernelLowerRebased.AffineCase2GapComponents

-- SOURCE MODULE: AffineCase2TestingComponents

set_option autoImplicit true
open Papers.GeneralFunctional
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.FixedKernelLowerRebased.AffineCase2TestingComponents
open Case2RiskComponents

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
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


open Case1FeasibilityComponents

set_option maxHeartbeats 1000000 in
set_option linter.unusedVariables false in



/-- [The affine-score Case2 alternatives belong to the original fitted uncertainty class with the stated nuisance budgets and density-distance bounds.](goal) Use [the nuisance-radius sequences](hyp:εγ,εα), [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the vanishing nuisance radii](hyp:hvanish), [the nuisance-radius ordering condition](hyp:horder), [the target moment map](hyp:m), [measurability of the conditional mean](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the complete balanced-partition certificate](hyp:hpartition), [the curvature-dependent balancing cap](hyp:hbalance). -/
lemma case2_affine_perturbations_feasible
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : Assumptions.InvariantDirections (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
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
    (horder : Assumptions.Case2RadiusOrder εγ εα)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N))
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
          (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2 ψ ab.1 ab.2).1
          (p Phat) ≤ ENNReal.ofReal (r / 2) ∧
        densityDistance (μ₁.prod μ₂)
          (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2 ψ ab.1 ab.2).2
          (q Qhat) ≤ ENNReal.ofReal (r / 2) := by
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
  have hRect := case1_selected_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK χ e₀ e₁ ct Lχ₃ a₀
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
    (p Phat) (q Qhat) u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2 hu₀.2.1 hu₁.2.1 r ct a₀ a b ha₀ ha hb haa hbb hr4 hct4 hRect.2
  have hs : |a| ≤ ct := by rw [abs_of_nonneg ha]; linarith
  have ht : |b| ≤ ct := by rw [abs_of_nonneg hb]; linarith
  let pM := Definitions.affineDensity (p Phat) u₀.1 a
  let qM := Definitions.affineDensity (q Qhat) u₀.2 a
  let pF := Definitions.twoParameterDensity (p Phat) u₀.1 u₁.1 a b
  let qF := Definitions.twoParameterDensity (q Qhat) u₀.2 u₁.2 a b
  have hFinalAd : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model PQ.1 PQ.2 pF qF :=
    rawAlternativeLaws_admissible μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) dd.1 dd.2 ψ ct hRect.2 a b hs ht
  have hOwnA := actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
    Phat Qhat (p Phat) (q Qhat) h_anchor
  have hOwnM := actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner R S pM qM hBaseM.1
  have hOwnF := actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner PQ.1 PQ.2 pF qF hFinalAd
  let gA := rawGamma valueγ (p Phat) (q Qhat)
  let gM := rawGamma valueγ pM qM
  let gF := rawGamma valueγ pF qF
  let aA := rawAlpha valueα (p Phat) (q Qhat)
  let aM := rawAlpha valueα pM qM
  let aF := rawAlpha valueα pF qF
  have hgA : Measurable gA := hOwnA.1
  have haA : Measurable aA := hOwnA.2.1
  have hRepMarg := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW Phat (p Phat) h_anchor.2.1
  have hACa : (trainingMarginal Phat : Measure _) ≪ μ₁.prod μ₂ := by
    rw [← hRepMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hgM : AEStronglyMeasurable gM (trainingMarginal Phat : Measure _) := (hOwnM.2.2.1).mono_ac hACa
  have haM : AEStronglyMeasurable aM (trainingMarginal Phat : Measure _) := (hOwnM.2.2.2.1).mono_ac hACa
  have hgF : AEStronglyMeasurable gF (trainingMarginal Phat : Measure _) := (hOwnF.2.2.1).mono_ac hACa
  have haF : AEStronglyMeasurable aF (trainingMarginal Phat : Measure _) := (hOwnF.2.2.2.1).mono_ac hACa
  let Dg₀ := l2First (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) u₀
  let Da₀ := l2First (μ₁.prod μ₂) (rawAlpha valueα) (p Phat) (q Qhat) u₀
  let Dg₁ := l2First (μ₁.prod μ₂) (rawGamma valueγ) pM qM u₁
  let Da₁ := l2First (μ₁.prod μ₂) (rawAlpha valueα) pM qM u₁
  have hDg₀ : AEStronglyMeasurable Dg₀ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) u₀)).aestronglyMeasurable
  have hDa₀ : AEStronglyMeasurable Da₀ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawAlpha valueα) (p Phat) (q Qhat) u₀)).aestronglyMeasurable
  have hDg₁ : AEStronglyMeasurable Dg₁ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) pM qM u₁)).aestronglyMeasurable
  have hDa₁ : AEStronglyMeasurable Da₁ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawAlpha valueα) pM qM u₁)).aestronglyMeasurable
  have hBound₀ := (h_nuisanceBounds Phat Qhat (p Phat) (q Qhat) hBaseA).1 u₀ hDom₀.1
  have hBound₁ := (h_nuisanceBounds R S pM qM hBaseM).1 u₁ hDom₁.1
  have hRem₀ := h_remainder Phat Qhat (p Phat) (q Qhat) hBaseA u₀ (2*a₀) a hDom₀
  have hRem₁ := h_remainder R S pM qM hBaseM u₁ (2*a₀) b hDom₁
  have hpF : Definitions.affineDensity pM u₁.1 b = pF := by funext x; rfl
  have hqF : Definitions.affineDensity qM u₁.2 b = qF := by funext x; rfl
  rw [hpF,hqF] at hRem₁
  have hStep₀ := paired_unit_step_error (trainingMarginal Phat) gA gM aA aM Dg₀ Da₀
    hgA.aestronglyMeasurable hgM haA.aestronglyMeasurable haM hDg₀ hDa₀
    a L₁ L₂ (rawDirectionNorm μ₁ μ₂ μW normG normK u₀) hL₁.le hL₂.le ⟨ENNReal.toReal_nonneg,hu₀.2.1⟩ hBound₀ hRem₀
  have hStep₁ := paired_unit_step_error (trainingMarginal Phat) gM gF aM aF Dg₁ Da₁
    hgM hgF haM haF hDg₁ hDa₁
    b L₁ L₂ (rawDirectionNorm μ₁ μ₂ μW normG normK u₁) hL₁.le hL₂.le ⟨ENNReal.toReal_nonneg,hu₁.2.1⟩ hBound₁ hRem₁
  have haInv : aM=aA := funext (normalized_bump_alpha_invariant μ₁ μ₂ μW normG normK (p Phat) (q Qhat) valueα e₀ ψ a ct
    hbψ hs (fun t ht => (h_invariant t ht).2))
  let Cg := L₁*(a+b)+L₂*(a+b)^2
  let Ca := L₁*b+L₂*b^2
  have hGamma : eLpNorm (fun z => gF z-gA z) 2 (trainingMarginal Phat : Measure _) ≤ ENNReal.ofReal Cg := by
    have h0 : eLpNorm (fun z => gM z-gA z) 2 (trainingMarginal Phat : Measure _) ≤ ENNReal.ofReal (L₁*a+L₂*a^2) := by
      simpa only [abs_of_nonneg ha] using hStep₀.1
    have h1 : eLpNorm (fun z => gF z-gM z) 2 (trainingMarginal Phat : Measure _) ≤ ENNReal.ofReal (L₁*b+L₂*b^2) := by
      simpa only [abs_of_nonneg hb] using hStep₁.1
    have hC0 : 0 ≤ L₁*a+L₂*a^2 := add_nonneg (mul_nonneg hL₁.le ha) (mul_nonneg hL₂.le (sq_nonneg a))
    have hC1 : 0 ≤ L₁*b+L₂*b^2 := add_nonneg (mul_nonneg hL₁.le hb) (mul_nonneg hL₂.le (sq_nonneg b))
    have hTwo := two_step_error (trainingMarginal Phat : Measure _) gA gM gF hgA.aestronglyMeasurable hgM hgF
      (L₁*a+L₂*a^2) (L₁*b+L₂*b^2) hC0 hC1 h0 h1
    apply hTwo.trans
    apply ENNReal.ofReal_le_ofReal
    dsimp only [Cg]
    nlinarith [mul_nonneg hL₂.le (mul_nonneg ha hb)]
  have hAlpha : eLpNorm (fun z => aF z-aA z) 2 (trainingMarginal Phat : Measure _) ≤ ENNReal.ofReal Ca := by
    simpa only [haInv,abs_of_nonneg hb] using hStep₁.2
  have hDP := two_parameter_distance ((μ₁.prod μ₂).prod μW) (p Phat) u₀.1 u₁.1 hu₀.1.1 hu₁.1.1 hu₀.2.2.1 hu₁.2.2.1 a b
  have hDQ := two_parameter_distance (μ₁.prod μ₂) (q Qhat) u₀.2 u₁.2 hu₀.1.2.2.1 hu₁.1.2.2.1 hu₀.2.2.2 hu₁.2.2.2 a b
  have hDPr : densityDistance ((μ₁.prod μ₂).prod μW) pF (p Phat) ≤ ENNReal.ofReal (r/2) := by
    apply hDP.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.1]
  have hDQr : densityDistance (μ₁.prod μ₂) qF (q Qhat) ≤ ENNReal.ofReal (r/2) := by
    apply hDQ.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.1]
  have hb₀ : 0 < b₀ := h_density.2.2.1
  have hDPb : densityDistance ((μ₁.prod μ₂).prod μW) pF (p Phat) ≤ ENNReal.ofReal b₀ := by
    apply hDP.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.2.1]
  have hJoint := measure_le_twice ((μ₁.prod μ₂).prod μW) Phat PQ.1 (p Phat) pF h_density.1 hFinalAd.2.1 b₀ hb₀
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
  have hClass := fitted_membership_of_raw_errors μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
    PQ.1 PQ.2 pF qF hFinalAd gA aA hgA haA (εγ N) (εα N) hAC hGe hAe
  exact ⟨hClass,hDPr,hDQr⟩

end Papers.GeneralFunctional.FixedKernelLowerRebased.AffineCase2TestingComponents

namespace Papers.GeneralFunctional.FixedKernelLowerRebased.AffineCase2TestingComponents
open Case2RiskComponents
open Case1FeasibilityComponents Case1HellingerComponents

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
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


set_option linter.unusedVariables false in
set_option maxHeartbeats 1600000 in



/-- [The original affine Case2 mixture satisfies the stated eventual Hellinger bound with the same capped amplitudes and testing-size choice.](goal) Use [the nuisance-radius sequences](hyp:εγ,εα), [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the vanishing nuisance radii](hyp:hvanish), [the nuisance-radius ordering condition](hyp:horder), [the target moment map](hyp:m), [measurability of the conditional mean](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the complete balanced-partition certificate](hyp:hpartition), [the curvature-dependent balancing cap](hyp:hbalance), [the prescribed testing-size relation](hyp:hsize). -/
lemma case2_affine_hellinger_bound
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : Assumptions.InvariantDirections (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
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
    (horder : Assumptions.Case2RadiusOrder εγ εα)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N))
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
  have hpart : Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N) := hpartition N
  have hpB := (hpart.2.2.1 (p Phat) (by simp)).2
  have hqB := (hpart.2.2.2.1 (q Qhat) (by simp)).2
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
  have hAd (signs : Fin (m N) → Bool) := case1_scaled_laws_admissible μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK χ e₀ e₁ ct Lχ₃ a₀
    hLχ₃ ha₀ hbalance (fun ψ hm hb => (h_rectangle ψ hm hb).2) Φ (hm N) (B N) (hB N) (hpartition N) signs L₁ L₂ Lχ₂ hL₁ hL₂ hLχ₂ (εα N) (εγ N) hcaps.2.2.2
  have hPRep (signs : Fin (m N) → Bool) : RepresentsDensity ((μ₁.prod μ₂).prod μW) (alternatives signs).1
      (fun x => p Phat x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1.1*d x) := by
    have heq : (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2
      (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).1 =
      (fun x => p Phat x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1.1*d x) := by
      funext x
      simp only [Definitions.Case1Alternatives,Definitions.twoParameterDensity,modulateRaw,d]
      ring
    exact heq ▸ (hAd signs).2.1
  have hQRep (signs : Fin (m N) → Bool) : RepresentsDensity (μ₁.prod μ₂) (alternatives signs).2
      (fun x => q Qhat x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1*e x) := by
    have heq : (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2
      (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).2 =
      (fun x => q Qhat x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1*e x) := by
      funext x
      simp only [Definitions.Case1Alternatives,Definitions.twoParameterDensity,modulateRaw,e]
      ring
    exact heq ▸ (hAd signs).2.2.1
  have hsz := testing_size_bounds N hN ξ h_quantile
  rw [← hsize N hN] at hsz
  have hbound := Case1HellingerComponents.heterogeneous_paired_bound ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    Phat Qhat (fun signs => (alternatives signs).1) (fun signs => (alternatives signs).2)
    (p Phat) d (q Qhat) e (fun x => x.1.1) Prod.fst (B N) (hB N) N (hm N) hsz.2.1 hsz.1
    h_density.1 h_density.2.1 (measurable_fst.comp measurable_fst) measurable_fst hd he hpB hqB hdB heB hPRep hQRep
    b₀ h_density.2.2.1 (h_density.2.2.2.2.1.mono fun _ hx => hx.1) (h_density.2.2.2.2.2.mono fun _ hx => hx.1) hdN heN
  have hδ : 0 ≤ (2*ξ-1)^2/4 := by positivity
  have hfinal := hbound.trans (ENNReal.ofReal_le_ofReal hsz.2.2.2)
  apply (ENNReal.ofReal_le_ofReal_iff hδ).mp
  exact hfinal




end Papers.GeneralFunctional.FixedKernelLowerRebased.AffineCase2TestingComponents

-- SOURCE MODULE: AffineCase2RateComponents

set_option autoImplicit true
open Papers.GeneralFunctional





open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.FixedKernelLowerRebased.AffineCase2RateComponents
open Case1RiskComponents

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
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in

/-- [The original affine Case2 experiment has the nuisance-error-product plus inverse-square-root sample minimax lower bound under the same radius floor and ordering regime.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the affine score condition](hyp:h_affine), [the source zero conditional score moment](hyp:h_score). -/
lemma case2_affine_product_rate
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : Assumptions.InvariantDirections (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)

    (h_affine : Assumptions.MixedBiasAffineScore ρ)
    (h_score : ∀ PQ ∈ model, Definitions.ScoreMoment PQ.1 γ ρ)
    : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα →
      Assumptions.Case2RadiusOrder εγ εα →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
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
  have hRect := Case1FeasibilityComponents.oriented_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK χ e₀ e₁ (fun _ => 1) ct
    (h_rectangle (fun _ => 1) measurable_const (fun _ => by norm_num)).2
    (by simpa only [Case1GapComponents.modulateRaw_one] using And.intro hcd₀ hcd₁) hI
  simp only [Case1GapComponents.modulateRaw_one] at hRect
  have hDom := Case1GapComponents.actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK dd.1 dd.2 hdd.1 hdd.2.1 hn₀ hn₁
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hRect
  have hp00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity (p Phat) d.1 e.1 0 0=p Phat := by funext x; simp [Definitions.twoParameterDensity]
  have hq00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity (q Qhat) d.2 e.2 0 0=q Qhat := by funext x; simp [Definitions.twoParameterDensity]
  rw [hp00,hq00] at hDom
  simp only [signedTwoParameterLaw,Case1GapComponents.signedPathLaw_time_zero] at hDom
  have hSwap := Case1FeasibilityComponents.presented_rectangle_swap μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) dd.1 dd.2 ct hRect
  have hSwapDom := Case1GapComponents.actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK dd.2 dd.1 hdd.2.1 hdd.1 hn₁ hn₀
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hSwap
  rw [hp00,hq00] at hSwapDom
  simp only [signedTwoParameterLaw,Case1GapComponents.signedPathLaw_time_zero] at hSwapDom
  have hv₀ := slice_first_integrable_of_dominated μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ h_dominated
    Phat Qhat (p Phat) (q Qhat) dd.2 dd.1 hSwapDom.1 hSwapDom.2.1 hSwapDom.2.2.1 hSwapDom.2.2.2
  have hv₁ := slice_first_integrable_of_dominated μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ h_dominated
    Phat Qhat (p Phat) (q Qhat) dd.1 dd.2 hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2
  have hpInt := DensityPresentationComponents.represented_density_integrable ((μ₁.prod μ₂).prod μW) Phat (p Phat) h_anchor.2.1
  have hqInt := DensityPresentationComponents.represented_density_integrable (μ₁.prod μ₂) Qhat (q Qhat) h_anchor.2.2.1
  let k := fun N : ℕ => ⌈Real.logb 2 (max (2*(N : ℝ)) (2*Real.exp 1*(N : ℝ)^2/((2*ξ-1)^2/4)))⌉₊
  let m := fun N => 2^(k N)
  have hm : ∀ N, 0 < m N := fun N => Nat.pow_pos (by norm_num)
  have hParts : ∀ N, ∃ B : Fin (m N) × Bool → Set Z₁, Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 B := fun N =>
    selected_partition_from_integrable_weights μ₁ μ₂ μW h_nontrivial (p Phat) (q Qhat) Φ dd.1 dd.2 hpInt hqInt
      hdd.1.2.1 hdd.2.1.2.1 hdd.1.2.2.2.1 hdd.2.1.2.2.2.1 hv₀ hv₁ (k N)
  choose B hPart using hParts
  have hB : ∀ N, Definitions.IsPairedPartition (B N) := fun N => (hPart N).2.1
  have hsize : ∀ N, ∀ hN : 0 < N, m N=(Definitions.TestingParameters N hN ξ h_quantile).2.1 := by intro N hN; rfl
  obtain ⟨K,hK,hScale⟩ := case1_scale_product_rate L₁ L₂ Lχ₂ I a₀ hL₁ hL₂ hLχ₂ hI ha₀
  obtain ⟨Cp,hCp,hParam⟩ := ParametricRateComponents.parametric_rootn_convex
    (h_anchor := h_anchor) (h_normG := h_normG) (h_normK := h_normK) (h_convex := h_convex)
    (h_density := ⟨b₀,b₁,h_density⟩) (h_neighborhood := h_neighborhood) (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds) (h_remainder := h_remainder) (h_change := h_change) (h_targetC2 := h_targetC2)
    (h_hessian := h_hessian) (h_parametric := ⟨dc,h_parametric⟩) (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant) (h_owner := h_owner)
  let Cnp := I*K/8
  let C := min Cnp Cp/2
  have hCnp : 0 < Cnp := div_pos (mul_pos hI hK) (by norm_num)
  have hC : 0 < C := div_pos (lt_min hCnp hCp) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro εγ εα hReg hOrder
  have hVanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) := ⟨hReg.2.1,hReg.2.2.1⟩
  obtain ⟨Nprod,hProd⟩ := hScale εα εγ hReg.2.1 (fun N => (hOrder N).le)
  obtain ⟨Np,hParamN⟩ := hParam εγ εα (example_floor_for_parametric cmin εγ εα hReg)
  obtain ⟨Nf,hFeas⟩ := Papers.GeneralFunctional.FixedKernelLowerRebased.AffineCase2TestingComponents.case2_affine_perturbations_feasible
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
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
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
  obtain ⟨Nh,hHell⟩ := Papers.GeneralFunctional.FixedKernelLowerRebased.AffineCase2TestingComponents.case2_affine_hellinger_bound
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
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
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
    (m := m) (hm := hm) (B := B) (hB := hB) (hpartition := hPart) (hbalance := hbalance) (hsize := hsize)
  obtain ⟨Ng,hGap⟩ := Papers.GeneralFunctional.FixedKernelLowerRebased.AffineCase2GapComponents.case2_affine_functional_gap
    (h_affine := h_affine) (h_score := h_score)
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
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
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
  let N₀ := max Nf (max Nh (max Ng (max Nprod Np)))
  refine ⟨N₀,?_⟩
  intro N hNN hN
  have hNBounds : Nf ≤ N ∧ Nh ≤ N ∧ Ng ≤ N ∧ Nprod ≤ N ∧ Np ≤ N := by simpa only [N₀,max_le_iff] using hNN
  let ab := Definitions.Case1Scales (εα N) (εγ N) L₁ L₂ Lχ₂ I a₀
  let alternatives := fun signs => rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2
    (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) ab.1 ab.2
  let classN := fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)
  have hMeas := h_owner.selected_measurable Phat Qhat h_anchor
  have hAnchor : (Phat,Qhat) ∈ classN := by
    refine ⟨h_anchor.1,hMeas.1,hMeas.2,hMeas.1,hMeas.2,?_,?_⟩ <;> simp [l2Error]
  have hAlt : ∀ signs, alternatives signs ∈ classN := fun signs => (hFeas N hNBounds.1 signs).1
  let π : ProbabilityMeasure (Fin (m N) → Bool) := ⟨(PMF.uniformOfFintype (Fin (m N) → Bool)).toMeasure,by infer_instance⟩
  have hH : Causalean.Stat.Minimax.hellingerSqMeasure (jointSampleLaw Phat Qhat N)
      ((π : Measure (Fin (m N) → Bool)).bind (fun signs => jointSampleLaw (alternatives signs).1 (alternatives signs).2 N)) ≤ (2*ξ-1)^2/4 :=
    hHell N hNBounds.2.1 hN
  have hRiskN := cs_risk_ge_of_full_joint_mixture χ N hN ξ h_quantile classN Phat Qhat hAnchor alternatives hAlt π (I*ab.1*ab.2/8)
    (fun signs => by have hg := hGap N hNBounds.2.2.1 signs; linarith) hH
  have hProduct := hProd N hNBounds.2.2.2.1
  have hReal : Cnp*(εγ N : ℝ)*(εα N : ℝ) ≤ I*ab.1*ab.2/8 := by
    have hmul := mul_le_mul_of_nonneg_left hProduct (show 0 ≤ I/8 by positivity)
    calc
      _ = (I/8)*(K*(εα N : ℝ)*(εγ N : ℝ)) := by dsimp only [Cnp]; ring
      _ ≤ (I/8)*(ab.1*ab.2) := hmul
      _ = _ := by ring
  have hRiskProd := (ENNReal.ofReal_le_ofReal hReal).trans hRiskN
  have hRiskParam := hParamN N hNBounds.2.2.2.2 hN
  let u := (εγ N : ℝ)*(εα N : ℝ)
  let v := (Real.sqrt (N : ℝ))⁻¹
  have hu : 0 ≤ u := mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  have hv : 0 ≤ v := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hCombination := combine_product_and_rootn Cnp Cp u v hu hv
  have hSup : max (ENNReal.ofReal (Cnp*u)) (ENNReal.ofReal (Cp*v)) ≤
      Definitions.CsMinimaxRisk χ N hN ξ ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩ classN :=
    max_le (by simpa only [u,mul_assoc] using hRiskProd) (by simpa only [v,div_eq_mul_inv] using hRiskParam)
  change ENNReal.ofReal (C*(u+v)) ≤ _
  apply (ENNReal.ofReal_le_ofReal hCombination).trans
  rw [ENNReal.ofReal_max]
  exact hSup

end Papers.GeneralFunctional.FixedKernelLowerRebased.AffineCase2RateComponents

-- SOURCE MODULE: AEAffineAxisComponents

set_option autoImplicit true
open Papers.GeneralFunctional








open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.FixedKernelLowerRebased.AEAffineAxisComponents
open Case1FeasibilityComponents Case1GapComponents Case2RiskComponents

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
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in



/-- [The target is constant along the balanced auxiliary-invariant axis under the displayed actual source and path conditions.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the affine score condition](hyp:h_affine), [the source zero conditional score moment](hyp:h_score), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the curvature-dependent balancing cap](hyp:hbalance), [the target moment map](hyp:m), [measurability of the conditional mean](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the required paired-partition balances](hyp:hPart), [the partition signs](hyp:signs). -/
lemma alpha_invariant_axis_constant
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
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
    (h_affine : Assumptions.MixedBiasAffineScore ρ)
    (h_score : ∀ PQ ∈ model, Definitions.ScoreMoment PQ.1 γ ρ)
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r/4) (min (b₀/4) (ct/4))))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      a₀ ≤ targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2/(16*(Lχ₃+1)))
    (m : ℕ) (hm : 0 < m) (B : Fin m × Bool → Set Z₁) (hB : Definitions.IsPairedPartition B)
    (hPart : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 B)
    (signs : Fin m → Bool) :
    let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
    let ψ := Definitions.GeneralPairedBump m hm B hB signs
    let u := modulateRaw ψ dd.1
    ∀ t : ℝ, |t| ≤ a₀ → χ
      (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) t)
      (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) t)=χ Phat Qhat := by
  classical
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
  let ψ := Definitions.GeneralPairedBump m hm B hB signs
  let u := modulateRaw ψ dd.1
  let v := modulateRaw ψ dd.2
  let PF := fun t => signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) t
  let QF := fun t => signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) t
  have hL₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  have hCaps : a₀ ≤ 1 ∧ a₀ ≤ r/4 ∧ a₀ ≤ b₀/4 ∧ a₀ ≤ ct/4 := by simpa only [le_min_iff] using hcap
  have hr4 : 4*a₀ ≤ r := by linarith [hCaps.2.1]
  have hct4 : 4*a₀ ≤ ct := by linarith [hCaps.2.2.2]
  have hct₀ : 0 ≤ ct := by linarith
  have hd₀ := h_directions.2 e₀ (by simp)
  have hd₁ := h_directions.2 e₁ (by simp)
  have hdd := oriented_finite_and_norm μ₁ μ₂ μW normG normK h_normG h_normK Phat Qhat χ e₀ e₁ hd₀.1 hd₁.1
  have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable hm B hB signs
  have hbψ (z : Z₁) : |ψ z| ≤ 1 := by
    have hh : ψ z^2=1 := PairedBumpComponents.bump_square_one hm B hB signs z
    nlinarith [sq_abs (ψ z),abs_nonneg (ψ z)]
  have hu := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK dd.1 hdd.1 hdd.2.2.1 ψ hmψ hbψ
  have hv := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK dd.2 hdd.2.1 hdd.2.2.2 ψ hmψ hbψ
  have hRect := (case1_selected_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK χ e₀ e₁ ct Lχ₃ a₀
    hL₃ ha₀ hbalance (fun ψ hm hb => (h_rectangle ψ hm hb).2) Φ hm B hB hPart signs).2
  have hAd (t : ℝ) (ht : |t| ≤ a₀) : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model (PF t) (QF t)
      (Definitions.affineDensity (p Phat) u.1 t) (Definitions.affineDensity (q Qhat) u.2 t) := by
    have hh := rectangle_actual_admissible μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) u v ct ct t 0 hRect
      (ht.trans (by linarith)) (by simpa using hct₀)
    have heqp : Definitions.twoParameterDensity (p Phat) u.1 v.1 t 0=Definitions.affineDensity (p Phat) u.1 t := by
      funext o; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    have heqq : Definitions.twoParameterDensity (q Qhat) u.2 v.2 t 0=Definitions.affineDensity (q Qhat) u.2 t := by
      funext z; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    rw [heqp,heqq] at hh
    simpa only [signedTwoParameterLaw,signedPathLaw_time_zero] using hh
  have hFixed : ∀ t : ℝ, |t| ≤ a₀ → Integrable (fun o => ρ o (γ Phat o.1)) (PF t : Measure ((Z₁ × Z₂) × W)) := by
    intro t ht
    have hDist : densityDistance ((μ₁.prod μ₂).prod μW) (Definitions.affineDensity (p Phat) u.1 t) (p Phat) ≤ ENNReal.ofReal |t| := by
      have hh := two_parameter_distance ((μ₁.prod μ₂).prod μW) (p Phat) u.1 v.1 hu.1.1 hv.1.1 hu.2.2.1 hv.2.2.1 t 0
      have heq : Definitions.twoParameterDensity (p Phat) u.1 v.1 t 0=Definitions.affineDensity (p Phat) u.1 t := by
        funext o; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
      rw [heq] at hh
      simpa only [abs_zero,add_zero] using hh
    have hTrain := measure_le_twice ((μ₁.prod μ₂).prod μW) Phat (PF t) (p Phat) (Definitions.affineDensity (p Phat) u.1 t)
      h_density.1 (hAd t ht).2.1 b₀ h_density.2.2.1 (h_density.2.2.2.2.1.mono fun _ hx => hx.1)
      (hDist.trans (ENNReal.ofReal_le_ofReal (by linarith [hCaps.2.2.1,h_density.2.2.1])))
    have hF₀ := (h_integrable (Phat,Qhat) h_anchor.1).2.1
    exact (hF₀.smul_measure (c := (2 : ℝ≥0∞)) (by norm_num)).mono_measure hTrain
  have hAlpha (t : ℝ) (ht : |t| ≤ a₀) : α (PF t) (QF t) =ᵐ[(trainingMarginal (PF t) : Measure (Z₁ × Z₂))] α Phat Qhat := by
    have hRaw := AEInvariantComponents.normalized_alpha_invariant_ae μ₁ μ₂ μW normG normK
      (p Phat) (q Qhat) valueα e₀ ψ
      (AEInvariantComponents.paired_bump_range_finite hm B hB signs)
      t ct hbψ (ht.trans (by linarith)) (fun s hs => (h_invariant s hs).2)
    have hOwn := actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
      (PF t) (QF t) (Definitions.affineDensity (p Phat) u.1 t) (Definitions.affineDensity (q Qhat) u.2 t) (hAd t ht)
    have hMarg := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW (PF t) (Definitions.affineDensity (p Phat) u.1 t) (hAd t ht).2.1
    have hAC : (trainingMarginal (PF t) : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂ := by
      rw [← hMarg.2.2]
      exact withDensity_absolutelyContinuous _ _
    filter_upwards [hOwn.2.2.2.2.2.filter_mono hAC.ae_le, hRaw.filter_mono hAC.ae_le] with z hz hraw
    rw [← hz]
    exact hraw
  have hγAnchor : γ Phat ∈ domain := (h_riesz (Phat,Qhat) h_anchor.1).2.1
  obtain ⟨A,B₀,hAff⟩ := Papers.GeneralFunctional.FixedKernelLowerRebased.AffineScoreComponents.target_affine_on_alpha_invariant_path (μ₁.prod μ₂) μW model p γ α νm νρ m₁ ρ domain
    h_riesz h_integrable h_affine PF QF (p Phat) u.1 (q Qhat) u.2 a₀ ha₀
    (fun t ht => (hAd t ht).1)
    (fun t ht => (feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling (PF t) (QF t) (hAd t ht).1).2.1)
    (fun t ht => (hAd t ht).2.1) (fun t ht => (hAd t ht).2.2.1)
    (fun t ht => h_score (PF t,QF t) (hAd t ht).1) (γ Phat) hγAnchor hFixed (α Phat Qhat) hAlpha
  have hAt := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK u v hu.1 hv.1 hu.2.2 hv.2.2
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hRect
  have hp00 : Definitions.twoParameterDensity (p Phat) u.1 v.1 0 0=p Phat := by funext o; simp [Definitions.twoParameterDensity]
  have hq00 : Definitions.twoParameterDensity (q Qhat) u.2 v.2 0 0=q Qhat := by funext z; simp [Definitions.twoParameterDensity]
  rw [hp00,hq00] at hAt
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hAt
  obtain ⟨δ,hδ,hSeg⟩ := hAt.2.1.2
  have hDiag := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (p Phat) (q Qhat) (q Qhat) u r δ hδ hSeg
  have hFirst : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u=0 := by
    rw [target_first_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u u hAt.1 hAt.2.1 hAt.2.1 hDiag]
    have hh := hPart.2.2.2.2 dd.1 (by left; rfl)
    exact paired_slice_first_integral_zero μ₁ Φ (p Phat) (q Qhat) dd.1 hm B hB signs hh.1 hh.2
  have hD : HasDerivAt (fun t => χ (PF t) (QF t)) 0 0 := by
    have hh := (h_targetC2 Phat Qhat (p Phat) (q Qhat) hAt.1).1 u hAt.2.1
    simpa only [hFirst] using hh
  have hConst := constant_of_local_affine_zero_derivative (fun t => χ (PF t) (QF t)) A B₀ a₀ ha₀ hAff hD
  change ∀ t : ℝ, |t| ≤ a₀ → χ (PF t) (QF t)=χ Phat Qhat
  intro t ht
  simpa only [PF,QF,signedPathLaw_time_zero] using hConst t ht

end Papers.GeneralFunctional.FixedKernelLowerRebased.AEAffineAxisComponents


-- SOURCE MODULE: AEAffineCase2FeasibilityComponents

set_option autoImplicit true
open Papers.GeneralFunctional








open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.FixedKernelLowerRebased.AEAffineCase2TestingComponents
open Case2RiskComponents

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
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


open Case1FeasibilityComponents

set_option maxHeartbeats 1000000 in
set_option linter.unusedVariables false in



/-- [The affine-score Case2 alternatives belong to the original fitted uncertainty class with the stated nuisance budgets and density-distance bounds.](goal) Use [the nuisance-radius sequences](hyp:εγ,εα), [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the vanishing nuisance radii](hyp:hvanish), [the nuisance-radius ordering condition](hyp:horder), [the target moment map](hyp:m), [measurability of the conditional mean](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the complete balanced-partition certificate](hyp:hpartition), [the curvature-dependent balancing cap](hyp:hbalance). -/
lemma case2_affine_perturbations_feasible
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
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
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)))
    (horder : Assumptions.Case2RadiusOrder εγ εα)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N))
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
          (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2 ψ ab.1 ab.2).1
          (p Phat) ≤ ENNReal.ofReal (r / 2) ∧
        densityDistance (μ₁.prod μ₂)
          (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2 ψ ab.1 ab.2).2
          (q Qhat) ≤ ENNReal.ofReal (r / 2) := by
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
  have hRect := case1_selected_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK χ e₀ e₁ ct Lχ₃ a₀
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
    (p Phat) (q Qhat) u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2 hu₀.2.1 hu₁.2.1 r ct a₀ a b ha₀ ha hb haa hbb hr4 hct4 hRect.2
  have hs : |a| ≤ ct := by rw [abs_of_nonneg ha]; linarith
  have ht : |b| ≤ ct := by rw [abs_of_nonneg hb]; linarith
  let pM := Definitions.affineDensity (p Phat) u₀.1 a
  let qM := Definitions.affineDensity (q Qhat) u₀.2 a
  let pF := Definitions.twoParameterDensity (p Phat) u₀.1 u₁.1 a b
  let qF := Definitions.twoParameterDensity (q Qhat) u₀.2 u₁.2 a b
  have hFinalAd : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model PQ.1 PQ.2 pF qF :=
    rawAlternativeLaws_admissible μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) dd.1 dd.2 ψ ct hRect.2 a b hs ht
  have hOwnA := actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
    Phat Qhat (p Phat) (q Qhat) h_anchor
  have hOwnM := actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner R S pM qM hBaseM.1
  have hOwnF := actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner PQ.1 PQ.2 pF qF hFinalAd
  let gA := rawGamma valueγ (p Phat) (q Qhat)
  let gM := rawGamma valueγ pM qM
  let gF := rawGamma valueγ pF qF
  let aA := rawAlpha valueα (p Phat) (q Qhat)
  let aM := rawAlpha valueα pM qM
  let aF := rawAlpha valueα pF qF
  have hgA : Measurable gA := hOwnA.1
  have haA : Measurable aA := hOwnA.2.1
  have hRepMarg := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW Phat (p Phat) h_anchor.2.1
  have hACa : (trainingMarginal Phat : Measure _) ≪ μ₁.prod μ₂ := by
    rw [← hRepMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hgM : AEStronglyMeasurable gM (trainingMarginal Phat : Measure _) := (hOwnM.2.2.1).mono_ac hACa
  have haM : AEStronglyMeasurable aM (trainingMarginal Phat : Measure _) := (hOwnM.2.2.2.1).mono_ac hACa
  have hgF : AEStronglyMeasurable gF (trainingMarginal Phat : Measure _) := (hOwnF.2.2.1).mono_ac hACa
  have haF : AEStronglyMeasurable aF (trainingMarginal Phat : Measure _) := (hOwnF.2.2.2.1).mono_ac hACa
  let Dg₀ := l2First (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) u₀
  let Da₀ := l2First (μ₁.prod μ₂) (rawAlpha valueα) (p Phat) (q Qhat) u₀
  let Dg₁ := l2First (μ₁.prod μ₂) (rawGamma valueγ) pM qM u₁
  let Da₁ := l2First (μ₁.prod μ₂) (rawAlpha valueα) pM qM u₁
  have hDg₀ : AEStronglyMeasurable Dg₀ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) u₀)).aestronglyMeasurable
  have hDa₀ : AEStronglyMeasurable Da₀ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawAlpha valueα) (p Phat) (q Qhat) u₀)).aestronglyMeasurable
  have hDg₁ : AEStronglyMeasurable Dg₁ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) pM qM u₁)).aestronglyMeasurable
  have hDa₁ : AEStronglyMeasurable Da₁ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawAlpha valueα) pM qM u₁)).aestronglyMeasurable
  have hBound₀ := (h_nuisanceBounds Phat Qhat (p Phat) (q Qhat) hBaseA).1 u₀ hDom₀.1
  have hBound₁ := (h_nuisanceBounds R S pM qM hBaseM).1 u₁ hDom₁.1
  have hRem₀ := h_remainder Phat Qhat (p Phat) (q Qhat) hBaseA u₀ (2*a₀) a hDom₀
  have hRem₁ := h_remainder R S pM qM hBaseM u₁ (2*a₀) b hDom₁
  have hpF : Definitions.affineDensity pM u₁.1 b = pF := by funext x; rfl
  have hqF : Definitions.affineDensity qM u₁.2 b = qF := by funext x; rfl
  rw [hpF,hqF] at hRem₁
  have hStep₀ := paired_unit_step_error (trainingMarginal Phat) gA gM aA aM Dg₀ Da₀
    hgA.aestronglyMeasurable hgM haA.aestronglyMeasurable haM hDg₀ hDa₀
    a L₁ L₂ (rawDirectionNorm μ₁ μ₂ μW normG normK u₀) hL₁.le hL₂.le ⟨ENNReal.toReal_nonneg,hu₀.2.1⟩ hBound₀ hRem₀
  have hStep₁ := paired_unit_step_error (trainingMarginal Phat) gM gF aM aF Dg₁ Da₁
    hgM hgF haM haF hDg₁ hDa₁
    b L₁ L₂ (rawDirectionNorm μ₁ μ₂ μW normG normK u₁) hL₁.le hL₂.le ⟨ENNReal.toReal_nonneg,hu₁.2.1⟩ hBound₁ hRem₁
  have haInv : aM =ᵐ[μ₁.prod μ₂] aA :=
    AEInvariantComponents.normalized_alpha_invariant_ae μ₁ μ₂ μW normG normK
      (p Phat) (q Qhat) valueα e₀ ψ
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
    have hTwo := two_step_error (trainingMarginal Phat : Measure _) gA gM gF hgA.aestronglyMeasurable hgM hgF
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
  have hDP := two_parameter_distance ((μ₁.prod μ₂).prod μW) (p Phat) u₀.1 u₁.1 hu₀.1.1 hu₁.1.1 hu₀.2.2.1 hu₁.2.2.1 a b
  have hDQ := two_parameter_distance (μ₁.prod μ₂) (q Qhat) u₀.2 u₁.2 hu₀.1.2.2.1 hu₁.1.2.2.1 hu₀.2.2.2 hu₁.2.2.2 a b
  have hDPr : densityDistance ((μ₁.prod μ₂).prod μW) pF (p Phat) ≤ ENNReal.ofReal (r/2) := by
    apply hDP.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.1]
  have hDQr : densityDistance (μ₁.prod μ₂) qF (q Qhat) ≤ ENNReal.ofReal (r/2) := by
    apply hDQ.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.1]
  have hb₀ : 0 < b₀ := h_density.2.2.1
  have hDPb : densityDistance ((μ₁.prod μ₂).prod μW) pF (p Phat) ≤ ENNReal.ofReal b₀ := by
    apply hDP.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.2.1]
  have hJoint := measure_le_twice ((μ₁.prod μ₂).prod μW) Phat PQ.1 (p Phat) pF h_density.1 hFinalAd.2.1 b₀ hb₀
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
  have hClass := fitted_membership_of_raw_errors μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
    PQ.1 PQ.2 pF qF hFinalAd gA aA hgA haA (εγ N) (εα N) hAC hGe hAe
  exact ⟨hClass,hDPr,hDQr⟩

end Papers.GeneralFunctional.FixedKernelLowerRebased.AEAffineCase2TestingComponents

-- SOURCE MODULE: AEAffineCase2GapComponents

set_option autoImplicit true
open Papers.GeneralFunctional








open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.FixedKernelLowerRebased.AEAffineCase2GapComponents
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

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in

/-- [The affine-score Case2 alternatives have the prescribed mixed-curvature product separation on the original two-step rectangle, eventually and uniformly over signs.](goal) Use [the nuisance-radius sequences](hyp:εγ,εα), [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the affine score condition](hyp:h_affine), [the source zero conditional score moment](hyp:h_score), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the vanishing nuisance radii](hyp:hvanish), [the nuisance-radius ordering condition](hyp:horder), [the target moment map](hyp:m), [measurability of the conditional mean](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the complete balanced-partition certificate](hyp:hpartition), [the curvature-dependent balancing cap](hyp:hbalance). -/
lemma case2_affine_functional_gap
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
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
    (h_affine : Assumptions.MixedBiasAffineScore ρ)
    (h_score : ∀ PQ ∈ model, Definitions.ScoreMoment PQ.1 γ ρ)
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)))
    (horder : Assumptions.Case2RadiusOrder εγ εα)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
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
  have hConstRect := oriented_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK χ e₀ e₁ (fun _ => 1) ct
    (h_rectangle (fun _ => 1) measurable_const (fun _ => by norm_num)).2
    (by simpa only [modulateRaw_one] using And.intro hcd₀ hcd₁) hI
  simp only [modulateRaw_one] at hConstRect
  have hConstDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK dd.1 dd.2 hdd.1 hdd.2.1 hn₀ hn₁
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hConstRect
  have hp00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity (p Phat) d.1 e.1 0 0=p Phat := by
    funext x; simp [Definitions.twoParameterDensity]
  have hq00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity (q Qhat) d.2 e.2 0 0=q Qhat := by
    funext x; simp [Definitions.twoParameterDensity]
  rw [hp00,hq00] at hConstDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hConstDom
  have hMixedOriginal := target_second_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
    h_representation h_dominated Phat Qhat (p Phat) (q Qhat) dd.1 dd.2 hConstDom.1 hConstDom.2.1 hConstDom.2.2.1 hConstDom.2.2.2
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
  have hRect := (case1_selected_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK χ e₀ e₁ ct Lχ₃ a₀
    hLχ₃ ha₀ hbalance (fun ψ hm hb => (h_rectangle ψ hm hb).2) Φ (hm N) (B N) (hB N) (hpartition N) signs).2
  have hDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hRect
  rw [hp00,hq00] at hDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hDom
  have hSwap := presented_rectangle_swap μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) u₀ u₁ ct hRect
  have hSwapDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK u₁ u₀ hu₁.1 hu₀.1 hu₁.2.2 hu₀.2.2
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hSwap
  rw [hp00,hq00] at hSwapDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hSwapDom
  have hPart : Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N) := hpartition N
  have hv₀ := hPart.2.2.2.2 dd.1 (by simp)
  have hv₁ := hPart.2.2.2.2 dd.2 (by simp)
  have hFirst₀ : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u₀=0 := by
    rw [target_first_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u₁ u₀ hSwapDom.1 hSwapDom.2.1 hSwapDom.2.2.1 hSwapDom.2.2.2]
    exact paired_slice_first_integral_zero μ₁ Φ (p Phat) (q Qhat) dd.1 (hm N) (B N) (hB N) signs hv₀.1 hv₀.2
  have hFirst₁ : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u₁=0 := by
    rw [target_first_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u₀ u₁ hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2]
    exact paired_slice_first_integral_zero μ₁ Φ (p Phat) (q Qhat) dd.2 (hm N) (B N) (hB N) signs hv₁.1 hv₁.2
  have hMixed : targetSecondRaw μ₁ μ₂ μW Phat Qhat χ u₀ u₁=I := by
    rw [target_second_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u₀ u₁ hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2]
    change (∫ z, sliceTargetSecond Φ (p Phat) (q Qhat) (modulateRaw ψ dd.1) (modulateRaw ψ dd.2) z ∂μ₁)=I
    simp_rw [slice_second_modulation]
    have hsq (z : Z₁) : ψ z^2=1 := PairedBumpComponents.bump_square_one (hm N) (B N) (hB N) signs z
    simp_rw [hsq,one_mul]
    exact hMixedOriginal.symm
  have hAxis := Papers.GeneralFunctional.FixedKernelLowerRebased.AEAffineAxisComponents.alpha_invariant_axis_constant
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
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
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
    (h_affine := h_affine)
    (h_score := h_score)
    (a₀ := a₀) (ha₀ := ha₀) (hcap := hcap) (hbalance := hbalance)
    (m := m N) (hm := hm N) (B := B N) (hB := hB N) (hPart := hpartition N) (signs := signs)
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
  have hPartial (s t : ℝ) (hs : s ∈ Set.Icc 0 a) (ht : t ∈ Set.Icc 0 b) := actual_target_partial_derivatives μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
    normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2 r ct a₀ s t ha₀
    (by rw [abs_of_nonneg hs.1]; exact hs.2.trans haa) (by rw [abs_of_nonneg ht.1]; exact ht.2.trans hbb) hr4 hct4 hRect χ h_targetC2
  have hCurv (s : ℝ) (hs : s ∈ Set.Icc 0 a) (t : ℝ) (ht : t ∈ Set.Icc 0 b) : I-2*Lχ₃*a₀ ≤ J s t := by
    have hh := actual_hessian_variation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2
      hu₀.2.1 hu₁.2.1 r ct a₀ s t ha₀ hs.1 ht.1 (hs.2.trans haa) (ht.2.trans hbb) hr4 hct4 hRect χ Lχ₂ Lχ₃ hLχ₃.le h_hessian
    rw [hMixed] at hh
    have hLow := (abs_le.mp hh).1
    change -(Lχ₃*(s+t)) ≤ J s t-I at hLow
    nlinarith [mul_nonneg hLχ₃.le (show 0 ≤ 2*a₀-(s+t) by linarith [hs.2,ht.2])]
  have hF00 : F 0 0=χ Phat Qhat := by simp only [F,signedTwoParameterLaw,signedPathLaw_time_zero]
  have hFaxis : F a 0=F 0 0 := by
    rw [hF00]
    simpa only [F,signedTwoParameterLaw,signedPathLaw_time_zero] using hAxis a (by rw [abs_of_nonneg ha]; exact haa)
  have hError := actual_axis_quadratic_error μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2
    hu₁.2.1 r ct a₀ b ha₀ hb hbb hr4 hct4 hRect χ Lχ₂ Lχ₃ hLχ₂.le h_targetC2 h_hessian hFirst₁
  have hErrLower : -(Lχ₂*b^2) ≤ F 0 b-F 0 0 := by
    simpa only [F,signedTwoParameterLaw,signedPathLaw_time_zero] using (abs_le.mp hError).1
  have hSmall := case1_separation_scale_bounds (εα N) (εγ N) L₁ L₂ Lχ₂ Lχ₃ I a₀ hL₁ hL₂ hLχ₂ hLχ₃.le hI ha₀ hbalance
  have hSep := separation_of_rectangle F (fun s t => deriv (F s) t) J a b I Lχ₂ Lχ₃ a₀ ha hb hI.le
    (fun s hs t ht => (hPartial s t hs ht).1.differentiableAt.hasDerivAt)
    (fun t ht s hs => (hPartial s t hs ht).2) hCurv hFaxis hErrLower hSmall.2.2.1 hSmall.2.2.2
  rw [hF00] at hSep
  exact hSep

end Papers.GeneralFunctional.FixedKernelLowerRebased.AEAffineCase2GapComponents

-- SOURCE MODULE: AEAffineCase2HellingerComponents

set_option autoImplicit true
open Papers.GeneralFunctional








open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.FixedKernelLowerRebased.AEAffineCase2TestingComponents
open Case2RiskComponents
open Case1FeasibilityComponents Case1HellingerComponents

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
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


set_option linter.unusedVariables false in
set_option maxHeartbeats 1600000 in



/-- [The original affine Case2 mixture satisfies the stated eventual Hellinger bound with the same capped amplitudes and testing-size choice.](goal) Use [the nuisance-radius sequences](hyp:εγ,εα), [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the vanishing nuisance radii](hyp:hvanish), [the nuisance-radius ordering condition](hyp:horder), [the target moment map](hyp:m), [measurability of the conditional mean](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the complete balanced-partition certificate](hyp:hpartition), [the curvature-dependent balancing cap](hyp:hbalance), [the prescribed testing-size relation](hyp:hsize). -/
lemma case2_affine_hellinger_bound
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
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
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)))
    (horder : Assumptions.Case2RadiusOrder εγ εα)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N))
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
  have hpart : Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N) := hpartition N
  have hpB := (hpart.2.2.1 (p Phat) (by simp)).2
  have hqB := (hpart.2.2.2.1 (q Qhat) (by simp)).2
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
  have hAd (signs : Fin (m N) → Bool) := case1_scaled_laws_admissible μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK χ e₀ e₁ ct Lχ₃ a₀
    hLχ₃ ha₀ hbalance (fun ψ hm hb => (h_rectangle ψ hm hb).2) Φ (hm N) (B N) (hB N) (hpartition N) signs L₁ L₂ Lχ₂ hL₁ hL₂ hLχ₂ (εα N) (εγ N) hcaps.2.2.2
  have hPRep (signs : Fin (m N) → Bool) : RepresentsDensity ((μ₁.prod μ₂).prod μW) (alternatives signs).1
      (fun x => p Phat x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1.1*d x) := by
    have heq : (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2
      (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).1 =
      (fun x => p Phat x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1.1*d x) := by
      funext x
      simp only [Definitions.Case1Alternatives,Definitions.twoParameterDensity,modulateRaw,d]
      ring
    exact heq ▸ (hAd signs).2.1
  have hQRep (signs : Fin (m N) → Bool) : RepresentsDensity (μ₁.prod μ₂) (alternatives signs).2
      (fun x => q Qhat x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1*e x) := by
    have heq : (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2
      (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).2 =
      (fun x => q Qhat x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1*e x) := by
      funext x
      simp only [Definitions.Case1Alternatives,Definitions.twoParameterDensity,modulateRaw,e]
      ring
    exact heq ▸ (hAd signs).2.2.1
  have hsz := testing_size_bounds N hN ξ h_quantile
  rw [← hsize N hN] at hsz
  have hbound := Case1HellingerComponents.heterogeneous_paired_bound ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    Phat Qhat (fun signs => (alternatives signs).1) (fun signs => (alternatives signs).2)
    (p Phat) d (q Qhat) e (fun x => x.1.1) Prod.fst (B N) (hB N) N (hm N) hsz.2.1 hsz.1
    h_density.1 h_density.2.1 (measurable_fst.comp measurable_fst) measurable_fst hd he hpB hqB hdB heB hPRep hQRep
    b₀ h_density.2.2.1 (h_density.2.2.2.2.1.mono fun _ hx => hx.1) (h_density.2.2.2.2.2.mono fun _ hx => hx.1) hdN heN
  have hδ : 0 ≤ (2*ξ-1)^2/4 := by positivity
  have hfinal := hbound.trans (ENNReal.ofReal_le_ofReal hsz.2.2.2)
  apply (ENNReal.ofReal_le_ofReal_iff hδ).mp
  exact hfinal




end Papers.GeneralFunctional.FixedKernelLowerRebased.AEAffineCase2TestingComponents

-- SOURCE MODULE: AEAffineCase2RateComponents

set_option autoImplicit true
open Papers.GeneralFunctional








open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.FixedKernelLowerRebased.AEAffineCase2RateComponents
open Case1RiskComponents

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
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in

/-- [The original affine Case2 experiment has the nuisance-error-product plus inverse-square-root sample minimax lower bound under the same radius floor and ordering regime.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the affine score condition](hyp:h_affine), [the source zero conditional score moment](hyp:h_score). -/
lemma case2_affine_product_rate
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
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

    (h_affine : Assumptions.MixedBiasAffineScore ρ)
    (h_score : ∀ PQ ∈ model, Definitions.ScoreMoment PQ.1 γ ρ)
    : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα →
      Assumptions.Case2RadiusOrder εγ εα →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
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
  have hRect := Case1FeasibilityComponents.oriented_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK χ e₀ e₁ (fun _ => 1) ct
    (h_rectangle (fun _ => 1) measurable_const (fun _ => by norm_num)).2
    (by simpa only [Case1GapComponents.modulateRaw_one] using And.intro hcd₀ hcd₁) hI
  simp only [Case1GapComponents.modulateRaw_one] at hRect
  have hDom := Case1GapComponents.actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK dd.1 dd.2 hdd.1 hdd.2.1 hn₀ hn₁
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hRect
  have hp00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity (p Phat) d.1 e.1 0 0=p Phat := by funext x; simp [Definitions.twoParameterDensity]
  have hq00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity (q Qhat) d.2 e.2 0 0=q Qhat := by funext x; simp [Definitions.twoParameterDensity]
  rw [hp00,hq00] at hDom
  simp only [signedTwoParameterLaw,Case1GapComponents.signedPathLaw_time_zero] at hDom
  have hSwap := Case1FeasibilityComponents.presented_rectangle_swap μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) dd.1 dd.2 ct hRect
  have hSwapDom := Case1GapComponents.actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK dd.2 dd.1 hdd.2.1 hdd.1 hn₁ hn₀
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hSwap
  rw [hp00,hq00] at hSwapDom
  simp only [signedTwoParameterLaw,Case1GapComponents.signedPathLaw_time_zero] at hSwapDom
  have hv₀ := slice_first_integrable_of_dominated μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ h_dominated
    Phat Qhat (p Phat) (q Qhat) dd.2 dd.1 hSwapDom.1 hSwapDom.2.1 hSwapDom.2.2.1 hSwapDom.2.2.2
  have hv₁ := slice_first_integrable_of_dominated μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ h_dominated
    Phat Qhat (p Phat) (q Qhat) dd.1 dd.2 hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2
  have hpInt := DensityPresentationComponents.represented_density_integrable ((μ₁.prod μ₂).prod μW) Phat (p Phat) h_anchor.2.1
  have hqInt := DensityPresentationComponents.represented_density_integrable (μ₁.prod μ₂) Qhat (q Qhat) h_anchor.2.2.1
  let k := fun N : ℕ => ⌈Real.logb 2 (max (2*(N : ℝ)) (2*Real.exp 1*(N : ℝ)^2/((2*ξ-1)^2/4)))⌉₊
  let m := fun N => 2^(k N)
  have hm : ∀ N, 0 < m N := fun N => Nat.pow_pos (by norm_num)
  have hParts : ∀ N, ∃ B : Fin (m N) × Bool → Set Z₁, Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 B := fun N =>
    selected_partition_from_integrable_weights μ₁ μ₂ μW h_nontrivial (p Phat) (q Qhat) Φ dd.1 dd.2 hpInt hqInt
      hdd.1.2.1 hdd.2.1.2.1 hdd.1.2.2.2.1 hdd.2.1.2.2.2.1 hv₀ hv₁ (k N)
  choose B hPart using hParts
  have hB : ∀ N, Definitions.IsPairedPartition (B N) := fun N => (hPart N).2.1
  have hsize : ∀ N, ∀ hN : 0 < N, m N=(Definitions.TestingParameters N hN ξ h_quantile).2.1 := by intro N hN; rfl
  obtain ⟨K,hK,hScale⟩ := case1_scale_product_rate L₁ L₂ Lχ₂ I a₀ hL₁ hL₂ hLχ₂ hI ha₀
  obtain ⟨Cp,hCp,hParam⟩ := ParametricRateComponents.parametric_rootn_convex
    (h_anchor := h_anchor) (h_normG := h_normG) (h_normK := h_normK) (h_convex := h_convex)
    (h_density := ⟨b₀,b₁,h_density⟩) (h_neighborhood := h_neighborhood) (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds) (h_remainder := h_remainder) (h_change := h_change) (h_targetC2 := h_targetC2)
    (h_hessian := h_hessian) (h_parametric := ⟨dc,h_parametric⟩) (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant) (h_owner := h_owner)
  let Cnp := I*K/8
  let C := min Cnp Cp/2
  have hCnp : 0 < Cnp := div_pos (mul_pos hI hK) (by norm_num)
  have hC : 0 < C := div_pos (lt_min hCnp hCp) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro εγ εα hReg hOrder
  have hVanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) := ⟨hReg.2.1,hReg.2.2.1⟩
  obtain ⟨Nprod,hProd⟩ := hScale εα εγ hReg.2.1 (fun N => (hOrder N).le)
  obtain ⟨Np,hParamN⟩ := hParam εγ εα (example_floor_for_parametric cmin εγ εα hReg)
  obtain ⟨Nf,hFeas⟩ := Papers.GeneralFunctional.FixedKernelLowerRebased.AEAffineCase2TestingComponents.case2_affine_perturbations_feasible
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
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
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
  obtain ⟨Nh,hHell⟩ := Papers.GeneralFunctional.FixedKernelLowerRebased.AEAffineCase2TestingComponents.case2_affine_hellinger_bound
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
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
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
    (m := m) (hm := hm) (B := B) (hB := hB) (hpartition := hPart) (hbalance := hbalance) (hsize := hsize)
  obtain ⟨Ng,hGap⟩ := Papers.GeneralFunctional.FixedKernelLowerRebased.AEAffineCase2GapComponents.case2_affine_functional_gap
    (h_affine := h_affine) (h_score := h_score)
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
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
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
  let N₀ := max Nf (max Nh (max Ng (max Nprod Np)))
  refine ⟨N₀,?_⟩
  intro N hNN hN
  have hNBounds : Nf ≤ N ∧ Nh ≤ N ∧ Ng ≤ N ∧ Nprod ≤ N ∧ Np ≤ N := by simpa only [N₀,max_le_iff] using hNN
  let ab := Definitions.Case1Scales (εα N) (εγ N) L₁ L₂ Lχ₂ I a₀
  let alternatives := fun signs => rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2
    (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) ab.1 ab.2
  let classN := fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)
  have hMeas := h_owner.selected_measurable Phat Qhat h_anchor
  have hAnchor : (Phat,Qhat) ∈ classN := by
    refine ⟨h_anchor.1,hMeas.1,hMeas.2,hMeas.1,hMeas.2,?_,?_⟩ <;> simp [l2Error]
  have hAlt : ∀ signs, alternatives signs ∈ classN := fun signs => (hFeas N hNBounds.1 signs).1
  let π : ProbabilityMeasure (Fin (m N) → Bool) := ⟨(PMF.uniformOfFintype (Fin (m N) → Bool)).toMeasure,by infer_instance⟩
  have hH : Causalean.Stat.Minimax.hellingerSqMeasure (jointSampleLaw Phat Qhat N)
      ((π : Measure (Fin (m N) → Bool)).bind (fun signs => jointSampleLaw (alternatives signs).1 (alternatives signs).2 N)) ≤ (2*ξ-1)^2/4 :=
    hHell N hNBounds.2.1 hN
  have hRiskN := cs_risk_ge_of_full_joint_mixture χ N hN ξ h_quantile classN Phat Qhat hAnchor alternatives hAlt π (I*ab.1*ab.2/8)
    (fun signs => by have hg := hGap N hNBounds.2.2.1 signs; linarith) hH
  have hProduct := hProd N hNBounds.2.2.2.1
  have hReal : Cnp*(εγ N : ℝ)*(εα N : ℝ) ≤ I*ab.1*ab.2/8 := by
    have hmul := mul_le_mul_of_nonneg_left hProduct (show 0 ≤ I/8 by positivity)
    calc
      _ = (I/8)*(K*(εα N : ℝ)*(εγ N : ℝ)) := by dsimp only [Cnp]; ring
      _ ≤ (I/8)*(ab.1*ab.2) := hmul
      _ = _ := by ring
  have hRiskProd := (ENNReal.ofReal_le_ofReal hReal).trans hRiskN
  have hRiskParam := hParamN N hNBounds.2.2.2.2 hN
  let u := (εγ N : ℝ)*(εα N : ℝ)
  let v := (Real.sqrt (N : ℝ))⁻¹
  have hu : 0 ≤ u := mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  have hv : 0 ≤ v := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hCombination := combine_product_and_rootn Cnp Cp u v hu hv
  have hSup : max (ENNReal.ofReal (Cnp*u)) (ENNReal.ofReal (Cp*v)) ≤
      Definitions.CsMinimaxRisk χ N hN ξ ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩ classN :=
    max_le (by simpa only [u,mul_assoc] using hRiskProd) (by simpa only [v,div_eq_mul_inv] using hRiskParam)
  change ENNReal.ofReal (C*(u+v)) ≤ _
  apply (ENNReal.ofReal_le_ofReal hCombination).trans
  rw [ENNReal.ofReal_max]
  exact hSup

end Papers.GeneralFunctional.FixedKernelLowerRebased.AEAffineCase2RateComponents






-- SOURCE MODULE: AEMixedBias

set_option autoImplicit true
open Papers.GeneralFunctional








open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.FixedKernelLowerRebased
open MainRateComponents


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

set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in

/-- [The full anchored-class lower rate is the product of both nuisance-error radii plus the inverse-square-root sample term, with the original target, candidate norms, vanishing/floor regimes and uniform constant order. The supplying Riesz conditions use the actual fixed source kernel and the same selected L2 nuisance classes.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the common centered feasible source directions](hyp:h_directions), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the affine score condition](hyp:h_affine), [the source zero conditional score moment](hyp:h_score). -/
theorem MainMixedBiasAE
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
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
    (h_directions : Assumptions.MainDirectionsWithAE μ₁ μ₂ μW M model Phat Qhat p q
      (p Phat) (q Qhat) normG normK χ valueγ valueα true false)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_affine : Assumptions.MixedBiasAffineScore ρ)
    (h_score : ∀ PQ ∈ model, Definitions.ScoreMoment PQ.1 γ ρ)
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
  obtain ⟨d₀,d₁,e₀,e₁,dc,ct',hct,hDir,hInv,hRect,hCurv,hParam,hMod,hPure⟩ :=
    Assumptions.main_directions_bounded_radius_ae μ₁ μ₂ μW M model Phat Qhat p q (p Phat) (q Qhat)
      normG normK χ valueγ valueα true false h_directions ct h_neighborhood.2.1
  have hNeighborhood : Assumptions.RegularityNeighborhood r ct' L₁ L₂ Lχ₂ Lχ₃ :=
    ⟨h_neighborhood.1,hDir.1,h_neighborhood.2.2⟩
  have hTaylor := nuisance_taylor_shrink_ct μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r ct' ct
    Phat valueγ valueα L₂ hct h_remainder
  have hChange := first_change_shrink_ct μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r ct' ct
    Phat valueγ valueα L₁ hct h_change
  have hHessian := target_hessian_shrink_ct μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r ct' ct
    χ Lχ₂ Lχ₃ hct h_hessian
  obtain ⟨C₁,hC₁,hRate₁⟩ := Case1AsymptoticSeparationAE
    (h_anchor := h_anchor)
    (h_normG := h_normG)
    (h_normK := h_normK)
    (h_normModG := h_normModG)
    (h_normModK := h_normModK)
    (h_density := hD)
    (h_neighborhood := hNeighborhood)
    (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds)
    (h_remainder := hTaylor)
    (h_change := hChange)
    (h_targetC2 := h_targetC2)
    (h_hessian := hHessian)
    (h_nontrivial := h_nontrivial)
    (h_convex := h_convex)
    (h_slice := h_slice)
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
    (h_representation := h_representation)
    (h_dominated := h_dominated)
    (h_directions := hDir)
    (h_invariant := hInv)
    (h_rectangle := hRect)
    (h_mixed := hCurv)
    (h_parametric := hParam)
    (h_owner := h_owner)
    (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant)
    (h_modulation := hMod rfl)
  obtain ⟨C₂,hC₂,hRate₂⟩ := Papers.GeneralFunctional.FixedKernelLowerRebased.AEAffineCase2RateComponents.case2_affine_product_rate (cmin := cmin/2)
    (h_affine := h_affine) (h_score := h_score)
    (h_anchor := h_anchor)
    (h_normG := h_normG)
    (h_normK := h_normK)
    (h_normModG := h_normModG)
    (h_normModK := h_normModK)
    (h_density := hD)
    (h_neighborhood := hNeighborhood)
    (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds)
    (h_remainder := hTaylor)
    (h_change := hChange)
    (h_targetC2 := h_targetC2)
    (h_hessian := hHessian)
    (h_nontrivial := h_nontrivial)
    (h_convex := h_convex)
    (h_slice := h_slice)
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
    (h_representation := h_representation)
    (h_dominated := h_dominated)
    (h_directions := hDir)
    (h_invariant := hInv)
    (h_rectangle := hRect)
    (h_mixed := hCurv)
    (h_parametric := hParam)
    (h_owner := h_owner)
    (h_quantile := h_quantile)
    (h_floorConstant := half_pos h_floorConstant)
    (h_modulation := hMod rfl)
  let C := min C₁ C₂/4
  have hC : 0 < C := div_pos (lt_min hC₁ hC₂) (by norm_num)
  refine ⟨ct',hDir.1,C,hC,?_⟩
  intro εγ εα hV hF
  obtain ⟨hReg₁,hOrder₁⟩ := clipped_case1_regime cmin εγ εα hV hF
  obtain ⟨N₁,hN₁⟩ := hRate₁ (fun N => min (εγ N) (εα N)) εα hReg₁ hOrder₁
  obtain ⟨cut,g₂,a₂,hReg₂,hOrder₂,hMatch⟩ := AffineRateComponents.strict_case2_product_regime cmin εγ εα hV hF
  obtain ⟨N₂,hN₂⟩ := hRate₂ g₂ a₂ hReg₂ hOrder₂
  refine ⟨max N₁ (max N₂ cut),?_⟩
  intro N hNN hN
  have hNB : N₁ ≤ N ∧ N₂ ≤ N ∧ cut ≤ N := by simpa only [max_le_iff] using hNN
  let classN := fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)
  have hSub₁ := fitted_class_mono model γ α (γ Phat) (α Phat Qhat)
    (min (εγ N) (εα N)) (εα N) (εγ N) (εα N) (min_le_left _ _) le_rfl
  have hRisk₁ := (hN₁ N hNB.1 hN).trans (cs_minimax_mono_class χ N hN ξ
    ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩ _ classN hSub₁)
  have hMatchN := hMatch N hNB.2.2
  have hSub₂ := fitted_class_mono model γ α (γ Phat) (α Phat Qhat)
    (g₂ N) (a₂ N) (εγ N) (εα N) (le_of_eq hMatchN.1) (hMatchN.2.le.trans (min_le_left _ _))
  have hRisk₂ := (hN₂ N hNB.2.1 hN).trans (cs_minimax_mono_class χ N hN ξ
    ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩ _ classN hSub₂)
  rw [hMatchN.1,hMatchN.2] at hRisk₂
  let w := (Real.sqrt (N : ℝ))⁻¹
  have hw : 0 ≤ w := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hMerge := AffineRateComponents.merge_affine_product_rates C₁ C₂ (εγ N : ℝ) (εα N : ℝ) w hC₁.le hC₂.le
    (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) hw
  have hSup : max (ENNReal.ofReal (C₁*(min (εγ N : ℝ) (εα N : ℝ)*(εα N : ℝ)+w)))
      (ENNReal.ofReal (C₂*((εγ N : ℝ)*min (εα N : ℝ) ((εγ N : ℝ)/2)+w))) ≤
      Definitions.CsMinimaxRisk χ N hN ξ ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩ classN :=
    max_le (by simpa only [NNReal.coe_min,w] using hRisk₁) (by simpa only [w,NNReal.coe_min,NNReal.coe_div,NNReal.coe_ofNat] using hRisk₂)
  change ENNReal.ofReal (C*((εγ N : ℝ)*(εα N : ℝ)+w)) ≤ _
  apply (ENNReal.ofReal_le_ofReal hMerge).trans
  rw [ENNReal.ofReal_max]
  exact hSup

end Papers.GeneralFunctional.FixedKernelLowerRebased


-- SOURCE MODULE: AEMain

set_option autoImplicit true
open Papers.GeneralFunctional








open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.FixedKernelLowerRebased
open MainRateComponents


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

set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in




/-- [The full non-affine anchored-class lower rate contains the mixed product, squared regression radius and inverse-square-root sample terms, retaining the original target, class, error norms and eventual sequence regime. The supplying Riesz conditions use the actual fixed source kernel and the same selected L2 nuisance classes.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the common centered feasible source directions](hyp:h_directions), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant). -/
theorem MainAE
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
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
    (h_directions : Assumptions.MainDirectionsWithAE μ₁ μ₂ μW M model Phat Qhat p q
      (p Phat) (q Qhat) normG normK χ valueγ valueα true true)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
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
  obtain ⟨d₀,d₁,e₀,e₁,dc,ct',hct,hDir,hInv,hRect,hCurv,hParam,hMod,hPure⟩ :=
    Assumptions.main_directions_bounded_radius_ae μ₁ μ₂ μW M model Phat Qhat p q (p Phat) (q Qhat)
      normG normK χ valueγ valueα true true h_directions ct h_neighborhood.2.1
  have hNeighborhood : Assumptions.RegularityNeighborhood r ct' L₁ L₂ Lχ₂ Lχ₃ :=
    ⟨h_neighborhood.1,hDir.1,h_neighborhood.2.2⟩
  have hTaylor := nuisance_taylor_shrink_ct μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r ct' ct
    Phat valueγ valueα L₂ hct h_remainder
  have hChange := first_change_shrink_ct μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r ct' ct
    Phat valueγ valueα L₁ hct h_change
  have hHessian := target_hessian_shrink_ct μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r ct' ct
    χ Lχ₂ Lχ₃ hct h_hessian
  obtain ⟨C₁,hC₁,hRate₁⟩ := Case1AsymptoticSeparationAE
    (h_anchor := h_anchor)
    (h_normG := h_normG)
    (h_normK := h_normK)
    (h_normModG := h_normModG)
    (h_normModK := h_normModK)
    (h_density := hD)
    (h_neighborhood := hNeighborhood)
    (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds)
    (h_remainder := hTaylor)
    (h_change := hChange)
    (h_targetC2 := h_targetC2)
    (h_hessian := hHessian)
    (h_nontrivial := h_nontrivial)
    (h_convex := h_convex)
    (h_slice := h_slice)
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
    (h_representation := h_representation)
    (h_dominated := h_dominated)
    (h_directions := hDir)
    (h_invariant := hInv)
    (h_rectangle := hRect)
    (h_mixed := hCurv)
    (h_parametric := hParam)
    (h_owner := h_owner)
    (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant)
    (h_modulation := hMod rfl)
  obtain ⟨C₂,hC₂,hRate₂⟩ := Case2AsymptoticSeparationAE (cmin := cmin/2)
    (h_anchor := h_anchor)
    (h_normG := h_normG)
    (h_normK := h_normK)
    (h_normModG := h_normModG)
    (h_normModK := h_normModK)
    (h_density := hD)
    (h_neighborhood := hNeighborhood)
    (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds)
    (h_remainder := hTaylor)
    (h_change := hChange)
    (h_targetC2 := h_targetC2)
    (h_hessian := hHessian)
    (h_nontrivial := h_nontrivial)
    (h_convex := h_convex)
    (h_slice := h_slice)
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
    (h_representation := h_representation)
    (h_dominated := h_dominated)
    (h_directions := hDir)
    (h_invariant := hInv)
    (h_rectangle := hRect)
    (h_mixed := hCurv)
    (h_parametric := hParam)
    (h_owner := h_owner)
    (h_quantile := h_quantile)
    (h_floorConstant := half_pos h_floorConstant)
    (h_modulation := hMod rfl)
    (hpure := hPure rfl)
  let C := min C₁ C₂/4
  have hC : 0 < C := div_pos (lt_min hC₁ hC₂) (by norm_num)
  refine ⟨ct',hDir.1,C,hC,?_⟩
  intro εγ εα hV hF
  obtain ⟨hReg₁,hOrder₁⟩ := clipped_case1_regime cmin εγ εα hV hF
  obtain ⟨N₁,hN₁⟩ := hRate₁ (fun N => min (εγ N) (εα N)) εα hReg₁ hOrder₁
  obtain ⟨cut,g₂,a₂,hReg₂,hOrder₂,hMatch⟩ := strict_case2_regime cmin εγ εα hV hF
  obtain ⟨N₂,hN₂⟩ := hRate₂ g₂ a₂ hReg₂ hOrder₂
  refine ⟨max N₁ (max N₂ cut),?_⟩
  intro N hNN hN
  have hNB : N₁ ≤ N ∧ N₂ ≤ N ∧ cut ≤ N := by simpa only [max_le_iff] using hNN
  let classN := fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)
  have hSub₁ := fitted_class_mono model γ α (γ Phat) (α Phat Qhat)
    (min (εγ N) (εα N)) (εα N) (εγ N) (εα N) (min_le_left _ _) le_rfl
  have hRisk₁ := (hN₁ N hNB.1 hN).trans (cs_minimax_mono_class χ N hN ξ
    ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩ _ classN hSub₁)
  have hMatchN := hMatch N hNB.2.2
  have hSub₂ := fitted_class_mono model γ α (γ Phat) (α Phat Qhat)
    (g₂ N) (a₂ N) (εγ N) (εα N) (le_of_eq hMatchN.1) hMatchN.2
  have hRisk₂ := (hN₂ N hNB.2.1 hN).trans (cs_minimax_mono_class χ N hN ξ
    ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩ _ classN hSub₂)
  rw [hMatchN.1] at hRisk₂
  let w := (Real.sqrt (N : ℝ))⁻¹
  have hw : 0 ≤ w := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hMerge := merge_clipped_rates C₁ C₂ (εγ N : ℝ) (εα N : ℝ) w hC₁.le hC₂.le
    (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) hw
  have hSup : max (ENNReal.ofReal (C₁*(min (εγ N : ℝ) (εα N : ℝ)*(εα N : ℝ)+w)))
      (ENNReal.ofReal (C₂*((εγ N : ℝ)^2+w))) ≤
      Definitions.CsMinimaxRisk χ N hN ξ ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩ classN :=
    max_le (by simpa only [NNReal.coe_min,w] using hRisk₁) (by simpa only [w] using hRisk₂)
  change ENNReal.ofReal (C*((εγ N : ℝ)*(εα N : ℝ)+(εγ N : ℝ)^2+w)) ≤ _
  apply (ENNReal.ofReal_le_ofReal hMerge).trans
  rw [ENNReal.ofReal_max]
  exact hSup

end Papers.GeneralFunctional.FixedKernelLowerRebased


-- SOURCE MODULE: LawMixedBias

set_option autoImplicit true
open Papers.GeneralFunctional








open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.FixedKernelLowerRebased
open MainRateComponents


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

set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in




/-- [The full anchored-class lower rate is the product of both nuisance-error radii plus the inverse-square-root sample term, with the original target, candidate norms, vanishing/floor regimes and uniform constant order. The supplying Riesz conditions use the actual fixed source kernel and the same selected L2 nuisance classes.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the common centered feasible source directions](hyp:h_directions), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the affine score condition](hyp:h_affine), [the source zero conditional score moment](hyp:h_score). -/
theorem SourceMainMixedBiasLaw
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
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
    (h_directions : Assumptions.MainDirectionsWithLaw μ₁ μ₂ μW M model Phat Qhat p q
      (p Phat) (q Qhat) normG normK χ γClass αClass true false)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_affine : Assumptions.MixedBiasAffineScore ρ)
    (h_score : ∀ PQ ∈ model, Definitions.ScoreMoment PQ.1 γ ρ)
    : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainMixedBiasToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  have hDirectionsAE := (Assumptions.law_main_directions_iff_ae
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M)
    (Phat := Phat) (Qhat := Qhat) (p := p) (q := q)
    (normG := normG) (normK := normK) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα)
    («model» := model) (phat := p Phat) (qhat := q Qhat) («χ» := χ)
    (modulated := true) (quadratic := false) h_anchor h_owner).mp h_directions
  exact MainMixedBiasAE
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW)
    (M := M) (p := p) (q := q)
    (coupling := coupling) (Phat := Phat) (Qhat := Qhat)
    (normG := normG) (normK := normK) (m₁ := m₁)
    (ρ := ρ) (νm := νm) (νρ := νρ)
    (domain := domain) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ)
    (valueα := valueα) (Φ := Φ) (r := r)
    (ct := ct) (L₁ := L₁) (L₂ := L₂)
    (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin)
    (ξ := ξ) (h_anchor := h_anchor) (h_normG := h_normG)
    (h_normK := h_normK) (h_normModG := h_normModG) (h_normModK := h_normModK)
    (h_density := h_density) (h_nontrivial := h_nontrivial) (h_convex := h_convex)
    (h_slice := h_slice) (h_riesz := h_riesz) (h_integrable := h_integrable)
    (h_representation := h_representation) (h_dominated := h_dominated) (h_neighborhood := h_neighborhood)
    (h_nuisanceC2 := h_nuisanceC2) (h_nuisanceBounds := h_nuisanceBounds) (h_remainder := h_remainder)
    (h_change := h_change) (h_targetC2 := h_targetC2) (h_hessian := h_hessian)
    (h_directions := hDirectionsAE) (h_owner := h_owner) (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant) (h_affine := h_affine) (h_score := h_score)

end Papers.GeneralFunctional.FixedKernelLowerRebased


-- SOURCE MODULE: LawMain

set_option autoImplicit true
open Papers.GeneralFunctional








open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.FixedKernelLowerRebased
open MainRateComponents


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

set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in







/-- [The full non-affine anchored-class lower rate contains the mixed product, squared regression radius and inverse-square-root sample terms, retaining the original target, class, error norms and eventual sequence regime. The supplying Riesz conditions use the actual fixed source kernel and the same selected L2 nuisance classes.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the common centered feasible source directions](hyp:h_directions), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant). -/
theorem SourceMainLaw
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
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
    (h_directions : Assumptions.MainDirectionsWithLaw μ₁ μ₂ μW M model Phat Qhat p q
      (p Phat) (q Qhat) normG normK χ γClass αClass true true)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  have hDirectionsAE := (Assumptions.law_main_directions_iff_ae
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M)
    (Phat := Phat) (Qhat := Qhat) (p := p) (q := q)
    (normG := normG) (normK := normK) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα)
    («model» := model) (phat := p Phat) (qhat := q Qhat) («χ» := χ)
    (modulated := true) (quadratic := true) h_anchor h_owner).mp h_directions
  exact MainAE
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW)
    (M := M) (p := p) (q := q)
    (coupling := coupling) (Phat := Phat) (Qhat := Qhat)
    (normG := normG) (normK := normK) (m₁ := m₁)
    (ρ := ρ) (νm := νm) (νρ := νρ)
    (domain := domain) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ)
    (valueα := valueα) (Φ := Φ) (r := r)
    (ct := ct) (L₁ := L₁) (L₂ := L₂)
    (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin)
    (ξ := ξ) (h_anchor := h_anchor) (h_normG := h_normG)
    (h_normK := h_normK) (h_normModG := h_normModG) (h_normModK := h_normModK)
    (h_density := h_density) (h_nontrivial := h_nontrivial) (h_convex := h_convex)
    (h_slice := h_slice) (h_riesz := h_riesz) (h_integrable := h_integrable)
    (h_representation := h_representation) (h_dominated := h_dominated) (h_neighborhood := h_neighborhood)
    (h_nuisanceC2 := h_nuisanceC2) (h_nuisanceBounds := h_nuisanceBounds) (h_remainder := h_remainder)
    (h_change := h_change) (h_targetC2 := h_targetC2) (h_hessian := h_hessian)
    (h_directions := hDirectionsAE) (h_owner := h_owner) (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant)

end Papers.GeneralFunctional.FixedKernelLowerRebased


end LowerComposePart4

-- VERIFIED COMPOSITION INPUT formalization/checks/fixed_kernel_lower_consumer_audit/PublicFixedKernelLowerWrappers.historical.fragment.lean
section LowerComposePart5
/-! public SOURCE wrappers. κ(P) is ONE given family before target
law and error-sequence choices. The per-model-pair existential kernel input is
strictly INTERNAL and receives that same supplied κ(P) through a proved data
conversion; no source node tags are attached to either layer here. -/
open Papers.GeneralFunctional








open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.FixedKernelLowerPublicSource
open MainRateComponents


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

set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in




/-- [The full anchored-class lower rate is the product of both nuisance-error radii plus the inverse-square-root sample term, with the original target, candidate norms, vanishing/floor regimes and uniform constant order. The supplying Riesz conditions use the actual fixed source kernel and the same selected L2 nuisance classes.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the common centered feasible source directions](hyp:h_directions), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the affine score condition](hyp:h_affine), [the source zero conditional score moment](hyp:h_score). -/
theorem SourceMainMixedBiasLaw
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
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
    (h_directions : Assumptions.MainDirectionsWithLaw μ₁ μ₂ μW M model Phat Qhat p q
      (p Phat) (q Qhat) normG normK χ γClass αClass true false)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_affine : Assumptions.MixedBiasAffineScore ρ)
    (h_score : ∀ PQ ∈ model, Definitions.ScoreMoment PQ.1 γ ρ)
    : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainMixedBiasToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N))  := by
  have hLowerRiesz := Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.fixed_source_riesz_to_lower
    μW model p κ γ α νm νρ m₁ ρ domain h_riesz
  exact Papers.GeneralFunctional.FixedKernelLowerRebased.SourceMainMixedBiasLaw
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
    (h_anchor := h_anchor)
    (h_normG := h_normG)
    (h_normK := h_normK)
    (h_normModG := h_normModG)
    (h_normModK := h_normModK)
    (h_density := h_density)
    (h_nontrivial := h_nontrivial)
    (h_convex := h_convex)
    (h_slice := h_slice)
    (h_riesz := hLowerRiesz)
    (h_integrable := h_integrable)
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
    (h_affine := h_affine)
    (h_score := h_score)

end Papers.GeneralFunctional.FixedKernelLowerPublicSource








open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.FixedKernelLowerPublicSource
open MainRateComponents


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

set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in







/-- [The full non-affine anchored-class lower rate contains the mixed product, squared regression radius and inverse-square-root sample terms, retaining the original target, class, error norms and eventual sequence regime. The supplying Riesz conditions use the actual fixed source kernel and the same selected L2 nuisance classes.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the common centered feasible source directions](hyp:h_directions), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant). -/
theorem SourceMainLaw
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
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
    (h_directions : Assumptions.MainDirectionsWithLaw μ₁ μ₂ μW M model Phat Qhat p q
      (p Phat) (q Qhat) normG normK χ γClass αClass true true)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N))  := by
  have hLowerRiesz := Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.fixed_source_riesz_to_lower
    μW model p κ γ α νm νρ m₁ ρ domain h_riesz
  exact Papers.GeneralFunctional.FixedKernelLowerRebased.SourceMainLaw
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
    (h_anchor := h_anchor)
    (h_normG := h_normG)
    (h_normK := h_normK)
    (h_normModG := h_normModG)
    (h_normModK := h_normModK)
    (h_density := h_density)
    (h_nontrivial := h_nontrivial)
    (h_convex := h_convex)
    (h_slice := h_slice)
    (h_riesz := hLowerRiesz)
    (h_integrable := h_integrable)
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

end Papers.GeneralFunctional.FixedKernelLowerPublicSource


end LowerComposePart5

