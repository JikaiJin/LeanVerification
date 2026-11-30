module

public import Papers.GeneralFunctional.Helpers.Representation
public import Papers.GeneralFunctional.TargetDifferentialComponents
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Riesz objects for the actual target moment

The source-tied constructors reuse the existing Riesz and weighted quotient
operators. The certificate records the target law, integrated map and dense
function domain, including genuine integrability and zero functionals.
Source: `sections/main/first-order-debiasing-general.tex:10–37` and
`sections/main/structure-agnostic-general.tex:226–236`.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.GeneralFunctional.RieszMomentComponents.Formula

/-- For a [training law](hyp:P) and a [bounded linear functional on its population L2 space](hyp:extension), let a [representer function](hyp:nu) have [finite L2 norm](hyp:hNu). If [its population pairing equals that functional on every L2 vector](hyp:hRep), [the fixed chosen Riesz vector is its L2 class](goal). The conclusion identifies vectors in the actual training-marginal space. -/
lemma chosen_riesz_class_eq {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (extension : StrongDual ℝ (PopulationL2 P))
    (nu : Z → ℝ) (hNu : MemLp nu 2 (trainingMarginal P : Measure Z))
    (hRep : ∀ v : PopulationL2 P, extension v =
      ∫ z, (v : Z → ℝ) z * nu z ∂(trainingMarginal P : Measure Z)) :
    Definitions.RieszRepresenter P extension = hNu.toLp nu := by
  have hMap : (InnerProductSpace.toDual ℝ (PopulationL2 P)) (hNu.toLp nu) = extension := by
    ext v
    rw [InnerProductSpace.toDual_apply_apply,L2.inner_def,hRep v]
    apply integral_congr_ae
    filter_upwards [hNu.coeFn_toLp] with z hz
    simp [hz,mul_comm]
  unfold Definitions.RieszRepresenter
  rw [← hMap]
  exact (InnerProductSpace.toDual ℝ (PopulationL2 P)).symm_apply_apply _

/-- For a [training law](hyp:P), a [bounded population L2 functional](hyp:extension), and a [function](hyp:nu) with [L2 membership](hyp:hNu), suppose [all L2 pairings represent that functional](hyp:hRep). [The function selected by the fixed Riesz constructor agrees with nu almost everywhere](goal) under the training covariate marginal. The statement concerns versions of the same L2 class. -/
lemma chosen_riesz_ae {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (extension : StrongDual ℝ (PopulationL2 P))
    (nu : Z → ℝ) (hNu : MemLp nu 2 (trainingMarginal P : Measure Z))
    (hRep : ∀ v : PopulationL2 P, extension v =
      ∫ z, (v : Z → ℝ) z * nu z ∂(trainingMarginal P : Measure Z)) :
    (Definitions.RieszRepresenter P extension : Z → ℝ) =ᵐ[(trainingMarginal P : Measure Z)] nu := by
  rw [chosen_riesz_class_eq P extension nu hNu hRep]
  exact hNu.coeFn_toLp

/-- Fix a [training law](hyp:P), an [outcome reference](hyp:μW), a [joint input function](hyp:p), a [score](hyp:ρ), and a [nuisance function](hyp:γ). If a [derivative version](hyp:νρ) [agrees almost everywhere with the fixed conditional-score derivative](hyp:hRho) and [does not vanish almost everywhere](hyp:hNonzero), [the computed derivative also does not vanish almost everywhere](goal). All almost-everywhere statements use the actual training covariate marginal. -/
lemma actual_derivative_nonzero {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (μW : Measure W) (p : Z × W → ℝ)
    (ρ : Z × W → ℝ → ℝ) (γ νρ : Z → ℝ)
    (hRho : νρ =ᵐ[(trainingMarginal P : Measure Z)] conditionalScoreDerivative μW p ρ γ)
    (hNonzero : ∀ᵐ z ∂(trainingMarginal P : Measure Z), νρ z ≠ 0) :
    ∀ᵐ z ∂(trainingMarginal P : Measure Z), conditionalScoreDerivative μW p ρ γ z ≠ 0 := by
  filter_upwards [hRho,hNonzero] with z hz hn
  rwa [← hz]

/-- For a [training law](hyp:P), [covariate](hyp:μZ) and [outcome](hyp:μW) references, let [the joint density](hyp:p) [represent that law](hyp:hp). A [bounded population L2 functional](hyp:extension) has a [representer](hyp:νm) with [L2 membership](hyp:hNu) and [the full population pairing identity](hyp:hRep). For the [score](hyp:ρ) and [nuisance](hyp:γ), assume a [derivative version](hyp:νρ) [agrees with the computed derivative](hyp:hRho), the [auxiliary weight](hyp:α) [equals the negative quotient almost everywhere](hyp:hAlpha), and [the computed derivative is nonzero almost everywhere](hyp:hn). [Both components of the fixed weighted constructor agree with the certified functions almost everywhere](goal) under the training marginal. -/
lemma chosen_weighted_riesz_ae {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (μZ : Measure Z) (μW : Measure W)
    (p : Z × W → ℝ) (hp : RepresentsDensity (μZ.prod μW) P p)
    (extension : StrongDual ℝ (PopulationL2 P))
    (ρ : Z × W → ℝ → ℝ) (γ νm νρ α : Z → ℝ)
    (hNu : MemLp νm 2 (trainingMarginal P : Measure Z))
    (hRep : ∀ v : PopulationL2 P, extension v =
      ∫ z, (v : Z → ℝ) z * νm z ∂(trainingMarginal P : Measure Z))
    (hRho : νρ =ᵐ[(trainingMarginal P : Measure Z)] conditionalScoreDerivative μW p ρ γ)
    (hAlpha : ∀ᵐ z ∂(trainingMarginal P : Measure Z), α z = -νm z / νρ z)
    (hn : ∀ᵐ z ∂(trainingMarginal P : Measure Z), conditionalScoreDerivative μW p ρ γ z ≠ 0) :
    (Definitions.WeightedRiesz P μZ μW p hp extension ρ γ hn).1 =ᵐ[(trainingMarginal P : Measure Z)] νρ ∧
    (Definitions.WeightedRiesz P μZ μW p hp extension ρ γ hn).2 =ᵐ[(trainingMarginal P : Measure Z)] α := by
  constructor
  · exact hRho.symm
  · filter_upwards [chosen_riesz_ae P extension νm hNu hRep,hRho,hAlpha] with z hm hr ha
    change -(Definitions.RieszRepresenter P extension : Z → ℝ) z /
      conditionalScoreDerivative μW p ρ γ z = α z
    rw [hm,← hr,ha]

/-- For [training](hyp:P) and [target](hyp:Q) laws, a [bounded population L2 functional](hyp:extension), and a [pointwise moment map](hyp:m), take a [raw function](hyp:f) with [training-marginal L2 membership](hyp:hf). Given [target-moment integrability](hyp:hInt) and [agreement of its integral with the extension value](hyp:hAgree), [the target moment is integrable and equals the population pairing with the fixed chosen representer](goal). The target law in the left integral and the training marginal in the right integral remain distinct. -/
lemma chosen_riesz_moment_identity {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (extension : StrongDual ℝ (PopulationL2 P)) (m : Z → (Z → ℝ) → ℝ)
    (f : Z → ℝ) (hf : MemLp f 2 (trainingMarginal P : Measure Z))
    (hInt : Integrable (fun z => m z f) (Q : Measure Z))
    (hAgree : extension (hf.toLp f) = ∫ z, m z f ∂(Q : Measure Z)) :
    Integrable (fun z => m z f) (Q : Measure Z) ∧
    (∫ z, m z f ∂(Q : Measure Z)) =
      ∫ z, f z * (Definitions.RieszRepresenter P extension : Z → ℝ) z
        ∂(trainingMarginal P : Measure Z) := by
  refine ⟨hInt,?_⟩
  rw [← hAgree,rieszRepresenter_identity]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with z hz
  rw [hz]

-- keep: Currently unused saved-checkpoint/API compatibility endpoint certified_chosen_riesz_realization in RieszMomentComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Use [covariate](hyp:μZ) and [outcome](hyp:μW) references, a [coupled law model](hyp:model), a [training density selector](hyp:p), and a [function domain](hyp:H). Fix [the nuisance](hyp:γ), [auxiliary weight](hyp:α), [representer](hyp:νm), [derivative version](hyp:νρ), [moment map](hyp:m), and [score](hyp:ρ). Under [the full Riesz-object assumptions](hyp:hRiesz), [the expectation-integrability assumptions](hyp:hInt), [membership of the training and target pair](hyp:hPQ) with laws [P](hyp:P) and [Q](hyp:Q), and [its density certificate](hyp:hp), [one extension realizes the actual chosen Riesz and weighted formulas and all integrable domain moment identities](goal). The conclusion includes domain density, true-nuisance membership, actual derivative nonvanishing and almost-everywhere agreement of both weighted outputs. Zero extensions are allowed. -/
lemma certified_chosen_riesz_realization {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (νρ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (m : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (H : Set (Z → ℝ))
    (hRiesz : Assumptions.LinearRieszObjects μW model p γ α νm νρ m ρ H)
    (hInt : Assumptions.ExpectationsIntegrable model γ α νm m ρ H)
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z) (hPQ : (P,Q) ∈ model)
    (hp : RepresentsDensity (μZ.prod μW) P (p P)) :
    Assumptions.IsDenseFunctionDomain P H ∧ γ P ∈ H ∧
    ∃ extension : StrongDual ℝ (PopulationL2 P),
      (Definitions.RieszRepresenter P extension : Z → ℝ) =ᵐ[(trainingMarginal P : Measure Z)] νm P Q ∧
      ∃ hn : ∀ᵐ z ∂(trainingMarginal P : Measure Z),
          conditionalScoreDerivative μW (p P) ρ (γ P) z ≠ 0,
        (Definitions.WeightedRiesz P μZ μW (p P) hp extension ρ (γ P) hn).1 =ᵐ[(trainingMarginal P : Measure Z)] νρ P ∧
        (Definitions.WeightedRiesz P μZ μW (p P) hp extension ρ (γ P) hn).2 =ᵐ[(trainingMarginal P : Measure Z)] α P Q ∧
        ∀ f ∈ H,
          Integrable (fun z => m z f) (Q : Measure Z) ∧
          Integrable (fun z => f z * (Definitions.RieszRepresenter P extension : Z → ℝ) z)
            (trainingMarginal P : Measure Z) ∧
          (∫ z, m z f ∂(Q : Measure Z)) =
            ∫ z, f z * (Definitions.RieszRepresenter P extension : Z → ℝ) z
              ∂(trainingMarginal P : Measure Z) := by
  obtain ⟨hDomain,hTrue,_hLinear,_hMeas,hNonzero,hRho,hAlpha,hNu,extension,hRep,hAgree⟩ := hRiesz (P,Q) hPQ
  have hChosen := chosen_riesz_ae P extension (νm P Q) hNu hRep
  have hn := actual_derivative_nonzero P μW (p P) ρ (γ P) (νρ P) hRho hNonzero
  obtain ⟨hFirst,hSecond⟩ := chosen_weighted_riesz_ae P μZ μW (p P) hp extension ρ
    (γ P) (νm P Q) (νρ P) (α P Q) hNu hRep hRho hAlpha hn
  refine ⟨hDomain,hTrue,extension,hChosen,hn,hFirst,hSecond,?_⟩
  intro f hf
  obtain ⟨hF,hEq⟩ := hAgree f hf
  obtain ⟨hTarget,hProduct⟩ := (hInt (P,Q) hPQ).1 f hf
  have hMoment := chosen_riesz_moment_identity P Q extension m f hF hTarget hEq
  refine ⟨hMoment.1,?_,hMoment.2⟩
  apply hProduct.congr
  filter_upwards [hChosen] with z hz
  rw [hz]

end Papers.GeneralFunctional.RieszMomentComponents.Formula

namespace Papers.GeneralFunctional.RieszMomentComponents
open MeasureTheory Filter
open scoped ENNReal

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
  (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
  (m : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ))

/-- For [training](hyp:P) and [target](hyp:Q) laws, a [moment map](hyp:m), and a [raw function domain](hyp:H), [this extension certificate](goal) requires H to be a measurable dense linear domain in the actual training-marginal L2 space. It requires every target moment on H to be absolutely integrable and the [bounded linear extension](hyp:L) to equal those moments on their L2 classes. Its integrability clause excludes assigning an undefined target moment the real integral value zero. -/
def IsTargetMomentExtension (L : StrongDual ℝ (PopulationL2 P)) : Prop :=
  Assumptions.IsDenseFunctionDomain P H ∧
    (∀ f ∈ H, Integrable (fun z => m z f) (Q : Measure Z)) ∧
    ExtendsDomainIntegral P H (fun f => ∫ z, m z f ∂(Q : Measure Z)) L

/-- For [training](hyp:P) and [target](hyp:Q) laws, a [moment map](hyp:m), and a [raw domain](hyp:H), [existence of a certified target-moment extension](hyp:h) permits selection of [one bounded linear extension](goal) on the entire training-marginal L2 space. The same extension is used for all functions; density makes it unique among certified extensions of these target moments. -/
noncomputable def momentExtension
    (h : ∃ L : StrongDual ℝ (PopulationL2 P), IsTargetMomentExtension P Q m H L) :
    StrongDual ℝ (PopulationL2 P) := Classical.choose h

/-- For [training](hyp:P) and [target](hyp:Q) laws, a [moment map](hyp:m), a [raw domain](hyp:H), and [a certified extension witness](hyp:h), [the target-moment Riesz vector](goal) is the fixed original Riesz operator applied to that selected extension. It is an L2 class under the actual training covariate marginal and represents the integrated target functional. -/
-- @node: def:riesz-representer
noncomputable def momentRiesz
    (h : ∃ L : StrongDual ℝ (PopulationL2 P), IsTargetMomentExtension P Q m H L) :
    PopulationL2 P := Definitions.RieszRepresenter P (momentExtension P Q m H h)

/-- For fixed training and target laws P and Q, moment map m, and raw domain H, [two bounded population L2 functionals](hyp:L) and [K](hyp:K) with respective [first](hyp:hL) and [second](hyp:hK) target-moment certificates [are equal](goal). Their agreement on the dense image of H determines the full continuous extensions, including zero extensions. -/
lemma extension_unique (L K : StrongDual ℝ (PopulationL2 P))
    (hL : IsTargetMomentExtension P Q m H L)
    (hK : IsTargetMomentExtension P Q m H K) : L = K :=
  TargetDifferentialComponents.domain_extension_unique P H _ hL.1 L K hL.2.2 hK.2.2

/-- For fixed training and target laws P and Q, moment map m, and domain H, [existence of a certified target-moment extension](hyp:h) implies [that the selected extension satisfies the same certificate](goal). The certificate includes domain density, absolute target integrability and agreement on every domain function. -/
lemma chosen_extension_certified
    (h : ∃ L : StrongDual ℝ (PopulationL2 P), IsTargetMomentExtension P Q m H L) :
    IsTargetMomentExtension P Q m H (momentExtension P Q m H h) := Classical.choose_spec h

/-- For fixed laws P and Q, moment map m, and raw domain H, let [a certified extension exist](hyp:h). Any [bounded population L2 functional](hyp:L) satisfying [that target-moment certificate](hyp:hL) [equals the selected extension](goal). Equality holds on the entire L2 space by density of the same domain. -/
lemma chosen_extension_eq
    (h : ∃ L : StrongDual ℝ (PopulationL2 P), IsTargetMomentExtension P Q m H L)
    (L : StrongDual ℝ (PopulationL2 P)) (hL : IsTargetMomentExtension P Q m H L) :
    momentExtension P Q m H h = L :=
  extension_unique P Q m H _ L (chosen_extension_certified P Q m H h) hL

/-- For fixed training and target laws P and Q, moment map m, and raw domain H, suppose [a certified target-moment extension exists](hyp:h). For any [bounded population L2 functional](hyp:L) with [that certificate](hyp:hL), [the target-moment vector equals the original Riesz operator applied to L](goal). Thus the new construction reuses the fixed operator on the uniquely determined extension. -/
lemma moment_riesz_eq
    (h : ∃ L : StrongDual ℝ (PopulationL2 P), IsTargetMomentExtension P Q m H L)
    (L : StrongDual ℝ (PopulationL2 P)) (hL : IsTargetMomentExtension P Q m H L) :
    momentRiesz P Q m H h = Definitions.RieszRepresenter P L := by
  unfold momentRiesz
  rw [chosen_extension_eq P Q m H h L hL]

-- keep: Currently unused saved-checkpoint/API compatibility endpoint moment_riesz_measurable in RieszMomentComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For fixed training and target laws P and Q, moment map m, and raw domain H, [a certified extension witness](hyp:h) gives [a measurable function version of the target-moment Riesz vector](goal). This is the globally measurable coercion of the selected population L2 class. -/
lemma moment_riesz_measurable
    (h : ∃ L : StrongDual ℝ (PopulationL2 P), IsTargetMomentExtension P Q m H L) :
    Measurable (momentRiesz P Q m H h : Z → ℝ) :=
  rieszRepresenter_measurable P _

/-- For fixed laws P and Q, moment map m, and raw domain H, assume [a certified target-moment extension exists](hyp:h). Every [raw function](hyp:f) with [membership in H](hyp:hf) has [an absolutely integrable target moment equal to its integrable training-marginal pairing with the selected representer](goal). Domain membership supplies L2 membership, and the product integrability follows from the two L2 factors. -/
lemma moment_identity
    (h : ∃ L : StrongDual ℝ (PopulationL2 P), IsTargetMomentExtension P Q m H L)
    (f : Z → ℝ) (hf : f ∈ H) :
    Integrable (fun z => m z f) (Q : Measure Z) ∧
    Integrable (fun z => f z * (momentRiesz P Q m H h : Z → ℝ) z)
      (trainingMarginal P : Measure Z) ∧
    (∫ z, m z f ∂(Q : Measure Z)) =
      ∫ z, f z * (momentRiesz P Q m H h : Z → ℝ) z ∂(trainingMarginal P : Measure Z) := by
  have hSpec := chosen_extension_certified P Q m H h
  have hF := (hSpec.1.2.2.2.1 f hf).2
  have hTarget := hSpec.2.1 f hf
  have hEval := hSpec.2.2 f hf hF
  have hIdentity := RieszMomentComponents.Formula.chosen_riesz_moment_identity P Q
    (momentExtension P Q m H h) m f hF hTarget hEval
  have hProduct : Integrable (fun z => f z * (momentRiesz P Q m H h : Z → ℝ) z)
      (trainingMarginal P : Measure Z) :=
    hF.integrable_mul (Lp.memLp (momentRiesz P Q m H h))
  exact ⟨hTarget,hProduct,hIdentity.2⟩

/-- For fixed training and target laws P and Q, moment map m, and raw domain H, [a certified extension witness](hyp:h) and any [population L2 vector](hyp:v) give [an integrable representer product whose integral equals the extension value](goal). This is the full L2 pairing of the bounded extension. It does not evaluate the raw moment map on functions outside H. -/
-- @node: ass:pin-103
lemma full_L2_pairing
    (h : ∃ L : StrongDual ℝ (PopulationL2 P), IsTargetMomentExtension P Q m H L)
    (v : PopulationL2 P) :
    Integrable (fun z => (v : Z → ℝ) z * (momentRiesz P Q m H h : Z → ℝ) z)
      (trainingMarginal P : Measure Z) ∧
    momentExtension P Q m H h v =
      ∫ z, (v : Z → ℝ) z * (momentRiesz P Q m H h : Z → ℝ) z
        ∂(trainingMarginal P : Measure Z) := by
  exact ⟨(Lp.memLp v).integrable_mul (Lp.memLp (momentRiesz P Q m H h)),
    rieszRepresenter_identity P _ v⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint moment_riesz_class_eq in RieszMomentComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For fixed laws P and Q, moment map m, and domain H, assume [a certified extension exists](hyp:h). Let [a bounded population L2 functional](hyp:L) satisfy [that source certificate](hyp:hL), and let [a representer function](hyp:νm) have [L2 membership](hyp:hνm) and [the full pairing identity for L](hyp:hRep). [The selected target-moment vector is the class of this representer](goal). The conclusion is equality of L2 vectors under the actual training marginal. -/
lemma moment_riesz_class_eq
    (h : ∃ L : StrongDual ℝ (PopulationL2 P), IsTargetMomentExtension P Q m H L)
    (L : StrongDual ℝ (PopulationL2 P)) (hL : IsTargetMomentExtension P Q m H L)
    (νm : Z → ℝ) (hνm : MemLp νm 2 (trainingMarginal P : Measure Z))
    (hRep : ∀ v : PopulationL2 P, L v =
      ∫ z, (v : Z → ℝ) z * νm z ∂(trainingMarginal P : Measure Z)) :
    momentRiesz P Q m H h = hνm.toLp νm := by
  rw [moment_riesz_eq P Q m H h L hL]
  exact RieszMomentComponents.Formula.chosen_riesz_class_eq P L νm hνm hRep

/-- For [training](hyp:P) and [target](hyp:Q) laws, a [moment map](hyp:m), a [raw domain](hyp:H), and [a certified extension witness](hyp:h), use [covariate](hyp:μZ) and [outcome](hyp:μW) references and [a joint density](hyp:p) with [its representation certificate](hyp:hp). Given a [score](hyp:ρ), a [nuisance function](hyp:γ), and [almost-everywhere nonvanishing of the computed conditional derivative](hyp:hn), [the weighted pair](goal) is the original conditional-score derivative and negative Riesz quotient constructed with this same target-moment extension. The representer is tied to Q and m before the quotient is formed. -/
noncomputable def momentWeightedRiesz
    (h : ∃ L : StrongDual ℝ (PopulationL2 P), IsTargetMomentExtension P Q m H L)
    (μZ : Measure Z) (μW : Measure W) (p : Z × W → ℝ)
    (hp : RepresentsDensity (μZ.prod μW) P p) (ρ : Z × W → ℝ → ℝ) (γ : Z → ℝ)
    (hn : ∀ᵐ z ∂(trainingMarginal P : Measure Z), conditionalScoreDerivative μW p ρ γ z ≠ 0) :=
  Definitions.WeightedRiesz P μZ μW p hp (momentExtension P Q m H h) ρ γ hn

-- keep: Currently unused saved-checkpoint/API compatibility endpoint weighted_components in RieszMomentComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For fixed laws P and Q, moment map m, and domain H, use [a certified extension witness](hyp:h), [covariate](hyp:μZ) and [outcome](hyp:μW) references, and [a joint density](hyp:p) with [its law certificate](hyp:hp). For a [score](hyp:ρ) and [nuisance function](hyp:γ), assume [the computed conditional derivative is nonzero almost everywhere](hyp:hn). [The two constructed components equal that derivative and the negative selected-representer quotient](goal) as functions. This identifies the constructor formulas; agreement with separately supplied nuisance versions is stated almost everywhere in the realization theorem. -/
lemma weighted_components
    (h : ∃ L : StrongDual ℝ (PopulationL2 P), IsTargetMomentExtension P Q m H L)
    (μZ : Measure Z) (μW : Measure W) (p : Z × W → ℝ)
    (hp : RepresentsDensity (μZ.prod μW) P p) (ρ : Z × W → ℝ → ℝ) (γ : Z → ℝ)
    (hn : ∀ᵐ z ∂(trainingMarginal P : Measure Z), conditionalScoreDerivative μW p ρ γ z ≠ 0) :
    (momentWeightedRiesz P Q m H h μZ μW p hp ρ γ hn).1 = conditionalScoreDerivative μW p ρ γ ∧
      (momentWeightedRiesz P Q m H h μZ μW p hp ρ γ hn).2 =
        (fun z => -(momentRiesz P Q m H h : Z → ℝ) z / conditionalScoreDerivative μW p ρ γ z) :=
  ⟨rfl,rfl⟩

end Papers.GeneralFunctional.RieszMomentComponents


namespace Papers.GeneralFunctional.RieszMomentComponents
open MeasureTheory Filter
open scoped ENNReal

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
  (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
  (m : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ))

-- keep: Currently unused saved-checkpoint/API compatibility endpoint moment_riesz_zero in RieszMomentComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For fixed laws P and Q, moment map m, and raw domain H, assume [a certified target-moment extension exists](hyp:h) and [every target moment on H is zero](hyp:hZero). [The selected Riesz class is zero](goal). The certificate supplies genuine target integrability, including in this zero-functional case. -/
lemma moment_riesz_zero
    (h : ∃ L : StrongDual ℝ (PopulationL2 P), IsTargetMomentExtension P Q m H L)
    (hZero : ∀ f ∈ H, (∫ z, m z f ∂(Q : Measure Z)) = 0) :
    momentRiesz P Q m H h = 0 := by
  have hSpec := chosen_extension_certified P Q m H h
  have hZ : IsTargetMomentExtension P Q m H 0 := by
    refine ⟨hSpec.1,hSpec.2.1,?_⟩
    intro f hf _hF
    change (0 : ℝ) = ∫ z, m z f ∂(Q : Measure Z)
    exact (hZero f hf).symm
  rw [moment_riesz_eq P Q m H h 0 hZ]
  simp [Definitions.RieszRepresenter]

/-- For the fixed training law P, use [covariate](hyp:μZ) and [outcome](hyp:μW) references and [a joint density](hyp:p) with [its representation certificate](hyp:hp). Given a [score](hyp:ρ), a [nuisance function](hyp:γ), and [nonzero values of the fixed conditional-score derivative almost everywhere](hyp:hn), [that defined conditional mean has a genuine derivative certificate and the derivative is nonzero almost everywhere](goal). The claim is for the existing conditionalScoreMean definition, not a uniform neighborhood of absolute integrability under nuisance shifts. -/
lemma score_certificate_of_nonzero
    (μZ : Measure Z) (μW : Measure W) (p : Z × W → ℝ)
    (hp : RepresentsDensity (μZ.prod μW) P p)
    (ρ : Z × W → ℝ → ℝ) (γ : Z → ℝ)
    (hn : ∀ᵐ z ∂(trainingMarginal P : Measure Z), conditionalScoreDerivative μW p ρ γ z ≠ 0) :
    Assumptions.ScoreDerivativeNonzero P μZ μW p hp ρ γ := by
  filter_upwards [hn] with z hz
  exact ⟨(differentiableAt_of_deriv_ne_zero hz).hasDerivAt,hz⟩

/-- For fixed laws P and Q, moment map m, and domain H, consider an [outcome reference](hyp:μW), a [law model](hyp:model), a [density selector](hyp:p), [a nuisance](hyp:γ), [an auxiliary weight](hyp:α), [a representer](hyp:νm), [a derivative version](hyp:νρ), and [a score](hyp:ρ). The [Riesz-object assumptions](hyp:hRiesz), [expectation-integrability assumptions](hyp:hInt), and [pair membership](hyp:hPQ) yield [a dense measurable linear domain containing the true nuisance and a certified extension of the actual target moment](goal). A zero extension is permitted, with target integrability obtained from the explicit expectation assumption. -/
lemma certificate_from_framework
    (μW : Measure W) (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (νρ : ProbabilityMeasure (Z × W) → Z → ℝ) (ρ : Z × W → ℝ → ℝ)
    (hRiesz : Assumptions.LinearRieszObjects μW model p γ α νm νρ m ρ H)
    (hInt : Assumptions.ExpectationsIntegrable model γ α νm m ρ H)
    (hPQ : (P,Q) ∈ model) :
    Assumptions.IsDenseFunctionDomain P H ∧ γ P ∈ H ∧
      ∃ L : StrongDual ℝ (PopulationL2 P), IsTargetMomentExtension P Q m H L := by
  obtain ⟨hDomain,hTrue,_hLinear,_hMeas,_hNonzero,_hRho,_hAlpha,_hNu,L,_hRep,hAgree⟩ :=
    hRiesz (P,Q) hPQ
  refine ⟨hDomain,hTrue,L,hDomain,?_,?_⟩
  · intro f hf
    exact ((hInt (P,Q) hPQ).1 f hf).1
  · exact TargetDifferentialComponents.extends_domain_of_witnesses P H _ L hAgree

-- keep: Currently unused saved-checkpoint/API compatibility endpoint source_formula_realization in RieszMomentComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For fixed laws P and Q, moment map m, and domain H, take [a certified target-moment extension witness](hyp:h), [covariate](hyp:μZ) and [outcome](hyp:μW) references, a [law model](hyp:model), and a [density selector](hyp:p). Fix [a nuisance](hyp:γ), [an auxiliary weight](hyp:α), [a representer](hyp:νm), [a derivative version](hyp:νρ), and [a score](hyp:ρ). Under [the Riesz-object assumptions](hyp:hRiesz), [pair membership](hyp:hPQ), and [the actual density certificate](hyp:hp), [the source-coupled chosen operators realize the fixed framework nuisances and all integrable domain moment identities](goal). The conclusion gives almost-everywhere agreement for the representer and both weighted outputs, a derivative certificate for the fixed conditional-score mean, and equality of the integrable target and population pairings. It does not impose a nonzero target functional. -/
lemma source_formula_realization
    (h : ∃ L : StrongDual ℝ (PopulationL2 P), IsTargetMomentExtension P Q m H L)
    (μZ : Measure Z) (μW : Measure W)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (νρ : ProbabilityMeasure (Z × W) → Z → ℝ) (ρ : Z × W → ℝ → ℝ)
    (hRiesz : Assumptions.LinearRieszObjects μW model p γ α νm νρ m ρ H)
    (hPQ : (P,Q) ∈ model) (hp : RepresentsDensity (μZ.prod μW) P (p P)) :
    (momentRiesz P Q m H h : Z → ℝ) =ᵐ[(trainingMarginal P : Measure Z)] νm P Q ∧
    Assumptions.ScoreDerivativeNonzero P μZ μW (p P) hp ρ (γ P) ∧
    ∃ hn : ∀ᵐ z ∂(trainingMarginal P : Measure Z),
        conditionalScoreDerivative μW (p P) ρ (γ P) z ≠ 0,
      (momentWeightedRiesz P Q m H h μZ μW (p P) hp ρ (γ P) hn).1 =ᵐ[(trainingMarginal P : Measure Z)] νρ P ∧
      (momentWeightedRiesz P Q m H h μZ μW (p P) hp ρ (γ P) hn).2 =ᵐ[(trainingMarginal P : Measure Z)] α P Q ∧
      ∀ f ∈ H, Integrable (fun z => m z f) (Q : Measure Z) ∧
        Integrable (fun z => f z * (momentRiesz P Q m H h : Z → ℝ) z)
          (trainingMarginal P : Measure Z) ∧
        (∫ z, m z f ∂(Q : Measure Z)) =
          ∫ z, f z * (momentRiesz P Q m H h : Z → ℝ) z ∂(trainingMarginal P : Measure Z) := by
  obtain ⟨hDomain,_hTrue,_hLinear,_hMeas,hNonzero,hRho,hAlpha,hNu,L,hRep,hAgree⟩ := hRiesz (P,Q) hPQ
  have hSpec := chosen_extension_certified P Q m H h
  have hL : IsTargetMomentExtension P Q m H L :=
    ⟨hDomain,hSpec.2.1,TargetDifferentialComponents.extends_domain_of_witnesses P H _ L hAgree⟩
  have hEq := chosen_extension_eq P Q m H h L hL
  have hChosenRep : ∀ v : PopulationL2 P, momentExtension P Q m H h v =
      ∫ z, (v : Z → ℝ) z * νm P Q z ∂(trainingMarginal P : Measure Z) := by
    rw [hEq]
    exact hRep
  have hChosen := RieszMomentComponents.Formula.chosen_riesz_ae P (momentExtension P Q m H h)
    (νm P Q) hNu hChosenRep
  have hn := RieszMomentComponents.Formula.actual_derivative_nonzero P μW (p P) ρ (γ P) (νρ P) hRho hNonzero
  have hScore := score_certificate_of_nonzero P μZ μW (p P) hp ρ (γ P) hn
  have hWeighted := RieszMomentComponents.Formula.chosen_weighted_riesz_ae P μZ μW (p P) hp
    (momentExtension P Q m H h) ρ (γ P) (νm P Q) (νρ P) (α P Q) hNu hChosenRep hRho hAlpha hn
  exact ⟨hChosen,hScore,hn,hWeighted.1,hWeighted.2,moment_identity P Q m H h⟩

end Papers.GeneralFunctional.RieszMomentComponents
