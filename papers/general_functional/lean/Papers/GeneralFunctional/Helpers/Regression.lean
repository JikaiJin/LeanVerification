module

public import Papers.GeneralFunctional.Helpers.MeasureModel
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!+# Function domains and population Riesz objects

Only the integrated functional has a continuous extension to L2. No continuous
point-evaluation functional on all of L2 is required. The chosen Riesz vector
has one fixed measurable representative, reused in its quotient weight.
Source: `sections/main/first-order-debiasing-general.tex:10–37`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal Topology

namespace Papers.GeneralFunctional

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- For a [training probability law](hyp:P), [the population L2 space](goal) consists of real square-integrable classes under its actual covariate marginal. Functions that agree almost everywhere represent the same vector. -/
noncomputable abbrev PopulationL2 (P : ProbabilityMeasure (Z × W)) :=
  Lp ℝ 2 (trainingMarginal P : Measure Z)

/-- Given an [outcome reference measure](hyp:μW), a [joint input function](hyp:p), and a [score](hyp:ρ), [the conditional-score expression](goal) at a [covariate](hyp:z) and [scalar argument](hyp:a) is the reference integral of the score times p divided by the marginal integral of p. Both the real integral and division use their total definitions. Interpreting this expression as a conditional expectation requires the corresponding density and integrability facts. -/
-- @realizes \bar\rho(conditional score mean computed by its density integral)
noncomputable def conditionalScoreMean (μW : Measure W)
    (p : Z × W → ℝ) (ρ : Z × W → ℝ → ℝ) (z : Z) (a : ℝ) : ℝ := -- @realizes a(scalar score argument)
  (∫ w, ρ (z, w) a * p (z, w) ∂μW) / marginalDensity μW p z

/-- For an [outcome reference](hyp:μW), [joint input function](hyp:p), [score](hyp:ρ), and [nuisance function](hyp:γ), [the conditional-score derivative expression](goal) at a [covariate](hyp:z) differentiates the conditional-score expression at nuisance value γ z with respect to an additive scalar shift at zero. The total derivative operator returns zero when the scalar function is not differentiable; this definition alone supplies no differentiability certificate. -/
noncomputable def conditionalScoreDerivative (μW : Measure W)
    (p : Z × W → ℝ) (ρ : Z × W → ℝ → ℝ) (γ : Z → ℝ) (z : Z) : ℝ :=
  deriv (fun a => conditionalScoreMean μW p ρ z (γ z + a)) 0

/-- For an [outcome reference](hyp:μW), [joint input function](hyp:p), [score](hyp:ρ), and [nuisance function](hyp:γ), [the second conditional-score derivative expression](goal) at a [covariate](hyp:z) is the nested scalar derivative of the shifted conditional-score expression at zero. Existence of genuine first and second derivatives is a separate property. -/
-- @realizes \upsilon_\rho(second derivative after conditional averaging)
noncomputable def conditionalScoreSecondDerivative (μW : Measure W)
    (p : Z × W → ℝ) (ρ : Z × W → ℝ → ℝ) (γ : Z → ℝ) (z : Z) : ℝ :=
  deriv (fun a => deriv (fun t => conditionalScoreMean μW p ρ z (γ z + t)) a) 0

namespace Definitions

/-- For a [training law](hyp:P), a [linear subspace of its population L2 space](hyp:H), and [density of the inclusion of H](hyp:_hdense), [the specified function domain](goal) is that same subspace H. The elements are L2 classes under the training covariate marginal; the definition does not select pointwise versions.
-/
def LinearFunctionDomain (P : ProbabilityMeasure (Z × W))
    (H : Submodule ℝ (PopulationL2 P)) (_hdense : DenseRange H.subtype) := H

/-- For a [training law](hyp:P) and a [bounded linear functional on its population L2 space](hyp:extension), [the Riesz vector](goal) is the inverse of the real Hilbert-space dual isometry applied to that functional. It is one fixed population L2 class. Agreement with a particular integrated target moment must be established for the functional separately.

@realizes \nu_m(the population Riesz vector in L2 of the training marginal) -/
noncomputable def RieszRepresenter (P : ProbabilityMeasure (Z × W))
    (extension : StrongDual ℝ (PopulationL2 P)) : PopulationL2 P :=
  (InnerProductSpace.toDual ℝ (PopulationL2 P)).symm extension

/-- For a [training law](hyp:P), [covariate](hyp:μZ) and [outcome](hyp:μW) reference measures, and a [joint density](hyp:p) with [its representation certificate](hyp:_hp), let [a bounded population L2 functional](hyp:extension), [score](hyp:ρ), and [nuisance](hyp:γ) be fixed. Given [nonvanishing of the defined conditional-score derivative almost everywhere under the training marginal](hyp:_hnonzero), [the weighted pair](goal) consists of that derivative and the negative quotient of the fixed Riesz representative by it. Division remains defined on the exceptional zero set. The constructor alone does not establish target-moment agreement or boundedness of the quotient.

@realizes \nu_\rho(the derivative of the conditional score mean at zero)
@realizes \alpha(the negative representer divided by the conditional derivative) -/
noncomputable def WeightedRiesz (P : ProbabilityMeasure (Z × W))
    (μZ : Measure Z) (μW : Measure W) (p : Z × W → ℝ)
    (_hp : RepresentsDensity (μZ.prod μW) P p)
    (extension : StrongDual ℝ (PopulationL2 P))
    (ρ : Z × W → ℝ → ℝ) (γ : Z → ℝ)
    (_hnonzero : ∀ᵐ z ∂(trainingMarginal P : Measure Z),
      conditionalScoreDerivative μW p ρ γ z ≠ 0) :=
  let νρ := conditionalScoreDerivative μW p ρ γ
  let νm := RieszRepresenter P extension
  (νρ, fun z : Z => -(νm : Z → ℝ) z / νρ z)

end Definitions

namespace Assumptions

-- @node: ass:linear-functional-extension
/-- For [training](hyp:P) and [target](hyp:Q) laws, a [population L2 subspace](hyp:H), and a [moment map on that subspace](hyp:m₁), [the extension property](goal) requires one bounded linear functional on the entire training L2 space to agree with every integrated domain moment under Q. This predicate by itself asserts neither density of H nor absolute integrability of those moments; both require separate hypotheses. -/
def LinearFunctionalExtension (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (H : Submodule ℝ (PopulationL2 P)) (m₁ : Z → H → ℝ) : Prop :=
  ∃ extension : StrongDual ℝ (PopulationL2 P),
    ∀ h : H, extension h.val = ∫ z, m₁ z h ∂(Q : Measure Z)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint LinearFunctionalContinuity in Regression; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For a [training law](hyp:P) and a [linear functional on its population L2 space](hyp:integratedFunctional), [the continuity property](goal) requires that functional to be continuous in the population L2 topology. The definition concerns an already specified linear map. -/
def LinearFunctionalContinuity (P : ProbabilityMeasure (Z × W))
    (integratedFunctional : PopulationL2 P →ₗ[ℝ] ℝ) : Prop :=
  Continuous integratedFunctional

-- @node: ass:nuisances-in-domain
/-- For a [training law](hyp:P), a [population L2 subspace](hyp:H), a [true nuisance function](hyp:γ), and a [fitted nuisance function](hyp:γhat), [common domain membership](goal) requires both functions to be square-integrable under the training marginal and both resulting classes to lie in H. This predicate does not require H to be dense. -/
def NuisancesInDomain (P : ProbabilityMeasure (Z × W))
    (H : Submodule ℝ (PopulationL2 P)) (γ γhat : Z → ℝ) : Prop :=
  ∃ hγ : MemLp γ 2 (trainingMarginal P : Measure Z),
    ∃ hγhat : MemLp γhat 2 (trainingMarginal P : Measure Z),
      hγ.toLp γ ∈ H ∧ hγhat.toLp γhat ∈ H

/-- For a [training law](hyp:P), [covariate](hyp:μZ) and [outcome](hyp:μW) reference measures, and a [joint density](hyp:p) with [its representation certificate](hyp:_hp), fix a [score](hyp:ρ) and a [nuisance function](hyp:γ). [The derivative certificate](goal) requires a genuine scalar derivative of the defined conditional-score expression at zero and a nonzero derivative for almost every covariate under the training marginal. It does not impose integrability of shifted scores throughout a neighborhood. -/
def ScoreDerivativeNonzero (P : ProbabilityMeasure (Z × W))
    (μZ : Measure Z) (μW : Measure W) (p : Z × W → ℝ)
    (_hp : RepresentsDensity (μZ.prod μW) P p)
    (ρ : Z × W → ℝ → ℝ) (γ : Z → ℝ) : Prop :=
  ∀ᵐ z ∂(trainingMarginal P : Measure Z),
    HasDerivAt (fun a => conditionalScoreMean μW p ρ z (γ z + a))
      (conditionalScoreDerivative μW p ρ γ z) 0 ∧
    conditionalScoreDerivative μW p ρ γ z ≠ 0

end Assumptions

/-- For a [training law](hyp:P) and a [bounded population L2 functional](hyp:extension), [the function version of its fixed Riesz vector is measurable](goal). This is the measurable representative provided by coercion from the L2 space. -/
lemma rieszRepresenter_measurable (P : ProbabilityMeasure (Z × W))
    (extension : StrongDual ℝ (PopulationL2 P)) :
    Measurable (Definitions.RieszRepresenter P extension : Z → ℝ) := by
  exact (Lp.stronglyMeasurable (Definitions.RieszRepresenter P extension)).measurable

/-- For a [training law](hyp:P), a [bounded population L2 functional](hyp:extension), and any [population L2 vector](hyp:h), [the functional value equals the training-marginal integral of h times the fixed Riesz representative](goal). One representer works on the entire L2 space. Agreement with an integrated moment under a separate target law is a further statement. -/
lemma rieszRepresenter_identity (P : ProbabilityMeasure (Z × W))
    (extension : StrongDual ℝ (PopulationL2 P)) (h : PopulationL2 P) :
    extension h =
      ∫ z, (h : Z → ℝ) z * (Definitions.RieszRepresenter P extension : Z → ℝ) z
        ∂(trainingMarginal P : Measure Z) := by
  have hh : inner ℝ (Definitions.RieszRepresenter P extension) h = extension h :=
    InnerProductSpace.toDual_symm_apply
  rw [← hh, L2.inner_def]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by simp

end Papers.GeneralFunctional
