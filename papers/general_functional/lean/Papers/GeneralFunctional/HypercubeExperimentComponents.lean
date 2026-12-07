module
public import Papers.GeneralFunctional.Helpers.TestingModel
@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.HypercubeExperimentComponents


/-- For [natural population sample counts](hyp:n), [sigma-finite references](hyp:μ), [baseline laws](hyp:P), [coordinate-parameter alternative laws](hyp:Q), [their real density families](hyp:p,q), and [coordinate priors](hyp:π), assume [a positive population count](hyp:_hS), [valid baseline densities](hyp:_hP), [valid alternative densities](hyp:_hQ), and [joint parameter-observation density measurability](hyp:_hJoint). [The source-qualified hypercube experiment data](goal) are the exact original tuple, including its unchanged product prior. The joint condition is the existing Bk6 input of SemiParamThm. Individual sample counts may be zero; no new partition, locality, centering or occupancy condition is imposed by this data interface. -/
-- @node: def:hypercube-experiment
noncomputable def JointlyMeasurableExperiment {S m : ℕ} {Ω : Fin S → Type*}
    {Λ : Fin m → Type*} [∀ s, MeasurableSpace (Ω s)]
    [∀ j, MeasurableSpace (Λ j)]
    (n : Fin S → ℕ)
    (μ : ∀ s, Measure (Ω s)) [∀ s, SigmaFinite (μ s)]
    (P : ∀ s, ProbabilityMeasure (Ω s))
    (Q : (∀ j, Λ j) → ∀ s,
      ProbabilityMeasure (Ω s))
    (p : ∀ s, Ω s → ℝ)
    (q : (∀ j, Λ j) → ∀ s,
      Ω s → ℝ)
    (π : ∀ j, ProbabilityMeasure (Λ j))
    (_hS : 0 < S)
    (_hP : ∀ s, DensityRepresentative (μ s) (P s) (p s))
    (_hQ : ∀ a s, DensityRepresentative (μ s) (Q a s) (q a s))
    (_hJoint : Assumptions.Bk6 q) :=
  Definitions.HypercubeExperiment n μ P Q p q π _hS _hP _hQ


/-- For [sample counts](hyp:n), [references](hyp:μ), [baseline and alternative laws](hyp:P,Q), [density functions](hyp:p,q), and [coordinate priors](hyp:π), with [positive population count](hyp:_hS), [baseline representations](hyp:_hP), [alternative representations](hyp:_hQ), and [joint measurability](hyp:_hJoint), [the entire source-qualified data value equals the original experiment tuple](goal). Equality preserves every sample count, reference, law, density, prior and the product prior together. The generic constructor remains available. -/
lemma joint_experiment_value_eq {S m : ℕ} {Ω : Fin S → Type*}
    {Λ : Fin m → Type*} [∀ s, MeasurableSpace (Ω s)]
    [∀ j, MeasurableSpace (Λ j)]
    (n : Fin S → ℕ)
    (μ : ∀ s, Measure (Ω s)) [∀ s, SigmaFinite (μ s)]
    (P : ∀ s, ProbabilityMeasure (Ω s))
    (Q : (∀ j, Λ j) → ∀ s,
      ProbabilityMeasure (Ω s))
    (p : ∀ s, Ω s → ℝ)
    (q : (∀ j, Λ j) → ∀ s,
      Ω s → ℝ)
    (π : ∀ j, ProbabilityMeasure (Λ j))
    (_hS : 0 < S)
    (_hP : ∀ s, DensityRepresentative (μ s) (P s) (p s))
    (_hQ : ∀ a s, DensityRepresentative (μ s) (Q a s) (q a s))
    (_hJoint : Assumptions.Bk6 q) :
    JointlyMeasurableExperiment n μ P Q p q π _hS _hP _hQ _hJoint =
      Definitions.HypercubeExperiment n μ P Q p q π _hS _hP _hQ := rfl


/-- For [sample counts](hyp:n), [references](hyp:μ), [population laws](hyp:P,Q), [density families](hyp:p,q), and [priors](hyp:π), assume [positive population count](hyp:_hS), [baseline density validity](hyp:_hP), [alternative density validity](hyp:_hQ), and [joint density measurability](hyp:hJoint). [The alternative density family stored in the constructed experiment satisfies Bk6](goal). This exposes the same complete parameter-observation condition already required by the existing mixture theorem; it does not reprove or change that theorem. -/
lemma stored_alternative_density_joint {S m : ℕ} {Ω : Fin S → Type*}
    {Λ : Fin m → Type*} [∀ s, MeasurableSpace (Ω s)]
    [∀ j, MeasurableSpace (Λ j)]
    (n : Fin S → ℕ)
    (μ : ∀ s, Measure (Ω s)) [∀ s, SigmaFinite (μ s)]
    (P : ∀ s, ProbabilityMeasure (Ω s))
    (Q : (∀ j, Λ j) → ∀ s,
      ProbabilityMeasure (Ω s))
    (p : ∀ s, Ω s → ℝ)
    (q : (∀ j, Λ j) → ∀ s,
      Ω s → ℝ)
    (π : ∀ j, ProbabilityMeasure (Λ j))
    (_hS : 0 < S)
    (_hP : ∀ s, DensityRepresentative (μ s) (P s) (p s))
    (_hQ : ∀ a s, DensityRepresentative (μ s) (Q a s) (q a s))
    (hJoint : Assumptions.Bk6 q) :
    Assumptions.Bk6 (JointlyMeasurableExperiment n μ P Q p q π _hS _hP _hQ hJoint).2.2.2.2.2.1 :=
  hJoint

end Papers.GeneralFunctional.HypercubeExperimentComponents

#print axioms Papers.GeneralFunctional.HypercubeExperimentComponents.JointlyMeasurableExperiment
#print axioms Papers.GeneralFunctional.HypercubeExperimentComponents.joint_experiment_value_eq
#print axioms Papers.GeneralFunctional.HypercubeExperimentComponents.stored_alternative_density_joint
