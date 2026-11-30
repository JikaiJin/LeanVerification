module

public import Papers.GeneralFunctional.Helpers.TestingModel

/-!
# Pinned readings of testing notation

These predicates bind the paper's eventwise sampling and probability notation
to the same full IID experiment used by the substantive testing definitions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.GeneralFunctional.Assumptions

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]

-- @node: ass:pin-19
/-- [The extended chi-square ratio convention](goal) applies to every pair of nonnegative density values. Two zero values contribute zero, a positive alternative over a zero baseline contributes infinity, and a positive baseline uses the squared density difference divided by the baseline. -/
def Pin19 : Prop :=
  ∀ p q : ℝ, 0 ≤ p → 0 ≤ q →
    (p = 0 ∧ q = 0 → extendedChiSquareIntegrand p q = 0) ∧
    (p = 0 ∧ 0 < q → extendedChiSquareIntegrand p q = ⊤) ∧
    (0 < p → extendedChiSquareIntegrand p q = ENNReal.ofReal ((q - p) ^ 2 / p))

/-- [The second extended chi-square ratio convention](goal) repeats the same three cases for nonnegative density values: zero for two zeros, infinity for a positive alternative over a zero baseline, and the ordinary squared-difference ratio for a positive baseline. -/
-- @node: ass:pin-93
def Pin25 : Prop :=
  ∀ p q : ℝ, 0 ≤ p → 0 ≤ q →
    (p = 0 ∧ q = 0 → extendedChiSquareIntegrand p q = 0) ∧
    (p = 0 ∧ 0 < q → extendedChiSquareIntegrand p q = ⊤) ∧
    (0 < p → extendedChiSquareIntegrand p q = ENNReal.ofReal ((q - p) ^ 2 / p))

/-- For the [candidate probability-law family](hyp:P) and [sample size](hyp:n), [eventwise measurability of the full independent sample experiment](goal) means that the probability of each measurable sample event is a measurable function of the candidate index. -/
def Pin20 (P : Θ → ProbabilityMeasure X) (n : ℕ) : Prop :=
  ∀ A : Set (Fin n → X), MeasurableSet A →
    Measurable (fun θ => (Measure.pi (fun _ : Fin n => (P θ : Measure X))) A)

/-- For [candidate laws](hyp:P), a [target functional of the observation law](hyp:T), and a [sample size](hyp:n), [the absolute-error tail identity](goal) equates the mass of the mapped error in a closed upper tail with the mass of the corresponding error event under the same candidate product law. It holds at every threshold for each measurable estimator, with the non-strict error boundary retained. -/
-- @node: ass:pin-73
def Pin26 (P : Θ → ProbabilityMeasure X) (T : Measure X → ℝ) (n : ℕ) : Prop :=
  ∀ estimator : (Fin n → X) → ℝ, Measurable estimator →
    ∀ s θ,
      (((Measure.pi (fun _ : Fin n => (P θ : Measure X)))).map
        (fun sample => |estimator sample - T (P θ)|)).real (Set.Ici s) =
      ((Measure.pi (fun _ : Fin n => (P θ : Measure X)))).real
        {sample | s ≤ |estimator sample - T (P θ)|}

-- keep: Currently unused saved-checkpoint/API compatibility endpoint Pin84 in Readings; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [a prior measure](hyp:π), [a family of probability laws](hyp:P), [sample count](hyp:n), and [measurability of the full IID law as a function of its parameter](hyp:h), [the fuzzy mixture assigns every measurable full-sample event the prior integral of that event probability under the IID parameter law](goal). -/
def Pin84 (π : Measure Θ) (P : Θ → ProbabilityMeasure X) (n : ℕ)
    (h : Measurable (fun θ => Measure.pi (fun _ : Fin n => (P θ : Measure X)))) : Prop :=
  ∀ A : Set (Fin n → X), MeasurableSet A →
    Definitions.FuzzyMixture π P n h A =
      ∫⁻ θ, (Measure.pi (fun _ : Fin n => (P θ : Measure X))) A ∂π

end Papers.GeneralFunctional.Assumptions
