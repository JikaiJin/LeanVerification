module

public import Papers.GeneralFunctional.Helpers.ATEModel

/-!
# Readings of single-sample ATE notation

The weak-CDF quantile convention is attached to the actual sample measure
and candidate target at use sites. Small-radius conditions are inputs only
to lemmas that construct probability laws; rate consumers derive them.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace Papers.GeneralFunctional.Assumptions

/-- Assume [the nonnegative radiuss `εm εg`](hyp:εm,εg); [the real parameter `c`](hyp:c). Then [The small-radius condition requires both nonnegative tolerances to be at most `c`](goal). -/
-- @node: ass:bk-14
def Pin7 (εm εg : ℝ≥0) (c : ℝ) : Prop := (εm : ℝ) ≤ c ∧ (εg : ℝ) ≤ c

/-- For [the error-law measure `R`](hyp:R), [the real estimator `estimator`](hyp:estimator), [the target value `target` and the confidence level `ξ`](hyp:target,ξ), define [equality of the absolute-error quantile with the infimum of real cutoffs whose closed absolute-error event has probability at least ξ](goal).

The quantile of candidate absolute error under its full sample law. -/
def Pin23 {Ω : Type*} [MeasurableSpace Ω] (R : Measure Ω)
    (estimator : Ω → ℝ) (target ξ : ℝ) : Prop :=
  absoluteErrorQuantile R estimator target ξ =
    sInf {t : ℝ | ξ ≤ R.real {x | |estimator x - target| ≤ t}}

/-- For [the function `m` with type `X → ℝ`](hyp:m), and [the function `g` with type `Bool → X → ℝ`](hyp:g), and [the function `p` with type `(X × Bool) × Bool → ℝ`](hyp:p), [Require every joint-density value to equal its Bernoulli propensity-and-arm-mean representation](goal).

The pointwise Bernoulli representative, including all four binary cells. -/
def Pin29 {X : Type*} (m : X → ℝ) (g : Bool → X → ℝ)
    (p : (X × Bool) × Bool → ℝ) : Prop :=
  ∀ o, p o = ateBinaryDensity m g o

-- @node: ass:pin-36
/-- For [the function `π` with input and output type `X → ℝ`](hyp:π); [the function `g` with input and output type `Bool → X → ℝ`](hyp:g); [the real parameter `c`](hyp:c), [The propensity and both arm regressions lie between c and 1-c pointwise](goal). -/
def Pin36 {X : Type*} (π : X → ℝ) (g : Bool → X → ℝ) (c : ℝ) : Prop :=
  (∀ x, c ≤ π x ∧ π x ≤ 1 - c) ∧ ∀ d x, c ≤ g d x ∧ g d x ≤ 1 - c

-- keep: Currently unused saved-checkpoint/API compatibility endpoint Pin71 in ATEReadings; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [a covariate probability law](hyp:PX), [a propensity](hyp:m), [two arm regressions](hyp:g), and [their measurable unit-interval probability ranges](hyp:h), use [the sample count](hyp:n), [a real estimator on the complete IID sample](hyp:estimator), and [a quantile level](hyp:ξ). [The candidate ATE error quantile equals the infimum of real thresholds whose closed absolute-error event has probability at least ξ under the entire IID Bernoulli observation law, centered at the arm-regression contrast averaged under PX](goal). -/
def Pin71 {X : Type*} [MeasurableSpace X] (PX : ProbabilityMeasure X)
    (m : X → ℝ) (g : Bool → X → ℝ) (h : IsAteNuisancePair m g)
    (n : ℕ) (estimator : (Fin n → (X × Bool) × Bool) → ℝ) (ξ : ℝ) : Prop :=
  Pin23 (Measure.pi (fun _ : Fin n => (ateBinaryLaw PX m g h : Measure _)))
    estimator (Definitions.AteAlternativeTarget PX g) ξ

end Papers.GeneralFunctional.Assumptions
