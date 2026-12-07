module

public import Papers.GeneralFunctional.SignedRiskSource

/-!
# Accepted finite signed-risk readings

The two owner readings name the existing minimizing predicate at the same
specified regression class. Its domain contains every L2 competitor, with
defined signed expected loss, and both selected loss parts are finite.
-/

@[expose] public section

open MeasureTheory
namespace Papers.GeneralFunctional.AcceptedFiniteRiskReadings

-- @env: S1
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- For [the reference measure](hyp:μZ), [training law](hyp:P), [loss on whole
L2 functions](hyp:loss), [defined signed losses for all competitors](hyp:hDomain)
and [the specified regression](hyp:γ), [owner 11 is the existing finite signed-risk
minimizer condition at that same regression](goal). -/
-- @node: ass:pin-owner-11
def Owner11 (μZ : Measure Z) (P : ProbabilityMeasure (Z × W))
    (loss : (Z × W) → Lp ℝ 2 μZ → ℝ)
    (hDomain : ∀ h : Lp ℝ 2 μZ,
      Papers.GeneralFunctional.SignedRiskSource.SignedExpectationDefined
        (P : Measure (Z × W)) (fun o => loss o h))
    (γ : Lp ℝ 2 μZ) : Prop :=
  SourceAssumptionReadings.GeneralizedRegressionSignedPin82 μZ P loss hDomain γ

/-- For [the reference measure](hyp:μZ), [training law](hyp:P), [loss on whole
L2 functions](hyp:loss), [defined signed losses for all competitors](hyp:hDomain)
and [the specified regression](hyp:γ), [owner 12 is the same finite signed-risk
condition used by the upper consumer, at that same regression](goal). -/
-- @node: ass:pin-owner-12
def Owner12 (μZ : Measure Z) (P : ProbabilityMeasure (Z × W))
    (loss : (Z × W) → Lp ℝ 2 μZ → ℝ)
    (hDomain : ∀ h : Lp ℝ 2 μZ,
      Papers.GeneralFunctional.SignedRiskSource.SignedExpectationDefined
        (P : Measure (Z × W)) (fun o => loss o h))
    (γ : Lp ℝ 2 μZ) : Prop :=
  SourceAssumptionReadings.GeneralizedRegressionSignedPin82 μZ P loss hDomain γ

end Papers.GeneralFunctional.AcceptedFiniteRiskReadings
