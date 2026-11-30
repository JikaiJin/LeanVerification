module
public import Papers.GeneralFunctional.Helpers.Risk
@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.AllSampleRiskComponents
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- For a [two-law target](hyp:χ), a [natural sample count](hyp:N), a [quantile level](hyp:ξ) with [level strictly between zero and one](hyp:_hξ), and a [candidate law-pair class](hyp:classOfLaws), [the minimax quantile risk](goal) uses all measurable real estimators of the full independent two-sample experiment. The definition includes zero samples and retains the original lower quantile and nonnegative extended-real infimum and supremum. -/
-- @node: def:cs-minimax-risk
noncomputable def CsMinimaxRiskAllSamples
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (N : ℕ) (ξ : ℝ) (_hξ : 0 < ξ ∧ ξ < 1)
    (classOfLaws : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z)) : ℝ≥0∞ :=
  Causalean.Stat.minimaxValueENNRealOfReal
    (fun (estimator : {f : JointSample Z W N → ℝ // Measurable f})
      (PQ : classOfLaws) =>
      absoluteErrorQuantile (jointSampleLaw PQ.val.1 PQ.val.2 N)
        estimator.val (χ PQ.val.1 PQ.val.2) ξ)

/-- For a [two-law target](hyp:χ), a [sample count](hyp:N) with [positive count](hyp:hN), a [quantile level](hyp:ξ) with [level strictly between zero and one](hyp:hξ), and a [candidate law-pair class](hyp:classOfLaws), [the all-sample risk equals the existing positive-sample risk](goal). The equality preserves the actual experiment, estimator class and complete minimax expression. -/
lemma positive_count_eq
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (N : ℕ) (hN : 0 < N) (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1)
    (classOfLaws : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z)) :
    CsMinimaxRiskAllSamples χ N ξ hξ classOfLaws =
      Definitions.CsMinimaxRisk χ N hN ξ hξ classOfLaws := rfl

/-- For [two training laws](hyp:P,P') and [two target laws](hyp:Q,Q'), [their zero-sample joint experiment measures coincide](goal). Both factors are empty product experiments, so no observations carry information about either law. The statement requires no population points to be selected. -/
lemma zero_sample_law_eq
    (P P' : ProbabilityMeasure (Z × W)) (Q Q' : ProbabilityMeasure Z) :
    jointSampleLaw P Q 0 = jointSampleLaw P' Q' 0 := by
  unfold jointSampleLaw
  rw [Measure.pi_of_empty, Measure.pi_of_empty, Measure.pi_of_empty,
    Measure.pi_of_empty]

omit [MeasurableSpace Z] [MeasurableSpace W] in
/-- For [an arbitrary real estimator of the zero-sample experiment](hyp:f), [its value is constant across all empty joint samples](goal). No measurability, nonempty population or distributional assumption is needed; the empty joint-sample type is a singleton. -/
lemma zero_sample_estimator_constant (f : JointSample Z W 0 → ℝ) :
    ∀ x y : JointSample Z W 0, f x = f y := by
  intro x y
  exact congrArg f (Subsingleton.elim x y)

end Papers.GeneralFunctional.AllSampleRiskComponents

#print axioms Papers.GeneralFunctional.AllSampleRiskComponents.CsMinimaxRiskAllSamples
#print axioms Papers.GeneralFunctional.AllSampleRiskComponents.positive_count_eq
#print axioms Papers.GeneralFunctional.AllSampleRiskComponents.zero_sample_law_eq
#print axioms Papers.GeneralFunctional.AllSampleRiskComponents.zero_sample_estimator_constant
