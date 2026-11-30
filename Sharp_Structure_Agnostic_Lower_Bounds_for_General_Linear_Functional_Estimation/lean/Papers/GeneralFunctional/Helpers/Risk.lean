module

public import Causalean.Stat.Minimax.MinimaxValue
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.GeneralFunctional.RateArithmeticComponents
public import Papers.GeneralFunctional.QuantileComponents
public import Papers.GeneralFunctional.QuantileRiskBridge
public import Papers.GeneralFunctional.UpperQuantileComponents
public import StatLean.HypothesisTesting.ForMathlib.QuantileFunction

/-!+# The two-sample quantile risk

The sample law is the product of the training IID law and the independent
target IID law. Every estimator is a measurable real function of that sample.
The lower quantile uses a weak CDF threshold. Supremum and infimum are taken
in the nonnegative extended reals, so an unbounded class retains infinite risk.
Source: `sections/main/structure-agnostic-general.tex:87–94`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Papers.GeneralFunctional

-- @env: S1
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- For a [covariate type](hyp:Z), an [outcome type](hyp:W), and a [sample count](hyp:N), [the joint sample type](goal) is a pair of arrays: N training observations in Z × W and N target covariates in Z. Independence is a property of the sample law, not of this type alone.

@realizes O(the training observation is the product Z × W)
@realizes \gO(the measurable training observation product)
@realizes N(the number of observations in each sample) -/
abbrev JointSample (Z W : Type*) (N : ℕ) := (Fin N → Z × W) × (Fin N → Z)

/-- For a [training probability law](hyp:P), a [target probability law](hyp:Q), and a [sample count](hyp:N), [the joint sample measure](goal) is the product of the N-coordinate IID training measure and the N-coordinate IID target measure. The two samples are independent. The definition also includes N equal to zero. -/
noncomputable def jointSampleLaw (P : ProbabilityMeasure (Z × W))
    (Q : ProbabilityMeasure Z) (N : ℕ) : Measure (JointSample Z W N) :=
  (Measure.pi (fun _ : Fin N => (P : Measure (Z × W)))).prod
    (Measure.pi (fun _ : Fin N => (Q : Measure Z)))

/-- For an [observation measure](hyp:R), an [estimator function](hyp:estimator), a [target value](hyp:target), and a [quantile level](hyp:ξ), [the absolute-error quantile expression](goal) applies the lower generalized inverse to the real measure of the event where the absolute error is at most the threshold. This is the weak CDF convention. The definition alone imposes no measurability, probability-law or level-range hypothesis. -/
noncomputable def absoluteErrorQuantile {Ω : Type*} [MeasurableSpace Ω]
    (R : Measure Ω) (estimator : Ω → ℝ) (target ξ : ℝ) : ℝ :=
  StatLean.HypothesisTesting.quantile
    (fun t => R.real {x | |estimator x - target| ≤ t}) ξ

namespace Definitions

/-- Fix a [two-law target functional](hyp:χ), a [sample count](hyp:N) with [positive count](hyp:_hN), a [quantile level](hyp:ξ) with [level strictly between zero and one](hyp:_hξ), and a [candidate class of law pairs](hyp:classOfLaws). [The minimax quantile risk](goal) takes the infimum over all measurable real estimators of the complete joint sample and the supremum over the candidate pairs. Each error quantile uses the target evaluated at that candidate and the same independent experiment with N observations from each law. The minimax operations take place in the nonnegative extended reals, so unbounded risk is retained.

@realizes \mathfrak M(the extended nonnegative minimax quantile risk)
@realizes \xi(the quantile level is strictly between zero and one)
@realizes \hat\chi(the measurable estimator of the entire joint sample) -/
noncomputable def CsMinimaxRisk
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (N : ℕ) (_hN : 0 < N) (ξ : ℝ) (_hξ : 0 < ξ ∧ ξ < 1)
    (classOfLaws : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z)) : ℝ≥0∞ :=
  Causalean.Stat.minimaxValueENNRealOfReal
    (fun (estimator : {f : JointSample Z W N → ℝ // Measurable f})
      (PQ : classOfLaws) =>
      absoluteErrorQuantile (jointSampleLaw PQ.val.1 PQ.val.2 N)
        estimator.val (χ PQ.val.1 PQ.val.2) ξ)

-- @node: def:testing-parameters
/-- For a [sample count](hyp:N) with [positive count](hyp:_hN) and a [quantile level](hyp:ξ) with [one half less than ξ less than one](hyp:_hξ), [the testing parameter triple](goal) consists of δ = (2ξ - 1)² / 4, a pair count m that is a power of two, and twice that count. The exponent for m is the natural ceiling of log base two of max(2N, 2 exp(1) N² / δ). The integer ceiling and the original constants are part of this definition.

`sections/appendix/sec_main_proof.tex:301–305`.
@realizes \delta_\xi(the testing budget (2 ξ - 1)^2 / 4)
@realizes m(the power-of-two number of pairs)
@realizes M(twice the number of pairs) -/
noncomputable def TestingParameters (N : ℕ) (_hN : 0 < N)
    (ξ : ℝ) (_hξ : 1 / 2 < ξ ∧ ξ < 1) : ℝ × ℕ × ℕ :=
  let δ := (2 * ξ - 1) ^ 2 / 4
  let m := 2 ^ ⌈Real.logb 2 (max (2 * (N : ℝ))
    (2 * Real.exp 1 * (N : ℝ) ^ 2 / δ))⌉₊
  (δ, m, 2 * m)

-- @node: def:testing-quantile-slack
/-- For a [real testing budget](hyp:δ), [the testing-tail expression](goal) is (1 - sqrt(δ × (1 - δ / 4))) / 2. The real square root is total. Positivity assumptions and the strict quantile slack are properties established separately for the intended budget.

Source: `sections/appendix/sec_main_proof.tex:307–309`.
@realizes b(the testing-bound function of the Hellinger budget) -/
noncomputable def TestingQuantileSlack (δ : ℝ) : ℝ :=
  (1 - Real.sqrt (δ * (1 - δ / 4))) / 2

end Definitions

namespace Assumptions

-- @node: ass:tolerances-vanish
/-- For a [regression-radius sequence](hyp:εγ) and an [auxiliary-radius sequence](hyp:εα), [vanishing tolerances](goal) means that both real sequences tend to zero as the sample index tends to infinity. This predicate imposes no separate nonnegativity condition. -/
def TolerancesVanish (εγ εα : ℕ → ℝ) : Prop :=
  Tendsto εγ atTop (nhds 0) ∧ Tendsto εα atTop (nhds 0)

/-- For a [floor constant](hyp:cmin), a [regression-radius sequence](hyp:εγ), and an [auxiliary-radius sequence](hyp:εα), [the mixed-bias tolerance floor](goal) requires positive cmin and one index beyond which both radii are at least cmin / sqrt(N). The constant is chosen before all sufficiently large sample counts.

@realizes c_{\min}(the positive floor constant independent of sample size) -/
def MainMixedBiasToleranceFloor (cmin : ℝ) (εγ εα : ℕ → ℝ) : Prop :=
  0 < cmin ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    cmin / Real.sqrt N ≤ εγ N ∧ cmin / Real.sqrt N ≤ εα N

/-- For a [floor constant](hyp:cmin), a [regression-radius sequence](hyp:εγ), and an [auxiliary-radius sequence](hyp:εα), [the main-theorem tolerance floor](goal) requires positive cmin and a common eventual lower bound cmin / sqrt(N) for both sequences. It is the same eventual-floor condition used in the mixed-bias setting. -/
def MainToleranceFloor (cmin : ℝ) (εγ εα : ℕ → ℝ) : Prop :=
  0 < cmin ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    cmin / Real.sqrt N ≤ εγ N ∧ cmin / Real.sqrt N ≤ εα N

-- @node: ass:bk-5
/-- For a [natural sample count](hyp:N), [the partition-count premise](goal) requires N to be strictly positive. It adds no further growth or partition constraint. -/
def Bk5 (N : ℕ) : Prop := 0 < N

-- keep: Currently unused saved-checkpoint/API compatibility endpoint Bk10 in Risk; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [a natural sample count](hyp:N), [the empirical-mean sample-count condition is N≥1](goal). -/
def Bk10 (N : ℕ) : Prop := 1 ≤ N

/-- For [the evaluation sample count](hyp:N), [the empirical-mean domain
condition requires at least one observation](goal). -/
-- @node: ass:bk-17
def Bk17 (N : ℕ) : Prop := 1 ≤ N

end Assumptions

/-- For a [quantile level](hyp:ξ) with [one half less than ξ less than one](hyp:hξ), [the testing-tail expression at budget (2ξ - 1)² / 4 is strictly greater than 1 - ξ](goal). The strict gap is derived arithmetic, and is not an additional rate-theorem assumption. -/
lemma testing_quantile_slack_strict (ξ : ℝ) (hξ : 1 / 2 < ξ ∧ ξ < 1) :
    1 - ξ < Definitions.TestingQuantileSlack ((2 * ξ - 1) ^ 2 / 4) := by
  simpa only [Definitions.TestingQuantileSlack] using
    RateArithmeticComponents.testing_slack_strict ξ hξ.1

-- keep: Currently unused saved-checkpoint/API compatibility endpoint absoluteErrorQuantile_nonneg in Risk; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For a [probability law](hyp:R), an [estimator](hyp:f) with [measurability](hyp:hf), a [target value](hyp:target), and a [quantile level](hyp:ξ) [strictly between zero and one](hyp:hξ), [the lower absolute-error quantile is nonnegative](goal). The quantile uses the same weak CDF threshold as the minimax definition. -/
lemma absoluteErrorQuantile_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (R : ProbabilityMeasure Ω) (f : Ω → ℝ) (hf : Measurable f)
    (target ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1) :
    0 ≤ absoluteErrorQuantile (R : Measure Ω) f target ξ := by
  exact QuantileComponents.absolute_error_quantile_nonneg R f hf target ξ hξ

/-- Fix a [two-law target](hyp:χ), a [sample count](hyp:N) with [positive count](hyp:hN), a [quantile level](hyp:ξ) with [level strictly between zero and one](hyp:hξ), and a [candidate law-pair class](hyp:classOfLaws). Let [s](hyp:s) be the error threshold and [b](hyp:b) the testing lower bound. If [b is strictly greater than 1 - ξ](hyp:hb) and [b bounds the real conversion of the estimator-infimum and candidate-supremum tail probability from below](hyp:hprob), [the nonnegative extended minimax quantile risk is at least ENNReal.ofReal s](goal). Every tail event uses the original independent joint sample law and the target at the same candidate pair. No maximizing candidate or bounded estimator is required. -/
lemma csMinimaxRisk_ge_of_testing_bound
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (N : ℕ) (hN : 0 < N) (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1)
    (classOfLaws : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (s b : ℝ) (hb : 1 - ξ < b)
    (hprob : b ≤ (⨅ f : {f : JointSample Z W N → ℝ // Measurable f},
      ⨆ PQ : classOfLaws, jointSampleLaw PQ.val.1 PQ.val.2 N
        {x | s ≤ |f.val x - χ PQ.val.1 PQ.val.2|}).toReal) :
    ENNReal.ofReal s ≤ Definitions.CsMinimaxRisk χ N hN ξ hξ classOfLaws := by
  let R : classOfLaws → ProbabilityMeasure (JointSample Z W N) := fun PQ =>
    ⟨jointSampleLaw PQ.val.1 PQ.val.2 N, by
      dsimp [jointSampleLaw]
      infer_instance⟩
  exact QuantileComponents.minimax_quantile_ge_of_testing_bound R
    (fun PQ => χ PQ.val.1 PQ.val.2) ξ s b hξ.2 hb hprob

-- keep: Currently unused saved-checkpoint/API compatibility endpoint csMinimaxRisk_le_of_uniform_bias_variance in Risk; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Fix a [two-law target](hyp:χ), a [sample count](hyp:N) with [positive count](hyp:hN), a [quantile level](hyp:ξ) with [level strictly between zero and one](hyp:hξ), and a [candidate law-pair class](hyp:classOfLaws). Take an [estimator](hyp:f) with [measurability](hyp:hf) and [square-integrability under every candidate joint sample law](hyp:hf2). For a [bias bound](hyp:b), a [variance bound](hyp:v), and a [tail width](hyp:t) with [positive width](hyp:ht), assume [uniform absolute bias at most b](hyp:hbias), [uniform variance at most v](hyp:hvar), and [v / t² at most 1 - ξ](hyp:hbudget). [The minimax quantile risk is at most ENNReal.ofReal (b + t)](goal). All hypotheses and the conclusion use the same independent two-sample experiment. -/
lemma csMinimaxRisk_le_of_uniform_bias_variance
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (N : ℕ) (hN : 0 < N) (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1)
    (classOfLaws : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (f : JointSample Z W N → ℝ) (hf : Measurable f)
    (hf2 : ∀ PQ : classOfLaws, MemLp f 2 (jointSampleLaw PQ.val.1 PQ.val.2 N))
    (b v t : ℝ) (ht : 0 < t)
    (hbias : ∀ PQ : classOfLaws,
      |(∫ x, f x ∂jointSampleLaw PQ.val.1 PQ.val.2 N) - χ PQ.val.1 PQ.val.2| ≤ b)
    (hvar : ∀ PQ : classOfLaws,
      ProbabilityTheory.variance f (jointSampleLaw PQ.val.1 PQ.val.2 N) ≤ v)
    (hbudget : v / t ^ 2 ≤ 1 - ξ) :
    Definitions.CsMinimaxRisk χ N hN ξ hξ classOfLaws ≤ ENNReal.ofReal (b + t) := by
  let R : classOfLaws → ProbabilityMeasure (JointSample Z W N) := fun PQ =>
    ⟨jointSampleLaw PQ.val.1 PQ.val.2 N, by
      dsimp [jointSampleLaw]
      infer_instance⟩
  exact UpperQuantileComponents.minimax_quantile_le_of_uniform_bias_variance R
    (fun PQ => χ PQ.val.1 PQ.val.2) f hf hf2 ξ b v t hξ.1 ht hbias hvar hbudget

end Papers.GeneralFunctional
