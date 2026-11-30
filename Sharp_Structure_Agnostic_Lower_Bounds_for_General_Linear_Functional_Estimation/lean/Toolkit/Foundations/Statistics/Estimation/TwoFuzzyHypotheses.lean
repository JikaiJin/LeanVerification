module

public import Causalean.Stat.Minimax.SharpHellinger
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ENNReal.Basic
public import Mathlib.Data.ENNReal.Operations
public import Mathlib.Data.ENNReal.Real
public import Mathlib.Data.FunLike.Basic
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Basic
public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Defs
public import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Lattice
public import Mathlib.Order.Notation
public import Mathlib.Order.SetNotation
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Tactic.CancelDenoms.Core
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.Linarith.Preprocessing
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Defs

/-!
# Two fuzzy hypotheses via Hellinger distance

Minimax estimation lower bounds from two prior mixtures with separated functional values.
The probability kernel packages exactly measurable parametrization of observation laws.
Only the two separation sets must be measurable; the target itself need not be measurable.
Squared Hellinger distance is the unhalved normalization, ranging from zero to two.

The main result is `two_fuzzy_hypotheses_hellinger`. Supporting results bound mixture
event probabilities outside exceptional parameter sets and relate threshold testing errors
to the worst estimation error probability. The minimax quantity is defined in extended
nonnegative reals, with a conversion theorem identifying its real infimum and supremum.

Reference: Tsybakov, Introduction to Nonparametric Estimation (2009), §2.7.4,
Theorem 2.15(ii), equation (2.103), under Theorem 2.14(i).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Causalean.Stat.Minimax

namespace Toolkit.Foundations.Statistics.Estimation

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]

/-- For [an observation experiment](hyp:P), [a target functional](hyp:F),
[an estimator](hyp:estimator), and [an error radius](hyp:s), the
[worst error probability](goal) is the supremum, over all parameters, of the
probability that the absolute estimation error is at least the radius. -/
noncomputable def worstErrorProbability (P : Kernel Θ X) (F : Θ → ℝ)
    (estimator : X → ℝ) (s : ℝ) : ℝ≥0∞ :=
  ⨆ θ, P θ {x | s ≤ |estimator x - F θ|}

/-- For [an observation experiment](hyp:P), [a target functional](hyp:F), and
[an error radius](hyp:s), the [minimax error probability](goal) is the infimum
over all measurable real-valued estimators of their worst error probabilities. -/
noncomputable def minimaxErrorProbability (P : Kernel Θ X) (F : Θ → ℝ)
    (s : ℝ) : ℝ≥0∞ :=
  ⨅ estimator : {f : X → ℝ // Measurable f},
    worstErrorProbability P F estimator.1 s

/-- If [every observation law is a probability measure](hyp:hP),
[the worst error probability is at most one](goal). -/
theorem worstErrorProbability_le_one (P : Kernel Θ X)
    (hP : ∀ θ, IsProbabilityMeasure (P θ)) (F : Θ → ℝ)
    (estimator : X → ℝ) (s : ℝ) :
    worstErrorProbability P F estimator s ≤ 1 := by
  apply iSup_le
  intro θ
  let := hP θ
  exact prob_le_one

/-- If [every observation law is a probability measure](hyp:hP),
[the minimax error probability is at most one](goal). -/
theorem minimaxErrorProbability_le_one (P : Kernel Θ X)
    (hP : ∀ θ, IsProbabilityMeasure (P θ)) (F : Θ → ℝ) (s : ℝ) :
    minimaxErrorProbability P F s ≤ 1 := by
  exact (iInf_le (fun estimator : {f : X → ℝ // Measurable f} =>
    worstErrorProbability P F estimator.1 s) ⟨fun _ => 0, measurable_const⟩).trans
      (worstErrorProbability_le_one P hP F _ s)

/-- If [every observation law is a probability measure](hyp:hP),
[each parameter's real error probability is bounded by the real worst error
probability](goal). -/
theorem errorProbability_le_worst (P : Kernel Θ X)
    (hP : ∀ θ, IsProbabilityMeasure (P θ)) (F : Θ → ℝ)
    (estimator : X → ℝ) (s : ℝ) (θ : Θ) :
    (P θ).real {x | s ≤ |estimator x - F θ|} ≤
      (worstErrorProbability P F estimator s).toReal := by
  exact ENNReal.toReal_mono
    (ne_top_of_le_ne_top ENNReal.one_ne_top (worstErrorProbability_le_one P hP F estimator s))
    (le_iSup (fun θ => P θ {x | s ≤ |estimator x - F θ|}) θ)

/-- If [every observation law is a probability measure](hyp:hP), then [the real
value of the minimax error probability equals the infimum over measurable estimators
of the supremum of the real parameterwise error probabilities](goal). -/
theorem minimaxErrorProbability_toReal (P : Kernel Θ X)
    (hP : ∀ θ, IsProbabilityMeasure (P θ)) (F : Θ → ℝ) (s : ℝ) :
    (minimaxErrorProbability P F s).toReal =
      ⨅ estimator : {f : X → ℝ // Measurable f},
        ⨆ θ, (P θ).real {x | s ≤ |estimator.1 x - F θ|} := by
  unfold minimaxErrorProbability
  rw [ENNReal.toReal_iInf (f := fun estimator : {f : X → ℝ // Measurable f} =>
    worstErrorProbability P F estimator.1 s) (fun estimator =>
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (worstErrorProbability_le_one P hP F estimator.1 s))]
  congr 1
  funext estimator
  unfold worstErrorProbability
  apply ENNReal.toReal_iSup
  intro θ
  let := hP θ
  exact measure_ne_top (P θ) _

/-- For a probability prior, suppose [all observation laws are probability measures](hyp:hP),
[the good parameter set is measurable](hyp:hG), and [the observation event is
measurable](hyp:hE). If [a nonnegative constant bounds the event probability on every
good parameter](hyp:hR,hgood), then [the event probability under the prior mixture is
at most that constant plus the prior probability of the bad parameters](goal).

The bound integrates an indicator of the bad parameter set. It requires measurability
only of the good set and the observation event.
-/
theorem mixture_event_le_uniform_add_compl (μ : Measure Θ) [IsProbabilityMeasure μ]
    (P : Kernel Θ X) (hP : ∀ θ, IsProbabilityMeasure (P θ))
    {G : Set Θ} {E : Set X} (hG : MeasurableSet G) (hE : MeasurableSet E)
    {R : ℝ} (hR : 0 ≤ R) (hgood : ∀ θ ∈ G, (P θ).real E ≤ R) :
    (μ.bind P).real E ≤ R + μ.real Gᶜ := by
  have hbound : (μ.bind P) E ≤ ENNReal.ofReal R + μ Gᶜ := by
    rw [Measure.bind_apply hE P.aemeasurable]
    calc
      ∫⁻ θ, P θ E ∂μ ≤
          ∫⁻ θ, ENNReal.ofReal R + Gᶜ.indicator (fun _ => (1 : ℝ≥0∞)) θ ∂μ := by
        apply lintegral_mono
        intro θ
        let := hP θ
        by_cases hθ : θ ∈ G
        · simpa [Set.indicator_of_notMem, hθ] using
            (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top (P θ) E) hR).mpr
              (hgood θ hθ)
        · simpa [Set.indicator_of_mem, hθ] using
            (prob_le_one : P θ E ≤ 1).trans (le_add_self)
      _ = ENNReal.ofReal R + μ Gᶜ := by
        rw [lintegral_add_right _ (measurable_const.indicator hG.compl)]
        simp [lintegral_indicator hG.compl]
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, measure_ne_top μ Gᶜ⟩) hbound
  simpa [measureReal_def, ENNReal.toReal_add, ENNReal.toReal_ofReal hR] using hreal

/-- Suppose [the observation experiment consists of probability laws](hyp:hP),
[the estimator is measurable](hyp:ht), and [the two functional separation sets are
measurable](hyp:hmeas0,hmeas1). If [the first prior has at least one minus its exceptional
mass below the lower center](hyp:hsep0) and [the second has at least one minus its
exceptional mass above the upper center](hyp:hsep1), then [the sum of the two mixture
testing errors at the midpoint is at most twice the worst estimation error probability
plus the two exceptional masses](goal). -/
theorem threshold_mixture_errors_le (P : Kernel Θ X)
    (hP : ∀ θ, IsProbabilityMeasure (P θ)) (F : Θ → ℝ)
    (μ₀ μ₁ : Measure Θ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {t : X → ℝ} (ht : Measurable t) (c s β₀ β₁ : ℝ)
    (hmeas0 : MeasurableSet {θ | F θ ≤ c})
    (hmeas1 : MeasurableSet {θ | c + 2 * s ≤ F θ})
    (hsep0 : 1 - β₀ ≤ μ₀.real {θ | F θ ≤ c})
    (hsep1 : 1 - β₁ ≤ μ₁.real {θ | c + 2 * s ≤ F θ}) :
    (μ₀.bind P).real {x | c + s ≤ t x} +
        (μ₁.bind P).real {x | c + s ≤ t x}ᶜ ≤
      2 * (worstErrorProbability P F t s).toReal + β₀ + β₁ := by
  have hA : MeasurableSet {x | c + s ≤ t x} :=
    measurableSet_le measurable_const ht
  have h₀ := mixture_event_le_uniform_add_compl μ₀ P hP hmeas0 hA
    ENNReal.toReal_nonneg (R := (worstErrorProbability P F t s).toReal) (by
      intro θ hθ
      let := hP θ
      apply le_trans (measureReal_mono (show {x | c + s ≤ t x} ⊆
          {x | s ≤ |t x - F θ|} from ?_)) (errorProbability_le_worst P hP F t s θ)
      intro x hx
      have habs := le_abs_self (t x - F θ)
      change F θ ≤ c at hθ
      change c + s ≤ t x at hx
      change s ≤ |t x - F θ|
      linarith)
  have h₁ := mixture_event_le_uniform_add_compl μ₁ P hP hmeas1 hA.compl
    ENNReal.toReal_nonneg (R := (worstErrorProbability P F t s).toReal) (by
      intro θ hθ
      let := hP θ
      apply le_trans (measureReal_mono (show {x | c + s ≤ t x}ᶜ ⊆
          {x | s ≤ |t x - F θ|} from ?_)) (errorProbability_le_worst P hP F t s θ)
      intro x hx
      have habs := neg_le_abs (t x - F θ)
      change c + 2 * s ≤ F θ at hθ
      have hx' : t x < c + s := lt_of_not_ge hx
      change s ≤ |t x - F θ|
      linarith)
  have hcomp0 : μ₀.real {θ | F θ ≤ c}ᶜ = 1 - μ₀.real {θ | F θ ≤ c} := by
    exact probReal_compl_eq_one_sub hmeas0
  have hcomp1 : μ₁.real {θ | c + 2 * s ≤ F θ}ᶜ =
      1 - μ₁.real {θ | c + 2 * s ≤ F θ} := by
    exact probReal_compl_eq_one_sub hmeas1
  rw [hcomp0] at h₀
  rw [hcomp1] at h₁
  linarith

/-- Under [probability observation laws](hyp:hP) and [a measurable estimator](hyp:ht),
suppose [the two separation sets are measurable](hyp:hmeas0,hmeas1) and [the two priors
put at least one minus their respective exceptional masses on those sets](hyp:hsep0,hsep1).
If [the mixture squared Hellinger distance is at most the budget](hyp:hH) and [the budget
is below two](hyp:halpha), then [the estimator's worst error probability is at least
half of one minus the sharp Hellinger testing term, minus half the sum of the exceptional
masses](goal).

The Hellinger budget's nonnegativity follows from `hellingerSqMeasure_bounds`; it is
not an extra assumption. Use the complement threshold as the test because the budget
is stated in the order mixture one, mixture zero.
-/
theorem worstErrorProbability_ge_of_hellinger (P : Kernel Θ X)
    (hP : ∀ θ, IsProbabilityMeasure (P θ)) (F : Θ → ℝ)
    (μ₀ μ₁ : Measure Θ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {t : X → ℝ} (ht : Measurable t) (c s β₀ β₁ α : ℝ)
    (hmeas0 : MeasurableSet {θ | F θ ≤ c})
    (hmeas1 : MeasurableSet {θ | c + 2 * s ≤ F θ})
    (hsep0 : 1 - β₀ ≤ μ₀.real {θ | F θ ≤ c})
    (hsep1 : 1 - β₁ ≤ μ₁.real {θ | c + 2 * s ≤ F θ})
    (hH : hellingerSqMeasure (μ₁.bind P) (μ₀.bind P) ≤ α) (halpha : α < 2) :
    (1 - Real.sqrt (α * (1 - α / 4))) / 2 - (β₀ + β₁) / 2 ≤
      (worstErrorProbability P F t s).toReal := by
  let : IsMarkovKernel P := ⟨hP⟩
  have hA : MeasurableSet {x | c + s ≤ t x} :=
    measurableSet_le measurable_const ht
  have hα : 0 ≤ α := (hellingerSqMeasure_bounds (μ₁.bind P) (μ₀.bind P)).1.trans hH
  have htest := binary_test_error_ge_of_hellinger_budget
    (μ₁.bind P) (μ₀.bind P) hα halpha hH hA.compl
  have hreal := (ENNReal.ofReal_le_iff_le_toReal (by finiteness)).mp htest
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at hreal
  simp only [compl_compl] at hreal
  have hupper := threshold_mixture_errors_le P hP F μ₀ μ₁ ht c s β₀ β₁
    hmeas0 hmeas1 hsep0 hsep1
  simp only [measureReal_def] at hupper
  linarith

-- The textbook domain restrictions are retained in the public API. The preceding
-- stronger estimator-wise bound already applies without these three restrictions.
/-- For [a measurably parameterized family of probability observation laws](hyp:hP),
suppose [the error radius is positive](hyp:hs), [both exceptional-mass budgets are
nonnegative and strictly below one](hyp:hbeta0,hbeta1), and [the lower and upper functional separation
sets are measurable](hyp:hmeas0,hmeas1). If [the first prior puts at least one minus
its exceptional mass below the lower center](hyp:hsep0), [the second puts at least one
minus its exceptional mass at least twice the radius above that center](hyp:hsep1),
[the squared Hellinger distance between the two mixture laws is at most the budget](hyp:hH),
and [that budget is below two](hyp:halpha), then [the infimum over measurable estimators
of the supremum error probability is at least half of one minus the square root of
the Hellinger budget times one minus one quarter of that budget, minus half of the sum
of the two exceptional masses](goal).

This is Tsybakov's two fuzzy hypotheses lower bound, Theorem 2.15(ii), equation (2.103).
The proof forms the minimax quantity in extended nonnegative reals and then converts it
to reals. Its bound by one makes this conversion finite; `minimaxErrorProbability_toReal`
identifies it with the real infimum and supremum appearing in this statement.
-/
theorem two_fuzzy_hypotheses_hellinger (P : Kernel Θ X)
    (hP : ∀ θ, IsProbabilityMeasure (P θ)) (F : Θ → ℝ)
    (μ₀ μ₁ : Measure Θ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (c s β₀ β₁ α : ℝ) (hs : 0 < s)
    (hbeta0 : 0 ≤ β₀ ∧ β₀ < 1) (hbeta1 : 0 ≤ β₁ ∧ β₁ < 1)
    (hmeas0 : MeasurableSet {θ | F θ ≤ c})
    (hmeas1 : MeasurableSet {θ | c + 2 * s ≤ F θ})
    (hsep0 : 1 - β₀ ≤ μ₀.real {θ | F θ ≤ c})
    (hsep1 : 1 - β₁ ≤ μ₁.real {θ | c + 2 * s ≤ F θ})
    (hH : hellingerSqMeasure (μ₁.bind P) (μ₀.bind P) ≤ α) (halpha : α < 2) :
    (1 - Real.sqrt (α * (1 - α / 4))) / 2 - (β₀ + β₁) / 2 ≤
      ⨅ estimator : {f : X → ℝ // Measurable f},
        ⨆ θ, (P θ).real {x | s ≤ |estimator.1 x - F θ|} := by
  rw [← minimaxErrorProbability_toReal P hP F s]
  apply (ENNReal.ofReal_le_iff_le_toReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top (minimaxErrorProbability_le_one P hP F s))).mp
  apply le_iInf
  intro estimator
  apply (ENNReal.ofReal_le_iff_le_toReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top
      (worstErrorProbability_le_one P hP F estimator.1 s))).mpr
  exact worstErrorProbability_ge_of_hellinger P hP F μ₀ μ₁ estimator.2 c s β₀ β₁ α
    hmeas0 hmeas1 hsep0 hsep1 hH halpha

end Toolkit.Foundations.Statistics.Estimation
