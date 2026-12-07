module

public import Mathlib.Tactic.Linarith
public import Papers.GeneralFunctional.Helpers.Readings
public import Toolkit.Foundations.Statistics.Estimation.TwoFuzzyHypotheses

/-!
# Point-null fuzzy testing under the source's measurability assumptions

The null is a single parameter. Only the alternative separation event must be
measurable. The proof reuses the curated mixture-event bound and sharp
Hellinger testing inequality without assuming a globally measurable target.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open Causalean.Stat.Minimax
open Toolkit.Foundations.Statistics.Estimation

namespace Papers.GeneralFunctional.TestingComponents

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]

/-- Assume [normalization of every law in the indexed family (`∀ (θ : Θ), IsProbabilityMeasure (P θ)`)](hyp:hP); [measurability (`Measurable t`)](hyp:ht); [the numerical bounds `F θ₀ ≤ c`](hyp:hnull); [measurability of the set (`MeasurableSet {θ | c + 2 * s ≤ F θ}`)](hyp:hG); [the numerical bounds `μ {θ | c + 2 * s ≤ F θ} = 1`](hyp:hmass); [the numerical bounds `Causalean.Stat.Minimax.hellingerSqMeasure (P θ₀) (μ.bind ⇑P) ≤ α`](hyp:hH); [the numerical bounds `α < 2`](hyp:hα). Then [The worst error probability is at least one half of 1−sqrt(α(1−α/4))](goal).

The point-null threshold reduction only integrates the measurable upper
separation event; the null error is bounded directly at its one parameter.

In notation: `(1 - √(α * (1 - α / 4))) / 2 ≤ (Toolkit.Foundations.Statistics.Estimation.worstErrorProbability P F t s).toReal`. -/
theorem point_null_worst_error_ge
    (P : Kernel Θ X) (hP : ∀ θ, IsProbabilityMeasure (P θ))
    (F : Θ → ℝ) (μ : Measure Θ) [IsProbabilityMeasure μ]
    (θ₀ : Θ) (c s α : ℝ) {t : X → ℝ} (ht : Measurable t)
    (hnull : F θ₀ ≤ c)
    (hG : MeasurableSet {θ | c + 2 * s ≤ F θ})
    (hmass : μ {θ | c + 2 * s ≤ F θ} = 1)
    (hH : hellingerSqMeasure (P θ₀) (μ.bind P) ≤ α) (hα : α < 2) :
    (1 - Real.sqrt (α * (1 - α / 4))) / 2 ≤
      (worstErrorProbability P F t s).toReal := by
  let : IsMarkovKernel P := ⟨hP⟩
  let : IsProbabilityMeasure (P θ₀) := hP θ₀
  let A : Set X := {x | c + s ≤ t x}
  have hA : MeasurableSet A := measurableSet_le measurable_const ht
  let R : ℝ := (worstErrorProbability P F t s).toReal
  have hzero : (P θ₀).real A ≤ R := by
    apply le_trans (measureReal_mono (show A ⊆ {x | s ≤ |t x - F θ₀|} from ?_))
      (errorProbability_le_worst P hP F t s θ₀)
    intro x hx
    have habs := le_abs_self (t x - F θ₀)
    change c + s ≤ t x at hx
    change s ≤ |t x - F θ₀|
    linarith
  have hmix := mixture_event_le_uniform_add_compl μ P hP hG hA.compl
    (R := R) ENNReal.toReal_nonneg (by
      intro θ hθ
      let : IsProbabilityMeasure (P θ) := hP θ
      apply le_trans (measureReal_mono (show Aᶜ ⊆ {x | s ≤ |t x - F θ|} from ?_))
        (errorProbability_le_worst P hP F t s θ)
      intro x hx
      have habs := neg_le_abs (t x - F θ)
      have htx : t x < c + s := lt_of_not_ge hx
      change c + 2 * s ≤ F θ at hθ
      change s ≤ |t x - F θ|
      linarith)
  have hcomp : μ.real {θ | c + 2 * s ≤ F θ}ᶜ = 0 := by
    rw [probReal_compl_eq_one_sub hG]
    simp [measureReal_def, hmass]
  rw [hcomp, add_zero] at hmix
  have hα0 : 0 ≤ α := (hellingerSqMeasure_bounds (P θ₀) (μ.bind P)).1.trans hH
  have htest := binary_test_error_ge_of_hellinger_budget
    (P θ₀) (μ.bind P) hα0 hα hH hA
  have hreal := (ENNReal.ofReal_le_iff_le_toReal (by finiteness)).mp htest
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at hreal
  change 1 - Real.sqrt (α * (1 - α / 4)) ≤ _ at hreal
  change (1 - Real.sqrt (α * (1 - α / 4))) / 2 ≤ R
  change ((P θ₀) A).toReal ≤ R at hzero
  change ((μ.bind P) Aᶜ).toReal ≤ R at hmix
  linarith

/-- With [for every `(θ : Θ)`, total mass one for the measure `(P θ)`](hyp:hP); [the bound `F θ₀ ≤ c`](hyp:hnull); [measurability of the set `{θ | c + 2 * s ≤ F θ}`](hyp:hG); [the bound `μ {θ | c + 2 * s ≤ F θ} = 1`](hyp:hmass); [the bound `Causalean.Stat.Minimax.hellingerSqMeasure (P θ₀) (μ.bind ⇑P) ≤ α`](hyp:hH); [the strict bound `α < 2`](hyp:hα), [Infimizing the estimator-wise point-null testing lower bound gives the
source's exact minimax probability constant, without a target measurability premise](goal). -/
theorem point_null_minimax_error_ge
    (P : Kernel Θ X) (hP : ∀ θ, IsProbabilityMeasure (P θ))
    (F : Θ → ℝ) (μ : Measure Θ) [IsProbabilityMeasure μ]
    (θ₀ : Θ) (c s α : ℝ) (hnull : F θ₀ ≤ c)
    (hG : MeasurableSet {θ | c + 2 * s ≤ F θ})
    (hmass : μ {θ | c + 2 * s ≤ F θ} = 1)
    (hH : hellingerSqMeasure (P θ₀) (μ.bind P) ≤ α) (hα : α < 2) :
    (1 - Real.sqrt (α * (1 - α / 4))) / 2 ≤
      (minimaxErrorProbability P F s).toReal := by
  apply (ENNReal.ofReal_le_iff_le_toReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top (minimaxErrorProbability_le_one P hP F s))).mp
  apply le_iInf
  intro estimator
  apply (ENNReal.ofReal_le_iff_le_toReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top
      (worstErrorProbability_le_one P hP F estimator.1 s))).mpr
  exact point_null_worst_error_ge P hP F μ θ₀ c s α estimator.2 hnull hG hmass hH hα

/-- Assume [for every `θ`, `(P θ)` is a probability measure](hyp:hP); [`F θ₀` is at most `c`](hyp:hnull); [`{θ | c + 2 * s ≤ F θ}` is measurable](hyp:hG); [`μ {θ | c + 2 * s ≤ F θ}` equals `1`](hyp:hmass); [`hellingerSqMeasure (P θ₀) (μ.bind P)` is at most `α`](hyp:hH); [`α` is strictly less than `2`](hyp:hα). Then [The extended-real construction is the real infimum and supremum in the paper's displayed point-null minimax testing theorem](goal). -/
theorem point_null_real_minimax_error_ge
    (P : Kernel Θ X) (hP : ∀ θ, IsProbabilityMeasure (P θ))
    (F : Θ → ℝ) (μ : Measure Θ) [IsProbabilityMeasure μ]
    (θ₀ : Θ) (c s α : ℝ) (hnull : F θ₀ ≤ c)
    (hG : MeasurableSet {θ | c + 2 * s ≤ F θ})
    (hmass : μ {θ | c + 2 * s ≤ F θ} = 1)
    (hH : hellingerSqMeasure (P θ₀) (μ.bind P) ≤ α) (hα : α < 2) :
    (1 - Real.sqrt (α * (1 - α / 4))) / 2 ≤
      ⨅ estimator : {f : X → ℝ // Measurable f},
        ⨆ θ, (P θ).real {x | s ≤ |estimator.1 x - F θ|} := by
  rw [← minimaxErrorProbability_toReal P hP F s]
  exact point_null_minimax_error_ge P hP F μ θ₀ c s α hnull hG hmass hH hα

/-- Assume [a strictly positive half-gap s, a baseline target at most c, and a measurable prior-full set of alternatives whose targets are at least c+2s](hyp:hseparation), and [the null IID sample and prior mixture IID sample having Hellinger square at most an error parameter strictly smaller than two (`Assumptions.FuzzyHellinger P π θ₀ n δ`)](hyp:hhellinger), and [measurability in the parameter of each measurable IID sample event probability (`Assumptions.Pin20 P n`)](hyp:hreading20). Then [The manuscript's full IID point-null fuzzy theorem, with its actual
candidate-law target and full-experiment mixture. The notation reading for
tail events is built into testingMinimaxErrorProbability](goal).

The conclusion in notation is `(1 - √(δ * (1 - δ / 4))) / 2 ≤ testingMinimaxErrorProbability P T n s`. -/
theorem fuzzy_iid_minimax_error_ge
    (P : Θ → ProbabilityMeasure X) (π : ProbabilityMeasure Θ)
    (T : Measure X → ℝ) (θ₀ : Θ) (n : ℕ) (c s δ : ℝ)
    (hseparation : Assumptions.FuzzySeparation P π T θ₀ c s)
    (hhellinger : Assumptions.FuzzyHellinger P π θ₀ n δ)
    (hreading20 : Assumptions.Pin20 P n) :
    (1 - Real.sqrt (δ * (1 - δ / 4))) / 2 ≤
      testingMinimaxErrorProbability P T n s := by
  let K : Kernel Θ (Fin n → X) :=
    ⟨fun θ => Measure.pi (fun _ : Fin n => (P θ : Measure X)),
      Measure.measurable_of_measurable_coe _ hreading20⟩
  have hK : ∀ θ, IsProbabilityMeasure (K θ) := by
    intro θ
    dsimp [K]
    infer_instance
  exact point_null_real_minimax_error_ge K hK (fun θ => T (P θ))
    (π : Measure Θ) θ₀ c s δ hseparation.2.1 hseparation.2.2.1
    hseparation.2.2.2 hhellinger.1 hhellinger.2

end Papers.GeneralFunctional.TestingComponents
