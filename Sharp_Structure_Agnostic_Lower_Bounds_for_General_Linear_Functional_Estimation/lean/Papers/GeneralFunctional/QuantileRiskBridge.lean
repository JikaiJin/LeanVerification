module
public import Papers.GeneralFunctional.QuantileComponents
public import Causalean.Stat.Minimax.MinimaxValue
public import Mathlib.Data.ENNReal.Real

public section
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.QuantileComponents
variable {Ω Θ : Type*} [MeasurableSpace Ω]

/-- Assume [nonnegativity `0 ≤ a`](hyp:ha), and [the quantitative bound `a < (⨆ θ, (R θ : Measure Ω) (A θ)).toReal`](hyp:h). Then [A strict worst-case probability bound supplies an actual candidate with
strict slack; the supremum need not be attained](goal).

The conclusion in notation is `∃ θ, a < (↑(R θ)).real (A θ)`. -/
lemma exists_probability_gt_of_iSup_toReal_gt
    (R : Θ → ProbabilityMeasure Ω) (A : Θ → Set Ω)
    (a : ℝ) (ha : 0 ≤ a)
    (h : a < (⨆ θ, (R θ : Measure Ω) (A θ)).toReal) :
    ∃ θ, a < (R θ : Measure Ω).real (A θ) := by
  by_contra hn
  push Not at hn
  have hsup : (⨆ θ, (R θ : Measure Ω) (A θ)) ≤ ENNReal.ofReal a := by
    apply iSup_le
    intro θ
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) ha).2 (hn θ)
  exact (not_lt_of_ge (ENNReal.toReal_le_of_le_ofReal ha hsup)) h

/-- With [measurability of `f`](hyp:hf); [the strict bound `ξ < 1`](hyp:hξ); [the bound `1 - ξ < (⨆ θ, ↑(R θ) {x | s ≤ |f x - T θ|}).toReal`](hyp:h), [Strict tail slack converts directly to the worst-case lower quantile,
without assuming that the worst-case tail probability is attained](goal). -/
theorem worst_quantile_ge_of_strict_tail
    (R : Θ → ProbabilityMeasure Ω) (T : Θ → ℝ)
    (f : Ω → ℝ) (hf : Measurable f) (ξ s : ℝ) (hξ : ξ < 1)
    (h : 1 - ξ < (⨆ θ, (R θ : Measure Ω) {x | s ≤ |f x - T θ|}).toReal) :
    ENNReal.ofReal s ≤ ⨆ θ, ENNReal.ofReal
      (StatLean.HypothesisTesting.quantile
        (fun t => (R θ : Measure Ω).real {x | |f x - T θ| ≤ t}) ξ) := by
  obtain ⟨θ, hθ⟩ := exists_probability_gt_of_iSup_toReal_gt R
    (fun θ => {x | s ≤ |f x - T θ|}) (1 - ξ) (by linarith) h
  exact le_iSup_of_le θ (ENNReal.ofReal_le_ofReal
    (quantile_ge_of_strict_tail (R θ) (fun x => |f x - T θ|)
      (continuous_abs.measurable.comp (hf.sub measurable_const)) ξ s hξ hθ))

/-- Assume [`ξ` is strictly less than `1`](hyp:hξ); [for every `f : {f : Ω → ℝ // Measurable f}`, `1 - ξ` is strictly less than `(⨆ θ, (R θ : Measure Ω) {x | s ≤ |f.val x - T θ|}).toReal`](hyp:h). Then [Uniform strict testing slack bounds the actual infimum over measurable estimators of the supremum of their absolute-error quantiles](goal). -/
theorem minimax_quantile_ge_of_uniform_strict_tail
    (R : Θ → ProbabilityMeasure Ω) (T : Θ → ℝ)
    (ξ s : ℝ) (hξ : ξ < 1)
    (h : ∀ f : {f : Ω → ℝ // Measurable f},
      1 - ξ < (⨆ θ, (R θ : Measure Ω) {x | s ≤ |f.val x - T θ|}).toReal) :
    ENNReal.ofReal s ≤ Causalean.Stat.minimaxValueENNRealOfReal
      (fun (f : {f : Ω → ℝ // Measurable f}) θ =>
        StatLean.HypothesisTesting.quantile
          (fun t => (R θ : Measure Ω).real {x | |f.val x - T θ| ≤ t}) ξ) := by
  apply le_iInf
  intro f
  exact worst_quantile_ge_of_strict_tail R T f.val f.property ξ s hξ (h f)

/-- With [the strict bound `ξ < 1`](hyp:hξ); [the strict bound `1 - ξ < b`](hyp:hb); [the bound `b ≤ (⨅ f, ⨆ θ, ↑(R θ) {x | s ≤ |↑f x - T θ|}).toReal`](hyp:hprob), [A minimax testing lower bound with strict confidence slack implies the
minimax lower-quantile bound. Probability suprema stay finite, including
when the model class has no maximizer](goal). -/
theorem minimax_quantile_ge_of_testing_bound
    (R : Θ → ProbabilityMeasure Ω) (T : Θ → ℝ)
    (ξ s b : ℝ) (hξ : ξ < 1) (hb : 1 - ξ < b)
    (hprob : b ≤ (⨅ f : {f : Ω → ℝ // Measurable f},
      ⨆ θ, (R θ : Measure Ω) {x | s ≤ |f.val x - T θ|}).toReal) :
    ENNReal.ofReal s ≤ Causalean.Stat.minimaxValueENNRealOfReal
      (fun (f : {f : Ω → ℝ // Measurable f}) θ =>
        StatLean.HypothesisTesting.quantile
          (fun t => (R θ : Measure Ω).real {x | |f.val x - T θ| ≤ t}) ξ) := by
  apply minimax_quantile_ge_of_uniform_strict_tail R T ξ s hξ
  intro f
  have hfinite : (⨆ θ, (R θ : Measure Ω) {x | s ≤ |f.val x - T θ|}) ≠ ∞ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    exact iSup_le (fun θ => prob_le_one)
  exact hb.trans_le (hprob.trans (ENNReal.toReal_mono hfinite (iInf_le _ f)))

end Papers.GeneralFunctional.QuantileComponents
