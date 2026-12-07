module

public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Tactic.Linarith
public import StatLean.HypothesisTesting.ForMathlib.QuantileFunction

/-!
# Probability tails and the actual error quantile

The source lower generalized inverse is used directly. Its upper level set
is proved nonempty from the distribution of a measurable real random variable.
No boundedness or continuity assumption is imposed on the estimator.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Papers.GeneralFunctional.QuantileComponents

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Assume [measurability (`Measurable L`)](hyp:hL); [the numerical bounds `ξ < 1`](hyp:hξ). Then [Every confidence level below one is attained by some finite CDF cutoff
of a measurable real random variable under a probability law](goal).

In notation: `{t | ξ ≤ (↑R).real {x | L x ≤ t}}.Nonempty`. -/
lemma cdf_superlevel_nonempty (R : ProbabilityMeasure Ω) (L : Ω → ℝ)
    (hL : Measurable L) (ξ : ℝ) (hξ : ξ < 1) :
    {t : ℝ | ξ ≤ (R : Measure Ω).real {x | L x ≤ t}}.Nonempty := by
  let ν : ProbabilityMeasure ℝ := R.map hL.aemeasurable
  have hcdf (t : ℝ) : cdf (ν : Measure ℝ) t =
      (R : Measure Ω).real {x | L x ≤ t} := by
    rw [cdf_eq_real]
    change ((Measure.map L (R : Measure Ω)) (Set.Iic t)).toReal =
      ((R : Measure Ω) {x | L x ≤ t}).toReal
    exact congrArg ENNReal.toReal (Measure.map_apply hL measurableSet_Iic)
  obtain ⟨t, ht⟩ := ((tendsto_cdf_atTop (ν : Measure ℝ)).eventually_const_lt hξ).exists
  rw [hcdf] at ht
  exact ⟨t, ht.le⟩

/-- Assume [measurability (`Measurable L`)](hyp:hL); [the numerical bounds `ξ < 1`](hyp:hξ); [the numerical bounds `1 - ξ < (↑R).real {x | s ≤ L x}`](hyp:htail). Then [Strict tail slack with the source's non-strict error event gives a lower
quantile bound, even when the error law has atoms at the threshold](goal).

In notation: `s ≤ StatLean.HypothesisTesting.quantile (fun t => (↑R).real {x | L x ≤ t}) ξ`. -/
theorem quantile_ge_of_strict_tail (R : ProbabilityMeasure Ω) (L : Ω → ℝ)
    (hL : Measurable L) (ξ s : ℝ) (hξ : ξ < 1)
    (htail : 1 - ξ < (R : Measure Ω).real {x | s ≤ L x}) :
    s ≤ StatLean.HypothesisTesting.quantile
      (fun t => (R : Measure Ω).real {x | L x ≤ t}) ξ := by
  unfold StatLean.HypothesisTesting.quantile
  apply le_csInf (cdf_superlevel_nonempty R L hL ξ hξ)
  intro r hr
  by_contra hnot
  have hrs : r < s := lt_of_not_ge hnot
  have hG : MeasurableSet {x | s ≤ L x} := measurableSet_le measurable_const hL
  have hsub : {x | L x ≤ r} ⊆ {x | s ≤ L x}ᶜ := by
    intro x hx
    exact (lt_of_le_of_lt hx hrs).not_ge
  have hPr : (R : Measure Ω).real {x | L x ≤ r} ≤
      (R : Measure Ω).real {x | s ≤ L x}ᶜ := measureReal_mono hsub
  rw [probReal_compl_eq_one_sub hG] at hPr
  change ξ ≤ (R : Measure Ω).real {x | L x ≤ r} at hr
  linarith

/-- Assume [measurability of `L`](hyp:hL), and [the quantified bounds and implications `∀ x, 0 ≤ L x`](hyp:hL0), and [positivity `0 < ξ ∧ ξ < 1`](hyp:hξ). Then [A pointwise nonnegative real loss has a nonnegative lower quantile at
each confidence level strictly between zero and one](goal).

The conclusion in notation is `0 ≤ StatLean.HypothesisTesting.quantile (fun t => (↑R).real {x | L x ≤ t}) ξ`. -/
theorem quantile_nonneg_of_nonneg (R : ProbabilityMeasure Ω) (L : Ω → ℝ)
    (hL : Measurable L) (hL0 : ∀ x, 0 ≤ L x)
    (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1) :
    0 ≤ StatLean.HypothesisTesting.quantile
      (fun t => (R : Measure Ω).real {x | L x ≤ t}) ξ := by
  unfold StatLean.HypothesisTesting.quantile
  apply le_csInf (cdf_superlevel_nonempty R L hL ξ hξ.2)
  intro r hr
  by_contra hnot
  have hrs : r < 0 := lt_of_not_ge hnot
  have hempty : {x | L x ≤ r} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hx0 := hL0 x
    change L x ≤ r at hx
    linarith
  change ξ ≤ (R : Measure Ω).real {x | L x ≤ r} at hr
  simp only [hempty, measureReal_empty] at hr
  linarith [hξ.1]

/-- Assume [`f` is measurable](hyp:hf); [`ξ` is positive and `ξ` is strictly less than `1`](hyp:hξ). Then [In particular the quantile of absolute estimation error is nonnegative for every measurable real-valued estimator and probability observation law](goal). -/
theorem absolute_error_quantile_nonneg (R : ProbabilityMeasure Ω)
    (f : Ω → ℝ) (hf : Measurable f) (target ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1) :
    0 ≤ StatLean.HypothesisTesting.quantile
      (fun t => (R : Measure Ω).real {x | |f x - target| ≤ t}) ξ := by
  exact quantile_nonneg_of_nonneg R (fun x => |f x - target|)
    (continuous_abs.measurable.comp (hf.sub measurable_const)) (fun x => abs_nonneg _) ξ hξ

end Papers.GeneralFunctional.QuantileComponents
