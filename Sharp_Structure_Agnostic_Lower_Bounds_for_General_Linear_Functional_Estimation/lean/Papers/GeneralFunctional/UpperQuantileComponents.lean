module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Moments.Variance
public import Causalean.Stat.Minimax.MinimaxValue
public import StatLean.HypothesisTesting.ForMathlib.QuantileFunction
public import Mathlib.Tactic.Linarith

public section
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.UpperQuantileComponents
variable {Ω Θ : Type*} [MeasurableSpace Ω]

/-- With [for every `(x : Ω)`, nonnegativity of `L x`](hyp:hL); [strict positivity of `ξ`](hyp:hξ); [the bound `ξ ≤ R.real {x | L x ≤ s}`](hyp:hCDF), [A CDF cutoff bounds the lower quantile from above for a nonnegative
loss. No continuity of its distribution or boundedness of the estimator is used](goal). -/
lemma quantile_le_of_cdf_ge (R : Measure Ω) (L : Ω → ℝ)
    (hL : ∀ x, 0 ≤ L x) (ξ s : ℝ) (hξ : 0 < ξ)
    (hCDF : ξ ≤ R.real {x | L x ≤ s}) :
    StatLean.HypothesisTesting.quantile
      (fun t => R.real {x | L x ≤ t}) ξ ≤ s := by
  unfold StatLean.HypothesisTesting.quantile
  apply csInf_le
  · refine ⟨0, ?_⟩
    intro t ht
    by_contra hn
    have ht0 : t < 0 := lt_of_not_ge hn
    have hempty : {x | L x ≤ t} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact (not_lt_of_ge ((hL x).trans hx)) ht0
    change ξ ≤ R.real {x | L x ≤ t} at ht
    simp only [hempty, measureReal_empty] at ht
    exact (not_le_of_gt hξ) ht
  · exact hCDF

/-- With [strict positivity of `ξ`](hyp:hξ); [the bound `ξ ≤ R.real {x | |f x - T| ≤ s}`](hyp:hCDF), [The bound `StatLean.HypothesisTesting.quantile (fun t => R.real {x | |f x - T| ≤ t}) ξ ≤ s` holds](goal). -/
lemma absolute_error_quantile_le_of_cdf_ge (R : Measure Ω)
    (f : Ω → ℝ) (T ξ s : ℝ) (hξ : 0 < ξ)
    (hCDF : ξ ≤ R.real {x | |f x - T| ≤ s}) :
    StatLean.HypothesisTesting.quantile
      (fun t => R.real {x | |f x - T| ≤ t}) ξ ≤ s := by
  exact quantile_le_of_cdf_ge R (fun x => |f x - T|)
    (fun x => abs_nonneg _) ξ s hξ hCDF

/-- Assume [`f` is measurable](hyp:hf); [`ξ` is positive](hyp:hξ); [`(R : Measure Ω).real {x | s < |f x - T|}` is at most `1 - ξ`](hyp:htail). Then [Strict tail events are the exact complements of the weak CDF events; there is no assumption excluding atoms at the cutoff](goal). -/
lemma absolute_error_quantile_le_of_tail_le (R : ProbabilityMeasure Ω)
    (f : Ω → ℝ) (hf : Measurable f) (T ξ s : ℝ) (hξ : 0 < ξ)
    (htail : (R : Measure Ω).real {x | s < |f x - T|} ≤ 1 - ξ) :
    StatLean.HypothesisTesting.quantile
      (fun t => (R : Measure Ω).real {x | |f x - T| ≤ t}) ξ ≤ s := by
  apply absolute_error_quantile_le_of_cdf_ge (R : Measure Ω) f T ξ s hξ
  have hm : MeasurableSet {x | s < |f x - T|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hf.sub measurable_const))
  have heq : {x | |f x - T| ≤ s} = {x | s < |f x - T|}ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
  rw [heq, probReal_compl_eq_one_sub hm]
  linarith

-- keep: Currently unused saved-checkpoint/API compatibility endpoint minimax_quantile_le_of_uniform_cdf in UpperQuantileComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [measurability of `f`](hyp:hf), and [positivity `0 < ξ`](hyp:hξ), and [the quantified bounds and implications `∀ θ, ξ ≤ (R θ : Measure Ω).real {x | |f x - T θ| ≤ s}`](hyp:hCDF). Then [A single measurable estimator with a uniform CDF guarantee bounds the
actual infimum of worst-case lower quantiles](goal).

The conclusion in notation is `(Causalean.Stat.minimaxValueENNRealOfReal fun g θ => StatLean.HypothesisTesting.quantile (fun t => (↑(R θ)).real {x | |↑g x - T θ| ≤ t}) ξ) ≤ ENNReal.ofReal s`. -/
theorem minimax_quantile_le_of_uniform_cdf
    (R : Θ → ProbabilityMeasure Ω) (T : Θ → ℝ)
    (f : Ω → ℝ) (hf : Measurable f) (ξ s : ℝ) (hξ : 0 < ξ)
    (hCDF : ∀ θ, ξ ≤ (R θ : Measure Ω).real {x | |f x - T θ| ≤ s}) :
    Causalean.Stat.minimaxValueENNRealOfReal
      (fun (g : {g : Ω → ℝ // Measurable g}) θ =>
        StatLean.HypothesisTesting.quantile
          (fun t => (R θ : Measure Ω).real {x | |g.val x - T θ| ≤ t}) ξ)
      ≤ ENNReal.ofReal s := by
  apply (iInf_le _ ⟨f, hf⟩).trans
  apply iSup_le
  intro θ
  exact ENNReal.ofReal_le_ofReal
    (absolute_error_quantile_le_of_cdf_ge (R θ : Measure Ω) f (T θ) ξ s hξ (hCDF θ))

/-- Assume [measurability of `f`](hyp:hf), and [finite Lp membership `MemLp f 2 (R : Measure Ω)`](hyp:hf2), and [positivity `0 < ξ`](hyp:hξ), and [positivity `0 < t`](hyp:ht), and [the quantitative bound `|(∫ x, f x ∂(R : Measure Ω)) - T| ≤ b`](hyp:hbias), and [the quantitative bound `ProbabilityTheory.variance f (R : Measure Ω) ≤ v`](hyp:hvar), and [the quantitative bound `v / t ^ 2 ≤ 1 - ξ`](hyp:hbudget). Then [Bias control and Chebyshev's inequality give the source lower-quantile
upper bound; both the score and its distribution may be unbounded](goal).

The conclusion in notation is `StatLean.HypothesisTesting.quantile (fun s => (↑R).real {x | |f x - T| ≤ s}) ξ ≤ b + t`. -/
theorem absolute_error_quantile_le_of_bias_variance
    (R : ProbabilityMeasure Ω) (f : Ω → ℝ) (hf : Measurable f)
    (hf2 : MemLp f 2 (R : Measure Ω)) (T ξ b v t : ℝ)
    (hξ : 0 < ξ) (ht : 0 < t)
    (hbias : |(∫ x, f x ∂(R : Measure Ω)) - T| ≤ b)
    (hvar : ProbabilityTheory.variance f (R : Measure Ω) ≤ v)
    (hbudget : v / t ^ 2 ≤ 1 - ξ) :
    StatLean.HypothesisTesting.quantile
      (fun s => (R : Measure Ω).real {x | |f x - T| ≤ s}) ξ ≤ b + t := by
  apply absolute_error_quantile_le_of_tail_le R f hf T ξ (b + t) hξ
  have hsub : {x | b + t < |f x - T|} ⊆
      {x | t ≤ |f x - ∫ y, f y ∂(R : Measure Ω)|} := by
    intro x hx
    by_contra hn
    have hdev : |f x - ∫ y, f y ∂(R : Measure Ω)| < t := lt_of_not_ge hn
    have htri := abs_sub_le (f x) (∫ y, f y ∂(R : Measure Ω)) T
    change b + t < |f x - T| at hx
    linarith
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hf2 ht
  have hreal : (R : Measure Ω).real
      {x | t ≤ |f x - ∫ y, f y ∂(R : Measure Ω)|} ≤
      ProbabilityTheory.variance f (R : Measure Ω) / t ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal
      (div_nonneg (ProbabilityTheory.variance_nonneg _ _) (sq_nonneg _)) hcheb
  exact (measureReal_mono hsub).trans
    (hreal.trans ((div_le_div_of_nonneg_right hvar (sq_nonneg _)).trans hbudget))

/-- Assume [measurability (`Measurable f`)](hyp:hf); [L2 membership under every indicated law (`∀ (θ : Θ), MemLp f 2 ↑(R θ)`)](hyp:hf2); [positivity of `ξ`](hyp:hξ); [positivity of `t`](hyp:ht); [the quantified bounds `∀ (θ : Θ), |∫ (x : Ω), f x ∂↑(R θ) - T θ| ≤ b`](hyp:hbias); [the quantified bounds `∀ (θ : Θ), ProbabilityTheory.variance f ↑(R θ) ≤ v`](hyp:hvar); [the numerical bounds `v / t ^ 2 ≤ 1 - ξ`](hyp:hbudget). Then [Uniform bias and variance bounds for one measurable estimator yield a
minimax quantile upper bound on the same statistical experiment](goal).

In notation: `(Causalean.Stat.minimaxValueENNRealOfReal fun g θ => StatLean.HypothesisTesting.quantile (fun s => (↑(R θ)).real {x | |↑g x - T θ| ≤ s}) ξ) ≤ ENNReal.ofReal (b + t)`. -/
theorem minimax_quantile_le_of_uniform_bias_variance
    (R : Θ → ProbabilityMeasure Ω) (T : Θ → ℝ)
    (f : Ω → ℝ) (hf : Measurable f)
    (hf2 : ∀ θ, MemLp f 2 (R θ : Measure Ω)) (ξ b v t : ℝ)
    (hξ : 0 < ξ) (ht : 0 < t)
    (hbias : ∀ θ, |(∫ x, f x ∂(R θ : Measure Ω)) - T θ| ≤ b)
    (hvar : ∀ θ, ProbabilityTheory.variance f (R θ : Measure Ω) ≤ v)
    (hbudget : v / t ^ 2 ≤ 1 - ξ) :
    Causalean.Stat.minimaxValueENNRealOfReal
      (fun (g : {g : Ω → ℝ // Measurable g}) θ =>
        StatLean.HypothesisTesting.quantile
          (fun s => (R θ : Measure Ω).real {x | |g.val x - T θ| ≤ s}) ξ)
      ≤ ENNReal.ofReal (b + t) := by
  apply (iInf_le _ ⟨f, hf⟩).trans
  apply iSup_le
  intro θ
  exact ENNReal.ofReal_le_ofReal
    (absolute_error_quantile_le_of_bias_variance
      (R θ) f hf (hf2 θ) (T θ) ξ b v t hξ ht (hbias θ) (hvar θ) hbudget)

end Papers.GeneralFunctional.UpperQuantileComponents
