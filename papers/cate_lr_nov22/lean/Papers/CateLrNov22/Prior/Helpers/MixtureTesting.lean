module
public import Papers.CateLrNov22.Prior.Helpers.TestingDefinitions

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory ProbabilityTheory
open scoped ENNReal
/-- If [Delta is nonnegative and the two targets are separated by at least twice
Delta](hyp:hsep), and [the null sample law and the prior mixture of alternative
sample laws are probability measures](hyp:hTV), then [the infimum over measurable
estimators of the larger of the null error probability and the worst alternative
error probability, using distance threshold Delta, is at least one half of one minus
the total variation distance between the null and mixture sample laws](goal). -/
lemma fano_method {Z I T : Type*} [MeasurableSpace Z] [MeasurableSpace I]
    [MeasurableSpace T] [MetricSpace T] [BorelSpace T]
    (P0 : Measure Z) [IsProbabilityMeasure P0] (K : Kernel I Z) [IsMarkovKernel K]
    (pi : Measure I) [IsProbabilityMeasure pi] (T0 T1 : T) (Delta : ℝ) (n : ℕ)
    (hsep : assumption_fano_method_target_separation T0 T1 Delta)
    (hTV : assumption_pin_21 (sampleLaw P0 n) (mixtureSample pi K n)) :
    ENNReal.ofReal ((1-total_variation (sampleLaw P0 n) (mixtureSample pi K n))/2) ≤
    ⨅ T_hat : {f : (Fin n → Z) → T // Measurable f},
      max (sampleLaw P0 n {s | Delta ≤ dist (T_hat.1 s) T0})
        (⨆ i, sampleLaw (K i) n {s | Delta ≤ dist (T_hat.1 s) T1}) := by
  let : IsProbabilityMeasure (sampleLaw P0 n) := hTV.1
  let : IsProbabilityMeasure (mixtureSample pi K n) := hTV.2
  refine le_iInf fun T_hat => ?_
  have htest := Causalean.Stat.half_one_sub_tvDist_le_max_error
    (P₀ := sampleLaw P0 n) (P₁ := mixtureSample pi K n) T_hat.2 hsep.2
  have hmix : mixtureSample pi K n {s | Delta ≤ dist (T_hat.1 s) T1} ≤
      ⨆ i, sampleLaw (K i) n {s | Delta ≤ dist (T_hat.1 s) T1} := by
    rw [mixtureSample, Measure.bind_apply
      (Causalean.Stat.measurableSet_error T_hat.2 T1 Delta) (Kernel.aemeasurable _)]
    calc
      _ ≤ ∫⁻ _ : I, (⨆ i, sampleLaw (K i) n
          {s | Delta ≤ dist (T_hat.1 s) T1}) ∂pi :=
        lintegral_mono fun i => le_iSup
          (fun i => sampleLaw (K i) n {s | Delta ≤ dist (T_hat.1 s) T1}) i
      _ = _ := by simp
  have htest' := ENNReal.ofReal_le_ofReal htest
  simp only [Measure.real, ENNReal.ofReal_max,
    ENNReal.ofReal_toReal (measure_ne_top _ _)] at htest'
  exact htest'.trans (max_le_max le_rfl hmix)
end Papers.CateLrNov22.Prior
