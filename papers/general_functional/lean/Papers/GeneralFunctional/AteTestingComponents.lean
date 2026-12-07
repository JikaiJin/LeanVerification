module
public import Papers.GeneralFunctional.Helpers.ATEReadings
public import Papers.GeneralFunctional.TestingComponents
public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.AteTestingComponents

/-- Assume [`n` is positive](hyp:hn); [`(PX : Measure (AteCube K))` equals `ateCubeReference K`](hyp:hU); [`ξ` is positive and `ξ` is strictly less than `1`](hyp:hξ); [for every `i`, `(R i : Measure (Fin n → ((AteCube K × Bool) × Bool)))` equals `Measure.pi (fun _ : Fin n => (ateBinaryLaw PX (family i).val.val.1 (family i).val.val.2 (family i).val.property : Measure ((AteCube K × Bool) × Bool)))`](hyp:hR); [for every `f : {f : (Fin n → ((AteCube K × Bool) × Bool)) → ℝ // Measurable f}`, `1 - ξ` is strictly less than `(⨆ i, (R i : Measure (Fin n → ((AteCube K × Bool) × Bool))) {x | s ≤ |f.val x - Definitions.AteAlternativeTarget PX (family i).val.val.2|}).toReal`](hyp:htail). Then [A strict testing tail bound in an embedded experiment bounds the full ATE minimax quantile](goal). -/
lemma minimax_ge_of_subexperiment {I : Type*}
    (K n : ℕ) (hn : 0 < n) (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (ξ s : ℝ) (hξ : 0 < ξ ∧ ξ < 1)
    (classOfPairs : Set {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) //
      IsAteNuisancePair mg.1 mg.2})
    (family : I → classOfPairs)
    (R : I → ProbabilityMeasure (Fin n → ((AteCube K × Bool) × Bool)))
    (hR : ∀ i, (R i : Measure (Fin n → ((AteCube K × Bool) × Bool))) =
      Measure.pi (fun _ : Fin n => (ateBinaryLaw PX (family i).val.val.1
        (family i).val.val.2 (family i).val.property : Measure ((AteCube K × Bool) × Bool))))
    (htail : ∀ f : {f : (Fin n → ((AteCube K × Bool) × Bool)) → ℝ // Measurable f},
      1 - ξ < (⨆ i, (R i : Measure (Fin n → ((AteCube K × Bool) × Bool)))
        {x | s ≤ |f.val x - Definitions.AteAlternativeTarget PX (family i).val.val.2|}).toReal) :
    ENNReal.ofReal s ≤ Definitions.AteMinimaxRisk K n hn PX hU ξ hξ classOfPairs := by
  unfold Definitions.AteMinimaxRisk
  apply le_iInf
  intro f
  have hq := QuantileComponents.worst_quantile_ge_of_strict_tail R
    (fun i => Definitions.AteAlternativeTarget PX (family i).val.val.2)
    f.val f.property ξ s hξ.2 (htail f)
  apply hq.trans
  apply iSup_le
  intro i
  change ENNReal.ofReal (absoluteErrorQuantile (R i : Measure _) f.val
    (Definitions.AteAlternativeTarget PX (family i).val.val.2) ξ) ≤ _
  rw [hR i]
  exact le_iSup_of_le (family i) le_rfl

/-- With [strict positivity of `n`](hyp:hn); [the equality `↑PX = ateCubeReference K`](hyp:hU); [strict positivity of `ξ` and the strict bound `ξ < 1`](hyp:hξ); [for every `(i : I)`, total mass one for the measure `(P i)`](hyp:hP); [for every `(i : I)`, the equality `P i = Measure.pi fun x => ↑(ateBinaryLaw PX (↑↑(family i)).1 (↑↑(family i)).2 ⋯)`](hyp:hLaw); [the bound `-Definitions.AteAlternativeTarget PX (↑↑(family i₀)).2 ≤ a`](hyp:hnull); [measurability of the set `{i | a + 2 * s ≤ -Definitions.AteAlternativeTarget PX (↑↑(family i)).2}`](hyp:hG); [the bound `μ {i | a + 2 * s ≤ -Definitions.AteAlternativeTarget PX (↑↑(family i)).2} = 1`](hyp:hmass); [the bound `Causalean.Stat.Minimax.hellingerSqMeasure (P i₀) (μ.bind ⇑P) ≤ δ`](hyp:hH); [the strict bound `δ < 2`](hyp:hδ); [the strict bound `1 - ξ < (1 - √(δ * (1 - δ / 4))) / 2`](hyp:hslack), [The checked parameter-target point-null theorem yields the actual ATE risk bound after sign reversal](goal). -/
lemma minimax_ge_of_point_null_kernel {I : Type*} [MeasurableSpace I]
    (K n : ℕ) (hn : 0 < n) (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (ξ s a δ : ℝ) (hξ : 0 < ξ ∧ ξ < 1)
    (classOfPairs : Set {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) //
      IsAteNuisancePair mg.1 mg.2})
    (family : I → classOfPairs)
    (P : Kernel I (Fin n → ((AteCube K × Bool) × Bool)))
    (hP : ∀ i, IsProbabilityMeasure (P i))
    (hLaw : ∀ i, P i = Measure.pi (fun _ : Fin n =>
      (ateBinaryLaw PX (family i).val.val.1 (family i).val.val.2
        (family i).val.property : Measure ((AteCube K × Bool) × Bool))))
    (μ : Measure I) [IsProbabilityMeasure μ] (i₀ : I)
    (hnull : -Definitions.AteAlternativeTarget PX (family i₀).val.val.2 ≤ a)
    (hG : MeasurableSet {i | a + 2 * s ≤ -Definitions.AteAlternativeTarget PX (family i).val.val.2})
    (hmass : μ {i | a + 2 * s ≤ -Definitions.AteAlternativeTarget PX (family i).val.val.2} = 1)
    (hH : Causalean.Stat.Minimax.hellingerSqMeasure (P i₀) (μ.bind P) ≤ δ)
    (hδ : δ < 2)
    (hslack : 1 - ξ < (1 - Real.sqrt (δ * (1 - δ / 4))) / 2) :
    ENNReal.ofReal s ≤ Definitions.AteMinimaxRisk K n hn PX hU ξ hξ classOfPairs := by
  let R : I → ProbabilityMeasure (Fin n → ((AteCube K × Bool) × Bool)) := fun i => ⟨P i, hP i⟩
  apply minimax_ge_of_subexperiment K n hn PX hU ξ s hξ classOfPairs family R hLaw
  intro f
  have hb := TestingComponents.point_null_worst_error_ge P hP
    (fun i => -Definitions.AteAlternativeTarget PX (family i).val.val.2)
    μ i₀ a s δ f.property.neg hnull hG hmass hH hδ
  have heq : Toolkit.Foundations.Statistics.Estimation.worstErrorProbability P
      (fun i => -Definitions.AteAlternativeTarget PX (family i).val.val.2) (-f.val) s =
      ⨆ i, (R i : Measure (Fin n → ((AteCube K × Bool) × Bool)))
        {x | s ≤ |f.val x - Definitions.AteAlternativeTarget PX (family i).val.val.2|} := by
    unfold Toolkit.Foundations.Statistics.Estimation.worstErrorProbability
    apply iSup_congr
    intro i
    congr 1
    ext x
    change (s ≤ |-f.val x - -Definitions.AteAlternativeTarget PX (family i).val.val.2|) ↔
      (s ≤ |f.val x - Definitions.AteAlternativeTarget PX (family i).val.val.2|)
    rw [neg_sub_neg, abs_sub_comm]
  rw [heq] at hb
  exact hslack.trans_le hb

end Papers.GeneralFunctional.AteTestingComponents
