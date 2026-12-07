module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Testing
public import Papers.CateLrNov22.Prior.Helpers.MixtureTesting

/-! Current paper statements over the preserved Prior development. -/

public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open scoped ENNReal BigOperators Topology
noncomputable section

-- PRIOR: Papers.CateLrNov22.Prior.fano_method
-- @node: lem:fano-method
/-- Suppose [the null, alternative, and mixing measures are probability measures](hyp:hlaws), [the experiment assigns the null its target and all alternatives their common target, with nonnegative Delta and target distance at least twice Delta](hyp:hsep), and [alternative sample-event probabilities are measurable in the mixing index](hyp:hmix). For [a whole-sample estimator](hyp:T_hat) [that is measurable](hyp:hT), [the larger of its null error probability and its supremum alternative error probability at threshold Delta is at least one half of one minus the total variation distance between the null sample law and the mixture of alternative sample laws](goal). -/
lemma Results.fanoMethod {Z I T : Type*} [MeasurableSpace Z] [MeasurableSpace I] -- @realizes \varsigma(alternative index in the specified measurable index carrier)
    [MeasurableSpace T] [MetricSpace T] [BorelSpace T] -- @realizes \mathsf d(metric on the actual target carrier)
    (P0 : Measure Z) (Q : I → Measure Z) (pi : Measure I) (T0 T1 : T) (Delta : ℝ) (n : ℕ) -- @realizes P_0(one-observation null probability law) -- @realizes P_\varsigma(family of one-observation alternative probability laws) -- @realizes \pi(probability measure mixing one common alternative index) -- @realizes T_0(fixed metric target of the null law) -- @realizes T_1(fixed common metric target of all alternative laws) -- @realizes \Delta_0(nonnegative target separation threshold)
    (experiment : Option I → Measure Z × T)
    (hlaws : Assumptions.mixtureLaws P0 Q pi) (hsep : Assumptions.mixtureTargets P0 Q experiment T0 T1 Delta)
    (hmix : Assumptions.bk2 Q pi n) (T_hat : (Fin n → Z) → T) (hT : Measurable T_hat) : -- @realizes \hat T(arbitrary measurable estimator based on the whole sample)
    ENNReal.ofReal ((1-totalVariation (sampleLaw P0 n) (mixtureLaw Q pi n))/2) ≤
      max (sampleLaw P0 n {s | Delta ≤ dist (T_hat s) T0})
        (⨆ i, sampleLaw (Q i) n {s | Delta ≤ dist (T_hat s) T1}) := by
  letI : IsProbabilityMeasure P0 := hlaws.1
  letI : IsProbabilityMeasure pi := hlaws.2.2
  letI (i : I) : IsProbabilityMeasure (Q i) := hlaws.2.1 i
  -- Sample-law measurability recovers an observation kernel when n is positive.
  -- At n = 0 all observation laws give the same empty-sample law.
  have hkernel : ∃ K : Kernel I Z, IsMarkovKernel K ∧
      ∀ i, sampleLaw (K i) n = sampleLaw (Q i) n := by
    by_cases hn : n = 0
    · subst n
      refine ⟨Kernel.const I P0, inferInstance, ?_⟩
      intro i
      change Measure.pi (fun _ : Fin 0 => P0) = Measure.pi (fun _ : Fin 0 => Q i)
      congr 1
      funext j
      exact Fin.elim0 j
    · let j : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      have hQ : Measurable Q := by
        apply Measure.measurable_of_measurable_coe
        intro A hA
        have hA' := hmix ((Function.eval j) ⁻¹' A) ((measurable_pi_apply j) hA)
        convert hA' using 1
        funext i
        have hmap : (sampleLaw (Q i) n).map (Function.eval j) = Q i :=
          (measurePreserving_eval (fun _ : Fin n => Q i) j).map_eq
        calc
          Q i A = (sampleLaw (Q i) n).map (Function.eval j) A :=
            (congrArg (fun mu : Measure Z => mu A) hmap).symm
          _ = sampleLaw (Q i) n ((Function.eval j) ⁻¹' A) :=
            Measure.map_apply (measurable_pi_apply j) hA
      let K : Kernel I Z := ⟨Q, hQ⟩
      exact ⟨K, ⟨fun i => hlaws.2.1 i⟩, fun _ => rfl⟩
  obtain ⟨K, hK, hsample⟩ := hkernel
  letI : IsMarkovKernel K := hK
  have hmeas : Measurable (fun i => sampleLaw (K i) n) :=
    Prior.sampleKernel_measurable K n
  have hprob : IsProbabilityMeasure (Prior.mixtureSample pi K n) :=
    isProbabilityMeasure_bind hmeas.aemeasurable
      (Filter.Eventually.of_forall fun i =>
        inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin n => K i)))
  have hmixture : Prior.mixtureSample pi K n = mixtureLaw Q pi n := by
    change pi.bind (fun i => sampleLaw (K i) n) = pi.bind (fun i => sampleLaw (Q i) n)
    congr 1
    funext i
    exact hsample i
  have hbound := Prior.fano_method P0 K pi T0 T1 Delta n
    ⟨hsep.2.2.2.2.1, hsep.2.2.2.2.2⟩
    ⟨inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin n => P0)), hprob⟩
  have hest := hbound.trans (iInf_le _ (⟨T_hat, hT⟩ :
    {f : (Fin n → Z) → T // Measurable f}))
  simpa only [hmixture, hsample, totalVariation] using hest

end
end Papers.CateLrNov22
