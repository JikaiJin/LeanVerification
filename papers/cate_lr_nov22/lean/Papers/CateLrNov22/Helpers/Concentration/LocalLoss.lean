module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Concentration.Definitions
public import Papers.CateLrNov22.Prior.Helpers.LocalLossProcess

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

-- PRIOR: Papers.CateLrNov22.Prior.local_loss_process
-- @node: lem:local-loss-process
/-- If [the noise envelope is nonnegative](hyp:hA) and [the function envelope is nonnegative](hyp:hB), [there are positive constants depending only on these envelopes such that, for every sample size of at least one, under independent sampling, a positive localization radius, a failure probability strictly between zero and one, bounded noise, a measurable star-shaped function class with the common function envelope, the required measurability of the localized process suprema, and the localized Rademacher and confidence radius bounds, with probability at least one minus the failure probability, every class member's population and empirical means of its square plus twice its product with noise differ in absolute value by at most one quarter of its squared population L2 norm plus the larger constant times the squared localization radius](goal). -/
lemma Results.localLossProcess (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ cAB CAB : ℝ, 0 < cAB ∧ 0 < CAB ∧ -- @realizes c_{A,B}(positive small constant chosen using only the two envelopes before the law class and sample parameters) -- @realizes C_{A,B}(positive remainder constant chosen using only the two envelopes before the law class and sample parameters)
    ∀ (X : Type) [MeasurableSpace X] (P : Measure (X × ℝ))
      (V : Set (X → ℝ)) (N : ℕ) (rho delta : ℝ),
      ∀ hN : 1 ≤ N, Assumptions.localLossSample P N hN (sampleLaw P N) id (fun s => Prior.empiricalMeasure hN s) → 0 < rho → 0 < delta → delta < 1 →
      Assumptions.localLossNoise P A → Assumptions.localLossClass (P.map Prod.fst) V B →
      Assumptions.localLossMeasurability P V rho N →
      Assumptions.bkOwner3 P V rho N →
      Assumptions.localLossRadius (P.map Prod.fst) V cAB CAB rho delta N →
      ENNReal.ofReal (1-delta) ≤ sampleLaw P N {s | ∀ f ∈ V,
        |(∫ z, (f z.1)^2+2*z.2*f z.1 ∂P) -
          Prior.empiricalMean (fun z => (f z.1)^2+2*z.2*f z.1) s| ≤
          (1/4)*Prior.populationNorm (P.map Prod.fst) 2 f^2 + CAB*rho^2} := by
  obtain ⟨cAB, CAB, hcAB, hCAB, hbound⟩ := Prior.local_loss_process A B hA hB
  refine ⟨cAB, CAB, hcAB, hCAB, ?_⟩
  intro X _ P V N rho delta hN hsample hrho hd hd1 hnoise hclass hmeas howner hradius
  let : IsProbabilityMeasure P := hsample.1
  have hclass' : Prior.assumption_local_loss_process_2 (P.map Prod.fst) V B :=
    (Prior.local_loss_class_iff_scaling _ _ _).mpr hclass
  exact hbound X P V N hN rho delta hrho hd hd1 hclass' hnoise howner hradius.2.2

end
end Papers.CateLrNov22
