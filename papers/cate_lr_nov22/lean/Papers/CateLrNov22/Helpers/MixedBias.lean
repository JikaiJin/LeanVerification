module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.CrossFitting
public import Papers.CateLrNov22.Helpers.Observation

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

-- PRIOR: Papers.CateLrNov22.Prior.mixed_bias
-- @node: lem:mixed-bias
/-- For [fixed outcome regression predictions](hyp:hatG) and [fixed propensity predictions](hyp:hatM), assume [a
positive clipping margin](hyp:hco), [measurable predictions with propensity
between that margin and one minus it and regressions between the outcome
endpoints everywhere](hyp:hfixed), [consistency of observed and potential
outcomes](hyp:hconsistency), [conditional independence of treatment and
potential outcomes given covariates](hyp:hindependence), [constant
overlap](hyp:hoverlap), [observed outcomes almost surely between the ordered
endpoints](hyp:houtcome), [measurability of the predictions viewed as
procedures ignoring training data](hyp:hpredictions), and [the repeated
consistency condition](hyp:hpin). Then [measurable versions of the conditional
mean of the doubly robust pseudo-outcome and of the product of inverse-weight
and regression errors exist, and the former minus CATE equals both the
negative of the latter and the propensity error times the sum of the treated
regression error divided by the predicted propensity and the control regression
error divided by one minus the predicted propensity, almost everywhere under
the covariate law](goal). -/
lemma Results.mixedBias {P : Causalean.PO.POSystem} {X : Type*} [MeasurableSpace X]
    (S : Prior.ObservationSystem (P := P) (X := X)) (hatG : Bool → X → ℝ) (hatM : X → ℝ)
    (co Ymin Ymax : ℝ) (hco : 0 < co)
    (hfixed : Assumptions.mixedBiasFixed hatG hatM co Ymin Ymax)
    (hconsistency : Assumptions.unconfoundednessConsistency S)
    (hindependence : Assumptions.unconfoundednessIndependence S)
    (hoverlap : Assumptions.constantOverlap S)
    (houtcome : Assumptions.outcomeBounded S Ymin Ymax (Ymax-Ymin))
    (hpredictions : Assumptions.predictionsMeasurable
      (fun _ : Fin 1 => (Finset.univ : Finset (Fin 1)))
      (fun _ p => hatG p.2.1 p.2.2) (fun _ p => hatM p.2))
    (hpin : Assumptions.pin11 S) : Assumptions.pin1 S hatG hatM := by
  obtain ⟨co', hov⟩ := hoverlap
  have hov' : Prior.overlapAt S (min co co') := by
    refine ⟨lt_min hco hov.1, lt_of_le_of_lt (min_le_right _ _) hov.2.1, ?_⟩
    filter_upwards [hov.2.2] with x hx
    exact ⟨(min_le_right _ _).trans hx.1,
      hx.2.trans (sub_le_sub_left (min_le_right _ _) 1)⟩
  have hfixed' : Prior.assumption_mixed_bias_fixed hatG hatM (min co co') Ymin Ymax := by
    refine ⟨hfixed.1, hfixed.2.1, ?_, hfixed.2.2.2⟩
    intro x
    exact ⟨(min_le_left _ _).trans (hfixed.2.2.1 x).1,
      (hfixed.2.2.1 x).2.trans (sub_le_sub_left (min_le_left _ _) 1)⟩
  have hb := Prior.mixed_bias S hatG hatM (min co co') Ymin Ymax
    hfixed' hov' hconsistency hindependence hpin houtcome
  let bias : X → ℝ := fun x =>
    (hatM x - Prior.propensity S x) *
      ((hatG true x - Prior.outcomeRegression S true x) / hatM x +
        (hatG false x - Prior.outcomeRegression S false x) / (1 - hatM x))
  have hg (a : Bool) : Measurable (hatG a) := hfixed.1 a
  have hq (a : Bool) : Measurable (Prior.outcomeRegression S a) := S.2.1 a
  have hmhat : Measurable hatM := hfixed.2.1
  have hp : Measurable (Prior.propensity S) := S.2.2.1
  have hm : Measurable bias := by
    dsimp only [bias]
    fun_prop
  have hc : Measurable (cateIdentification S) :=
    (hq true).sub (hq false)
  refine ⟨fun x => cateIdentification S x + bias x, fun x => -bias x,
    hc.add hm, hm.neg, ?_, ?_, ?_⟩
  · filter_upwards [hb.2] with w hw
    change _ - cateIdentification S (Prior.observedX S w) =
      bias (Prior.observedX S w) at hw
    simpa only [Function.comp_apply, add_comm] using (eq_add_of_sub_eq hw).symm
  · filter_upwards [hb.1, hb.2] with w hw₁ hw₂
    dsimp [Prior.mixed_bias_errors] at hw₁ hw₂
    change _ - cateIdentification S (Prior.observedX S w) =
      bias (Prior.observedX S w) at hw₂
    change _ - cateIdentification S (Prior.observedX S w) = _ at hw₁
    dsimp only [Function.comp_apply]
    linarith
  · exact Filter.Eventually.of_forall (fun x => by
      change (cateIdentification S x + bias x - cateIdentification S x = - -bias x) ∧
        (cateIdentification S x + bias x - cateIdentification S x = bias x)
      constructor <;> ring)

end
end Papers.CateLrNov22
