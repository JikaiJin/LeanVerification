module
public import Papers.CateLrNov22.Prior.Helpers.LearnerLoss
public import Papers.CateLrNov22.Prior.Helpers.BinaryRealization

/-! Quantile and deterministic reference bounds shared by the two target spaces. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
variable {d : ℕ}

/-- If [the measure of the event that a real-valued statistic is at most a threshold is at least the nonnegative part of the requested quantile level](hyp:h), then [its nonnegative quantile at that level is at most the nonnegative part of the threshold](goal). -/
lemma nonnegativeQuantile_le_of_probability {X : Type*} [MeasurableSpace X]
    (P : Measure X) (u b : ℝ) (W : X → ℝ)
    (h : ENNReal.ofReal u ≤ P {x | W x ≤ b}) :
    nonnegativeQuantile P u W ≤ ENNReal.ofReal b := by
  change (quantile P u W).toENNReal ≤ (b : EReal).toENNReal
  exact EReal.toENNReal_le_toENNReal (sInf_le ⟨b,h,rfl⟩)

/-- For [a population norm exponent](hyp:r) [at least two](hyp:hr), if [the reference propensity and both reference outcome regressions are measurable](hyp:href) and [the margin is strictly between zero and one quarter, and these three reference functions lie between twice the margin and one minus twice the margin almost everywhere](hyp:hmarg), then [the L² distance between the twice-projected reference treatment effect and the projected treatment effect of any candidate in the reference's local set is at most twice the outcome-regression error radius](goal). -/
lemma referenceProjection_local_bound (r : ℝ≥0∞) (hr : 2 ≤ r) (c eg em : ℝ)
    (ref : Candidate (Cube d)) (href : measurablePair ref)
    (hmarg : assumption_estimator_bounded (cubeMeasure d) c ref)
    (z : local_set_2 r c eg em ref) (proj : MetricProjection (cubeMeasure d)) :
    ‖proj (proj (candidateTarget ref))-proj (candidateTarget z.pair.1)‖ ≤ 2*eg := by
  have hmem (g : Bool → Cube d → ℝ) (hg : ∀ a, Measurable (g a))
      (hbound : ∀ a, ∀ᵐ x ∂cubeMeasure d, 0 ≤ g a x ∧ g a x ≤ 1) (a : Bool) :
      MemLp (g a) 2 (cubeMeasure d) := by
    apply MemLp.of_bound (hg a).aestronglyMeasurable 1
    filter_upwards [hbound a] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
  have hrefmem := hmem ref.2 href.2 (fun a => (hmarg.2.2.2 a).mono (fun x hx =>
    ⟨by linarith [hmarg.1], by linarith [hmarg.1]⟩))
  have hzm := z.pair.2.2.2.2.2.2.1
  have hzmem := hmem z.pair.1.2 hzm.2 (fun a =>
    (z.pair.2.2.2.2.2.2.2.2.2.2 a).mono (fun x hx =>
      ⟨by linarith [hmarg.1], by linarith [hmarg.1]⟩))
  let g : Bool → L2 (cubeMeasure d) := fun a => (hzmem a).toLp _
  let barG : Bool → L2 (cubeMeasure d) := fun a => (hrefmem a).toLp _
  have htarg : candidateTarget z.pair.1 = g true-g false := by
    have hm : MemLp (fun x => z.pair.1.2 true x-z.pair.1.2 false x) 2 (cubeMeasure d) :=
      (hzmem true).sub (hzmem false)
    rw [candidateTarget, candidateTargetGeneral, dif_pos hm]
    exact MemLp.toLp_sub (hzmem true) (hzmem false)
  have hrefT : candidateTarget ref = barG true-barG false := by
    have hm : MemLp (fun x => ref.2 true x-ref.2 false x) 2 (cubeMeasure d) :=
      (hrefmem true).sub (hrefmem false)
    rw [candidateTarget, candidateTargetGeneral, dif_pos hm]
    exact MemLp.toLp_sub (hrefmem true) (hrefmem false)
  have herr (a : Bool) : ‖g a-barG a‖ ≤ eg := by
    have hnorm : eLpNorm (z.pair.1.2 a-ref.2 a) 2 (cubeMeasure d) ≤ ENNReal.ofReal eg :=
      (eLpNorm_le_eLpNorm_of_exponent_le hr
        ((hzm.2 a).sub (href.2 a)).aestronglyMeasurable).trans
        (z.pair.2.2.2.2.2.2.2.1 a)
    change ‖(hzmem a).toLp _-(hrefmem a).toLp _‖ ≤ eg
    rw [← MemLp.toLp_sub, Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal z.pair.2.2.2.2.1 hnorm
  have h := reference_projection_bound (cubeMeasure d) proj.1 proj.2.1 proj.2.2.1
    proj.2.2.2 g barG eg herr
  simpa only [htarg, hrefT, projected_distance, reference_projection, projection]
    using h.1.trans h.2


/-- For [a population norm exponent](hyp:r) [at least two](hyp:hr), [a nonnegative tail probability](hyp:hg), and [an outcome-regression error radius no larger than the switching threshold](hyp:ht), take [a reference class containing the constant candidate](hyp:C) such that [the margin is strictly between zero and one quarter and every reference propensity and outcome regression lies between twice the margin and one minus twice the margin almost everywhere](hyp:hfamily), and [each reference has measurable propensity and outcome regressions](hyp:hmeas). Then [the switched procedure's worst-case nonnegative loss quantile at one minus the tail probability, over the reference class and its local sets, is at most the nonnegative part of twice the outcome-regression error radius](goal). -/
lemma switchProcedure_reference_risk (n : ℕ) (r : ℝ≥0∞) (hr : 2 ≤ r)
    (c eg em gamma threshold : ℝ) (hg : 0 ≤ gamma) (ht : eg ≤ threshold)
    (C : {C : Set (Candidate (Cube d)) // constantPair (Cube d) ∈ C})
    (hfamily : reference_family c C) (hmeas : ∀ ref ∈ C.1, measurablePair ref)
    (proj : MetricProjection (cubeMeasure d)) (T : ReferenceProcedure d n) :
    procedureRisk n gamma r c eg em C.1 proj (switchProcedure n eg threshold proj T) ≤
      ENNReal.ofReal (2*eg) := by
  apply iSup_le
  intro ref
  apply iSup_le
  intro href
  apply iSup_le
  intro z
  have hpoint (s : Sample (Cube d) n) :
      ‖proj ((switchProcedure n eg threshold proj T).1 ref s)-proj (candidateTarget z.pair.1)‖
        ≤ 2*eg := by
    simpa only [switchProcedure, if_pos ht] using
      referenceProjection_local_bound r hr c eg em ref (hmeas ref href)
        (hfamily.margins ref href) z proj
  let : IsProbabilityMeasure (observationLaw (cubeMeasure d) z.pair.1) :=
    observationLaw_probability _ _ z.pair.2.2.2.2.2.2.1
  let : IsProbabilityMeasure (sampleLaw (observationLaw (cubeMeasure d) z.pair.1) n) := by
    unfold sampleLaw
    infer_instance
  apply nonnegativeQuantile_le_of_probability
  have hevent : {s | ‖proj ((switchProcedure n eg threshold proj T).1 ref s)-
      proj (candidateTarget z.pair.1)‖ ≤ 2*eg} = Set.univ :=
    Set.eq_univ_of_forall hpoint
  rw [hevent, measure_univ]
  exact ENNReal.ofReal_le_one.mpr (by linarith)

end
end Papers.CateLrNov22.Prior
