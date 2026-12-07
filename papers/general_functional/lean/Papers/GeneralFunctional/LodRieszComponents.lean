module
public import Papers.GeneralFunctional.LodScoreComponents
public import Papers.GeneralFunctional.AteRieszComponents
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
namespace Papers.GeneralFunctional.LodRieszComponents
open LodScoreComponents AteRieszComponents

/-- Assume [positivity `0 < p (z,false)`](hyp:hf), and [positivity `0 < p (z,true)`](hyp:ht). Then [On two positive literal density cells, the original log-odds regression equals the difference of their logarithms](goal).

The conclusion in notation is `logOdds (binaryMean p z) = Real.log (p (z, true)) - Real.log (p (z, false))`. -/
lemma logOdds_mean_eq_logs {X : Type*} (p : (X × Bool) × Bool → ℝ) (z : X × Bool)
    (hf : 0 < p (z,false)) (ht : 0 < p (z,true)) :
    logOdds (binaryMean p z)=Real.log (p (z,true))-Real.log (p (z,false)) := by
  have hm := (add_pos hf ht).ne'
  have hR : (p (z,true)/(p (z,false)+p (z,true)))/
      (1-p (z,true)/(p (z,false)+p (z,true)))=p (z,true)/p (z,false) := by
    field_simp [hm,hf.ne']
    ring
  unfold logOdds binaryMean
  rw [hR,Real.log_div ht.ne' hf.ne']

/-- With [strict positivity of `l`](hyp:hl); [the bound `l ≤ x`](hyp:hxL); [the bound `x ≤ u`](hyp:hxU), [Positive lower and upper bounds on a scalar give a finite explicit bound on its absolute logarithm](goal). -/
lemma abs_log_bound (l u x : ℝ) (hl : 0 < l) (hxL : l ≤ x) (hxU : x ≤ u) :
    |Real.log x| ≤ |Real.log l|+|Real.log u| := by
  have hLow := Real.log_le_log hl hxL
  have hUp := Real.log_le_log (hl.trans_le hxL) hxU
  exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log l),abs_nonneg (Real.log u)],
    by linarith [le_abs_self (Real.log u),abs_nonneg (Real.log l)]⟩

/-- With [measurability of `p`](hyp:hp), [The original selected log-odds regression is measurable for every measurable raw density, including arbitrary null versions](goal). -/
lemma gamma_measurable {X : Type*} [MeasurableSpace X]
    (p : (X × Bool) × Bool → ℝ) (hp : Measurable p) :
    Measurable (Definitions.selectedGamma lodGammaSlice p) := by
  have ht : Measurable (fun z : X × Bool => p (z,true)) := hp.comp (measurable_id.prodMk measurable_const)
  have hf : Measurable (fun z : X × Bool => p (z,false)) := hp.comp (measurable_id.prodMk measurable_const)
  have hg := ht.div (hf.add ht)
  change Measurable (fun z : X × Bool => Real.log ((p (z,true)/(p (z,false)+p (z,true)))/
    (1-p (z,true)/(p (z,false)+p (z,true)))))
  exact (hg.div (measurable_const.sub hg)).log

/-- Assume [positivity `0 < l`](hyp:hl), and [the quantitative bound `l ≤ p (z,false) ∧ p (z,false) ≤ u`](hyp:hf), and [the quantitative bound `l ≤ p (z,true) ∧ p (z,true) ≤ u`](hyp:ht). Then [A positive box for both literal density cells gives an explicit bound for the original selected log-odds regression](goal).

The conclusion in notation is `|Definitions.selectedGamma lodGammaSlice p z| ≤ 2 * (|Real.log l| + |Real.log u|)`. -/
lemma gamma_abs_bound {X : Type*} (p : (X × Bool) × Bool → ℝ) (z : X × Bool)
    (l u : ℝ) (hl : 0 < l)
    (hf : l ≤ p (z,false) ∧ p (z,false) ≤ u)
    (ht : l ≤ p (z,true) ∧ p (z,true) ≤ u) :
    |Definitions.selectedGamma lodGammaSlice p z| ≤ 2*(|Real.log l|+|Real.log u|) := by
  change |logOdds (binaryMean p z)| ≤ 2*(|Real.log l|+|Real.log u|)
  rw [logOdds_mean_eq_logs p z (hl.trans_le hf.1) (hl.trans_le ht.1)]
  have hF := abs_log_bound l u _ hl hf.1 hf.2
  have hT := abs_log_bound l u _ hl ht.1 ht.2
  exact (abs_sub _ _).trans (by linarith)

/-- Assume [`p` is measurable](hyp:hp); [`l` is positive](hyp:hl); [for almost every `z ∂μ`, `l` is at most `p (z,false)` and `p (z,false)` is at most `u` and `l` is at most `p (z,true)` and `p (z,true)` is at most `u`](hyp:hBox). Then [An almost everywhere positive density box puts the original selected log-odds regression in reference L2 on a finite measure space](goal). -/
lemma gamma_memLp {X : Type*} [MeasurableSpace X]
    (μ : Measure (X × Bool)) [IsFiniteMeasure μ]
    (p : (X × Bool) × Bool → ℝ) (hp : Measurable p) (l u : ℝ) (hl : 0 < l)
    (hBox : ∀ᵐ z ∂μ,(l ≤ p (z,false) ∧ p (z,false) ≤ u) ∧
      (l ≤ p (z,true) ∧ p (z,true) ≤ u)) :
    MemLp (Definitions.selectedGamma lodGammaSlice p) 2 μ := by
  apply MemLp.of_bound (gamma_measurable p hp).aestronglyMeasurable
    (2*(|Real.log l|+|Real.log u|))
  filter_upwards [hBox] with z hz
  exact gamma_abs_bound p z l u hl hz.1 hz.2

/-- [The actual first conditional score derivative has an explicit formula on nonzero raw marginals and is zero on zero raw marginals](goal). -/
lemma first_cases {X : Type*} [MeasurableSpace X]
    (p : (X × Bool) × Bool → ℝ) (γ : X × Bool → ℝ) (z : X × Bool) :
    conditionalScoreDerivative (Measure.count : Measure Bool) p lodScore γ z =
      if p (z,false)+p (z,true)=0 then 0 else
        -binaryMean p z*Real.exp (-γ z)-(1-binaryMean p z)*Real.exp (γ z) := by
  by_cases hm : p (z,false)+p (z,true)=0
  · rw [if_pos hm]
    exact conditional_first_zero_marginal p z γ hm
  · rw [if_neg hm]
    exact conditional_first_formula p z γ hm

/-- Assume [measurability (`Measurable p`)](hyp:hp); [measurability (`Measurable γ`)](hyp:hγ). Then [The actual conditional score derivative is measurable when the raw density and supplied regression are measurable](goal).

In notation: `Measurable (conditionalScoreDerivative Measure.count p lodScore γ)`. -/
lemma first_measurable {X : Type*} [MeasurableSpace X]
    (p : (X × Bool) × Bool → ℝ) (hp : Measurable p)
    (γ : X × Bool → ℝ) (hγ : Measurable γ) :
    Measurable (conditionalScoreDerivative (Measure.count : Measure Bool) p lodScore γ) := by
  have ht : Measurable (fun z : X × Bool => p (z,true)) := hp.comp (measurable_id.prodMk measurable_const)
  have hf : Measurable (fun z : X × Bool => p (z,false)) := hp.comp (measurable_id.prodMk measurable_const)
  have hm := hf.add ht
  have hg : Measurable (binaryMean p) := ht.div hm
  have hSet : MeasurableSet {z | p (z,false)+p (z,true)=0} := measurableSet_eq_fun hm measurable_const
  have hF : conditionalScoreDerivative (Measure.count : Measure Bool) p lodScore γ=
      (fun z => if p (z,false)+p (z,true)=0 then 0 else
        -binaryMean p z*Real.exp (-γ z)-(1-binaryMean p z)*Real.exp (γ z)) := by
    funext z
    exact first_cases p γ z
  rw [hF]
  exact measurable_const.piecewise hSet
    ((hg.neg.mul hγ.neg.exp).sub ((measurable_const.sub hg).mul hγ.exp))

/-- Assume [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model P Q p q`)](hyp:hAd). Then [The original admissible binary slice presentation gives both literal response-cell bounds almost everywhere in the reference covariate measure](goal). -/
lemma candidate_cells {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (l u : ℝ)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q) :
    ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool),
      (l/2 ≤ p (z,false) ∧ p (z,false) ≤ 2*u) ∧
      (l/2 ≤ p (z,true) ∧ p (z,true) ≤ 2*u) := by
  have hSlices := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := (Measure.count : Measure Bool))).ae hAd.2.2.2
  filter_upwards [hSlices] with z hz
  exact ⟨hz.1 (z.2,false),hz.1 (z.2,true)⟩

/-- Assume [positivity of `l`](hyp:hl); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX Measure.count Measure.count (binarySliceClass l u) model P Q p q`)](hyp:hAd). Then [Every original admissible candidate has the original dense reference function domain containing its selected log-odds regression](goal).

In notation: `Assumptions.IsDenseFunctionDomain P (AteRieszComponents.referenceFunctionDomain (μX.prod Measure.count)) ∧ Definitions.selectedGamma lodGammaSlice p ∈ AteRieszComponents.referenceFunctionDomain (μX.prod Measure.count)`. -/
lemma candidate_domain {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q) :
    Assumptions.IsDenseFunctionDomain P (referenceFunctionDomain (μX.prod (Measure.count : Measure Bool))) ∧
      Definitions.selectedGamma lodGammaSlice p ∈ referenceFunctionDomain (μX.prod (Measure.count : Measure Bool)) := by
  refine ⟨(binary_candidate_domain μX l u hl model P Q p q hAd).1,
    gamma_measurable p hAd.2.1.1,?_⟩
  exact gamma_memLp _ p hAd.2.1.1 (l/2) (2*u) (half_pos hl)
    (candidate_cells μX l u model P Q p q hAd)

/-- With [strict positivity of `l`](hyp:hl); [membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μX Measure.count Measure.count (binarySliceClass l u) model P Q p q`](hyp:hAd), [The original normalized score derivative at the selected candidate regression is minus one reference almost everywhere](goal). -/
lemma candidate_first_reference {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q) :
    conditionalScoreDerivative (Measure.count : Measure Bool) p lodScore
      (Definitions.selectedGamma lodGammaSlice p) =ᵐ[μX.prod (Measure.count : Measure Bool)] (fun _ => -1) := by
  filter_upwards [candidate_cells μX l u model P Q p q hAd] with z hz
  exact selected_first_root p z ((half_pos hl).trans_le hz.1.1) ((half_pos hl).trans_le hz.2.1)

/-- Assume [positivity `0 < l`](hyp:hl), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model P Q p q`)](hyp:hAd). Then [The original normalized score derivative at the selected candidate regression is minus one under its actual training marginal](goal).

The conclusion in notation is `conditionalScoreDerivative Measure.count p lodScore (Definitions.selectedGamma lodGammaSlice p) =ᵐ[↑(trainingMarginal P)] fun x => -1`. -/
lemma candidate_first_population {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q) :
    conditionalScoreDerivative (Measure.count : Measure Bool) p lodScore
      (Definitions.selectedGamma lodGammaSlice p) =ᵐ[(trainingMarginal P : Measure (X × Bool))] (fun _ => -1) := by
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod (Measure.count : Measure Bool))
    (Measure.count : Measure Bool) P p hAd.2.1
  have hAC : (trainingMarginal P : Measure (X × Bool)) ≪ μX.prod (Measure.count : Measure Bool) := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  exact (candidate_first_reference μX l u hl model P Q p q hAd).filter_mono hAC.ae_le

/-- Assume [`γ` is measurable](hyp:hγ). Then [Evaluating the original normalized score at a measurable covariate regression gives a measurable observation function](goal). -/
lemma score_measurable {X : Type*} [MeasurableSpace X]
    (γ : X × Bool → ℝ) (hγ : Measurable γ) :
    Measurable (fun o : (X × Bool) × Bool => lodScore o (γ o.1)) := by
  have hG : Measurable (fun o : (X × Bool) × Bool => γ o.1) := hγ.comp measurable_fst
  have hL : Measurable (fun o : (X × Bool) × Bool => logistic (γ o.1)) :=
    (measurable_const.add hG.neg.exp).inv
  have hY : Measurable (fun y : Bool => if y then (1 : ℝ) else 0) := measurable_of_countable _
  exact ((hY.comp measurable_snd).sub hL).div (hL.mul (measurable_const.sub hL))

/-- With [the bound `|a| ≤ B`](hyp:ha), [A finite scalar bound on a regression argument bounds the original normalized score for both binary responses](goal). -/
lemma score_abs_bound {X : Type*} [MeasurableSpace X]
    (o : (X × Bool) × Bool) (a B : ℝ) (ha : |a| ≤ B) :
    |lodScore o a| ≤ 1+Real.exp B := by
  obtain ⟨z,y⟩ := o
  cases y
  · rw [score_false,abs_neg,abs_of_pos (by positivity)]
    exact add_le_add le_rfl (Real.exp_le_exp.mpr ((le_abs_self a).trans ha))
  · rw [score_true,abs_of_pos (by positivity)]
    exact add_le_add le_rfl (Real.exp_le_exp.mpr ((neg_le_abs a).trans ha))

/-- Assume [`l` is positive](hyp:hl); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model P Q p q`)](hyp:hAd). Then [The original common admissible density box gives one explicit almost everywhere bound for every candidate log-odds regression](goal). -/
lemma candidate_gamma_bound {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q) :
    ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool),
      |Definitions.selectedGamma lodGammaSlice p z| ≤ 2*(|Real.log (l/2)|+|Real.log (2*u)|) := by
  filter_upwards [candidate_cells μX l u model P Q p q hAd] with z hz
  exact gamma_abs_bound p z (l/2) (2*u) (half_pos hl) hz.1 hz.2

/-- Assume [positivity of `l`](hyp:hl); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX Measure.count Measure.count (binarySliceClass l u) model P Q p q`)](hyp:hAd). Then [The original normalized score at the selected candidate regression is integrable under the actual candidate observation law](goal).

In notation: `Integrable (fun o => lodScore o (Definitions.selectedGamma lodGammaSlice p o.1)) ↑P`. -/
lemma candidate_score_integrable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q) :
    Integrable (fun o => lodScore o (Definitions.selectedGamma lodGammaSlice p o.1)) (P : Measure _) := by
  have hg := gamma_measurable p hAd.2.1.1
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod (Measure.count : Measure Bool))
    (Measure.count : Measure Bool) P p hAd.2.1
  have hAC : (trainingMarginal P : Measure (X × Bool)) ≪ μX.prod (Measure.count : Measure Bool) := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hRef := candidate_gamma_bound μX l u hl model P Q p q hAd
  have hPull := ae_of_ae_map measurable_fst.aemeasurable (hRef.filter_mono hAC.ae_le)
  apply Integrable.of_bound (score_measurable _ hg).aestronglyMeasurable
    (1+Real.exp (2*(|Real.log (l/2)|+|Real.log (2*u)|)))
  filter_upwards [hPull] with o ho
  exact score_abs_bound o _ _ ho

/-- Assume [positivity `0 < l`](hyp:hl), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model P Q p q`)](hyp:hAd). Then [The original selected log-odds regression satisfies the actual conditional-expectation score equation given the full covariate and treatment coordinate](goal).

The conclusion in notation is `Definitions.ScoreMoment P (fun x => Definitions.selectedGamma lodGammaSlice p) lodScore`. -/
lemma candidate_score_moment {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q) :
    Definitions.ScoreMoment P (fun _ => Definitions.selectedGamma lodGammaSlice p) lodScore := by
  let g := Definitions.selectedGamma lodGammaSlice p
  have hInt := candidate_score_integrable μX l u hl model P Q p q hAd
  have hRoot : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool),
      conditionalScoreMean (Measure.count : Measure Bool) p lodScore z (g z)=0 := by
    filter_upwards [candidate_cells μX l u model P Q p q hAd] with z hz
    exact selected_score_root p z ((half_pos hl).trans_le hz.1.1) ((half_pos hl).trans_le hz.2.1)
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod (Measure.count : Measure Bool))
    (Measure.count : Measure Bool) P p hAd.2.1
  have hAC : (trainingMarginal P : Measure (X × Bool)) ≪ μX.prod (Measure.count : Measure Bool) := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hCE := GeneralUpperBiasComponents.score_condExp (μX.prod (Measure.count : Measure Bool))
    (Measure.count : Measure Bool) P p lodScore g hAd.2.1 hInt
  exact hCE.trans (ae_of_ae_map measurable_fst.aemeasurable (hRoot.filter_mono hAC.ae_le))

set_option maxHeartbeats 12000000 in
/-- Assume [positivity of `l`](hyp:hl); [the quantified membership requirements `∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX Measure.count Measure.count (binarySliceClass l u) model PQ.1 PQ.2 (p PQ.1) (q PQ.2)`](hyp:hAdAll); [the pointwise identities or nonvanishing requirements `∀ PQ ∈ model, PQ.2 = trainingMarginal PQ.1`](hyp:hNoShift). Then [Establishes the complete original Riesz predicate for log-odds regression with the unchanged binary auxiliary weight on any admissible no-shift model](goal).

In notation: `have γ := fun P => Definitions.selectedGamma lodGammaSlice (p P); have α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q); have νρ := fun P => conditionalScoreDerivative Measure.count (p P) lodScore (γ P); have νm := fun P Q z => -α P Q z * νρ P z; Assumptions.LinearRieszObjects Measure.count model p γ α νm νρ armContrastMap lodScore (AteRieszComponents.referenceFunctionDomain (μX.prod Measure.count))`. -/
lemma linear_riesz_objects {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (p : ProbabilityMeasure ((X × Bool) × Bool) → (X × Bool) × Bool → ℝ)
    (q : ProbabilityMeasure (X × Bool) → X × Bool → ℝ)
    (hAdAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model PQ.1 PQ.2 (p PQ.1) (q PQ.2))
    (hNoShift : ∀ PQ ∈ model, PQ.2=trainingMarginal PQ.1) :
    let γ := fun P => Definitions.selectedGamma lodGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
    let νρ := fun P => conditionalScoreDerivative (Measure.count : Measure Bool) (p P) lodScore (γ P)
    let νm := fun P Q z => -α P Q z*νρ P z
    Assumptions.LinearRieszObjects (Measure.count : Measure Bool) model p γ α νm νρ armContrastMap lodScore
      (referenceFunctionDomain (μX.prod (Measure.count : Measure Bool))) := by
  dsimp only
  let γ := fun P => Definitions.selectedGamma lodGammaSlice (p P)
  let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
  let νρ := fun P => conditionalScoreDerivative (Measure.count : Measure Bool) (p P) lodScore (γ P)
  let νm := fun P Q z => -α P Q z*νρ P z
  intro PQ hPQ
  have hAd := hAdAll PQ hPQ
  obtain ⟨hDense,hGamma⟩ := candidate_domain μX l u hl model PQ.1 PQ.2 (p PQ.1) (q PQ.2) hAd
  obtain ⟨_hAlphaMeas,_hAlphaRef,hAlpha,_hAlphaBound,hI⟩ :=
    binary_candidate_riesz_data μX l u hl model PQ.1 PQ.2 (p PQ.1) (q PQ.2) hAd (hNoShift PQ hPQ)
  have hρMeas := first_measurable (p PQ.1) hAd.2.1.1 (γ PQ.1) (gamma_measurable (p PQ.1) hAd.2.1.1)
  have hρAE := candidate_first_population μX l u hl model PQ.1 PQ.2 (p PQ.1) (q PQ.2) hAd
  have hWAE : νm PQ.1 PQ.2 =ᵐ[(trainingMarginal PQ.1 : Measure (X × Bool))] α PQ.1 PQ.2 := by
    filter_upwards [hρAE] with z hz
    change -α PQ.1 PQ.2 z*conditionalScoreDerivative (Measure.count : Measure Bool) (p PQ.1) lodScore (γ PQ.1) z=α PQ.1 PQ.2 z
    rw [hz]
    ring
  have hWMem : MemLp (νm PQ.1 PQ.2) 2 (trainingMarginal PQ.1 : Measure (X × Bool)) := hAlpha.ae_eq hWAE.symm
  obtain ⟨L,hPair⟩ := population_pairing_dual PQ.1 (νm PQ.1 PQ.2) hWMem
  refine ⟨hDense,hGamma,fun z => arm_contrast_linear_on _ z,hρMeas,?_,Filter.EventuallyEq.rfl,?_,hWMem,L,hPair,?_⟩
  · filter_upwards [hρAE] with z hz
    change conditionalScoreDerivative (Measure.count : Measure Bool) (p PQ.1) lodScore (γ PQ.1) z ≠ 0
    rw [hz]
    norm_num
  · filter_upwards [hρAE] with z hz
    change α PQ.1 PQ.2 z= -(-α PQ.1 PQ.2 z*conditionalScoreDerivative (Measure.count : Measure Bool) (p PQ.1) lodScore (γ PQ.1) z)/
      conditionalScoreDerivative (Measure.count : Measure Bool) (p PQ.1) lodScore (γ PQ.1) z
    rw [hz]
    ring
  · intro f hf
    have hF := (hDense.2.2.2.1 f hf).2
    refine ⟨hF,?_⟩
    rw [hPair]
    calc
      (∫ z, (hF.toLp f : X × Bool → ℝ) z*νm PQ.1 PQ.2 z ∂(trainingMarginal PQ.1 : Measure (X × Bool)))=
          ∫ z, f z*νm PQ.1 PQ.2 z ∂(trainingMarginal PQ.1 : Measure (X × Bool)) := by
        apply integral_congr_ae
        filter_upwards [hF.coeFn_toLp] with z hz
        rw [hz]
      _ = ∫ z, f z*α PQ.1 PQ.2 z ∂(trainingMarginal PQ.1 : Measure (X × Bool)) := by
        apply integral_congr_ae
        filter_upwards [hWAE] with z hz
        rw [hz]
      _ = ∫ z, armContrastMap z f ∂(PQ.2 : Measure (X × Bool)) := (hI f hf).2.2.symm

set_option maxHeartbeats 16000000 in
/-- Assume [`l` is positive](hyp:hl); [for every `PQ ∈ model`, the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model PQ.1 PQ.2 (p PQ.1) (q PQ.2)`)](hyp:hAdAll); [for every `PQ ∈ model`, `PQ.2` equals `trainingMarginal PQ.1`](hyp:hNoShift). Then [Establishes every clause of the original integrability predicate, including every ordered candidate-pair score difference under the first candidate law](goal). -/
lemma expectations_integrable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (p : ProbabilityMeasure ((X × Bool) × Bool) → (X × Bool) × Bool → ℝ)
    (q : ProbabilityMeasure (X × Bool) → X × Bool → ℝ)
    (hAdAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model PQ.1 PQ.2 (p PQ.1) (q PQ.2))
    (hNoShift : ∀ PQ ∈ model, PQ.2=trainingMarginal PQ.1) :
    let γ := fun P => Definitions.selectedGamma lodGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
    let νρ := fun P => conditionalScoreDerivative (Measure.count : Measure Bool) (p P) lodScore (γ P)
    let νm := fun P Q z => -α P Q z*νρ P z
    Assumptions.ExpectationsIntegrable model γ α νm armContrastMap lodScore
      (referenceFunctionDomain (μX.prod (Measure.count : Measure Bool))) := by
  dsimp only
  let γ := fun P => Definitions.selectedGamma lodGammaSlice (p P)
  let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
  let νρ := fun P => conditionalScoreDerivative (Measure.count : Measure Bool) (p P) lodScore (γ P)
  let νm := fun P Q z => -α P Q z*νρ P z
  let G : ℝ := 2*(|Real.log (l/2)|+|Real.log (2*u)|)
  have hRiesz := linear_riesz_objects μX l u hl model p q hAdAll hNoShift
  intro PQ hPQ
  have hAd := hAdAll PQ hPQ
  obtain ⟨hDense,_hGamma,_hLin,_hνMeas,_hNZ,_hνEq,_hAeq,hWMem,_L,_hPair,_hExt⟩ := hRiesz PQ hPQ
  obtain ⟨_hAlphaMeas,_hAlphaRef,_hAlphaPop,_hAlphaBound,hI⟩ :=
    binary_candidate_riesz_data μX l u hl model PQ.1 PQ.2 (p PQ.1) (q PQ.2) hAd (hNoShift PQ hPQ)
  refine ⟨?_,candidate_score_integrable μX l u hl model PQ.1 PQ.2 (p PQ.1) (q PQ.2) hAd,?_⟩
  · intro f hf
    exact ⟨(hI f hf).1,((hDense.2.2.2.1 f hf).2).integrable_mul hWMem⟩
  · intro RS hRS
    have hAdRS := hAdAll RS hRS
    have hgPQ := gamma_measurable (p PQ.1) hAd.2.1.1
    have hgRS := gamma_measurable (p RS.1) hAdRS.2.1.1
    have hPQrange := candidate_gamma_bound μX l u hl model PQ.1 PQ.2 (p PQ.1) (q PQ.2) hAd
    have hRSrange := candidate_gamma_bound μX l u hl model RS.1 RS.2 (p RS.1) (q RS.2) hAdRS
    obtain ⟨haRS,_haRef,_haPop,haRange,_hRieszRS⟩ :=
      binary_candidate_riesz_data μX l u hl model RS.1 RS.2 (p RS.1) (q RS.2) hAdRS (hNoShift RS hRS)
    have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod (Measure.count : Measure Bool))
      (Measure.count : Measure Bool) PQ.1 (p PQ.1) hAd.2.1
    have hAC : (trainingMarginal PQ.1 : Measure (X × Bool)) ≪ μX.prod (Measure.count : Measure Bool) := by
      rw [← hMarg.2.2]
      exact withDensity_absolutelyContinuous _ _
    have hRef := hPQrange.and (hRSrange.and haRange)
    have hPull := ae_of_ae_map measurable_fst.aemeasurable (hRef.filter_mono hAC.ae_le)
    have hMeas : Measurable (fun o : (X × Bool) × Bool => α RS.1 RS.2 o.1*
        (lodScore o (γ RS.1 o.1)-lodScore o (γ PQ.1 o.1))) :=
      (haRS.comp measurable_fst).mul ((score_measurable _ hgRS).sub (score_measurable _ hgPQ))
    apply Integrable.of_bound hMeas.aestronglyMeasurable ((2*(4*|u|)/l)*(2*(1+Real.exp G)))
    filter_upwards [hPull] with o ho
    obtain ⟨hGPQ,hGRS,hA⟩ := ho
    have hS₁ := score_abs_bound o (γ RS.1 o.1) G hGRS
    have hS₂ := score_abs_bound o (γ PQ.1 o.1) G hGPQ
    have hDiff : |lodScore o (γ RS.1 o.1)-lodScore o (γ PQ.1 o.1)| ≤ 2*(1+Real.exp G) :=
      (abs_sub _ _).trans (by linarith)
    change |α RS.1 RS.2 o.1*(lodScore o (γ RS.1 o.1)-lodScore o (γ PQ.1 o.1))| ≤ _
    rw [abs_mul]
    exact mul_le_mul hA hDiff (abs_nonneg _) (by positivity)

/-- With [`phat` representing the density of `Phat` relative to `(binaryReference μX)`](hyp:hp); [strict positivity of `l`](hyp:hl), [On the concrete LOD no-shift local model, the dense actual-training-L2 domain contains the true regression and supports moment linearity; the score derivative is measurable and nonzero almost everywhere and agrees almost everywhere with the density-defined derivative; the auxiliary is its negative Riesz quotient almost everywhere, with an L2 representer of one continuous extension of domain moments; those moments, Riesz products, true scores and ordered cross-law auxiliary-score differences are integrable, and the conditional score at the population nuisance equals zero almost everywhere](goal).

Derives the full original Riesz and integrability predicates and actual conditional score equations on the unchanged concrete LOD no-shift local model. -/
lemma concrete_lod_riesz_and_expectations {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat)
    (r l u : ℝ) (hl : 0 < l) :
    let p := binaryPresentation μX Phat phat
    let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
    let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)
    let γ := fun P => Definitions.selectedGamma lodGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
    let νρ := fun P => conditionalScoreDerivative (Measure.count : Measure Bool) (p P) lodScore (γ P)
    let νm := fun P Q z => -α P Q z*νρ P z
    Assumptions.LinearRieszObjects (Measure.count : Measure Bool) model p γ α νm νρ armContrastMap lodScore
      (referenceFunctionDomain (μX.prod (Measure.count : Measure Bool))) ∧
    Assumptions.ExpectationsIntegrable model γ α νm armContrastMap lodScore
      (referenceFunctionDomain (μX.prod (Measure.count : Measure Bool))) ∧
    ∀ PQ ∈ model,Definitions.ScoreMoment PQ.1 γ lodScore := by
  dsimp only
  let p := binaryPresentation μX Phat phat
  let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
  let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)
  have hAll : ∀ PQ ∈ model,Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model PQ.1 PQ.2 (p PQ.1) (q PQ.2) := by
    intro PQ hPQ
    exact AteApplicationComponents.binary_candidate_admissible μX Phat phat hp r l u PQ.1 PQ.2 hPQ
  have hNoShift : ∀ PQ ∈ model,PQ.2=trainingMarginal PQ.1 := by
    intro PQ hPQ
    exact hPQ.2
  refine ⟨linear_riesz_objects μX l u hl model p q hAll hNoShift,
    expectations_integrable μX l u hl model p q hAll hNoShift,?_⟩
  intro PQ hPQ
  exact candidate_score_moment μX l u hl model PQ.1 PQ.2 (p PQ.1) (q PQ.2) (hAll PQ hPQ)

end Papers.GeneralFunctional.LodRieszComponents
