module

public import Papers.GeneralFunctional.AttPresentationComponents
public import Papers.GeneralFunctional.AteRieszComponents

public section
open MeasureTheory
namespace Papers.GeneralFunctional.AttScoreComponents

/-- For [the parameter `o` in `Z × Bool × Bool`](hyp:o); [the real parameter `a`](hyp:a), [Names the original ATT score that multiplies the binary outcome residual by the control-arm indicator](goal). -/
def attMeanScore {Z : Type*} (o : Z × (Bool × Bool)) (a : ℝ) : ℝ :=
  (if o.2.1 then 0 else 1)*((if o.2.2 then 1 else 0)-a)

/-- [Computes the original four-cell covariate marginal from the supplied joint density](goal). -/
lemma joint_marginal_formula {Z : Type*} [MeasurableSpace Z]
    (p : Z × (Bool × Bool) → ℝ) (z : Z) :
    marginalDensity (Measure.count : Measure (Bool × Bool)) p z =
      p (z,(false,false))+p (z,(false,true))+p (z,(true,false))+p (z,(true,true)) := by
  simp [marginalDensity,integral_count,Fintype.sum_prod_type,Fintype.univ_bool]
  ring

/-- [Computes the original conditionally averaged ATT score including its zero-denominator convention](goal). -/
lemma score_conditional_mean {Z : Type*} [MeasurableSpace Z]
    (p : Z × (Bool × Bool) → ℝ) (z : Z) (a : ℝ) :
    conditionalScoreMean (Measure.count : Measure (Bool × Bool)) p attMeanScore z a =
      (p (z,(false,true))-a*(p (z,(false,false))+p (z,(false,true)))) /
        marginalDensity (Measure.count : Measure (Bool × Bool)) p z := by
  simp [conditionalScoreMean,attMeanScore,integral_count,Fintype.sum_prod_type,Fintype.univ_bool]
  congr 1
  ring

/-- [Differentiates the original averaged score along every real shift without a nonzero denominator premise](goal). -/
lemma score_curve_derivative {Z : Type*} [MeasurableSpace Z]
    (p : Z × (Bool × Bool) → ℝ) (γ : Z → ℝ) (z : Z) (a : ℝ) :
    HasDerivAt (fun t => conditionalScoreMean (Measure.count : Measure (Bool × Bool)) p attMeanScore z (γ z+t))
      (-(p (z,(false,false))+p (z,(false,true))) /
        marginalDensity (Measure.count : Measure (Bool × Bool)) p z) a := by
  let : NormedAlgebra ℝ ℝ := NormedAlgebra.id ℝ
  simp only [score_conditional_mean]
  have h := ((hasDerivAt_const a (p (z,(false,true)))).sub
    (((hasDerivAt_const a (γ z)).add (hasDerivAt_id a)).mul_const
      (p (z,(false,false))+p (z,(false,true))))).div_const
        (marginalDensity (Measure.count : Measure (Bool × Bool)) p z)
  simpa only [zero_add,one_mul,zero_sub,Pi.sub_apply,Pi.add_apply,id_eq] using h

/-- [Identifies the fixed original averaged-score derivative as minus control mass divided by total covariate mass](goal). -/
lemma score_derivative {Z : Type*} [MeasurableSpace Z]
    (p : Z × (Bool × Bool) → ℝ) (γ : Z → ℝ) (z : Z) :
    conditionalScoreDerivative (Measure.count : Measure (Bool × Bool)) p attMeanScore γ z =
      -(p (z,(false,false))+p (z,(false,true))) /
        marginalDensity (Measure.count : Measure (Bool × Bool)) p z :=
  (score_curve_derivative p γ z 0).deriv

-- keep: Currently unused saved-checkpoint/API compatibility endpoint score_second_derivative in AttScoreComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [The second scalar derivative of the actual averaged affine ATT score vanishes globally](goal). -/
lemma score_second_derivative {Z : Type*} [MeasurableSpace Z]
    (p : Z × (Bool × Bool) → ℝ) (γ : Z → ℝ) (z : Z) :
    conditionalScoreSecondDerivative (Measure.count : Measure (Bool × Bool)) p attMeanScore γ z = 0 := by
  have h : (fun a => deriv (fun t => conditionalScoreMean (Measure.count : Measure (Bool × Bool)) p attMeanScore z (γ z+t)) a) =
      (fun _ => -(p (z,(false,false))+p (z,(false,true))) /
        marginalDensity (Measure.count : Measure (Bool × Bool)) p z) := by
    funext a
    exact (score_curve_derivative p γ z a).deriv
  unfold conditionalScoreSecondDerivative
  rw [h]
  exact deriv_const 0 _

/-- [The original ATT score satisfies the complete original affine score predicate](goal). -/
lemma score_affine {Z : Type*} : Assumptions.MixedBiasAffineScore (@attMeanScore Z) := by
  intro o
  refine ⟨-(if o.2.1 then 0 else 1),(if o.2.1 then 0 else 1)*(if o.2.2 then 1 else 0),?_⟩
  intro a
  unfold attMeanScore
  ring

/-- [Identifies the original selected regression with its raw control-arm density ratio on the singleton framework coordinate](goal). -/
lemma selected_gamma_formula {X : Type*}
    (p : (X × PUnit) × (Bool × Bool) → ℝ) (z : X × PUnit) :
    Definitions.selectedGamma attGammaSlice p z =
      p (z,(false,true))/(p (z,(false,false))+p (z,(false,true))) := by
  rcases z with ⟨x,v⟩
  cases v
  rfl

/-- [Identifies the original selected auxiliary with the actual target density divided by control training mass](goal). -/
lemma selected_alpha_formula {X : Type*}
    (p : (X × PUnit) × (Bool × Bool) → ℝ) (q : X × PUnit → ℝ) (z : X × PUnit) :
    Definitions.selectedAlpha attAlphaSlice p q z =
      q z/(p (z,(false,false))+p (z,(false,true))) := by
  rcases z with ⟨x,v⟩
  cases v
  rfl

/-- Assume [measurability of `p`](hyp:hp). Then [The original selected ATT regression is measurable for every measurable joint presentation](goal).

The conclusion in notation is `Measurable (Definitions.selectedGamma attGammaSlice p)`. -/
lemma selected_gamma_measurable {X : Type*} [MeasurableSpace X]
    (p : (X × PUnit) × (Bool × Bool) → ℝ) (hp : Measurable p) :
    Measurable (Definitions.selectedGamma attGammaSlice p) := by
  have h : Definitions.selectedGamma attGammaSlice p = (fun z =>
      p (z,(false,true))/(p (z,(false,false))+p (z,(false,true)))) := funext (selected_gamma_formula p)
  rw [h]
  exact (hp.comp (measurable_id.prodMk measurable_const)).div
    ((hp.comp (measurable_id.prodMk measurable_const)).add (hp.comp (measurable_id.prodMk measurable_const)))

/-- Assume [measurability (`Measurable p`)](hyp:hp). Then [The fixed actual averaged-score derivative is measurable without any measurability assumption on its regression argument](goal).

In notation: `Measurable (conditionalScoreDerivative Measure.count p AttScoreComponents.attMeanScore γ)`. -/
lemma score_derivative_measurable {Z : Type*} [MeasurableSpace Z]
    (p : Z × (Bool × Bool) → ℝ) (hp : Measurable p) (γ : Z → ℝ) :
    Measurable (conditionalScoreDerivative (Measure.count : Measure (Bool × Bool)) p attMeanScore γ) := by
  have h : conditionalScoreDerivative (Measure.count : Measure (Bool × Bool)) p attMeanScore γ =
      (fun z => -(p (z,(false,false))+p (z,(false,true))) /
        marginalDensity (Measure.count : Measure (Bool × Bool)) p z) := funext (score_derivative p γ)
  rw [h]
  have hm : Measurable (marginalDensity (Measure.count : Measure (Bool × Bool)) p) :=
    hp.stronglyMeasurable.integral_prod_right'.measurable
  exact ((hp.comp (measurable_id.prodMk measurable_const)).add
    (hp.comp (measurable_id.prodMk measurable_const))).neg.div hm

/-- With [nonvanishing of `p (z, false, false) + p (z, false, true)`](hyp:hControl); [nonvanishing of `marginalDensity Measure.count p z`](hyp:hMarginal), [Identifies the original fixed negative auxiliary-times-score-derivative weight with target density divided by total marginal density on positive candidate sections](goal). -/
lemma fixed_weight_formula {X : Type*} [MeasurableSpace X]
    (p : (X × PUnit) × (Bool × Bool) → ℝ) (q : X × PUnit → ℝ)
    (γ : X × PUnit → ℝ) (z : X × PUnit)
    (hControl : p (z,(false,false))+p (z,(false,true)) ≠ 0)
    (hMarginal : marginalDensity (Measure.count : Measure (Bool × Bool)) p z ≠ 0) :
    -Definitions.selectedAlpha attAlphaSlice p q z *
      conditionalScoreDerivative (Measure.count : Measure (Bool × Bool)) p attMeanScore γ z =
        q z/marginalDensity (Measure.count : Measure (Bool × Bool)) p z := by
  rw [selected_alpha_formula,score_derivative]
  field_simp [hControl,hMarginal]

/-- Assume [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd). Then [Original admissible slice boxes bound the control mass and the actual covariate marginal under arbitrary raw presentations](goal). -/
lemma candidate_control_marginal_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ)
    (model : Set (ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit)))
    (P : ProbabilityMeasure ((X × PUnit) × (Bool × Bool))) (Q : ProbabilityMeasure (X × PUnit))
    (p : (X × PUnit) × (Bool × Bool) → ℝ) (q : X × PUnit → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q) :
    ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit),
      (2*l ≤ p (z,(false,false))+p (z,(false,true)) ∧
        p (z,(false,false))+p (z,(false,true)) ≤ 2*u) ∧
      (4*l ≤ marginalDensity (Measure.count : Measure (Bool × Bool)) p z ∧
        marginalDensity (Measure.count : Measure (Bool × Bool)) p z ≤ 4*u) := by
  have hs := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := (Measure.count : Measure PUnit))).ae hAd.2.2.2
  filter_upwards [hs] with z hz
  have h00 := hz.1 (z.2,(false,false))
  have h01 := hz.1 (z.2,(false,true))
  have h10 := hz.1 (z.2,(true,false))
  have h11 := hz.1 (z.2,(true,true))
  change l ≤ p (z,(false,false)) ∧ p (z,(false,false)) ≤ u at h00
  change l ≤ p (z,(false,true)) ∧ p (z,(false,true)) ≤ u at h01
  change l ≤ p (z,(true,false)) ∧ p (z,(true,false)) ≤ u at h10
  change l ≤ p (z,(true,true)) ∧ p (z,(true,true)) ≤ u at h11
  rw [joint_marginal_formula]
  constructor <;> constructor <;> linarith [h00.1,h00.2,h01.1,h01.2,h10.1,h10.2,h11.1,h11.2]

/-- With [strict positivity of `l`](hyp:hl); [membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μX Measure.count Measure.count {h | ∀ (o : PUnit.{u_2 + 1} × Bool × Bool), l ≤ h o ∧ h o ≤ u} model P Q p q`](hyp:hAd), [The original selected ATT regression lies between zero and one almost everywhere on every admissible positive candidate presentation](goal). -/
lemma candidate_gamma_range {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit)))
    (P : ProbabilityMeasure ((X × PUnit) × (Bool × Bool))) (Q : ProbabilityMeasure (X × PUnit))
    (p : (X × PUnit) × (Bool × Bool) → ℝ) (q : X × PUnit → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q) :
    ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit),
      0 ≤ Definitions.selectedGamma attGammaSlice p z ∧ Definitions.selectedGamma attGammaSlice p z ≤ 1 := by
  have hs := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := (Measure.count : Measure PUnit))).ae hAd.2.2.2
  filter_upwards [hs] with z hz
  have h00 := hz.1 (z.2,(false,false))
  have h01 := hz.1 (z.2,(false,true))
  change l ≤ p (z,(false,false)) ∧ p (z,(false,false)) ≤ u at h00
  change l ≤ p (z,(false,true)) ∧ p (z,(false,true)) ≤ u at h01
  have hc : 0 < p (z,(false,false))+p (z,(false,true)) := by linarith
  rw [selected_gamma_formula]
  exact ⟨div_nonneg (hl.le.trans h01.1) hc.le,(div_le_one hc).mpr (by linarith)⟩

/-- Assume [`l` is positive](hyp:hl); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd). Then [The averaged ATT score derivative is nonzero almost everywhere under the actual candidate training marginal.](goal). -/
lemma candidate_score_derivative_nonzero {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit)))
    (P : ProbabilityMeasure ((X × PUnit) × (Bool × Bool))) (Q : ProbabilityMeasure (X × PUnit))
    (p : (X × PUnit) × (Bool × Bool) → ℝ) (q : X × PUnit → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q)
    (γ : X × PUnit → ℝ) :
    ∀ᵐ z ∂(trainingMarginal P : Measure (X × PUnit)),
      conditionalScoreDerivative (Measure.count : Measure (Bool × Bool)) p attMeanScore γ z ≠ 0 := by
  have hBounds := candidate_control_marginal_bounds μX l u model P Q p q hAd
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod (Measure.count : Measure PUnit))
    (Measure.count : Measure (Bool × Bool)) P p hAd.2.1
  have hAC : (trainingMarginal P : Measure (X × PUnit)) ≪ μX.prod (Measure.count : Measure PUnit) := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hRef : ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit),
      conditionalScoreDerivative (Measure.count : Measure (Bool × Bool)) p attMeanScore γ z ≠ 0 := by
    filter_upwards [hBounds] with z hz
    rw [score_derivative]
    have hc : 0 < p (z,(false,false))+p (z,(false,true)) := by linarith [hz.1.1]
    have hm : 0 < marginalDensity (Measure.count : Measure (Bool × Bool)) p z := by linarith [hz.2.1]
    exact div_ne_zero (neg_ne_zero.mpr hc.ne') hm.ne'
  exact hRef.filter_mono hAC.ae_le

/-- Assume [positivity `0 < l`](hyp:hl), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd). Then [The original selected ATT regression belongs to the common reference L2 space for every admissible positive candidate presentation](goal).

The conclusion in notation is `MemLp (Definitions.selectedGamma attGammaSlice p) 2 (μX.prod Measure.count)`. -/
lemma candidate_gamma_memLp {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit)))
    (P : ProbabilityMeasure ((X × PUnit) × (Bool × Bool))) (Q : ProbabilityMeasure (X × PUnit))
    (p : (X × PUnit) × (Bool × Bool) → ℝ) (q : X × PUnit → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q) :
    MemLp (Definitions.selectedGamma attGammaSlice p) 2 (μX.prod (Measure.count : Measure PUnit)) := by
  apply MemLp.of_bound (selected_gamma_measurable p hAd.2.1.1).aestronglyMeasurable 1
  filter_upwards [candidate_gamma_range μX l u hl model P Q p q hAd] with z hz
  change |Definitions.selectedGamma attGammaSlice p z| ≤ 1
  rw [abs_of_nonneg hz.1]
  exact hz.2

/-- Assume [positivity of `l`](hyp:hl); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX Measure.count Measure.count {h | ∀ (o : PUnit.{u_2 + 1} × Bool × Bool), l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd). Then [One common measurable reference-L2 raw domain is dense in every actual candidate population L2 space and contains its original regression](goal).

In notation: `Assumptions.IsDenseFunctionDomain P (AteRieszComponents.referenceFunctionDomain (μX.prod Measure.count)) ∧ Definitions.selectedGamma attGammaSlice p ∈ AteRieszComponents.referenceFunctionDomain (μX.prod Measure.count)`. -/
lemma candidate_dense_domain {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit)))
    (P : ProbabilityMeasure ((X × PUnit) × (Bool × Bool))) (Q : ProbabilityMeasure (X × PUnit))
    (p : (X × PUnit) × (Bool × Bool) → ℝ) (q : X × PUnit → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q) :
    Assumptions.IsDenseFunctionDomain P (AteRieszComponents.referenceFunctionDomain
      (μX.prod (Measure.count : Measure PUnit))) ∧
    Definitions.selectedGamma attGammaSlice p ∈ AteRieszComponents.referenceFunctionDomain
      (μX.prod (Measure.count : Measure PUnit)) := by
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod (Measure.count : Measure PUnit))
    (Measure.count : Measure (Bool × Bool)) P p hAd.2.1
  have hb := candidate_control_marginal_bounds μX l u model P Q p q hAd
  have hUpper := TargetDifferentialComponents.measure_domination_of_density_upper
    (μX.prod (Measure.count : Measure PUnit)) (trainingMarginal P) _ hMarg (4*u) (hb.mono fun _ h => h.2.2)
  obtain ⟨D,hD,hLower⟩ := AteRieszComponents.reference_domination_of_density_lower
    (μX.prod (Measure.count : Measure PUnit)) (trainingMarginal P) _ hMarg (4*l) (by positivity)
      (hb.mono fun _ h => h.2.1)
  exact ⟨AteRieszComponents.reference_domain_dense _ P _ D ENNReal.ofReal_ne_top hD hUpper hLower,
    selected_gamma_measurable p hAd.2.1.1,candidate_gamma_memLp μX l u hl model P Q p q hAd⟩

/-- Assume [positivity of `l`](hyp:hl); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX Measure.count Measure.count {h | ∀ (o : PUnit.{u_2 + 1} × Bool × Bool), l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd). Then [The original ATT score at its original regression is absolutely integrable under every actual admissible candidate law](goal).

In notation: `Integrable (fun o => AttScoreComponents.attMeanScore o (Definitions.selectedGamma attGammaSlice p o.1)) ↑P`. -/
lemma candidate_score_integrable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit)))
    (P : ProbabilityMeasure ((X × PUnit) × (Bool × Bool))) (Q : ProbabilityMeasure (X × PUnit))
    (p : (X × PUnit) × (Bool × Bool) → ℝ) (q : X × PUnit → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q) :
    Integrable (fun o => attMeanScore o (Definitions.selectedGamma attGammaSlice p o.1))
      (P : Measure ((X × PUnit) × (Bool × Bool))) := by
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod (Measure.count : Measure PUnit))
    (Measure.count : Measure (Bool × Bool)) P p hAd.2.1
  have hAC : (trainingMarginal P : Measure (X × PUnit)) ≪ μX.prod (Measure.count : Measure PUnit) := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hRange := candidate_gamma_range μX l u hl model P Q p q hAd
  have hPull := ae_of_ae_map measurable_fst.aemeasurable (hRange.filter_mono hAC.ae_le)
  have hg := selected_gamma_measurable p hAd.2.1.1
  have hMask : Measurable (fun b : Bool => if b then (0 : ℝ) else 1) := measurable_of_countable _
  have hY : Measurable (fun b : Bool => if b then (1 : ℝ) else 0) := measurable_of_countable _
  have hm : Measurable (fun o : (X × PUnit) × (Bool × Bool) =>
      attMeanScore o (Definitions.selectedGamma attGammaSlice p o.1)) :=
    (hMask.comp (measurable_fst.comp measurable_snd)).mul
      ((hY.comp (measurable_snd.comp measurable_snd)).sub (hg.comp measurable_fst))
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  filter_upwards [hPull] with o ho
  change |(if o.2.1 then (0 : ℝ) else 1)*((if o.2.2 then (1 : ℝ) else 0)-
    Definitions.selectedGamma attGammaSlice p o.1)| ≤ 1
  cases o.2.1 <;> cases o.2.2 <;>
    simp only [Bool.false_eq_true,↓reduceIte,one_mul,zero_mul,abs_zero,zero_sub,abs_neg]
  · rw [abs_of_nonneg ho.1]
    exact ho.2
  · exact abs_le.mpr ⟨by linarith [ho.1,ho.2],by linarith [ho.1,ho.2]⟩
  · norm_num
  · norm_num

/-- Assume [positivity `0 < l`](hyp:hl), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd). Then [Proves the original conditional-expectation score equation under each actual candidate training law](goal).

The conclusion in notation is `Definitions.ScoreMoment P (fun x => Definitions.selectedGamma attGammaSlice p) AttScoreComponents.attMeanScore`. -/
lemma candidate_score_moment {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit)))
    (P : ProbabilityMeasure ((X × PUnit) × (Bool × Bool))) (Q : ProbabilityMeasure (X × PUnit))
    (p : (X × PUnit) × (Bool × Bool) → ℝ) (q : X × PUnit → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q) :
    Definitions.ScoreMoment P (fun _ => Definitions.selectedGamma attGammaSlice p) attMeanScore := by
  have hInt := candidate_score_integrable μX l u hl model P Q p q hAd
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod (Measure.count : Measure PUnit))
    (Measure.count : Measure (Bool × Bool)) P p hAd.2.1
  have hAC : (trainingMarginal P : Measure (X × PUnit)) ≪ μX.prod (Measure.count : Measure PUnit) := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hBounds := candidate_control_marginal_bounds μX l u model P Q p q hAd
  have hRoot : ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit),
      conditionalScoreMean (Measure.count : Measure (Bool × Bool)) p attMeanScore z
        (Definitions.selectedGamma attGammaSlice p z)=0 := by
    filter_upwards [hBounds] with z hz
    have hc : p (z,(false,false))+p (z,(false,true)) ≠ 0 := by
      have hh : 0 < p (z,(false,false))+p (z,(false,true)) := by linarith [hz.1.1]
      exact hh.ne'
    rw [score_conditional_mean,selected_gamma_formula,div_mul_cancel₀ _ hc,sub_self,zero_div]
  have hCond := GeneralUpperBiasComponents.score_condExp (μX.prod (Measure.count : Measure PUnit))
    (Measure.count : Measure (Bool × Bool)) P p attMeanScore
      (Definitions.selectedGamma attGammaSlice p) hAd.2.1 hInt
  exact hCond.trans (ae_of_ae_map measurable_fst.aemeasurable (hRoot.filter_mono hAC.ae_le))

/-- Assume [`l` is positive](hyp:hl); [`(P,Q)` belongs to `absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) phat r l u) attTargetLaw`](hyp:hPQ). Then [Every member of the original full lifted ATT model has the derived target-density bounds for its original selected target presentation](goal). -/
lemma full_model_target_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (phat : X × (Bool × Bool) → ℝ) (r l u : ℝ) (hl : 0 < l)
    (P : ProbabilityMeasure ((X × PUnit) × (Bool × Bool))) (Q : ProbabilityMeasure (X × PUnit))
    (hPQ : (P,Q) ∈ absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) phat r l u) attTargetLaw) :
    ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit),
      2*l ≤ applicationDensity (μX.prod absentReference) (fun _ => True) Q z ∧
      applicationDensity (μX.prod absentReference) (fun _ => True) Q z ≤ u/l := by
  obtain ⟨R,hR,_hP,hQ⟩ := hPQ
  change Q = liftAbsentTarget (attTargetLaw R) at hQ
  rw [hQ]
  obtain ⟨p,hp,_hregular,_hdist,hbound⟩ := hR
  have hpos := AttLawComponents.represented_treated_positive μX R p hp
    (hbound.mono fun _ ho => lt_of_lt_of_le hl ho.1)
  have hFlatRep := AttTargetDensityComponents.selected_target_represents μX R p hp hpos
  have hLift := AttPresentationComponents.selected_target_lift_ae μX (attTargetLaw R) _ hFlatRep
  have hBounds := AttTargetDensityComponents.selected_target_density_bounds μX R p hp l u hl hbound
  have hPull := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := (Measure.count : Measure PUnit))).ae hBounds
  filter_upwards [hLift,hPull] with z heq hz
  rw [heq]
  exact hz

end Papers.GeneralFunctional.AttScoreComponents
