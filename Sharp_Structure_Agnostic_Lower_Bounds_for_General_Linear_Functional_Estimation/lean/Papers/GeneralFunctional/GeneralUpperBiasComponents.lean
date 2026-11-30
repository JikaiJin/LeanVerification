module
public import Papers.GeneralFunctional.GeneralUpperStochasticComponents
public import Papers.GeneralFunctional.AteUpperComponents
public import Papers.GeneralFunctional.Helpers.Regression
public import Papers.GeneralFunctional.Helpers.Representation
public import Papers.GeneralFunctional.Helpers.UpperModel
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Papers.GeneralFunctional.Helpers.NoShiftCoupling
public import Papers.GeneralFunctional.DensityPresentationComponents
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.GeneralUpperBiasComponents
/-- If [p represents the probability law P relative to the reference measure](hyp:hp), [integrating a real function under P equals integrating its density-weighted product under the reference](goal). This identity uses Lean integral values without an additional integrability premise; the corresponding integrability equivalence is stated separately. -/
lemma represented_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : ProbabilityMeasure Ω) (p F : Ω → ℝ) (hp : RepresentsDensity μ P p) :
    (∫ o, F o ∂(P : Measure Ω)) = ∫ o, F o*p o ∂μ := by
  rw [← hp.2.2,integral_withDensity_eq_integral_toReal_smul hp.1.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [hp.2.1] with o ho
  simp only [ENNReal.toReal_ofReal ho,smul_eq_mul,mul_comm]
/-- If [p represents the probability law P relative to the reference measure](hyp:hp), [a real function is integrable under P exactly when its density-weighted product is integrable under the reference](goal). This equivalence supplies absolute integrability before subsequent applications of Fubini. -/
lemma represented_integrable_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : ProbabilityMeasure Ω) (p F : Ω → ℝ) (hp : RepresentsDensity μ P p) :
    Integrable F (P : Measure Ω) ↔ Integrable (fun o => F o*p o) μ := by
  rw [← hp.2.2,integrable_withDensity_iff_integrable_smul' hp.1.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integrable_congr
  filter_upwards [hp.2.1] with o ho
  simp only [ENNReal.toReal_ofReal ho,smul_eq_mul,mul_comm]
/-- For [a real density representing the probability law P](hyp:hp), [its integral under the reference measure equals one](goal). Nonnegativity almost everywhere and the represented probability mass give the identity. -/
lemma represented_density_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : ProbabilityMeasure Ω) (p : Ω → ℝ) (hp : RepresentsDensity μ P p) : (∫ o, p o ∂μ) = 1 := by
  have h := represented_integral μ P p (fun _ => (1 : ℝ)) hp
  simpa using h.symm
/-- For [a density representing the training law under the product reference](hyp:hp), [integrating out the outcome coordinate gives a density representing the actual training marginal under the covariate reference](goal). The two reference measures are sigma-finite; the result includes measurability and almost-everywhere nonnegativity of the marginal density. -/
lemma marginal_represents {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (p : Z × W → ℝ) (hp : RepresentsDensity (μZ.prod μW) P p) :
    RepresentsDensity μZ (trainingMarginal P) (marginalDensity μW p) := by
  let m := marginalDensity μW p
  have hpi := DensityPresentationComponents.represented_density_integrable (μZ.prod μW) P p hp
  have hmMeas : Measurable m := hp.1.stronglyMeasurable.integral_prod_right'.measurable
  have hmi : Integrable m μZ := hpi.integral_prod_left
  have hmPos : ∀ᵐ z ∂μZ, 0 ≤ m z := by
    filter_upwards [Measure.ae_ae_of_ae_prod hp.2.1] with z hz
    exact integral_nonneg_of_ae hz
  have hmInt : (∫ z, m z ∂μZ) = 1 := by
    change (∫ z, (∫ w, p (z,w) ∂μW) ∂μZ) = 1
    rw [← integral_prod p hpi]
    exact represented_density_mass (μZ.prod μW) P p hp
  have hProb : IsProbabilityMeasure (μZ.withDensity (fun z => ENNReal.ofReal (m z))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hmi hmPos,hmInt]
    norm_num
  let Q : ProbabilityMeasure Z := ⟨μZ.withDensity (fun z => ENNReal.ofReal (m z)),hProb⟩
  have hQ : RepresentsDensity μZ Q m := ⟨hmMeas,hmPos,rfl⟩
  have hS := NoShiftComponents.density_marginal μZ μW p hpi
  rw [DensityPresentationComponents.represented_density_signed (μZ.prod μW) P p hp,
    training_marginal_signed_map P] at hS
  have hQS : (Q : Measure Z).toSignedMeasure = (trainingMarginal P : Measure Z).toSignedMeasure :=
    (DensityPresentationComponents.represented_density_signed μZ Q m hQ).symm.trans hS.symm
  exact ⟨hmMeas,hmPos,Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp hQS⟩
/-- Given [a represented probability density](hyp:hp) and [a measurable observation event](hyp:hs), [the integral over that event under the probability law equals the density-weighted reference integral over the same event](goal). The statement uses Lean integral values without a separate integrability premise. -/
lemma represented_set_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : ProbabilityMeasure Ω) (p F : Ω → ℝ) (hp : RepresentsDensity μ P p)
    (s : Set Ω) (hs : MeasurableSet s) :
    (∫ o in s, F o ∂(P : Measure Ω)) = ∫ o in s, F o*p o ∂μ := by
  rw [← hp.2.2,restrict_withDensity hs,
    integral_withDensity_eq_integral_toReal_smul hp.1.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hp.2.1] with o ho
  simp only [ENNReal.toReal_ofReal ho,smul_eq_mul,mul_comm]
/-- Assume [p represents the joint probability law](hyp:hp), [the observation integrand is integrable under that law](hyp:hF), and [the covariate event is measurable](hyp:hs). Then [its integral over the covariate event equals the iterated density-weighted outcome and covariate integrals](goal). Integrability justifies the product-integral interchange. -/
lemma represented_fst_set_integral {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (p F : Z × W → ℝ)
    (hp : RepresentsDensity (μZ.prod μW) P p) (hF : Integrable F (P : Measure (Z × W)))
    (s : Set Z) (hs : MeasurableSet s) :
    (∫ o in Prod.fst ⁻¹' s, F o ∂(P : Measure (Z × W))) =
      ∫ z in s, (∫ w, F (z,w)*p (z,w) ∂μW) ∂μZ := by
  rw [represented_set_integral (μZ.prod μW) P p F hp _ (measurable_fst hs)]
  have hFi := (represented_integrable_iff (μZ.prod μW) P p F hp).mp hF
  have hpre : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set W) := by ext o; simp
  rw [hpre]
  simpa only [Measure.restrict_univ] using setIntegral_prod (fun o => F o*p o) (s := s) (t := Set.univ) hFi.integrableOn
/-- For [a represented joint density](hyp:hp) and [an integrable observation function](hyp:hF), [a measurable covariate function factors the chosen conditional expectation and is integrable under the actual training marginal](goal). Its product with the raw marginal density equals the density-weighted outcome integral almost everywhere under the covariate reference. The factorization of the chosen conditional expectation is an equality of functions. -/
lemma density_conditional_factor {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (p F : Z × W → ℝ)
    (hp : RepresentsDensity (μZ.prod μW) P p) (hF : Integrable F (P : Measure (Z × W))) :
    ∃ g : Z → ℝ, Measurable g ∧ Integrable g (trainingMarginal P : Measure Z) ∧
      ((P : Measure (Z × W))[F | MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)]) = g ∘ Prod.fst ∧
      ∀ᵐ z ∂μZ, g z*marginalDensity μW p z = ∫ w, F (z,w)*p (z,w) ∂μW := by
  have hσ : (MeasurableSpace.comap (Prod.fst : Z × W → Z) (inferInstance : MeasurableSpace Z)) ≤ (inferInstance : MeasurableSpace (Z × W)) := (measurable_fst : Measurable (Prod.fst : Z × W → Z)).comap_le
  obtain ⟨g,hg,hFactor⟩ := (stronglyMeasurable_condExp (μ := (P : Measure (Z × W))) (m := (MeasurableSpace.comap (Prod.fst : Z × W → Z) (inferInstance : MeasurableSpace Z))) (f := F)).exists_eq_measurable_comp
    (f := (Prod.fst : Z × W → Z))
  have hCInt : Integrable (g ∘ Prod.fst) (P : Measure (Z × W)) := by
    rw [← hFactor]
    exact integrable_condExp
  have hgInt : Integrable g (trainingMarginal P : Measure Z) := by
    change Integrable g (Measure.map Prod.fst (P : Measure (Z × W)))
    exact (integrable_map_measure hg.aestronglyMeasurable measurable_fst.aemeasurable).mpr hCInt
  have hFi := (represented_integrable_iff (μZ.prod μW) P p F hp).mp hF
  have hGi := (represented_integrable_iff (μZ.prod μW) P p (g ∘ Prod.fst) hp).mp hCInt
  have hGmInt : Integrable (fun z => g z*marginalDensity μW p z) μZ := by
    simpa only [Function.comp_apply,marginalDensity,integral_const_mul] using hGi.integral_prod_left
  have hNInt : Integrable (fun z => ∫ w, F (z,w)*p (z,w) ∂μW) μZ := hFi.integral_prod_left
  refine ⟨g,hg.measurable,hgInt,hFactor,?_⟩
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hGmInt hNInt
  intro s hs _hfinite
  have hsσ : MeasurableSet[(MeasurableSpace.comap (Prod.fst : Z × W → Z) (inferInstance : MeasurableSpace Z))] (Prod.fst ⁻¹' s) := ⟨s,hs,rfl⟩
  have hCE := setIntegral_condExp hσ hF hsσ
  rw [hFactor] at hCE
  have hGSet : (∫ o in Prod.fst ⁻¹' s, (g ∘ Prod.fst) o ∂(P : Measure (Z × W))) =
      ∫ z in s, g z*marginalDensity μW p z ∂μZ := by
    simpa only [Function.comp_apply,marginalDensity,integral_const_mul] using
      represented_fst_set_integral μZ μW P p (g ∘ Prod.fst) hp hCInt s hs
  exact hGSet.symm.trans (hCE.trans (represented_fst_set_integral μZ μW P p F hp hF s hs))
/-- If [p represents the joint probability law](hyp:hp), [its raw marginal density is strictly positive almost everywhere under the actual training marginal](goal). This is an actual-marginal statement, with no positivity assertion on covariate-reference null-law fibres. -/
lemma marginal_density_positive {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (p : Z × W → ℝ) (hp : RepresentsDensity (μZ.prod μW) P p) :
    ∀ᵐ z ∂(trainingMarginal P : Measure Z), 0 < marginalDensity μW p z := by
  have hm := marginal_represents μZ μW P p hp
  rw [← hm.2.2,ae_withDensity_iff hm.1.ennreal_ofReal]
  filter_upwards [hm.2.1] with z hz hWeight
  rcases lt_or_eq_of_le hz with hpos | hzero
  · exact hpos
  · exfalso
    apply hWeight
    rw [← hzero]
    simp
/-- Given [a represented joint density](hyp:hp) and [an integrable observation function](hyp:hF), [the conditional expectation given the covariate equals the density-weighted outcome integral divided by the raw marginal density almost everywhere under the joint law](goal). The denominator is positive on the actual-marginal full-measure set used by the proof. -/
lemma density_condExp_ratio {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (p F : Z × W → ℝ)
    (hp : RepresentsDensity (μZ.prod μW) P p) (hF : Integrable F (P : Measure (Z × W))) :
    ((P : Measure (Z × W))[F | MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)]) =ᵐ[(P : Measure (Z × W))]
      (fun o => (∫ w, F (o.1,w)*p (o.1,w) ∂μW)/marginalDensity μW p o.1) := by
  obtain ⟨g,_hg,_hgi,hFactor,hWeighted⟩ := density_conditional_factor μZ μW P p F hp hF
  have hm := marginal_represents μZ μW P p hp
  have hAC : (trainingMarginal P : Measure Z) ≪ μZ := by
    rw [← hm.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hEq := hWeighted.filter_mono hAC.ae_le
  have hRatio : ∀ᵐ z ∂(trainingMarginal P : Measure Z),
      g z = (∫ w, F (z,w)*p (z,w) ∂μW)/marginalDensity μW p z := by
    filter_upwards [hEq,marginal_density_positive μZ μW P p hp] with z hz hpos
    exact (eq_div_iff hpos.ne').mpr hz
  have hPull : ∀ᵐ o ∂(P : Measure (Z × W)),
      g o.1 = (∫ w, F (o.1,w)*p (o.1,w) ∂μW)/marginalDensity μW p o.1 :=
    ae_of_ae_map measurable_fst.aemeasurable hRatio
  rw [hFactor]
  exact hPull
/-- Given [a represented joint density](hyp:hp) and [integrability of the covariate-only function under the joint law](hyp:ha), [there is a measurable covariate version integrable under the training marginal equal almost everywhere to that function](goal). No global measurability of the original covariate function is assumed. -/
lemma covariate_integrable_measurable_version {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (p : Z × W → ℝ) (a : Z → ℝ)
    (hp : RepresentsDensity (μZ.prod μW) P p)
    (ha : Integrable (fun o : Z × W => a o.1) (P : Measure (Z × W))) :
    ∃ g : Z → ℝ, Measurable g ∧ Integrable g (trainingMarginal P : Measure Z) ∧
      g =ᵐ[(trainingMarginal P : Measure Z)] a := by
  obtain ⟨g,hg,hgi,_hFactor,hWeighted⟩ := density_conditional_factor μZ μW P p (fun o => a o.1) hp ha
  have hm := marginal_represents μZ μW P p hp
  have hAC : (trainingMarginal P : Measure Z) ≪ μZ := by
    rw [← hm.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hEq : ∀ᵐ z ∂μZ, g z*marginalDensity μW p z = a z*marginalDensity μW p z := by
    simpa only [integral_const_mul,marginalDensity] using hWeighted
  refine ⟨g,hg,hgi,?_⟩
  filter_upwards [hEq.filter_mono hAC.ae_le,marginal_density_positive μZ μW P p hp] with z hz hpos
  exact mul_right_cancel₀ hpos.ne' hz
/-- For [a represented joint density](hyp:hp) and [an integrable covariate-only function under the joint law](hyp:ha), [conditioning that function on the covariate returns it almost everywhere under the joint law](goal). A measurable covariate version is obtained from the density representation. -/
lemma covariate_condExp_self {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (p : Z × W → ℝ) (a : Z → ℝ)
    (hp : RepresentsDensity (μZ.prod μW) P p)
    (ha : Integrable (fun o : Z × W => a o.1) (P : Measure (Z × W))) :
    ((P : Measure (Z × W))[fun o => a o.1 | MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)]) =ᵐ[(P : Measure (Z × W))]
      (fun o => a o.1) := by
  have hRatio := density_condExp_ratio μZ μW P p (fun o => a o.1) hp ha
  have hPos : ∀ᵐ o ∂(P : Measure (Z × W)), 0 < marginalDensity μW p o.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (marginal_density_positive μZ μW P p hp)
  filter_upwards [hRatio,hPos] with o ho hpos
  change 0 < (∫ w, p (o.1,w) ∂μW) at hpos
  simpa only [integral_const_mul,marginalDensity,mul_div_cancel_right₀ _ hpos.ne'] using ho
/-- For [a represented joint density](hyp:hp) and [an integrable observation score evaluated at g](hyp:hg), [conditioning the score on the covariate equals the density-defined conditional score mean almost everywhere under the joint law](goal). This is a score-mean identity, with no differentiability condition on individual observation scores. -/
lemma score_condExp {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (p : Z × W → ℝ)
    (ρ : Z × W → ℝ → ℝ) (g : Z → ℝ)
    (hp : RepresentsDensity (μZ.prod μW) P p)
    (hg : Integrable (fun o : Z × W => ρ o (g o.1)) (P : Measure (Z × W))) :
    ((P : Measure (Z × W))[fun o => ρ o (g o.1) | MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)]) =ᵐ[(P : Measure (Z × W))]
      (fun o => conditionalScoreMean μW p ρ o.1 (g o.1)) := by
  exact density_condExp_ratio μZ μW P p (fun o => ρ o (g o.1)) hp hg
/-- Assume [A is nonnegative](hyp:hA). The [representer and regression-difference functions are measurable](hyp:hNu,hD), as are [the fitted auxiliary function and a version of the derivative product](hyp:hHat,hV). Require [that version to equal a times d almost everywhere](hyp:hVEq), [a to be nonzero almost everywhere](hyp:hNe), [the chosen auxiliary to equal minus nu divided by a almost everywhere](hyp:hAlpha), and [both auxiliary functions to be pointwise bounded by A](hyp:hBounds). Then [a measurable weight bounded by A gives the displayed cancellation and does not increase the fitted auxiliary error almost everywhere](goal). The chosen auxiliary itself need not be globally measurable. -/
lemma bounded_fit_weight_version {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (nu d a alpha ahat V : Z → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hNu : Measurable nu) (hD : Measurable d) (hHat : Measurable ahat) (hV : Measurable V)
    (hVEq : V =ᵐ[μ] (fun z => a z*d z))
    (hNe : ∀ᵐ z ∂μ, a z ≠ 0) (hAlpha : ∀ᵐ z ∂μ, alpha z = -nu z/a z)
    (hBounds : ∀ z, |ahat z| ≤ A ∧ |alpha z| ≤ A) :
    ∃ w : Z → ℝ, Measurable w ∧ (∀ z, |w z| ≤ A) ∧
      ∀ᵐ z ∂μ, w z*a z*d z = -nu z*d z ∧ |ahat z-w z| ≤ |ahat z-alpha z| := by
  classical
  let w0 := fun z => if d z = 0 then ahat z else -(nu z*d z)/V z
  have hEqSet : MeasurableSet {z | d z = 0} := measurableSet_eq_fun hD measurable_const
  have hw0 : Measurable w0 := Measurable.ite hEqSet hHat ((hNu.mul hD).neg.div hV)
  let w := fun z => min A (max (-A) (w0 z))
  have hw : Measurable w := measurable_const.min (measurable_const.max hw0)
  have hclip (v : ℝ) : |min A (max (-A) v)| ≤ A := by
    apply abs_le.mpr
    exact ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩
  have hclipEq (v : ℝ) (hv : |v| ≤ A) : min A (max (-A) v) = v := by
    rw [max_eq_right (abs_le.mp hv).1,min_eq_right (abs_le.mp hv).2]
  refine ⟨w,hw,fun z => hclip _,?_⟩
  filter_upwards [hVEq,hNe,hAlpha] with z hz hne halpha
  by_cases hd : d z = 0
  · have hwz : w z = ahat z := by
      dsimp only [w,w0]
      rw [if_pos hd,hclipEq _ (hBounds z).1]
    rw [hwz,hd,mul_zero,mul_zero,sub_self,abs_zero]
    exact ⟨rfl,abs_nonneg _⟩
  · have hw0Eq : w0 z = alpha z := by
      dsimp only [w0]
      rw [if_neg hd,hz,halpha]
      field_simp
    have hwz : w z = alpha z := by
      dsimp only [w]
      rw [hw0Eq,hclipEq _ (hBounds z).2]
    rw [hwz]
    refine ⟨?_,le_rfl⟩
    rw [halpha]
    field_simp
/-- For [an integrable observation function](hyp:hF), [a measurable covariate weight](hyp:hw), and [a pointwise absolute bound on that weight](hyp:hB), [the weighted integral is unchanged when the observation function is replaced by its conditional expectation given the covariate](goal). The bound ensures integrability of the weighted products. -/
lemma bounded_covariate_integral_condExp {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (F : Z × W → ℝ) (w : Z → ℝ) (A : ℝ)
    (hF : Integrable F (P : Measure (Z × W))) (hw : Measurable w) (hB : ∀ z, |w z| ≤ A) :
    (∫ o, w o.1*F o ∂(P : Measure (Z × W))) =
      ∫ o, w o.1*((P : Measure (Z × W))[F | MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)]) o
        ∂(P : Measure (Z × W)) := by
  have hWStrong : StronglyMeasurable[MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)]
      (fun o : Z × W => w o.1) := hw.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
  have hInt : Integrable (fun o : Z × W => w o.1*F o) (P : Measure (Z × W)) :=
    hF.bdd_mul (hw.comp measurable_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun o => by simpa only [Real.norm_eq_abs] using hB o.1))
  have hCE := condExp_mul_of_stronglyMeasurable_left hWStrong hInt hF
  have hSigma : MeasurableSpace.comap (Prod.fst : Z × W → Z) (inferInstance : MeasurableSpace Z) ≤
      (inferInstance : MeasurableSpace (Z × W)) := measurable_fst.comap_le
  have hEq := integral_congr_ae hCE
  rw [integral_condExp hSigma] at hEq
  exact hEq
/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μZ.prod μW) P p`)](hyp:hp); [density of the raw function domain in the actual population L2 space (`Assumptions.IsDenseFunctionDomain P domain`)](hyp:hDomain); [membership `γ ∈ domain`](hyp:hTrue); [membership `γhat ∈ domain`](hyp:hFit); [existence of the genuine conditional-score scalar derivative at zero and its nonvanishing almost everywhere under the training marginal (`Assumptions.ScoreDerivativeNonzero P μZ μW p hp ρ γ`)](hyp:hNonzero); [absolute integrability (`Integrable (fun o => ρ o (γ o.1)) ↑P`)](hyp:hTrueInt); [measurability of the fitted score and auxiliary functions (`(Measurable fun o => ρ o (γhat o.1)) ∧ Measurable αhat`)](hyp:hMeas); [nonnegative uniform constants bounding both auxiliary functions and the fitted moment map at every covariate (`Assumptions.UpperUniformBounds m₁ γhat αhat (fun z => -↑↑(Definitions.RieszRepresenter P extension) z / conditionalScoreDerivative μW p ρ γ z) A Cm`)](hyp:hU); [the uniform second moment bound for the fitted score (`Assumptions.UpperScoreSecondMoment P ρ γhat Cρ`)](hyp:hM); [the conditional score second-order remainder bound on the function domain (`Assumptions.UpperScoreSecondOrderRemainder P μW p ρ γ domain C2 r2`)](hyp:hR); [the nonnegative error-radius parameters `εγ, εα`](hyp:εγ,εα); [the regression error radius lying within the allowed local remainder radius (`Assumptions.UpperErrorRadius εγ r2`)](hyp:hRadius); [the prescribed regression and auxiliary L2 approximation error bounds (`Assumptions.UpperNuisanceAccuracy P γ (fun z => -↑↑(Definitions.RieszRepresenter P extension) z / conditionalScoreDerivative μW p ρ γ z) γhat αhat εγ εα`)](hyp:hAccuracy). Then [There is a measurable auxiliary fit bounded in absolute value by A everywhere; almost everywhere under the actual training marginal it retains the exact regression-error pairing and its discrepancy from the original fit is no larger, while the fit difference belongs to L2 with norm at most the auxiliary error radius](goal).

In notation: `have nu := ↑↑(Definitions.RieszRepresenter P extension); have a := conditionalScoreDerivative μW p ρ γ; have alpha := fun z => -nu z / a z; ∃ w, Measurable w ∧ (∀ (z : Z), |w z| ≤ A) ∧ (∀ᵐ (z : Z) ∂↑(trainingMarginal P), w z * a z * (γhat z - γ z) = -nu z * (γhat z - γ z) ∧ |αhat z - w z| ≤ |αhat z - alpha z|) ∧ MemLp (fun z => αhat z - w z) 2 ↑(trainingMarginal P) ∧ eLpNorm (fun z => αhat z - w z) 2 ↑(trainingMarginal P) ≤ ↑εα`. -/
lemma upper_fit_weight {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (p : Z × W → ℝ) (hp : RepresentsDensity (μZ.prod μW) P p)
    (ρ : Z × W → ℝ → ℝ) (m₁ : Z → (Z → ℝ) → ℝ)
    (extension : StrongDual ℝ (PopulationL2 P)) (γ γhat αhat : Z → ℝ) (domain : Set (Z → ℝ))
    (hDomain : Assumptions.IsDenseFunctionDomain P domain) (hTrue : γ ∈ domain) (hFit : γhat ∈ domain)
    (hNonzero : Assumptions.ScoreDerivativeNonzero P μZ μW p hp ρ γ)
    (hTrueInt : Integrable (fun o => ρ o (γ o.1)) (P : Measure (Z × W)))
    (hMeas : Measurable (fun o => ρ o (γhat o.1)) ∧ Measurable αhat)
    (A Cm Cρ C2 r2 : ℝ)
    (hU : Assumptions.UpperUniformBounds m₁ γhat αhat
      (fun z => -(Definitions.RieszRepresenter P extension : Z → ℝ) z/conditionalScoreDerivative μW p ρ γ z) A Cm)
    (hM : Assumptions.UpperScoreSecondMoment P ρ γhat Cρ)
    (hR : Assumptions.UpperScoreSecondOrderRemainder P μW p ρ γ domain C2 r2)
    (εγ εα : ℝ≥0) (hRadius : Assumptions.UpperErrorRadius εγ r2)
    (hAccuracy : Assumptions.UpperNuisanceAccuracy P γ
      (fun z => -(Definitions.RieszRepresenter P extension : Z → ℝ) z/conditionalScoreDerivative μW p ρ γ z) γhat αhat εγ εα) :
    let nu := (Definitions.RieszRepresenter P extension : Z → ℝ)
    let a := conditionalScoreDerivative μW p ρ γ
    let alpha := fun z => -nu z/a z
    ∃ w : Z → ℝ, Measurable w ∧ (∀ z, |w z| ≤ A) ∧
      (∀ᵐ z ∂(trainingMarginal P : Measure Z),
        w z*a z*(γhat z-γ z) = -nu z*(γhat z-γ z) ∧ |αhat z-w z| ≤ |αhat z-alpha z|) ∧
      MemLp (fun z => αhat z-w z) 2 (trainingMarginal P : Measure Z) ∧
      eLpNorm (fun z => αhat z-w z) 2 (trainingMarginal P : Measure Z) ≤ (εα : ℝ≥0∞) := by
  let nu := (Definitions.RieszRepresenter P extension : Z → ℝ)
  let a := conditionalScoreDerivative μW p ρ γ
  let alpha := fun z => -nu z/a z
  let d := fun z => γhat z-γ z
  have hγ := hDomain.2.2.2.1 γ hTrue
  have hγhat := hDomain.2.2.2.1 γhat hFit
  have hFitLp : MemLp (fun o => ρ o (γhat o.1)) 2 (P : Measure (Z × W)) :=
    ⟨hMeas.1.aestronglyMeasurable,hM.2.trans_lt ENNReal.ofReal_lt_top⟩
  have hRad : l2Error (trainingMarginal P : Measure Z) γhat γ ≤ ENNReal.ofReal r2 :=
    hAccuracy.1.trans (by simpa using ENNReal.ofReal_le_ofReal hRadius)
  have hRem := (hR.2.2 γhat hFit hγhat.2 hRad).1
  have hIntU : Integrable (fun o : Z × W => a o.1*d o.1) (P : Measure (Z × W)) := by
    apply (((hFitLp.integrable (by norm_num)).sub hTrueInt).sub hRem).congr
    exact Filter.Eventually.of_forall (fun o => by dsimp only [a,d,Pi.sub_apply]; ring)
  obtain ⟨V,hV,_hVInt,hVEq⟩ := covariate_integrable_measurable_version μZ μW P p (fun z => a z*d z) hp hIntU
  obtain ⟨w,hw,hWB,hRel⟩ := bounded_fit_weight_version (trainingMarginal P : Measure Z) nu d a alpha αhat V A hU.1
    (rieszRepresenter_measurable P extension) (hγhat.1.sub hγ.1) hMeas.2 hV hVEq
    (hNonzero.mono fun _ h => h.2) (Filter.Eventually.of_forall (fun _ => rfl))
    (fun z => ⟨(hU.2.2 z).1,(hU.2.2 z).2.1⟩)
  have hNorm : eLpNorm (fun z => αhat z-w z) 2 (trainingMarginal P : Measure Z) ≤ (εα : ℝ≥0∞) := by
    apply (eLpNorm_mono_ae ?_).trans hAccuracy.2
    filter_upwards [hRel] with z hz
    simpa only [Real.norm_eq_abs] using hz.2
  refine ⟨w,hw,hWB,hRel,?_,hNorm⟩
  exact ⟨(hMeas.2.sub hw).aestronglyMeasurable,hNorm.trans_lt ENNReal.coe_lt_top⟩
/-- The [true regression](hyp:hTrue) and [fitted regression](hyp:hFit) lie in the comparison domain. Assume [the continuous L2 functional agrees there with the target moment integrals](hyp:hExt). Then [the difference of those two moment integrals equals the training-marginal integral of the fixed Riesz representer times the regression difference](goal). The same extension and chosen representer are used in both terms. -/
lemma riesz_target_difference {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (m₁ : Z → (Z → ℝ) → ℝ) (extension : StrongDual ℝ (PopulationL2 P))
    (domain : Set (Z → ℝ)) (γ γhat : Z → ℝ) (hTrue : γ ∈ domain) (hFit : γhat ∈ domain)
    (hExt : ∀ f ∈ domain, ∃ hf : MemLp f 2 (trainingMarginal P : Measure Z),
      extension (hf.toLp f) = ∫ z, m₁ z f ∂(Q : Measure Z)) :
    (∫ z, m₁ z γhat ∂(Q : Measure Z))-(∫ z, m₁ z γ ∂(Q : Measure Z)) =
      ∫ z, (Definitions.RieszRepresenter P extension : Z → ℝ) z*(γhat z-γ z) ∂(trainingMarginal P : Measure Z) := by
  let nu := (Definitions.RieszRepresenter P extension : Z → ℝ)
  have hNu : MemLp nu 2 (trainingMarginal P : Measure Z) := Lp.memLp _
  have hId (f : Z → ℝ) (hf : f ∈ domain) : (∫ z, m₁ z f ∂(Q : Measure Z)) = ∫ z, f z*nu z ∂(trainingMarginal P : Measure Z) := by
    obtain ⟨hLf,hEf⟩ := hExt f hf
    have hh := hEf.symm.trans (rieszRepresenter_identity P extension (hLf.toLp f))
    apply hh.trans
    apply integral_congr_ae
    filter_upwards [hLf.coeFn_toLp] with z hz
    rw [hz]
  obtain ⟨hLTrue,_hET⟩ := hExt γ hTrue
  obtain ⟨hLFit,_hEF⟩ := hExt γhat hFit
  rw [hId γhat hFit,hId γ hTrue]
  have hSub : (∫ z, γhat z*nu z ∂(trainingMarginal P : Measure Z))-
      (∫ z, γ z*nu z ∂(trainingMarginal P : Measure Z)) =
      ∫ z, γhat z*nu z-γ z*nu z ∂(trainingMarginal P : Measure Z) :=
    (integral_sub (hLFit.integrable_mul hNu) (hLTrue.integrable_mul hNu)).symm
  rw [hSub]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun z => by change γhat z*nu z-γ z*nu z = nu z*(γhat z-γ z); ring)
/-- Assume [p represents the joint law](hyp:hp), [the true and fitted observation scores are integrable](hyp:hTrue,hFit), [the true score has zero conditional mean](hyp:hScore), and [the conditional mean score obeys the interval Lipschitz condition](hyp:hLip). Then [the absolute fitted-score conditional expectation is bounded by the Lipschitz constant times the regression error almost everywhere under the joint law](goal). -/
lemma fitted_score_condExp_bound {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (p : Z × W → ℝ) (hp : RepresentsDensity (μZ.prod μW) P p)
    (ρ : Z × W → ℝ → ℝ) (γ γhat : Z → ℝ) (C : ℝ)
    (hTrue : Integrable (fun o => ρ o (γ o.1)) (P : Measure (Z × W)))
    (hFit : Integrable (fun o => ρ o (γhat o.1)) (P : Measure (Z × W)))
    (hScore : Definitions.ScoreMoment P (fun _ => γ) ρ)
    (hLip : Assumptions.UpperScoreMeanLipschitz P μW p ρ γ γhat C) :
    ∀ᵐ o ∂(P : Measure (Z × W)),
      |((P : Measure (Z × W))[fun o => ρ o (γhat o.1) |
        MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)]) o| ≤ C*|γhat o.1-γ o.1| := by
  have hTC := score_condExp μZ μW P p ρ γ hp hTrue
  have hFC := score_condExp μZ μW P p ρ γhat hp hFit
  have hLP := ae_of_ae_map measurable_fst.aemeasurable hLip.2
  filter_upwards [hTC,hFC,hScore,hLP] with o ht hf hzero hlip
  have hT0 : conditionalScoreMean μW p ρ o.1 (γ o.1) = 0 := ht.symm.trans hzero
  have hh := hlip.2 (γhat o.1) Set.right_mem_uIcc (γ o.1) Set.left_mem_uIcc
  rw [hT0,sub_zero,← hf] at hh
  exact hh
set_option maxHeartbeats 1000000 in
/-- Use [a represented joint density](hyp:hp), [nonnegative A and C](hyp:_hA,hC), [measurable fitted and cancellation weights](hyp:hHat,hw), and [pointwise A bounds on both weights](hyp:hHatB,hwB). Assume [both scores are integrable](hyp:h1,h0), [their linearized difference is integrable](hyp:hRem), [the true score has zero conditional mean](hyp:hZero), and [the cancellation identity holds almost everywhere under the training marginal](hyp:hRelation). Require [the fitted-score conditional mean bound](hyp:hMeanB), [L2 membership of the representer, regression difference and auxiliary difference](hyp:hNu,hD,hErr), and [their error bounds](hyp:hDB,hErrB) at [nonnegative radii](hyp:εd,εa). Then [the absolute population bias is at most C*εa*εd plus A times the expected absolute conditional mean remainder](goal). -/
lemma conditional_bias_bound {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (p score1 score0 : Z × W → ℝ)
    (hp : RepresentsDensity (μZ.prod μW) P p) (a nu d ahat w : Z → ℝ) (A C : ℝ)
    (_hA : 0 ≤ A) (hC : 0 ≤ C) (hHat : Measurable ahat) (hw : Measurable w)
    (hHatB : ∀ z, |ahat z| ≤ A) (hwB : ∀ z, |w z| ≤ A)
    (h1 : Integrable score1 (P : Measure (Z × W))) (h0 : Integrable score0 (P : Measure (Z × W)))
    (hRem : Integrable (fun o => score1 o-score0 o-a o.1*d o.1) (P : Measure (Z × W)))
    (hZero : ((P : Measure (Z × W))[score0 | MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)]) =ᵐ[(P : Measure (Z × W))] 0)
    (hRelation : ∀ᵐ z ∂(trainingMarginal P : Measure Z), w z*a z*d z = -nu z*d z)
    (hMeanB : ∀ᵐ o ∂(P : Measure (Z × W)),
      |((P : Measure (Z × W))[score1 | MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)]) o| ≤ C*|d o.1|)
    (hNu : MemLp nu 2 (trainingMarginal P : Measure Z)) (hD : MemLp d 2 (trainingMarginal P : Measure Z))
    (hErr : MemLp (fun z => ahat z-w z) 2 (trainingMarginal P : Measure Z))
    (εd εa : ℝ≥0) (hDB : eLpNorm d 2 (trainingMarginal P : Measure Z) ≤ (εd : ℝ≥0∞))
    (hErrB : eLpNorm (fun z => ahat z-w z) 2 (trainingMarginal P : Measure Z) ≤ (εa : ℝ≥0∞)) :
    |(∫ z, nu z*d z ∂(trainingMarginal P : Measure Z))+(∫ o, ahat o.1*score1 o ∂(P : Measure (Z × W)))| ≤
      C*(εa : ℝ)*(εd : ℝ)+A*(∫ o, |((P : Measure (Z × W))[fun o => score1 o-score0 o-a o.1*d o.1 |
        MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)]) o| ∂(P : Measure (Z × W))) := by
  let ambient : MeasurableSpace (Z × W) := inferInstance
  let σ := MeasurableSpace.comap (Prod.fst : Z × W → Z) (inferInstance : MeasurableSpace Z)
  let : MeasurableSpace (Z × W) := ambient
  let μ := (P : Measure (Z × W))
  let U := fun o : Z × W => a o.1*d o.1
  let R := fun o : Z × W => score1 o-score0 o-U o
  let FC := μ[score1 | σ]
  let RC := μ[R | σ]
  have hSigma : σ ≤ ambient := measurable_fst.comap_le
  have hUInt : Integrable U μ := by
    apply ((h1.sub h0).sub hRem).congr
    exact Filter.Eventually.of_forall (fun o => by dsimp only [Pi.sub_apply,U]; ring)
  have hUC := covariate_condExp_self μZ μW P p (fun z => a z*d z) hp hUInt
  have hDiff := condExp_sub h1 h0 σ
  have hRC := condExp_sub (h1.sub h0) hUInt σ
  have hRValue : RC =ᵐ[μ] (fun o => FC o-U o) := by
    filter_upwards [hRC,hDiff,hZero,hUC] with o hr hd hz hu
    dsimp only [Pi.sub_apply,Pi.zero_apply] at hr hd hz hu
    calc
      RC o = (μ[score1-score0 | σ]) o-(μ[U | σ]) o := hr
      _ = FC o-U o := by rw [hd,hz,hu,sub_zero]
  have hNuInt : Integrable (fun z => nu z*d z) (trainingMarginal P : Measure Z) := hNu.integrable_mul hD
  have hNuJoint : Integrable (fun o : Z × W => nu o.1*d o.1) μ := hNuInt.comp_measurable measurable_fst
  have hNuMap : (∫ o, nu o.1*d o.1 ∂μ) = ∫ z, nu z*d z ∂(trainingMarginal P : Measure Z) :=
    (integral_map measurable_fst.aemeasurable hNuInt.aestronglyMeasurable).symm
  have hFCInt : Integrable FC μ := integrable_condExp
  have hRCInt : Integrable RC μ := integrable_condExp
  have hHatFC : Integrable (fun o : Z × W => ahat o.1*FC o) μ := hFCInt.bdd_mul
    (hHat.comp measurable_fst).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun o => by simpa only [Real.norm_eq_abs] using hHatB o.1))
  have hWRC : Integrable (fun o : Z × W => w o.1*RC o) μ := hRCInt.bdd_mul
    (hw.comp measurable_fst).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun o => by simpa only [Real.norm_eq_abs] using hwB o.1))
  have hErrBound (z : Z) : |ahat z-w z| ≤ 2*A :=
    (abs_sub _ _).trans ((add_le_add (hHatB z) (hwB z)).trans_eq (by ring))
  have hErrFC : Integrable (fun o : Z × W => (ahat o.1-w o.1)*FC o) μ := hFCInt.bdd_mul
    ((hHat.sub hw).comp measurable_fst).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun o => by simpa only [Real.norm_eq_abs] using hErrBound o.1))
  have hRelP : ∀ᵐ o ∂μ, w o.1*a o.1*d o.1 = -nu o.1*d o.1 :=
    ae_of_ae_map measurable_fst.aemeasurable hRelation
  have hFactor : (∫ o, ahat o.1*score1 o ∂μ) = ∫ o, ahat o.1*FC o ∂μ :=
    bounded_covariate_integral_condExp P score1 ahat A h1 hHat hHatB
  have hRewrite : (∫ z, nu z*d z ∂(trainingMarginal P : Measure Z))+(∫ o, ahat o.1*score1 o ∂μ) =
      (∫ o, (ahat o.1-w o.1)*FC o ∂μ)+(∫ o, w o.1*RC o ∂μ) := by
    rw [← hNuMap,hFactor]
    calc
      _ = ∫ o, nu o.1*d o.1+ahat o.1*FC o ∂μ := (integral_add hNuJoint hHatFC).symm
      _ = ∫ o, (ahat o.1-w o.1)*FC o+w o.1*RC o ∂μ := by
        apply integral_congr_ae
        filter_upwards [hRelP,hRValue] with o ho hr
        dsimp only [U] at hr
        rw [hr]
        nlinarith [ho]
      _ = _ := integral_add hErrFC hWRC
  have hProd : Integrable (fun z => |(ahat z-w z)*d z|) (trainingMarginal P : Measure Z) :=
    (hErr.integrable_mul hD).norm
  have hProdJoint : Integrable (fun o : Z × W => |(ahat o.1-w o.1)*d o.1|) μ := hProd.comp_measurable measurable_fst
  have hProdMap : (∫ o, |(ahat o.1-w o.1)*d o.1| ∂μ) =
      ∫ z, |(ahat z-w z)*d z| ∂(trainingMarginal P : Measure Z) :=
    (integral_map measurable_fst.aemeasurable hProd.aestronglyMeasurable).symm
  have hCS := AteUpperComponents.integral_abs_mul_le_errors (trainingMarginal P : Measure Z)
    (fun z => ahat z-w z) d εa εd hErr.aestronglyMeasurable hD.aestronglyMeasurable hErrB hDB
  have hMixed : |∫ o, (ahat o.1-w o.1)*FC o ∂μ| ≤ C*(εa : ℝ)*(εd : ℝ) := by
    apply abs_integral_le_integral_abs.trans
    have hDom : ∀ᵐ o ∂μ, |(ahat o.1-w o.1)*FC o| ≤ C*|(ahat o.1-w o.1)*d o.1| := by
      filter_upwards [hMeanB] with o ho
      rw [abs_mul,abs_mul]
      exact (mul_le_mul_of_nonneg_left ho (abs_nonneg _)).trans_eq (by ring)
    have hh := integral_mono_ae hErrFC.norm (hProdJoint.const_mul C) hDom
    rw [integral_const_mul,hProdMap] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left hCS hC).trans_eq (by ring))
  have hRBound : |∫ o, w o.1*RC o ∂μ| ≤ A*(∫ o, |RC o| ∂μ) := by
    apply abs_integral_le_integral_abs.trans
    have hDom : ∀ᵐ o ∂μ, |w o.1*RC o| ≤ A*|RC o| := Filter.Eventually.of_forall (fun o => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hwB o.1) (abs_nonneg _))
    exact (integral_mono_ae hWRC.norm (hRCInt.norm.const_mul A) hDom).trans_eq (integral_const_mul _ _)
  rw [hRewrite]
  exact (abs_add_le _ _).trans (add_le_add hMixed hRBound)
set_option maxHeartbeats 1000000 in
/-- Assume [the density representation `RepresentsDensity (μZ.prod μW) P p`](hyp:hp), and [a real linear domain of measurable square-integrable functions whose L2 classes are dense (`Assumptions.IsDenseFunctionDomain P domain`)](hyp:hDomain), and [membership or inclusion `γ ∈ domain`](hyp:hTrue), and [membership or inclusion `γhat ∈ domain`](hyp:hFit), and [the family of finite Lp memberships `∀ f ∈ domain, ∃ hf : MemLp f 2 (trainingMarginal P : Measure Z), extension (hf.toLp f) = ∫ z, m₁ z f ∂(Q : Measure Z)`](hyp:hExt), and [existence and almost-everywhere nonvanishing of the actual conditional-score derivative at the regression (`Assumptions.ScoreDerivativeNonzero P μZ μW p hp ρ γ`)](hyp:hNonzero), and [integrability expressed by `Integrable (fun o => ρ o (γ o.1)) (P : Measure (Z × W)) ∧ Definitions.ScoreMoment P (fun _ => γ) ρ`](hyp:hScore), and [measurability of `(fun o => ρ o (γhat o.1)) ∧ Measurable αhat ∧ Measurable (fun z => m₁ z γhat)`](hyp:hMeas), and [the identity `Assumptions.UpperUniformBounds m₁ γhat αhat (fun z => -(Definitions.RieszRepresenter P extension : Z → ℝ) z/conditionalScoreDerivative μW p ρ γ z) A Cm`](hyp:hU), and [a nonnegative bound for the L2 norm of the actual fitted-regression score (`Assumptions.UpperScoreSecondMoment P ρ γhat Cρ`)](hyp:hM), and [a nonnegative Lipschitz constant for conditional score means throughout the pointwise interval between regression and fit, with score-density integrability there (`Assumptions.UpperScoreMeanLipschitz P μW p ρ γ γhat C1`)](hyp:hLip), and [a nonnegative quadratic bound and positive radius controlling the integrable conditional-mean score Taylor remainder for every admissible L2 comparison nuisance in that radius (`Assumptions.UpperScoreSecondOrderRemainder P μW p ρ γ domain C2 r2`)](hyp:hR), and [the scalar inputs `εγ, εα`](hyp:εγ,εα), and [the regression error radius at most the score remainder radius (`Assumptions.UpperErrorRadius εγ r2`)](hyp:hRadius), and [the identity `Assumptions.UpperNuisanceAccuracy P γ (fun z => -(Definitions.RieszRepresenter P extension : Z → ℝ) z/conditionalScoreDerivative μW p ρ γ z) γhat αhat εγ εα`](hyp:hAccuracy). Then [The population bias of the displayed debiased target expression is bounded by C1·εγ·εα+A·C2·εγ²](goal).

The conclusion in notation is `|∫ (z : Z), m₁ z γhat ∂↑Q + ∫ (o : Z × W), αhat o.1 * ρ o (γhat o.1) ∂↑P - Definitions.CsTargetFunctional m₁ (fun x => γ) P Q| ≤ C1 * ↑εγ * ↑εα + A * C2 * ↑εγ ^ 2`. -/
lemma upper_population_bias {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z) (p : Z × W → ℝ)
    (hp : RepresentsDensity (μZ.prod μW) P p) (ρ : Z × W → ℝ → ℝ) (m₁ : Z → (Z → ℝ) → ℝ)
    (extension : StrongDual ℝ (PopulationL2 P)) (γ γhat αhat : Z → ℝ) (domain : Set (Z → ℝ))
    (hDomain : Assumptions.IsDenseFunctionDomain P domain) (hTrue : γ ∈ domain) (hFit : γhat ∈ domain)
    (hExt : ∀ f ∈ domain, ∃ hf : MemLp f 2 (trainingMarginal P : Measure Z),
      extension (hf.toLp f) = ∫ z, m₁ z f ∂(Q : Measure Z))
    (hNonzero : Assumptions.ScoreDerivativeNonzero P μZ μW p hp ρ γ)
    (hScore : Integrable (fun o => ρ o (γ o.1)) (P : Measure (Z × W)) ∧ Definitions.ScoreMoment P (fun _ => γ) ρ)
    (hMeas : Measurable (fun o => ρ o (γhat o.1)) ∧ Measurable αhat ∧ Measurable (fun z => m₁ z γhat))
    (A Cm Cρ C1 C2 r2 : ℝ)
    (hU : Assumptions.UpperUniformBounds m₁ γhat αhat
      (fun z => -(Definitions.RieszRepresenter P extension : Z → ℝ) z/conditionalScoreDerivative μW p ρ γ z) A Cm)
    (hM : Assumptions.UpperScoreSecondMoment P ρ γhat Cρ)
    (hLip : Assumptions.UpperScoreMeanLipschitz P μW p ρ γ γhat C1)
    (hR : Assumptions.UpperScoreSecondOrderRemainder P μW p ρ γ domain C2 r2)
    (εγ εα : ℝ≥0) (hRadius : Assumptions.UpperErrorRadius εγ r2)
    (hAccuracy : Assumptions.UpperNuisanceAccuracy P γ
      (fun z => -(Definitions.RieszRepresenter P extension : Z → ℝ) z/conditionalScoreDerivative μW p ρ γ z) γhat αhat εγ εα) :
    |(∫ z, m₁ z γhat ∂(Q : Measure Z))+(∫ o, αhat o.1*ρ o (γhat o.1) ∂(P : Measure (Z × W)))-
      Definitions.CsTargetFunctional m₁ (fun _ => γ) P Q| ≤
        C1*(εγ : ℝ)*(εα : ℝ)+A*C2*(εγ : ℝ)^2 := by
  let nu := (Definitions.RieszRepresenter P extension : Z → ℝ)
  let a := conditionalScoreDerivative μW p ρ γ
  let d := fun z => γhat z-γ z
  obtain ⟨w,hw,hWB,hRel,hErr,hErrB⟩ := upper_fit_weight μZ μW P p hp ρ m₁ extension γ γhat αhat domain
    hDomain hTrue hFit hNonzero hScore.1 ⟨hMeas.1,hMeas.2.1⟩ A Cm Cρ C2 r2 hU hM hR εγ εα hRadius hAccuracy
  have hγ := hDomain.2.2.2.1 γ hTrue
  have hγhat := hDomain.2.2.2.1 γhat hFit
  have hFitLp : MemLp (fun o => ρ o (γhat o.1)) 2 (P : Measure (Z × W)) :=
    ⟨hMeas.1.aestronglyMeasurable,hM.2.trans_lt ENNReal.ofReal_lt_top⟩
  have hRad : l2Error (trainingMarginal P : Measure Z) γhat γ ≤ ENNReal.ofReal r2 :=
    hAccuracy.1.trans (by simpa using ENNReal.ofReal_le_ofReal hRadius)
  have hRem := hR.2.2 γhat hFit hγhat.2 hRad
  have hMean := fitted_score_condExp_bound μZ μW P p hp ρ γ γhat C1 hScore.1
    (hFitLp.integrable (by norm_num)) hScore.2 hLip
  have hNu : MemLp nu 2 (trainingMarginal P : Measure Z) := Lp.memLp _
  have hDLp : MemLp d 2 (trainingMarginal P : Measure Z) := hγhat.2.sub hγ.2
  have hGeneric := conditional_bias_bound μZ μW P p (fun o => ρ o (γhat o.1)) (fun o => ρ o (γ o.1)) hp
    a nu d αhat w A C1 hU.1 hLip.1 hMeas.2.1 hw (fun z => (hU.2.2 z).1) hWB
    (hFitLp.integrable (by norm_num)) hScore.1 hRem.1 hScore.2 (hRel.mono fun _ h => h.1) hMean
    hNu hDLp hErr εγ εα hAccuracy.1 hErrB
  have hLin := riesz_target_difference P Q m₁ extension domain γ γhat hTrue hFit hExt
  have hRewrite : (∫ z, m₁ z γhat ∂(Q : Measure Z))+(∫ o, αhat o.1*ρ o (γhat o.1) ∂(P : Measure (Z × W)))-
      Definitions.CsTargetFunctional m₁ (fun _ => γ) P Q =
      (∫ z, nu z*d z ∂(trainingMarginal P : Measure Z))+(∫ o, αhat o.1*ρ o (γhat o.1) ∂(P : Measure (Z × W))) := by
    change (∫ z, m₁ z γhat ∂(Q : Measure Z))+(∫ o, αhat o.1*ρ o (γhat o.1) ∂(P : Measure (Z × W)))-
      (∫ z, m₁ z γ ∂(Q : Measure Z)) = _
    rw [← hLin]
    ring
  rw [hRewrite]
  have hReal : (l2Error (trainingMarginal P : Measure Z) γhat γ).toReal ≤ (εγ : ℝ) := by
    simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top hAccuracy.1
  have hSquare : (l2Error (trainingMarginal P : Measure Z) γhat γ).toReal^2 ≤ (εγ : ℝ)^2 := by
    nlinarith [ENNReal.toReal_nonneg (a := l2Error (trainingMarginal P : Measure Z) γhat γ)]
  have hRB := hRem.2.trans (mul_le_mul_of_nonneg_left hSquare hR.1)
  exact hGeneric.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hRB hU.1)).trans_eq (by ring))
/-- For fixed fitted functions, assume [measurability of the fitted score, auxiliary fit and moment](hyp:hMeas), [uniform auxiliary and moment bounds](hyp:hU), [the fitted-score L2 bound](hyp:hM), and [a nonnegative population-bias bound](hyp:hB) satisfying [the displayed bias inequality](hyp:hBias). For [a positive sample count](hyp:hn) and [positive failure parameter delta](hyp:hδ), [the actual independent joint evaluation sample has absolute estimator error at most sqrt(2/delta)*(B+(Cm+A*Cρ)/sqrt(n)), with probability at least one minus delta](goal). The assertion holds for every positive delta. -/
lemma upper_probability_from_bias {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (γhat αhat α : Z → ℝ)
    (A Cm Cρ target B : ℝ)
    (hMeas : Measurable (fun o => ρ o (γhat o.1)) ∧ Measurable αhat ∧ Measurable (fun z => m₁ z γhat))
    (hU : Assumptions.UpperUniformBounds m₁ γhat αhat α A Cm)
    (hM : Assumptions.UpperScoreSecondMoment P ρ γhat Cρ) (hB : 0 ≤ B)
    (hBias : |(∫ z, m₁ z γhat ∂(Q : Measure Z))+(∫ o, αhat o.1*ρ o (γhat o.1) ∂(P : Measure (Z × W)))-target| ≤ B)
    (n : ℕ) (hn : 0 < n) (δ : ℝ) (hδ : 0 < δ) :
    let Cδ := Real.sqrt (2/δ)
    0 < Cδ ∧ (jointSampleLaw P Q n).real {sample |
      |Definitions.DmlEstimator n hn m₁ ρ γhat αhat sample.1 sample.2-target| ≤
        Cδ*(B+(Cm+A*Cρ)*(Real.sqrt n)⁻¹)} ≥ 1-δ := by
  let Cδ := Real.sqrt (2/δ)
  have : IsProbabilityMeasure (jointSampleLaw P Q n) := by dsimp only [jointSampleLaw]; infer_instance
  have hCδ : 0 < Cδ := by dsimp only [Cδ]; positivity
  refine ⟨hCδ,?_⟩
  by_cases hδLarge : 1 ≤ δ
  · exact (by linarith : 1-δ ≤ 0).trans measureReal_nonneg
  · have hδSmall : δ < 1 := lt_of_not_ge hδLarge
    have hCδ1 : 1 ≤ Cδ := by
      have hSq : Cδ^2 = 2/δ := Real.sq_sqrt (by positivity)
      have hDiv : 1 ≤ 2/δ := (le_div_iff₀ hδ).mpr (by linarith)
      nlinarith
    have hStat := GeneralUpperStochasticComponents.fitted_estimator_fluctuation P Q m₁ ρ γhat αhat α A Cm Cρ
      hMeas hU hM n hn δ hδ
    apply hStat.trans (measureReal_mono ?_)
    intro sample hs
    change |Definitions.DmlEstimator n hn m₁ ρ γhat αhat sample.1 sample.2-target| ≤ _
    have hTri := abs_sub_le (Definitions.DmlEstimator n hn m₁ ρ γhat αhat sample.1 sample.2)
      ((∫ z, m₁ z γhat ∂(Q : Measure Z))+(∫ o, αhat o.1*ρ o (γhat o.1) ∂(P : Measure (Z × W)))) target
    have hBB : B ≤ Cδ*B := by nlinarith
    exact hTri.trans ((add_le_add hs hBias).trans ((add_le_add le_rfl hBB).trans_eq (by dsimp only [Cδ]; ring)))
/-- For [a real function affine at every argument](hyp:hf), [the difference between any two values equals its unit-interval slope times the argument difference](goal). The slope is f at one minus f at zero, so no choice of affine coefficients remains in the identity. -/
lemma affine_difference (f : ℝ → ℝ) (hf : ∃ a b : ℝ, ∀ t : ℝ, f t = a*t+b) (x y : ℝ) :
    f x-f y = (f 1-f 0)*(x-y) := by
  obtain ⟨a,b,h⟩ := hf
  rw [h x,h y,h 1,h 0]
  ring
/-- Assume [the fibre density is integrable](hyp:hp), [the weighted true score is integrable](hyp:hTrue), [the weighted linearized remainder is integrable](hyp:hRem), and [the fibre mass is positive](hyp:hm). Let [the normalized mean score have derivative a at the true argument](hyp:hDeriv), and [each observation score be affine in its scalar argument](hyp:hAffine). Then [the density-weighted fibre integral of the remainder is zero](goal), with the derivative taken from the normalized conditional mean. -/
lemma affine_fiber_remainder_zero {W : Type*} [MeasurableSpace W] (μ : Measure W)
    (p : W → ℝ) (ρ : W → ℝ → ℝ) (γ g a : ℝ)
    (hp : Integrable p μ) (hTrue : Integrable (fun w => ρ w γ*p w) μ)
    (hRem : Integrable (fun w => (ρ w g-ρ w γ-a*(g-γ))*p w) μ)
    (hm : 0 < ∫ w, p w ∂μ)
    (hDeriv : HasDerivAt (fun s => (∫ w, ρ w (γ+s)*p w ∂μ)/(∫ w, p w ∂μ)) a 0)
    (hAffine : ∀ w, ∃ c b : ℝ, ∀ t : ℝ, ρ w t = c*t+b) :
    (∫ w, (ρ w g-ρ w γ-a*(g-γ))*p w ∂μ) = 0 := by
  let d := g-γ
  let k := fun w => ρ w 1-ρ w 0
  by_cases hd : d = 0
  · have hg : g = γ := sub_eq_zero.mp hd
    simp only [hg,sub_self,mul_zero,zero_mul,integral_zero]
  · have hDiff (w : W) : ρ w g-ρ w γ = k w*d := affine_difference _ (hAffine w) g γ
    have hkInt : Integrable (fun w => k w*p w) μ := by
      apply ((hRem.div_const d).add (hp.const_mul a)).congr
      apply Filter.Eventually.of_forall
      intro w
      change ((ρ w g-ρ w γ-a*d)*p w)/d+a*p w = k w*p w
      rw [hDiff w]
      field_simp
      ring
    have hShift (w : W) (s : ℝ) : ρ w (γ+s) = ρ w γ+s*k w := by
      have h := affine_difference _ (hAffine w) (γ+s) γ
      dsimp only [k]
      nlinarith
    have hIntegral (s : ℝ) : (∫ w, ρ w (γ+s)*p w ∂μ) =
        (∫ w, ρ w γ*p w ∂μ)+s*(∫ w, k w*p w ∂μ) := by
      calc
        _ = ∫ w, ρ w γ*p w+s*(k w*p w) ∂μ := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall (fun w => by change ρ w (γ+s)*p w = ρ w γ*p w+s*(k w*p w); rw [hShift w s]; ring)
        _ = _ := by rw [integral_add hTrue (hkInt.const_mul s),integral_const_mul]
    have hFn : (fun s => (∫ w, ρ w (γ+s)*p w ∂μ)/(∫ w, p w ∂μ)) =
        (fun s => ((∫ w, ρ w γ*p w ∂μ)+s*(∫ w, k w*p w ∂μ))/(∫ w, p w ∂μ)) := by
      funext s
      rw [hIntegral s]
    have hD : HasDerivAt
        (fun s => ((∫ w, ρ w γ*p w ∂μ)+s*(∫ w, k w*p w ∂μ))/(∫ w, p w ∂μ))
        ((∫ w, k w*p w ∂μ)/(∫ w, p w ∂μ)) 0 := by
      simpa only [Function.id_def,one_mul] using
        ((((hasDerivAt_id (0 : ℝ)).mul_const (∫ w, k w*p w ∂μ)).const_add (∫ w, ρ w γ*p w ∂μ)).div_const (∫ w, p w ∂μ))
    rw [hFn] at hDeriv
    have hA := hDeriv.unique hD
    have hRemFn : (fun w => (ρ w g-ρ w γ-a*(g-γ))*p w) =
        (fun w => d*(k w*p w-a*p w)) := by
      funext w
      rw [hDiff w]
      dsimp only [d]
      ring
    rw [hRemFn,integral_const_mul,integral_sub hkInt (hp.const_mul a),integral_const_mul,hA]
    field_simp [hm.ne']
    ring
/-- Given [a represented joint density](hyp:hp), [an integrable true observation score](hyp:hTrue), [the nonzero conditional-mean derivative certificate](hyp:hNonzero), and [an observationwise affine score](hyp:hAffine), [the chosen conditional expectation of the displayed linearized remainder is zero almost everywhere under the joint law](goal). This identity uses Lean conditional-expectation values, including their zero convention if that remainder is not integrable. -/
lemma affine_conditional_remainder_zero {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (p : Z × W → ℝ) (hp : RepresentsDensity (μZ.prod μW) P p)
    (ρ : Z × W → ℝ → ℝ) (γ g : Z → ℝ)
    (hTrue : Integrable (fun o => ρ o (γ o.1)) (P : Measure (Z × W)))
    (hNonzero : Assumptions.ScoreDerivativeNonzero P μZ μW p hp ρ γ)
    (hAffine : Assumptions.UpperAffineSubcase ρ) :
    ((P : Measure (Z × W))[fun o => ρ o (g o.1)-ρ o (γ o.1)-
      conditionalScoreDerivative μW p ρ γ o.1*(g o.1-γ o.1) |
        MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)]) =ᵐ[(P : Measure (Z × W))] 0 := by
  let R := fun o : Z × W => ρ o (g o.1)-ρ o (γ o.1)-conditionalScoreDerivative μW p ρ γ o.1*(g o.1-γ o.1)
  by_cases hInt : Integrable R (P : Measure (Z × W))
  · have hpI := DensityPresentationComponents.represented_density_integrable (μZ.prod μW) P p hp
    have hTrueI := (represented_integrable_iff (μZ.prod μW) P p _ hp).mp hTrue
    have hRI := (represented_integrable_iff (μZ.prod μW) P p R hp).mp hInt
    have hMarg := marginal_represents μZ μW P p hp
    have hAC : (trainingMarginal P : Measure Z) ≪ μZ := by
      rw [← hMarg.2.2]
      exact withDensity_absolutelyContinuous _ _
    have hRows : ∀ᵐ z ∂μZ, Integrable (fun w => p (z,w)) μW ∧
        Integrable (fun w => ρ (z,w) (γ z)*p (z,w)) μW ∧ Integrable (fun w => R (z,w)*p (z,w)) μW := by
      filter_upwards [hpI.prod_right_ae,hTrueI.prod_right_ae,hRI.prod_right_ae] with z hz ht hr
      exact ⟨hz,ht,hr⟩
    have hNumerator : ∀ᵐ z ∂(trainingMarginal P : Measure Z), (∫ w, R (z,w)*p (z,w) ∂μW) = 0 := by
      filter_upwards [hRows.filter_mono hAC.ae_le,marginal_density_positive μZ μW P p hp,hNonzero] with z hz hm hn
      exact affine_fiber_remainder_zero μW (fun w => p (z,w)) (fun w t => ρ (z,w) t)
        (γ z) (g z) (conditionalScoreDerivative μW p ρ γ z) hz.1 hz.2.1 hz.2.2 hm hn.1 (fun w => hAffine (z,w))
    have hPull : ∀ᵐ o ∂(P : Measure (Z × W)), (∫ w, R (o.1,w)*p (o.1,w) ∂μW) = 0 :=
      ae_of_ae_map measurable_fst.aemeasurable hNumerator
    have hCE := density_condExp_ratio μZ μW P p R hp hInt
    filter_upwards [hPull,hCE] with o ho hc
    rw [ho,zero_div] at hc
    exact hc
  · rw [condExp_of_not_integrable hInt]

end Papers.GeneralFunctional.GeneralUpperBiasComponents
