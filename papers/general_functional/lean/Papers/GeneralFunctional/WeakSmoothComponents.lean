module
public import Papers.GeneralFunctional.Helpers.EQDModel
public import Papers.GeneralFunctional.WeakIntervalComponents
public import Papers.GeneralFunctional.WeakDensityVersionComponents
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.MeanValue
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.WeakSmoothComponents
/-- With [absolute integrability on the specified set of `f (Icc 0 1) volume`](hyp:hf); [membership of `t` in `Ioo 0 1`](hyp:ht); [`f` having derivative `d` at `t`](hyp:hd), [The exact identity `weakIntervalDerivative f t = d` holds](goal). -/
lemma operator_at_interior {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume)
    {t d : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hd : HasDerivAt f d t) :
    weakIntervalDerivative f t = d := by
  let g : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator f
  have hgi : Integrable g volume := (integrable_indicator_iff measurableSet_Icc).mpr hf
  have heq : g =ᶠ[𝓝 t] f := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact Set.indicator_of_mem (Set.Ioo_subset_Icc_self hu) _
  have hDg : HasDerivAt g d t := hd.congr_of_eventuallyEq heq
  have hlim : Tendsto (fun n => weakIntervalDerivativeApprox f n t) atTop (𝓝 d) :=
    WeakIntervalComponents.symmetric_average_tendsto g hgi t d hDg
  have he : Tendsto (fun n => (weakIntervalDerivativeApprox f n t : EReal)) atTop (𝓝 (d : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp hlim
  unfold weakIntervalDerivative
  rw [he.liminf_eq]
  exact EReal.toReal_coe d

/-- Assume [the quantified measurability requirements `∀ (v : ℝ), Measurable (F v)`](hyp:hm); [existence of the indicated parameter derivative almost everywhere (`∀ᵐ (y : E) ∂μ, HasDerivAt (fun v => F v y) (D y) t`)](hyp:hd). Then [The parameter-dependent derivative is almost-everywhere strongly measurable](goal).

In notation: `AEStronglyMeasurable D μ`. -/
lemma derivative_parameter_aemeasurable {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (F : ℝ → E → ℝ) (D : E → ℝ) (t : ℝ)
    (hm : ∀ v, Measurable (F v))
    (hd : ∀ᵐ y ∂μ, HasDerivAt (fun v => F v y) (D y) t) :
    AEStronglyMeasurable D μ := by
  let r : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ)⁻¹
  have hr : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hne : ∀ n, r n ≠ 0 := by intro n; dsimp only [r]; positivity
  have hr' : Tendsto r atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr, Filter.Eventually.of_forall hne⟩
  have hM : AEMeasurable D μ := by
    apply aemeasurable_of_tendsto_metrizable_ae' (f := fun n y => (r n)⁻¹ * (F (t + r n) y - F t y))
    · intro n
      exact (measurable_const.mul ((hm _).sub (hm _))).aemeasurable
    · filter_upwards [hd] with y hy
      simpa only [Function.comp_def, smul_eq_mul] using hy.tendsto_slope_zero.comp hr'
  exact hM.aestronglyMeasurable
/-- Assume [measurability (`Measurable p`)](hyp:hp); [the EQD smooth-density domain with its lower, upper, and derivative budgets (`EqdSmoothDomain l u CX CY₁ CY₂ p`)](hyp:hs); [membership `t ∈ Set.Ioo 0 1`](hyp:ht). Then [The smooth outcome-integrated marginal is differentiable at the indicated interior dose](goal).

In notation: `DifferentiableAt ℝ (fun v => eqdMarginal p (x, v)) t`. -/
lemma smooth_marginal_differentiable {X : Type*} [MeasurableSpace X]
    (p : (X × ℝ) × ℝ → ℝ) (hp : Measurable p) (l u CX CY₁ CY₂ : ℝ)
    (hs : EqdSmoothDomain l u CX CY₁ CY₂ p) (x : X) (t : ℝ)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (fun v => eqdMarginal p (x,v)) t := by
  have : IsFiniteMeasure intervalReference := by dsimp only [intervalReference]; infer_instance
  let F : ℝ → ℝ → ℝ := fun v y => p ((x,v),y)
  let D : ℝ → ℝ := fun y => derivWithin (fun v => p ((x,v),y)) (Set.Icc 0 1) t
  have hFm (v : ℝ) : Measurable (F v) :=
    hp.comp ((measurable_const.prodMk measurable_const).prodMk measurable_id)
  have hD (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt (fun v => F v y) (D y) t := by
    have hdiff := ((hs x).1 y hy).differentiableOn (by norm_num)
    exact (hdiff t (Set.Ioo_subset_Icc_self ht)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have hDa : ∀ᵐ y ∂intervalReference, HasDerivAt (fun v => F v y) (D y) t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact hD y hy
  have hDm := derivative_parameter_aemeasurable intervalReference F D t hFm hDa
  have hFi : Integrable (F t) intervalReference :=
    ((hs x).2.1 t (Set.Ioo_subset_Icc_self ht)).continuousOn.integrableOn_Icc
  have hLip (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
      LipschitzOnWith (Real.nnabs (2 * CX)) (fun v => F v y) (Set.Icc 0 1) := by
    apply (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnnorm_derivWithin_le
      (((hs x).1 y hy).differentiableOn (by norm_num))
    intro v hv
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, Real.coe_nnabs]
    exact ((hs x).2.2 v hv y hy).2.2.1.trans (le_abs_self _)
  have hInt := hasDerivAt_integral_of_dominated_loc_of_lip
    (μ := intervalReference) (F := F) (F' := D) (bound := fun _ => 2 * CX)
    (s := Set.Ioo (0 : ℝ) 1) (Ioo_mem_nhds ht.1 ht.2)
    (Filter.Eventually.of_forall (fun v => (hFm v).aestronglyMeasurable)) hFi hDm
    (show ∀ᵐ y ∂intervalReference, LipschitzOnWith (Real.nnabs (2 * CX)) (fun v => F v y) (Set.Ioo 0 1) from by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      exact (hLip y hy).mono Set.Ioo_subset_Icc_self)
    (integrable_const (2 * CX)) hDa
  have heq : (fun v => eqdMarginal p (x,v)) = (fun v => ∫ y, F v y ∂intervalReference) := by
    funext v
    unfold eqdMarginal intervalReference
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
  rw [heq]
  exact hInt.2.differentiableAt
/-- Assume [`p` is measurable](hyp:hp); [`p` has C1 treatment and C2 outcome sections with density bounds `l/2` and `2*u` and twice the derivative budgets `CX, CY₁, CY₂`](hyp:hs). Then [The smooth density marginal is continuous on the closed treatment interval](goal). -/
lemma smooth_marginal_continuous {X : Type*} [MeasurableSpace X]
    (p : (X × ℝ) × ℝ → ℝ) (hp : Measurable p) (l u CX CY₁ CY₂ : ℝ)
    (hs : EqdSmoothDomain l u CX CY₁ CY₂ p) (x : X) :
    ContinuousOn (fun v => eqdMarginal p (x,v)) (Set.Icc (0 : ℝ) 1) := by
  have : IsFiniteMeasure intervalReference := by dsimp only [intervalReference]; infer_instance
  let F : ℝ → ℝ → ℝ := fun v y => p ((x,v),y)
  have hc : ContinuousOn (fun v => ∫ y, F v y ∂intervalReference) (Set.Icc (0 : ℝ) 1) := by
    apply continuousOn_of_dominated (bound := fun _ => |l / 2| + |2 * u|)
    · intro v _hv
      exact (hp.comp ((measurable_const.prodMk measurable_const).prodMk measurable_id)).aestronglyMeasurable
    · intro v hv
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      have hb := (hs x).2.2 v hv y hy
      change ‖p ((x,v),y)‖ ≤ |l / 2| + |2 * u|
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [neg_abs_le (l / 2), le_abs_self (2 * u), abs_nonneg (l / 2), abs_nonneg (2 * u)]
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      exact ((hs x).1 y hy).continuousOn
  have heq : (fun v => eqdMarginal p (x,v)) = (fun v => ∫ y, F v y ∂intervalReference) := by
    funext v
    unfold eqdMarginal intervalReference
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
  rw [heq]
  exact hc

/-- Assume [measurability of `p`](hyp:hp), and [C1 treatment sections, C2 outcome sections, the density box [l/2,2u], and the doubled treatment and first two outcome derivative budgets at every physical point (`EqdSmoothDomain l u CX CY₁ CY₂ p`)](hyp:hs), and [the specified smoothness and uniform value and treatment-derivative bounds for the EQD weight (`Assumptions.EqdWeightSmoothBounded w W CW`)](hyp:hw). Then [The weighted outcome marginal is integrable on the treatment interval and differentiable at every interior treatment point](goal).

The conclusion in notation is `IntegrableOn (fun t => w (x, t) * eqdMarginal p (x, t)) (Set.Icc 0 1) volume ∧ ∀ t ∈ Set.Ioo 0 1, DifferentiableAt ℝ (fun v => w (x, v) * eqdMarginal p (x, v)) t`. -/
lemma smooth_weighted_marginal {X : Type*} [MeasurableSpace X]
    (p : (X × ℝ) × ℝ → ℝ) (hp : Measurable p) (l u CX CY₁ CY₂ : ℝ)
    (hs : EqdSmoothDomain l u CX CY₁ CY₂ p) (w : X × ℝ → ℝ) (W CW : ℝ)
    (hw : Assumptions.EqdWeightSmoothBounded w W CW) (x : X) :
    IntegrableOn (fun t => w (x,t) * eqdMarginal p (x,t)) (Set.Icc (0 : ℝ) 1) volume ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (fun v => w (x,v) * eqdMarginal p (x,v)) t := by
  refine ⟨(((hw.2.2 x).1.continuousOn).mul (smooth_marginal_continuous p hp l u CX CY₁ CY₂ hs x)).integrableOn_Icc, ?_⟩
  intro t ht
  have hwd := ((hw.2.2 x).1.differentiableOn (by norm_num)) t (Set.Ioo_subset_Icc_self ht)
  have hwat := hwd.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  exact hwat.differentiableAt.mul (smooth_marginal_differentiable p hp l u CX CY₁ CY₂ hs x t ht)

/-- Assume [continuous differentiability to the indicated order on the indicated set (`ContDiffOn ℝ 1 f (Set.Icc 0 1)`)](hyp:hf). Then [A continuously differentiable interval function has its within-interval classical derivative as its weak interval derivative](goal).

In notation: `HasWeakIntervalDerivative f (derivWithin f (Set.Icc 0 1))`. -/
lemma c1_has_weak {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.Icc (0 : ℝ) 1)) :
    HasWeakIntervalDerivative f (derivWithin f (Set.Icc 0 1)) := by
  have hd := (contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mp hf
  have hAC : AbsolutelyContinuousOnInterval f 0 1 := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hf
  have heq : deriv f =ᵐ[intervalReference] derivWithin f (Set.Icc 0 1) := by
    change deriv f =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] derivWithin f (Set.Icc 0 1)
    rw [← restrict_Ioo_eq_restrict_Icc]
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    exact Filter.Eventually.of_forall fun t ht =>
      ((hd.1 t (Set.Ioo_subset_Icc_self ht)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv
  refine ⟨hf.continuousOn.integrableOn_Icc, hd.2.integrableOn_Icc, ?_⟩
  intro φ hφ _hc hs
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hφAC : AbsolutelyContinuousOnInterval φ 0 1 := hφ1.contDiffOn.absolutelyContinuousOnInterval
  have hφ0 : φ 0 = 0 := by
    apply Function.notMem_support.mp
    intro hmem
    exact (lt_irrefl (0 : ℝ)) (hs hmem).1
  have hφend : φ 1 = 0 := by
    apply Function.notMem_support.mp
    intro hmem
    exact (lt_irrefl (1 : ℝ)) (hs hmem).2
  have hi := ApplicationDensityComponents.interval_integral_eq_of_interval_ae
    (heq.fun_mul (Filter.EventuallyEq.rfl : φ =ᵐ[intervalReference] φ)) 1 (by norm_num)
  simpa only [hφ0, hφend, mul_zero, sub_zero, zero_sub, hi] using
    hAC.integral_mul_deriv_eq_deriv_mul hφAC

/-- With [continuous differentiability of `f` on `(Icc 0 1)`](hyp:hf), [The conclusion gives almost-everywhere equality of `derivWithin f (Icc 0 1)` and `weakIntervalDerivative f` under `intervalReference`](goal). -/
lemma c1_operator_ae {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.Icc (0 : ℝ) 1)) :
    derivWithin f (Set.Icc 0 1) =ᵐ[intervalReference] weakIntervalDerivative f := by
  change derivWithin f (Set.Icc 0 1) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] weakIntervalDerivative f
  rw [← restrict_Ioo_eq_restrict_Icc]
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  exact Filter.Eventually.of_forall fun t ht => by
    have hd := ((hf.differentiableOn (by norm_num)) t (Set.Ioo_subset_Icc_self ht)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
    exact (WeakSmoothComponents.operator_at_interior hf.continuousOn.integrableOn_Icc ht hd).symm

/-- Assume [the order of continuous differentiability specified by `ContDiffOn ℝ 1 f (Set.Icc (0 : ℝ) 1)`](hyp:hf). Then [The selected weak derivative is a weak derivative of the specified C1 function](goal).

The conclusion in notation is `HasWeakIntervalDerivative f (weakIntervalDerivative f)`. -/
lemma c1_operator {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.Icc (0 : ℝ) 1)) :
    HasWeakIntervalDerivative f (weakIntervalDerivative f) :=
  WeakDensityVersionComponents.weak_congr (c1_has_weak hf) Filter.EventuallyEq.rfl (c1_operator_ae hf)

/-- Assume [`f` is C`2` on `(Set.Icc (0 : ℝ) 1)` over `ℝ`](hyp:hf). Then [The second iterated weak derivative differentiates the first weak derivative, and agrees with the second classical within derivative at every interior point](goal). -/
lemma c2_operator {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc (0 : ℝ) 1)) :
    HasWeakIntervalDerivative (weakIntervalDerivative f) (weakIntervalDerivative (weakIntervalDerivative f)) ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, weakIntervalDerivative (weakIntervalDerivative f) t =
        derivWithin (derivWithin f (Set.Icc 0 1)) (Set.Icc 0 1) t := by
  have h1 : ContDiffOn ℝ 1 f (Set.Icc (0 : ℝ) 1) := hf.of_le (by norm_num)
  have hdf : ContDiffOn ℝ 1 (derivWithin f (Set.Icc 0 1)) (Set.Icc (0 : ℝ) 1) :=
    hf.derivWithin uniqueDiffOn_Icc_zero_one (by norm_num)
  have hweak := c1_has_weak hdf
  have heq := c1_operator_ae h1
  have hInt : IntegrableOn (weakIntervalDerivative f) (Set.Icc (0 : ℝ) 1) volume := hweak.1.congr heq
  have hpoint (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      weakIntervalDerivative (weakIntervalDerivative f) t =
        derivWithin (derivWithin f (Set.Icc 0 1)) (Set.Icc 0 1) t := by
    have hd := ((hdf.differentiableOn (by norm_num)) t (Set.Ioo_subset_Icc_self ht)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
    have hlocal : weakIntervalDerivative f =ᶠ[𝓝 t] derivWithin f (Set.Icc 0 1) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      have hdu := ((h1.differentiableOn (by norm_num)) u (Set.Ioo_subset_Icc_self hu)).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds hu.1 hu.2)
      exact WeakSmoothComponents.operator_at_interior h1.continuousOn.integrableOn_Icc hu hdu
    exact WeakSmoothComponents.operator_at_interior hInt ht (hd.congr_of_eventuallyEq hlocal)
  refine ⟨?_, hpoint⟩
  apply WeakDensityVersionComponents.weak_congr hweak heq
  change _ =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] _
  rw [← restrict_Ioo_eq_restrict_Icc]
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  exact Filter.Eventually.of_forall fun t ht => (hpoint t ht).symm

/-- Assume [measurability of `f`](hyp:hf). Then [The selected weak dose derivative is jointly measurable](goal).

The conclusion in notation is `Measurable fun z => weakIntervalDerivative (fun t => f (z.1, t)) z.2`. -/
lemma measurable_operator {E : Type*} [MeasurableSpace E] {f : E × ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun z : E × ℝ => weakIntervalDerivative (fun t => f (z.1,t)) z.2) := by
  have hi : Measurable (fun z : E × Set.Icc (0 : ℝ) 1 => f (z.1,z.2)) :=
    hf.comp (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))
  unfold weakIntervalDerivative
  exact (Measurable.liminf (fun n => (WeakIntervalComponents.measurable_approx hi n).coe_real_ereal)).ereal_toReal
end Papers.GeneralFunctional.WeakSmoothComponents
