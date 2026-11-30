module
public import Papers.GeneralFunctional.ApplicationDensityComponents
public import Papers.GeneralFunctional.WeakIntervalComponents
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.WeakDensityVersionComponents
/-- Assume [the weak interval derivative identity (`HasWeakIntervalDerivative f df`)](hyp:hf); [almost-everywhere equality `f =ᵐ[intervalReference] g`](hyp:hfg); [almost-everywhere equality `df =ᵐ[intervalReference] dg`](hyp:hdd). Then [Almost-everywhere changes to a function and its weak derivative preserve the weak interval derivative identity](goal).

In notation: `HasWeakIntervalDerivative g dg`. -/
lemma weak_congr {f g df dg : ℝ → ℝ} (hf : HasWeakIntervalDerivative f df)
    (hfg : f =ᵐ[intervalReference] g) (hdd : df =ᵐ[intervalReference] dg) :
    HasWeakIntervalDerivative g dg := by
  refine ⟨hf.1.congr hfg, hf.2.1.congr hdd, ?_⟩
  intro φ hφ hc hs
  have h1 := ApplicationDensityComponents.interval_integral_eq_of_interval_ae
    (hfg.fun_mul (Filter.EventuallyEq.rfl : deriv φ =ᵐ[intervalReference] deriv φ)) 1 (by norm_num)
  have h2 := ApplicationDensityComponents.interval_integral_eq_of_interval_ae
    (hdd.fun_mul (Filter.EventuallyEq.rfl : φ =ᵐ[intervalReference] φ)) 1 (by norm_num)
  rw [← h1, ← h2]
  exact hf.2.2 φ hφ hc hs

/-- Assume [the interval weak-derivative relation between the function and its derivative (`HasWeakIntervalDerivative f df`)](hyp:hf), and [the interval weak-derivative relation between the function and its derivative (`HasWeakIntervalDerivative g dg`)](hyp:hg). Then [Subtracting two weakly differentiable functions subtracts their weak derivatives](goal).

The conclusion in notation is `HasWeakIntervalDerivative (fun x => f x - g x) fun x => df x - dg x`. -/
lemma weak_sub {f g df dg : ℝ → ℝ} (hf : HasWeakIntervalDerivative f df)
    (hg : HasWeakIntervalDerivative g dg) :
    HasWeakIntervalDerivative (fun x => f x - g x) (fun x => df x - dg x) := by
  refine ⟨hf.1.sub hg.1, hf.2.1.sub hg.2.1, ?_⟩
  intro φ hφ hc hs
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hi {f : ℝ → ℝ} (h : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) :
      IntervalIntegrable f volume (0 : ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr h
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub ((hi hf.1).mul_continuousOn (hφ1.continuous_deriv (by norm_num)).continuousOn)
    ((hi hg.1).mul_continuousOn (hφ1.continuous_deriv (by norm_num)).continuousOn),
    intervalIntegral.integral_sub ((hi hf.2.1).mul_continuousOn hφ.continuous.continuousOn)
    ((hi hg.2.1).mul_continuousOn hφ.continuous.continuousOn), hf.2.2 φ hφ hc hs, hg.2.2 φ hφ hc hs]
  ring

/-- Assume [`df` is a weak interval derivative of `f`](hyp:hf). Then [A function with the stated weak derivative agrees almost everywhere with its anchored primitive, whose constant matches the mean of the function](goal). -/
lemma normalized_primitive {f df : ℝ → ℝ} (hf : HasWeakIntervalDerivative f df) :
    f =ᵐ[intervalReference] (fun y =>
      (∫ t in (0 : ℝ)..1, f t) - (∫ t in (0 : ℝ)..1, ∫ v in (0 : ℝ)..t, df v) +
        ∫ v in (0 : ℝ)..y, df v) := by
  let F : ℝ → ℝ := fun y => ∫ v in (0 : ℝ)..y, df v
  have hF := WeakIntervalComponents.primitive_has_weak_derivative hf.2.1
  have hzero := weak_sub hf hF
  have hz : HasWeakIntervalDerivative (fun y => f y - F y) (fun _ => 0) := by
    simpa only [sub_self] using hzero
  obtain ⟨a, ha⟩ := WeakIntervalComponents.weak_zero_is_constant hz
  have heq : f =ᵐ[intervalReference] (fun y => a + F y) := by
    filter_upwards [ha] with y hy
    change f y - F y = a at hy
    linarith
  have hi := ApplicationDensityComponents.interval_integral_eq_of_interval_ae heq 1 (by norm_num)
  have hFi : IntervalIntegrable F volume (0 : ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hF.1
  rw [intervalIntegral.integral_add intervalIntegrable_const hFi, intervalIntegral.integral_const] at hi
  simp only [sub_zero, one_smul] at hi
  filter_upwards [heq] with y hy
  change f y = a + F y at hy
  change f y = (∫ t in (0 : ℝ)..1, f t) - (∫ t in (0 : ℝ)..1, F t) + F y
  linarith
/-- With [nonnegativity of `B`](hyp:hB), [The bound `|max (-B) (min B v)| ≤ B` holds](goal). -/
lemma clip_bound (B v : ℝ) (hB : 0 ≤ B) :
    |max (-B) (min B v)| ≤ B := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Assume [`|v|` is at most `B`](hyp:hv). Then [Clipping a number already between `-B` and `B` returns that number](goal). -/
lemma clip_eq (B v : ℝ) (hv : |v| ≤ B) : max (-B) (min B v) = v := by
  rw [min_eq_right (abs_le.mp hv).2, max_eq_right (abs_le.mp hv).1]

/-- Assume [measurability (`Measurable d`)](hyp:hd); [nonnegativity of `B`](hyp:hB). Then [The primitive of the clipped derivative is continuous on the closed dose interval](goal).

In notation: `ContinuousOn (fun y => ∫ (t : ℝ) in 0..y, max (-B) (min B (d (z, t)))) (Set.Icc 0 1)`. -/
lemma clipped_primitive_continuous {E : Type*} [MeasurableSpace E]
    (d : E × ℝ → ℝ) (hd : Measurable d) (B : ℝ) (hB : 0 ≤ B) (z : E) :
    ContinuousOn (fun y => ∫ t in (0 : ℝ)..y, max (-B) (min B (d (z, t)))) (Set.Icc 0 1) := by
  have hm : Measurable (fun t => max (-B) (min B (d (z, t)))) :=
    measurable_const.max (measurable_const.min (hd.comp (measurable_const.prodMk measurable_id)))
  have hi : IntegrableOn (fun t => max (-B) (min B (d (z, t)))) (Set.Icc (0 : ℝ) 1) volume :=
    Measure.integrableOn_of_bounded (by simp) hm.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun t => by simpa only [Real.norm_eq_abs] using clip_bound B (d (z,t)) hB))
  have hint : IntervalIntegrable (fun t => max (-B) (min B (d (z, t)))) volume (0 : ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hi
  simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
    (hint.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)).continuousOn

/-- Assume [measurability of `d`](hyp:hd). Then [The primitive of the clipped measurable derivative, integrated from zero to max(0,t), is jointly measurable](goal).

The conclusion in notation is `Measurable fun z => ∫ (t : ℝ) in 0..max 0 z.2, max (-B) (min B (d (z.1, t)))`. -/
lemma clipped_primitive_measurable {E : Type*} [MeasurableSpace E]
    (d : E × ℝ → ℝ) (hd : Measurable d) (B : ℝ) :
    Measurable (fun z : E × ℝ => ∫ t in (0 : ℝ)..max 0 z.2, max (-B) (min B (d (z.1, t)))) := by
  refine WeakIntervalComponents.measurable_interval_integral
    (fun z : (E × ℝ) × ℝ => max (-B) (min B (d (z.1.1, z.2)))) ?_
    (fun _ => 0) (fun z => max 0 z.2) ?_ ?_ ?_
  · exact measurable_const.max (measurable_const.min (hd.comp (measurable_fst.fst.prodMk measurable_snd)))
  · exact measurable_const
  · exact measurable_const.max measurable_snd
  · exact fun z => le_max_left _ _
/-- With [measurability of `p`](hyp:hp); [measurability of `d`](hyp:hd); [nonnegativity of `B`](hyp:hB); [for almost every `z` under `μ`, `fun y => d (z, y)` being a genuine weak derivative of `(fun y => p (z, y))` on the unit interval](hyp:hw); [for almost every `o` under `μ.prod intervalReference`, the bound `|d o| ≤ B`](hyp:hb), [The conclusion gives existence of `p'` such that measurability of `p'` and for every `(z : E)`, continuity of `(fun y => p' (z, y))` on `(Icc 0 1)` and almost-everywhere equality of `p'` and `p` under `μ.prod intervalReference`](goal). -/
lemma measurable_continuous_version {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (p d : E × ℝ → ℝ) (hp : Measurable p) (hd : Measurable d)
    (B : ℝ) (hB : 0 ≤ B)
    (hw : ∀ᵐ z ∂μ, HasWeakIntervalDerivative (fun y => p (z, y)) (fun y => d (z, y)))
    (hb : ∀ᵐ o ∂μ.prod intervalReference, |d o| ≤ B) :
    ∃ p' : E × ℝ → ℝ, Measurable p' ∧
      (∀ z, ContinuousOn (fun y => p' (z,y)) (Set.Icc 0 1)) ∧ p' =ᵐ[μ.prod intervalReference] p := by
  have : SigmaFinite intervalReference := by dsimp only [intervalReference]; infer_instance
  let D : E × ℝ → ℝ := fun o => max (-B) (min B (d o))
  let F : E × ℝ → ℝ := fun z => ∫ t in (0 : ℝ)..max 0 z.2, D (z.1, t)
  have hF : Measurable F := clipped_primitive_measurable d hd B
  let m : E → ℝ := fun z => (∫ t in (0 : ℝ)..1, p (z,t)) - ∫ t in (0 : ℝ)..1, F (z,t)
  have hm : Measurable m :=
    (WeakIntervalComponents.measurable_interval_integral p hp (fun _ => 0) (fun _ => 1)
      measurable_const measurable_const (fun _ => by norm_num)).sub
    (WeakIntervalComponents.measurable_interval_integral F hF (fun _ => 0) (fun _ => 1)
      measurable_const measurable_const (fun _ => by norm_num))
  let p' : E × ℝ → ℝ := fun z => m z.1 + F z
  have hp' : Measurable p' := (hm.comp measurable_fst).add hF
  refine ⟨p', hp', ?_, ?_⟩
  · intro z
    have hc := clipped_primitive_continuous d hd B hB z
    apply ((continuousOn_const : ContinuousOn (fun _ : ℝ => m z) (Set.Icc (0 : ℝ) 1)).add hc).congr
    intro y hy
    simp only [p', F, D, max_eq_right hy.1, Pi.add_apply]
  · apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hp' hp)).mpr
    filter_upwards [hw, Measure.ae_ae_of_ae_prod hb] with z hz hbound
    have hD : (fun y => d (z,y)) =ᵐ[intervalReference] (fun y => D (z,y)) := by
      filter_upwards [hbound] with y hy
      exact (clip_eq B (d (z,y)) hy).symm
    have hnorm := normalized_primitive (weak_congr hz Filter.EventuallyEq.rfl hD)
    have hmean : (∫ t in (0 : ℝ)..1, F (z,t)) = ∫ t in (0 : ℝ)..1, ∫ v in (0 : ℝ)..t, D (z,v) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht0 : 0 ≤ t := (Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ ht).1
      exact congrArg (fun y => ∫ v in (0 : ℝ)..y, D (z,v)) (max_eq_right ht0)
    have hmem : ∀ᵐ y ∂intervalReference, y ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
    filter_upwards [hnorm, hmem] with y hy hiy
    dsimp only [p', m, F]
    rw [show max 0 y = y from max_eq_right hiy.1]
    change (∫ t in (0 : ℝ)..1, p (z,t)) - (∫ t in (0 : ℝ)..1, F (z,t)) +
      (∫ v in (0 : ℝ)..y, D (z,v)) = p (z,y)
    rw [hmean]
    exact hy.symm
end Papers.GeneralFunctional.WeakDensityVersionComponents
