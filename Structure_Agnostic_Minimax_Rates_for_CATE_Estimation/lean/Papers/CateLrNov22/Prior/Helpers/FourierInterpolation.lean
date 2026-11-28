module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Hölder interpolation for the nonnegative Fourier energy densities. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal

/-- If [f is integrable](hyp:hf), [g is integrable](hyp:hg), [f is nonnegative
everywhere](hyp:hf0), [g is nonnegative everywhere](hyp:hg0), [t is nonnegative](hyp:ht),
and [t is at most one](hyp:ht1), then [the integral of f to the power 1−t times g
to the power t is at most the integral of f to the power 1−t times the integral
of g to the power t](goal). -/
lemma integral_geometric_mean_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (∫ x, (f x) ^ (1 - t) * (g x) ^ t ∂μ) ≤
      (∫ x, f x ∂μ) ^ (1 - t) * (∫ x, g x ∂μ) ^ t := by
  have hp : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hm : AEStronglyMeasurable (fun x => (f x) ^ (1 - t) * (g x) ^ t) μ := by
    fun_prop
  have h0 : ∀ x, 0 ≤ (f x) ^ (1 - t) * (g x) ^ t :=
    fun x => mul_nonneg (Real.rpow_nonneg (hf0 x) _) (Real.rpow_nonneg (hg0 x) _)
  have h := ENNReal.lintegral_mul_norm_pow_le
    hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    hg.aestronglyMeasurable.aemeasurable.ennreal_ofReal hp ht (by ring)
  have heq (x : X) :
      ENNReal.ofReal ((f x) ^ (1 - t) * (g x) ^ t) =
        (ENNReal.ofReal (f x)) ^ (1 - t) * (ENNReal.ofReal (g x)) ^ t := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hf0 x) _),
      ENNReal.ofReal_rpow_of_nonneg (hf0 x) hp,
      ENNReal.ofReal_rpow_of_nonneg (hg0 x) ht]
  simp_rw [← heq] at h
  rw [← ofReal_integral_eq_lintegral_ofReal hf (Filter.Eventually.of_forall hf0),
    ← ofReal_integral_eq_lintegral_ofReal hg (Filter.Eventually.of_forall hg0)] at h
  have hr := ENNReal.toReal_mono (by finiteness) h
  rw [← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0) hm] at hr
  simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg hf0),
    ENNReal.toReal_ofReal (integral_nonneg hg0)] using hr

/-- Suppose [the weight w is measurable](hyp:hw) and [at least one everywhere](hyp:hw1),
[f is nonnegative everywhere](hyp:hf0), [a is nonnegative](hyp:ha), [a is at most b](hyp:hab),
[b is positive](hyp:hb), and [w to the power b times f is integrable](hyp:hint).
Then [the integral of w to the power a times f is at most the integral of f raised
to 1−a/b times the integral of w to the power b times f raised to a/b](goal). -/
lemma integral_weight_rpow_interpolation {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {w f : X → ℝ} (hw : Measurable w)
    (hw1 : ∀ x, 1 ≤ w x) (hf0 : ∀ x, 0 ≤ f x)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b)
    (hint : Integrable (fun x => (w x) ^ b * f x) μ) :
    (∫ x, (w x) ^ a * f x ∂μ) ≤
      (∫ x, f x ∂μ) ^ (1 - a / b) * (∫ x, (w x) ^ b * f x ∂μ) ^ (a / b) := by
  have hw0 (x : X) : 0 < w x := lt_of_lt_of_le zero_lt_one (hw1 x)
  have hb0 : 0 ≤ b := hb.le
  have hwm : AEStronglyMeasurable (fun x => (w x) ^ b) μ := by fun_prop
  have hfm : AEStronglyMeasurable f μ := by
    apply (hint.aestronglyMeasurable.div₀ hwm).congr
    filter_upwards [] with x
    exact mul_div_cancel_left₀ (f x) (ne_of_gt (Real.rpow_pos_of_pos (hw0 x) _))
  have hfi : Integrable f μ := hint.mono_nonneg hfm
    (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall (fun x => by
      exact le_mul_of_one_le_left (hf0 x) (Real.one_le_rpow (hw1 x) hb.le)))
  have ht : 0 ≤ a / b := div_nonneg ha hb.le
  have ht1 : a / b ≤ 1 := (div_le_one hb).mpr hab
  have h := integral_geometric_mean_le hfi hint hf0
    (fun x => mul_nonneg (Real.rpow_nonneg (hw0 x).le _) (hf0 x)) ht ht1
  have hid (x : X) :
      (f x) ^ (1 - a / b) * ((w x) ^ b * f x) ^ (a / b) = (w x) ^ a * f x := by
    rw [Real.mul_rpow (Real.rpow_nonneg (hw0 x).le _) (hf0 x),
      ← Real.rpow_mul (hw0 x).le, mul_div_cancel₀ a (ne_of_gt hb)]
    calc
      (f x) ^ (1 - a / b) * ((w x) ^ a * (f x) ^ (a / b)) =
          (w x) ^ a * ((f x) ^ (1 - a / b) * (f x) ^ (a / b)) := by ring
      _ = (w x) ^ a * f x := by
        rw [← Real.rpow_add_of_nonneg (hf0 x) (sub_nonneg.mpr ht1) ht]
        simp
  simpa only [hid] using h

end Papers.CateLrNov22.Prior
