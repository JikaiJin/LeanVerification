module
public import Papers.CateLrNov22.Prior.Helpers.TISpectralEnergy
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A real TI bump with strictly positive Fourier mass on the fixed annulus. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped InnerProductSpace
noncomputable section

/-- [In every dimension there exists a nonnegative real Schwartz function whose
closed support lies in the open ball of radius one quarter about zero and whose
Lebesgue integral is strictly positive](goal). -/
lemma ti_nonnegative_bump_exists (d : ℕ) :
    ∃ f : SchwartzMap (Euclid d) ℝ, (∀ x, 0 ≤ f x) ∧
      tsupport f ⊆ Metric.ball 0 (1/4) ∧ 0 < ∫ x, f x := by
  let b : ContDiffBump (0 : Euclid d) := ⟨1/16, 1/8, by norm_num, by norm_num⟩
  let f : SchwartzMap (Euclid d) ℝ := b.hasCompactSupport.toSchwartzMap b.contDiff
  refine ⟨f, fun x => b.nonneg, ?_, ?_⟩
  · change tsupport (fun x => b x) ⊆ _
    rw [b.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [Metric.mem_ball, dist_zero_right]
    change ‖x‖ ≤ (1/8:ℝ) at hx
    linarith
  · apply f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      b.hasCompactSupport (fun x => b.nonneg) (x := 0)
    change b 0 ≠ 0
    rw [b.one_of_mem_closedBall (by simp [b])]
    norm_num

/-- For a real Schwartz function [that is nonnegative everywhere](hyp:hf) and
[whose closed support lies in the open quarter-radius ball about zero](hyp:hs),
at [any frequency of norm at most one](hyp:hxi), [the real part of its angular
Fourier transform is at least the cosine of one quarter times its integral](goal). -/
lemma ti_bump_fourier_real_lower {d : ℕ} (f : SchwartzMap (Euclid d) ℝ)
    (hf : ∀ x, 0 ≤ f x) (hs : tsupport f ⊆ Metric.ball 0 (1/4))
    (xi : Euclid d) (hxi : ‖xi‖ ≤ 1) :
    Real.cos (1/4)*(∫ x, f x) ≤ (angularFourier d f xi).re := by
  have hi : Integrable (fun x : Euclid d =>
      Complex.exp (-Complex.I*(inner ℝ x xi : ℂ))*(f x : ℂ)) volume := by
    apply (f.integrable (μ := volume)).norm.mono' (by fun_prop)
    filter_upwards [] with x
    rw [norm_mul, Complex.norm_exp]
    simp
  have hre (x : Euclid d) :
      (Complex.exp (-Complex.I*(inner ℝ x xi : ℂ))*(f x : ℂ)).re =
        f x * Real.cos (inner ℝ x xi) := by
    simp [Complex.mul_re, Complex.exp_re, mul_comm]
  have hire : Integrable (fun x => f x * Real.cos (inner ℝ x xi)) volume := by
    simpa only [RCLike.re_eq_complex_re, hre] using hi.re
  change _ ≤ (∫ x, Complex.exp (-Complex.I*(inner ℝ x xi : ℂ))*(f x : ℂ)).re
  rw [← RCLike.re_eq_complex_re, ← integral_re hi, ← integral_const_mul]
  simp_rw [RCLike.re_eq_complex_re, hre]
  apply integral_mono ((f.integrable (μ := volume)).const_mul _) hire
  intro x
  by_cases hx : f x = 0
  · simp [hx]
  · have hxball := hs (subset_closure (show x ∈ Function.support f from hx))
    rw [Metric.mem_ball, dist_zero_right] at hxball
    have habs : |inner ℝ x xi| ≤ (1/4:ℝ) := by
      calc
        _ ≤ ‖x‖*‖xi‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖x‖*1 := mul_le_mul_of_nonneg_left hxi (norm_nonneg _)
        _ ≤ _ := by linarith
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (inner ℝ x xi))
      (by linarith [Real.pi_gt_three] : (1/4:ℝ) ≤ Real.pi) habs
    rw [Real.cos_abs] at hcos
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hcos (hf x)

/-- In [dimension at least one](hyp:hd), [the frequency annulus with norms
between one half and one, including both endpoints, has positive Lebesgue measure](goal). -/
lemma ti_annulus_measure_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < (volume : Measure (Euclid d)) {xi | 1/2 ≤ ‖xi‖ ∧ ‖xi‖ ≤ 1} := by
  let U : Set (Euclid d) := {xi | 1/2 < ‖xi‖ ∧ ‖xi‖ < 1}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hnon : U.Nonempty := by
    refine ⟨PiLp.single (β := fun _ : Fin d => ℝ) 2 (⟨0, by omega⟩ : Fin d) (3/4:ℝ), ?_⟩
    change (1/2:ℝ) < ‖PiLp.single (β := fun _ : Fin d => ℝ) 2 (⟨0, by omega⟩ : Fin d) (3/4:ℝ)‖ ∧ _
    norm_num
  exact (hU.measure_pos volume hnon).trans_le (measure_mono
    (fun xi hxi => ⟨hxi.1.le, hxi.2.le⟩))

/-- In [dimension at least one](hyp:hd), for a real Schwartz function
[that is nonnegative](hyp:hf), [whose closed support lies in the open quarter-radius
ball about zero](hyp:hs), and [whose integral is positive](hyp:hfi),
[the integral of its squared angular Fourier magnitude over frequencies with
norm between one half and one is strictly positive](goal). -/
lemma ti_bump_annulus_energy_pos {d : ℕ} (hd : 1 ≤ d)
    (f : SchwartzMap (Euclid d) ℝ) (hf : ∀ x, 0 ≤ f x)
    (hs : tsupport f ⊆ Metric.ball 0 (1/4)) (hfi : 0 < ∫ x, f x) :
    0 < ∫ xi in {xi : Euclid d | 1/2 ≤ ‖xi‖ ∧ ‖xi‖ ≤ 1}, ‖angularFourier d f xi‖^2 := by
  obtain ⟨G, hG⟩ := real_angular_fourier_schwartz f
  have he (xi : Euclid d) : G xi = angularFourier d f xi := hG xi
  have hi : Integrable (fun xi => ‖angularFourier d f xi‖^2) volume := by
    simpa only [he, Real.rpow_zero, one_mul] using schwartz_weighted_energy_integrable G 0
  let A : Set (Euclid d) := {xi | 1/2 ≤ ‖xi‖ ∧ ‖xi‖ ≤ 1}
  have hA : MeasurableSet A := (isClosed_le continuous_const continuous_norm).measurableSet.inter
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hc : 0 < Real.cos (1/4) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hsub : A ⊆ Function.support (fun xi => ‖angularFourier d f xi‖^2) := by
    intro xi hxi
    have hp := (mul_pos hc hfi).trans_le (ti_bump_fourier_real_lower f hf hs xi hxi.2)
    have hn : angularFourier d f xi ≠ 0 := by
      intro hzero
      simp only [hzero, Complex.zero_re, lt_self_iff_false] at hp
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)
  apply (integral_pos_iff_support_of_nonneg (fun xi => sq_nonneg _) hi.integrableOn).mpr
  rw [Measure.restrict_apply' hA, Set.inter_eq_right.mpr hsub]
  exact ti_annulus_measure_pos hd

/-- In [dimension at least one](hyp:hd), if [the spectral density is measurable](hyp:hm)
and [is bounded above and below by positive ordered constants times
$(1+\|\xi\|^2)^{-\alpha}$, with alpha greater than half the dimension](hyp:hs),
[there exist a nonnegative real Schwartz profile supported in the open
quarter-radius ball and two positive constants such that, for every centre and
scale between zero and one, its translated dilation has integrable reciprocal-density
Fourier energy bounded between these constants times the scale raised to
the dimension minus twice alpha](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma ti_bump_spectral_energy_scaling {d : ℕ} (hd : 1 ≤ d)
    {mu : Euclid d → ℝ} {alpha cMinus cPlus : ℝ} (hm : Measurable mu)
    (hs : assumption_ti_packet_spectrum d mu alpha cMinus cPlus) :
    ∃ f : SchwartzMap (Euclid d) ℝ, ∃ c1 c2 : ℝ,
      (∀ x, 0 ≤ f x) ∧ tsupport f ⊆ Metric.ball 0 (1/4) ∧
      0 < c1 ∧ 0 < c2 ∧ ∀ (x0 : Euclid d) (a : ℝ), 0 < a → a ≤ 1 →
      Integrable (fun xi =>
        ‖angularFourier d (fun x => f (a⁻¹ • (x-x0))) xi‖^2 / mu xi) volume ∧
      c1*a^((d:ℝ)-2*alpha) ≤
        (∫ xi, ‖angularFourier d (fun x => f (a⁻¹ • (x-x0))) xi‖^2 / mu xi) ∧
      (∫ xi, ‖angularFourier d (fun x => f (a⁻¹ • (x-x0))) xi‖^2 / mu xi) ≤
        c2*a^((d:ℝ)-2*alpha) := by
  obtain ⟨f, hf, hsup, hfi⟩ := ti_nonnegative_bump_exists d
  let c1 := cPlus⁻¹*(4:ℝ)^(-alpha)*
    (∫ xi in {xi : Euclid d | 1/2 ≤ ‖xi‖ ∧ ‖xi‖ ≤ 1}, ‖angularFourier d f xi‖^2)
  let c2 := cMinus⁻¹*(∫ xi, (1+‖xi‖^2)^alpha*‖angularFourier d f xi‖^2)
  have hc1 : 0 < c1 := mul_pos (mul_pos (inv_pos.mpr (hs.2.1.trans_le hs.2.2.1))
    (Real.rpow_pos_of_pos (by norm_num) _)) (ti_bump_annulus_energy_pos hd f hf hsup hfi)
  have hbounds := ti_packet_fourier_energy_bounds hm hs f (0 : Euclid d) 1 (by norm_num) (by norm_num)
  have hc12 : c1 ≤ c2 := by
    simpa only [Real.one_rpow, mul_one] using hbounds.1.trans hbounds.2
  refine ⟨f, c1, c2, hf, hsup, hc1, hc1.trans_le hc12, ?_⟩
  intro x0 a ha ha1
  exact ⟨ti_packet_fourier_energy_integrable hm hs f x0 a ha ha1,
    ti_packet_fourier_energy_bounds hm hs f x0 a ha ha1⟩

end
end Papers.CateLrNov22.Prior
