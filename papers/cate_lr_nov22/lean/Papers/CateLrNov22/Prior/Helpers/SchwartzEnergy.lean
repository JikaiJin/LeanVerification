module
public import Papers.CateLrNov22.Prior.Helpers.Common
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! Integrability of weighted angular Fourier energies of real Schwartz functions. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped FourierTransform

/-- For [a nonnegative real number r](hyp:hr) and any natural number N,
[(one plus r squared) to the power N is at most two to the power N times
(one plus r to the power twice N)](goal). -/
lemma schwartz_weight_polynomial_bound (r : ℝ) (N : ℕ) (hr : 0 ≤ r) :
    (1+r^2)^N ≤ 2^N*(1+r^(2*N)) := by
  by_cases h : r^2 ≤ 1
  · have hp : (1+r^2)^N ≤ (2:ℝ)^N := by gcongr; linarith
    exact hp.trans (by nlinarith [pow_nonneg hr (2*N), pow_nonneg (by norm_num : (0:ℝ) ≤ 2) N])
  · have hh : 1 ≤ r^2 := le_of_lt (lt_of_not_ge h)
    calc
      _ ≤ (2*r^2)^N := by gcongr; linarith
      _ = 2^N*r^(2*N) := by rw [mul_pow, ← pow_mul]
      _ ≤ _ := by nlinarith [pow_nonneg hr (2*N), pow_nonneg (by norm_num : (0:ℝ) ≤ 2) N]

/-- For any complex-valued Schwartz function on a finite-dimensional Euclidean
space and any real exponent, [its squared absolute value multiplied by that
power of one plus the squared norm is Lebesgue integrable](goal). -/
lemma schwartz_weighted_energy_integrable {d : ℕ}
    (F : SchwartzMap (Euclid d) ℂ) (a : ℝ) :
    Integrable (fun x => (1+‖x‖^2)^a * ‖F x‖^2) (volume : Measure (Euclid d)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge a
  let C := (SchwartzMap.seminorm ℝ 0 0) F
  have hC : 0 ≤ C := (norm_nonneg (F 0)).trans (SchwartzMap.norm_le_seminorm ℝ F 0)
  have hG := ((F.integrable (μ := volume)).norm.add
    (F.integrable_pow_mul volume (2*N))).const_mul (C*2^N)
  have hm : Continuous (fun x : Euclid d => (1+‖x‖^2)^a * ‖F x‖^2) := by
    apply Continuous.mul
    · exact (continuous_const.add (continuous_norm.pow 2)).rpow_const
        (fun x => Or.inl (by positivity : (1+‖x‖^2:ℝ) ≠ 0))
    · exact F.continuous.norm.pow 2
  apply hG.mono' hm.aestronglyMeasurable
  filter_upwards [] with x
  have hw : (1+‖x‖^2)^a ≤ 2^N*(1+‖x‖^(2*N)) := by
    have h : (1+‖x‖^2)^a ≤ (1+‖x‖^2)^N := by
      simpa only [Real.rpow_natCast] using
        Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _)) hN
    exact h.trans (schwartz_weight_polynomial_bound ‖x‖ N (norm_nonneg x))
  have hf : ‖F x‖ ≤ C := SchwartzMap.norm_le_seminorm ℝ F x
  have hs : ‖F x‖^2 ≤ C*‖F x‖ := by
    nlinarith [mul_nonneg (norm_nonneg (F x)) (sub_nonneg.mpr hf)]
  calc
    _ = (1+‖x‖^2)^a * ‖F x‖^2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))]
    _ ≤ (2^N*(1+‖x‖^(2*N)))*(C*‖F x‖) :=
      mul_le_mul hw hs (sq_nonneg _) (by positivity)
    _ = C*2^N*(‖F x‖+‖x‖^(2*N)*‖F x‖) := by ring

/-- For any real-valued Schwartz function on a finite-dimensional Euclidean
space, [there is a complex-valued Schwartz function equal at every frequency
to its angular Fourier transform, obtained by integrating the original function
against the complex exponential of minus the imaginary unit times the inner
product of location and frequency](goal). -/
lemma real_angular_fourier_schwartz {d : ℕ} (f : SchwartzMap (Euclid d) ℝ) :
    ∃ G : SchwartzMap (Euclid d) ℂ, ∀ xi,
      G xi = ∫ x, Complex.exp (-Complex.I * (inner ℝ x xi : ℂ)) * (f x : ℂ) := by
  let F : SchwartzMap (Euclid d) ℂ := f.postcompCLM Complex.ofRealCLM
  have hp : (2*Real.pi : ℝ) ≠ 0 := by positivity
  let g : Euclid d ≃L[ℝ] Euclid d :=
    (LinearEquiv.smulOfNeZero ℝ (Euclid d) (2*Real.pi)⁻¹ (inv_ne_zero hp)).toContinuousLinearEquiv
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ g (𝓕 F), ?_⟩
  intro xi
  change (𝓕 (F : Euclid d → ℂ)) ((2*Real.pi)⁻¹ • xi) = _
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with x
  rw [real_inner_smul_right]
  have hc : (-2*Real.pi*((2*Real.pi)⁻¹ * inner ℝ x xi) : ℝ) = -inner ℝ x xi := by
    field_simp
  rw [hc]
  simp only [Complex.ofReal_neg]
  congr 2
  ring

end Papers.CateLrNov22.Prior
