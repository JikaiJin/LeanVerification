module
public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.Normalization
public section
namespace Papers.CateLrNov22.Prior.NativeFourier
open MeasureTheory StatLean.NonparametricStatistics
open scoped ENNReal
/-- If [mu is measurable](hyp:hm), [c is positive](hyp:hc), and [mu at every frequency
xi is at least c times one plus the squared norm of xi raised to minus s](hyp:hl), then
[the squared magnitude of the angular Fourier transform of any real Schwartz function,
divided by mu, is integrable with respect to Lebesgue measure](goal). -/
lemma schwartz_inverse_energy_integrable {d : ℕ} (mu : Euclid d → ℝ)
    (hm : Measurable mu) (s c : ℝ) (hc : 0 < c)
    (hl : ∀ xi, c*(1+‖xi‖^2)^(-s) ≤ mu xi)
    (f : SchwartzMap (Euclid d) ℝ) :
    Integrable (fun xi => ‖angularFourier (fun x => (f x : ℂ)) xi‖^2 / mu xi) volume := by
  let F : SchwartzMap (Euclid d) ℂ := f.postcompCLM Complex.ofRealCLM
  let theta := angularFourier (fun x => (f x : ℂ))
  obtain ⟨G, hG⟩ := TIAngularSchwartz.angular_native F
  have htheta : Measurable theta := by
    have he : (G : Euclid d → ℂ) = theta := funext hG
    rw [← he]
    exact G.continuous.measurable
  have hW : Integrable (fun xi => (1+‖xi‖^2)^s * ‖theta xi‖^2) volume :=
    TIAngularSchwartz.weighted_angular_integrable F s
  apply (hW.const_mul c⁻¹).mono_nonneg ((htheta.norm.pow_const 2).div hm).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun xi => div_nonneg (sq_nonneg _)
      (MaternReverseCoefficients.density_positive mu s c hc hl xi).le)
  · apply Filter.Eventually.of_forall
    intro xi
    have h := mul_le_mul_of_nonneg_left
      (TIPacketSpectralBound.inverse_spectral ‖xi‖ s c (mu xi) hc (hl xi))
      (sq_nonneg ‖theta xi‖)
    simpa only [Pi.mul_apply, Pi.inv_apply, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h
/-- If [mu is measurable](hyp:hm), [c is positive](hyp:hc), and [mu at every frequency
xi is at least c times one plus the squared norm of xi raised to minus s](hyp:hl), then
[the extended inverse-density Fourier energy of a real Schwartz function equals its
real inverse-density Fourier integral viewed as an extended nonnegative number](goal). -/
lemma nativeFourierNormSq_eq_ofReal {d : ℕ} (mu : Euclid d → ℝ)
    (hm : Measurable mu) (s c : ℝ) (hc : 0 < c)
    (hl : ∀ xi, c*(1+‖xi‖^2)^(-s) ≤ mu xi)
    (f : SchwartzMap (Euclid d) ℝ) :
    nativeFourierNormSq mu f =
      ENNReal.ofReal (∫ xi, ‖angularFourier (fun x => (f x : ℂ)) xi‖^2 / mu xi) := by
  have hp := MaternReverseCoefficients.density_positive mu s c hc hl
  rw [ofReal_integral_eq_lintegral_ofReal
    (schwartz_inverse_energy_integrable mu hm s c hc hl f)
    (Filter.Eventually.of_forall (fun xi => div_nonneg (sq_nonneg _) (hp xi).le))]
  apply lintegral_congr
  intro xi
  rw [ENNReal.ofReal_div_of_pos (hp xi), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
/-- Suppose [s exceeds half the dimension](hyp:hs), [c is positive](hyp:hc),
[c is at most C](hyp:hCC), [the translation-invariant kernel function k is continuous](hyp:hkc),
and [its spectral density mu is measurable](hyp:hm), [integrable](hyp:hi), and
[strictly positive everywhere](hyp:hp). If [k is the inverse angular Fourier transform
of mu](hyp:hInv) and [mu lies between c and C times one plus squared frequency norm
raised to minus s](hyp:hBounds), then [there are positive constants a and A such that
every real Schwartz function has a pointwise equal representative in the RKHS of k,
whose squared RKHS norm lies between a and A times the real integral of its squared
angular Fourier magnitude divided by mu](goal). -/
lemma schwartz_native_real_comparison {d : ℕ} (k mu : Euclid d → ℝ)
    [Fact (IsKernelFun (fun x y : Euclid d => k (x-y)))]
    (s c C : ℝ) (hs : (d : ℝ)/2 < s) (hc : 0 < c) (hCC : c ≤ C)
    (hkc : Continuous k) (hm : Measurable mu) (hi : Integrable mu) (hp : ∀ x, 0 < mu x)
    (hInv : (fun x => (k x : ℂ)) = inverseAngularFourier d mu)
    (hBounds : ∀ xi, c*(1+‖xi‖^2)^(-s) ≤ mu xi ∧ mu xi ≤ C*(1+‖xi‖^2)^(-s)) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ f : SchwartzMap (Euclid d) ℝ,
      ∃ F : OfScalarKernel ℝ (fun x y : Euclid d => k (x-y)), (∀ x, F x = f x) ∧
        a*(∫ xi, ‖angularFourier (fun x => (f x : ℂ)) xi‖^2 / mu xi) ≤ ‖F‖^2 ∧
        ‖F‖^2 ≤ A*(∫ xi, ‖angularFourier (fun x => (f x : ℂ)) xi‖^2 / mu xi) := by
  obtain ⟨a, A, ha, hA, h⟩ :=
    schwartz_native_comparison k mu s c C hs hc hCC hkc hm hi hp hInv hBounds
  refine ⟨a, A, ha, hA, ?_⟩
  intro f
  obtain ⟨F, hF, hlo, hup⟩ := h f
  rw [nativeFourierNormSq_eq_ofReal mu hm s c hc (fun xi => (hBounds xi).1) f,
    ← ENNReal.ofReal_mul ha.le] at hlo
  rw [nativeFourierNormSq_eq_ofReal mu hm s c hc (fun xi => (hBounds xi).1) f,
    ← ENNReal.ofReal_mul hA.le] at hup
  refine ⟨F, hF, (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hlo, ?_⟩
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA.le
    (integral_nonneg (fun xi => div_nonneg (sq_nonneg _) (hp xi).le)))).mp hup
end Papers.CateLrNov22.Prior.NativeFourier
