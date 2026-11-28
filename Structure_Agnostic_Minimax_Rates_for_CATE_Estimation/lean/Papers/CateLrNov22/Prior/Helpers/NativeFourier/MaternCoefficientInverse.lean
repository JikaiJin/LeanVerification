module

public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.MaternCoefficientEnergy
public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.MaternAngularInverse
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory StatLean.NonparametricStatistics RKHS
open scoped ENNReal NNReal FourierTransform InnerProductSpace
noncomputable section
namespace Papers.CateLrNov22.Prior.NativeFourier.MaternCoefficientInverse
open MaternNativeRepresentation MaternCoefficientEnergy MaternAngularInverse

/-- For [an integrable complex frequency function](hyp:hψ), [the real part of its angular inverse Fourier transform at any point is $(2π)^{-d}$ times the integral of the cosine times its real part minus the sine times its imaginary part, with phase equal to the inner product of that point and the frequency](goal). -/
lemma inverse_real_integral {d : ℕ} (ψ : Euclid d → ℂ) (hψ : Integrable ψ) (x : Euclid d) :
    (inverseAngular ψ x).re = ((2 * Real.pi) ^ d)⁻¹ *
      ∫ ξ, Real.cos ⟪x, ξ⟫_ℝ * (ψ ξ).re - Real.sin ⟪x, ξ⟫_ℝ * (ψ ξ).im := by
  let g : Euclid d → ℂ := fun ξ => Complex.exp ((⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * ψ ξ
  have hg : Integrable g := by
    apply hψ.mono
    · exact (by fun_prop : Continuous (fun ξ : Euclid d =>
        Complex.exp ((⟪x, ξ⟫_ℝ : ℂ) * Complex.I))).aestronglyMeasurable.mul hψ.aestronglyMeasurable
    · exact ae_of_all _ (fun ξ => by simp [g, Complex.norm_exp])
  have ha : 2 * Real.pi ≠ 0 := by positivity
  have he (ξ : Euclid d) : 2 * Real.pi * ⟪ξ, (2 * Real.pi)⁻¹ • x⟫_ℝ = ⟪x, ξ⟫_ℝ := by
    rw [inner_smul_right, real_inner_comm ξ x]
    field_simp
  unfold inverseAngular
  rw [Real.fourierInv_eq']
  simp_rw [he, smul_eq_mul]
  rw [Complex.smul_re]
  change ((2 * Real.pi) ^ d)⁻¹ * (∫ ξ, g ξ).re = _
  rw [← RCLike.re_eq_complex_re, ← integral_re hg]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun ξ => by
    simp [RCLike.re_eq_complex_re, g, Complex.mul_re,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im])

/-- If [the spectral density is measurable](hyp:hm), [integrable](hyp:hi), and [nonnegative everywhere](hyp:hp), then [the real inner product of the feature vector at a point with a spectral coefficient vector equals the real part of the angular inverse Fourier transform of its frequency coefficient at that point](goal). -/
lemma feature_inner_inverse {d : ℕ} (μ : Euclid d → ℝ) (hm : Measurable μ)
    (hi : Integrable μ) (hp : ∀ ξ, 0 ≤ μ ξ) (a : spectralSpace μ) (x : Euclid d) :
    ⟪featureMap μ hi hp x, a⟫_ℝ = (inverseAngular (frequency μ a) x).re := by
  rw [feature_inner_integral μ hm hi hp a x, inverse_real_integral (frequency μ a) (frequency_integrable μ hm hi hp a)]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun ξ => by
    change μ ξ * (Real.cos ⟪x, ξ⟫_ℝ * a ξ 0 + Real.sin ⟪x, ξ⟫_ℝ * a ξ 1) = _
    simp [frequency, complexAmplitude, Complex.mul_re, Complex.mul_im]
    ring)

/-- If [the density is measurable](hyp:hm), [the smoothness exponent is nonnegative](hyp:hs), [the density is nonnegative everywhere](hyp:hp), and [it is bounded above by $C(1+‖ξ‖²)^{-s}$](hyp:hu), then [the frequency coefficient associated with any square-integrable spectral coefficient vector is square integrable under Lebesgue measure](goal). -/
lemma frequency_memLp_two {d : ℕ} (μ : Euclid d → ℝ) (hm : Measurable μ)
    (s C : ℝ) (hs : 0 ≤ s) (hp : ∀ ξ, 0 ≤ μ ξ)
    (hu : ∀ ξ, μ ξ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (-s)) (a : spectralSpace μ) :
    MemLp (frequency μ a) 2 (volume : Measure (Euclid d)) := by
  rw [memLp_two_iff_integrable_sq_norm (frequency_aestronglyMeasurable μ hm a)]
  apply (weighted_integrable μ hm s C hp hu a).mono_nonneg
    ((frequency_aestronglyMeasurable μ hm a).norm.pow 2)
  · exact ae_of_all _ (fun ξ => sq_nonneg ‖frequency μ a ξ‖)
  · exact ae_of_all _ (fun ξ => by
      change ‖frequency μ a ξ‖ ^ 2 ≤ (1 + ‖ξ‖ ^ 2) ^ s * ‖frequency μ a ξ‖ ^ 2
      have hw : 1 ≤ (1 + ‖ξ‖ ^ 2) ^ s := Real.one_le_rpow (le_add_of_nonneg_right (sq_nonneg ‖ξ‖)) hs
      nlinarith [mul_nonneg (sub_nonneg.mpr hw) (sq_nonneg ‖frequency μ a ξ‖)])

variable {d : ℕ} (k μ : Euclid d → ℝ)
  [Fact (IsKernelFun (fun x y : Euclid d => k (x-y)))]
  (hm : Measurable μ) (hi : Integrable μ) (hp : ∀ ξ, 0 ≤ μ ξ)
  (hk : (fun x => (k x : ℂ)) = inverseAngularFourier d μ)

/-- If the spectral density is measurable, integrable, and nonnegative everywhere, and the kernel is its angular inverse Fourier transform, then for [a function F in the kernel's reproducing kernel Hilbert space](hyp:F), [F equals, at every point, the real part of the angular inverse Fourier transform of its canonical frequency coefficient](goal). -/
lemma native_inverse (F : OfScalarKernel ℝ (fun x y : Euclid d => k (x-y))) (x : Euclid d) :
    F x = (inverseAngular (frequency μ (coeff k μ hm hi hp hk F)) x).re := by
  rw [← coeff_apply k μ hm hi hp hk F x]
  exact feature_inner_inverse μ hm hi hp (coeff k μ hm hi hp hk F) x

-- keep: Public Fourier/Sobolev interface retained for source audits and reuse.
/-- If the spectral density is measurable, integrable, and nonnegative everywhere, and the kernel is its angular inverse Fourier transform, then [the function realized by any spectral coefficient vector equals the real part of the angular inverse Fourier transform of its frequency coefficient at every point](goal). -/
lemma realize_inverse (a : spectralSpace μ) (x : Euclid d) :
    realize k μ hm hi hp hk a x = (inverseAngular (frequency μ a) x).re := by
  rw [realize_apply]
  exact feature_inner_inverse μ hm hi hp a x

/-- If the density is measurable, integrable, and nonnegative everywhere, the kernel is its angular inverse Fourier transform, and [the density is bounded above by $C(1+‖ξ‖²)^{-s}$](hyp:hu), then for [a native-space function F](hyp:F), [the nonnegative extended integral of F's squared canonical frequency coefficient weighted by $(1+‖ξ‖²)^s$ is at most the nonnegative extended-real value of $C(2π)^d$ times its squared reproducing kernel Hilbert space norm](goal). -/
lemma native_frequency_energy (s C : ℝ)
    (hu : ∀ ξ, μ ξ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (-s))
    (F : OfScalarKernel ℝ (fun x y : Euclid d => k (x-y))) :
    (∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
      ‖frequency μ (coeff k μ hm hi hp hk F) ξ‖ₑ ^ 2) ≤
      ENNReal.ofReal (C * (2 * Real.pi) ^ d * ‖F‖ ^ 2) := by
  simpa only [coeff_norm] using weighted_lintegral_upper μ hm s C hp hu (coeff k μ hm hi hp hk F)

end Papers.CateLrNov22.Prior.NativeFourier.MaternCoefficientInverse
