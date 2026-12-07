module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Fourier.HermitianNative
public import Mathlib.Tactic

/-! Hermitian spectral functions with finite inverse-density energy are exactly the
coefficients of the native space of a translation-invariant kernel, with equality of norms.
The spectral density is measurable in this file; the general case is in
`NativeCharacterization`. -/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open StatLean.NonparametricStatistics
open Prior.NativeFourier Prior.NativeFourier.MaternNativeRepresentation
open scoped ENNReal BigOperators Topology InnerProductSpace
noncomputable section

namespace HermitianNative

/-- In a real Hilbert space, if [a coefficient vector is orthogonal to every vector that is
orthogonal to all feature vectors](hyp:h), then [its orthogonal projection onto the closed
linear span of the feature vectors equals the coefficient vector itself](goal). -/
lemma starProjection_eq_self_of_forall_orthogonal {X E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (φ : X → E) (a : E)
    (h : ∀ b : E, (∀ x, ⟪φ x, b⟫_ℝ = 0) → ⟪a, b⟫_ℝ = 0) :
    (RealFeatureNative.featureSpan φ).starProjection a = a := by
  have hbperp : a - (RealFeatureNative.featureSpan φ).starProjection a ∈
      (RealFeatureNative.featureSpan φ)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal a
  have hab := h _ (fun x => Submodule.inner_right_of_mem_orthogonal
    (RealFeatureNative.feature_mem φ x) hbperp)
  have hPb := Submodule.inner_right_of_mem_orthogonal
    (Submodule.starProjection_apply_mem (RealFeatureNative.featureSpan φ) a) hbperp
  have hbb : ⟪a - (RealFeatureNative.featureSpan φ).starProjection a,
      a - (RealFeatureNative.featureSpan φ).starProjection a⟫_ℝ = 0 := by
    rw [inner_sub_left, hab, hPb, sub_zero]
  exact (sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℝ).mp hbb)).symm

/-- For a feature map into a real Hilbert space and a valid kernel, if [inner products of
feature vectors equal the kernel values](hyp:hK) and [a coefficient vector is orthogonal to
every vector orthogonal to all feature vectors](hyp:h), then [the native-space function
realized by that coefficient vector has the same norm as the coefficient vector](goal). -/
lemma realize_norm_of_forall_orthogonal {X E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (φ : X → E) (K : X → X → ℝ)
    [Fact (IsKernelFun K)] (hK : ∀ x y, ⟪φ x, φ y⟫_ℝ = K x y) (a : E)
    (h : ∀ b : E, (∀ x, ⟪φ x, b⟫_ℝ = 0) → ⟪a, b⟫_ℝ = 0) :
    ‖RealFeatureNative.realize φ K hK a‖ = ‖a‖ := by
  have hP := starProjection_eq_self_of_forall_orthogonal φ a h
  calc
    ‖RealFeatureNative.realize φ K hK a‖ = ‖RealFeatureNative.projectCoefficients φ a‖ :=
      (RealFeatureNative.featureIsometry φ K hK).symm.norm_map _
    _ = ‖(RealFeatureNative.featureSpan φ).starProjection a‖ := rfl
    _ = ‖a‖ := by rw [hP]

variable {d : ℕ}

/-- [The real part of a complex number multiplied by two pi to the negative dimension equals
its real part multiplied by the reciprocal of two pi to the dimension](goal). -/
lemma re_scale (d : ℕ) (z : ℂ) :
    ((2 * Real.pi : ℂ) ^ (-(d : ℤ)) * z).re = ((2 * Real.pi) ^ d)⁻¹ * z.re := by
  have hc : (2 * Real.pi : ℂ) ^ (-(d : ℤ)) = ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rw [zpow_neg, zpow_natCast]
  rw [hc, Complex.re_ofReal_mul]

/-- If [a real spectral density is Lebesgue integrable](hyp:hi) and [its inverse angular
Fourier transform equals a real-valued function](hyp:hk), then [the density is even Lebesgue
almost everywhere](goal). -/
lemma density_ae_even (k m : Euclid d → ℝ) (hi : Integrable m volume)
    (hk : (fun x => (k x : ℂ)) = inverseAngularFourier d m) :
    ∀ᵐ xi ∂(volume : Measure (Euclid d)), m (-xi) = m xi := by
  apply ae_even_of_im_integral_phase_eq_zero m hi
  intro x
  have h1 : (k x : ℂ) = inverseAngularFourier d m x := congrFun hk x
  rw [inverseAngularFourier_eq_integral] at h1
  have hne : ((2 : ℂ) * (Real.pi : ℂ)) ^ d ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have h2 : (∫ xi, Complex.exp (Complex.I * (inner ℝ x xi : ℂ)) * (m xi : ℂ)) =
      (((2 * Real.pi) ^ d * k x : ℝ) : ℂ) := by
    push_cast
    rw [h1, zpow_neg, zpow_natCast, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  rw [h2]
  exact Complex.ofReal_im _

section native

variable (k m : Euclid d → ℝ) [Fact (IsKernelFun (fun x y : Euclid d => k (x-y)))]
  (hm : Measurable m) (hi : Integrable m volume) (hp : ∀ xi, 0 < m xi)
  (hk : (fun x => (k x : ℂ)) = inverseAngularFourier d m)

include hk in
/-- For a valid translation-invariant kernel, suppose its spectral density is
measurable, Lebesgue integrable, and strictly positive everywhere,
and its inverse angular Fourier transform equals the real kernel profile. If [the
spectral function associated with a coefficient pair is Hermitian Lebesgue almost
everywhere](hyp:ha), then [the native-space function realized by that pair has the same norm as
the pair](goal). -/
lemma realize_norm_of_hermitian (a : spectralSpace m)
    (ha : ∀ᵐ xi ∂(volume : Measure (Euclid d)), specOf m a (-xi) = star (specOf m a xi)) :
    ‖realize k m hm hi (fun xi => (hp xi).le) hk a‖ = ‖a‖ := by
  apply realize_norm_of_forall_orthogonal
  intro b hb
  have hre (x : Euclid d) :
      (∫ xi, Complex.exp (Complex.I * (inner ℝ x xi : ℂ)) * specOf m b xi).re = 0 := by
    have h1 := hb x
    rw [feature_inner_eq_re m hm hi hp b x] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by positivity)
  have hanti := ae_antihermitian_of_re_integral_phase_eq_zero (specOf m b)
    (specOf_integrable m hm hi hp b) hre
  exact inner_eq_zero_of_symmetry m hm hp (density_ae_even k m hi hk) a b ha hanti

include hm hi hp hk in
/-- For a valid translation-invariant kernel, suppose its spectral density is
measurable, Lebesgue integrable, and strictly positive everywhere,
and its inverse angular Fourier transform equals the real kernel profile. If a complex
spectral function [is strongly measurable up to a Lebesgue null set](hyp:hg), [has Lebesgue
integrable squared modulus divided by the density](hyp:hE), and [is Hermitian Lebesgue almost
everywhere](hyp:hsym), then [there exists a native-space function whose value at every point is
the real part of its angular Fourier integral multiplied by the reciprocal of two pi to the
dimension, and whose squared norm is the integral of its squared modulus divided by the
density with the same normalizing factor](goal). -/
theorem exists_native_of_hermitian_measurable (g : Euclid d → ℂ)
    (hg : AEStronglyMeasurable g volume)
    (hE : Integrable (fun xi => ‖g xi‖ ^ 2 / m xi) volume)
    (hsym : ∀ᵐ xi ∂(volume : Measure (Euclid d)), g (-xi) = star (g xi)) :
    ∃ F : OfScalarKernel ℝ (fun x y : Euclid d => k (x-y)),
      (∀ x, F x = ((2 * Real.pi) ^ d)⁻¹ *
        (∫ xi, Complex.exp (Complex.I * (inner ℝ x xi : ℂ)) * g xi).re) ∧
      ‖F‖ ^ 2 = ((2 * Real.pi) ^ d)⁻¹ * ∫ xi, ‖g xi‖ ^ 2 / m xi := by
  have hmem : MemLp (pairOf m g) 2 (spectralMeasure m) := pairOf_memLp m hm hp g hg hE
  let a : spectralSpace m := hmem.toLp (pairOf m g)
  have ha : ∀ᵐ xi ∂(volume : Measure (Euclid d)), a xi = pairOf m g xi :=
    ae_volume_of_ae_spectral m hm hp hmem.coeFn_toLp
  have hspec : ∀ᵐ xi ∂(volume : Measure (Euclid d)), specOf m a xi = g xi := by
    filter_upwards [ha] with xi hxi
    rw [← specOf_pairOf m g xi (hp xi).ne']
    simp only [specOf, hxi]
  have hherm : ∀ᵐ xi ∂(volume : Measure (Euclid d)),
      specOf m a (-xi) = star (specOf m a xi) := by
    filter_upwards [hspec, ae_neg hspec, hsym] with xi h1 h2 h3
    rw [h2, h1, h3]
  refine ⟨realize k m hm hi (fun xi => (hp xi).le) hk a, fun x => ?_, ?_⟩
  · rw [realize_apply, feature_inner_eq_re m hm hi hp a x]
    congr 2
    apply integral_congr_ae
    filter_upwards [hspec] with xi hxi
    rw [hxi]
  · rw [realize_norm_of_hermitian k m hm hi hp hk a hherm,
      norm_sq_integral m hm (fun xi => (hp xi).le) a]
    congr 1
    apply integral_congr_ae
    filter_upwards [hspec] with xi hxi
    change m xi * ((a xi 0) ^ 2 + (a xi 1) ^ 2) = ‖g xi‖ ^ 2 / m xi
    rw [← hxi, specOf_energy m a xi (hp xi).ne']

include hm hi hp hk in
/-- For a valid translation-invariant kernel, suppose its spectral density is
measurable, Lebesgue integrable, and strictly positive everywhere,
and its inverse angular Fourier transform equals the real kernel profile. For [any
function in the kernel's native space](hyp:F), [there exists a measurable complex spectral
function whose squared modulus divided by the density is Lebesgue integrable, which is
Hermitian at every frequency, and whose angular Fourier integral has real part equal to the
native-space function at every point after multiplication by the reciprocal of two pi to the
dimension](goal). -/
theorem exists_hermitian_of_native_measurable
    (F : OfScalarKernel ℝ (fun x y : Euclid d => k (x-y))) :
    ∃ g : Euclid d → ℂ, Measurable g ∧
      Integrable (fun xi => ‖g xi‖ ^ 2 / m xi) volume ∧
      (∀ xi, g (-xi) = star (g xi)) ∧
      ∀ x, F x = ((2 * Real.pi) ^ d)⁻¹ *
        (∫ xi, Complex.exp (Complex.I * (inner ℝ x xi : ℂ)) * g xi).re := by
  let a : spectralSpace m := coeff k m hm hi (fun xi => (hp xi).le) hk F
  let g0 : Euclid d → ℂ := specOf m a
  have hg0m : Measurable g0 := specOf_measurable m hm a
  have hg0E : Integrable (fun xi => ‖g0 xi‖ ^ 2 / m xi) volume :=
    specOf_energy_integrable m hm hp a
  have hg0i : Integrable g0 volume := specOf_integrable m hm hi hp a
  have heven := density_ae_even k m hi hk
  refine ⟨FourierHermitianEnergy.hermitianPart g0,
    FourierHermitianEnergy.hermitianPart_measurable g0 hg0m, ?_, ?_, ?_⟩
  · have hrefl : Integrable (fun xi => ‖g0 (-xi)‖ ^ 2 / m xi) volume := by
      apply hg0E.comp_neg.congr
      filter_upwards [heven] with xi hxi
      rw [hxi]
    have hmeas : AEStronglyMeasurable
        (fun xi => ‖FourierHermitianEnergy.hermitianPart g0 xi‖ ^ 2 / m xi) volume :=
      (((FourierHermitianEnergy.hermitianPart_measurable g0 hg0m).norm.pow_const 2).div
        hm).aestronglyMeasurable
    apply ((hg0E.add hrefl).div_const 2).mono' hmeas
    filter_upwards [] with xi
    have hmx := hp xi
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hmx.le)]
    have h1 := FourierHermitianEnergy.norm_sq_le (g0 xi) (g0 (-xi))
    have h2 := div_le_div_of_nonneg_right h1 hmx.le
    have h3 : (‖g0 xi‖ ^ 2 + ‖g0 (-xi)‖ ^ 2) / 2 / m xi =
        (‖g0 xi‖ ^ 2 / m xi + ‖g0 (-xi)‖ ^ 2 / m xi) / 2 := by
      ring
    rw [h3] at h2
    exact h2
  · intro xi
    rw [← FourierHermitianEnergy.hermitianPart_symm g0 xi, star_star]
  · intro x
    rw [← coeff_apply k m hm hi (fun xi => (hp xi).le) hk F x,
      feature_inner_eq_re m hm hi hp _ x]
    congr 1
    have hstar : Integrable (fun xi => star (g0 (-xi))) volume := integrable_star hg0i.comp_neg
    have he : (fun xi => Complex.exp (Complex.I * (inner ℝ x xi : ℂ)) *
          FourierHermitianEnergy.hermitianPart g0 xi) =
        fun xi => (Complex.exp (Complex.I * (inner ℝ x xi : ℂ)) * g0 xi +
          Complex.exp (Complex.I * (inner ℝ x xi : ℂ)) * star (g0 (-xi))) / 2 := by
      funext xi
      simp only [FourierHermitianEnergy.hermitianPart]
      ring
    rw [he, integral_div, integral_add (phase_mul_integrable hg0i x)
      (phase_mul_integrable hstar x), integral_phase_mul_star_neg]
    change _ = ((_ + (starRingEnd ℂ) _) / 2).re
    rw [← Complex.re_eq_add_conj, Complex.ofReal_re]

end native

end HermitianNative

end
end Papers.CateLrNov22
