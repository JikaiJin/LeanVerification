module
public import Papers.CateLrNov22.Prior.Helpers.SobolevSpaces
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Fourier dilation and polynomial spectral-energy bounds for the TI packet. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal InnerProductSpace
noncomputable section

/-- If [the spectral density lies between positive ordered constants cMinus
and cPlus times $(1+\|\xi\|^2)^{-\alpha}$, with alpha greater than half the
dimension](hyp:hs), [its reciprocal at every frequency lies between the
reciprocal of cPlus and the reciprocal of cMinus times
$(1+\|\xi\|^2)^\alpha$](goal). -/
lemma ti_inverse_spectral_bounds {d : ℕ} {mu : Euclid d → ℝ}
    {alpha cMinus cPlus : ℝ}
    (hs : assumption_ti_packet_spectrum d mu alpha cMinus cPlus) (xi : Euclid d) :
    cPlus⁻¹ * (1+‖xi‖^2)^alpha ≤ (mu xi)⁻¹ ∧
      (mu xi)⁻¹ ≤ cMinus⁻¹ * (1+‖xi‖^2)^alpha := by
  have hw : 0 < (1+‖xi‖^2)^(-alpha) := Real.rpow_pos_of_pos (by positivity) _
  have hm : 0 < mu xi := (mul_pos hs.2.1 hw).trans_le (hs.2.2.2 xi).1
  have hl := one_div_le_one_div_of_le hm (hs.2.2.2 xi).2
  have hu := one_div_le_one_div_of_le (mul_pos hs.2.1 hw) (hs.2.2.2 xi).1
  simpa only [one_div, mul_inv, Real.rpow_neg (by positivity : (0:ℝ) ≤ 1+‖xi‖^2),
    inv_inv] using And.intro hl hu

/-- If [the scale a is positive](hyp:ha), [a is at most one](hyp:ha1), and
[alpha is nonnegative](hyp:halpha), [one plus the squared norm of a frequency
divided by a, raised to alpha, is at most a raised to minus twice alpha times
one plus the original squared frequency norm raised to alpha](goal). -/
lemma ti_dilated_weight_upper {d : ℕ} (a alpha : ℝ) (ha : 0 < a)
    (ha1 : a ≤ 1) (halpha : 0 ≤ alpha) (xi : Euclid d) :
    (1+‖a⁻¹ • xi‖^2)^alpha ≤ a^(-2*alpha)*(1+‖xi‖^2)^alpha := by
  have ha2 : a^2 ≤ 1 := by nlinarith
  have he : 1+(a⁻¹*‖xi‖)^2 = (a^2)⁻¹*(a^2+‖xi‖^2) := by field_simp
  have hb : 1+(a⁻¹*‖xi‖)^2 ≤ (a^2)⁻¹*(1+‖xi‖^2) := by
    rw [he]
    gcongr
  have hp := Real.rpow_le_rpow (by positivity : 0 ≤ 1+(a⁻¹*‖xi‖)^2) hb halpha
  rw [Real.mul_rpow (by positivity) (by positivity)] at hp
  have hpow : ((a^2)⁻¹)^alpha = a^(-2*alpha) := by
    calc
      _ = (a^2)^(-alpha) := by rw [Real.rpow_neg_eq_inv_rpow]
      _ = a^((2:ℝ)*(-alpha)) := by rw [Real.rpow_mul ha.le, Real.rpow_two]
      _ = _ := by congr 1; ring
  rw [hpow] at hp
  simpa only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)] using hp

/-- If [the scale a is positive](hyp:ha), [alpha is nonnegative](hyp:halpha),
and [the frequency norm is at least one half](hyp:hxi), [one plus the squared
norm of that frequency divided by a, raised to alpha, is at least four raised
to minus alpha times a raised to minus twice alpha](goal). -/
lemma ti_dilated_weight_lower {d : ℕ} (a alpha : ℝ) (ha : 0 < a)
    (halpha : 0 ≤ alpha) (xi : Euclid d) (hxi : 1/2 ≤ ‖xi‖) :
    (4:ℝ)^(-alpha)*a^(-2*alpha) ≤ (1+‖a⁻¹ • xi‖^2)^alpha := by
  have hb : (4:ℝ)⁻¹*(a^2)⁻¹ ≤ 1+(a⁻¹*‖xi‖)^2 := by
    have hr : (1/4:ℝ) ≤ ‖xi‖^2 := by nlinarith [norm_nonneg xi]
    have hh := mul_le_mul_of_nonneg_left hr (sq_nonneg a⁻¹)
    rw [inv_pow] at hh
    rw [mul_pow, inv_pow]
    norm_num at hh ⊢
    linarith
  have hp := Real.rpow_le_rpow (by positivity : 0 ≤ (4:ℝ)⁻¹*(a^2)⁻¹) hb halpha
  rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by norm_num),
    ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4)] at hp
  have hpow : ((a^2)⁻¹)^alpha = a^(-2*alpha) := by
    calc
      _ = (a^2)^(-alpha) := by rw [Real.rpow_neg_eq_inv_rpow]
      _ = a^((2:ℝ)*(-alpha)) := by rw [Real.rpow_mul ha.le, Real.rpow_two]
      _ = _ := by congr 1; ring
  rw [hpow] at hp
  simpa only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)] using hp

/-- For [a positive scale a](hyp:ha), [the angular Fourier transform of a real
profile translated to a centre and dilated by a equals the original transform
at a times the frequency, multiplied by a to the dimension and by the complex
phase with angle minus the inner product of the centre and frequency](goal). -/
lemma ti_fourier_translated_dilation {d : ℕ} (f : Euclid d → ℝ)
    (x0 : Euclid d) (a : ℝ) (ha : 0 < a) (xi : Euclid d) :
    angularFourier d (fun x => f (a⁻¹ • (x-x0))) xi =
      Complex.exp (-Complex.I*(inner ℝ x0 xi : ℂ)) *
        ((a^d : ℝ) • angularFourier d f (a • xi)) := by
  let g : Euclid d → ℂ := fun y =>
    Complex.exp (-Complex.I*(inner ℝ y (a • xi) : ℂ)) * (f y : ℂ)
  have hg (x : Euclid d) :
      g (a⁻¹ • (x-x0)) =
        Complex.exp (-Complex.I*(inner ℝ (x-x0) xi : ℂ)) *
          (f (a⁻¹ • (x-x0)) : ℂ) := by
    simp [g, real_inner_smul_left, inner_smul_right, ha.ne', mul_assoc]
  have he (x : Euclid d) :
      Complex.exp (-Complex.I*(inner ℝ x xi : ℂ)) *
          (f (a⁻¹ • (x-x0)) : ℂ) =
        Complex.exp (-Complex.I*(inner ℝ x0 xi : ℂ)) * g (a⁻¹ • (x-x0)) := by
    rw [hg, ← mul_assoc, ← Complex.exp_add]
    congr 2
    rw [inner_sub_left, Complex.ofReal_sub]
    ring
  change (∫ x, _) = _
  simp_rw [he]
  rw [integral_const_mul, integral_sub_right_eq_self
    (fun x => g (a⁻¹ • x)) x0,
    Measure.integral_comp_inv_smul_of_nonneg volume g ha.le]
  simp only [finrank_euclideanSpace_fin]
  rfl

/-- For [a positive scale a](hyp:ha), [the squared angular Fourier magnitude of
a translated dilation equals a to twice the dimension times the original
squared Fourier magnitude at a times the frequency](goal). -/
lemma ti_fourier_dilation_norm_sq {d : ℕ} (f : Euclid d → ℝ)
    (x0 : Euclid d) (a : ℝ) (ha : 0 < a) (xi : Euclid d) :
    ‖angularFourier d (fun x => f (a⁻¹ • (x-x0))) xi‖^2 =
      (a^d)^2 * ‖angularFourier d f (a • xi)‖^2 := by
  rw [ti_fourier_translated_dilation f x0 a ha xi, norm_mul, norm_smul,
    Complex.norm_exp]
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, neg_zero,
    Real.exp_zero, one_mul, Real.norm_of_nonneg (pow_nonneg ha.le d), mul_pow]

/-- If [the spectral density is measurable](hyp:hm) and
[lies between positive ordered constants times $(1+\|\xi\|^2)^{-\alpha}$,
with alpha greater than half the dimension](hyp:hs), [the squared magnitude of
any complex Schwartz function divided by that density is Lebesgue integrable](goal). -/
lemma ti_spectral_energy_integrable {d : ℕ} {mu : Euclid d → ℝ}
    {alpha cMinus cPlus : ℝ} (hm : Measurable mu)
    (hs : assumption_ti_packet_spectrum d mu alpha cMinus cPlus)
    (G : SchwartzMap (Euclid d) ℂ) :
    Integrable (fun xi => ‖G xi‖^2 / mu xi) volume := by
  have hG := (schwartz_weighted_energy_integrable G alpha).const_mul cMinus⁻¹
  have hmeas : AEStronglyMeasurable (fun xi => ‖G xi‖^2 / mu xi) volume := by
    exact ((G.continuous.measurable.norm.pow_const 2).div hm).aestronglyMeasurable
  apply hG.mono_nonneg hmeas
  · filter_upwards [] with xi
    have hpos : 0 < mu xi := (mul_pos hs.2.1
      (Real.rpow_pos_of_pos (by positivity) _)).trans_le (hs.2.2.2 xi).1
    exact div_nonneg (sq_nonneg _) hpos.le
  · filter_upwards [] with xi
    have hu := mul_le_mul_of_nonneg_left (ti_inverse_spectral_bounds hs xi).2
      (sq_nonneg ‖G xi‖)
    simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hu

/-- If [the spectral density is measurable](hyp:hm) and
[lies between positive ordered constants cMinus and cPlus times
$(1+\|\xi\|^2)^{-\alpha}$, with alpha greater than half the dimension](hyp:hs),
[the integral of the squared magnitude of a complex Schwartz function divided
by the density lies between the reciprocals of cPlus and cMinus times the
integral of its squared magnitude weighted by $(1+\|\xi\|^2)^\alpha$](goal). -/
lemma ti_spectral_energy_comparison {d : ℕ} {mu : Euclid d → ℝ}
    {alpha cMinus cPlus : ℝ} (hm : Measurable mu)
    (hs : assumption_ti_packet_spectrum d mu alpha cMinus cPlus)
    (G : SchwartzMap (Euclid d) ℂ) :
    cPlus⁻¹*(∫ xi, (1+‖xi‖^2)^alpha*‖G xi‖^2) ≤
        (∫ xi, ‖G xi‖^2 / mu xi) ∧
      (∫ xi, ‖G xi‖^2 / mu xi) ≤
        cMinus⁻¹*(∫ xi, (1+‖xi‖^2)^alpha*‖G xi‖^2) := by
  have hi := ti_spectral_energy_integrable hm hs G
  have hw := schwartz_weighted_energy_integrable G alpha
  constructor
  · rw [← integral_const_mul]
    apply integral_mono (hw.const_mul _) hi
    intro xi
    have h := mul_le_mul_of_nonneg_left (ti_inverse_spectral_bounds hs xi).1
      (sq_nonneg ‖G xi‖)
    simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  · rw [← integral_const_mul]
    apply integral_mono hi (hw.const_mul _)
    intro xi
    have h := mul_le_mul_of_nonneg_left (ti_inverse_spectral_bounds hs xi).2
      (sq_nonneg ‖G xi‖)
    simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h


/-- If [the spectral density is measurable](hyp:hm) and
[has positive ordered two-sided polynomial bounds of order alpha greater than
half the dimension, with lower constant cMinus](hyp:hs), for
[a positive scale a](hyp:ha) [at most one](hyp:ha1), [the squared magnitude of
a complex Schwartz function divided by the density at frequency divided by a
is integrable, and its integral is at most the reciprocal of cMinus times
a raised to minus twice alpha times the integral of the squared magnitude
weighted by $(1+\|\xi\|^2)^\alpha$](goal). -/
lemma ti_rescaled_spectral_energy_upper {d : ℕ} {mu : Euclid d → ℝ}
    {alpha cMinus cPlus : ℝ} (hm : Measurable mu)
    (hs : assumption_ti_packet_spectrum d mu alpha cMinus cPlus)
    (G : SchwartzMap (Euclid d) ℂ) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    Integrable (fun xi => ‖G xi‖^2 / mu (a⁻¹ • xi)) volume ∧
      (∫ xi, ‖G xi‖^2 / mu (a⁻¹ • xi)) ≤
        (cMinus⁻¹*a^(-2*alpha)) * (∫ xi, (1+‖xi‖^2)^alpha*‖G xi‖^2) := by
  have halpha : 0 ≤ alpha := (div_nonneg (Nat.cast_nonneg d) (by norm_num)).trans hs.1.le
  have hcm : 0 ≤ cMinus⁻¹ := inv_nonneg.mpr hs.2.1.le
  have hpt (xi : Euclid d) :
      ‖G xi‖^2 / mu (a⁻¹ • xi) ≤
        (cMinus⁻¹*a^(-2*alpha))*((1+‖xi‖^2)^alpha*‖G xi‖^2) := by
    calc
      _ ≤ ‖G xi‖^2 * (cMinus⁻¹*(1+‖a⁻¹ • xi‖^2)^alpha) := by
        exact mul_le_mul_of_nonneg_left (ti_inverse_spectral_bounds hs _).2 (sq_nonneg _)
      _ ≤ ‖G xi‖^2 * (cMinus⁻¹*(a^(-2*alpha)*(1+‖xi‖^2)^alpha)) := by
        gcongr
        exact ti_dilated_weight_upper a alpha ha ha1 halpha xi
      _ = _ := by ring
  have hpos (xi : Euclid d) : 0 ≤ ‖G xi‖^2 / mu (a⁻¹ • xi) := by
    apply div_nonneg (sq_nonneg _)
    exact ((mul_pos hs.2.1 (Real.rpow_pos_of_pos (by positivity) _)).trans_le
      (hs.2.2.2 _).1).le
  have hmap : Measurable (fun xi : Euclid d => a⁻¹ • xi) := by fun_prop
  have hmeas : AEStronglyMeasurable (fun xi => ‖G xi‖^2 / mu (a⁻¹ • xi)) volume := by
    exact ((G.continuous.measurable.norm.pow_const 2).div (hm.comp hmap)).aestronglyMeasurable
  have hbound := (schwartz_weighted_energy_integrable G alpha).const_mul
    (cMinus⁻¹*a^(-2*alpha))
  have hi := hbound.mono_nonneg hmeas (Filter.Eventually.of_forall hpos)
    (Filter.Eventually.of_forall hpt)
  refine ⟨hi, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono hi hbound hpt

/-- If [the spectral density is measurable](hyp:hm) and
[has positive ordered two-sided polynomial bounds of order alpha greater than
half the dimension, with upper constant cPlus](hyp:hs), for
[a positive scale a](hyp:ha) [at most one](hyp:ha1), [the integral of the squared
magnitude of a complex Schwartz function divided by the density at frequency
divided by a is at least the reciprocal of cPlus times four raised to minus
alpha times a raised to minus twice alpha times the integral of its squared
magnitude over frequencies with norm between one half and one](goal). -/
lemma ti_rescaled_spectral_energy_lower {d : ℕ} {mu : Euclid d → ℝ}
    {alpha cMinus cPlus : ℝ} (hm : Measurable mu)
    (hs : assumption_ti_packet_spectrum d mu alpha cMinus cPlus)
    (G : SchwartzMap (Euclid d) ℂ) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    (cPlus⁻¹*(4:ℝ)^(-alpha)*a^(-2*alpha)) *
        (∫ xi in {xi : Euclid d | 1/2 ≤ ‖xi‖ ∧ ‖xi‖ ≤ 1}, ‖G xi‖^2) ≤
      (∫ xi, ‖G xi‖^2 / mu (a⁻¹ • xi)) := by
  let A : Set (Euclid d) := {xi | 1/2 ≤ ‖xi‖ ∧ ‖xi‖ ≤ 1}
  have hA : MeasurableSet A := by
    exact (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have halpha : 0 ≤ alpha := (div_nonneg (Nat.cast_nonneg d) (by norm_num)).trans hs.1.le
  have hcp : 0 ≤ cPlus⁻¹ := inv_nonneg.mpr (hs.2.1.le.trans hs.2.2.1)
  have hi := (ti_rescaled_spectral_energy_upper hm hs G a ha ha1).1
  have hpos (xi : Euclid d) : 0 ≤ ‖G xi‖^2 / mu (a⁻¹ • xi) := by
    apply div_nonneg (sq_nonneg _)
    exact ((mul_pos hs.2.1 (Real.rpow_pos_of_pos (by positivity) _)).trans_le
      (hs.2.2.2 _).1).le
  have hG : Integrable (fun xi => ‖G xi‖^2) volume := by
    simpa only [Real.rpow_zero, one_mul] using schwartz_weighted_energy_integrable G 0
  calc
    _ = ∫ xi in A, (cPlus⁻¹*(4:ℝ)^(-alpha)*a^(-2*alpha))*‖G xi‖^2 :=
      (integral_const_mul _ _).symm
    _ ≤ ∫ xi in A, ‖G xi‖^2 / mu (a⁻¹ • xi) := by
      apply integral_mono_ae ((hG.const_mul _).integrableOn) hi.integrableOn
      filter_upwards [ae_restrict_mem hA] with xi hxi
      calc
        _ = ‖G xi‖^2 * (cPlus⁻¹*((4:ℝ)^(-alpha)*a^(-2*alpha))) := by ring
        _ ≤ ‖G xi‖^2 * (cPlus⁻¹*(1+‖a⁻¹ • xi‖^2)^alpha) := by
          gcongr
          exact ti_dilated_weight_lower a alpha ha halpha xi hxi.1
        _ ≤ _ := mul_le_mul_of_nonneg_left (ti_inverse_spectral_bounds hs _).1 (sq_nonneg _)
    _ ≤ _ := setIntegral_le_integral hi (Filter.Eventually.of_forall hpos)

/-- For [a positive scale a](hyp:ha), [the integral of the squared angular
Fourier magnitude of a translated, dilated real profile divided by the spectral
density equals a to the dimension times the integral of the original squared
Fourier magnitude divided by the density at frequency divided by a](goal). -/
lemma ti_fourier_energy_dilation {d : ℕ} (mu f : Euclid d → ℝ)
    (x0 : Euclid d) (a : ℝ) (ha : 0 < a) :
    (∫ xi, ‖angularFourier d (fun x => f (a⁻¹ • (x-x0))) xi‖^2 / mu xi) =
      a^d * (∫ xi, ‖angularFourier d f xi‖^2 / mu (a⁻¹ • xi)) := by
  simp_rw [ti_fourier_dilation_norm_sq f x0 a ha, mul_div_assoc]
  rw [integral_const_mul]
  let g : Euclid d → ℝ := fun xi => ‖angularFourier d f xi‖^2 / mu (a⁻¹ • xi)
  have hg (xi : Euclid d) :
      ‖angularFourier d f (a • xi)‖^2 / mu xi = g (a • xi) := by
    simp only [g, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  simp_rw [hg]
  rw [Measure.integral_comp_smul_of_nonneg volume g a (hR := ha.le),
    finrank_euclideanSpace_fin, smul_eq_mul]
  have hp : (a^d)^2*(a^d)⁻¹ = a^d := by
    field_simp
  rw [← mul_assoc, hp]

/-- If [the spectral density is measurable](hyp:hm) and
[has positive ordered two-sided polynomial bounds of order alpha greater than
half the dimension](hyp:hs), for [a positive scale a](hyp:ha)
[at most one](hyp:ha1), [the squared angular Fourier magnitude of any translated
dilation of a real Schwartz profile, divided by the density, is Lebesgue integrable](goal). -/
lemma ti_packet_fourier_energy_integrable {d : ℕ} {mu : Euclid d → ℝ}
    {alpha cMinus cPlus : ℝ} (hm : Measurable mu)
    (hs : assumption_ti_packet_spectrum d mu alpha cMinus cPlus)
    (f : SchwartzMap (Euclid d) ℝ) (x0 : Euclid d)
    (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    Integrable (fun xi =>
      ‖angularFourier d (fun x => f (a⁻¹ • (x-x0))) xi‖^2 / mu xi) volume := by
  obtain ⟨G, hG⟩ := real_angular_fourier_schwartz f
  have he (xi : Euclid d) : G xi = angularFourier d f xi := hG xi
  have hi := (ti_rescaled_spectral_energy_upper hm hs G a ha ha1).1
  have hscaled := (hi.comp_smul ha.ne').const_mul ((a^d)^2)
  convert hscaled using 1
  funext xi
  simp only [ti_fourier_dilation_norm_sq f x0 a ha, he, smul_smul,
    inv_mul_cancel₀ ha.ne', one_smul, mul_div_assoc]

/-- If [the spectral density is measurable](hyp:hm) and
[has positive ordered two-sided polynomial bounds of order alpha greater than
half the dimension, with constants cMinus and cPlus](hyp:hs), for
[a positive scale a](hyp:ha) [at most one](hyp:ha1), [the reciprocal-density
Fourier energy of any translated dilation of a real Schwartz profile is bounded
below by the reciprocal of cPlus times four raised to minus alpha times the
original Fourier energy on the annulus of norms one half to one, and above by
the reciprocal of cMinus times the original Fourier energy weighted by
$(1+\|\xi\|^2)^\alpha$, with both bounds multiplied by a raised to the dimension
minus twice alpha](goal). -/
lemma ti_packet_fourier_energy_bounds {d : ℕ} {mu : Euclid d → ℝ}
    {alpha cMinus cPlus : ℝ} (hm : Measurable mu)
    (hs : assumption_ti_packet_spectrum d mu alpha cMinus cPlus)
    (f : SchwartzMap (Euclid d) ℝ) (x0 : Euclid d)
    (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    (cPlus⁻¹*(4:ℝ)^(-alpha)*
      (∫ xi in {xi : Euclid d | 1/2 ≤ ‖xi‖ ∧ ‖xi‖ ≤ 1}, ‖angularFourier d f xi‖^2)) *
        a^((d:ℝ)-2*alpha) ≤
      (∫ xi, ‖angularFourier d (fun x => f (a⁻¹ • (x-x0))) xi‖^2 / mu xi) ∧
    (∫ xi, ‖angularFourier d (fun x => f (a⁻¹ • (x-x0))) xi‖^2 / mu xi) ≤
      (cMinus⁻¹*(∫ xi, (1+‖xi‖^2)^alpha*‖angularFourier d f xi‖^2)) *
        a^((d:ℝ)-2*alpha) := by
  obtain ⟨G, hG⟩ := real_angular_fourier_schwartz f
  have he (xi : Euclid d) : G xi = angularFourier d f xi := hG xi
  have hl := ti_rescaled_spectral_energy_lower hm hs G a ha ha1
  have hu := (ti_rescaled_spectral_energy_upper hm hs G a ha ha1).2
  simp_rw [he] at hl hu
  rw [ti_fourier_energy_dilation mu f x0 a ha]
  have hp : a^((d:ℝ)-2*alpha) = a^d*a^(-2*alpha) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ha]
    congr 1
    ring
  rw [hp]
  constructor
  · have h := mul_le_mul_of_nonneg_left hl (pow_nonneg ha.le d)
    simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · have h := mul_le_mul_of_nonneg_left hu (pow_nonneg ha.le d)
    simpa only [mul_comm, mul_left_comm, mul_assoc] using h

end
end Papers.CateLrNov22.Prior
