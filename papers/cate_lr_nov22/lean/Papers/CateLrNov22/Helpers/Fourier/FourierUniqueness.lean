module
public import Papers.CateLrNov22.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Tactic

/-! Uniqueness of the angular Fourier integral on Lebesgue-integrable functions, and the
reflection identities used for the native space of a translation-invariant kernel. -/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open scoped ENNReal BigOperators Topology
noncomputable section

namespace HermitianNative

/-- If [a complex function is Lebesgue integrable](hyp:hh), then [its complex conjugate is
Lebesgue integrable](goal). -/
lemma integrable_star {d : ℕ} {h : Euclid d → ℂ} (hh : Integrable h volume) :
    Integrable (fun xi => star (h xi)) volume :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hh

/-- If [a complex function is Lebesgue integrable](hyp:hh), then [multiplying it by the angular
Fourier phase at any spatial point gives a Lebesgue integrable function](goal). -/
lemma phase_mul_integrable {d : ℕ} {h : Euclid d → ℂ} (hh : Integrable h volume)
    (x : Euclid d) :
    Integrable (fun xi => Complex.exp (Complex.I * (inner ℝ x xi : ℂ)) * h xi) volume := by
  apply hh.mono
  · exact (by fun_prop : Continuous (fun xi : Euclid d =>
      Complex.exp (Complex.I * (inner ℝ x xi : ℂ)))).aestronglyMeasurable.mul
        hh.aestronglyMeasurable
  · exact ae_of_all _ (fun xi => by
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul])

/-- For [a complex function on Euclidean space](hyp:h), [the angular Fourier integral of its
reflected conjugate at any spatial point equals the conjugate of its angular Fourier integral
at that point](goal). -/
lemma integral_phase_mul_star_neg {d : ℕ} (h : Euclid d → ℂ) (x : Euclid d) :
    ∫ xi, Complex.exp (Complex.I * (inner ℝ x xi : ℂ)) * star (h (-xi)) =
      star (∫ xi, Complex.exp (Complex.I * (inner ℝ x xi : ℂ)) * h xi) := by
  have h1 := integral_neg_eq_self (fun xi : Euclid d =>
    Complex.exp (Complex.I * (inner ℝ x (-xi) : ℂ)) * star (h xi)) volume
  simp only [neg_neg] at h1
  rw [h1]
  change _ = (starRingEnd ℂ) _
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with xi
  rw [map_mul, ← Complex.exp_conj]
  simp [inner_neg_right]

/-- If [a real function is Lebesgue integrable](hyp:hu) and [its angular Fourier integral
vanishes at every spatial point](hyp:h0), then [the function is zero Lebesgue almost
everywhere](goal).

The positive and negative parts define finite measures with the same characteristic function. -/
lemma real_ae_eq_zero_of_integral_phase_eq_zero {d : ℕ} (u : Euclid d → ℝ)
    (hu : Integrable u volume)
    (h0 : ∀ x : Euclid d,
      ∫ xi, Complex.exp (Complex.I * (inner ℝ x xi : ℂ)) * (u xi : ℂ) = 0) :
    u =ᵐ[volume] 0 := by
  have hun : Integrable (fun xi => -u xi) volume := hu.neg
  let P : Measure (Euclid d) := volume.withDensity (fun xi => ENNReal.ofReal (u xi))
  let N : Measure (Euclid d) := volume.withDensity (fun xi => ENNReal.ofReal (-u xi))
  have hPfin : IsFiniteMeasure P := isFiniteMeasure_withDensity_ofReal hu.2
  have hNfin : IsFiniteMeasure N := isFiniteMeasure_withDensity_ofReal hun.2
  have hpos (w : Euclid d → ℝ) (hw : Integrable w volume) :
      Integrable (fun xi => ((max (w xi) 0 : ℝ) : ℂ)) volume := hw.pos_part.ofReal
  have hchar (w : Euclid d → ℝ) (hw : Integrable w volume) (t : Euclid d) :
      charFun (volume.withDensity (fun xi => ENNReal.ofReal (w xi))) t =
        ∫ xi, Complex.exp (Complex.I * (inner ℝ t xi : ℂ)) * ((max (w xi) 0 : ℝ) : ℂ) := by
    rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul₀
      hw.aemeasurable.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    apply integral_congr_ae
    filter_upwards [] with xi
    rw [ENNReal.toReal_ofReal', Complex.real_smul, real_inner_comm, mul_comm Complex.I,
      mul_comm]
  have hPN : P = N := by
    apply Measure.ext_of_charFun
    funext t
    change charFun (volume.withDensity (fun xi => ENNReal.ofReal (u xi))) t =
      charFun (volume.withDensity (fun xi => ENNReal.ofReal (-u xi))) t
    rw [hchar u hu t, hchar (fun xi => -u xi) hun t, ← sub_eq_zero,
      ← integral_sub (phase_mul_integrable (hpos u hu) t)
        (phase_mul_integrable (hpos _ hun) t), ← h0 t]
    apply integral_congr_ae
    filter_upwards [] with xi
    have hsplit : max (u xi) 0 - max (-u xi) 0 = u xi := by
      rcases le_total 0 (u xi) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    change Complex.exp (Complex.I * (inner ℝ t xi : ℂ)) * ((max (u xi) 0 : ℝ) : ℂ) -
      Complex.exp (Complex.I * (inner ℝ t xi : ℂ)) * ((max (-u xi) 0 : ℝ) : ℂ) = _
    rw [← mul_sub, ← Complex.ofReal_sub, hsplit]
  have hae : (fun xi => ENNReal.ofReal (u xi)) =ᵐ[volume] fun xi => ENNReal.ofReal (-u xi) :=
    (withDensity_eq_iff_of_sigmaFinite hu.aemeasurable.ennreal_ofReal
      hun.aemeasurable.ennreal_ofReal).mp hPN
  filter_upwards [hae] with xi hxi
  change u xi = 0
  rcases lt_trichotomy (u xi) 0 with h | h | h
  · have h1 : ENNReal.ofReal (u xi) = 0 := ENNReal.ofReal_eq_zero.mpr h.le
    have h2 : 0 < ENNReal.ofReal (-u xi) := ENNReal.ofReal_pos.mpr (by linarith)
    rw [← hxi, h1] at h2
    exact absurd h2 (lt_irrefl _)
  · exact h
  · have h1 : ENNReal.ofReal (-u xi) = 0 := ENNReal.ofReal_eq_zero.mpr (by linarith)
    have h2 : 0 < ENNReal.ofReal (u xi) := ENNReal.ofReal_pos.mpr h
    rw [hxi, h1] at h2
    exact absurd h2 (lt_irrefl _)

/-- For [a complex function on Euclidean space](hyp:h), if [it is Lebesgue integrable](hyp:hh)
and [its angular Fourier integral vanishes at every spatial point](hyp:h0), then [it is zero
Lebesgue almost everywhere](goal). -/
lemma ae_eq_zero_of_integral_phase_eq_zero {d : ℕ} (h : Euclid d → ℂ)
    (hh : Integrable h volume)
    (h0 : ∀ x : Euclid d, ∫ xi, Complex.exp (Complex.I * (inner ℝ x xi : ℂ)) * h xi = 0) :
    h =ᵐ[volume] 0 := by
  have hstar : Integrable (fun xi => (starRingEnd ℂ) (h xi)) volume := integrable_star hh
  have hconj (x : Euclid d) :
      ∫ xi, Complex.exp (Complex.I * (inner ℝ x xi : ℂ)) * (starRingEnd ℂ) (h xi) = 0 := by
    have h2 : ∫ xi, (starRingEnd ℂ)
        (Complex.exp (Complex.I * (inner ℝ (-x) xi : ℂ)) * h xi) = 0 := by
      rw [integral_conj, h0 (-x), map_zero]
    rw [← h2]
    apply integral_congr_ae
    filter_upwards [] with xi
    rw [map_mul, ← Complex.exp_conj]
    simp [inner_neg_left]
  have hre := real_ae_eq_zero_of_integral_phase_eq_zero (fun xi => (h xi).re) hh.re (fun x => by
    have he : (fun xi => Complex.exp (Complex.I * (inner ℝ x xi : ℂ)) * (((h xi).re : ℝ) : ℂ)) =
        fun xi => (Complex.exp (Complex.I * (inner ℝ x xi : ℂ)) * h xi +
          Complex.exp (Complex.I * (inner ℝ x xi : ℂ)) * (starRingEnd ℂ) (h xi)) / 2 := by
      funext xi
      rw [Complex.re_eq_add_conj]
      ring
    rw [he, integral_div, integral_add (phase_mul_integrable hh x)
      (phase_mul_integrable hstar x), h0 x, hconj x]
    simp)
  have him := real_ae_eq_zero_of_integral_phase_eq_zero (fun xi => (h xi).im) hh.im (fun x => by
    have he : (fun xi => Complex.exp (Complex.I * (inner ℝ x xi : ℂ)) * (((h xi).im : ℝ) : ℂ)) =
        fun xi => (Complex.exp (Complex.I * (inner ℝ x xi : ℂ)) * h xi -
          Complex.exp (Complex.I * (inner ℝ x xi : ℂ)) * (starRingEnd ℂ) (h xi)) /
            (2 * Complex.I) := by
      funext xi
      rw [Complex.im_eq_sub_conj]
      ring
    rw [he, integral_div, integral_sub (phase_mul_integrable hh x)
      (phase_mul_integrable hstar x), h0 x, hconj x]
    simp)
  filter_upwards [hre, him] with xi h1 h2
  exact Complex.ext h1 h2

/-- For [a complex function on Euclidean space](hyp:h), if [it is Lebesgue integrable](hyp:hh)
and [the real part of its angular Fourier integral vanishes at every spatial point](hyp:h0),
then [its value at the negative of a frequency equals minus the conjugate of its value at that
frequency, Lebesgue almost everywhere](goal). -/
lemma ae_antihermitian_of_re_integral_phase_eq_zero {d : ℕ} (h : Euclid d → ℂ)
    (hh : Integrable h volume)
    (h0 : ∀ x : Euclid d,
      (∫ xi, Complex.exp (Complex.I * (inner ℝ x xi : ℂ)) * h xi).re = 0) :
    ∀ᵐ xi ∂(volume : Measure (Euclid d)), h (-xi) = -star (h xi) := by
  have hstar : Integrable (fun xi => star (h (-xi))) volume := integrable_star hh.comp_neg
  have hz := ae_eq_zero_of_integral_phase_eq_zero (fun xi => h xi + star (h (-xi)))
    (hh.add hstar) (fun x => by
      simp only [mul_add]
      rw [integral_add (phase_mul_integrable hh x) (phase_mul_integrable hstar x),
        integral_phase_mul_star_neg]
      apply Complex.ext <;> simp [h0 x])
  filter_upwards [hz] with xi hxi
  have h1 : star (h (-xi)) = -h xi := by
    have h2 : h xi + star (h (-xi)) = 0 := hxi
    linear_combination h2
  have h3 := congrArg star h1
  simpa using h3

/-- If [a real function is Lebesgue integrable](hyp:hm) and [the imaginary part of its angular
Fourier integral vanishes at every spatial point](hyp:h0), then [the function is even Lebesgue
almost everywhere](goal). -/
lemma ae_even_of_im_integral_phase_eq_zero {d : ℕ} (m : Euclid d → ℝ)
    (hm : Integrable m volume)
    (h0 : ∀ x : Euclid d,
      (∫ xi, Complex.exp (Complex.I * (inner ℝ x xi : ℂ)) * (m xi : ℂ)).im = 0) :
    ∀ᵐ xi ∂(volume : Measure (Euclid d)), m (-xi) = m xi := by
  have hc : Integrable (fun xi => (m xi : ℂ)) volume := hm.ofReal
  have hcn : Integrable (fun xi => (m (-xi) : ℂ)) volume := hc.comp_neg
  have hz := ae_eq_zero_of_integral_phase_eq_zero (fun xi => (m xi : ℂ) - (m (-xi) : ℂ))
    (hc.sub hcn) (fun x => by
      simp only [mul_sub]
      rw [integral_sub (phase_mul_integrable hc x) (phase_mul_integrable hcn x)]
      have h1 := integral_phase_mul_star_neg (fun xi => (m xi : ℂ)) x
      simp only [Complex.star_def, Complex.conj_ofReal] at h1
      rw [h1]
      apply Complex.ext <;> simp [h0 x])
  filter_upwards [hz] with xi hxi
  have h1 : (m xi : ℂ) = (m (-xi) : ℂ) := sub_eq_zero.mp hxi
  exact_mod_cast h1.symm

/-- If [a property holds at Lebesgue almost every frequency](hyp:hp), then [it holds at the
negative of Lebesgue almost every frequency](goal). -/
lemma ae_neg {d : ℕ} {p : Euclid d → Prop}
    (hp : ∀ᵐ xi ∂(volume : Measure (Euclid d)), p xi) :
    ∀ᵐ xi ∂(volume : Measure (Euclid d)), p (-xi) :=
  (Measure.measurePreserving_neg (volume : Measure (Euclid d))).quasiMeasurePreserving.ae hp

/-- If [a real function is odd Lebesgue almost everywhere](hyp:hQ), then [its Lebesgue integral
is zero](goal). -/
lemma integral_eq_zero_of_ae_odd {d : ℕ} (Q : Euclid d → ℝ)
    (hQ : ∀ᵐ xi ∂(volume : Measure (Euclid d)), Q (-xi) = -Q xi) :
    ∫ xi, Q xi = 0 := by
  have h1 := integral_neg_eq_self Q (volume : Measure (Euclid d))
  rw [integral_congr_ae hQ, integral_neg] at h1
  linarith

end HermitianNative

end
end Papers.CateLrNov22
