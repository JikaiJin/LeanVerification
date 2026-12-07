module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Fourier.FourierUniqueness
public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.MaternNativeRepresentation
public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.FourierHermitianEnergy
public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.Normalization
public import Mathlib.Tactic

/-! The dictionary between complex spectral functions with finite inverse-density energy and
the real coefficient pairs of the preserved feature-map representation of the native space. -/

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

variable {d : ℕ}

/-- Given [a real spectral density](hyp:m), [a pair of real coefficient functions](hyp:a), and
[a frequency](hyp:xi), [the associated complex spectral value](goal) is the density at that
frequency times the first coefficient minus the imaginary unit times the second coefficient. -/
def specOf (m : Euclid d → ℝ) (a : Euclid d → EuclideanSpace ℝ (Fin 2)) (xi : Euclid d) : ℂ :=
  (m xi : ℂ) * ((a xi 0 : ℂ) - Complex.I * (a xi 1 : ℂ))

/-- Given [a real spectral density](hyp:m), [a complex spectral function](hyp:g), and
[a frequency](hyp:xi), [the associated real coefficient pair](goal) has first coordinate equal
to the real part of the spectral function divided by the density, and second coordinate equal
to minus its imaginary part divided by the density, both evaluated at that frequency. -/
def pairOf (m : Euclid d → ℝ) (g : Euclid d → ℂ) (xi : Euclid d) : EuclideanSpace ℝ (Fin 2) :=
  ((g xi).re / m xi) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    (-(g xi).im / m xi) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- [The real part of the spectral function associated with a real coefficient pair equals the
spectral density times the first coefficient at every frequency](goal). -/
lemma specOf_re (m : Euclid d → ℝ) (a : Euclid d → EuclideanSpace ℝ (Fin 2)) (xi : Euclid d) :
    (specOf m a xi).re = m xi * a xi 0 := by
  simp [specOf]

/-- [The imaginary part of the spectral function associated with a real coefficient pair
equals minus the spectral density times the second coefficient at every frequency](goal). -/
lemma specOf_im (m : Euclid d → ℝ) (a : Euclid d → EuclideanSpace ℝ (Fin 2)) (xi : Euclid d) :
    (specOf m a xi).im = -(m xi * a xi 1) := by
  simp [specOf]

/-- [The squared modulus of the spectral function associated with a real coefficient pair
equals the squared density times the sum of the squared coefficients at every frequency](goal). -/
lemma specOf_norm_sq (m : Euclid d → ℝ) (a : Euclid d → EuclideanSpace ℝ (Fin 2))
    (xi : Euclid d) :
    ‖specOf m a xi‖ ^ 2 = (m xi) ^ 2 * ((a xi 0) ^ 2 + (a xi 1) ^ 2) := by
  rw [Complex.sq_norm, Complex.normSq_apply, specOf_re, specOf_im]
  ring

/-- If [the spectral density is nonzero at a frequency](hyp:h), then [the squared modulus of
the spectral function associated with a coefficient pair, divided by the density, equals the
density times the sum of the squared coefficients at that frequency](goal). -/
lemma specOf_energy (m : Euclid d → ℝ) (a : Euclid d → EuclideanSpace ℝ (Fin 2))
    (xi : Euclid d) (h : m xi ≠ 0) :
    ‖specOf m a xi‖ ^ 2 / m xi = m xi * ((a xi 0) ^ 2 + (a xi 1) ^ 2) := by
  rw [specOf_norm_sq]
  field_simp

/-- [The first coordinate of the real coefficient pair associated with a complex spectral
function equals its real part divided by the density at every frequency](goal). -/
lemma pairOf_zero (m : Euclid d → ℝ) (g : Euclid d → ℂ) (xi : Euclid d) :
    pairOf m g xi 0 = (g xi).re / m xi := by
  simp [pairOf]

/-- [The second coordinate of the real coefficient pair associated with a complex spectral
function equals minus its imaginary part divided by the density at every frequency](goal). -/
lemma pairOf_one (m : Euclid d → ℝ) (g : Euclid d → ℂ) (xi : Euclid d) :
    pairOf m g xi 1 = -(g xi).im / m xi := by
  simp [pairOf]

/-- If [the spectral density is nonzero at a frequency](hyp:h), then [converting a complex
spectral function to a real coefficient pair and back recovers its value at that frequency](goal). -/
lemma specOf_pairOf (m : Euclid d → ℝ) (g : Euclid d → ℂ) (xi : Euclid d) (h : m xi ≠ 0) :
    specOf m (pairOf m g) xi = g xi := by
  apply Complex.ext
  · rw [specOf_re, pairOf_zero]
    field_simp
  · rw [specOf_im, pairOf_one]
    field_simp

/-- If [the spectral density is measurable](hyp:hm) and [a complex spectral function is strongly
measurable up to a Lebesgue null set](hyp:hg), then [its associated real coefficient pair is
strongly measurable up to a Lebesgue null set](goal). -/
lemma pairOf_aestronglyMeasurable (m : Euclid d → ℝ) (hm : Measurable m) (g : Euclid d → ℂ)
    (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (pairOf m g) volume := by
  have hre : AEStronglyMeasurable (fun xi => (g xi).re / m xi) volume :=
    ((Complex.measurable_re.comp_aemeasurable hg.aemeasurable).div
      hm.aemeasurable).aestronglyMeasurable
  have him : AEStronglyMeasurable (fun xi => -(g xi).im / m xi) volume :=
    ((Complex.measurable_im.comp_aemeasurable hg.aemeasurable).neg.div
      hm.aemeasurable).aestronglyMeasurable
  exact (hre.smul_const _).add (him.smul_const _)

/-- If [the spectral density is measurable](hyp:hm) and [strictly positive at every
frequency](hyp:hp), then [any property holding almost everywhere under the spectral
measure](hyp:h) [also holds Lebesgue almost everywhere](goal). -/
lemma ae_volume_of_ae_spectral (m : Euclid d → ℝ) (hm : Measurable m) (hp : ∀ xi, 0 < m xi)
    {p : Euclid d → Prop} (h : ∀ᵐ xi ∂spectralMeasure m, p xi) :
    ∀ᵐ xi ∂(volume : Measure (Euclid d)), p xi := by
  have h1 : ∀ᵐ xi ∂((volume : Measure (Euclid d)).withDensity
      (fun xi => ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹ * m xi))), p xi := h
  rw [ae_withDensity_iff (by fun_prop)] at h1
  filter_upwards [h1] with xi hxi
  refine hxi ?_
  rw [Ne, ENNReal.ofReal_eq_zero, not_le]
  exact mul_pos (by positivity) (hp xi)

/-- If [the spectral density is measurable](hyp:hm) and [strictly positive everywhere](hyp:hp),
and a complex spectral function [is strongly measurable up to a Lebesgue null set](hyp:hg) and
[has Lebesgue integrable squared modulus divided by the density](hyp:hE), then [its associated
real coefficient pair is square integrable under the spectral measure](goal). -/
lemma pairOf_memLp (m : Euclid d → ℝ) (hm : Measurable m) (hp : ∀ xi, 0 < m xi)
    (g : Euclid d → ℂ) (hg : AEStronglyMeasurable g volume)
    (hE : Integrable (fun xi => ‖g xi‖ ^ 2 / m xi) volume) :
    MemLp (pairOf m g) 2 (spectralMeasure m) := by
  have hmeas : AEStronglyMeasurable (pairOf m g) (spectralMeasure m) :=
    (pairOf_aestronglyMeasurable m hm g hg).mono_ac (withDensity_absolutelyContinuous _ _)
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  change Integrable (fun xi => ‖pairOf m g xi‖ ^ 2) ((volume : Measure (Euclid d)).withDensity
    (fun xi => ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹ * m xi)))
  rw [integrable_withDensity_iff (by fun_prop) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply (hE.const_mul ((2 * Real.pi) ^ d)⁻¹).congr
  filter_upwards [] with xi
  have hmx := hp xi
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) hmx.le),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, pairOf_zero, pairOf_one,
    Complex.sq_norm, Complex.normSq_apply]
  field_simp

/-- [Each coordinate of the chosen representative of a coefficient pair in the spectral
square-integrable space is a measurable function of frequency](goal). -/
lemma coord_measurable (m : Euclid d → ℝ) (a : spectralSpace m) (i : Fin 2) :
    Measurable (fun xi => a xi i) :=
  ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp_stronglyMeasurable
    (Lp.stronglyMeasurable a)).measurable

/-- If [the spectral density is measurable](hyp:hm), then [the complex spectral function
associated with a coefficient pair in the spectral square-integrable space is measurable](goal). -/
lemma specOf_measurable (m : Euclid d → ℝ) (hm : Measurable m) (a : spectralSpace m) :
    Measurable (specOf m a) := by
  have h0 := coord_measurable m a 0
  have h1 := coord_measurable m a 1
  change Measurable (fun xi => (m xi : ℂ) * ((a xi 0 : ℂ) - Complex.I * (a xi 1 : ℂ)))
  exact (Complex.measurable_ofReal.comp hm).mul ((Complex.measurable_ofReal.comp h0).sub
    ((Complex.measurable_ofReal.comp h1).const_mul Complex.I))

/-- If [the spectral density is measurable](hyp:hm) and [strictly positive everywhere](hyp:hp),
then [the density times the sum of the squared coordinates of any coefficient pair in the
spectral square-integrable space is Lebesgue integrable](goal). -/
lemma weighted_coord_integrable (m : Euclid d → ℝ) (hm : Measurable m) (hp : ∀ xi, 0 < m xi)
    (a : spectralSpace m) :
    Integrable (fun xi => m xi * ((a xi 0) ^ 2 + (a xi 1) ^ 2)) volume := by
  have h2 : Integrable (fun xi => ‖a xi‖ ^ 2) ((volume : Measure (Euclid d)).withDensity
      (fun xi => ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹ * m xi))) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable a)).mp (Lp.memLp a)
  rw [integrable_withDensity_iff (by fun_prop)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))] at h2
  apply (h2.const_mul ((2 * Real.pi) ^ d)).congr
  filter_upwards [] with xi
  have hmx := hp xi
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) hmx.le),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  field_simp

/-- If [the spectral density is measurable](hyp:hm) and [strictly positive everywhere](hyp:hp),
then [the squared modulus of the spectral function associated with any coefficient pair in
the spectral square-integrable space, divided by the density, is Lebesgue integrable](goal). -/
lemma specOf_energy_integrable (m : Euclid d → ℝ) (hm : Measurable m) (hp : ∀ xi, 0 < m xi)
    (a : spectralSpace m) :
    Integrable (fun xi => ‖specOf m a xi‖ ^ 2 / m xi) volume :=
  (weighted_coord_integrable m hm hp a).congr
    (ae_of_all _ (fun xi => (specOf_energy m a xi (hp xi).ne').symm))

/-- If [the spectral density is Lebesgue integrable](hyp:hi) and [strictly positive
everywhere](hyp:hp), and a complex spectral function [is strongly measurable up to a Lebesgue
null set](hyp:hg) and [has Lebesgue integrable squared modulus divided by the density](hyp:hE),
then [the spectral function is Lebesgue integrable](goal). -/
lemma integrable_of_energy (m : Euclid d → ℝ) (hi : Integrable m volume)
    (hp : ∀ xi, 0 < m xi) (g : Euclid d → ℂ) (hg : AEStronglyMeasurable g volume)
    (hE : Integrable (fun xi => ‖g xi‖ ^ 2 / m xi) volume) :
    Integrable g volume := by
  apply (hE.add hi).mono' hg
  filter_upwards [] with xi
  have hmx := hp xi
  have h1 : ‖g xi‖ ^ 2 / m xi + m xi - ‖g xi‖ =
      (‖g xi‖ ^ 2 - ‖g xi‖ * m xi + (m xi) ^ 2) / m xi := by
    field_simp
    ring
  have h2 : 0 ≤ ‖g xi‖ ^ 2 - ‖g xi‖ * m xi + (m xi) ^ 2 := by
    nlinarith [sq_nonneg (‖g xi‖ - m xi), mul_nonneg (norm_nonneg (g xi)) hmx.le]
  have h3 := div_nonneg h2 hmx.le
  rw [← h1] at h3
  simp only [Pi.add_apply]
  linarith

/-- If [the spectral density is measurable](hyp:hm), [Lebesgue integrable](hyp:hi), and
[strictly positive everywhere](hyp:hp), then [the complex spectral function associated with any
coefficient pair in the spectral square-integrable space is Lebesgue integrable](goal). -/
lemma specOf_integrable (m : Euclid d → ℝ) (hm : Measurable m) (hi : Integrable m volume)
    (hp : ∀ xi, 0 < m xi) (a : spectralSpace m) :
    Integrable (specOf m a) volume :=
  integrable_of_energy m hi hp _ (specOf_measurable m hm a).aestronglyMeasurable
    (specOf_energy_integrable m hm hp a)

/-- If [the spectral density is measurable](hyp:hm), [Lebesgue integrable](hyp:hi), and
[strictly positive everywhere](hyp:hp), then [the inner product of a feature vector at any
spatial point with a coefficient pair equals the real part of the angular Fourier integral of
its associated spectral function at that point, multiplied by the reciprocal of two pi to the
dimension](goal). -/
lemma feature_inner_eq_re (m : Euclid d → ℝ) (hm : Measurable m) (hi : Integrable m volume)
    (hp : ∀ xi, 0 < m xi) (a : spectralSpace m) (x : Euclid d) :
    ⟪featureMap m hi (fun xi => (hp xi).le) x, a⟫_ℝ = ((2 * Real.pi) ^ d)⁻¹ *
      (∫ xi, Complex.exp (Complex.I * (inner ℝ x xi : ℂ)) * specOf m a xi).re := by
  rw [feature_inner_integral m hm hi (fun xi => (hp xi).le) a x]
  congr 1
  have hint := phase_mul_integrable (specOf_integrable m hm hi hp a) x
  rw [← RCLike.re_eq_complex_re, ← integral_re hint]
  apply integral_congr_ae
  filter_upwards [] with xi
  rw [RCLike.re_eq_complex_re, Complex.mul_re, mul_comm Complex.I,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, specOf_re, specOf_im]
  ring

/-- If [the spectral density is measurable](hyp:hm) and [strictly positive everywhere](hyp:hp),
then [the inner product of two coefficient pairs equals the Lebesgue integral of the density
times the sum of their coordinatewise products, multiplied by the reciprocal of two pi to the
dimension](goal). -/
lemma inner_eq_integral (m : Euclid d → ℝ) (hm : Measurable m) (hp : ∀ xi, 0 < m xi)
    (a b : spectralSpace m) :
    ⟪a, b⟫_ℝ = ((2 * Real.pi) ^ d)⁻¹ *
      ∫ xi, m xi * (a xi 0 * b xi 0 + a xi 1 * b xi 1) := by
  have he : (fun xi => ⟪a xi, b xi⟫_ℝ) = fun xi => a xi 0 * b xi 0 + a xi 1 * b xi 1 := by
    funext xi
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  rw [L2.inner_def, he]
  exact spectral_integral m hm (fun xi => (hp xi).le) _

/-- If [the spectral density is measurable](hyp:hm), [strictly positive everywhere](hyp:hp),
and [even Lebesgue almost everywhere](hyp:heven), and the spectral functions of two coefficient
pairs are respectively [Hermitian Lebesgue almost everywhere](hyp:ha) and [anti-Hermitian
Lebesgue almost everywhere](hyp:hb), then [the inner product of the two coefficient pairs is
zero](goal). -/
lemma inner_eq_zero_of_symmetry (m : Euclid d → ℝ) (hm : Measurable m) (hp : ∀ xi, 0 < m xi)
    (heven : ∀ᵐ xi ∂(volume : Measure (Euclid d)), m (-xi) = m xi)
    (a b : spectralSpace m)
    (ha : ∀ᵐ xi ∂(volume : Measure (Euclid d)), specOf m a (-xi) = star (specOf m a xi))
    (hb : ∀ᵐ xi ∂(volume : Measure (Euclid d)), specOf m b (-xi) = -star (specOf m b xi)) :
    ⟪a, b⟫_ℝ = 0 := by
  rw [inner_eq_integral m hm hp a b]
  have hQ (xi : Euclid d) : m xi * (a xi 0 * b xi 0 + a xi 1 * b xi 1) =
      (specOf m a xi * star (specOf m b xi)).re / m xi := by
    have hmx := hp xi
    rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, specOf_re, specOf_im,
      specOf_re, specOf_im]
    field_simp
    ring
  rw [integral_eq_zero_of_ae_odd, mul_zero]
  filter_upwards [ha, hb, heven] with xi h1 h2 h3
  rw [hQ (-xi), hQ xi, h1, h2, h3]
  simp only [Complex.star_def, map_neg, Complex.conj_conj, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.neg_re, Complex.neg_im]
  ring

end HermitianNative

end
end Papers.CateLrNov22
