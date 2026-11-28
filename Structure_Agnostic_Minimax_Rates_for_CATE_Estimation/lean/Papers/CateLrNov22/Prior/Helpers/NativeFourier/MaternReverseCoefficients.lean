module

public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.MaternCoefficientEnergy
public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.SpectralReciprocal
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
namespace Papers.CateLrNov22.Prior.NativeFourier.MaternReverseCoefficients
open MaternNativeRepresentation

/-- For [a real density μ](hyp:μ), [a complex frequency function θ](hyp:θ), and
[a frequency ξ](hyp:ξ), the [real coefficient pair](goal) has coordinates given
by the real part of θ divided by μ and the negative imaginary part of θ divided
by μ, both evaluated at ξ. -/
def vector {d : ℕ} (μ : Euclid d → ℝ) (θ : Euclid d → ℂ) (ξ : Euclid d) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(θ ξ).re / μ ξ, -(θ ξ).im / μ ξ]

/-- If [μ is measurable](hyp:hm) and [θ is measurable](hyp:hθ),
[their real coefficient pair is a measurable function of frequency](goal). -/
lemma vector_measurable {d : ℕ} (μ : Euclid d → ℝ) (hm : Measurable μ)
    (θ : Euclid d → ℂ) (hθ : Measurable θ) : Measurable (vector μ θ) := by
  unfold vector
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp
  apply measurable_pi_lambda
  intro i
  fin_cases i <;> simp <;> fun_prop

/-- [The squared Euclidean norm of the real coefficient pair at ξ equals the
squared complex magnitude of θ at ξ divided by the square of μ at ξ](goal). -/
lemma vector_norm_sq {d : ℕ} (μ : Euclid d → ℝ) (θ : Euclid d → ℂ) (ξ : Euclid d) :
    ‖vector μ θ ξ‖ ^ 2 = ‖θ ξ‖ ^ 2 / (μ ξ)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [vector, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply, div_pow]
  ring

/-- If [c is positive](hyp:hc) and [μ is bounded below by
$c(1+‖ξ‖^2)^{-s}$ at every frequency](hyp:hl), [μ is strictly positive at ξ](goal). -/
lemma density_positive {d : ℕ} (μ : Euclid d → ℝ) (s c : ℝ) (hc : 0 < c)
    (hl : ∀ ξ, c * (1 + ‖ξ‖ ^ 2) ^ (-s) ≤ μ ξ) (ξ : Euclid d) : 0 < μ ξ :=
  (mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)).trans_le (hl ξ)

/-- If [μ is positive at ξ](hyp:hp), [μ at ξ times the squared norm of the
real coefficient pair equals the squared magnitude of θ at ξ divided by μ at ξ](goal). -/
lemma density_vector_norm_sq {d : ℕ} (μ : Euclid d → ℝ) (θ : Euclid d → ℂ)
    (ξ : Euclid d) (hp : 0 < μ ξ) :
    μ ξ * ‖vector μ θ ξ‖ ^ 2 = ‖θ ξ‖ ^ 2 / μ ξ := by
  rw [vector_norm_sq]
  field_simp [hp.ne'] <;> ring

/-- If [c is positive](hyp:hc) and [μ is bounded below by
$c(1+‖ξ‖^2)^{-s}$](hyp:hl), [μ times the squared norm of the real coefficient
pair at ξ is at most $(1+‖ξ‖^2)^s$ times the squared magnitude of θ at ξ,
divided by c](goal). -/
lemma density_vector_upper {d : ℕ} (μ : Euclid d → ℝ) (θ : Euclid d → ℂ)
    (s c : ℝ) (hc : 0 < c) (hl : ∀ ξ, c * (1 + ‖ξ‖ ^ 2) ^ (-s) ≤ μ ξ)
    (ξ : Euclid d) :
    μ ξ * ‖vector μ θ ξ‖ ^ 2 ≤ c⁻¹ * ((1 + ‖ξ‖ ^ 2) ^ s * ‖θ ξ‖ ^ 2) := by
  rw [density_vector_norm_sq μ θ ξ (density_positive μ s c hc hl ξ), div_eq_mul_inv]
  calc
    _ ≤ ‖θ ξ‖ ^ 2 * (c⁻¹ * (1 + ‖ξ‖ ^ 2) ^ s) :=
      mul_le_mul_of_nonneg_left (TIPacketSpectralBound.inverse_spectral ‖ξ‖ s c (μ ξ) hc (hl ξ))
        (sq_nonneg ‖θ ξ‖)
    _ = _ := by ring

/-- If [μ is measurable](hyp:hm), [θ is measurable](hyp:hθ),
[c is positive](hyp:hc), [μ is bounded below by $c(1+‖ξ‖^2)^{-s}$](hyp:hl),
and [$(1+‖ξ‖^2)^s$ times the squared magnitude of θ is integrable](hyp:hI),
[μ times the squared norm of the real coefficient pair is integrable](goal). -/
lemma density_vector_integrable {d : ℕ} (μ : Euclid d → ℝ) (hm : Measurable μ)
    (θ : Euclid d → ℂ) (hθ : Measurable θ) (s c : ℝ) (hc : 0 < c)
    (hl : ∀ ξ, c * (1 + ‖ξ‖ ^ 2) ^ (-s) ≤ μ ξ)
    (hI : Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ s * ‖θ ξ‖ ^ 2)) :
    Integrable (fun ξ => μ ξ * ‖vector μ θ ξ‖ ^ 2) := by
  apply (hI.const_mul c⁻¹).mono_nonneg
    (hm.aestronglyMeasurable.mul ((vector_measurable μ hm θ hθ).aestronglyMeasurable.norm.pow 2))
  · exact ae_of_all _ (fun ξ => mul_nonneg (density_positive μ s c hc hl ξ).le (sq_nonneg _))
  · exact ae_of_all _ (density_vector_upper μ θ s c hc hl)

/-- If [μ is measurable](hyp:hm), [θ is measurable](hyp:hθ),
[c is positive](hyp:hc), [μ is bounded below by $c(1+‖ξ‖^2)^{-s}$](hyp:hl),
and [$(1+‖ξ‖^2)^s$ times the squared magnitude of θ is integrable](hyp:hI),
[the real coefficient pair is square-integrable under the spectral measure of μ](goal). -/
lemma vector_memLp {d : ℕ} (μ : Euclid d → ℝ) (hm : Measurable μ)
    (θ : Euclid d → ℂ) (hθ : Measurable θ) (s c : ℝ) (hc : 0 < c)
    (hl : ∀ ξ, c * (1 + ‖ξ‖ ^ 2) ^ (-s) ≤ μ ξ)
    (hI : Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ s * ‖θ ξ‖ ^ 2)) :
    MemLp (vector μ θ) 2 (spectralMeasure μ) := by
  apply (memLp_two_iff_integrable_sq_norm
    (vector_measurable μ hm θ hθ).aestronglyMeasurable).mpr
  apply (MaternCoefficientEnergy.integrable_density_iff μ hm
    (fun ξ => (density_positive μ s c hc hl ξ).le) (fun ξ => ‖vector μ θ ξ‖ ^ 2)).mpr
  simpa only [smul_eq_mul] using density_vector_integrable μ hm θ hθ s c hc hl hI

/-- For [a density μ](hyp:μ) that is [measurable](hyp:hm),
[a complex frequency function θ](hyp:θ) that is [measurable](hyp:hθ),
[an order s](hyp:s), and [a constant c](hyp:c) that is [positive](hyp:hc),
assume [μ is bounded below by $c(1+‖ξ‖^2)^{-s}$](hyp:hl) and
[$(1+‖ξ‖^2)^s$ times the squared magnitude of θ is integrable](hyp:hI).
The [spectral coefficients](goal) are the square-integrable equivalence class
of the pair consisting of the real part of θ divided by μ and the negative
imaginary part of θ divided by μ. -/
def coefficients {d : ℕ} (μ : Euclid d → ℝ) (hm : Measurable μ)
    (θ : Euclid d → ℂ) (hθ : Measurable θ) (s c : ℝ) (hc : 0 < c)
    (hl : ∀ ξ, c * (1 + ‖ξ‖ ^ 2) ^ (-s) ≤ μ ξ)
    (hI : Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ s * ‖θ ξ‖ ^ 2)) : spectralSpace μ :=
  (vector_memLp μ hm θ hθ s c hc hl hI).toLp (vector μ θ)

/-- If [μ is measurable](hyp:hm), [θ is measurable](hyp:hθ),
[c is positive](hyp:hc), [μ is bounded below by $c(1+‖ξ‖^2)^{-s}$](hyp:hl),
and [$(1+‖ξ‖^2)^s$ times the squared magnitude of θ is integrable](hyp:hI),
[the spectral coefficients agree with the real coefficient pair almost
everywhere under the spectral measure of μ](goal). -/
lemma coefficients_ae {d : ℕ} (μ : Euclid d → ℝ) (hm : Measurable μ)
    (θ : Euclid d → ℂ) (hθ : Measurable θ) (s c : ℝ) (hc : 0 < c)
    (hl : ∀ ξ, c * (1 + ‖ξ‖ ^ 2) ^ (-s) ≤ μ ξ)
    (hI : Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ s * ‖θ ξ‖ ^ 2)) :
    (coefficients μ hm θ hθ s c hc hl hI : Euclid d → EuclideanSpace ℝ (Fin 2)) =ᵐ[spectralMeasure μ]
      vector μ θ := (vector_memLp μ hm θ hθ s c hc hl hI).coeFn_toLp

/-- If [μ is measurable](hyp:hm), [θ is measurable](hyp:hθ),
[c is positive](hyp:hc), [μ is bounded below by $c(1+‖ξ‖^2)^{-s}$](hyp:hl),
and [$(1+‖ξ‖^2)^s$ times the squared magnitude of θ is integrable](hyp:hI),
[the squared norm of the spectral coefficients is at most the integral of that
weighted squared magnitude divided by $(2π)^d c$](goal). -/
lemma coefficients_norm_sq_upper {d : ℕ} (μ : Euclid d → ℝ) (hm : Measurable μ)
    (θ : Euclid d → ℂ) (hθ : Measurable θ) (s c : ℝ) (hc : 0 < c)
    (hl : ∀ ξ, c * (1 + ‖ξ‖ ^ 2) ^ (-s) ≤ μ ξ)
    (hI : Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ s * ‖θ ξ‖ ^ 2)) :
    ‖coefficients μ hm θ hθ s c hc hl hI‖ ^ 2 ≤
      ((2 * Real.pi) ^ d)⁻¹ * c⁻¹ * (∫ ξ, (1 + ‖ξ‖ ^ 2) ^ s * ‖θ ξ‖ ^ 2) := by
  let a := coefficients μ hm θ hθ s c hc hl hI
  have hp : ∀ ξ, 0 ≤ μ ξ := fun ξ => (density_positive μ s c hc hl ξ).le
  have hnorm : ‖a‖ ^ 2 = ∫ ξ, ‖vector μ θ ξ‖ ^ 2 ∂spectralMeasure μ := by
    calc
      _ = ∫ ξ, ⟪a ξ, a ξ⟫_ℝ ∂spectralMeasure μ := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [coefficients_ae μ hm θ hθ s c hc hl hI] with ξ hx
        change ⟪a ξ, a ξ⟫_ℝ = ‖vector μ θ ξ‖ ^ 2
        rw [hx, real_inner_self_eq_norm_sq]
  have hupper : (∫ ξ, μ ξ * ‖vector μ θ ξ‖ ^ 2) ≤
      c⁻¹ * (∫ ξ, (1 + ‖ξ‖ ^ 2) ^ s * ‖θ ξ‖ ^ 2) := by
    have h := integral_mono_ae (density_vector_integrable μ hm θ hθ s c hc hl hI)
      (hI.const_mul c⁻¹) (ae_of_all _ (density_vector_upper μ θ s c hc hl))
    simpa only [integral_const_mul] using h
  calc
    _ = ((2 * Real.pi) ^ d)⁻¹ * (∫ ξ, μ ξ * ‖vector μ θ ξ‖ ^ 2) :=
      hnorm.trans (spectral_integral μ hm hp _)
    _ ≤ ((2 * Real.pi) ^ d)⁻¹ * (c⁻¹ * (∫ ξ, (1 + ‖ξ‖ ^ 2) ^ s * ‖θ ξ‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hupper (by positivity)
    _ = _ := by ring

end Papers.CateLrNov22.Prior.NativeFourier.MaternReverseCoefficients
