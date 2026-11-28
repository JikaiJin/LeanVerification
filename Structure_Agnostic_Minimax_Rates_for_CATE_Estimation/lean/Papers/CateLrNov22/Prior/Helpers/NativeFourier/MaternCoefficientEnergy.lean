module

public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.MaternNativeRepresentation
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
namespace Papers.CateLrNov22.Prior.NativeFourier.MaternCoefficientEnergy
open MaternNativeRepresentation

/-- The [complex amplitude](goal) of [a two-dimensional real vector](hyp:z) is its first coordinate minus the imaginary unit times its second coordinate. -/
def complexAmplitude (z : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (z 0 : ℂ) - Complex.I * (z 1 : ℂ)

/-- [The complex amplitude depends continuously on the two-dimensional real vector](goal). -/
lemma complexAmplitude_continuous : Continuous complexAmplitude := by
  unfold complexAmplitude
  fun_prop

/-- [The squared modulus of the complex amplitude equals the squared Euclidean norm of the original vector](goal). -/
lemma complexAmplitude_norm_sq (z : EuclideanSpace ℝ (Fin 2)) :
    ‖complexAmplitude z‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_two, complexAmplitude, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- [The modulus of the complex amplitude equals the Euclidean norm of the original vector](goal). -/
lemma complexAmplitude_norm (z : EuclideanSpace ℝ (Fin 2)) : ‖complexAmplitude z‖ = ‖z‖ := by
  nlinarith [complexAmplitude_norm_sq z, norm_nonneg z, norm_nonneg (complexAmplitude z)]

/-- The [frequency coefficient](goal) for [a spectral density](hyp:μ), [a square-integrable spectral coefficient vector](hyp:a), and [a frequency](hyp:ξ) is the density at that frequency times the complex amplitude of the vector there. -/
def frequency {d : ℕ} (μ : Euclid d → ℝ) (a : spectralSpace μ) (ξ : Euclid d) : ℂ :=
  (μ ξ : ℂ) * complexAmplitude (a ξ)

/-- [The squared modulus of the frequency coefficient equals the squared spectral density times the squared norm of the coefficient vector at that frequency](goal). -/
lemma frequency_norm_sq {d : ℕ} (μ : Euclid d → ℝ) (a : spectralSpace μ) (ξ : Euclid d) :
    ‖frequency μ a ξ‖ ^ 2 = (μ ξ)^2 * ‖a ξ‖ ^ 2 := by
  simp [frequency, norm_mul, mul_pow, complexAmplitude_norm, Complex.norm_real, sq_abs]

/-- If [the spectral density is measurable](hyp:hm) and [nonnegative everywhere](hyp:hp), then [a vector-valued function is integrable under the spectral measure exactly when its product with the density is integrable under Lebesgue measure](goal). -/
lemma integrable_density_iff {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Euclid d → ℝ) (hm : Measurable μ) (hp : ∀ ξ, 0 ≤ μ ξ) (g : Euclid d → F) :
    Integrable g (spectralMeasure μ) ↔ Integrable (fun ξ => μ ξ • g ξ) := by
  unfold spectralMeasure
  rw [integrable_withDensity_iff_integrable_smul'
    (show Measurable (fun ξ : Euclid d => ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹ * μ ξ)) from
      (by fun_prop)) (ae_of_all _ (fun ξ => ENNReal.ofReal_lt_top))]
  have hn : 0 ≤ ((2 * Real.pi) ^ d)⁻¹ := by positivity
  have hne : ((2 * Real.pi) ^ d)⁻¹ ≠ 0 := by positivity
  have he : (fun ξ => (ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹ * μ ξ)).toReal • g ξ) =
      (fun ξ => ((2 * Real.pi) ^ d)⁻¹ • (μ ξ • g ξ)) := by
    funext ξ
    rw [ENNReal.toReal_ofReal (mul_nonneg hn (hp ξ)), mul_smul]
  rw [he]
  exact integrable_fun_smul_iff hne _

/-- If [the spectral density is measurable](hyp:hm) and [nonnegative everywhere](hyp:hp), then [the density times the squared norm of any square-integrable spectral coefficient vector is Lebesgue integrable](goal). -/
lemma density_norm_sq_integrable {d : ℕ} (μ : Euclid d → ℝ) (hm : Measurable μ)
    (hp : ∀ ξ, 0 ≤ μ ξ) (a : spectralSpace μ) :
    Integrable (fun ξ => μ ξ * ‖a ξ‖ ^ 2) := by
  have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable a)).mp (Lp.memLp a)
  have ht := (integrable_density_iff μ hm hp (fun ξ => ‖a ξ‖ ^ 2)).mp h
  simpa only [smul_eq_mul] using ht

/-- If [the spectral density is measurable](hyp:hm) and [nonnegative everywhere](hyp:hp), then [the integral of the density times the squared coefficient norm equals $(2π)^d$ times the squared spectral-space norm](goal). -/
lemma density_norm_sq_integral {d : ℕ} (μ : Euclid d → ℝ) (hm : Measurable μ)
    (hp : ∀ ξ, 0 ≤ μ ξ) (a : spectralSpace μ) :
    (∫ ξ, μ ξ * ‖a ξ‖ ^ 2) = (2 * Real.pi) ^ d * ‖a‖ ^ 2 := by
  have hne : (2 * Real.pi) ^ d ≠ 0 := by positivity
  have hn : (∫ ξ, ‖a ξ‖ ^ 2 ∂spectralMeasure μ) = ‖a‖ ^ 2 := by
    calc
      _ = ∫ ξ, ⟪a ξ, a ξ⟫_ℝ ∂spectralMeasure μ := by
        apply integral_congr_ae
        exact ae_of_all _ (fun ξ => by change ‖a ξ‖ ^ 2 = ⟪a ξ, a ξ⟫_ℝ; rw [real_inner_self_eq_norm_sq])
      _ = ⟪a, a⟫_ℝ := (L2.inner_def a a).symm
      _ = _ := real_inner_self_eq_norm_sq a
  calc
    _ = (2 * Real.pi) ^ d * (∫ ξ, ‖a ξ‖ ^ 2 ∂spectralMeasure μ) := by
      rw [spectral_integral μ hm hp, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    _ = _ := by rw [hn]

/-- If [the spectral density is measurable](hyp:hm), then [the frequency coefficient of any square-integrable spectral coefficient vector is strongly measurable](goal). -/
lemma frequency_stronglyMeasurable {d : ℕ} (μ : Euclid d → ℝ) (hm : Measurable μ)
    (a : spectralSpace μ) : StronglyMeasurable (frequency μ a) := by
  have hmC : Measurable (fun ξ => (μ ξ : ℂ)) := by fun_prop
  exact hmC.stronglyMeasurable.mul
    (complexAmplitude_continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable a))

/-- If [the spectral density is measurable](hyp:hm), then [the associated frequency coefficient is measurable](goal). -/
lemma frequency_measurable {d : ℕ} (μ : Euclid d → ℝ) (hm : Measurable μ)
    (a : spectralSpace μ) : Measurable (frequency μ a) :=
  (frequency_stronglyMeasurable μ hm a).measurable

/-- If [the spectral density is measurable](hyp:hm), then [the associated frequency coefficient is almost everywhere strongly measurable under Lebesgue measure](goal). -/
lemma frequency_aestronglyMeasurable {d : ℕ} (μ : Euclid d → ℝ) (hm : Measurable μ)
    (a : spectralSpace μ) : AEStronglyMeasurable (frequency μ a) volume := by
  have hmC : Measurable (fun ξ => (μ ξ : ℂ)) := by fun_prop
  exact (hmC.stronglyMeasurable.mul
    (complexAmplitude_continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable a))).aestronglyMeasurable

/-- If [the spectral density is measurable](hyp:hm), [integrable](hyp:hi), and [nonnegative everywhere](hyp:hp), then [the frequency coefficient associated with any square-integrable spectral coefficient vector is Lebesgue integrable](goal). -/
lemma frequency_integrable {d : ℕ} (μ : Euclid d → ℝ) (hm : Measurable μ)
    (hi : Integrable μ) (hp : ∀ ξ, 0 ≤ μ ξ) (a : spectralSpace μ) :
    Integrable (frequency μ a) := by
  letI : IsFiniteMeasure (spectralMeasure μ) := spectralMeasure_finite μ hi hp
  have h1 : Integrable (a : Euclid d → EuclideanSpace ℝ (Fin 2)) (spectralMeasure μ) :=
    memLp_one_iff_integrable.mp ((Lp.memLp a).mono_exponent (by norm_num))
  have hA : Integrable (fun ξ => complexAmplitude (a ξ)) (spectralMeasure μ) := by
    apply h1.mono (complexAmplitude_continuous.comp_stronglyMeasurable
      (Lp.stronglyMeasurable a)).aestronglyMeasurable
    exact ae_of_all _ (fun ξ => (complexAmplitude_norm (a ξ)).le)
  have ht := (integrable_density_iff μ hm hp (fun ξ => complexAmplitude (a ξ))).mp hA
  change Integrable (fun ξ => (μ ξ : ℂ) * complexAmplitude (a ξ))
  simpa only [Complex.real_smul] using ht

/-- If [the density is bounded above by $C(1+‖ξ‖²)^{-s}$ at every frequency](hyp:hu), then [multiplying the density by $(1+‖ξ‖²)^s$ gives a value at most $C$ at every frequency](goal). -/
lemma weight_density_upper {d : ℕ} (μ : Euclid d → ℝ) (s C : ℝ)
    (hu : ∀ ξ, μ ξ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (-s)) (ξ : Euclid d) :
    (1 + ‖ξ‖ ^ 2) ^ s * μ ξ ≤ C := by
  have hw : 0 < (1 + ‖ξ‖ ^ 2) ^ s := Real.rpow_pos_of_pos (by positivity) _
  have he : (1 + ‖ξ‖ ^ 2) ^ s * (1 + ‖ξ‖ ^ 2) ^ (-s) = 1 := by
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2), mul_inv_cancel₀ hw.ne']
  calc
    _ ≤ (1 + ‖ξ‖ ^ 2) ^ s * (C * (1 + ‖ξ‖ ^ 2) ^ (-s)) :=
      mul_le_mul_of_nonneg_left (hu ξ) hw.le
    _ = C := by rw [mul_left_comm, he, mul_one]

/-- If [the density is nonnegative everywhere](hyp:hp) and [bounded above by $C(1+‖ξ‖²)^{-s}$](hyp:hu), then [the squared frequency coefficient weighted by $(1+‖ξ‖²)^s$ is at most $C$ times the density times the squared coefficient-vector norm](goal). -/
lemma weighted_pointwise_upper {d : ℕ} (μ : Euclid d → ℝ) (s C : ℝ)
    (hp : ∀ ξ, 0 ≤ μ ξ) (hu : ∀ ξ, μ ξ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (-s))
    (a : spectralSpace μ) (ξ : Euclid d) :
    (1 + ‖ξ‖ ^ 2) ^ s * ‖frequency μ a ξ‖ ^ 2 ≤ C * (μ ξ * ‖a ξ‖ ^ 2) := by
  rw [frequency_norm_sq]
  have h := mul_le_mul_of_nonneg_right (weight_density_upper μ s C hu ξ)
    (mul_nonneg (hp ξ) (sq_nonneg ‖a ξ‖))
  calc
    _ = ((1 + ‖ξ‖ ^ 2) ^ s * μ ξ) * (μ ξ * ‖a ξ‖ ^ 2) := by ring
    _ ≤ _ := h

/-- If [the density is measurable](hyp:hm), [nonnegative everywhere](hyp:hp), and [bounded above by $C(1+‖ξ‖²)^{-s}$](hyp:hu), then [the squared frequency coefficient weighted by $(1+‖ξ‖²)^s$ is Lebesgue integrable](goal). -/
lemma weighted_integrable {d : ℕ} (μ : Euclid d → ℝ) (hm : Measurable μ) (s C : ℝ)
    (hp : ∀ ξ, 0 ≤ μ ξ) (hu : ∀ ξ, μ ξ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (-s))
    (a : spectralSpace μ) :
    Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ s * ‖frequency μ a ξ‖ ^ 2) := by
  have hw : Continuous (fun ξ : Euclid d => (1 + ‖ξ‖ ^ 2) ^ s) :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const
      (fun ξ => Or.inl (ne_of_gt (by positivity : 0 < 1 + ‖ξ‖ ^ 2)))
  apply ((density_norm_sq_integrable μ hm hp a).const_mul C).mono_nonneg
    (hw.aestronglyMeasurable.mul ((frequency_aestronglyMeasurable μ hm a).norm.pow 2))
  · exact ae_of_all _ (fun ξ => mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))
  · exact ae_of_all _ (weighted_pointwise_upper μ s C hp hu a)

/-- If [the density is measurable](hyp:hm), [nonnegative everywhere](hyp:hp), and [bounded above by $C(1+‖ξ‖²)^{-s}$](hyp:hu), then [the integral of the squared frequency coefficient weighted by $(1+‖ξ‖²)^s$ is at most $C(2π)^d$ times the squared spectral-space norm](goal). -/
lemma weighted_integral_upper {d : ℕ} (μ : Euclid d → ℝ) (hm : Measurable μ) (s C : ℝ)
    (hp : ∀ ξ, 0 ≤ μ ξ) (hu : ∀ ξ, μ ξ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (-s))
    (a : spectralSpace μ) :
    (∫ ξ, (1 + ‖ξ‖ ^ 2) ^ s * ‖frequency μ a ξ‖ ^ 2) ≤ C * (2 * Real.pi) ^ d * ‖a‖ ^ 2 := by
  have h := integral_mono_ae (weighted_integrable μ hm s C hp hu a)
    ((density_norm_sq_integrable μ hm hp a).const_mul C)
    (ae_of_all _ (weighted_pointwise_upper μ s C hp hu a))
  rw [integral_const_mul, density_norm_sq_integral μ hm hp a] at h
  simpa only [mul_assoc] using h

/-- If [the density is measurable](hyp:hm), [nonnegative everywhere](hyp:hp), and [bounded above by $C(1+‖ξ‖²)^{-s}$](hyp:hu), then [the nonnegative extended integral of the squared frequency coefficient weighted by $(1+‖ξ‖²)^s$ is at most the nonnegative extended-real value of $C(2π)^d$ times the squared spectral-space norm](goal). -/
lemma weighted_lintegral_upper {d : ℕ} (μ : Euclid d → ℝ) (hm : Measurable μ) (s C : ℝ)
    (hp : ∀ ξ, 0 ≤ μ ξ) (hu : ∀ ξ, μ ξ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (-s))
    (a : spectralSpace μ) :
    (∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖frequency μ a ξ‖ₑ ^ 2) ≤
      ENNReal.ofReal (C * (2 * Real.pi) ^ d * ‖a‖ ^ 2) := by
  have he (ξ : Euclid d) : ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖frequency μ a ξ‖ₑ ^ 2 =
      ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s * ‖frequency μ a ξ‖ ^ 2) := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [lintegral_congr he, ← ofReal_integral_eq_lintegral_ofReal
    (weighted_integrable μ hm s C hp hu a)
    (ae_of_all _ (fun ξ => mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)))]
  exact ENNReal.ofReal_le_ofReal (weighted_integral_upper μ hm s C hp hu a)

end Papers.CateLrNov22.Prior.NativeFourier.MaternCoefficientEnergy
