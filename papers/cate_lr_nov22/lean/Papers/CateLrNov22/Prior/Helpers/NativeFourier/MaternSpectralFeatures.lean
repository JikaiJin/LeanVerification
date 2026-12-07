module

public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.Basic
public import Mathlib.Tactic
@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
namespace Papers.CateLrNov22.Prior.NativeFourier.MaternSpectralFeatures

/-- For [a spatial point](hyp:x) and [a frequency vector](hyp:ξ), the
[real Fourier feature](goal) is the two-dimensional vector consisting of the
cosine and sine of their inner product. -/
def feature {d : ℕ} (x ξ : Euclid d) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos ⟪x, ξ⟫_ℝ, Real.sin ⟪x, ξ⟫_ℝ]

/-- [The cosine-sine Fourier feature has Euclidean norm one at every spatial
point and frequency](goal). -/
lemma feature_norm {d : ℕ} (x ξ : Euclid d) : ‖feature x ξ‖ = 1 := by
  have h : ‖feature x ξ‖ ^ 2 = 1 := by
    simp [EuclideanSpace.real_norm_sq_eq, feature, Fin.sum_univ_two,
      Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (feature x ξ)]

/-- [The inner product of the Fourier features of two points at a common
frequency equals the cosine of the inner product of their difference with
that frequency](goal). -/
lemma feature_inner {d : ℕ} (x y ξ : Euclid d) :
    ⟪feature x ξ, feature y ξ⟫_ℝ = Real.cos ⟪x - y, ξ⟫_ℝ := by
  simp [PiLp.inner_apply, feature, Fin.sum_univ_two, mul_comm,
    inner_sub_left, Real.cos_sub]

/-- [At each fixed spatial point, the cosine-sine Fourier feature is continuous
as a function of frequency](goal). -/
lemma feature_continuous {d : ℕ} (x : Euclid d) : Continuous (feature x) := by
  unfold feature
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

/-- [At each spatial point, the Fourier feature is square-integrable with
respect to every finite measure on frequencies](goal). -/
lemma feature_memLp {d : ℕ} (ν : Measure (Euclid d)) [IsFiniteMeasure ν]
    (x : Euclid d) : MemLp (feature x) 2 ν := by
  exact MemLp.of_bound (feature_continuous x).aestronglyMeasurable 1
    (ae_of_all _ (fun ξ => (feature_norm x ξ).le))

/-- If [a real density is integrable](hyp:hμ) and [nonnegative everywhere](hyp:hpos),
then [weighting Lebesgue measure by that density gives a finite measure](goal). -/
lemma density_finite {d : ℕ} (μ : Euclid d → ℝ) (hμ : Integrable μ)
    (hpos : ∀ ξ, 0 ≤ μ ξ) :
    IsFiniteMeasure ((volume : Measure (Euclid d)).withDensity (fun ξ => ENNReal.ofReal (μ ξ))) := by
  apply isFiniteMeasure_withDensity
  exact (lt_top_iff_ne_top.mp ((hasFiniteIntegral_iff_ofReal (ae_of_all _ hpos)).mp hμ.hasFiniteIntegral))

/-- [Under any finite frequency measure, the square-integrable inner product
of the Fourier features of two spatial points equals the integral of the cosine
of the inner product of their difference with frequency](goal). -/
lemma lp_feature_inner {d : ℕ} (ν : Measure (Euclid d)) [IsFiniteMeasure ν]
    (x y : Euclid d) :
    ⟪(feature_memLp ν x).toLp (feature x), (feature_memLp ν y).toLp (feature y)⟫_ℝ =
      ∫ ξ, Real.cos ⟪x - y, ξ⟫_ℝ ∂ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(feature_memLp ν x).coeFn_toLp, (feature_memLp ν y).coeFn_toLp]
    with ξ hx hy
  rw [hx, hy, feature_inner]

/-- For [an integrable real spectral density](hyp:hμ), [the real part of its
inverse angular Fourier transform at a point is the density-weighted cosine
integral at that point multiplied by $(2\pi)^{-d}$](goal). -/
lemma inverse_angular_re {d : ℕ} (μ : Euclid d → ℝ) (hμ : Integrable μ)
    (x : Euclid d) :
    (inverseAngularFourier d μ x).re = ((2 * Real.pi) ^ d)⁻¹ *
      ∫ ξ, Real.cos ⟪x, ξ⟫_ℝ * μ ξ := by
  let g : Euclid d → ℂ := fun ξ =>
    Complex.exp ((⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * (μ ξ : ℂ)
  have hc : Integrable (fun ξ => (μ ξ : ℂ)) := Complex.ofRealCLM.integrable_comp hμ
  have hg : Integrable g := by
    apply hc.mono
    · exact (by fun_prop : Continuous (fun ξ : Euclid d =>
        Complex.exp ((⟪x, ξ⟫_ℝ : ℂ) * Complex.I))).aestronglyMeasurable.mul hc.aestronglyMeasurable
    · exact ae_of_all _ (fun ξ => by simp [g, Complex.norm_exp])
  have ha : (2 * Real.pi) ≠ 0 := by positivity
  have he (ξ : Euclid d) :
      2 * Real.pi * ⟪ξ, (2 * Real.pi)⁻¹ • x⟫_ℝ = ⟪x, ξ⟫_ℝ := by
    rw [inner_smul_right, real_inner_comm ξ x]
    field_simp
  unfold inverseAngularFourier
  rw [Real.fourierInv_eq']
  simp_rw [he, smul_eq_mul]
  rw [Complex.smul_re]
  change ((2 * Real.pi) ^ d)⁻¹ * (∫ ξ, g ξ).re = _
  rw [← RCLike.re_eq_complex_re, ← integral_re hg]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun ξ => by
    simp [RCLike.re_eq_complex_re, g, Complex.mul_re, Complex.exp_ofReal_mul_I_re])

/-- For a [measurable real density](hyp:hm) that is [nonnegative everywhere](hyp:hpos),
[integrating the cosine Fourier feature for a difference of two points against
the measure with that density equals integrating the cosine times the density
against Lebesgue measure](goal). -/
lemma density_cos_integral {d : ℕ} (μ : Euclid d → ℝ) (hm : Measurable μ)
    (hpos : ∀ ξ, 0 ≤ μ ξ) (x y : Euclid d) :
    (∫ ξ, Real.cos ⟪x-y, ξ⟫_ℝ
      ∂((volume : Measure (Euclid d)).withDensity (fun ξ => ENNReal.ofReal (μ ξ)))) =
      ∫ ξ, Real.cos ⟪x-y, ξ⟫_ℝ * μ ξ := by
  rw [integral_withDensity_eq_integral_toReal_smul (hm.ennreal_ofReal)
    (ae_of_all _ (fun ξ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  exact ae_of_all _ (fun ξ => by
    change (ENNReal.ofReal (μ ξ)).toReal * Real.cos ⟪x-y, ξ⟫_ℝ = _
    rw [ENNReal.toReal_ofReal (hpos ξ)]
    ring)


-- keep: Public Fourier/Sobolev interface retained for source audits and reuse.
/-- If a spectral density is [measurable](hyp:hm), [integrable](hyp:hi), and
[nonnegative everywhere](hyp:hpos), and [its inverse angular Fourier transform
equals a real kernel profile](hyp:hk), then [there is a real, two-component
square-integrable feature map under frequency measure with density
$(2\pi)^{-d}\mu$ whose inner products equal the kernel profile evaluated at
differences of spatial points](goal). -/
lemma exists_real_feature {d : ℕ} (k μ : Euclid d → ℝ)
    (hm : Measurable μ) (hi : Integrable μ) (hpos : ∀ ξ, 0 ≤ μ ξ)
    (hk : (fun x => (k x : ℂ)) = inverseAngularFourier d μ) :
    ∃ Φ : Euclid d → Lp (EuclideanSpace ℝ (Fin 2)) 2
        ((volume : Measure (Euclid d)).withDensity
          (fun ξ => ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹ * μ ξ))),
      ∀ x y, ⟪Φ x, Φ y⟫_ℝ = k (x-y) := by
  let a : ℝ := ((2 * Real.pi) ^ d)⁻¹
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let ν : Measure (Euclid d) := volume.withDensity (fun ξ => ENNReal.ofReal (a * μ ξ))
  haveI : IsFiniteMeasure ν := density_finite (fun ξ => a * μ ξ) (hi.const_mul a)
    (fun ξ => mul_nonneg ha (hpos ξ))
  refine ⟨fun x => (feature_memLp ν x).toLp (feature x), ?_⟩
  intro x y
  rw [lp_feature_inner]
  change (∫ ξ, Real.cos ⟪x-y, ξ⟫_ℝ ∂(volume.withDensity
    (fun ξ => ENNReal.ofReal (a * μ ξ)))) = _
  rw [density_cos_integral (fun ξ => a * μ ξ) (measurable_const.mul hm)
    (fun ξ => mul_nonneg ha (hpos ξ))]
  have he (ξ : Euclid d) : Real.cos ⟪x-y, ξ⟫_ℝ * (a * μ ξ) =
      a * (Real.cos ⟪x-y, ξ⟫_ℝ * μ ξ) := by ring
  rw [integral_congr_ae (ae_of_all _ he), integral_const_mul]
  have hreal : k (x-y) = (inverseAngularFourier d μ (x-y)).re := by
    have hh := congrArg Complex.re (congrFun hk (x-y))
    simpa using hh
  rw [hreal, inverse_angular_re μ hi]

end Papers.CateLrNov22.Prior.NativeFourier.MaternSpectralFeatures
