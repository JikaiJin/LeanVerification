module

public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.RealFeatureNative
public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.MaternSpectralFeatures
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory StatLean.NonparametricStatistics RKHS
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
namespace Papers.CateLrNov22.Prior.NativeFourier.MaternNativeRepresentation

/-- For [a real spectral density μ](hyp:μ), the [spectral measure](goal) has
Lebesgue density equal to the nonnegative part of μ divided by $(2π)^d$. -/
def spectralMeasure {d : ℕ} (μ : Euclid d → ℝ) : Measure (Euclid d) :=
  volume.withDensity (fun ξ => ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹ * μ ξ))

/-- For [a real spectral density μ](hyp:μ), the [spectral coefficient space](goal)
consists of square-integrable pairs of real functions under its spectral measure. -/
abbrev spectralSpace {d : ℕ} (μ : Euclid d → ℝ) :=
  Lp (EuclideanSpace ℝ (Fin 2)) 2 (spectralMeasure μ)

/-- If [μ is integrable](hyp:hi) and [nonnegative everywhere](hyp:hp),
[its spectral measure is finite](goal). -/
lemma spectralMeasure_finite {d : ℕ} (μ : Euclid d → ℝ)
    (hi : Integrable μ) (hp : ∀ ξ, 0 ≤ μ ξ) : IsFiniteMeasure (spectralMeasure μ) := by
  apply MaternSpectralFeatures.density_finite
  · exact hi.const_mul _
  · intro ξ
    exact mul_nonneg (by positivity) (hp ξ)

/-- For [a spectral density μ](hyp:μ) that is [integrable](hyp:hi) and
[nonnegative](hyp:hp), the [feature vector at a location x](goal) is obtained by
[using finiteness of the spectral measure](step:1) and [taking the square-integrable
equivalence class of the cosine and sine of the inner product](step:2) of
[the location x](hyp:x) with frequency. -/
def featureMap {d : ℕ} (μ : Euclid d → ℝ) (hi : Integrable μ) (hp : ∀ ξ, 0 ≤ μ ξ)
    (x : Euclid d) : spectralSpace μ := by
  letI : IsFiniteMeasure (spectralMeasure μ) := spectralMeasure_finite μ hi hp
  exact (MaternSpectralFeatures.feature_memLp (spectralMeasure μ) x).toLp
    (MaternSpectralFeatures.feature x)

/-- If [μ is integrable](hyp:hi) and [nonnegative](hyp:hp),
[the feature vector at x agrees with its cosine and sine formula almost everywhere
under the spectral measure](goal). -/
lemma featureMap_ae {d : ℕ} (μ : Euclid d → ℝ) (hi : Integrable μ)
    (hp : ∀ ξ, 0 ≤ μ ξ) (x : Euclid d) :
    (featureMap μ hi hp x : Euclid d → EuclideanSpace ℝ (Fin 2)) =ᵐ[spectralMeasure μ]
      MaternSpectralFeatures.feature x := by
  letI : IsFiniteMeasure (spectralMeasure μ) := spectralMeasure_finite μ hi hp
  exact (MaternSpectralFeatures.feature_memLp (spectralMeasure μ) x).coeFn_toLp

/-- If [μ is measurable](hyp:hm), [integrable](hyp:hi), and
[nonnegative](hyp:hp), and [k is its inverse angular Fourier transform](hyp:hk),
[the inner product of the feature vectors at x and y equals k evaluated at x − y](goal). -/
lemma featureMap_kernel {d : ℕ} (k μ : Euclid d → ℝ) (hm : Measurable μ)
    (hi : Integrable μ) (hp : ∀ ξ, 0 ≤ μ ξ)
    (hk : (fun x => (k x : ℂ)) = inverseAngularFourier d μ) (x y : Euclid d) :
    ⟪featureMap μ hi hp x, featureMap μ hi hp y⟫_ℝ = k (x-y) := by
  let a : ℝ := ((2 * Real.pi) ^ d)⁻¹
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let ν : Measure (Euclid d) := spectralMeasure μ
  letI : IsFiniteMeasure ν := spectralMeasure_finite μ hi hp
  change ⟪(MaternSpectralFeatures.feature_memLp ν x).toLp (MaternSpectralFeatures.feature x),
    (MaternSpectralFeatures.feature_memLp ν y).toLp (MaternSpectralFeatures.feature y)⟫_ℝ = _
  rw [MaternSpectralFeatures.lp_feature_inner]
  change (∫ ξ, Real.cos ⟪x-y, ξ⟫_ℝ ∂(volume.withDensity
    (fun ξ => ENNReal.ofReal (a * μ ξ)))) = _
  rw [MaternSpectralFeatures.density_cos_integral (fun ξ => a * μ ξ) (measurable_const.mul hm)
    (fun ξ => mul_nonneg ha (hp ξ))]
  have he (ξ : Euclid d) : Real.cos ⟪x-y, ξ⟫_ℝ * (a * μ ξ) =
      a * (Real.cos ⟪x-y, ξ⟫_ℝ * μ ξ) := by ring
  rw [integral_congr_ae (ae_of_all _ he), integral_const_mul]
  have hreal : k (x-y) = (inverseAngularFourier d μ (x-y)).re := by
    have hh := congrArg Complex.re (congrFun hk (x-y))
    simpa using hh
  rw [hreal, MaternSpectralFeatures.inverse_angular_re μ hi]

/-- [The inner product of the cosine-sine feature at location x and frequency ξ
with a real pair z is the cosine times its first coordinate plus the sine times
its second coordinate](goal). -/
lemma raw_feature_inner {d : ℕ} (x ξ : Euclid d) (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪MaternSpectralFeatures.feature x ξ, z⟫_ℝ =
      Real.cos ⟪x, ξ⟫_ℝ * z 0 + Real.sin ⟪x, ξ⟫_ℝ * z 1 := by
  simp [MaternSpectralFeatures.feature, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- If [μ is measurable](hyp:hm), [integrable](hyp:hi), and
[nonnegative](hyp:hp), [the inner product of the feature vector at x with a
coefficient vector a is the Lebesgue integral of μ times the cosine-sine
combination of a's coordinates, divided by $(2π)^d$](goal). -/
lemma feature_inner_integral {d : ℕ} (μ : Euclid d → ℝ) (hm : Measurable μ)
    (hi : Integrable μ) (hp : ∀ ξ, 0 ≤ μ ξ) (a : spectralSpace μ) (x : Euclid d) :
    ⟪featureMap μ hi hp x, a⟫_ℝ = ((2 * Real.pi) ^ d)⁻¹ *
      ∫ ξ, μ ξ * (Real.cos ⟪x, ξ⟫_ℝ * a ξ 0 + Real.sin ⟪x, ξ⟫_ℝ * a ξ 1) := by
  let g : Euclid d → ℝ := fun ξ =>
    Real.cos ⟪x, ξ⟫_ℝ * a ξ 0 + Real.sin ⟪x, ξ⟫_ℝ * a ξ 1
  have he : (∫ ξ, ⟪(featureMap μ hi hp x) ξ, a ξ⟫_ℝ ∂spectralMeasure μ) =
      ∫ ξ, g ξ ∂spectralMeasure μ := by
    apply integral_congr_ae
    filter_upwards [featureMap_ae μ hi hp x] with ξ hξ
    change ⟪(featureMap μ hi hp x) ξ, a ξ⟫_ℝ = g ξ
    rw [hξ, raw_feature_inner]
  rw [L2.inner_def, he]
  change (∫ ξ, g ξ ∂volume.withDensity
    (fun ξ => ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹ * μ ξ))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (show Measurable (fun ξ : Euclid d => ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹ * μ ξ)) from
      (by fun_prop)) (ae_of_all _ (fun ξ => ENNReal.ofReal_lt_top))]
  have hn : 0 ≤ ((2 * Real.pi) ^ d)⁻¹ := by positivity
  have hg (ξ : Euclid d) :
      (ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹ * μ ξ)).toReal • g ξ =
        ((2 * Real.pi) ^ d)⁻¹ * (μ ξ * g ξ) := by
    rw [ENNReal.toReal_ofReal (mul_nonneg hn (hp ξ)), smul_eq_mul]
    ring
  rw [integral_congr_ae (ae_of_all _ hg), integral_const_mul]

/-- If [μ is measurable](hyp:hm) and [nonnegative](hyp:hp),
[integrating g under the spectral measure equals the Lebesgue integral of μg
divided by $(2π)^d$](goal). -/
lemma spectral_integral {d : ℕ} (μ : Euclid d → ℝ) (hm : Measurable μ)
    (hp : ∀ ξ, 0 ≤ μ ξ) (g : Euclid d → ℝ) :
    (∫ ξ, g ξ ∂spectralMeasure μ) = ((2 * Real.pi) ^ d)⁻¹ * ∫ ξ, μ ξ * g ξ := by
  change (∫ ξ, g ξ ∂volume.withDensity
    (fun ξ => ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹ * μ ξ))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (show Measurable (fun ξ : Euclid d => ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹ * μ ξ)) from
      (by fun_prop)) (ae_of_all _ (fun ξ => ENNReal.ofReal_lt_top))]
  have hn : 0 ≤ ((2 * Real.pi) ^ d)⁻¹ := by positivity
  have hg (ξ : Euclid d) :
      (ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹ * μ ξ)).toReal • g ξ =
        ((2 * Real.pi) ^ d)⁻¹ * (μ ξ * g ξ) := by
    rw [ENNReal.toReal_ofReal (mul_nonneg hn (hp ξ)), smul_eq_mul]
    ring
  rw [integral_congr_ae (ae_of_all _ hg), integral_const_mul]

/-- If [μ is measurable](hyp:hm) and [nonnegative](hyp:hp),
[the squared norm of a spectral coefficient vector is the Lebesgue integral of μ
times the sum of its squared coordinates, divided by $(2π)^d$](goal). -/
lemma norm_sq_integral {d : ℕ} (μ : Euclid d → ℝ) (hm : Measurable μ)
    (hp : ∀ ξ, 0 ≤ μ ξ) (a : spectralSpace μ) :
    ‖a‖ ^ 2 = ((2 * Real.pi) ^ d)⁻¹ * ∫ ξ, μ ξ * ((a ξ 0)^2 + (a ξ 1)^2) := by
  calc
    _ = ∫ ξ, ⟪a ξ, a ξ⟫_ℝ ∂spectralMeasure μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    _ = ∫ ξ, ((a ξ 0)^2 + (a ξ 1)^2) ∂spectralMeasure μ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun ξ => by
        change ⟪a ξ, a ξ⟫_ℝ = (a ξ 0)^2 + (a ξ 1)^2
        rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
        simp [Fin.sum_univ_two])
    _ = _ := spectral_integral μ hm hp _

variable {d : ℕ} (k μ : Euclid d → ℝ)
  [Fact (IsKernelFun (fun x y : Euclid d => k (x-y)))]
  (hm : Measurable μ) (hi : Integrable μ) (hp : ∀ ξ, 0 ≤ μ ξ)
  (hk : (fun x => (k x : ℂ)) = inverseAngularFourier d μ)

/-- For [a translation-invariant kernel k](hyp:k) and [a spectral density μ](hyp:μ)
that is [measurable](hyp:hm), [integrable](hyp:hi), and [nonnegative](hyp:hp),
with [k equal to its inverse angular Fourier transform](hyp:hk), the
[native-space isometry](goal) identifies the kernel's real reproducing kernel
Hilbert space with the closed span of its spectral feature vectors. -/
def nativeIsometry : OfScalarKernel ℝ (fun x y : Euclid d => k (x-y)) ≃ₗᵢ[ℝ]
    RealFeatureNative.featureSpan (featureMap μ hi hp) :=
  RealFeatureNative.featureIsometry (featureMap μ hi hp) (fun x y => k (x-y))
    (featureMap_kernel k μ hm hi hp hk)

/-- If μ is measurable, integrable, and nonnegative,
and k is its inverse angular Fourier transform, then for [a native-space function F](hyp:F), [pairing the feature
vector at x with the isometric image of F recovers F at x](goal). -/
lemma nativeIsometry_apply (F : OfScalarKernel ℝ (fun x y : Euclid d => k (x-y)))
    (x : Euclid d) :
    ⟪featureMap μ hi hp x, (nativeIsometry k μ hm hi hp hk F : spectralSpace μ)⟫_ℝ = F x :=
  RealFeatureNative.featureIsometry_apply (featureMap μ hi hp) (fun x y => k (x-y))
    (featureMap_kernel k μ hm hi hp hk) F x

/-- For [a kernel k](hyp:k), [a spectral density μ](hyp:μ) that is
[measurable](hyp:hm), [integrable](hyp:hi), and [nonnegative](hyp:hp), with
[k equal to its inverse angular Fourier transform](hyp:hk), the
[spectral coefficients](goal) of [a native-space function F](hyp:F) are its image
under the native-space isometry, viewed in the spectral coefficient space. -/
def coeff (F : OfScalarKernel ℝ (fun x y : Euclid d => k (x-y))) : spectralSpace μ :=
  (nativeIsometry k μ hm hi hp hk F : RealFeatureNative.featureSpan (featureMap μ hi hp))

/-- If μ is measurable, integrable, and nonnegative,
and k is its inverse angular Fourier transform, then for [a native-space function F](hyp:F), [the spectral
coefficients of F have exactly its native-space norm](goal). -/
lemma coeff_norm (F : OfScalarKernel ℝ (fun x y : Euclid d => k (x-y))) :
    ‖coeff k μ hm hi hp hk F‖ = ‖F‖ := (nativeIsometry k μ hm hi hp hk).norm_map F

/-- If μ is measurable, integrable, and nonnegative,
and k is its inverse angular Fourier transform, then for [a native-space function F](hyp:F), [the inner product
of the feature vector at x with F's spectral coefficients equals F at x](goal). -/
lemma coeff_apply (F : OfScalarKernel ℝ (fun x y : Euclid d => k (x-y))) (x : Euclid d) :
    ⟪featureMap μ hi hp x, coeff k μ hm hi hp hk F⟫_ℝ = F x :=
  nativeIsometry_apply k μ hm hi hp hk F x

/-- For [a kernel k](hyp:k) and [a spectral density μ](hyp:μ) that is
[measurable](hyp:hm), [integrable](hyp:hi), and [nonnegative](hyp:hp), with
[k equal to its inverse angular Fourier transform](hyp:hk), the
[native-space realization](goal) of [a spectral coefficient vector a](hyp:a)
is the function obtained by pairing a with each spectral feature vector. -/
def realize (a : spectralSpace μ) : OfScalarKernel ℝ (fun x y : Euclid d => k (x-y)) :=
  RealFeatureNative.realize (featureMap μ hi hp) (fun x y => k (x-y))
    (featureMap_kernel k μ hm hi hp hk) a

/-- If μ is measurable, integrable, and nonnegative,
and k is its inverse angular Fourier transform, [the realization of a
at x equals the inner product of the feature vector at x with a](goal). -/
lemma realize_apply (a : spectralSpace μ) (x : Euclid d) :
    realize k μ hm hi hp hk a x = ⟪featureMap μ hi hp x, a⟫_ℝ :=
  RealFeatureNative.realize_apply (featureMap μ hi hp) (fun x y => k (x-y))
    (featureMap_kernel k μ hm hi hp hk) a x

/-- If μ is measurable, integrable, and nonnegative,
and k is its inverse angular Fourier transform, [the native-space norm
of the realization of a is at most the spectral norm of a](goal). -/
lemma realize_norm_le (a : spectralSpace μ) : ‖realize k μ hm hi hp hk a‖ ≤ ‖a‖ :=
  RealFeatureNative.realize_norm_le (featureMap μ hi hp) (fun x y => k (x-y))
    (featureMap_kernel k μ hm hi hp hk) a

-- keep: Public Fourier/Sobolev interface retained for source audits and reuse.
/-- If μ is measurable, integrable, and nonnegative,
and k is its inverse angular Fourier transform, then for [a native-space function F](hyp:F), [F at x equals the
Lebesgue integral of μ times the cosine-sine combination of F's spectral
coefficients, divided by $(2π)^d$](goal). -/
lemma coeff_integral (F : OfScalarKernel ℝ (fun x y : Euclid d => k (x-y))) (x : Euclid d) :
    F x = ((2 * Real.pi) ^ d)⁻¹ *
      ∫ ξ, μ ξ * (Real.cos ⟪x, ξ⟫_ℝ * coeff k μ hm hi hp hk F ξ 0 +
        Real.sin ⟪x, ξ⟫_ℝ * coeff k μ hm hi hp hk F ξ 1) := by
  rw [← coeff_apply k μ hm hi hp hk F x]
  exact feature_inner_integral μ hm hi hp (coeff k μ hm hi hp hk F) x

-- keep: Public Fourier/Sobolev interface retained for source audits and reuse.
/-- If μ is measurable, integrable, and nonnegative,
and k is its inverse angular Fourier transform, [the realization of a
at x is the Lebesgue integral of μ times the cosine-sine combination of a's
coordinates, divided by $(2π)^d$](goal). -/
lemma realize_integral (a : spectralSpace μ) (x : Euclid d) :
    realize k μ hm hi hp hk a x = ((2 * Real.pi) ^ d)⁻¹ *
      ∫ ξ, μ ξ * (Real.cos ⟪x, ξ⟫_ℝ * a ξ 0 + Real.sin ⟪x, ξ⟫_ℝ * a ξ 1) := by
  rw [realize_apply]
  exact feature_inner_integral μ hm hi hp a x

-- keep: Public Fourier/Sobolev interface retained for source audits and reuse.
/-- If μ is measurable, integrable, and nonnegative,
and k is its inverse angular Fourier transform, then for [a native-space function F](hyp:F), [the squared
native-space norm of F equals the Lebesgue integral of μ times the sum of its
squared spectral coefficients, divided by $(2π)^d$](goal). -/
lemma coeff_norm_sq_integral (F : OfScalarKernel ℝ (fun x y : Euclid d => k (x-y))) :
    ‖F‖ ^ 2 = ((2 * Real.pi) ^ d)⁻¹ *
      ∫ ξ, μ ξ * ((coeff k μ hm hi hp hk F ξ 0)^2 + (coeff k μ hm hi hp hk F ξ 1)^2) := by
  rw [← coeff_norm k μ hm hi hp hk F]
  exact norm_sq_integral μ hm hp (coeff k μ hm hi hp hk F)

end Papers.CateLrNov22.Prior.NativeFourier.MaternNativeRepresentation
