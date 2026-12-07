module

public import Papers.CateLrNov22.Prior.Helpers.CubePolynomialFourier
public import Papers.CateLrNov22.Prior.Helpers.SobolevAveragingIntegral
public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.MaternNativeRepresentation

/-! The centered cube average has a square-integrable spectral remainder
with the exact fractional Sobolev scaling. -/

public section

namespace Papers.CateLrNov22.Prior.CubePolynomialAverage

open MeasureTheory
open scoped BigOperators

noncomputable section

/-- [The centered polynomial Fourier average at any fixed cube point and real
scale is continuous as a function of the Euclidean frequency](goal). -/
@[fun_prop] theorem continuous_centeredFourierAverage_frequency (d m : ℕ)
    (eps : ℝ) (x : Cube d) :
    Continuous (fun xi : Euclid d =>
      centeredFourierAverage d m (fun i => eps * xi i) x) := by
  have hc : Continuous (Function.uncurry (fun (xi : Euclid d) (y : Cube d) =>
      (evaluationKernel d m x y : ℂ) *
        Complex.exp (centeredLinearPhase d (fun i => eps * xi i) x y))) := by
    unfold Function.uncurry centeredLinearPhase
    exact ((Complex.continuous_ofReal.comp
      (continuous_evaluationKernel d m x)).comp continuous_snd).mul (by fun_prop)
  simpa only [Measure.restrict_univ, centeredFourierAverage] using
    (continuous_parametric_integral_of_continuous
      (μ := cubeMeasure d) hc isCompact_univ)

/-- [The sum of the absolute coordinates of any d-dimensional frequency vector
is at most $d+1$ times its Euclidean norm](goal). -/
theorem sum_abs_frequency_le (d : ℕ) (xi : Euclid d) :
    (∑ i : Fin d, |xi i|) ≤ ((d : ℝ) + 1) * ‖xi‖ := by
  calc
    _ ≤ ∑ _i : Fin d, ‖xi‖ := Finset.sum_le_sum (fun i _ => by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le xi i)
    _ = (d : ℝ) * ‖xi‖ := by simp
    _ ≤ _ := by nlinarith [norm_nonneg xi]

/-- If [the scale is nonnegative](hyp:heps), then [the squared modulus of the
centered polynomial Fourier average minus one is at most
$(((m+1)^{2d}+1)e)^2$ times the minimum of one and
$(\varepsilon(d+1)\|\xi\|)^{2(m+1)}$, uniformly over cube centers](goal). -/
theorem centeredFourierAverage_remainder_sq_le (d m : ℕ) (eps : ℝ)
    (heps : 0 ≤ eps) (x : Cube d) (xi : Euclid d) :
    ‖centeredFourierAverage d m (fun i => eps * xi i) x - 1‖ ^ 2 ≤
      (((((m : ℝ) + 1) ^ d) ^ 2 + 1) * Real.exp 1) ^ 2 *
        min 1 ((eps * ((d : ℝ) + 1) * ‖xi‖) ^ (2 * (m + 1))) := by
  let A : ℝ := ((((m : ℝ) + 1) ^ d) ^ 2 + 1) * Real.exp 1
  let r : ℝ := eps * ((d : ℝ) + 1) * ‖xi‖
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hsum : (∑ i : Fin d, |eps * xi i|) ≤ r := by
    simp only [abs_mul, abs_of_nonneg heps, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (sum_abs_frequency_le d xi) heps).trans_eq
      (by dsimp [r]; ring)
  have hb : ‖centeredFourierAverage d m (fun i => eps * xi i) x - 1‖ ≤
      A * min 1 (r ^ (m + 1)) :=
    (norm_centeredFourierAverage_sub_one_le_min d m _ x).trans
      (mul_le_mul_of_nonneg_left (min_le_min_left 1
        (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hsum _)) hA)
  have hmin : (min 1 (r ^ (m + 1))) ^ 2 = min 1 (r ^ (2 * (m + 1))) := by
    by_cases hr1 : r ≤ 1
    · rw [min_eq_right (pow_le_one₀ hr hr1),
        min_eq_right (pow_le_one₀ hr hr1), ← pow_mul]
      congr 1
      omega
    · rw [min_eq_left (one_le_pow₀ (le_of_not_ge hr1)),
        min_eq_left (one_le_pow₀ (le_of_not_ge hr1)), one_pow]
  change _ ≤ A ^ 2 * min 1 (r ^ (2 * (m + 1)))
  simpa only [mul_pow, hmin] using pow_le_pow_left₀ (norm_nonneg _) hb 2

/-- Suppose the spectral density is [measurable](hyp:hm) and [nonnegative](hyp:hp),
[s exceeds half the dimension](hyp:hs), [cPlus is nonnegative](hyp:hc),
[s is at most $m+1$](hyp:horder), and [the density is bounded above by
$cPlus(1+\|\xi\|^2)^{-s}$](hyp:hbound). Then [there is a positive constant such
that, for every positive scale and cube center, the density times the squared
centered Fourier remainder is integrable over Euclidean space and its integral
is at most that constant times the scale to $2s-d$](goal). -/
theorem centeredFourierAverage_density_remainder (d m : ℕ)
    (mu : Euclid d → ℝ) (hm : Measurable mu) (hp : ∀ xi, 0 ≤ mu xi)
    (s cPlus : ℝ) (hs : (d : ℝ) / 2 < s) (hc : 0 ≤ cPlus)
    (horder : s ≤ (m + 1 : ℕ))
    (hbound : ∀ xi, mu xi ≤ cPlus * (1 + ‖xi‖ ^ 2) ^ (-s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (eps : ℝ), 0 < eps → ∀ x : Cube d,
      Integrable (fun xi : Euclid d => mu xi *
        ‖centeredFourierAverage d m (fun i => eps * xi i) x - 1‖ ^ 2) ∧
      (∫ xi : Euclid d, mu xi *
        ‖centeredFourierAverage d m (fun i => eps * xi i) x - 1‖ ^ 2) ≤
          C * eps ^ (2 * s - (d : ℝ)) := by
  let A : ℝ := (((((m : ℝ) + 1) ^ d) ^ 2 + 1) * Real.exp 1) ^ 2
  let B : ℝ := (2 : ℝ) ^ s * ∫ xi : Euclid d, (1 + ‖xi‖ ^ 2) ^ (-s)
  let D : ℝ := (d : ℝ) + 1
  have hA : 0 ≤ A := sq_nonneg _
  have hB : 0 ≤ B := mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (integral_nonneg (fun _ => Real.rpow_nonneg (by positivity) _))
  have hD : 0 < D := by dsimp [D]; positivity
  have hC : 0 ≤ cPlus * A * B * D ^ (2 * s - (d : ℝ)) := by positivity
  refine ⟨cPlus * A * B * D ^ (2 * s - (d : ℝ)) + 1, by linarith, ?_⟩
  intro eps heps x
  let w : Euclid d → ℝ := fun xi =>
    min 1 ((eps * D * ‖xi‖) ^ (2 * (m + 1 : ℕ))) * (1 + ‖xi‖ ^ 2) ^ (-s)
  have hw := WeightedFourierRemainder.weighted_remainder_integral d s (m + 1)
    (eps * D) hs (by simpa using horder) (mul_pos heps hD)
  have hw_eq : (fun xi : Euclid d =>
      min 1 ((eps * D * ‖xi‖) ^ (2 * (m + 1 : ℝ))) *
        (1 + ‖xi‖ ^ 2) ^ (-s)) = w := by
    funext xi
    dsimp [w]
    congr 2
    rw [show (2 * (m + 1 : ℝ)) = ((2 * (m + 1) : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [hw_eq] at hw
  have hmajor : Integrable (fun xi => (cPlus * A) * w xi) := hw.1.const_mul _
  have hb (xi : Euclid d) : mu xi *
      ‖centeredFourierAverage d m (fun i => eps * xi i) x - 1‖ ^ 2 ≤
        (cPlus * A) * w xi := by
    have hr := centeredFourierAverage_remainder_sq_le d m eps heps.le x xi
    calc
      _ ≤ (cPlus * (1 + ‖xi‖ ^ 2) ^ (-s)) *
          (A * min 1 ((eps * D * ‖xi‖) ^ (2 * (m + 1)))) :=
        mul_le_mul (hbound xi) hr (sq_nonneg _)
          (mul_nonneg hc (Real.rpow_nonneg (by positivity) _))
      _ = _ := by dsimp [w]; ring
  have hF := continuous_centeredFourierAverage_frequency d m eps x
  have hi : Integrable (fun xi : Euclid d => mu xi *
      ‖centeredFourierAverage d m (fun i => eps * xi i) x - 1‖ ^ 2) :=
    hmajor.mono_nonneg
      (hm.aestronglyMeasurable.mul ((hF.sub continuous_const).norm.pow 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun xi => mul_nonneg (hp xi) (sq_nonneg _)))
      (Filter.Eventually.of_forall hb)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ xi : Euclid d, (cPlus * A) * w xi := integral_mono hi hmajor hb
    _ = (cPlus * A) * ∫ xi : Euclid d, w xi := integral_const_mul _ _
    _ ≤ (cPlus * A) * (B * (eps * D) ^ (2 * s - (d : ℝ))) :=
      mul_le_mul_of_nonneg_left hw.2 (mul_nonneg hc hA)
    _ = (cPlus * A * B * D ^ (2 * s - (d : ℝ))) *
        eps ^ (2 * s - (d : ℝ)) := by rw [Real.mul_rpow heps.le hD.le]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg heps.le _)

/-- Suppose the spectral density is [measurable](hyp:hm) and [nonnegative](hyp:hp),
[s exceeds half the dimension](hyp:hs), [cPlus is nonnegative](hyp:hc),
[s is at most $m+1$](hyp:horder), and [the density is bounded above by
$cPlus(1+\|\xi\|^2)^{-s}$](hyp:hbound). Then [there is a positive constant such
that, for every positive scale and cube center, the squared centered Fourier
remainder is integrable under the angularly normalized spectral measure and
its integral is at most that constant times the scale to $2s-d$](goal). -/
theorem centeredFourierAverage_spectral_remainder (d m : ℕ)
    (mu : Euclid d → ℝ) (hm : Measurable mu) (hp : ∀ xi, 0 ≤ mu xi)
    (s cPlus : ℝ) (hs : (d : ℝ) / 2 < s) (hc : 0 ≤ cPlus)
    (horder : s ≤ (m + 1 : ℕ))
    (hbound : ∀ xi, mu xi ≤ cPlus * (1 + ‖xi‖ ^ 2) ^ (-s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (eps : ℝ), 0 < eps → ∀ x : Cube d,
      Integrable (fun xi : Euclid d =>
        ‖centeredFourierAverage d m (fun i => eps * xi i) x - 1‖ ^ 2)
        (NativeFourier.MaternNativeRepresentation.spectralMeasure mu) ∧
      (∫ xi : Euclid d,
        ‖centeredFourierAverage d m (fun i => eps * xi i) x - 1‖ ^ 2
          ∂NativeFourier.MaternNativeRepresentation.spectralMeasure mu) ≤
          C * eps ^ (2 * s - (d : ℝ)) := by
  obtain ⟨C, hC, hrem⟩ :=
    centeredFourierAverage_density_remainder d m mu hm hp s cPlus hs hc horder hbound
  let a : ℝ := ((2 * Real.pi) ^ d)⁻¹
  have ha : 0 ≤ a := by dsimp [a]; positivity
  refine ⟨a * C + 1, by positivity, ?_⟩
  intro eps heps x
  obtain ⟨hi, hb⟩ := hrem eps heps x
  constructor
  · change Integrable _ (volume.withDensity (fun xi => ENNReal.ofReal (a * mu xi)))
    rw [integrable_withDensity_iff_integrable_smul'
      (μ := (volume : Measure (Euclid d))) (by fun_prop)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    convert hi.const_mul a using 1
    · rfl
    · ext xi
      rw [ENNReal.toReal_ofReal (mul_nonneg ha (hp xi)), smul_eq_mul, mul_assoc]
  · rw [NativeFourier.MaternNativeRepresentation.spectral_integral mu hm hp]
    calc
      _ ≤ a * (C * eps ^ (2 * s - (d : ℝ))) := mul_le_mul_of_nonneg_left hb ha
      _ = (a * C) * eps ^ (2 * s - (d : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith : a * C ≤ a * C + 1)
        (Real.rpow_nonneg heps.le _)

/-- [The polynomial-kernel average of a complex Fourier character evaluated
at the affine points $(1-\varepsilon)x+\varepsilon y$ equals the character at
x times the centered Fourier average at frequency $\varepsilon\xi$](goal). -/
theorem centeredFourierAverage_affine_character (d m : ℕ) (eps : ℝ)
    (x : Cube d) (xi : Euclid d) :
    (∫ y : Cube d, (evaluationKernel d m x y : ℂ) *
      Complex.exp (Complex.I * (inner ℝ
        ((1 - eps) • cubeEuclid d x + eps • cubeEuclid d y) xi : ℂ)) ∂cubeMeasure d) =
      Complex.exp (Complex.I * (inner ℝ (cubeEuclid d x) xi : ℂ)) *
        centeredFourierAverage d m (fun i => eps * xi i) x := by
  have hphase (y : Cube d) :
      Complex.I * (inner ℝ
        ((1 - eps) • cubeEuclid d x + eps • cubeEuclid d y) xi : ℂ) =
      Complex.I * (inner ℝ (cubeEuclid d x) xi : ℂ) +
        centeredLinearPhase d (fun i => eps * xi i) x y := by
    have hr : inner ℝ ((1 - eps) • cubeEuclid d x + eps • cubeEuclid d y) xi =
        inner ℝ (cubeEuclid d x) xi +
          ∑ i : Fin d, eps * xi i * ((y i : ℝ) - (x i : ℝ)) := by
      simp only [inner_add_left, PiLp.inner_apply,
        cubeEuclid, RCLike.inner_apply, conj_trivial]
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      change xi i * ((1 - eps) * (x i : ℝ)) + xi i * (eps * (y i : ℝ)) = _
      ring
    rw [hr, Complex.ofReal_add, mul_add]
    rfl
  simp_rw [hphase, Complex.exp_add]
  rw [centeredFourierAverage, ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun _ => by ring)

/-- [The modulus of the difference between the complex Fourier character at a
cube point and its polynomial-kernel average over $(1-\varepsilon)x+\varepsilon y$
equals the modulus of the centered Fourier average at frequency
$\varepsilon\xi$ minus one](goal). -/
theorem centeredFourierAverage_affine_remainder_norm (d m : ℕ) (eps : ℝ)
    (x : Cube d) (xi : Euclid d) :
    ‖Complex.exp (Complex.I * (inner ℝ (cubeEuclid d x) xi : ℂ)) -
      ∫ y : Cube d, (evaluationKernel d m x y : ℂ) *
        Complex.exp (Complex.I * (inner ℝ
          ((1 - eps) • cubeEuclid d x + eps • cubeEuclid d y) xi : ℂ)) ∂cubeMeasure d‖ =
      ‖centeredFourierAverage d m (fun i => eps * xi i) x - 1‖ := by
  rw [centeredFourierAverage_affine_character]
  calc
    _ = ‖Complex.exp (Complex.I * (inner ℝ (cubeEuclid d x) xi : ℂ)) *
        (1 - centeredFourierAverage d m (fun i => eps * xi i) x)‖ := by congr 1; ring
    _ = _ := by rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, norm_sub_rev]

/-- [Identifying the two coordinates of the real cosine-sine Fourier feature
with the real and imaginary parts of a complex number gives the complex
Fourier character with phase equal to the position-frequency inner product](goal). -/
theorem realFourierFeature_complex {d : ℕ} (z xi : Euclid d) :
    Complex.orthonormalBasisOneI.repr.symm
      (NativeFourier.MaternSpectralFeatures.feature z xi) =
        Complex.exp (Complex.I * (inner ℝ z xi : ℂ)) := by
  rw [Complex.orthonormalBasisOneI_repr_symm_apply]
  change (Real.cos (inner ℝ z xi) : ℂ) + (Real.sin (inner ℝ z xi) : ℂ) * Complex.I = _
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]

/-- [The Euclidean norm of the difference between the real cosine-sine feature
at a cube point and its polynomial-kernel average over
$(1-\varepsilon)x+\varepsilon y$ equals the modulus of the centered complex
Fourier average at frequency $\varepsilon\xi$ minus one](goal). -/
theorem realFourierFeature_affine_remainder_norm (d m : ℕ) (eps : ℝ)
    (x : Cube d) (xi : Euclid d) :
    ‖NativeFourier.MaternSpectralFeatures.feature (cubeEuclid d x) xi -
      ∫ y : Cube d, evaluationKernel d m x y •
        NativeFourier.MaternSpectralFeatures.feature
          ((1 - eps) • cubeEuclid d x + eps • cubeEuclid d y) xi ∂cubeMeasure d‖ =
      ‖centeredFourierAverage d m (fun i => eps * xi i) x - 1‖ := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  rw [← e.norm_map, e.map_sub]
  have he := e.toLinearIsometry.integral_comp_comm (μ := cubeMeasure d)
    (fun y => evaluationKernel d m x y • NativeFourier.MaternSpectralFeatures.feature
      ((1 - eps) • cubeEuclid d x + eps • cubeEuclid d y) xi)
  simp only [LinearIsometryEquiv.coe_toLinearIsometry] at he
  rw [← he]
  simp_rw [e, LinearIsometryEquiv.map_smul, realFourierFeature_complex, Complex.real_smul]
  exact centeredFourierAverage_affine_remainder_norm d m eps x xi

/-- [The real cosine-sine Fourier feature is jointly continuous in position
and frequency](goal). -/
@[fun_prop] theorem continuous_realFourierFeature_joint (d : ℕ) :
    Continuous (Function.uncurry
      (NativeFourier.MaternSpectralFeatures.feature :
        Euclid d → Euclid d → EuclideanSpace ℝ (Fin 2))) := by
  unfold Function.uncurry NativeFourier.MaternSpectralFeatures.feature
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun p : Euclid d × Euclid d => Real.cos (inner ℝ p.1 p.2))
    fun_prop
  · change Continuous (fun p : Euclid d × Euclid d => Real.sin (inner ℝ p.1 p.2))
    fun_prop

/-- [For any fixed cube center and real scale, the difference between the real
cosine-sine Fourier feature at the center and its polynomial-kernel average
over the corresponding affine cube is continuous in frequency](goal). -/
@[fun_prop] theorem continuous_realFourierFeature_affine_remainder
    (d m : ℕ) (eps : ℝ) (x : Cube d) :
    Continuous (fun xi : Euclid d =>
      NativeFourier.MaternSpectralFeatures.feature (cubeEuclid d x) xi -
        ∫ y : Cube d, evaluationKernel d m x y •
          NativeFourier.MaternSpectralFeatures.feature
            ((1 - eps) • cubeEuclid d x + eps • cubeEuclid d y) xi ∂cubeMeasure d) := by
  have hc : Continuous (Function.uncurry (fun (xi : Euclid d) (y : Cube d) =>
      evaluationKernel d m x y • NativeFourier.MaternSpectralFeatures.feature
        ((1 - eps) • cubeEuclid d x + eps • cubeEuclid d y) xi)) := by
    have hK := (continuous_evaluationKernel d m x).comp
      (continuous_snd : Continuous (Prod.snd : Euclid d × Cube d → Cube d))
    have hcube : Continuous (cubeEuclid d) := by unfold cubeEuclid; fun_prop
    have hy : Continuous (fun p : Euclid d × Cube d => cubeEuclid d p.2) :=
      hcube.comp continuous_snd
    have hT : Continuous (fun p : Euclid d × Cube d =>
        ((1 - eps) • cubeEuclid d x + eps • cubeEuclid d p.2, p.1)) :=
      (continuous_const.add (hy.const_smul eps)).prodMk continuous_fst
    have hF := (continuous_realFourierFeature_joint d).comp hT
    have hKF := hK.smul hF
    exact hKF
  have havg := continuous_parametric_integral_of_continuous
    (μ := cubeMeasure d) hc isCompact_univ
  simp only [Measure.restrict_univ] at havg
  exact (NativeFourier.MaternSpectralFeatures.feature_continuous _).sub havg

/-- Suppose the spectral density is [measurable](hyp:hm) and [nonnegative](hyp:hp),
[s exceeds half the dimension](hyp:hs), [cPlus is nonnegative](hyp:hc),
[s is at most $m+1$](hyp:horder), and [the density is bounded above by
$cPlus(1+\|\xi\|^2)^{-s}$](hyp:hbound). Then [there is a positive constant such
that, for every positive scale and cube center, the real cosine-sine feature
minus its polynomial-kernel affine average is square integrable under the
spectral measure, with squared norm integral at most that constant times the
scale to $2s-d$](goal). -/
theorem realFourierFeature_spectral_remainder (d m : ℕ)
    (mu : Euclid d → ℝ) (hm : Measurable mu) (hp : ∀ xi, 0 ≤ mu xi)
    (s cPlus : ℝ) (hs : (d : ℝ) / 2 < s) (hc : 0 ≤ cPlus)
    (horder : s ≤ (m + 1 : ℕ))
    (hbound : ∀ xi, mu xi ≤ cPlus * (1 + ‖xi‖ ^ 2) ^ (-s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (eps : ℝ), 0 < eps → ∀ x : Cube d,
      let R := fun xi : Euclid d =>
        NativeFourier.MaternSpectralFeatures.feature (cubeEuclid d x) xi -
          ∫ y : Cube d, evaluationKernel d m x y •
            NativeFourier.MaternSpectralFeatures.feature
              ((1 - eps) • cubeEuclid d x + eps • cubeEuclid d y) xi ∂cubeMeasure d
      MemLp R 2 (NativeFourier.MaternNativeRepresentation.spectralMeasure mu) ∧
      (∫ xi : Euclid d, ‖R xi‖ ^ 2
        ∂NativeFourier.MaternNativeRepresentation.spectralMeasure mu) ≤
          C * eps ^ (2 * s - (d : ℝ)) := by
  obtain ⟨C, hC, hrem⟩ :=
    centeredFourierAverage_spectral_remainder d m mu hm hp s cPlus hs hc horder hbound
  refine ⟨C, hC, ?_⟩
  intro eps heps x
  obtain ⟨hi, hb⟩ := hrem eps heps x
  constructor
  · apply (memLp_two_iff_integrable_sq_norm
      (continuous_realFourierFeature_affine_remainder d m eps x).aestronglyMeasurable).mpr
    simpa only [realFourierFeature_affine_remainder_norm] using hi
  · simpa only [realFourierFeature_affine_remainder_norm] using hb

/-- For an [integrable](hyp:hi), [nonnegative spectral density](hyp:hp) and a
[continuous map from the cube to Euclidean space](hyp:hT), [averaging the
pairing of its spectral feature with any spectral coefficient vector against
the polynomial kernel equals integrating the pairing of the averaged real
cosine-sine feature with those coefficients against the spectral measure](goal). -/
theorem realFourierFeature_average_pairing (d m : ℕ) (mu : Euclid d → ℝ)
    (hi : Integrable mu) (hp : ∀ xi, 0 ≤ mu xi)
    (a : NativeFourier.MaternNativeRepresentation.spectralSpace mu)
    (x : Cube d) (T : Cube d → Euclid d) (hT : Continuous T) :
    (∫ y : Cube d, evaluationKernel d m x y *
      inner ℝ (NativeFourier.MaternNativeRepresentation.featureMap mu hi hp (T y)) a
        ∂cubeMeasure d) =
      ∫ xi : Euclid d, inner ℝ
        (∫ y : Cube d, evaluationKernel d m x y •
          NativeFourier.MaternSpectralFeatures.feature (T y) xi ∂cubeMeasure d) (a xi)
            ∂NativeFourier.MaternNativeRepresentation.spectralMeasure mu := by
  let nu := NativeFourier.MaternNativeRepresentation.spectralMeasure mu
  let : IsFiniteMeasure nu :=
    NativeFourier.MaternNativeRepresentation.spectralMeasure_finite mu hi hp
  let G : Cube d × Euclid d → ℝ := fun p => evaluationKernel d m x p.1 *
    inner ℝ (NativeFourier.MaternSpectralFeatures.feature (T p.1) p.2) (a p.2)
  have hF := (continuous_realFourierFeature_joint d).comp
    ((hT.comp continuous_fst).prodMk continuous_snd)
  have ha : Integrable (fun xi => ‖a xi‖) nu :=
    (MemLp.integrable (by norm_num) (Lp.memLp a)).norm
  have hmajor : Integrable
      (fun p : Cube d × Euclid d => (((m : ℝ) + 1) ^ d) ^ 2 * ‖a p.2‖)
        ((cubeMeasure d).prod nu) := (integrable_const _).mul_prod ha
  have hmeas : AEStronglyMeasurable G ((cubeMeasure d).prod nu) := by
    have hK := ((continuous_evaluationKernel d m x).comp
      (continuous_fst : Continuous (Prod.fst : Cube d × Euclid d → Cube d))).aestronglyMeasurable
        (μ := (cubeMeasure d).prod nu)
    have hA := (Lp.aestronglyMeasurable a).comp_snd (μ := cubeMeasure d)
    exact hK.mul (hF.aestronglyMeasurable.inner hA)
  have hG : Integrable G ((cubeMeasure d).prod nu) := by
    apply hmajor.mono' hmeas
    apply Filter.Eventually.of_forall
    intro p
    calc
      ‖G p‖ = |evaluationKernel d m x p.1| *
          |inner ℝ (NativeFourier.MaternSpectralFeatures.feature (T p.1) p.2) (a p.2)| := by
        change ‖evaluationKernel d m x p.1 * _‖ = _
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (((m : ℝ) + 1) ^ d) ^ 2 *
          (‖NativeFourier.MaternSpectralFeatures.feature (T p.1) p.2‖ * ‖a p.2‖) :=
        mul_le_mul (abs_evaluationKernel_le d m x p.1)
          (abs_real_inner_le_norm _ _) (abs_nonneg _) (sq_nonneg _)
      _ = _ := by rw [NativeFourier.MaternSpectralFeatures.feature_norm, one_mul]
  have hev (z : Euclid d) :
      inner ℝ (NativeFourier.MaternNativeRepresentation.featureMap mu hi hp z) a =
        ∫ xi : Euclid d, inner ℝ (NativeFourier.MaternSpectralFeatures.feature z xi) (a xi)
          ∂nu := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [NativeFourier.MaternNativeRepresentation.featureMap_ae mu hi hp z]
      with xi hxi
    rw [hxi]
  calc
    _ = ∫ y : Cube d, ∫ xi : Euclid d, G (y, xi) ∂nu ∂cubeMeasure d := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro y
      change evaluationKernel d m x y * inner ℝ
        (NativeFourier.MaternNativeRepresentation.featureMap mu hi hp (T y)) a = _
      rw [hev, ← integral_const_mul]
    _ = ∫ xi : Euclid d, ∫ y : Cube d, G (y, xi) ∂cubeMeasure d ∂nu :=
      integral_integral_swap hG
    _ = _ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro xi
      have hv : Integrable (fun y : Cube d => evaluationKernel d m x y •
          NativeFourier.MaternSpectralFeatures.feature (T y) xi) (cubeMeasure d) := by
        have hV := (continuous_realFourierFeature_joint d).comp
          (hT.prodMk (continuous_const : Continuous (fun _ : Cube d => xi)))
        have hKV := (continuous_evaluationKernel d m x).smul hV
        exact hKV.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
      change (∫ y : Cube d, evaluationKernel d m x y *
        inner ℝ (NativeFourier.MaternSpectralFeatures.feature (T y) xi) (a xi)
          ∂cubeMeasure d) = _
      calc
        _ = ∫ y : Cube d, inner ℝ (a xi) (evaluationKernel d m x y •
            NativeFourier.MaternSpectralFeatures.feature (T y) xi) ∂cubeMeasure d := by
          apply integral_congr_ae
          apply Filter.Eventually.of_forall
          intro y
          change evaluationKernel d m x y * inner ℝ
            (NativeFourier.MaternSpectralFeatures.feature (T y) xi) (a xi) =
              inner ℝ (a xi) (evaluationKernel d m x y •
                NativeFourier.MaternSpectralFeatures.feature (T y) xi)
          rw [inner_smul_right, real_inner_comm]
        _ = _ := (integral_inner hv (a xi)).trans (real_inner_comm _ _)

/-- Suppose the spectral density is [measurable](hyp:hm), [integrable](hyp:hi),
and [nonnegative](hyp:hp), [s exceeds half the dimension](hyp:hs),
[cPlus is nonnegative](hyp:hc), [s is at most $m+1$](hyp:horder), and [the density
is bounded above by $cPlus(1+\|\xi\|^2)^{-s}$](hyp:hbound). Then [there is a
positive constant such that, for every positive scale, cube center, and spectral
coefficient vector, the squared difference between its feature pairing at the
center and its polynomial-kernel affine average is at most that constant times
the scale to $2s-d$ times the squared coefficient norm](goal). -/
theorem spectral_local_average_error_sq (d m : ℕ) (mu : Euclid d → ℝ)
    (hm : Measurable mu) (hi : Integrable mu) (hp : ∀ xi, 0 ≤ mu xi)
    (s cPlus : ℝ) (hs : (d : ℝ) / 2 < s) (hc : 0 ≤ cPlus)
    (horder : s ≤ (m + 1 : ℕ))
    (hbound : ∀ xi, mu xi ≤ cPlus * (1 + ‖xi‖ ^ 2) ^ (-s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (eps : ℝ), 0 < eps → ∀ x : Cube d,
      ∀ a : NativeFourier.MaternNativeRepresentation.spectralSpace mu,
      (inner ℝ (NativeFourier.MaternNativeRepresentation.featureMap mu hi hp (cubeEuclid d x)) a -
        ∫ y : Cube d, evaluationKernel d m x y *
          inner ℝ (NativeFourier.MaternNativeRepresentation.featureMap mu hi hp
            ((1 - eps) • cubeEuclid d x + eps • cubeEuclid d y)) a ∂cubeMeasure d) ^ 2 ≤
        C * eps ^ (2 * s - (d : ℝ)) * ‖a‖ ^ 2 := by
  obtain ⟨C, hC, hrem⟩ :=
    realFourierFeature_spectral_remainder d m mu hm hp s cPlus hs hc horder hbound
  refine ⟨C, hC, ?_⟩
  intro eps heps x a
  let T : Cube d → Euclid d := fun y =>
    (1 - eps) • cubeEuclid d x + eps • cubeEuclid d y
  have hcube : Continuous (cubeEuclid d) := by unfold cubeEuclid; fun_prop
  have hT : Continuous T := continuous_const.add (hcube.const_smul eps)
  let R := fun xi : Euclid d =>
    NativeFourier.MaternSpectralFeatures.feature (cubeEuclid d x) xi -
      ∫ y : Cube d, evaluationKernel d m x y •
        NativeFourier.MaternSpectralFeatures.feature (T y) xi ∂cubeMeasure d
  obtain ⟨hR, hRb⟩ := hrem eps heps x
  let b : NativeFourier.MaternNativeRepresentation.spectralSpace mu := hR.toLp R
  let u := NativeFourier.MaternNativeRepresentation.featureMap mu hi hp (cubeEuclid d x)
  have hv : inner ℝ (u - b) a =
      ∫ y : Cube d, evaluationKernel d m x y *
        inner ℝ (NativeFourier.MaternNativeRepresentation.featureMap mu hi hp (T y)) a
          ∂cubeMeasure d := by
    rw [realFourierFeature_average_pairing d m mu hi hp a x T hT, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u b,
      NativeFourier.MaternNativeRepresentation.featureMap_ae mu hi hp (cubeEuclid d x),
      hR.coeFn_toLp] with xi hsub hu hb
    change inner ℝ ((u - b) xi) (a xi) = _
    rw [hsub]
    change inner ℝ (u xi - b xi) (a xi) = _
    rw [show u xi = NativeFourier.MaternSpectralFeatures.feature (cubeEuclid d x) xi from hu,
      show b xi = R xi from hb]
    dsimp only [R]
    rw [sub_sub_cancel]
  have he : inner ℝ b a = inner ℝ u a -
      ∫ y : Cube d, evaluationKernel d m x y *
        inner ℝ (NativeFourier.MaternNativeRepresentation.featureMap mu hi hp (T y)) a
          ∂cubeMeasure d := by
    rw [← hv, inner_sub_left]
    ring
  have hbn : ‖b‖ ^ 2 =
      ∫ xi : Euclid d, ‖R xi‖ ^ 2
        ∂NativeFourier.MaternNativeRepresentation.spectralMeasure mu := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hR.coeFn_toLp] with xi hxi
    change inner ℝ (b xi) (b xi) = _
    rw [show b xi = R xi from hxi, real_inner_self_eq_norm_sq]
  have hcs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm b a) 2
  rw [sq_abs, mul_pow, hbn] at hcs
  change (inner ℝ u a - _) ^ 2 ≤ _
  rw [← he]
  exact hcs.trans (mul_le_mul_of_nonneg_right hRb (sq_nonneg _))

/-- Suppose the spectral density is [measurable](hyp:hm), [integrable](hyp:hi),
and [nonnegative](hyp:hp), and [the kernel is its inverse angular Fourier
transform](hyp:hPhi). If [s exceeds half the dimension](hyp:hs), [cPlus is
nonnegative](hyp:hc), [s is at most $m+1$](hyp:horder), and [the density is bounded
above by $cPlus(1+\|\xi\|^2)^{-s}$](hyp:hbound), then [there is a positive constant
such that, for every positive scale, cube center, and whole-space native RKHS
function, its squared polynomial-kernel affine averaging error is at most that
constant times the scale to $2s-d$ times its squared native norm](goal). -/
theorem native_local_average_error_sq (d m : ℕ) (Phi mu : Euclid d → ℝ)
    [Fact (StatLean.NonparametricStatistics.IsKernelFun (fun x y => Phi (x - y)))]
    (hm : Measurable mu) (hi : Integrable mu) (hp : ∀ xi, 0 ≤ mu xi)
    (hPhi : (fun x => (Phi x : ℂ)) = NativeFourier.inverseAngularFourier d mu)
    (s cPlus : ℝ) (hs : (d : ℝ) / 2 < s) (hc : 0 ≤ cPlus)
    (horder : s ≤ (m + 1 : ℕ))
    (hbound : ∀ xi, mu xi ≤ cPlus * (1 + ‖xi‖ ^ 2) ^ (-s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (eps : ℝ), 0 < eps → ∀ x : Cube d,
      ∀ F : StatLean.NonparametricStatistics.OfScalarKernel ℝ (fun x y => Phi (x - y)),
      (F (cubeEuclid d x) - ∫ y : Cube d, evaluationKernel d m x y *
        F ((1 - eps) • cubeEuclid d x + eps • cubeEuclid d y) ∂cubeMeasure d) ^ 2 ≤
          C * eps ^ (2 * s - (d : ℝ)) * ‖F‖ ^ 2 := by
  obtain ⟨C, hC, hrem⟩ :=
    spectral_local_average_error_sq d m mu hm hi hp s cPlus hs hc horder hbound
  refine ⟨C, hC, ?_⟩
  intro eps heps x F
  have h := hrem eps heps x
    (NativeFourier.MaternNativeRepresentation.coeff Phi mu hm hi hp hPhi F)
  simpa only [NativeFourier.MaternNativeRepresentation.coeff_apply,
    NativeFourier.MaternNativeRepresentation.coeff_norm] using h

/-- Suppose the spectral density is [measurable](hyp:hm), [integrable](hyp:hi),
and [nonnegative](hyp:hp), and [the kernel is its inverse angular Fourier
transform](hyp:hPhi). If [s exceeds half the dimension](hyp:hs), [cPlus is
nonnegative](hyp:hc), [s is at most $m+1$](hyp:horder), and [the density is bounded
above by $cPlus(1+\|\xi\|^2)^{-s}$](hyp:hbound), then [there is a positive constant
such that, for every positive scale, cube center, and whole-space native RKHS
function, its absolute polynomial-kernel affine averaging error is at most that
constant times the scale to $s-d/2$ times its native norm](goal). -/
theorem native_local_average_error (d m : ℕ) (Phi mu : Euclid d → ℝ)
    [Fact (StatLean.NonparametricStatistics.IsKernelFun (fun x y => Phi (x - y)))]
    (hm : Measurable mu) (hi : Integrable mu) (hp : ∀ xi, 0 ≤ mu xi)
    (hPhi : (fun x => (Phi x : ℂ)) = NativeFourier.inverseAngularFourier d mu)
    (s cPlus : ℝ) (hs : (d : ℝ) / 2 < s) (hc : 0 ≤ cPlus)
    (horder : s ≤ (m + 1 : ℕ))
    (hbound : ∀ xi, mu xi ≤ cPlus * (1 + ‖xi‖ ^ 2) ^ (-s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (eps : ℝ), 0 < eps → ∀ x : Cube d,
      ∀ F : StatLean.NonparametricStatistics.OfScalarKernel ℝ (fun x y => Phi (x - y)),
      |F (cubeEuclid d x) - ∫ y : Cube d, evaluationKernel d m x y *
        F ((1 - eps) • cubeEuclid d x + eps • cubeEuclid d y) ∂cubeMeasure d| ≤
          C * eps ^ (s - (d : ℝ) / 2) * ‖F‖ := by
  obtain ⟨C, hC, hrem⟩ :=
    native_local_average_error_sq d m Phi mu hm hi hp hPhi s cPlus hs hc horder hbound
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, ?_⟩
  intro eps heps x F
  have hpow : (eps ^ (s - (d : ℝ) / 2)) ^ 2 = eps ^ (2 * s - (d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul heps.le]
    congr 1
    ring
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hC.le, hpow]
  exact hrem eps heps x F

end
end Papers.CateLrNov22.Prior.CubePolynomialAverage
