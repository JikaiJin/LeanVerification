module

public import Papers.CateLrNov22.Prior.Helpers.CubeCenteredMoments
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Cancellation of the finite Fourier Taylor polynomial by the cube average.
The frequency is arbitrary; no Sobolev regularity is assumed here. -/

@[expose] public section

namespace Papers.CateLrNov22.Prior.CubePolynomialAverage

open MeasureTheory
open LegendreBounds.WeightedPolynomial
open scoped BigOperators

noncomputable section

/-- [The absolute value of the evaluation kernel at any two cube points is at most
$(m+1)^{2d}$](goal). -/
theorem abs_evaluationKernel_le (d m : ℕ) (x y : Papers.CateLrNov22.Prior.Cube d) :
    |evaluationKernel d m x y| ≤ (((m : ℝ) + 1) ^ d) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun α : Box d m => tensorLegendre d m α x)
    (fun α : Box d m => tensorLegendre d m α y)
  have hx := tensor_legendre_square_sum_le d m x
  have hy := tensor_legendre_square_sum_le d m y
  have hprod :
      (∑ α : Box d m, tensorLegendre d m α x ^ 2) *
        (∑ α : Box d m, tensorLegendre d m α y ^ 2) ≤
      (((m : ℝ) + 1) ^ d) ^ 2 * (((m : ℝ) + 1) ^ d) ^ 2 :=
    mul_le_mul hx hy (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _)
  have h : (evaluationKernel d m x y) ^ 2 ≤
      ((((m : ℝ) + 1) ^ d) ^ 2) ^ 2 := by
    simpa only [evaluationKernel, pow_two] using hcs.trans hprod
  exact (sq_le_sq₀ (abs_nonneg _) (sq_nonneg _)).mp (by simpa using h)

/-- For [dimension d](hyp:d), [a real frequency vector a](hyp:a), and [a cube point y](hyp:y),
the [imaginary linear Fourier phase](goal) is the imaginary unit times the inner product
of a and y. -/
def linearPhase (d : ℕ) (a : Fin d → ℝ) (y : Papers.CateLrNov22.Prior.Cube d) : ℂ :=
  Complex.I * ((∑ i : Fin d, a i * (y i : ℝ) : ℝ) : ℂ)

-- keep: Preserve the proved origin-based Fourier API alongside the centered extension used by the current cube proof; retain earlier checked proof bodies.
/-- [The imaginary linear Fourier phase is continuous as a function of the cube point,
for every fixed frequency vector](goal). -/
theorem continuous_linearPhase (d : ℕ) (a : Fin d → ℝ) :
    Continuous (linearPhase d a) := by
  unfold linearPhase
  fun_prop

/-- For [dimension d](hyp:d), [a real frequency vector a](hyp:a), and [cube points x and y](hyp:x,y),
the [centered imaginary Fourier phase](goal) is the imaginary unit times the inner product
of a and the displacement from x to y. -/
def centeredLinearPhase (d : ℕ) (a : Fin d → ℝ) (x y : Papers.CateLrNov22.Prior.Cube d) : ℂ :=
  Complex.I * ((∑ i : Fin d, a i * ((y i : ℝ) - (x i : ℝ)) : ℝ) : ℂ)

/-- [For a fixed frequency vector and center x, the centered imaginary Fourier phase
is continuous as a function of the cube point y](goal). -/
theorem continuous_centeredLinearPhase (d : ℕ) (a : Fin d → ℝ)
    (x : Papers.CateLrNov22.Prior.Cube d) : Continuous (centeredLinearPhase d a x) := by
  unfold centeredLinearPhase
  fun_prop

/-- [Centering the imaginary Fourier phase at the origin gives the uncentered imaginary
linear Fourier phase](goal). -/
theorem centeredLinearPhase_zero (d : ℕ) (a : Fin d → ℝ) (y : Papers.CateLrNov22.Prior.Cube d) :
    centeredLinearPhase d a 0 y = linearPhase d a y := by
  simp [centeredLinearPhase, linearPhase]

/-- If [k is at most the coordinate degree bound m](hyp:hk), [integrating the k-th power
of the centered imaginary Fourier phase against the evaluation kernel with the same center
under the uniform cube measure gives one when k is zero and zero otherwise](goal). -/
theorem integral_evaluationKernel_centered_phase_pow (d m k : ℕ) (hk : k ≤ m)
    (a : Fin d → ℝ) (x : Papers.CateLrNov22.Prior.Cube d) :
    (∫ y, (evaluationKernel d m x y : ℂ) * (centeredLinearPhase d a x y) ^ k
      ∂Papers.CateLrNov22.Prior.cubeMeasure d) = if k = 0 then 1 else 0 := by
  by_cases hk0 : k = 0
  · subst k
    simp only [pow_zero, mul_one, if_true]
    rw [integral_complex_ofReal, integral_evaluationKernel]
    norm_num
  · have he (y : Papers.CateLrNov22.Prior.Cube d) :
        (evaluationKernel d m x y : ℂ) * (centeredLinearPhase d a x y) ^ k =
          Complex.I ^ k * ((evaluationKernel d m x y *
            (∑ i : Fin d, a i * ((y i : ℝ) - (x i : ℝ))) ^ k : ℝ) : ℂ) := by
      simp only [centeredLinearPhase, mul_pow, Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    simp_rw [he]
    rw [integral_const_mul, integral_complex_ofReal,
      integral_evaluationKernel_centered_linear_pow d m k (Nat.pos_of_ne_zero hk0) hk a x]
    simp [hk0]

/-- [Integrating the degree-m Taylor polynomial of the exponential of the centered imaginary
Fourier phase against the evaluation kernel with the same center under the uniform cube
measure gives one](goal). -/
theorem integral_evaluationKernel_centered_exp_polynomial (d m : ℕ) (a : Fin d → ℝ)
    (x : Papers.CateLrNov22.Prior.Cube d) :
    (∫ y, (evaluationKernel d m x y : ℂ) *
      (∑ k ∈ Finset.range (m + 1), (centeredLinearPhase d a x y) ^ k / (k.factorial : ℂ))
      ∂Papers.CateLrNov22.Prior.cubeMeasure d) = 1 := by
  have hi (k : ℕ) : Integrable
      (fun y => (evaluationKernel d m x y : ℂ) * (centeredLinearPhase d a x y) ^ k /
        (k.factorial : ℂ)) (Papers.CateLrNov22.Prior.cubeMeasure d) := by
    have hc : Continuous
        (fun y => (evaluationKernel d m x y : ℂ) * (centeredLinearPhase d a x y) ^ k /
          (k.factorial : ℂ)) :=
      ((Complex.continuous_ofReal.comp (continuous_evaluationKernel d m x)).mul
        ((continuous_centeredLinearPhase d a x).pow k)).div_const _
    exact hc.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  simp only [Finset.mul_sum, ← mul_div_assoc]
  rw [integral_finsetSum _ (fun k _ => hi k)]
  have he (k : ℕ) (hk : k ∈ Finset.range (m + 1)) :
      (∫ y, (evaluationKernel d m x y : ℂ) * (centeredLinearPhase d a x y) ^ k /
        (k.factorial : ℂ) ∂Papers.CateLrNov22.Prior.cubeMeasure d) =
          (if k = 0 then 1 else 0) / (k.factorial : ℂ) := by
    rw [integral_div, integral_evaluationKernel_centered_phase_pow d m k
      (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) a x]
  rw [Finset.sum_congr rfl he]
  simp [ite_div]

/-- [The magnitude of the centered imaginary Fourier phase between any two cube points
is at most the sum of the absolute frequency coordinates](goal). -/
theorem norm_centeredLinearPhase_le (d : ℕ) (a : Fin d → ℝ)
    (x y : Papers.CateLrNov22.Prior.Cube d) :
    ‖centeredLinearPhase d a x y‖ ≤ ∑ i : Fin d, |a i| := by
  calc
    _ = |∑ i : Fin d, a i * ((y i : ℝ) - (x i : ℝ))| := by
      rw [centeredLinearPhase, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin d, |a i * ((y i : ℝ) - (x i : ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, |a i| := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      apply mul_le_of_le_one_right (abs_nonneg _)
      exact abs_le.mpr ⟨by linarith [(y i).property.1, (x i).property.2],
        by linarith [(y i).property.2, (x i).property.1]⟩

/-- For [dimension d and coordinate degree bound m](hyp:d,m), [a real frequency vector a](hyp:a),
and [a cube center x](hyp:x), the [centered Fourier average](goal) is the integral of the
evaluation kernel based at x times the exponential of the centered imaginary Fourier phase
under the uniform cube measure. -/
def centeredFourierAverage (d m : ℕ) (a : Fin d → ℝ) (x : Papers.CateLrNov22.Prior.Cube d) : ℂ :=
  ∫ y, (evaluationKernel d m x y : ℂ) * Complex.exp (centeredLinearPhase d a x y)
    ∂Papers.CateLrNov22.Prior.cubeMeasure d

/-- [The magnitude of the centered Fourier average is at most $(m+1)^{2d}$ for every
frequency vector and cube center](goal). -/
theorem norm_centeredFourierAverage_le (d m : ℕ) (a : Fin d → ℝ)
    (x : Papers.CateLrNov22.Prior.Cube d) :
    ‖centeredFourierAverage d m a x‖ ≤ (((m : ℝ) + 1) ^ d) ^ 2 := by
  have hb (y : Papers.CateLrNov22.Prior.Cube d) :
      ‖(evaluationKernel d m x y : ℂ) * Complex.exp (centeredLinearPhase d a x y)‖ ≤
        (((m : ℝ) + 1) ^ d) ^ 2 := by
    rw [norm_mul, centeredLinearPhase, Complex.norm_exp_I_mul_ofReal,
      mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_evaluationKernel_le d m x y
  simpa [centeredFourierAverage] using
    norm_integral_le_of_norm_le_const (μ := Papers.CateLrNov22.Prior.cubeMeasure d)
      (Filter.Eventually.of_forall hb)

/-- If [the sum of the absolute frequency coordinates is at most one](hyp:ha),
[the magnitude of the centered Fourier average minus one is at most
$(m+1)^{2d} e$ times that sum raised to the power $m+1$](goal). -/
theorem norm_centeredFourierAverage_sub_one_le (d m : ℕ) (a : Fin d → ℝ)
    (x : Papers.CateLrNov22.Prior.Cube d)
    (ha : (∑ i : Fin d, |a i|) ≤ 1) :
    ‖centeredFourierAverage d m a x - 1‖ ≤
      (((m : ℝ) + 1) ^ d) ^ 2 * (∑ i : Fin d, |a i|) ^ (m + 1) * Real.exp 1 := by
  let T (y : Papers.CateLrNov22.Prior.Cube d) : ℂ :=
    ∑ k ∈ Finset.range (m + 1), (centeredLinearPhase d a x y) ^ k / (k.factorial : ℂ)
  have hK : Continuous (fun y => (evaluationKernel d m x y : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_evaluationKernel d m x)
  have hT : Continuous T := by
    dsimp [T]
    exact continuous_finsetSum _ (fun k _ =>
      ((continuous_centeredLinearPhase d a x).pow k).div_const _)
  have he : Integrable
      (fun y => (evaluationKernel d m x y : ℂ) * Complex.exp (centeredLinearPhase d a x y))
      (Papers.CateLrNov22.Prior.cubeMeasure d) :=
    (hK.mul (Complex.continuous_exp.comp
      (continuous_centeredLinearPhase d a x))).integrable_of_hasCompactSupport
        (isClosed_tsupport _).isCompact
  have ht : Integrable (fun y => (evaluationKernel d m x y : ℂ) * T y)
      (Papers.CateLrNov22.Prior.cubeMeasure d) :=
    (hK.mul hT).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hid :
      (∫ y, (evaluationKernel d m x y : ℂ) * (Complex.exp (centeredLinearPhase d a x y) - T y)
        ∂Papers.CateLrNov22.Prior.cubeMeasure d) = centeredFourierAverage d m a x - 1 := by
    simp_rw [mul_sub]
    rw [integral_sub he ht]
    change centeredFourierAverage d m a x -
      (∫ y, (evaluationKernel d m x y : ℂ) * T y ∂Papers.CateLrNov22.Prior.cubeMeasure d) = _
    rw [integral_evaluationKernel_centered_exp_polynomial]
  have hb (y : Papers.CateLrNov22.Prior.Cube d) :
      ‖(evaluationKernel d m x y : ℂ) * (Complex.exp (centeredLinearPhase d a x y) - T y)‖ ≤
        (((m : ℝ) + 1) ^ d) ^ 2 * (∑ i : Fin d, |a i|) ^ (m + 1) * Real.exp 1 := by
    have hp := norm_centeredLinearPhase_le d a x y
    have hr := Complex.norm_exp_sub_sum_le_norm_mul_exp (centeredLinearPhase d a x y) (m + 1)
    calc
      _ = |evaluationKernel d m x y| * ‖Complex.exp (centeredLinearPhase d a x y) - T y‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (((m : ℝ) + 1) ^ d) ^ 2 *
          (‖centeredLinearPhase d a x y‖ ^ (m + 1) * Real.exp ‖centeredLinearPhase d a x y‖) :=
        mul_le_mul (abs_evaluationKernel_le d m x y) hr (norm_nonneg _) (sq_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc]
        gcongr
        exact hp.trans ha
  rw [← hid]
  simpa using norm_integral_le_of_norm_le_const (μ := Papers.CateLrNov22.Prior.cubeMeasure d)
    (Filter.Eventually.of_forall hb)

/-- [The magnitude of the centered Fourier average minus one is at most
$((m+1)^{2d}+1)e$ times the smaller of one and the sum of the absolute frequency
coordinates raised to the power $m+1$](goal). -/
theorem norm_centeredFourierAverage_sub_one_le_min (d m : ℕ) (a : Fin d → ℝ)
    (x : Papers.CateLrNov22.Prior.Cube d) :
    ‖centeredFourierAverage d m a x - 1‖ ≤
      ((((m : ℝ) + 1) ^ d) ^ 2 + 1) * Real.exp 1 *
        min 1 ((∑ i : Fin d, |a i|) ^ (m + 1)) := by
  have hL : 0 ≤ ∑ i : Fin d, |a i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hE : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  by_cases ha : (∑ i : Fin d, |a i|) ≤ 1
  · rw [min_eq_right (pow_le_one₀ hL ha)]
    calc
      _ ≤ (((m : ℝ) + 1) ^ d) ^ 2 * (∑ i : Fin d, |a i|) ^ (m + 1) *
          Real.exp 1 := norm_centeredFourierAverage_sub_one_le d m a x ha
      _ = ((((m : ℝ) + 1) ^ d) ^ 2 * Real.exp 1) *
          (∑ i : Fin d, |a i|) ^ (m + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos 1).le)
        (pow_nonneg hL _)
  · rw [min_eq_left (one_le_pow₀ (le_of_not_ge ha)), mul_one]
    calc
      _ ≤ ‖centeredFourierAverage d m a x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ (((m : ℝ) + 1) ^ d) ^ 2 + 1 := by
        exact add_le_add (norm_centeredFourierAverage_le d m a x) (by norm_num)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hE


/-- For [dimension d and coordinate degree bound m](hyp:d,m) and [a real frequency vector a](hyp:a),
the [Fourier average at the origin](goal) is the integral of the evaluation kernel based
at the origin times the exponential of the imaginary linear Fourier phase under the
uniform cube measure. -/
def fourierAverage (d m : ℕ) (a : Fin d → ℝ) : ℂ :=
  ∫ y, (evaluationKernel d m 0 y : ℂ) * Complex.exp (linearPhase d a y)
    ∂Papers.CateLrNov22.Prior.cubeMeasure d

/-- [The centered Fourier average with center at the origin equals the Fourier average
at the origin](goal). -/
theorem centeredFourierAverage_zero (d m : ℕ) (a : Fin d → ℝ) :
    centeredFourierAverage d m a 0 = fourierAverage d m a := by
  simp only [centeredFourierAverage, centeredLinearPhase_zero, fourierAverage]

-- keep: Preserve the proved origin-based Fourier API alongside the centered extension used by the current cube proof; retain earlier checked proof bodies.
/-- If [k is at most the coordinate degree bound m](hyp:hk), [integrating the k-th power
of the imaginary linear Fourier phase against the evaluation kernel based at the origin
under the uniform cube measure gives one when k is zero and zero otherwise](goal). -/
theorem integral_evaluationKernel_phase_pow (d m k : ℕ) (hk : k ≤ m)
    (a : Fin d → ℝ) :
    (∫ y, (evaluationKernel d m 0 y : ℂ) * (linearPhase d a y) ^ k
      ∂Papers.CateLrNov22.Prior.cubeMeasure d) = if k = 0 then 1 else 0 := by
  simpa only [centeredLinearPhase_zero] using
    integral_evaluationKernel_centered_phase_pow d m k hk a 0

-- keep: Preserve the proved origin-based Fourier API alongside the centered extension used by the current cube proof; retain earlier checked proof bodies.
/-- [Integrating the degree-m Taylor polynomial of the exponential of the imaginary linear
Fourier phase against the evaluation kernel based at the origin under the uniform cube
measure gives one](goal). -/
theorem integral_evaluationKernel_exp_polynomial (d m : ℕ) (a : Fin d → ℝ) :
    (∫ y, (evaluationKernel d m 0 y : ℂ) *
      (∑ k ∈ Finset.range (m + 1), (linearPhase d a y) ^ k / (k.factorial : ℂ))
      ∂Papers.CateLrNov22.Prior.cubeMeasure d) = 1 := by
  simpa only [centeredLinearPhase_zero] using
    integral_evaluationKernel_centered_exp_polynomial d m a 0

-- keep: Preserve the proved origin-based Fourier API alongside the centered extension used by the current cube proof; retain earlier checked proof bodies.
/-- [The magnitude of the imaginary linear Fourier phase at any cube point is at most
the sum of the absolute frequency coordinates](goal). -/
theorem norm_linearPhase_le (d : ℕ) (a : Fin d → ℝ) (y : Papers.CateLrNov22.Prior.Cube d) :
    ‖linearPhase d a y‖ ≤ ∑ i : Fin d, |a i| := by
  simpa only [centeredLinearPhase_zero] using norm_centeredLinearPhase_le d a 0 y

-- keep: Preserve the proved origin-based Fourier API alongside the centered extension used by the current cube proof; retain earlier checked proof bodies.
/-- [The magnitude of the Fourier average at the origin is at most $(m+1)^{2d}$ for every
frequency vector](goal). -/
theorem norm_fourierAverage_le (d m : ℕ) (a : Fin d → ℝ) :
    ‖fourierAverage d m a‖ ≤ (((m : ℝ) + 1) ^ d) ^ 2 := by
  simpa only [centeredFourierAverage_zero] using norm_centeredFourierAverage_le d m a 0

-- keep: Preserve the proved origin-based Fourier API alongside the centered extension used by the current cube proof; retain earlier checked proof bodies.
/-- If [the sum of the absolute frequency coordinates is at most one](hyp:ha),
[the magnitude of the Fourier average at the origin minus one is at most
$(m+1)^{2d}e$ times that sum raised to the power $m+1$](goal). -/
theorem norm_fourierAverage_sub_one_le (d m : ℕ) (a : Fin d → ℝ)
    (ha : (∑ i : Fin d, |a i|) ≤ 1) :
    ‖fourierAverage d m a - 1‖ ≤
      (((m : ℝ) + 1) ^ d) ^ 2 * (∑ i : Fin d, |a i|) ^ (m + 1) * Real.exp 1 := by
  simpa only [centeredFourierAverage_zero] using
    norm_centeredFourierAverage_sub_one_le d m a 0 ha

-- keep: Preserve the proved origin-based Fourier API alongside the centered extension used by the current cube proof; retain earlier checked proof bodies.
/-- [The magnitude of the Fourier average at the origin minus one is at most
$((m+1)^{2d}+1)e$ times the smaller of one and the sum of the absolute frequency
coordinates raised to the power $m+1$](goal). -/
theorem norm_fourierAverage_sub_one_le_min (d m : ℕ) (a : Fin d → ℝ) :
    ‖fourierAverage d m a - 1‖ ≤
      ((((m : ℝ) + 1) ^ d) ^ 2 + 1) * Real.exp 1 *
        min 1 ((∑ i : Fin d, |a i|) ^ (m + 1)) := by
  simpa only [centeredFourierAverage_zero] using
    norm_centeredFourierAverage_sub_one_le_min d m a 0

end
end Papers.CateLrNov22.Prior.CubePolynomialAverage
