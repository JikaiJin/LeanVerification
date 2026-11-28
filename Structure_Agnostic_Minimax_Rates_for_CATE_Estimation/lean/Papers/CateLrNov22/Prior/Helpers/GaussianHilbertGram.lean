module
public import Papers.CateLrNov22.Prior.Helpers.GaussianFeatures
public import Causalean.Stat.Nonparametric.LocalPoly.GramCoercivity
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Nat.Choose.Bounds

/-! The Hilbert moment matrix and the one-dimensional Gaussian feature comparison.
The retained features are indexed from zero through `m`, so the matrix has size
`m + 1`. These are the integral and positivity steps of the Gaussian lower-bound
roadmap; no quantitative estimate for the inverse Hilbert matrix is assumed.
-/

@[expose] public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory Matrix
open scoped BigOperators Interval
noncomputable section

/-- For [a maximum degree m](hyp:m), [the Hilbert moment matrix](goal) has
entry 1/(i + j + 1) at indices i and j, ranging from zero through m. -/
def gaussianHilbertMatrix (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun i j => 1 / ((i : ℕ) + (j : ℕ) + 1 : ℕ)

/-- [The Hilbert matrix quadratic form at coefficients v equals the integral
over the unit interval of the squared polynomial with those coefficients](goal). -/
lemma gaussianHilbertMatrix_quad (m : ℕ) (v : Fin (m + 1) → ℝ) :
    v ⬝ᵥ (gaussianHilbertMatrix m *ᵥ v) =
      ∫ x in (0 : ℝ)..1, (∑ i, v i * x^(i : ℕ))^2 := by
  simp only [dotProduct, Matrix.mulVec, gaussianHilbertMatrix, Finset.mul_sum]
  simp_rw [pow_two, Fintype.sum_mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [show (fun x : ℝ => (v i * x^(i : ℕ)) * (v j * x^(j : ℕ))) =
          (fun x => (v i * v j) * x^((i : ℕ)+(j : ℕ))) by
        funext x; rw [pow_add]; ring]
      rw [intervalIntegral.integral_const_mul, integral_pow]
      push_cast
      ring
    · intros; apply Continuous.intervalIntegrable; fun_prop
  · intros; apply Continuous.intervalIntegrable; fun_prop

/-- [The Hilbert moment matrix of degrees zero through m is positive definite](goal). -/
lemma gaussianHilbertMatrix_posDef (m : ℕ) : (gaussianHilbertMatrix m).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp [Matrix.conjTranspose_apply, gaussianHilbertMatrix, add_comm]
  · intro v hv
    simp only [star_trivial]
    rw [gaussianHilbertMatrix_quad]
    apply (Causalean.Stat.Nonparametric.LocalPolynomial.radialPolynomialEnergy_pos m hv).trans_le
    rw [Causalean.Stat.Nonparametric.LocalPolynomial.radialPolynomialEnergy_eq_integral]
    apply intervalIntegral.integral_mono_on (by norm_num)
    · apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
    · intro x hx
      exact mul_le_of_le_one_right (sq_nonneg _) hx.2

/-- [Diagonal entry i of the inverse Hilbert matrix equals the determinant obtained
by deleting row and column i, divided by the determinant of the full matrix](goal).

This includes the size-one matrix, whose minor is empty. -/
lemma gaussianHilbertMatrix_inverse_diagonal (m : ℕ) (i : Fin (m + 1)) :
    (gaussianHilbertMatrix m)⁻¹ i i =
      (gaussianHilbertMatrix m |>.submatrix i.succAbove i.succAbove).det /
        (gaussianHilbertMatrix m).det := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_fin_succ_eq_det_submatrix]
  have heven : (-1 : ℝ)^((i : ℕ) + (i : ℕ)) = 1 := by
    rw [← two_mul, pow_mul]
    norm_num
  rw [heven, one_mul, Ring.inverse_eq_inv]
  ring

/-- [The trace of the inverse Hilbert matrix equals the sum of its principal
minor determinants divided by the full matrix determinant](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma gaussianHilbertMatrix_inverse_trace (m : ℕ) :
    (gaussianHilbertMatrix m)⁻¹.trace =
      ∑ i : Fin (m + 1),
        (gaussianHilbertMatrix m |>.submatrix i.succAbove i.succAbove).det /
          (gaussianHilbertMatrix m).det := by
  simp only [Matrix.trace, Matrix.diag, gaussianHilbertMatrix_inverse_diagonal]

/-- For [a matrix size n](hyp:n) and [a natural-number index i](hyp:i),
[the Hilbert cofactor weight](goal) is (2i + 1) times the square of the binomial
coefficient choosing n − i − 1 from n + i, times the square of the binomial
coefficient choosing i from 2i.

This definition does not assert its equality to an inverse matrix entry. -/
def gaussianHilbertCofactorWeight (n i : ℕ) : ℕ :=
  (2*i+1) * (n+i).choose (n-i-1)^2 * (2*i).choose i^2

/-- If [i is less than n](hyp:hi), then [the product of the binomial coefficients
choosing n − i − 1 from n + i and i from 2i, multiplied by
(2i + 1)(i!)²(n − i − 1)!, equals (n + i)!](goal). -/
lemma gaussianHilbertCofactor_factorial (n i : ℕ) (hi : i < n) :
    (n+i).choose (n-i-1) * (2*i).choose i * (2*i+1) *
      i.factorial^2 * (n-i-1).factorial = (n+i).factorial := by
  have h₁ := Nat.choose_mul_factorial_mul_factorial
    (show n-i-1 ≤ n+i by omega)
  have h₂ := Nat.choose_mul_factorial_mul_factorial (show i ≤ 2*i by omega)
  rw [show n+i-(n-i-1) = 2*i+1 by omega, Nat.factorial_succ] at h₁
  rw [show 2*i-i = i by omega] at h₂
  calc
    _ = (n+i).choose (n-i-1) * (n-i-1).factorial * (2*i+1) *
        ((2*i).choose i * i.factorial * i.factorial) := by ring
    _ = (n+i).choose (n-i-1) * (n-i-1).factorial *
        ((2*i+1) * (2*i).factorial) := by rw [h₂]; ring
    _ = _ := h₁

/-- If [i is less than n](hyp:hi), then [the Hilbert cofactor weight at n and i,
multiplied by (2i + 1)(i!)⁴((n − i − 1)!)², equals ((n + i)!)²](goal). -/
lemma gaussianHilbertCofactorWeight_factorial (n i : ℕ) (hi : i < n) :
    gaussianHilbertCofactorWeight n i * (2*i+1) * i.factorial^4 *
        (n-i-1).factorial^2 = (n+i).factorial^2 := by
  calc
    _ = ((n+i).choose (n-i-1) * (2*i).choose i * (2*i+1) *
        i.factorial^2 * (n-i-1).factorial)^2 := by
      unfold gaussianHilbertCofactorWeight
      ring
    _ = _ := congrArg (fun x : ℕ => x^2) (gaussianHilbertCofactor_factorial n i hi)

/-- If [i is less than n](hyp:hi), then [the Hilbert cofactor weight equals
((n + i)!)² divided by (2i + 1)(i!)⁴((n − i − 1)!)², as a real number](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma gaussianHilbertCofactorWeight_eq_factorial_ratio (n i : ℕ) (hi : i < n) :
    (gaussianHilbertCofactorWeight n i : ℝ) =
      ((n+i).factorial : ℝ)^2 /
        ((2*(i : ℝ)+1) * (i.factorial : ℝ)^4 * ((n-i-1).factorial : ℝ)^2) := by
  apply (eq_div_iff (by positivity)).mpr
  simp only [← mul_assoc]
  exact_mod_cast gaussianHilbertCofactorWeight_factorial n i hi

/-- If [i is less than n](hyp:hi), then [the Hilbert cofactor weight at n and i
is at most 2n times 256 to the power n](goal). -/
lemma gaussianHilbertCofactorWeight_le (n i : ℕ) (hi : i < n) :
    gaussianHilbertCofactorWeight n i ≤ 2*n*256^n := by
  have h₁ := Nat.choose_le_two_pow (n+i) (n-i-1)
  have h₂ := Nat.choose_le_two_pow (2*i) i
  calc
    gaussianHilbertCofactorWeight n i ≤
        (2*n) * (2^(n+i))^2 * (2^(2*i))^2 := by
      unfold gaussianHilbertCofactorWeight
      gcongr <;> omega
    _ = (2*n) * 2^(2*n+6*i) := by
      rw [← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
      congr 2
      omega
    _ ≤ (2*n) * 2^(8*n) := by
      gcongr <;> omega
    _ = 2*n*256^n := by
      rw [show 256 = 2^8 by norm_num, ← pow_mul]

/-- [The sum of the Hilbert cofactor weights over indices zero through n − 1
is at most 2n² times 256 to the power n](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma gaussianHilbertCofactorWeight_sum_le (n : ℕ) :
    (∑ i : Fin n, gaussianHilbertCofactorWeight n i) ≤ 2*n^2*256^n := by
  calc
    (∑ i : Fin n, gaussianHilbertCofactorWeight n i) ≤
        ∑ _ : Fin n, 2*n*256^n :=
      Finset.sum_le_sum fun i _ => gaussianHilbertCofactorWeight_le n i i.isLt
    _ = 2*n^2*256^n := by simp; ring

/-- For [a real scale σ](hyp:sigma), [a degree i](hyp:i), and [a real argument
x](hyp:x), [the scalar Gaussian feature](goal) is exp(−x²/(2σ²)) times x to
the power i, divided by σ to the power i times the square root of i!. -/
def gaussianScalarFeature (sigma : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-x^2/(2*sigma^2)) * x^i / (sigma^i * Real.sqrt (i.factorial : ℝ))

/-- For [a real scale σ](hyp:sigma) and [a degree i](hyp:i), [the Gaussian
feature diagonal factor](goal) is the reciprocal of the product of σ to the
power i and the square root of i!. -/
def gaussianFeatureDiagonal (sigma : ℝ) (i : ℕ) : ℝ :=
  1 / (sigma^i * Real.sqrt (i.factorial : ℝ))

/-- [The scalar Gaussian feature of degree i at x factors into the Gaussian
weight exp(−x²/(2σ²)), the degree-i diagonal factor, and x to the power i](goal). -/
lemma gaussianScalarFeature_factor (sigma : ℝ) (i : ℕ) (x : ℝ) :
    gaussianScalarFeature sigma i x =
      Real.exp (-x^2/(2*sigma^2)) * (gaussianFeatureDiagonal sigma i * x^i) := by
  unfold gaussianScalarFeature gaussianFeatureDiagonal
  ring

/-- [Every scalar Gaussian feature is continuous in its real argument](goal). -/
@[fun_prop] lemma gaussianScalarFeature_continuous (sigma : ℝ) (i : ℕ) :
    Continuous (gaussianScalarFeature sigma i) := by
  unfold gaussianScalarFeature
  fun_prop

/-- For [a real scale σ](hyp:sigma) and [a maximum degree m](hyp:m),
[the scalar Gaussian Gram matrix](goal) has entries equal to the integrals
over the unit interval of products of Gaussian features of degrees zero through m. -/
def gaussianScalarGram (sigma : ℝ) (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun i j => ∫ x in (0 : ℝ)..1,
    gaussianScalarFeature sigma i x * gaussianScalarFeature sigma j x

/-- [The scalar Gaussian Gram quadratic form at coefficients v equals the
integral over the unit interval of the squared linear combination of Gaussian
features with coefficients v](goal). -/
lemma gaussianScalarGram_quad (sigma : ℝ) (m : ℕ) (v : Fin (m + 1) → ℝ) :
    v ⬝ᵥ (gaussianScalarGram sigma m *ᵥ v) =
      ∫ x in (0 : ℝ)..1, (∑ i, v i * gaussianScalarFeature sigma i x)^2 := by
  simp only [dotProduct, Matrix.mulVec, gaussianScalarGram, Finset.mul_sum]
  simp_rw [pow_two, Fintype.sum_mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [show (fun x => (v i * gaussianScalarFeature sigma i x) *
          (v j * gaussianScalarFeature sigma j x)) =
          (fun x => (v i * v j) * (gaussianScalarFeature sigma i x *
            gaussianScalarFeature sigma j x)) by funext x; ring,
        intervalIntegral.integral_const_mul]
      ring
    · intros; apply Continuous.intervalIntegrable; fun_prop
  · intros; apply Continuous.intervalIntegrable; fun_prop

/-- If [σ is positive](hyp:hsigma), then [the Gaussian Gram quadratic form at v
is at least exp(−1/σ²) times the Hilbert quadratic form at v rescaled
coordinatewise by the Gaussian feature diagonal factors](goal). -/
lemma gaussianScalarGram_hilbert_lower (sigma : ℝ) (hsigma : 0 < sigma)
    (m : ℕ) (v : Fin (m + 1) → ℝ) :
    Real.exp (-1/sigma^2) *
        ((fun i : Fin (m + 1) => gaussianFeatureDiagonal sigma i * v i) ⬝ᵥ
          (gaussianHilbertMatrix m *ᵥ
            (fun i : Fin (m + 1) => gaussianFeatureDiagonal sigma i * v i))) ≤
      v ⬝ᵥ (gaussianScalarGram sigma m *ᵥ v) := by
  rw [gaussianHilbertMatrix_quad, gaussianScalarGram_quad,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num)
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop
  · intro x hx
    have hsum : (∑ i : Fin (m + 1), v i * gaussianScalarFeature sigma i x) =
        Real.exp (-x^2/(2*sigma^2)) *
          ∑ i : Fin (m + 1), (gaussianFeatureDiagonal sigma i * v i) * x^(i : ℕ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [gaussianScalarFeature_factor]
      ring
    rw [hsum, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hx2 : x^2 ≤ 1 := by nlinarith [hx.1, hx.2]
    have hs2 : 0 < sigma^2 := sq_pos_of_pos hsigma
    norm_num
    field_simp
    nlinarith

/-- If [σ is positive](hyp:hsigma), then [the Gaussian feature diagonal factor
is strictly positive at every degree](goal). -/
lemma gaussianFeatureDiagonal_pos (sigma : ℝ) (hsigma : 0 < sigma) (i : ℕ) :
    0 < gaussianFeatureDiagonal sigma i := by
  unfold gaussianFeatureDiagonal
  positivity

/-- [The square of the degree-i Gaussian feature diagonal factor equals
the i-th power of the reciprocal of σ² divided by i!](goal). -/
lemma gaussianFeatureDiagonal_sq (sigma : ℝ) (i : ℕ) :
    gaussianFeatureDiagonal sigma i ^ 2 = (sigma^2)⁻¹^i / (i.factorial : ℝ) := by
  unfold gaussianFeatureDiagonal
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul,
    mul_comm i 2, pow_mul, inv_pow]
  ring

/-- If [i is at most m](hyp:hi), then [the square of the degree-i Gaussian
feature diagonal factor is at least the minimum of one and the m-th power
of the reciprocal of σ², divided by m!](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma gaussianFeatureDiagonal_lower (sigma : ℝ)
    (m i : ℕ) (hi : i ≤ m) :
    min 1 ((sigma^2)⁻¹^m) / (m.factorial : ℝ) ≤
      gaussianFeatureDiagonal sigma i ^ 2 := by
  rw [gaussianFeatureDiagonal_sq]
  have ha : 0 ≤ (sigma^2)⁻¹ := by positivity
  have hpower : min 1 ((sigma^2)⁻¹^m) ≤ (sigma^2)⁻¹^i := by
    by_cases h : (sigma^2)⁻¹ ≤ 1
    · exact (min_le_right _ _).trans (pow_le_pow_of_le_one ha h hi)
    · exact (min_le_left _ _).trans (one_le_pow₀ (le_of_not_ge h))
  have hfac : (i.factorial : ℝ) ≤ (m.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le hi
  exact div_le_div₀ (by positivity) hpower (by positivity) hfac

/-- If [σ is positive](hyp:hsigma) and [i is at most m](hyp:hi), then [the
square of the degree-i Gaussian feature diagonal factor is at least
exp(−(2|log σ| + 1)m log(e + m))](goal).

The zero-degree endpoint is included. -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma gaussianFeatureDiagonal_exp_lower (sigma : ℝ) (hsigma : 0 < sigma)
    (m i : ℕ) (hi : i ≤ m) :
    Real.exp (-(2 * |Real.log sigma| + 1) * (m : ℝ) *
        Real.log (Real.exp 1 + (m : ℝ))) ≤ gaussianFeatureDiagonal sigma i ^ 2 := by
  have him : (i : ℝ) ≤ m := by exact_mod_cast hi
  have hL : 1 ≤ Real.log (Real.exp 1 + (m : ℝ)) := by
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _)
        (le_add_of_nonneg_right (show 0 ≤ (m : ℝ) by positivity))
  have hfac : (i.factorial : ℝ) ≤ (Real.exp 1 + (m : ℝ))^i := by
    calc
      _ ≤ (i : ℝ)^i := by exact_mod_cast Nat.factorial_le_pow i
      _ ≤ _ := pow_le_pow_left₀ (by positivity)
        (him.trans (le_add_of_nonneg_left (Real.exp_pos _).le)) _
  have hlogfac := Real.log_le_log (by positivity : 0 < (i.factorial : ℝ)) hfac
  rw [Real.log_pow] at hlogfac
  have hscale : 2 * (i : ℝ) * Real.log sigma ≤
      2 * |Real.log sigma| * (m : ℝ) := by
    have h₁ := mul_le_mul_of_nonneg_left (le_abs_self (Real.log sigma))
      (show 0 ≤ 2 * (i : ℝ) by positivity)
    have h₂ := mul_le_mul_of_nonneg_left him (show 0 ≤ 2 * |Real.log sigma| by positivity)
    nlinarith
  have hscaleL := mul_le_mul_of_nonneg_left hL
    (show 0 ≤ 2 * |Real.log sigma| * (m : ℝ) by positivity)
  have hfacL := mul_le_mul_of_nonneg_right him
    (show 0 ≤ Real.log (Real.exp 1 + (m : ℝ)) by linarith)
  apply (Real.le_log_iff_exp_le (sq_pos_of_pos
    (gaussianFeatureDiagonal_pos sigma hsigma i))).mp
  rw [gaussianFeatureDiagonal_sq, Real.log_div (by positivity) (by positivity),
    Real.log_pow, Real.log_inv, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  nlinarith

/-- If [σ is positive](hyp:hsigma), then [the scalar Gaussian Gram matrix
of degrees zero through m is positive definite](goal). -/
lemma gaussianScalarGram_posDef (sigma : ℝ) (hsigma : 0 < sigma) (m : ℕ) :
    (gaussianScalarGram sigma m).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, gaussianScalarGram]
    congr 1
    funext x
    ring
  · intro v hv
    simp only [star_trivial]
    have hw : (fun i : Fin (m + 1) => gaussianFeatureDiagonal sigma i * v i) ≠ 0 := by
      intro hz
      apply hv
      funext i
      have hi := congrFun hz i
      exact (mul_eq_zero.mp hi).resolve_left (gaussianFeatureDiagonal_pos sigma hsigma i).ne'
    exact (mul_pos (Real.exp_pos _)
      ((gaussianHilbertMatrix_posDef m).dotProduct_mulVec_pos hw)).trans_le
        (gaussianScalarGram_hilbert_lower sigma hsigma m v)

/-- [On the one-dimensional unit cube, the Gaussian feature with index i
equals the scalar Gaussian feature of degree i evaluated at the sole coordinate](goal). -/
lemma gaussianFeature_one_coordinate (sigma : ℝ) (i : ℕ) (x : Cube 1) :
    gaussianFeature 1 sigma (fun _ => i) x = gaussianScalarFeature sigma i (x 0) := by
  have hnorm : ‖cubeEuclid 1 x‖^2 = (x 0 : ℝ)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [cubeEuclid]
  simp [gaussianFeature, gaussianWeight, gaussianScalarFeature, hnorm]

/-- [Integrating f of the sole coordinate over the one-dimensional unit cube
equals integrating f over the unit interval](goal). -/
lemma cube_one_integral (f : ℝ → ℝ) :
    (∫ x : Cube 1, f (x 0) ∂cubeMeasure 1) = ∫ x in (0 : ℝ)..1, f x := by
  have hpi := (measurePreserving_piUnique
    (fun _ : Fin 1 => (volume : Measure unitInterval))).integral_comp'
      (fun x : unitInterval => f x)
  have hsub := unitInterval.measurePreserving_coe.integral_comp
    unitInterval.measurableEmbedding_coe f
  calc
    _ = ∫ x : unitInterval, f x := by simpa [cubeMeasure] using hpi
    _ = ∫ x in Set.Icc (0 : ℝ) 1, f x := hsub
    _ = ∫ x in (0 : ℝ)..1, f x := by
      rw [intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]

/-- [Entry (i, j) of the scalar Gaussian Gram matrix equals the integral over
the one-dimensional unit cube of the product of Gaussian features indexed
by i and j](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma gaussianScalarGram_eq_cube (sigma : ℝ) (m : ℕ) (i j : Fin (m + 1)) :
    gaussianScalarGram sigma m i j =
      ∫ x : Cube 1, gaussianFeature 1 sigma (fun _ => (i : ℕ)) x *
        gaussianFeature 1 sigma (fun _ => (j : ℕ)) x ∂cubeMeasure 1 := by
  simp_rw [gaussianFeature_one_coordinate]
  exact (cube_one_integral (fun x =>
    gaussianScalarFeature sigma i x * gaussianScalarFeature sigma j x)).symm

end
end Papers.CateLrNov22.Prior
