module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-!
Numeric growth of the actual polynomial/RKHS comparison factor.

The exponent uses m+1, so the estimate includes m=0 and its nontrivial
factor exp(d/sigma^2). This file proves no spectral theorem and assumes
no growth profile. The numeric statements hold for every real sigma;
the actual Gaussian-H caller separately carries sigma>0.
-/

namespace Papers.CateLrNov22.Prior.GaussianPolynomialGrowth

noncomputable section
/-- If [t is nonnegative](hyp:ht), then [log(e+t) is at least one](goal). -/
lemma one_le_log_input {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ Real.log (Real.exp 1+t) := by
  calc
    1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos 1) (by linarith)


/-- For [dimension d](hyp:d), [real bandwidth σ](hyp:σ), and [polynomial order m](hyp:m),
[the polynomial comparison factor](goal) is exp(d/σ²) times (m+1) raised to 2d,
64 raised to dm, max(1,σ) raised to 2dm, and the factorial of m raised to d. -/
def polynomialFactor (d : ℕ) (σ : ℝ) (m : ℕ) : ℝ :=
  Real.exp ((d : ℝ) / σ ^ 2) * ((m : ℝ) + 1) ^ (2 * d) *
    (64 : ℝ) ^ (d * m) * (max 1 σ) ^ (2 * d * m) * (m.factorial : ℝ) ^ d

/-- [The polynomial comparison factor is strictly positive for every dimension, real
bandwidth, and polynomial order, including dimension or order zero](goal). -/
theorem polynomialFactor_pos (d : ℕ) (σ : ℝ) (m : ℕ) : 0 < polynomialFactor d σ m := by
  have hB : 0 < max 1 σ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  unfold polynomialFactor
  positivity

/-- [At polynomial order zero, the comparison factor equals exp(d/σ²)](goal). -/
theorem polynomialFactor_zero (d : ℕ) (σ : ℝ) :
    polynomialFactor d σ 0 = Real.exp ((d : ℝ) / σ ^ 2) := by
  simp [polynomialFactor]

/-- [In dimension zero, the polynomial comparison factor equals one for every real
bandwidth and polynomial order](goal). -/
-- keep: Public RKHS/spectral interface retained for standalone checks and reuse.
theorem polynomialFactor_dimension_zero (σ : ℝ) (m : ℕ) : polynomialFactor 0 σ m = 1 := by
  simp [polynomialFactor]

/-- For [dimension d](hyp:d) and [real bandwidth σ](hyp:σ), [the growth constant](goal)
is one plus d times the sum of 1/σ², three, log 64, and twice log max(1,σ). -/
def growthConstant (d : ℕ) (σ : ℝ) : ℝ :=
  1 + (d : ℝ) * (1 / σ ^ 2 + 3 + Real.log 64 + 2 * Real.log (max 1 σ))

/-- [The growth constant is strictly positive for every dimension and real bandwidth](goal). -/
theorem growthConstant_pos (d : ℕ) (σ : ℝ) : 0 < growthConstant d σ := by
  have h64 : 0 ≤ Real.log 64 := Real.log_nonneg (by norm_num)
  have hB : 0 ≤ Real.log (max 1 σ) := Real.log_nonneg (le_max_left _ _)
  unfold growthConstant
  positivity

/-- [For every nonnegative integer m, its factorial is at most (m+1) raised to m](goal). -/
theorem factorial_le_succ_pow (m : ℕ) : m.factorial ≤ (m + 1) ^ m :=
  (Nat.factorial_le_pow m).trans (Nat.pow_le_pow_left m.le_succ m)

/-- [The logarithm of the factorial of any nonnegative integer m is at most m times
log(m+1)](goal). -/
theorem log_factorial_le (m : ℕ) :
    Real.log (m.factorial : ℝ) ≤ (m : ℝ) * Real.log ((m : ℝ) + 1) := by
  have hf : (m.factorial : ℝ) ≤ ((m : ℝ) + 1) ^ m := by
    exact_mod_cast factorial_le_succ_pow m
  have h := Real.log_le_log (by positivity : (0 : ℝ) < m.factorial) hf
  simpa only [Real.log_pow] using h

/-- [For every nonnegative integer m, log(m+1) is at most log(e+m)](goal). -/
theorem log_succ_le_log_input (m : ℕ) :
    Real.log ((m : ℝ) + 1) ≤ Real.log (Real.exp 1 + (m : ℝ)) := by
  apply Real.log_le_log (by positivity)
  have he : 1 ≤ Real.exp (1 : ℝ) := Real.one_le_exp_iff.mpr (by norm_num)
  linarith

/-- [The logarithm of the polynomial comparison factor equals d/σ² plus 2d log(m+1),
dm log 64, 2dm log max(1,σ), and d times the logarithm of the factorial of m](goal). -/
theorem polynomialFactor_log (d : ℕ) (σ : ℝ) (m : ℕ) :
    Real.log (polynomialFactor d σ m) =
      (d : ℝ) / σ ^ 2 + 2 * (d : ℝ) * Real.log ((m : ℝ) + 1) +
      (d : ℝ) * (m : ℝ) * Real.log 64 +
      2 * (d : ℝ) * (m : ℝ) * Real.log (max 1 σ) +
      (d : ℝ) * Real.log (m.factorial : ℝ) := by
  have hB : 0 < max 1 σ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  unfold polynomialFactor
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- [The logarithm of the polynomial comparison factor is at most the growth constant
times (m+1) log(e+m), for every nonnegative integer order m](goal). -/
theorem polynomialFactor_log_le (d : ℕ) (σ : ℝ) (m : ℕ) :
    Real.log (polynomialFactor d σ m) ≤
      growthConstant d σ * ((m : ℝ) + 1) * Real.log (Real.exp 1 + (m : ℝ)) := by
  let L : ℝ := Real.log (Real.exp 1 + (m : ℝ))
  let T : ℝ := ((m : ℝ) + 1) * L
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hL : 1 ≤ L := one_le_log_input hm
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hT1 : 1 ≤ T := by
    dsimp [T]
    nlinarith [mul_nonneg hm hL0]
  have hLT : L ≤ T := by
    dsimp [T]
    nlinarith [mul_nonneg hm hL0]
  have hmT : (m : ℝ) ≤ T := by
    dsimp [T]
    nlinarith [mul_nonneg hm (sub_nonneg.mpr hL)]
  have hmLT : (m : ℝ) * L ≤ T := by dsimp [T]; linarith
  have hlog : Real.log ((m : ℝ) + 1) ≤ L := log_succ_le_log_input m
  have hfac : Real.log (m.factorial : ℝ) ≤ T :=
    (log_factorial_le m).trans ((mul_le_mul_of_nonneg_left hlog hm).trans hmLT)
  have h64 : 0 ≤ Real.log 64 := Real.log_nonneg (by norm_num)
  have hB : 0 ≤ Real.log (max 1 σ) := Real.log_nonneg (le_max_left _ _)
  have h0 := mul_le_mul_of_nonneg_left hT1 (show 0 ≤ (d : ℝ) / σ ^ 2 by positivity)
  have h1 := mul_le_mul_of_nonneg_left (hlog.trans hLT) (show 0 ≤ 2 * (d : ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hmT (show 0 ≤ (d : ℝ) * Real.log 64 by positivity)
  have h3 := mul_le_mul_of_nonneg_left hmT
    (show 0 ≤ 2 * (d : ℝ) * Real.log (max 1 σ) by positivity)
  have h4 := mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have hfinal : Real.log (polynomialFactor d σ m) ≤ growthConstant d σ * T := by
    rw [polynomialFactor_log]
    unfold growthConstant
    simp only [div_eq_mul_inv] at h0 ⊢
    nlinarith
  simpa only [T, L, mul_assoc] using hfinal

/-- [The polynomial comparison factor is at most the exponential of the growth
constant times (m+1) log(e+m)](goal). -/
theorem polynomialFactor_le_exp (d : ℕ) (σ : ℝ) (m : ℕ) :
    polynomialFactor d σ m ≤
      Real.exp (growthConstant d σ * ((m : ℝ) + 1) * Real.log (Real.exp 1 + (m : ℝ))) :=
  (Real.log_le_iff_le_exp (polynomialFactor_pos d σ m)).mp (polynomialFactor_log_le d σ m)

/-- [The reciprocal of the polynomial comparison factor is at least the exponential
of minus the growth constant times (m+1) log(e+m)](goal). -/
theorem polynomialFactor_inv_ge_exp (d : ℕ) (σ : ℝ) (m : ℕ) :
    Real.exp (-(growthConstant d σ * ((m : ℝ) + 1) * Real.log (Real.exp 1 + (m : ℝ)))) ≤
      (polynomialFactor d σ m)⁻¹ := by
  have h := one_div_le_one_div_of_le (polynomialFactor_pos d σ m) (polynomialFactor_le_exp d σ m)
  simpa only [one_div, ← Real.exp_neg] using h

/-- [For every dimension and real bandwidth, there is a positive constant C such that,
at every nonnegative integer order m, the polynomial comparison factor is at most
exp(C(m+1) log(e+m)) and its reciprocal is at least exp(−C(m+1) log(e+m))](goal). -/
-- keep: Public RKHS/spectral interface retained for standalone checks and reuse.
theorem polynomialFactor_growth (d : ℕ) (σ : ℝ) :
    ∃ C > 0, ∀ m : ℕ,
      polynomialFactor d σ m ≤ Real.exp (C * ((m : ℝ) + 1) * Real.log (Real.exp 1 + (m : ℝ))) ∧
      Real.exp (-(C * ((m : ℝ) + 1) * Real.log (Real.exp 1 + (m : ℝ)))) ≤
        (polynomialFactor d σ m)⁻¹ :=
  ⟨growthConstant d σ, growthConstant_pos d σ,
    fun m => ⟨polynomialFactor_le_exp d σ m, polynomialFactor_inv_ge_exp d σ m⟩⟩

end

end Papers.CateLrNov22.Prior.GaussianPolynomialGrowth
