module

public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section

/-!
Finite coefficient bounds for the actual stock shifted-Legendre polynomial.

The stock orientation is L_1(x)=1-2x, with coefficient
(-1)^k choose(n,k) choose(n+k,n). The raw coefficient one-norm is bounded
by 8^n, including n=0. The last lemma records the exact sqrt(2n+1)
normalization used by the frozen WeightedPolynomial functions.
No multivariate polynomial identity or Gram estimate is assumed or proved here.
-/

namespace Papers.CateLrNov22.Prior.LegendreBounds.ShiftedLegendreCoefficients

open scoped BigOperators

noncomputable section

/-- For [degree n](hyp:n), [the real shifted Legendre polynomial](goal) is the integer
shifted Legendre polynomial with its coefficients regarded as real numbers. -/
def realShiftedLegendre (n : ℕ) : Polynomial ℝ :=
  (Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ)

/-- [Evaluating the real shifted Legendre polynomial of degree n at x gives the same value
as evaluating the integer shifted Legendre polynomial at x in the real numbers](goal). -/
theorem realShiftedLegendre_eval (n : ℕ) (x : ℝ) :
    (realShiftedLegendre n).eval x = Polynomial.aeval x (Polynomial.shiftedLegendre n) := by
  simp [realShiftedLegendre, Polynomial.eval_map, Polynomial.aeval_def]

/-- [The coefficient of degree k in the shifted Legendre polynomial of degree n is
(−1) to the power k times the binomial coefficients “n choose k” and “n+k choose n”](goal). -/
theorem coeff_realShiftedLegendre (n k : ℕ) :
    (realShiftedLegendre n).coeff k =
      (-1 : ℝ) ^ k * (n.choose k : ℝ) * ((n + k).choose n : ℝ) := by
  simp [realShiftedLegendre, Polynomial.coeff_shiftedLegendre]

/-- [The absolute value of the coefficient of degree k in the shifted Legendre polynomial of degree n
equals the product of the binomial coefficients “n choose k” and “n+k choose n”](goal). -/
theorem abs_coeff_realShiftedLegendre (n k : ℕ) :
    |(realShiftedLegendre n).coeff k| =
      (n.choose k : ℝ) * ((n + k).choose n : ℝ) := by
  rw [coeff_realShiftedLegendre]
  simp [abs_mul, abs_pow]

/-- If [k is at most n](hyp:hk), [the binomial coefficient “n+k choose n” is at most 2 to the power 2n](goal). -/
theorem choose_factor_le (n k : ℕ) (hk : k ≤ n) :
    (n + k).choose n ≤ 2 ^ (2 * n) := by
  exact (Nat.choose_le_two_pow (n + k) n).trans
    (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℕ)) (by omega))

/-- [Summing the products of “n choose k” and “n+k choose n” over k from zero through n
gives at most 8 to the power n](goal). -/
theorem choose_product_sum_le (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), n.choose k * (n + k).choose n) ≤ 8 ^ n := by
  calc
    (∑ k ∈ Finset.range (n + 1), n.choose k * (n + k).choose n) ≤
        ∑ k ∈ Finset.range (n + 1), n.choose k * 2 ^ (2 * n) := by
      apply Finset.sum_le_sum
      intro k hk
      exact Nat.mul_le_mul_left (n.choose k)
        (choose_factor_le n k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    _ = (∑ k ∈ Finset.range (n + 1), n.choose k) * 2 ^ (2 * n) :=
      (Finset.sum_mul ..).symm
    _ = 2 ^ n * 2 ^ (2 * n) := by rw [Nat.sum_range_choose]
    _ = 8 ^ n := by
      rw [← pow_add, show n + 2 * n = 3 * n by omega, pow_mul]
      norm_num

/-- [For any nonnegative integers n and k, the product of “n choose k” and “n+k choose n”
is at most 8 to the power n](goal). -/
theorem choose_product_le (n k : ℕ) : n.choose k * (n + k).choose n ≤ 8 ^ n := by
  by_cases hk : k ≤ n
  · have hterm : n.choose k * (n + k).choose n ≤
        ∑ j ∈ Finset.range (n + 1), n.choose j * (n + j).choose n :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (n.choose j * (n + j).choose n))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    exact hterm.trans (choose_product_sum_le n)
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)]

/-- [Every coefficient of the real shifted Legendre polynomial of degree n has absolute value
at most 8 to the power n, including coefficients indexed above n](goal). -/
-- keep: Public mathematical interface retained under the proof-preservation contract.
theorem abs_coeff_le (n k : ℕ) : |(realShiftedLegendre n).coeff k| ≤ (8 : ℝ) ^ n := by
  rw [abs_coeff_realShiftedLegendre]
  exact_mod_cast choose_product_le n k

/-- [The sum of the absolute values of the coefficients of degrees zero through n in the real
shifted Legendre polynomial of degree n is at most 8 to the power n](goal). -/
theorem coeff_sum_range_le (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), |(realShiftedLegendre n).coeff k|) ≤ (8 : ℝ) ^ n := by
  simp_rw [abs_coeff_realShiftedLegendre]
  exact_mod_cast choose_product_sum_le n

/-- [The sum of the absolute values of all nonzero coefficients of the real shifted Legendre
polynomial of degree n is at most 8 to the power n](goal). -/
-- keep: Public mathematical interface retained under the proof-preservation contract.
theorem coeff_sum_support_le (n : ℕ) :
    (∑ k ∈ (realShiftedLegendre n).support, |(realShiftedLegendre n).coeff k|) ≤
      (8 : ℝ) ^ n := by
  have hdeg : (realShiftedLegendre n).natDegree < n + 1 := by
    calc
      _ ≤ (Polynomial.shiftedLegendre n).natDegree := Polynomial.natDegree_map_le
      _ < n + 1 := by simp
  have hrange : (∑ k ∈ (realShiftedLegendre n).support, |(realShiftedLegendre n).coeff k|) =
      ∑ k ∈ Finset.range (n + 1), |(realShiftedLegendre n).coeff k| := by
    change (realShiftedLegendre n).sum (fun _ c => |c|) = _
    exact (realShiftedLegendre n).sum_over_range' (fun _ => abs_zero) (n + 1) hdeg
  rw [hrange]
  exact coeff_sum_range_le n

/-- [After multiplying the shifted Legendre polynomial of degree n by the square root of 2n+1,
the sum of the absolute values of its coefficients of degrees zero through n is at most
the square root of 2n+1 times 8 to the power n](goal). -/
theorem normalized_coeff_sum_range_le (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      |Real.sqrt (2 * (n : ℝ) + 1) * (realShiftedLegendre n).coeff k|) ≤
      Real.sqrt (2 * (n : ℝ) + 1) * (8 : ℝ) ^ n := by
  simp_rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg (2 * (n : ℝ) + 1))]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (coeff_sum_range_le n) (Real.sqrt_nonneg _)

end

end Papers.CateLrNov22.Prior.LegendreBounds.ShiftedLegendreCoefficients
