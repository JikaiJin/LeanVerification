module

public import Causalean.Mathlib.Analysis.Approximation.Chebyshev.PolynomialOneNorm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
The one-dimensional polynomial core of the source Gaussian endpoint packet.
The polynomial is defined by the actual normalized finite Chebyshev sum and
then squared. Degree, endpoint, unit-interval bounds, monomial coefficient
control and the exact filled Jackson-kernel identity are proved here.
Uniform m^-2 integral comparisons are separate analytic obligations; they are
not postulated as fields or inferred from the unweighted angular kernel mass.
-/

@[expose] public section

namespace Papers.CateLrNov22.Prior.LocalizedPolynomial

open Polynomial MeasureTheory
open Causalean.Mathlib.Analysis.Approximation.Chebyshev
open Causalean.Mathlib.Analysis.JacksonApproximation
open scoped BigOperators ENNReal

noncomputable section

/-- For [a nonnegative integer order k](hyp:k), the [shifted Chebyshev polynomial](goal)
is the first-kind Chebyshev polynomial of order k evaluated at 2x − 1. -/
def shiftedT (k : ℕ) : ℝ[X] := (Polynomial.Chebyshev.T ℝ (k : ℤ)).comp (C 2 * X - 1)

/-- [The shifted Chebyshev polynomial of order k at x equals the first-kind Chebyshev
polynomial of order k at 2x − 1](goal). -/
theorem shiftedT_eval (k : ℕ) (x : ℝ) :
    (shiftedT k).eval x = (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (2*x-1) := by
  simp [shiftedT, Polynomial.eval_comp]

/-- [Every shifted Chebyshev polynomial takes the value one at x = 1](goal). -/
theorem shiftedT_eval_one (k : ℕ) : (shiftedT k).eval 1 = 1 := by
  norm_num [shiftedT_eval]

/-- [The degree of the shifted Chebyshev polynomial of order k is at most k](goal). -/
theorem shiftedT_natDegree_le (k : ℕ) : (shiftedT k).natDegree ≤ k := by
  have hlin : (C (2 : ℝ)*X-1).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  unfold shiftedT
  calc
    _ ≤ (Polynomial.Chebyshev.T ℝ (k : ℤ)).natDegree * (C (2 : ℝ)*X-1).natDegree :=
      natDegree_comp_le
    _ ≤ k * 1 := by rw [Polynomial.Chebyshev.natDegree_T]; simpa using Nat.mul_le_mul_left k hlin
    _ = k := Nat.mul_one k

/-- [The order-k Chebyshev polynomial shifted by 2x − 1 equals (−1) to the power k
times the order-k Chebyshev polynomial shifted by 1 − 2x](goal). -/
theorem shiftedT_eq_signed_shiftedCheb (k : ℕ) :
    shiftedT k = ((((k : ℤ).negOnePow : ℤ) : ℝ)) • shiftedCheb k := by
  apply Polynomial.funext
  intro x
  simp only [shiftedT, shiftedCheb, Polynomial.eval_comp, Polynomial.eval_smul,
    smul_eq_mul, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  simpa only [show -(1-2*x) = 2*x-1 by ring] using
    Polynomial.Chebyshev.T_eval_neg (R := ℝ) (k : ℤ) (1-2*x)

/-- [Multiplying a real polynomial by a real scalar multiplies the sum of its absolute
monomial coefficients by the absolute value of that scalar](goal). -/
theorem coeffOneNorm_smul (c : ℝ) (p : ℝ[X]) :
    polynomialCoeffOneNorm (c • p) = |c| * polynomialCoeffOneNorm p := by
  rw [polynomialCoeffOneNorm_range (c • p)
      (lt_of_le_of_lt (natDegree_smul_le _ _) (Nat.lt_succ_self _)),
    polynomialCoeffOneNorm_range p (Nat.lt_succ_self _)]
  simp only [coeff_smul, smul_eq_mul, abs_mul, Finset.mul_sum]

/-- [The sum of the absolute monomial coefficients of the constant polynomial c
equals the absolute value of c](goal). -/
theorem coeffOneNorm_C (c : ℝ) : polynomialCoeffOneNorm (C c) = |c| := by
  rw [polynomialCoeffOneNorm_range (C c) (m := 1) (by simp)]
  simp

/-- [The sum of the absolute monomial coefficients of the sum of two real polynomials
is at most the sum of their respective absolute coefficient sums](goal). -/
theorem coeffOneNorm_add_le (p q : ℝ[X]) :
    polynomialCoeffOneNorm (p+q) ≤ polynomialCoeffOneNorm p + polynomialCoeffOneNorm q := by
  have hneg : polynomialCoeffOneNorm (-q) = polynomialCoeffOneNorm q := by
    simpa using coeffOneNorm_smul (-1) q
  simpa only [sub_neg_eq_add, hneg] using polynomialCoeffOneNorm_sub_le p (-q)

/-- [For any finite family of real polynomials, the sum of the absolute monomial
coefficients of their sum is at most the sum of their absolute coefficient sums](goal). -/
theorem coeffOneNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) :
    polynomialCoeffOneNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polynomialCoeffOneNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polynomialCoeffOneNorm, polyCoeffL1]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (coeffOneNorm_add_le _ _).trans (by linarith)

/-- [The sum of the absolute monomial coefficients of every real polynomial is
nonnegative](goal). -/
theorem coeffOneNorm_nonneg (p : ℝ[X]) : 0 ≤ polynomialCoeffOneNorm p :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

/-- [The sum of the absolute monomial coefficients of the shifted Chebyshev polynomial
of order k is at most 7 to the power k](goal). -/
theorem shiftedT_coeffOneNorm_le (k : ℕ) : polynomialCoeffOneNorm (shiftedT k) ≤ (7 : ℝ)^k := by
  rw [shiftedT_eq_signed_shiftedCheb, coeffOneNorm_smul]
  simpa only [abs_unit_intCast, one_mul] using shiftedCheb_coeffL1_le k

/-- If [x lies in the closed unit interval](hyp:hx), [the absolute value of the shifted
Chebyshev polynomial of any order k at x is at most one](goal). -/
theorem shiftedT_abs_le_one (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(shiftedT k).eval x| ≤ 1 := by
  rw [shiftedT_eval]
  apply Polynomial.Chebyshev.abs_eval_T_real_le_one
  exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- For [a nonnegative integer n](hyp:n), the [Fejér numerator of order n + 1](goal)
is n + 1 plus twice the sum of (n − j) times the shifted Chebyshev polynomial
of order j + 1, for j from zero through n − 1. -/
def numerator (n : ℕ) : ℝ[X] :=
  C ((n : ℝ)+1) + (2 : ℝ) •
    ∑ j ∈ Finset.range n, ((n : ℝ)-(j : ℝ)) • shiftedT (j+1)

/-- For [a nonnegative integer m](hyp:m), the [normalized polynomial A of order m](goal)
is the Fejér numerator indexed by m − 1 multiplied by the reciprocal of m squared,
with natural-number subtraction truncated at zero and the reciprocal of zero taken as zero. -/
def A (m : ℕ) : ℝ[X] := ((m : ℝ)^2)⁻¹ • numerator (m-1)

/-- For [a nonnegative integer m](hyp:m), the [endpoint polynomial q of order m](goal)
is the square of the normalized polynomial A of order m. -/
def q (m : ℕ) : ℝ[X] := (A m)^2

/-- [The Fejér numerator indexed by n at x equals n + 1 plus twice the sum of
(n − j) times the shifted Chebyshev polynomial of order j + 1 at x,
for j from zero through n − 1](goal). -/
theorem numerator_eval (n : ℕ) (x : ℝ) :
    (numerator n).eval x = (n : ℝ)+1 + 2 *
      ∑ j ∈ Finset.range n, ((n : ℝ)-(j : ℝ)) * (shiftedT (j+1)).eval x := by
  simp [numerator, Polynomial.eval_finsetSum, Polynomial.eval_smul]

/-- [The constant n + 1 plus twice the sum of n − j for j from zero through n − 1
equals (n + 1) squared](goal). -/
theorem triangular_mass (n : ℕ) :
    (n : ℝ)+1 + 2*(∑ j ∈ Finset.range n, ((n : ℝ)-(j : ℝ))) = ((n : ℝ)+1)^2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hsum : (∑ j ∈ Finset.range n, (((n : ℝ)+1)-(j : ℝ))) =
        (∑ j ∈ Finset.range n, ((n : ℝ)-(j : ℝ))) + n := by
      calc
        _ = ∑ j ∈ Finset.range n, (((n : ℝ)-(j : ℝ))+1) := by
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = _ := by simp [Finset.sum_add_distrib]
    simp only [Nat.cast_add, Nat.cast_one, Finset.sum_range_succ]
    rw [hsum]
    nlinarith

/-- [The Fejér numerator indexed by n takes the value (n + 1) squared at x = 1](goal). -/
theorem numerator_eval_one (n : ℕ) : (numerator n).eval 1 = ((n : ℝ)+1)^2 := by
  simpa only [numerator_eval, shiftedT_eval_one, mul_one] using triangular_mass n

-- keep: Public RKHS/spectral interface retained for standalone checks and reuse.
/-- If [m is positive](hyp:hm), [the normalized polynomial A of order m at x equals
the sum of m and twice the weighted Chebyshev sum, divided by m squared; the sum
runs over k from one through m − 1, with weight m − k and first-kind Chebyshev
polynomial of order k evaluated at 2x − 1](goal). -/
theorem A_eval_source (m : ℕ) (hm : 0 < m) (x : ℝ) :
    (A m).eval x = ((m : ℝ) + 2 * ∑ j ∈ Finset.range (m-1),
      ((m : ℝ)-((j+1 : ℕ) : ℝ)) *
        (Polynomial.Chebyshev.T ℝ ((j+1 : ℕ) : ℤ)).eval (2*x-1)) / (m : ℝ)^2 := by
  have hcast : ((m-1 : ℕ) : ℝ)+1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
  simp only [A, Polynomial.eval_smul, smul_eq_mul, numerator_eval, shiftedT_eval, hcast]
  have hterm (j : ℕ) : ((m-1 : ℕ) : ℝ)-(j : ℝ) = (m : ℝ)-((j+1 : ℕ) : ℝ) := by
    push_cast
    linarith
  simp_rw [hterm]
  ring

/-- [The degree of the Fejér numerator indexed by n is at most n](goal). -/
theorem numerator_natDegree_le (n : ℕ) : (numerator n).natDegree ≤ n := by
  unfold numerator
  apply (natDegree_add_le _ _).trans
  apply max_le
  · rw [Polynomial.natDegree_C]
    exact Nat.zero_le n
  · apply (natDegree_smul_le _ _).trans
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_smul_le _ _).trans ((shiftedT_natDegree_le (j+1)).trans
      (by have hj' := Finset.mem_range.mp hj; omega))

/-- [The degree of the normalized polynomial A of order m is at most m − 1,
where subtraction is truncated at zero](goal). -/
theorem A_natDegree_le (m : ℕ) : (A m).natDegree ≤ m-1 :=
  (natDegree_smul_le _ _).trans (numerator_natDegree_le _)

/-- [The degree of the endpoint polynomial q of order m is at most 2(m − 1),
where the subtraction m − 1 is truncated at zero](goal). -/
theorem q_natDegree_le (m : ℕ) : (q m).natDegree ≤ 2*(m-1) :=
  natDegree_pow_le.trans (Nat.mul_le_mul_left 2 (A_natDegree_le m))

/-- If [m is positive](hyp:hm), [the normalized polynomial A of order m takes
the value one at x = 1](goal). -/
theorem A_eval_one (m : ℕ) (hm : 0 < m) : (A m).eval 1 = 1 := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hcast : ((m-1 : ℕ) : ℝ)+1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
  simp only [A, Polynomial.eval_smul, smul_eq_mul, numerator_eval_one, hcast]
  exact inv_mul_cancel₀ (pow_ne_zero _ hmR)

/-- If [m is positive](hyp:hm), [the endpoint polynomial q of order m takes
the value one at x = 1](goal). -/
theorem q_eval_one (m : ℕ) (hm : 0 < m) : (q m).eval 1 = 1 := by
  simp [q, A_eval_one m hm]

/-- If [x lies in the closed unit interval](hyp:hx), [the absolute value of the Fejér
numerator of order n + 1 at x is at most (n + 1) squared](goal). -/
theorem numerator_abs_le (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(numerator n).eval x| ≤ ((n : ℝ)+1)^2 := by
  rw [numerator_eval]
  calc
    _ ≤ |(n : ℝ)+1| + |2 * ∑ j ∈ Finset.range n,
        ((n : ℝ)-(j : ℝ)) * (shiftedT (j+1)).eval x| := abs_add_le _ _
    _ = (n : ℝ)+1 + 2*|∑ j ∈ Finset.range n,
        ((n : ℝ)-(j : ℝ)) * (shiftedT (j+1)).eval x| := by
      rw [abs_mul]
      simp [abs_of_nonneg (show 0 ≤ (n : ℝ)+1 by positivity)]
    _ ≤ (n : ℝ)+1 + 2*∑ j ∈ Finset.range n,
        |((n : ℝ)-(j : ℝ)) * (shiftedT (j+1)).eval x| := by
      gcongr
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (n : ℝ)+1 + 2*∑ j ∈ Finset.range n, ((n : ℝ)-(j : ℝ)) := by
      gcongr with j hj
      have hjn : (j : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hj).le
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ (n : ℝ)-(j : ℝ))]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (shiftedT_abs_le_one (j+1) hx)
        (by linarith : 0 ≤ (n : ℝ)-(j : ℝ))
    _ = ((n : ℝ)+1)^2 := triangular_mass n

/-- If [m is positive](hyp:hm) and [x lies in the closed unit interval](hyp:hx),
[the absolute value of the normalized polynomial A of order m at x is at most one](goal). -/
theorem A_abs_le_one (m : ℕ) (hm : 0 < m) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(A m).eval x| ≤ 1 := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hcast : ((m-1 : ℕ) : ℝ)+1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
  simp only [A, Polynomial.eval_smul, smul_eq_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (m : ℝ)))]
  calc
    _ ≤ ((m : ℝ)^2)⁻¹ * (((m-1 : ℕ) : ℝ)+1)^2 :=
      mul_le_mul_of_nonneg_left (numerator_abs_le (m-1) hx) (by positivity)
    _ = 1 := by rw [hcast, inv_mul_cancel₀ (pow_ne_zero _ hmR)]

/-- [The endpoint polynomial q of every nonnegative integer order m is nonnegative
at every real x](goal). -/
theorem q_eval_nonneg (m : ℕ) (x : ℝ) : 0 ≤ (q m).eval x := by
  simpa only [q, Polynomial.eval_pow] using sq_nonneg ((A m).eval x)

/-- If [m is positive](hyp:hm) and [x lies in the closed unit interval](hyp:hx),
[the endpoint polynomial q of order m at x is at most one](goal). -/
theorem q_eval_le_one (m : ℕ) (hm : 0 < m) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (q m).eval x ≤ 1 := by
  have h := A_abs_le_one m hm hx
  have h' := abs_le.mp h
  simp only [q, Polynomial.eval_pow]
  nlinarith

/-- [The sum of the absolute monomial coefficients of the Fejér numerator of order
n + 1 is at most (n + 1) squared times 7 to the power n](goal). -/
theorem numerator_coeffOneNorm_le (n : ℕ) :
    polynomialCoeffOneNorm (numerator n) ≤ ((n : ℝ)+1)^2 * (7 : ℝ)^n := by
  unfold numerator
  calc
    _ ≤ polynomialCoeffOneNorm (C ((n : ℝ)+1)) +
        polynomialCoeffOneNorm ((2 : ℝ) • ∑ j ∈ Finset.range n,
          ((n : ℝ)-(j : ℝ)) • shiftedT (j+1)) := coeffOneNorm_add_le _ _
    _ = (n : ℝ)+1 + 2*polynomialCoeffOneNorm (∑ j ∈ Finset.range n,
          ((n : ℝ)-(j : ℝ)) • shiftedT (j+1)) := by
      rw [coeffOneNorm_C, coeffOneNorm_smul]
      simp [abs_of_nonneg (show 0 ≤ (n : ℝ)+1 by positivity)]
    _ ≤ (n : ℝ)+1 + 2*∑ j ∈ Finset.range n,
          polynomialCoeffOneNorm (((n : ℝ)-(j : ℝ)) • shiftedT (j+1)) := by
      gcongr
      exact coeffOneNorm_sum_le _ _
    _ ≤ (n : ℝ)+1 + 2*∑ j ∈ Finset.range n, ((n : ℝ)-(j : ℝ)) * (7 : ℝ)^n := by
      gcongr with j hj
      have hjn : j+1 ≤ n := Finset.mem_range.mp hj
      have hw : 0 ≤ (n : ℝ)-(j : ℝ) := by
        have hjR : (j : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt (Finset.mem_range.mp hj)
        linarith
      rw [coeffOneNorm_smul, abs_of_nonneg hw]
      apply mul_le_mul_of_nonneg_left _ hw
      exact (shiftedT_coeffOneNorm_le (j+1)).trans (by gcongr; norm_num)
    _ = (n : ℝ)+1 + 2*(∑ j ∈ Finset.range n, ((n : ℝ)-(j : ℝ)))*(7 : ℝ)^n := by
      rw [← Finset.sum_mul]
      ring
    _ ≤ ((n : ℝ)+1 + 2*(∑ j ∈ Finset.range n, ((n : ℝ)-(j : ℝ))))*(7 : ℝ)^n := by
      have hp : 1 ≤ (7 : ℝ)^n := one_le_pow₀ (by norm_num)
      nlinarith
    _ = ((n : ℝ)+1)^2 * (7 : ℝ)^n := by rw [triangular_mass]

/-- If [m is positive](hyp:hm), [the sum of the absolute monomial coefficients of
the normalized polynomial A of order m is at most 7 to the power m − 1](goal). -/
theorem A_coeffOneNorm_le (m : ℕ) (hm : 0 < m) :
    polynomialCoeffOneNorm (A m) ≤ (7 : ℝ)^(m-1) := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hcast : ((m-1 : ℕ) : ℝ)+1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
  rw [A, coeffOneNorm_smul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (m : ℝ)))]
  calc
    _ ≤ ((m : ℝ)^2)⁻¹ * ((((m-1 : ℕ) : ℝ)+1)^2 * (7 : ℝ)^(m-1)) :=
      mul_le_mul_of_nonneg_left (numerator_coeffOneNorm_le (m-1)) (by positivity)
    _ = (7 : ℝ)^(m-1) := by rw [hcast, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hmR), one_mul]

/-- If [m is positive](hyp:hm), [the sum of the absolute monomial coefficients of
the endpoint polynomial q of order m is at most 7 to the power 2(m − 1)](goal). -/
theorem q_coeffOneNorm_le (m : ℕ) (hm : 0 < m) :
    polynomialCoeffOneNorm (q m) ≤ (7 : ℝ)^(2*(m-1)) := by
  rw [q, pow_two]
  calc
    _ ≤ polynomialCoeffOneNorm (A m) * polynomialCoeffOneNorm (A m) :=
      polynomialCoeffOneNorm_mul_le _ _
    _ ≤ (7 : ℝ)^(m-1) * (7 : ℝ)^(m-1) :=
      mul_le_mul (A_coeffOneNorm_le m hm) (A_coeffOneNorm_le m hm)
        (coeffOneNorm_nonneg _) (by positivity)
    _ = (7 : ℝ)^(2*(m-1)) := by rw [← pow_add]; congr 1; omega

-- keep: Public RKHS/spectral interface retained for standalone checks and reuse.
/-- If [m is positive](hyp:hm), [the sum of the absolute values of all nonzero
monomial coefficients of the endpoint polynomial q of order m is at most
7 to the power 2(m − 1)](goal). -/
theorem q_coefficient_sum_le (m : ℕ) (hm : 0 < m) :
    (∑ k ∈ (q m).support, |(q m).coeff k|) ≤ (7 : ℝ)^(2*(m-1)) := q_coeffOneNorm_le m hm

/-- [The shifted Chebyshev polynomial of order k at (1 + cos t)/2 equals cos(kt)
for every real angle t](goal). -/
theorem shiftedT_eval_cos (k : ℕ) (t : ℝ) :
    (shiftedT k).eval ((1+Real.cos t)/2) = Real.cos ((k : ℝ)*t) := by
  rw [shiftedT_eval, show 2*((1+Real.cos t)/2)-1 = Real.cos t by ring,
    Polynomial.Chebyshev.T_real_cos]
  norm_cast

/-- [The Fejér numerator indexed by n at (1 + cos t)/2 equals the square of
the second-kind Chebyshev polynomial of order n at cos(t/2)](goal). -/
theorem numerator_eval_cos (n : ℕ) (t : ℝ) :
    (numerator n).eval ((1+Real.cos t)/2) =
      ((Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (Real.cos (t/2)))^2 := by
  simp only [numerator_eval, shiftedT_eval_cos]
  exact (cheb_U_sq_eval n t).symm

/-- [The normalized polynomial A of order m at (1 + cos t)/2 equals the square of
the second-kind Chebyshev polynomial of order m − 1 at cos(t/2), divided by m squared,
with the order truncated at zero when m is zero](goal). -/
theorem A_eval_cos (m : ℕ) (t : ℝ) :
    (A m).eval ((1+Real.cos t)/2) =
      ((Polynomial.Chebyshev.U ℝ ((m-1 : ℕ) : ℤ)).eval (Real.cos (t/2)))^2 / (m : ℝ)^2 := by
  rw [A, Polynomial.eval_smul]
  change ((m : ℝ)^2)⁻¹ * (numerator (m-1)).eval ((1+Real.cos t)/2) = _
  rw [numerator_eval_cos]
  ring

/-- If [m is positive](hyp:hm), [the endpoint polynomial q of order m at
(1 + cos t)/2 equals the filled fourth-power Jackson kernel of order m at t
divided by m to the fourth power](goal). -/
theorem q_eval_eq_jraw (m : ℕ) (hm : 0 < m) (t : ℝ) :
    (q m).eval ((1+Real.cos t)/2) = jraw m t / (m : ℝ)^4 := by
  rw [q, Polynomial.eval_pow, A_eval_cos, jraw_eq_chebyshev m hm t, div_pow]
  simp only [← pow_mul]

/-- For [a nonnegative integer order m](hyp:m) and [a point x in the closed unit
interval](hyp:x), the [endpoint packet at x](goal) is the value of the polynomial
q of order m at x. -/
def packet (m : ℕ) (x : unitInterval) : ℝ := (q m).eval (x : ℝ)

/-- If [m is at least two](hyp:hm), [the endpoint packet of order m at every point
x of the closed unit interval lies between zero and one, inclusive](goal). -/
theorem packet_bounds (m : ℕ) (hm : 2 ≤ m) (x : unitInterval) :
    0 ≤ packet m x ∧ packet m x ≤ 1 :=
  ⟨q_eval_nonneg m x, q_eval_le_one m (by omega) x.property⟩

/-- If [m is at least two](hyp:hm), [the endpoint packet of order m equals one
at the right endpoint of the unit interval](goal). -/
theorem packet_endpoint (m : ℕ) (hm : 2 ≤ m) : packet m 1 = 1 := by
  change (q m).eval 1 = 1
  exact q_eval_one m (by omega)

/-- [The endpoint packet of every nonnegative integer order m is continuous
on the closed unit interval](goal). -/
@[fun_prop] theorem packet_continuous (m : ℕ) : Continuous (packet m) :=
  (q m).continuous.comp continuous_subtype_val

/-- For [every nonnegative extended real exponent p, including infinity](hyp:p),
[the endpoint packet of every nonnegative integer order m belongs to Lᵖ under
Lebesgue measure on the closed unit interval](goal). -/
theorem packet_memLp (m : ℕ) (p : ℝ≥0∞) : MemLp (packet m) p (volume : Measure unitInterval) :=
  (packet_continuous m).memLp_of_hasCompactSupport (isClosed_tsupport _).isCompact

/-- [The endpoint packet of every nonnegative integer order m is integrable
under Lebesgue measure on the closed unit interval](goal). -/
theorem packet_integrable (m : ℕ) : Integrable (packet m) (volume : Measure unitInterval) :=
  memLp_one_iff_integrable.mp (packet_memLp m 1)

/-- [The square of the endpoint packet of every nonnegative integer order m
is integrable under Lebesgue measure on the closed unit interval](goal). -/
theorem packet_sq_integrable (m : ℕ) :
    Integrable (fun x : unitInterval => (packet m x)^2) volume :=
  memLp_one_iff_integrable.mp
    (((packet_continuous m).pow 2).memLp_of_hasCompactSupport (isClosed_tsupport _).isCompact)

end
end Papers.CateLrNov22.Prior.LocalizedPolynomial
