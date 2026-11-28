module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic

/-!
# Toolkit.Foundations.LinearAlgebra.Matrix.QuadraticFormBounds

Two-sided quadratic-form bounds from diagonal and off-diagonal row-sum estimates.
-/

public section

namespace Toolkit.Foundations.LinearAlgebra.Matrix

section

open _root_.Matrix
open scoped BigOperators Kronecker

/-- If [B is symmetric](hyp:hB) and [the sum of absolute entries in every row
is at most δ](hyp:hrow), then [the absolute value of its quadratic form at b
is at most δ times the sum of squared coefficients of b](goal). -/
lemma symmetric_quad_abs_le {I : Type*} [Fintype I]
    (B : Matrix I I ℝ) (hB : ∀ i j, B i j = B j i) (delta : ℝ)
    (hrow : ∀ i, ∑ j, |B i j| ≤ delta) (b : I → ℝ) :
    |∑ i, ∑ j, b i * B i j * b j| ≤ delta * ∑ i, b i^2 := by
  have hterm (i j : I) :
      |b i * B i j * b j| ≤ |B i j| * (b i^2+b j^2)/2 := by
    rw [abs_mul, abs_mul]
    have hab : |b i| * |b j| ≤ (b i^2+b j^2)/2 := by
      nlinarith [sq_nonneg (|b i|-|b j|), sq_abs (b i), sq_abs (b j)]
    nlinarith [mul_le_mul_of_nonneg_left hab (abs_nonneg (B i j))]
  have hswap : (∑ i, ∑ j, |B i j| * b j^2) =
      ∑ i, ∑ j, |B i j| * b i^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hB j i]
  calc
    |∑ i, ∑ j, b i * B i j * b j| ≤ ∑ i, ∑ j, |b i * B i j * b j| := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      exact Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |B i j| * (b i^2+b j^2)/2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = ∑ i, b i^2 * (∑ j, |B i j|) := by
      simp_rw [mul_add, add_div, Finset.sum_add_distrib, ← Finset.sum_div]
      rw [hswap]
      have he : (∑ i, ∑ j, |B i j| * b i^2) = ∑ i, b i^2 * (∑ j, |B i j|) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_mul, mul_comm]
      rw [he]
      ring
    _ ≤ ∑ i, b i^2 * delta :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg _)
    _ = delta * ∑ i, b i^2 := by rw [Finset.mul_sum]; congr 1; funext i; ring

/-- If [G is symmetric](hyp:hG) and [each row's sum of absolute off-diagonal
entries is at most δ](hyp:hrow), then [the absolute difference between its
quadratic form at b and the sum of diagonal entries weighted by squared
coefficients is at most δ times the sum of squared coefficients](goal). -/
lemma gram_off_diagonal_bound {I : Type*} [Fintype I] [DecidableEq I]
    (G : Matrix I I ℝ) (hG : ∀ i j, G i j = G j i) (delta : ℝ)
    (hrow : ∀ i, ∑ j ∈ Finset.univ.erase i, |G i j| ≤ delta) (b : I → ℝ) :
    |(∑ i, ∑ j, b i * G i j * b j) - ∑ i, G i i * b i^2| ≤
      delta * ∑ i, b i^2 := by
  let B : Matrix I I ℝ := fun i j => if j=i then 0 else G i j
  have hB : ∀ i j, B i j = B j i := by
    intro i j
    by_cases hij : j=i
    · subst j; rfl
    · simp only [B, if_neg hij, if_neg (Ne.symm hij), hG i j]
  have hrowB (i : I) : ∑ j, |B i j| ≤ delta := by
    have he : (∑ j, |B i j|) = ∑ j ∈ Finset.univ.erase i, |G i j| := by
      rw [← Finset.sum_erase_add (s := Finset.univ)
        (f := fun j => |B i j|) (Finset.mem_univ i)]
      simp only [B, if_pos rfl, abs_zero, add_zero]
      apply Finset.sum_congr rfl
      intro j hj
      rw [if_neg (Finset.mem_erase.mp hj).1]
    rw [he]
    exact hrow i
  have heq : (∑ i, ∑ j, b i * B i j * b j) =
      (∑ i, ∑ j, b i * G i j * b j) - ∑ i, G i i * b i^2 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hsplit := Finset.sum_erase_add (s := Finset.univ)
      (f := fun j => b i * G i j * b j) (Finset.mem_univ i)
    rw [← Finset.sum_erase_add (s := Finset.univ)
      (f := fun j => b i * B i j * b j) (Finset.mem_univ i)]
    simp only [B, if_pos rfl, mul_zero, zero_mul, add_zero]
    have he : (∑ j ∈ Finset.univ.erase i, b i * (if j=i then 0 else G i j) * b j) =
        ∑ j ∈ Finset.univ.erase i, b i * G i j * b j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [if_neg (Finset.mem_erase.mp hj).1]
    rw [he]
    nlinarith [hsplit]
  rw [← heq]
  exact symmetric_quad_abs_le B hB delta hrowB b

/-- If [G is symmetric](hyp:hG), [its diagonal entries lie between c and C](hyp:hdiag),
and [each row's sum of absolute off-diagonal entries is at most δ](hyp:hrow),
then [its quadratic form at b lies between c−δ and C+δ times the sum of
squared coefficients of b](goal). -/
lemma quadratic_form_bounds_of_row_sums {I : Type*} [Fintype I] [DecidableEq I]
    (G : Matrix I I ℝ) (hG : ∀ i j, G i j = G j i)
    (c C delta : ℝ) (hdiag : ∀ i, c ≤ G i i ∧ G i i ≤ C)
    (hrow : ∀ i, ∑ j ∈ Finset.univ.erase i, |G i j| ≤ delta) (b : I → ℝ) :
    (c-delta)*(∑ i, b i^2) ≤ ∑ i, ∑ j, b i * G i j * b j ∧
      (∑ i, ∑ j, b i * G i j * b j) ≤ (C+delta)*(∑ i, b i^2) := by
  have h := abs_le.mp (gram_off_diagonal_bound G hG delta hrow b)
  have hlo : c*(∑ i, b i^2) ≤ ∑ i, G i i * b i^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hdiag i).1 (sq_nonneg _)
  have hup : (∑ i, G i i * b i^2) ≤ C*(∑ i, b i^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hdiag i).2 (sq_nonneg _)
  constructor <;> nlinarith

end

end Toolkit.Foundations.LinearAlgebra.Matrix
