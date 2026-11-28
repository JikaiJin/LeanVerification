module

public import Papers.CateLrNov22.Prior.Helpers.LegendreBounds.WeightedPolynomial
public import Papers.CateLrNov22.Prior.Helpers.LegendreBounds.ShiftedLegendreCoefficients
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
Actual algebraic normalized-Legendre expansions. The normalization and sign
convention are exactly those of the frozen WeightedPolynomial functions:
stock shifted Legendre has L_1(x)=1-2x, multiplied by sqrt(2n+1).

The all-real univariate evaluation identity is converted to polynomial equality
using infinite evaluation extensionality. Tensor identities then follow by
algebra homomorphisms and finite sums/products. Cube evaluation is used only
AFTER this algebraic equality, to reuse the already proved Parseval theorem.
No polynomial equality or coefficient/Gram bound is an input assumption.
-/

namespace Papers.CateLrNov22.Prior.LegendreBounds.PolynomialLegendreExpansion

open Papers.CateLrNov22.Prior.LegendreBounds.ShiftedLegendreCoefficients
open scoped BigOperators

noncomputable section

/-- For [degree n](hyp:n), the [normalized shifted Legendre polynomial](goal)
is the shifted Legendre polynomial multiplied by √(2n + 1). -/
def normalizedLegendrePolynomial (n : ℕ) : Polynomial ℝ :=
  Polynomial.C (Real.sqrt (2 * (n : ℝ) + 1)) * realShiftedLegendre n

/-- [Evaluating the normalized Legendre polynomial of degree n at any real x
gives the normalized Legendre function of degree n at x](goal). -/
theorem normalizedLegendrePolynomial_eval (n : ℕ) (x : ℝ) :
    (normalizedLegendrePolynomial n).eval x = WeightedPolynomial.normalizedLegendre n x := by
  rw [normalizedLegendrePolynomial, Polynomial.eval_mul, Polynomial.eval_C,
    realShiftedLegendre_eval]
  rfl

/-- [The coefficient of degree k in the normalized Legendre polynomial of
degree n equals √(2n + 1) times the coefficient of degree k in the shifted
Legendre polynomial of degree n](goal). -/
theorem normalizedLegendrePolynomial_coeff (n k : ℕ) :
    (normalizedLegendrePolynomial n).coeff k =
      Real.sqrt (2 * (n : ℝ) + 1) * (realShiftedLegendre n).coeff k := by
  simp only [normalizedLegendrePolynomial, Polynomial.coeff_C_mul]

/-- If [k is at most m](hyp:hk), then [the monomial of degree k can be
written as a real linear combination of normalized shifted Legendre
polynomials of degrees zero through m, as an equality of polynomials](goal). -/
theorem monomial_polynomial_expansion (m k : ℕ) (hk : k ≤ m) :
    ∃ a : Fin (m + 1) → ℝ,
      (Polynomial.X ^ k : Polynomial ℝ) =
        ∑ j : Fin (m + 1), Polynomial.C (a j) * normalizedLegendrePolynomial j.val := by
  classical
  obtain ⟨a, ha⟩ := WeightedPolynomial.monomial_legendre_expansion m k hk
  refine ⟨a, ?_⟩
  apply Polynomial.eq_of_infinite_eval_eq
  have hset : {x : ℝ | (Polynomial.X ^ k : Polynomial ℝ).eval x =
      (∑ j : Fin (m + 1), Polynomial.C (a j) * normalizedLegendrePolynomial j.val).eval x} =
      Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    simpa only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, normalizedLegendrePolynomial_eval] using ha x
  rw [hset]
  exact Set.infinite_univ

/-- For [maximum expansion degree m](hyp:m) and [monomial degree k](hyp:k),
the [monomial expansion coefficients](goal) are [a chosen set of coefficients
representing the degree-k monomial in normalized Legendre polynomials when
k is at most m](step:1), and [all zero when k exceeds m](step:2). -/
def monomialCoefficient (m k : ℕ) : Fin (m + 1) → ℝ :=
  if hk : k ≤ m then Classical.choose (monomial_polynomial_expansion m k hk) else fun _ => 0

/-- If [k is at most m](hyp:hk), then [the degree-k monomial equals the sum
of normalized shifted Legendre polynomials of degrees zero through m
weighted by the chosen monomial expansion coefficients](goal). -/
theorem monomialCoefficient_identity (m k : ℕ) (hk : k ≤ m) :
    (Polynomial.X ^ k : Polynomial ℝ) =
      ∑ j : Fin (m + 1), Polynomial.C (monomialCoefficient m k j) * normalizedLegendrePolynomial j.val := by
  unfold monomialCoefficient
  rw [dif_pos hk]
  exact Classical.choose_spec (monomial_polynomial_expansion m k hk)

/-- If [k is at most m](hyp:hk), then [the k-th power of coordinate i in d
variables equals the sum of normalized shifted Legendre polynomials in that
coordinate, of degrees zero through m, weighted by the chosen monomial coefficients](goal). -/
theorem coordinate_monomial_expansion (d m k : ℕ) (hk : k ≤ m) (i : Fin d) :
    (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ k =
      ∑ j : Fin (m + 1), MvPolynomial.C (monomialCoefficient m k j) *
        (normalizedLegendrePolynomial j.val).toMvPolynomial i := by
  have h := congrArg (fun p : Polynomial ℝ => p.toMvPolynomial i)
    (monomialCoefficient_identity m k hk)
  simpa only [map_pow, Polynomial.toMvPolynomial_X, map_sum, map_mul,
    Polynomial.toMvPolynomial_C] using h

/-- For [dimension d](hyp:d), [maximum degree m in each coordinate](hyp:m),
and [a degree index β assigning a degree from zero through m to each coordinate](hyp:β),
the [tensor basis polynomial](goal) is the product of normalized shifted
Legendre polynomials with the degrees specified by β in their respective coordinates. -/
def tensorBasisPolynomial (d m : ℕ) (β : WeightedPolynomial.Box d m) : MvPolynomial (Fin d) ℝ :=
  ∏ i : Fin d, (normalizedLegendrePolynomial (β i).val).toMvPolynomial i

/-- [Evaluating the tensor basis polynomial indexed by β at any real
d-dimensional tuple x gives the product, over coordinates, of the normalized
Legendre function with the corresponding degree evaluated at that coordinate](goal). -/
theorem tensorBasisPolynomial_eval (d m : ℕ) (β : WeightedPolynomial.Box d m) (x : Fin d → ℝ) :
    MvPolynomial.eval x (tensorBasisPolynomial d m β) =
      ∏ i : Fin d, WeightedPolynomial.normalizedLegendre (β i).val (x i) := by
  simp only [tensorBasisPolynomial, map_prod, MvPolynomial.eval_toMvPolynomial,
    normalizedLegendrePolynomial_eval]

/-- [Evaluating the tensor basis polynomial indexed by β at a point of the
unit cube equals the tensor Legendre function indexed by β at that point](goal). -/
-- keep: Public RKHS/spectral interface retained for standalone checks and reuse.
theorem tensorBasisPolynomial_eval_cube (d m : ℕ) (β : WeightedPolynomial.Box d m)
    (x : WeightedPolynomial.Cube d) :
    WeightedPolynomial.evalCube d (tensorBasisPolynomial d m β) x =
      WeightedPolynomial.tensorLegendre d m β x := by
  unfold WeightedPolynomial.evalCube WeightedPolynomial.tensorLegendre
  exact tensorBasisPolynomial_eval d m β (fun i => (x i : ℝ))

/-- If [the degree of P in every coordinate is at most m](hyp:hdeg), then
[P is a real linear combination of the tensor Legendre basis polynomials
whose degree in each coordinate ranges from zero through m](goal). -/
theorem polynomial_tensor_expansion (d m : ℕ) (P : MvPolynomial (Fin d) ℝ)
    (hdeg : ∀ i, P.degreeOf i ≤ m) :
    ∃ a : WeightedPolynomial.Box d m → ℝ,
      P = ∑ β : WeightedPolynomial.Box d m, MvPolynomial.C (a β) * tensorBasisPolynomial d m β := by
  classical
  refine ⟨fun β => ∑ α ∈ P.support, P.coeff α * ∏ i : Fin d, monomialCoefficient m (α i) (β i), ?_⟩
  calc
    P = ∑ α ∈ P.support, MvPolynomial.monomial α (P.coeff α) := P.as_sum
    _ = ∑ α ∈ P.support, MvPolynomial.C (P.coeff α) *
        ∏ i : Fin d, ∑ j : Fin (m + 1), MvPolynomial.C (monomialCoefficient m (α i) j) *
          (normalizedLegendrePolynomial j.val).toMvPolynomial i := by
      apply Finset.sum_congr rfl
      intro α hα
      rw [MvPolynomial.monomial_eq, Finsupp.prod_pow]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      exact coordinate_monomial_expansion d m (α i)
        (MvPolynomial.degreeOf_le_iff.mp (hdeg i) α hα) i
    _ = ∑ α ∈ P.support, ∑ β : WeightedPolynomial.Box d m,
        MvPolynomial.C (P.coeff α) * ∏ i : Fin d,
          (MvPolynomial.C (monomialCoefficient m (α i) (β i)) *
            (normalizedLegendrePolynomial (β i).val).toMvPolynomial i) := by
      simp_rw [Fintype.prod_sum, Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro β _
      rw [map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro α _
      simp only [Finset.prod_mul_distrib, ← map_prod, map_mul, tensorBasisPolynomial]
      ring

/-- If [P equals the linear combination of tensor basis polynomials with
coefficients a](hyp:ha), then [at every cube point P equals the sum of the
tensor Legendre function values weighted by those same coefficients](goal). -/
theorem evalCube_of_tensor_expansion (d m : ℕ) (P : MvPolynomial (Fin d) ℝ)
    (a : WeightedPolynomial.Box d m → ℝ)
    (ha : P = ∑ β : WeightedPolynomial.Box d m, MvPolynomial.C (a β) * tensorBasisPolynomial d m β)
    (x : WeightedPolynomial.Cube d) :
    WeightedPolynomial.evalCube d P x =
      ∑ β : WeightedPolynomial.Box d m, a β * WeightedPolynomial.tensorLegendre d m β x := by
  have h := congrArg (MvPolynomial.eval (fun i => (x i : ℝ))) ha
  simpa only [WeightedPolynomial.evalCube, map_sum, map_mul, MvPolynomial.eval_C,
    tensorBasisPolynomial_eval, WeightedPolynomial.tensorLegendre] using h

/-- If [P has degree at most m in each coordinate](hyp:hdeg), then [there
are real coefficients giving both an exact expansion of P in tensor Legendre
basis polynomials and an equality between its squared L² norm under the
uniform cube law and the sum of squared coefficients](goal). -/
theorem polynomial_tensor_expansion_parseval (d m : ℕ) (P : MvPolynomial (Fin d) ℝ)
    (hdeg : ∀ i, P.degreeOf i ≤ m) :
    ∃ a : WeightedPolynomial.Box d m → ℝ,
      P = (∑ β : WeightedPolynomial.Box d m, MvPolynomial.C (a β) * tensorBasisPolynomial d m β) ∧
      ‖WeightedPolynomial.polyL2 d P‖ ^ 2 = ∑ β : WeightedPolynomial.Box d m, a β ^ 2 := by
  obtain ⟨a, ha⟩ := polynomial_tensor_expansion d m P hdeg
  refine ⟨a, ha, ?_⟩
  exact WeightedPolynomial.polynomial_parseval d m P a
    (evalCube_of_tensor_expansion d m P a ha)

end
end Papers.CateLrNov22.Prior.LegendreBounds.PolynomialLegendreExpansion
