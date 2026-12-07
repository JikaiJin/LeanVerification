module

public import Papers.CateLrNov22.Prior.Helpers.LegendreBounds.PolynomialLegendreExpansion
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
Coefficient one-norm versus the actual uniform-cube L2 norm.
The tensor coefficient identity is algebraic. The normalization weights are
retained through Cauchy--Schwarz to obtain exactly (m+1)^(2d) * 64^(dm).
All finite dimensions and degrees, including zero, are included.
-/

namespace Papers.CateLrNov22.Prior.LegendreBounds.PolynomialCoefficientNorm

open Papers.CateLrNov22.Prior.LegendreBounds.PolynomialLegendreExpansion
open Papers.CateLrNov22.Prior.LegendreBounds.ShiftedLegendreCoefficients
open scoped BigOperators

noncomputable section

/-- For [dimension d](hyp:d), [maximum coordinate degree m](hyp:m), and
[an index a whose coordinates range from zero to m](hyp:a), the
[monomial exponent vector](goal) assigns each coordinate its value in a. -/
def boxExponent (d m : ℕ) (a : WeightedPolynomial.Box d m) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => (a j).val)

/-- [The exponent in coordinate j of the monomial associated with a box index a
equals the j-th coordinate of a](goal). -/
theorem boxExponent_apply (d m : ℕ) (a : WeightedPolynomial.Box d m) (j : Fin d) :
    boxExponent d m a j = (a j).val := rfl

/-- [Distinct indices in the d-dimensional box with coordinates from zero to m
give distinct monomial exponent vectors](goal). -/
theorem boxExponent_injective (d m : ℕ) : Function.Injective (boxExponent d m) := by
  intro a b hab
  funext j
  apply Fin.ext
  exact congrArg (fun z : Fin d →₀ ℕ => z j) hab

/-- [The degree of the normalized shifted Legendre polynomial of order n is at
most n](goal). -/
theorem normalizedLegendrePolynomial_natDegree_le (n : ℕ) :
    (normalizedLegendrePolynomial n).natDegree ≤ n := by
  calc
    _ ≤ (realShiftedLegendre n).natDegree := Polynomial.natDegree_C_mul_le _ _
    _ ≤ (Polynomial.shiftedLegendre n).natDegree := Polynomial.natDegree_map_le
    _ = n := Polynomial.natDegree_shiftedLegendre n

/-- If [the order n is at most m](hyp:hn), then [the sum of the absolute
coefficients of the normalized shifted Legendre polynomial of order n, over
powers zero through m, is at most √(2n + 1) times 8 to the power n](goal). -/
theorem normalized_coefficient_sum_le (m n : ℕ) (hn : n ≤ m) :
    (∑ k : Fin (m + 1), |(normalizedLegendrePolynomial n).coeff k.val|) ≤
      Real.sqrt (2 * (n : ℝ) + 1) * (8 : ℝ) ^ n := by
  have hdeg := normalizedLegendrePolynomial_natDegree_le n
  have hsmall := (normalizedLegendrePolynomial n).sum_over_range'
    (f := fun (_ : ℕ) (c : ℝ) => |c|) (fun _ => abs_zero) (n + 1) (Nat.lt_succ_of_le hdeg)
  have hlarge := (normalizedLegendrePolynomial n).sum_over_range'
    (f := fun (_ : ℕ) (c : ℝ) => |c|) (fun _ => abs_zero) (m + 1) (Nat.lt_succ_of_le (hdeg.trans hn))
  rw [Fin.sum_univ_eq_sum_range (fun k => |(normalizedLegendrePolynomial n).coeff k|),
    ← hlarge, hsmall]
  simpa only [normalizedLegendrePolynomial_coeff] using normalized_coeff_sum_range_le n

/-- [The tensor Legendre basis polynomial indexed by β equals the sum over
monomials with coordinate exponents zero through m, with each coefficient equal
to the product of the corresponding univariate normalized Legendre
coefficients](goal). -/
theorem tensorBasisPolynomial_monomial_sum (d m : ℕ) (β : WeightedPolynomial.Box d m) :
    tensorBasisPolynomial d m β =
      ∑ a : WeightedPolynomial.Box d m, MvPolynomial.monomial (boxExponent d m a)
        (∏ j : Fin d, (normalizedLegendrePolynomial (β j).val).coeff (a j).val) := by
  classical
  let p : Fin d → Polynomial ℝ := fun j => normalizedLegendrePolynomial (β j).val
  have hto (i : Fin d) :
      (p i).toMvPolynomial i = ∑ j : Fin (m + 1),
        MvPolynomial.C ((p i).coeff j.val) * MvPolynomial.X i ^ j.val := by
    have hdeg : (p i).natDegree < m + 1 :=
      lt_of_le_of_lt (normalizedLegendrePolynomial_natDegree_le (β i).val) (β i).isLt
    have h := congrArg (fun q : Polynomial ℝ => q.toMvPolynomial i)
      (Polynomial.as_sum_range_C_mul_X_pow' (p i) hdeg)
    simpa only [map_sum, map_mul, map_pow, Polynomial.toMvPolynomial_C,
      Polynomial.toMvPolynomial_X, ← Fin.sum_univ_eq_sum_range] using h
  have hexp (a : WeightedPolynomial.Box d m) :
      (∑ i : Fin d, Finsupp.single i (a i).val) = boxExponent d m a := by
    ext i
    simp [boxExponent, Finsupp.single_apply]
  have hmon (a : WeightedPolynomial.Box d m) :
      (∏ i : Fin d, MvPolynomial.C ((p i).coeff (a i).val) *
        MvPolynomial.X i ^ (a i).val) =
      MvPolynomial.monomial (boxExponent d m a) (∏ i : Fin d, (p i).coeff (a i).val) := by
    calc
      _ = ∏ i : Fin d, MvPolynomial.monomial (Finsupp.single i (a i).val)
          ((p i).coeff (a i).val) := by
        apply Finset.prod_congr rfl
        intro i _
        simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial]
      _ = MvPolynomial.monomial (∑ i : Fin d, Finsupp.single i (a i).val)
          (∏ i : Fin d, (p i).coeff (a i).val) := by
        rw [MvPolynomial.monomial_sum_prod]
      _ = _ := by rw [hexp]
  change (∏ i : Fin d, (p i).toMvPolynomial i) = _
  simp_rw [hto]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl (fun a _ => hmon a)

/-- [The coefficient at exponent vector a in the tensor Legendre basis
polynomial indexed by β is the product, over coordinates j, of the coefficient
of power aⱼ in the normalized shifted Legendre polynomial of order βⱼ](goal). -/
theorem tensorBasisPolynomial_coeff (d m : ℕ) (β a : WeightedPolynomial.Box d m) :
    (tensorBasisPolynomial d m β).coeff (boxExponent d m a) =
      ∏ j : Fin d, (normalizedLegendrePolynomial (β j).val).coeff (a j).val := by
  classical
  rw [tensorBasisPolynomial_monomial_sum]
  simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    (boxExponent_injective d m).eq_iff]

/-- For [dimension d](hyp:d), [maximum coordinate degree m](hyp:m), and
[a tensor index β with coordinates from zero to m](hyp:β), the
[tensor normalization weight](goal) is the product over coordinates j of
√(2βⱼ + 1). -/
def tensorWeight (d m : ℕ) (β : WeightedPolynomial.Box d m) : ℝ :=
  ∏ j : Fin d, Real.sqrt (2 * ((β j).val : ℝ) + 1)

-- keep: Public RKHS/spectral interface retained for standalone checks and reuse.
/-- [The tensor normalization weight of every index β in the coordinate box is
nonnegative](goal). -/
theorem tensorWeight_nonneg (d m : ℕ) (β : WeightedPolynomial.Box d m) :
    0 ≤ tensorWeight d m β := Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _)

/-- [The sum of squared tensor normalization weights over all d-dimensional
indices with coordinates zero through m equals (m + 1) to the power 2d](goal). -/
theorem tensorWeight_square_sum (d m : ℕ) :
    (∑ β : WeightedPolynomial.Box d m, tensorWeight d m β ^ 2) =
      ((m : ℝ) + 1) ^ (2 * d) := by
  have hw (β : WeightedPolynomial.Box d m) :
      tensorWeight d m β ^ 2 = ∏ j : Fin d, (2 * ((β j).val : ℝ) + 1) := by
    simp only [tensorWeight, pow_two, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    exact Real.mul_self_sqrt (by positivity)
  simp_rw [hw]
  rw [← Fintype.prod_sum (fun (_j : Fin d) (k : Fin (m + 1)) =>
    (2 * (k.val : ℝ) + 1))]
  simp only [WeightedPolynomial.sum_odd, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← pow_mul]

/-- [The sum of the absolute monomial coefficients of the tensor Legendre basis
polynomial indexed by β, over the coordinate box from zero to m, is at most its
tensor normalization weight times 8 to the power dm](goal). -/
theorem tensor_coefficient_sum_le (d m : ℕ) (β : WeightedPolynomial.Box d m) :
    (∑ a : WeightedPolynomial.Box d m,
      |(tensorBasisPolynomial d m β).coeff (boxExponent d m a)|) ≤
      tensorWeight d m β * (8 : ℝ) ^ (d * m) := by
  classical
  calc
    _ = ∏ j : Fin d, ∑ k : Fin (m + 1),
        |(normalizedLegendrePolynomial (β j).val).coeff k.val| := by
      simp_rw [tensorBasisPolynomial_coeff, Finset.abs_prod]
      exact (Fintype.prod_sum (fun (j : Fin d) (k : Fin (m + 1)) =>
        |(normalizedLegendrePolynomial (β j).val).coeff k.val|)).symm
    _ ≤ ∏ j : Fin d, Real.sqrt (2 * ((β j).val : ℝ) + 1) * (8 : ℝ) ^ m := by
      apply Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
      intro j _
      exact (normalized_coefficient_sum_le m (β j).val (Nat.le_of_lt_succ (β j).isLt)).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) (Nat.le_of_lt_succ (β j).isLt))
          (Real.sqrt_nonneg _))
    _ = tensorWeight d m β * (8 : ℝ) ^ (d * m) := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← pow_mul, tensorWeight]
      rw [Nat.mul_comm m d]

/-- If [the degree of P in each coordinate is at most m](hyp:hdeg), then
[every exponent vector with a nonzero coefficient in P belongs to the
d-dimensional box with coordinates zero through m](goal). -/
theorem support_subset_box (d m : ℕ) (P : MvPolynomial (Fin d) ℝ)
    (hdeg : ∀ i, P.degreeOf i ≤ m) :
    P.support ⊆ Finset.univ.image (boxExponent d m) := by
  classical
  intro s hs
  let a : WeightedPolynomial.Box d m := fun i =>
    ⟨s i, Nat.lt_succ_of_le (MvPolynomial.degreeOf_le_iff.mp (hdeg i) s hs)⟩
  refine Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ?_⟩
  ext i
  rfl

/-- For [a real multivariate polynomial P](hyp:P), its
[coefficient one-norm](goal) is the sum of the absolute values of its nonzero
monomial coefficients. -/
def coefficientL1 {d : ℕ} (P : MvPolynomial (Fin d) ℝ) : ℝ :=
  ∑ s ∈ P.support, |P.coeff s|

/-- [The sum of the absolute values of the nonzero monomial coefficients of a
real multivariate polynomial P is nonnegative](goal). -/
theorem coefficientL1_nonneg {d : ℕ} (P : MvPolynomial (Fin d) ℝ) :
    0 ≤ coefficientL1 P := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

/-- If [the degree of P in every coordinate is at most m](hyp:hdeg), then
[its coefficient one-norm is at most the sum of the absolute monomial
coefficients over all exponent vectors with coordinates zero through m](goal). -/
theorem coefficientL1_le_box (d m : ℕ) (P : MvPolynomial (Fin d) ℝ)
    (hdeg : ∀ i, P.degreeOf i ≤ m) :
    coefficientL1 P ≤ ∑ a : WeightedPolynomial.Box d m, |P.coeff (boxExponent d m a)| := by
  classical
  calc
    _ ≤ ∑ s ∈ Finset.univ.image (boxExponent d m), |P.coeff s| :=
      Finset.sum_le_sum_of_subset_of_nonneg (support_subset_box d m P hdeg)
        (fun _ _ _ => abs_nonneg _)
    _ = _ := by
      rw [Finset.sum_image (fun a _ b _ hab => boxExponent_injective d m hab)]

/-- If [P has degree at most m in each coordinate](hyp:hdeg) and
[P is the tensor Legendre expansion with coefficients a](hyp:ha), then
[its coefficient one-norm is at most 8 to the power dm times the sum of the
absolute expansion coefficients weighted by their tensor normalization
weights](goal). -/
theorem coefficientL1_le_weighted_sum (d m : ℕ) (P : MvPolynomial (Fin d) ℝ)
    (hdeg : ∀ i, P.degreeOf i ≤ m) (a : WeightedPolynomial.Box d m → ℝ)
    (ha : P = ∑ β : WeightedPolynomial.Box d m,
      MvPolynomial.C (a β) * tensorBasisPolynomial d m β) :
    coefficientL1 P ≤ (8 : ℝ) ^ (d * m) *
      ∑ β : WeightedPolynomial.Box d m, |a β| * tensorWeight d m β := by
  classical
  calc
    _ ≤ ∑ k : WeightedPolynomial.Box d m, |P.coeff (boxExponent d m k)| :=
      coefficientL1_le_box d m P hdeg
    _ ≤ ∑ k : WeightedPolynomial.Box d m, ∑ β : WeightedPolynomial.Box d m,
        |a β| * |(tensorBasisPolynomial d m β).coeff (boxExponent d m k)| := by
      apply Finset.sum_le_sum
      intro k _
      rw [ha]
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
        (fun β : WeightedPolynomial.Box d m =>
          a β * (tensorBasisPolynomial d m β).coeff (boxExponent d m k)) Finset.univ
    _ = ∑ β : WeightedPolynomial.Box d m, |a β| *
        ∑ k : WeightedPolynomial.Box d m,
          |(tensorBasisPolynomial d m β).coeff (boxExponent d m k)| := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ β : WeightedPolynomial.Box d m,
        |a β| * (tensorWeight d m β * (8 : ℝ) ^ (d * m)) := by
      apply Finset.sum_le_sum
      intro β _
      exact mul_le_mul_of_nonneg_left (tensor_coefficient_sum_le d m β) (abs_nonneg _)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro β _
      ring

/-- If [the degree of P in every coordinate is at most m](hyp:hdeg), then
[the square of its coefficient one-norm is at most (m + 1) to the power 2d
times 64 to the power dm times its squared L2 norm under the uniform
distribution on the unit cube](goal). -/
theorem coefficientL1_sq_le (d m : ℕ) (P : MvPolynomial (Fin d) ℝ)
    (hdeg : ∀ i, P.degreeOf i ≤ m) :
    coefficientL1 P ^ 2 ≤ ((m : ℝ) + 1) ^ (2 * d) * (64 : ℝ) ^ (d * m) *
      ‖WeightedPolynomial.polyL2 d P‖ ^ 2 := by
  obtain ⟨a, ha, hp⟩ := polynomial_tensor_expansion_parseval d m P hdeg
  have hlin := coefficientL1_le_weighted_sum d m P hdeg a ha
  have hsquare := pow_le_pow_left₀ (coefficientL1_nonneg P) hlin 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun β : WeightedPolynomial.Box d m => |a β|) (tensorWeight d m)
  simp only [sq_abs, ← hp, tensorWeight_square_sum] at hcs
  have hexp : ((8 : ℝ) ^ (d * m)) ^ 2 = (64 : ℝ) ^ (d * m) := by
    rw [← pow_mul, Nat.mul_comm (d * m) 2, pow_mul]
    norm_num
  calc
    _ ≤ ((8 : ℝ) ^ (d * m) *
        ∑ β : WeightedPolynomial.Box d m, |a β| * tensorWeight d m β) ^ 2 := hsquare
    _ = (64 : ℝ) ^ (d * m) *
        (∑ β : WeightedPolynomial.Box d m, |a β| * tensorWeight d m β) ^ 2 := by
      rw [mul_pow, hexp]
    _ ≤ (64 : ℝ) ^ (d * m) *
        (‖WeightedPolynomial.polyL2 d P‖ ^ 2 * ((m : ℝ) + 1) ^ (2 * d)) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = _ := by ring

/-- If [P has degree at most m in each coordinate](hyp:hdeg), then
[the squared sum of the absolute values of its nonzero monomial coefficients
is at most (m + 1) to the power 2d times 64 to the power dm times its squared
L2 norm under the uniform distribution on the unit cube](goal). -/
theorem coefficient_support_sum_sq_le (d m : ℕ) (P : MvPolynomial (Fin d) ℝ)
    (hdeg : ∀ i, P.degreeOf i ≤ m) :
    (∑ s ∈ P.support, |P.coeff s|) ^ 2 ≤
      ((m : ℝ) + 1) ^ (2 * d) * (64 : ℝ) ^ (d * m) *
        ‖WeightedPolynomial.polyL2 d P‖ ^ 2 := coefficientL1_sq_le d m P hdeg

end
end Papers.CateLrNov22.Prior.LegendreBounds.PolynomialCoefficientNorm
