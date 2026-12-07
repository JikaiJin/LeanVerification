module
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic

/-! The finite Gram-matrix step for the separated Gaussian flat family.
Row-sum estimates imply Riesz bounds directly on quadratic forms.
-/

@[expose] public section

namespace Papers.CateLrNov22.Prior.GaussianFlatGram
open Matrix
open scoped BigOperators Kronecker

/-- [A real matrix quadratic form equals the double sum of each matrix entry
times the coefficients at its row and column](goal). -/
lemma matrix_quad_eq_sum {I : Type*} [Fintype I] (G : Matrix I I ℝ) (b : I → ℝ) :
    b ⬝ᵥ (G *ᵥ b) = ∑ i, ∑ j, b i*G i j*b j := by
  simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]

/-- [The quadratic form of a times the identity matrix equals a times the
sum of squared coefficients](goal). -/
lemma scalar_identity_quad {I : Type*} [Fintype I] [DecidableEq I]
    (a : ℝ) (b : I → ℝ) :
    b ⬝ᵥ ((a • (1 : Matrix I I ℝ)) *ᵥ b) = a*(∑ i, b i^2) := by
  simp only [Matrix.smul_mulVec, one_mulVec, dotProduct, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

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
lemma gram_riesz_of_row_bounds {I : Type*} [Fintype I] [DecidableEq I]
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

/-- If [G is symmetric](hyp:hG) and [its quadratic form lies between c and C
times the sum of squared coefficients for every coefficient vector](hyp:hquad),
then [both G minus c times the identity and C times the identity minus G are
positive semidefinite](goal). -/
lemma gram_pos_bounds_of_riesz {I : Type*} [Fintype I] [DecidableEq I]
    (G : Matrix I I ℝ) (hG : ∀ i j, G i j = G j i) (c C : ℝ)
    (hquad : ∀ b : I → ℝ,
      c*(∑ i, b i^2) ≤ ∑ i, ∑ j, b i*G i j*b j ∧
      (∑ i, ∑ j, b i*G i j*b j) ≤ C*(∑ i, b i^2)) :
    (G-c • (1 : Matrix I I ℝ)).PosSemidef ∧
      (C • (1 : Matrix I I ℝ)-G).PosSemidef := by
  have hherm : G.IsHermitian := by
    ext i j
    simpa only [conjTranspose_apply, star_trivial] using hG j i
  have hscalar (a : ℝ) : (a • (1 : Matrix I I ℝ)).IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_trivial, one_apply]
    split_ifs <;> simp_all
  constructor
  · apply PosSemidef.of_dotProduct_mulVec_nonneg (hherm.sub (hscalar c))
    intro b
    simp only [star_trivial, sub_mulVec, dotProduct_sub, scalar_identity_quad, matrix_quad_eq_sum G b]
    exact sub_nonneg.mpr (hquad b).1
  · apply PosSemidef.of_dotProduct_mulVec_nonneg ((hscalar C).sub hherm)
    intro b
    simp only [star_trivial, sub_mulVec, dotProduct_sub, scalar_identity_quad, matrix_quad_eq_sum G b]
    exact sub_nonneg.mpr (hquad b).2

/-- Suppose [a is nonnegative](hyp:ha), [c is nonnegative](hyp:hc), and
[e is nonnegative](hyp:he). If [A minus a times the identity is positive
semidefinite](hyp:hAl), [b times the identity minus A is positive
semidefinite](hyp:hAu), [B minus c times the identity is positive
semidefinite](hyp:hBl), and [e times the identity minus B is positive
semidefinite](hyp:hBu), then [the Kronecker product of A and B minus ac times
the identity and be times the identity minus that product are both positive
semidefinite](goal). -/
lemma kronecker_pos_bounds {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : Matrix I I ℝ) (B : Matrix J J ℝ)
    (a b c e : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hAl : (A-a • (1 : Matrix I I ℝ)).PosSemidef)
    (hAu : (b • (1 : Matrix I I ℝ)-A).PosSemidef)
    (hBl : (B-c • (1 : Matrix J J ℝ)).PosSemidef)
    (hBu : (e • (1 : Matrix J J ℝ)-B).PosSemidef) :
    (A ⊗ₖ B-(a*c) • (1 : Matrix (I × J) (I × J) ℝ)).PosSemidef ∧
      ((b*e) • (1 : Matrix (I × J) (I × J) ℝ)-A ⊗ₖ B).PosSemidef := by
  have hA : A.PosSemidef := by
    convert hAl.add ((PosSemidef.one : (1 : Matrix I I ℝ).PosSemidef).smul ha) using 1
    exact (sub_add_cancel A _).symm
  have hB : B.PosSemidef := by
    convert hBl.add ((PosSemidef.one : (1 : Matrix J J ℝ).PosSemidef).smul hc) using 1
    exact (sub_add_cancel B _).symm
  constructor
  · convert (hAl.kronecker hB).add
      (((PosSemidef.one : (1 : Matrix I I ℝ).PosSemidef).smul ha).kronecker hBl) using 1 <;> try rfl
    ext ⟨i,k⟩ ⟨j,l⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, kronecker_apply,
      one_apply, Prod.mk.injEq]
    by_cases hij : i=j <;> by_cases hkl : k=l <;> simp [hij, hkl] <;> ring
  · convert (hAu.kronecker
      ((PosSemidef.one : (1 : Matrix J J ℝ).PosSemidef).smul he)).add
      (hA.kronecker hBu) using 1 <;> try rfl
    ext ⟨i,k⟩ ⟨j,l⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, kronecker_apply,
      one_apply, Prod.mk.injEq]
    by_cases hij : i=j <;> by_cases hkl : k=l <;> simp [hij, hkl] <;> ring

/-- For [a real matrix G](hyp:G) and [a number d of coordinates](hyp:d),
[the tensor Gram matrix](goal) is indexed by d-tuples of original indices;
each entry is the product of the corresponding d entries of G. -/
def tensorGram {I : Type*} (G : Matrix I I ℝ) (d : ℕ) :
    Matrix (Fin d → I) (Fin d → I) ℝ :=
  fun i j => ∏ k, G (i k) (j k)

/-- If [c is nonnegative](hyp:hc), [C is nonnegative](hyp:hC),
[G minus c times the identity is positive semidefinite](hyp:hl), and
[C times the identity minus G is positive semidefinite](hyp:hu), then
[the d-coordinate tensor Gram matrix minus c to the power d times the identity
and C to the power d times the identity minus that tensor Gram matrix are
both positive semidefinite](goal). -/
lemma tensorGram_pos_bounds {I : Type*} [Fintype I] [DecidableEq I]
    (G : Matrix I I ℝ) (c C : ℝ) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hl : (G-c • (1 : Matrix I I ℝ)).PosSemidef)
    (hu : (C • (1 : Matrix I I ℝ)-G).PosSemidef) (d : ℕ) :
    (tensorGram G d-c^d • (1 : Matrix (Fin d → I) (Fin d → I) ℝ)).PosSemidef ∧
      (C^d • (1 : Matrix (Fin d → I) (Fin d → I) ℝ)-tensorGram G d).PosSemidef := by
  classical
  induction d with
  | zero =>
    have he : tensorGram G 0 = 1 := by
      ext i j
      simp [tensorGram, Matrix.one_apply, Subsingleton.elim i j]
    simp only [he, pow_zero, one_smul, sub_self]
    exact ⟨PosSemidef.zero, PosSemidef.zero⟩
  | succ d ih =>
    obtain ⟨hlo, hup⟩ := kronecker_pos_bounds (tensorGram G d) G
      (c^d) (C^d) c C (pow_nonneg hc _) hc hC ih.1 ih.2 hl hu
    let e := Fin.succFunEquiv I d
    have he (a : ℝ) :
        ((tensorGram G d ⊗ₖ G)-a • (1 : Matrix ((Fin d → I) × I) ((Fin d → I) × I) ℝ)).submatrix e e =
          tensorGram G (d+1)-a • (1 : Matrix (Fin (d+1) → I) (Fin (d+1) → I) ℝ) := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, kronecker_apply, tensorGram, Fin.prod_univ_castSucc,
        e, Fin.succFunEquiv_apply]
      congr 1
      congr 1
      by_cases hij : i=j
      · subst j; simp
      · have heij : e i ≠ e j := fun h => hij (e.injective h)
        simp only [e, Fin.succFunEquiv_apply] at heij
        simp only [if_neg hij, if_neg heij]
    constructor
    · simpa only [he, pow_succ] using hlo.submatrix e
    · have hex :
          ((C^d*C) • (1 : Matrix ((Fin d → I) × I) ((Fin d → I) × I) ℝ)-tensorGram G d ⊗ₖ G).submatrix e e =
            C^(d+1) • (1 : Matrix (Fin (d+1) → I) (Fin (d+1) → I) ℝ)-tensorGram G (d+1) := by
        rw [← neg_sub]
        change -((tensorGram G d ⊗ₖ G-(C^d*C) • 1).submatrix e e) = _
        rw [he, pow_succ, neg_sub]
      simpa only [hex] using hup.submatrix e

/-- If [G minus c times the identity is positive semidefinite](hyp:hl) and
[C times the identity minus G is positive semidefinite](hyp:hu), then
[the quadratic form of G at b lies between c and C times the sum of squared
coefficients of b](goal). -/
lemma gram_riesz_of_pos_bounds {I : Type*} [Fintype I] [DecidableEq I]
    (G : Matrix I I ℝ) (c C : ℝ)
    (hl : (G-c • (1 : Matrix I I ℝ)).PosSemidef)
    (hu : (C • (1 : Matrix I I ℝ)-G).PosSemidef) (b : I → ℝ) :
    c*(∑ i, b i^2) ≤ ∑ i, ∑ j, b i*G i j*b j ∧
      (∑ i, ∑ j, b i*G i j*b j) ≤ C*(∑ i, b i^2) := by
  have hlo := hl.dotProduct_mulVec_nonneg b
  have hup := hu.dotProduct_mulVec_nonneg b
  simp only [star_trivial, sub_mulVec, dotProduct_sub, scalar_identity_quad, matrix_quad_eq_sum G b] at hlo hup
  exact ⟨sub_nonneg.mp hlo, sub_nonneg.mp hup⟩

/-- Suppose [G is symmetric](hyp:hG), [c−δ is nonnegative](hyp:hc),
[C+δ is nonnegative](hyp:hC), [the diagonal entries lie between c and C](hyp:hdiag),
and [each row's sum of absolute off-diagonal entries is at most δ](hyp:hrow).
Then [the quadratic form of the d-coordinate tensor Gram matrix at b lies
between the d-th powers of c−δ and C+δ times the sum of squared coefficients
of b](goal). -/
lemma tensorGram_riesz_of_row_bounds {I : Type*} [Fintype I] [DecidableEq I]
    (G : Matrix I I ℝ) (hG : ∀ i j, G i j = G j i)
    (c C delta : ℝ) (hc : 0 ≤ c-delta) (hC : 0 ≤ C+delta)
    (hdiag : ∀ i, c ≤ G i i ∧ G i i ≤ C)
    (hrow : ∀ i, ∑ j ∈ Finset.univ.erase i, |G i j| ≤ delta)
    (d : ℕ) (b : (Fin d → I) → ℝ) :
    (c-delta)^d*(∑ i, b i^2) ≤ ∑ i, ∑ j, b i*tensorGram G d i j*b j ∧
      (∑ i, ∑ j, b i*tensorGram G d i j*b j) ≤ (C+delta)^d*(∑ i, b i^2) := by
  obtain ⟨hl, hu⟩ := gram_pos_bounds_of_riesz G hG (c-delta) (C+delta)
    (gram_riesz_of_row_bounds G hG c C delta hdiag hrow)
  obtain ⟨htl, htu⟩ := tensorGram_pos_bounds G (c-delta) (C+delta) hc hC hl hu d
  exact gram_riesz_of_pos_bounds (tensorGram G d) _ _ htl htu b

end Papers.CateLrNov22.Prior.GaussianFlatGram
