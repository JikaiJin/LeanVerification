module

public import Causalean.Mathlib.Analysis.SpecialFunctions.Jacobi.Legendre
public import Papers.CateLrNov22.Prior.Helpers.Common
public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.Topology.Algebra.MvPolynomial
public import Toolkit.Foundations.Analysis.Normed.PolynomialNormBounds

@[expose] public section

/-!
The weighted polynomial inequality on the actual uniform unit cube. Finite
normalized shifted-Legendre expansion is derived from polynomial degree, and
its coefficient norm is identified with the actual L2 norm by integration.
The final degree factor is exactly (m+1)^d; the weight constant depends only
on d and sigma. No Gaussian RKHS or eigenfunction assumption is used.
-/

namespace Papers.CateLrNov22.Prior.LegendreBounds.WeightedPolynomial

open MeasureTheory
open Causalean.Mathlib.Analysis.SpecialFunctions.Jacobi
open scoped BigOperators ENNReal InnerProductSpace

noncomputable section

/-- In [dimension d](hyp:d), the [unit cube](goal) consists of vectors with
coordinates between zero and one, including both endpoints. -/
abbrev Cube (d : ℕ) := Papers.CateLrNov22.Prior.Cube d

/-- For [d coordinates](hyp:d) and [maximum coordinate degree m](hyp:m), the
[degree box](goal) consists of vectors of integer degrees from zero through m. -/
abbrev Box (d m : ℕ) := Fin d → Fin (m + 1)

/-- In [dimension d](hyp:d), the [uniform cube measure](goal) is the product of
uniform measures on the unit interval. -/
abbrev cubeMeasure (d : ℕ) : Measure (Cube d) := Papers.CateLrNov22.Prior.cubeMeasure d

/-- In [dimension d](hyp:d), the uniform cube measure [has total mass one](goal). -/
instance cubeMeasure_isProbability (d : ℕ) : IsProbabilityMeasure (cubeMeasure d) := by
  unfold cubeMeasure
  infer_instance

/-- In [dimension d](hyp:d), the [evaluation](goal) of [a real polynomial P](hyp:P)
at [a point x in the unit cube](hyp:x) is its value at the coordinates of x. -/
def evalCube (d : ℕ) (P : MvPolynomial (Fin d) ℝ) (x : Cube d) : ℝ :=
  MvPolynomial.eval (fun i => (x i : ℝ)) P

/-- In [dimension d](hyp:d), for [a real scale σ](hyp:σ) and [a cube point x](hyp:x),
the [Gaussian weight](goal) is exp of minus the sum of squared coordinates divided
by twice σ squared. -/
def weight (d : ℕ) (σ : ℝ) (x : Cube d) : ℝ :=
  Real.exp (-(∑ i : Fin d, (x i : ℝ) ^ 2) / (2 * σ ^ 2))

/-- In [dimension d](hyp:d), with [scale σ](hyp:σ), the [weighted evaluation](goal)
of [a polynomial P](hyp:P) at [a cube point x](hyp:x) is its value multiplied by
the Gaussian weight at x. -/
def weightedEval (d : ℕ) (σ : ℝ) (P : MvPolynomial (Fin d) ℝ) (x : Cube d) : ℝ :=
  weight d σ x * evalCube d P x

/-- For [degree j](hyp:j) and [a real argument x](hyp:x), the [shifted Legendre
value](goal) is the degree-j shifted Legendre polynomial evaluated at x. -/
def shiftedLegendre (j : ℕ) (x : ℝ) : ℝ :=
  Polynomial.aeval x (Polynomial.shiftedLegendre j)

/-- For [degree j](hyp:j) and [a real argument x](hyp:x), the [normalized shifted
Legendre value](goal) is the shifted Legendre value multiplied by the square
root of 2j + 1. -/
def normalizedLegendre (j : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 * (j : ℝ) + 1) * shiftedLegendre j x

/-- In [dimension d](hyp:d), with [maximum coordinate degree m](hyp:m), the
[tensor Legendre value](goal) for [a vector α of coordinate degrees](hyp:α) at
[a cube point x](hyp:x) is the product of the corresponding normalized shifted
Legendre values across coordinates. -/
def tensorLegendre (d m : ℕ) (α : Box d m) (x : Cube d) : ℝ :=
  ∏ i : Fin d, normalizedLegendre (α i).val (x i : ℝ)

/-- [The shifted Legendre polynomial of every degree is continuous on the real line](goal). -/
@[fun_prop]
theorem continuous_shiftedLegendre (j : ℕ) : Continuous (shiftedLegendre j) :=
  (Polynomial.shiftedLegendre j).continuous_aeval

/-- [The normalized shifted Legendre polynomial of every degree is continuous
on the real line](goal). -/
@[fun_prop]
theorem continuous_normalizedLegendre (j : ℕ) : Continuous (normalizedLegendre j) :=
  continuous_const.mul (continuous_shiftedLegendre j)

/-- [Every tensor Legendre function is continuous on the unit cube, in any
dimension and for any vector of degrees bounded by m](goal). -/
@[fun_prop]
theorem continuous_tensorLegendre (d m : ℕ) (α : Box d m) :
    Continuous (tensorLegendre d m α) := by
  unfold tensorLegendre
  fun_prop

/-- [Every real multivariate polynomial defines a continuous function on the
unit cube](goal). -/
@[fun_prop]
theorem continuous_evalCube (d : ℕ) (P : MvPolynomial (Fin d) ℝ) :
    Continuous (evalCube d P) := by
  exact P.continuous_eval.comp (continuous_pi (fun i =>
    continuous_subtype_val.comp (continuous_apply i)))

/-- [The Gaussian cube weight is continuous for every dimension and real scale](goal). -/
@[fun_prop]
theorem continuous_weight (d : ℕ) (σ : ℝ) : Continuous (weight d σ) := by
  unfold weight
  fun_prop

/-- [Every polynomial multiplied by the Gaussian weight is continuous on the
unit cube, for every real scale](goal). -/
@[fun_prop]
theorem continuous_weightedEval (d : ℕ) (σ : ℝ) (P : MvPolynomial (Fin d) ℝ) :
    Continuous (weightedEval d σ P) :=
  (continuous_weight d σ).mul (continuous_evalCube d P)

/-- If [a real function on the d-dimensional cube is continuous](hyp:hf), then
for [any nonnegative extended-real exponent p](hyp:p), [the function belongs
to Lp under the uniform cube measure](goal). -/
theorem continuous_cube_memLp (d : ℕ) (f : Cube d → ℝ) (hf : Continuous f) (p : ℝ≥0∞) :
    MemLp f p (cubeMeasure d) :=
  hf.memLp_of_hasCompactSupport (isClosed_tsupport f).isCompact

/-- If [a real function on the d-dimensional cube is continuous](hyp:hf), then
[it is integrable under the uniform cube measure](goal). -/
theorem continuous_cube_integrable (d : ℕ) (f : Cube d → ℝ) (hf : Continuous f) :
    Integrable f (cubeMeasure d) :=
  memLp_one_iff_integrable.mp (continuous_cube_memLp d f hf 1)

/-- In [dimension d](hyp:d), the [L2 element represented by a polynomial](goal)
is the equivalence class of [the polynomial P](hyp:P) evaluated on the cube,
under the uniform cube measure. -/
def polyL2 (d : ℕ) (P : MvPolynomial (Fin d) ℝ) : Lp ℝ 2 (cubeMeasure d) :=
  (continuous_cube_memLp d _ (continuous_evalCube d P) 2).toLp (evalCube d P)

/-- In [dimension d](hyp:d), for [scale σ](hyp:σ) and [a polynomial P](hyp:P),
the [weighted polynomial's L2 element](goal) is the equivalence class of its
Gaussian-weighted evaluation under the uniform cube measure. -/
def weightedPolyL2 (d : ℕ) (σ : ℝ) (P : MvPolynomial (Fin d) ℝ) : Lp ℝ 2 (cubeMeasure d) :=
  (continuous_cube_memLp d _ (continuous_weightedEval d σ P) 2).toLp (weightedEval d σ P)

/-- If [x lies between zero and one, including the endpoints](hyp:hx), then
[the absolute value of the degree-j shifted Legendre polynomial at x is at most one](goal). -/
theorem shiftedLegendre_abs_le_one (j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |shiftedLegendre j x| ≤ 1 := by
  rw [shiftedLegendre, ← jacobiShifted_zero_zero_eq_shiftedLegendre]
  exact jacobiShifted_abs_le_one j 0 0 x (by norm_num) (by norm_num) (by norm_num) hx

/-- If [x lies between zero and one, including the endpoints](hyp:hx), then
[the squared normalized shifted Legendre value of degree j at x is at most 2j + 1](goal). -/
theorem normalizedLegendre_sq_le (j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    normalizedLegendre j x ^ 2 ≤ 2 * (j : ℝ) + 1 := by
  have hb := shiftedLegendre_abs_le_one j hx
  have hsq : shiftedLegendre j x ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (shiftedLegendre j x), sq_abs (shiftedLegendre j x),
      abs_nonneg (shiftedLegendre j x)]
  rw [normalizedLegendre, mul_pow, Real.sq_sqrt (by positivity)]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 2 * (j : ℝ) + 1 by positivity)

/-- [The integral from zero to one of the product of normalized shifted Legendre
polynomials of degrees j and k equals one when j = k and zero otherwise](goal). -/
theorem normalizedLegendre_interval_gram (j k : ℕ) :
    (∫ x in (0 : ℝ)..1, normalizedLegendre j x * normalizedLegendre k x) =
      if j = k then 1 else 0 := by
  have hfactor :
      (∫ x in (0 : ℝ)..1, normalizedLegendre j x * normalizedLegendre k x) =
        (Real.sqrt (2 * (j : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 1)) *
          (∫ x in (0 : ℝ)..1, shiftedLegendre j x * shiftedLegendre k x) := by
    calc
      _ = ∫ x in (0 : ℝ)..1,
          (Real.sqrt (2 * (j : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 1)) *
            (shiftedLegendre j x * shiftedLegendre k x) := by
        apply intervalIntegral.integral_congr
        intro x _
        unfold normalizedLegendre
        ring
      _ = _ := intervalIntegral.integral_const_mul _ _
  rw [hfactor]
  change _ * (∫ x in (0 : ℝ)..1,
    Polynomial.aeval x (Polynomial.shiftedLegendre j) *
      Polynomial.aeval x (Polynomial.shiftedLegendre k)) = _
  rw [shiftedLegendre_orthogonal_unit]
  by_cases hjk : j = k
  · subst k
    simp only [if_true]
    rw [← pow_two, Real.sq_sqrt (by positivity)]
    field_simp
  · simp [hjk]

/-- [Under the uniform probability measure on the unit interval, the expected
product of normalized shifted Legendre polynomials of degrees j and k equals
one when j = k and zero otherwise](goal). -/
theorem normalizedLegendre_unit_gram (j k : ℕ) :
    (∫ x : unitInterval, normalizedLegendre j (x : ℝ) * normalizedLegendre k (x : ℝ)) =
      if j = k then 1 else 0 := by
  calc
    _ = ∫ x in Set.Icc (0 : ℝ) 1, normalizedLegendre j x * normalizedLegendre k x :=
      integral_subtype measurableSet_Icc _
    _ = ∫ x in (0 : ℝ)..1, normalizedLegendre j x * normalizedLegendre k x := by
      rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num)]
    _ = _ := normalizedLegendre_interval_gram j k

/-- The [real shifted Legendre sequence](goal) has [the degree-j shifted Legendre
polynomial with coefficients converted to real numbers as its j-th element](step:1),
and [each such element has degree exactly j](step:2). -/
def realLegendreSequence : Polynomial.Sequence ℝ where
  elems' j := (Polynomial.shiftedLegendre j).map (Int.castRingHom ℝ)
  degree_eq' j := by
    have hinj : Function.Injective (Int.castRingHom ℝ) := by
      intro a b h
      change (a : ℝ) = (b : ℝ) at h
      exact Int.cast_injective h
    rw [Polynomial.degree_map_eq_of_injective hinj, Polynomial.degree_shiftedLegendre]

/-- If [the monomial degree k is at most m](hyp:hk), then [there are real
coefficients, independent of the evaluation point, that express x to the
power k as a linear combination of normalized shifted Legendre polynomials
of degrees zero through m for every real x](goal). -/
theorem monomial_legendre_expansion (m k : ℕ) (hk : k ≤ m) :
    ∃ a : Fin (m + 1) → ℝ, ∀ x : ℝ,
      x ^ k = ∑ j : Fin (m + 1), a j * normalizedLegendre j.val x := by
  classical
  have hunit (j : ℕ) : IsUnit (realLegendreSequence j).leadingCoeff :=
    isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr (realLegendreSequence.ne_zero j))
  have hrange : Set.range (fun j : Fin (m + 1) => realLegendreSequence j.val) =
      realLegendreSequence '' Set.Iic m := by
    ext q
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j.val, Nat.le_of_lt_succ j.isLt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩
  have hspan : Submodule.span ℝ
      (Set.range (fun j : Fin (m + 1) => realLegendreSequence j.val)) =
        Polynomial.degreeLE ℝ m := by
    rw [hrange]
    exact realLegendreSequence.span_degreeLE (fun j _ => hunit j)
  have hmem : (Polynomial.X ^ k : Polynomial ℝ) ∈ Submodule.span ℝ
      (Set.range (fun j : Fin (m + 1) => realLegendreSequence j.val)) := by
    rw [hspan, Polynomial.mem_degreeLE, Polynomial.degree_X_pow]
    exact_mod_cast hk
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  refine ⟨fun j => b j / Real.sqrt (2 * (j.val : ℝ) + 1), ?_⟩
  intro x
  have heval := congrArg (fun q : Polynomial ℝ => q.eval x) hb
  have heval' : (∑ j : Fin (m + 1), b j * shiftedLegendre j.val x) = x ^ k := by
    simpa [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul,
      realLegendreSequence, shiftedLegendre, Polynomial.eval_map, Polynomial.aeval_def] using heval
  calc
    _ = ∑ j : Fin (m + 1), b j * shiftedLegendre j.val x := heval'.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      have hs : Real.sqrt (2 * (j.val : ℝ) + 1) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      unfold normalizedLegendre
      field_simp

/-- If [a real polynomial in d variables has degree at most m in each coordinate](hyp:hdeg),
then [it has a tensor Legendre expansion using coordinate degrees zero through m,
with coefficients that give the polynomial's value at every cube point](goal). -/
theorem tensor_legendre_expansion (d m : ℕ) (P : MvPolynomial (Fin d) ℝ)
    (hdeg : ∀ i, P.degreeOf i ≤ m) :
    ∃ a : Box d m → ℝ, ∀ x : Cube d,
      evalCube d P x = ∑ α : Box d m, a α * tensorLegendre d m α x := by
  classical
  let b : ℕ → Fin (m + 1) → ℝ := fun k =>
    if hk : k ≤ m then Classical.choose (monomial_legendre_expansion m k hk) else fun _ => 0
  have hb (k : ℕ) (hk : k ≤ m) (t : ℝ) :
      t ^ k = ∑ j : Fin (m + 1), b k j * normalizedLegendre j.val t := by
    dsimp only [b]
    rw [dif_pos hk]
    exact Classical.choose_spec (monomial_legendre_expansion m k hk) t
  refine ⟨fun β => ∑ α ∈ P.support, P.coeff α * ∏ i : Fin d, b (α i) (β i), ?_⟩
  intro x
  rw [evalCube, MvPolynomial.eval_eq']
  calc
    _ = ∑ α ∈ P.support, P.coeff α *
        ∏ i : Fin d, ∑ j : Fin (m + 1), b (α i) j * normalizedLegendre j.val (x i : ℝ) := by
      apply Finset.sum_congr rfl
      intro α hα
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      exact hb (α i) (MvPolynomial.degreeOf_le_iff.mp (hdeg i) α hα) (x i : ℝ)
    _ = ∑ α ∈ P.support, ∑ β : Box d m,
        P.coeff α * ∏ i : Fin d, (b (α i) (β i) * normalizedLegendre (β i).val (x i : ℝ)) := by
      simp_rw [Fintype.prod_sum, Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro β _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro α _
      simp only [Finset.prod_mul_distrib, tensorLegendre]
      ring

/-- [Under the uniform measure on the d-dimensional cube, the expected product
of tensor Legendre functions indexed by α and β equals one when the degree
vectors agree and zero otherwise](goal). -/
theorem tensor_legendre_gram (d m : ℕ) (α β : Box d m) :
    (∫ x, tensorLegendre d m α x * tensorLegendre d m β x ∂cubeMeasure d) =
      if α = β then 1 else 0 := by
  classical
  simp only [tensorLegendre, ← Finset.prod_mul_distrib, cubeMeasure, Papers.CateLrNov22.Prior.cubeMeasure]
  rw [integral_fintype_prod_eq_prod (fun (i : Fin d) (t : unitInterval) =>
    normalizedLegendre (α i).val (t : ℝ) * normalizedLegendre (β i).val (t : ℝ))]
  simp only [normalizedLegendre_unit_gram]
  by_cases h : α = β
  · subst β
    simp
  · rw [if_neg h]
    have hex : ∃ i, α i ≠ β i := by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    obtain ⟨i, hi⟩ := hex
    have hval : (α i).val ≠ (β i).val := fun he => hi (Fin.ext he)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hval)

/-- [The integral of the square of a finite tensor Legendre expansion under
the uniform cube measure equals the sum of its squared coefficients](goal). -/
theorem tensor_legendre_parseval (d m : ℕ) (a : Box d m → ℝ) :
    (∫ x, (∑ α : Box d m, a α * tensorLegendre d m α x) ^ 2 ∂cubeMeasure d) =
      ∑ α : Box d m, a α ^ 2 := by
  classical
  have halg (x : Cube d) :
      (∑ α : Box d m, a α * tensorLegendre d m α x) ^ 2 =
        ∑ α : Box d m, ∑ β : Box d m,
          (a α * a β) * (tensorLegendre d m α x * tensorLegendre d m β x) := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro β _
    ring
  have hi (α β : Box d m) : Integrable
      (fun x => (a α * a β) * (tensorLegendre d m α x * tensorLegendre d m β x))
      (cubeMeasure d) :=
    continuous_cube_integrable d _
      (continuous_const.mul ((continuous_tensorLegendre d m α).mul
        (continuous_tensorLegendre d m β)))
  have hsum (α : Box d m) : Integrable
      (fun x => ∑ β : Box d m,
        (a α * a β) * (tensorLegendre d m α x * tensorLegendre d m β x)) (cubeMeasure d) :=
    continuous_cube_integrable d _ (by fun_prop)
  simp_rw [halg]
  rw [integral_finsetSum Finset.univ (fun α _ => hsum α)]
  simp_rw [integral_finsetSum Finset.univ (fun β _ => hi _ β), integral_const_mul,
    tensor_legendre_gram]
  simp [mul_ite, pow_two]

/-- If [a real function on the d-dimensional cube belongs to L2 under the
uniform measure](hyp:hf), then [the squared norm of its L2 equivalence class
equals the integral of the squared function](goal). -/
theorem norm_toLp_sq_eq_integral_sq (d : ℕ) (f : Cube d → ℝ)
    (hf : MemLp f 2 (cubeMeasure d)) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂cubeMeasure d := by
  calc
    _ = inner ℝ (hf.toLp f) (hf.toLp f) := (real_inner_self_eq_norm_sq _).symm
    _ = ∫ x, (hf.toLp f x) ^ 2 ∂cubeMeasure d := by
      rw [L2.inner_def]
      simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    _ = _ := integral_congr_ae ((hf.coeFn_toLp).fun_comp (fun t : ℝ => t ^ 2))

/-- If [a polynomial equals the tensor Legendre expansion with coefficients a
at every cube point](hyp:ha), then [its squared L2 norm under the uniform cube
measure equals the sum of the squared coefficients](goal). -/
theorem polynomial_parseval (d m : ℕ) (P : MvPolynomial (Fin d) ℝ) (a : Box d m → ℝ)
    (ha : ∀ x : Cube d, evalCube d P x = ∑ α : Box d m, a α * tensorLegendre d m α x) :
    ‖polyL2 d P‖ ^ 2 = ∑ α : Box d m, a α ^ 2 := by
  rw [polyL2, norm_toLp_sq_eq_integral_sq]
  simp_rw [ha]
  exact tensor_legendre_parseval d m a

/-- [The sum of 2j + 1 over integer degrees j from zero through m equals
(m + 1) squared](goal). -/
theorem sum_odd (m : ℕ) :
    (∑ j : Fin (m + 1), (2 * (j.val : ℝ) + 1)) = ((m : ℝ) + 1) ^ 2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

/-- [At every point of the d-dimensional unit cube, the sum of squared tensor
Legendre values over all coordinate degrees from zero through m is at most
(m + 1) to the power 2d](goal). -/
theorem tensor_legendre_square_sum_le (d m : ℕ) (x : Cube d) :
    (∑ α : Box d m, tensorLegendre d m α x ^ 2) ≤ (((m : ℝ) + 1) ^ d) ^ 2 := by
  classical
  calc
    _ ≤ ∑ α : Box d m, ∏ i : Fin d, (2 * ((α i).val : ℝ) + 1) := by
      apply Finset.sum_le_sum
      intro α _
      have hprod : tensorLegendre d m α x ^ 2 =
          ∏ i : Fin d, normalizedLegendre (α i).val (x i : ℝ) ^ 2 := by
        simp only [tensorLegendre, pow_two, Finset.prod_mul_distrib]
      rw [hprod]
      exact Finset.prod_le_prod (fun i _ => sq_nonneg _)
        (fun i _ => normalizedLegendre_sq_le (α i).val (x i).property)
    _ = ∏ _i : Fin d, ∑ j : Fin (m + 1), (2 * (j.val : ℝ) + 1) :=
      (Fintype.prod_sum (fun (_i : Fin d) (j : Fin (m + 1)) => (2 * (j.val : ℝ) + 1))).symm
    _ = (((m : ℝ) + 1) ^ d) ^ 2 := by
      simp only [sum_odd, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← pow_mul, ← pow_mul]
      congr 1
      omega

/-- If [a polynomial in d variables has degree at most m in each coordinate](hyp:hdeg),
then [its absolute value at any cube point is at most (m + 1) to the power d
times its L2 norm under the uniform cube measure](goal). -/
theorem polynomial_pointwise (d m : ℕ) (P : MvPolynomial (Fin d) ℝ)
    (hdeg : ∀ i, P.degreeOf i ≤ m) (x : Cube d) :
    |evalCube d P x| ≤ ((m : ℝ) + 1) ^ d * ‖polyL2 d P‖ := by
  have hmap : (cubeMeasure d).map (fun y i => (y i : ℝ)) =
      Toolkit.Foundations.Analysis.Normed.rectangleUniformMeasure d
        (fun _ => 0) (fun _ => 1) := by
    unfold cubeMeasure Papers.CateLrNov22.Prior.cubeMeasure
      Toolkit.Foundations.Analysis.Normed.rectangleUniformMeasure
    rw [Measure.pi_map_pi (fun _ => measurable_subtype_coe.aemeasurable)]
    simp only [unitInterval.measurePreserving_coe.map_eq, ProbabilityTheory.cond,
      Real.volume_Icc, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  have hnorm : ‖polyL2 d P‖ ^ 2 =
      ∫ y, (MvPolynomial.eval y P) ^ 2
        ∂Toolkit.Foundations.Analysis.Normed.rectangleUniformMeasure d
          (fun _ => 0) (fun _ => 1) := by
    have hmeas : Measurable (fun y : Cube d => fun i => (y i : ℝ)) :=
      measurable_pi_lambda _ (fun i =>
        measurable_subtype_coe.comp (measurable_pi_apply i))
    rw [polyL2, norm_toLp_sq_eq_integral_sq, ← hmap]
    exact (integral_map hmeas.aemeasurable
      (P.continuous_eval.pow 2).aestronglyMeasurable).symm
  have h := Toolkit.Foundations.Analysis.Normed.polynomial_sup_norm_le_l2 d
    (fun _ => m) (fun _ => 0) (fun _ => 1) (fun _ => by norm_num)
    P hdeg (fun i => (x i : ℝ)) (fun i => (x i).property)
  rw [← hnorm, Real.sqrt_sq (norm_nonneg _)] at h
  simpa [evalCube] using h

/-- [For every point of the d-dimensional unit cube, the sum of its squared
coordinates is nonnegative and at most d](goal). -/
theorem cube_square_sum_bounds (d : ℕ) (x : Cube d) :
    0 ≤ (∑ i : Fin d, (x i : ℝ) ^ 2) ∧ (∑ i : Fin d, (x i : ℝ) ^ 2) ≤ (d : ℝ) := by
  constructor
  · exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  · calc
      _ ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum (fun i _ => by
        have hi := (x i).property
        nlinarith [hi.1, hi.2])
      _ = (d : ℝ) := by simp

/-- If [the scale σ is positive](hyp:hσ), then [at every point of the
d-dimensional unit cube the Gaussian weight lies between exp(−d/(2σ²))
and one, including both bounds](goal). -/
theorem weight_bounds (d : ℕ) (σ : ℝ) (hσ : 0 < σ) (x : Cube d) :
    Real.exp (-(d : ℝ) / (2 * σ ^ 2)) ≤ weight d σ x ∧ weight d σ x ≤ 1 := by
  have hs := cube_square_sum_bounds d x
  have hden : 0 < 2 * σ ^ 2 := by positivity
  constructor
  · apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (neg_le_neg hs.2) hden.le
  · have he : -(∑ i : Fin d, (x i : ℝ) ^ 2) / (2 * σ ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.1) hden.le
    simpa only [weight, Real.exp_zero] using (Real.exp_le_exp.mpr he)

/-- If [the scale σ is positive](hyp:hσ), then [at every point of the
d-dimensional unit cube a polynomial's absolute value is at most
exp(d/(2σ²)) times its Gaussian-weighted absolute value](goal). -/
theorem eval_le_weighted (d : ℕ) (σ : ℝ) (hσ : 0 < σ)
    (P : MvPolynomial (Fin d) ℝ) (x : Cube d) :
    |evalCube d P x| ≤ Real.exp ((d : ℝ) / (2 * σ ^ 2)) * |weightedEval d σ P x| := by
  have hw := weight_bounds d σ hσ x
  have hC : 0 ≤ Real.exp ((d : ℝ) / (2 * σ ^ 2)) := (Real.exp_pos _).le
  have hcw : 1 ≤ Real.exp ((d : ℝ) / (2 * σ ^ 2)) * weight d σ x := by
    calc
      1 = Real.exp ((d : ℝ) / (2 * σ ^ 2)) *
          Real.exp (-(d : ℝ) / (2 * σ ^ 2)) := by
        rw [← Real.exp_add]
        have hz : (d : ℝ) / (2 * σ ^ 2) + -(d : ℝ) / (2 * σ ^ 2) = 0 := by ring
        rw [hz, Real.exp_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left hw.1 hC
  have hwpos : 0 < weight d σ x := Real.exp_pos _
  calc
    _ ≤ (Real.exp ((d : ℝ) / (2 * σ ^ 2)) * weight d σ x) * |evalCube d P x| := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hcw (abs_nonneg _)
    _ = _ := by rw [weightedEval, abs_mul, abs_of_pos hwpos]; ring

/-- If [the scale σ is positive](hyp:hσ), then [a polynomial's L2 norm under
the uniform measure on the d-dimensional cube is at most exp(d/(2σ²)) times
the L2 norm of its Gaussian-weighted version](goal). -/
theorem polynomial_l2_le_weighted (d : ℕ) (σ : ℝ) (hσ : 0 < σ)
    (P : MvPolynomial (Fin d) ℝ) :
    ‖polyL2 d P‖ ≤ Real.exp ((d : ℝ) / (2 * σ ^ 2)) * ‖weightedPolyL2 d σ P‖ := by
  let C : ℝ := Real.exp ((d : ℝ) / (2 * σ ^ 2))
  have hC : 0 ≤ C := (Real.exp_pos _).le
  have hf := continuous_cube_memLp d _ (continuous_evalCube d P) 2
  have hg := continuous_cube_memLp d _ (continuous_weightedEval d σ P) 2
  have he : eLpNorm (evalCube d P) 2 (cubeMeasure d) ≤
      ENNReal.ofReal C * eLpNorm (weightedEval d σ P) 2 (cubeMeasure d) := by
    calc
      _ ≤ eLpNorm (C • weightedEval d σ P) 2 (cubeMeasure d) := by
        apply eLpNorm_mono
        intro x
        simpa only [Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul, abs_mul,
          abs_of_nonneg hC] using eval_le_weighted d σ hσ P x
      _ = _ := by rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hC]
  have hfin : ENNReal.ofReal C * eLpNorm (weightedEval d σ P) 2 (cubeMeasure d) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top
  have hreal := ENNReal.toReal_mono hfin he
  simpa only [polyL2, weightedPolyL2, Lp.norm_toLp, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hC] using hreal

/-- If [the scale σ is positive](hyp:hσ) and [a polynomial in d variables has
degree at most m in each coordinate](hyp:hdeg), then [its Gaussian-weighted
absolute value at every cube point is at most exp(d/(2σ²)) times (m + 1) to
the power d times its weighted L2 norm under the uniform cube measure](goal). -/
theorem weighted_poly_pointwise (d m : ℕ) (σ : ℝ) (hσ : 0 < σ)
    (P : MvPolynomial (Fin d) ℝ) (hdeg : ∀ i, P.degreeOf i ≤ m) (x : Cube d) :
    |weightedEval d σ P x| ≤
      Real.exp ((d : ℝ) / (2 * σ ^ 2)) * ((m : ℝ) + 1) ^ d * ‖weightedPolyL2 d σ P‖ := by
  have hw := weight_bounds d σ hσ x
  have hwpos : 0 < weight d σ x := Real.exp_pos _
  calc
    _ ≤ |evalCube d P x| := by
      rw [weightedEval, abs_mul, abs_of_pos hwpos]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hw.2 (abs_nonneg _)
    _ ≤ ((m : ℝ) + 1) ^ d * ‖polyL2 d P‖ := polynomial_pointwise d m P hdeg x
    _ ≤ ((m : ℝ) + 1) ^ d *
        (Real.exp ((d : ℝ) / (2 * σ ^ 2)) * ‖weightedPolyL2 d σ P‖) :=
      mul_le_mul_of_nonneg_left (polynomial_l2_le_weighted d σ hσ P) (by positivity)
    _ = _ := by ring

/-- If [the scale σ is positive](hyp:hσ) and [a polynomial in d variables has
degree at most m in each coordinate](hyp:hdeg), then [the essential supremum
of its Gaussian-weighted absolute value is at most exp(d/(2σ²)) times
(m + 1) to the power d times its Gaussian-weighted L2 norm, with both norms
taken under the uniform measure on the unit cube](goal). -/
theorem weighted_poly_eLpNorm (d m : ℕ) (σ : ℝ) (hσ : 0 < σ)
    (P : MvPolynomial (Fin d) ℝ) (hdeg : ∀ i, P.degreeOf i ≤ m) :
    eLpNorm (weightedEval d σ P) ∞ (cubeMeasure d) ≤
      ENNReal.ofReal (Real.exp ((d : ℝ) / (2 * σ ^ 2)) * ((m : ℝ) + 1) ^ d) *
        eLpNorm (weightedEval d σ P) 2 (cubeMeasure d) := by
  have hmem := continuous_cube_memLp d _ (continuous_weightedEval d σ P) 2
  have hC : 0 ≤ Real.exp ((d : ℝ) / (2 * σ ^ 2)) * ((m : ℝ) + 1) ^ d := by positivity
  have hb : ∀ᵐ x ∂cubeMeasure d, ‖weightedEval d σ P x‖ ≤
      (Real.exp ((d : ℝ) / (2 * σ ^ 2)) * ((m : ℝ) + 1) ^ d) *
        ‖weightedPolyL2 d σ P‖ :=
    Filter.Eventually.of_forall (fun x => by
      simpa only [Real.norm_eq_abs] using weighted_poly_pointwise d m σ hσ P hdeg x)
  rw [eLpNorm_exponent_top]
  have h := eLpNormEssSup_le_of_ae_bound hb
  simpa only [ENNReal.ofReal_mul hC, weightedPolyL2, Lp.norm_toLp,
    ENNReal.ofReal_toReal hmem.eLpNorm_ne_top] using h

/-- If [the scale σ is positive](hyp:hσ), then [there exists a positive constant C,
depending only on d and σ, such that every polynomial of degree at most m in
each coordinate has Gaussian-weighted essential supremum at most C times
(m + 1) to the power d times its Gaussian-weighted L2 norm, with both norms
taken under the uniform measure on the unit cube](goal). -/
theorem weighted_poly (d : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (P : MvPolynomial (Fin d) ℝ),
      (∀ i, P.degreeOf i ≤ m) →
      eLpNorm (fun x : Cube d =>
        weight d σ x * MvPolynomial.eval (fun i => (x i : ℝ)) P)
        ∞ (cubeMeasure d) ≤
      ENNReal.ofReal (C * ((m : ℝ) + 1) ^ d) *
        eLpNorm (fun x : Cube d =>
          weight d σ x * MvPolynomial.eval (fun i => (x i : ℝ)) P)
          2 (cubeMeasure d) := by
  refine ⟨Real.exp ((d : ℝ) / (2 * σ ^ 2)), Real.exp_pos _, ?_⟩
  intro m P hdeg
  exact weighted_poly_eLpNorm d m σ hσ P hdeg

end

end Papers.CateLrNov22.Prior.LegendreBounds.WeightedPolynomial
