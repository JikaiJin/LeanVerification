module
public import Papers.CateLrNov22.Prior.Helpers.GaussianFlatScalar
public import Papers.CateLrNov22.Prior.Helpers.GaussianPolynomialCoercivity
public import Papers.CateLrNov22.Prior.Helpers.GaussianFlatTensor

/-! Exact polynomial realization of the reflected Fejér packets. The positive
cosine coefficients of the Fejér polynomial are squared by product-to-sum;
reflection removes the sine terms without changing the physical packet. -/

@[expose] public section

namespace Papers.CateLrNov22.Prior.GaussianFlatPolynomial
open Polynomial LocalizedPolynomial LocalizedPolynomialNorms GaussianFlatScalar
open Causalean.Mathlib.Analysis.Approximation.Chebyshev
open scoped BigOperators
noncomputable section

/-- For [a natural-number order](hyp:m), the [Fejér frequency function](goal)
assigns [frequency zero to the constant term](step:1) and [frequency j + 1 to
the term indexed by j, where j ranges from zero to m − 2](step:2). -/
def fejerFrequency (m : ℕ) : Option (Fin (m-1)) → ℕ
  | none => 0
  | some j => j.val+1

/-- For [a natural-number order m](hyp:m), the [Fejér cosine coefficient function](goal)
assigns [m/m² to the constant term](step:1) and [2(m − j − 1)/m² to the term
indexed by j, where j ranges from zero to m − 2](step:2). -/
def fejerCoefficient (m : ℕ) : Option (Fin (m-1)) → ℝ
  | none => (m : ℝ) / (m : ℝ)^2
  | some j => 2*((m : ℝ)-(j.val+1)) / (m : ℝ)^2

/-- [Every Fejér cosine coefficient is nonnegative](goal), for every natural-number
order and every admissible term index. -/
lemma fejerCoefficient_nonneg (m : ℕ) (i : Option (Fin (m-1))) :
    0 ≤ fejerCoefficient m i := by
  cases i with
  | none => dsimp [fejerCoefficient]; positivity
  | some j =>
    have hj : (j.val+1 : ℝ) ≤ m := by exact_mod_cast (show j.val+1 ≤ m by omega)
    dsimp [fejerCoefficient]
    positivity

/-- [Every frequency in the Fejér expansion of order m is at most m − 1](goal),
where subtraction is truncated at zero. -/
lemma fejerFrequency_le (m : ℕ) (i : Option (Fin (m-1))) :
    fejerFrequency m i ≤ m-1 := by
  cases i <;> simp only [fejerFrequency]
  · omega
  · omega

/-- If [the order m is positive](hyp:hm), [the Fejér polynomial evaluated at
(1 + cos t)/2 equals the sum of its cosine terms, each weighted by its Fejér
coefficient](goal). -/
lemma fejer_cosine_expansion (m : ℕ) (hm : 0 < m) (t : ℝ) :
    (A m).eval (cosineMap t) =
      ∑ i, fejerCoefficient m i * Real.cos ((fejerFrequency m i : ℝ)*t) := by
  rw [A_eval_source m hm]
  simp only [cosineMap, show 2*((1+Real.cos t)/2)-1 = Real.cos t by ring,
    Polynomial.Chebyshev.T_real_cos]
  simp only [Fintype.sum_option, fejerCoefficient, fejerFrequency,
    Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [add_div, Finset.mul_sum, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

/-- If [the order m is positive](hyp:hm), [the Fejér cosine coefficients sum
to one](goal). -/
lemma fejerCoefficient_sum (m : ℕ) (hm : 0 < m) :
    ∑ i, fejerCoefficient m i = 1 := by
  have h := fejer_cosine_expansion m hm 0
  simpa only [cosineMap_zero, A_eval_one m hm, mul_zero, Real.cos_zero, mul_one] using h.symm

/-- For [an integer order n](hyp:n), the [signed shifted Chebyshev polynomial](goal)
is the Chebyshev polynomial of order n with its argument replaced by 2x − 1. -/
def signedShiftedT (n : ℤ) : ℝ[X] :=
  (Polynomial.Chebyshev.T ℝ n).comp (C 2 * X - 1)

/-- [The signed shifted Chebyshev polynomial of integer order n equals the
shifted Chebyshev polynomial of order |n|](goal). -/
lemma signedShiftedT_eq (n : ℤ) : signedShiftedT n = shiftedT n.natAbs := by
  simp only [signedShiftedT, shiftedT, Polynomial.Chebyshev.T_natAbs]

/-- [The signed shifted Chebyshev polynomial of integer order n, evaluated
at (1 + cos t)/2, equals cos(nt)](goal). -/
lemma signedShiftedT_eval_cos (n : ℤ) (t : ℝ) :
    (signedShiftedT n).eval (cosineMap t) = Real.cos ((n : ℝ)*t) := by
  simp only [signedShiftedT, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
    cosineMap, show 2*((1+Real.cos t)/2)-1 = Real.cos t by ring,
    Polynomial.Chebyshev.T_real_cos]

/-- For [a natural-number order m](hyp:m) and [a real shift angle a](hyp:a),
the [reflected polynomial](goal) sums over all pairs of Fejér frequencies.
Each pair contributes the product of its coefficients times the sum of the
signed shifted Chebyshev polynomials at the difference and sum frequencies,
weighted respectively by the cosines of those frequencies times a. -/
def reflectedPolynomial (m : ℕ) (a : ℝ) : ℝ[X] :=
  ∑ i : Option (Fin (m-1)), ∑ j : Option (Fin (m-1)),
    (fejerCoefficient m i * fejerCoefficient m j) •
      (Real.cos (((fejerFrequency m i : ℝ)-(fejerFrequency m j : ℝ))*a) •
          signedShiftedT ((fejerFrequency m i : ℤ)-(fejerFrequency m j : ℤ)) +
       Real.cos (((fejerFrequency m i : ℝ)+(fejerFrequency m j : ℝ))*a) •
          signedShiftedT ((fejerFrequency m i : ℤ)+(fejerFrequency m j : ℤ)))

/-- [The sum of cos(u(t − a)) cos(v(t − a)) and cos(u(t + a)) cos(v(t + a))
equals cos((u − v)a) cos((u − v)t) + cos((u + v)a) cos((u + v)t)](goal)
for all real frequencies u and v, angles t, and shifts a. -/
lemma cosine_reflected_product (u v t a : ℝ) :
    Real.cos (u*(t-a))*Real.cos (v*(t-a)) +
      Real.cos (u*(t+a))*Real.cos (v*(t+a)) =
    Real.cos ((u-v)*a)*Real.cos ((u-v)*t) +
      Real.cos ((u+v)*a)*Real.cos ((u+v)*t) := by
  simp only [mul_sub, mul_add, sub_mul, add_mul, Real.cos_sub, Real.cos_add]
  ring

/-- If [the order m is positive](hyp:hm), [the reflected polynomial with shift
a, evaluated at (1 + cos t)/2, equals the reflected packet at angle t](goal). -/
lemma reflectedPolynomial_eval_cos (m : ℕ) (hm : 0 < m) (a t : ℝ) :
    (reflectedPolynomial m a).eval (cosineMap t) = reflectedPacket m a t := by
  unfold reflectedPacket anglePacket q
  simp only [Polynomial.eval_pow, Polynomial.eval_mul, fejer_cosine_expansion m hm, pow_two,
    Fintype.sum_mul_sum, ← Finset.sum_add_distrib]
  simp only [reflectedPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_smul,
    smul_eq_mul, Polynomial.eval_add, signedShiftedT_eval_cos]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  have h := cosine_reflected_product (fejerFrequency m i) (fejerFrequency m j) t a
  linear_combination -(fejerCoefficient m i * fejerCoefficient m j) * h

/-- If [the order m is positive](hyp:hm), [the reflected polynomial with shift a,
evaluated at any x in the unit interval, equals the reflected packet at angle
arccos(2x − 1)](goal). -/
lemma reflectedPolynomial_apply (m : ℕ) (hm : 0 < m) (a : ℝ) (x : unitInterval) :
    (reflectedPolynomial m a).eval (x : ℝ) =
      reflectedPacket m a (Real.arccos (2*(x : ℝ)-1)) := by
  have hx : 2*(x : ℝ)-1 ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [x.property.1], by linarith [x.property.2]⟩
  have hc : cosineMap (Real.arccos (2*(x : ℝ)-1)) = (x : ℝ) := by
    rw [cosineMap, Real.cos_arccos hx.1 hx.2]
    ring
  simpa only [hc] using reflectedPolynomial_eval_cos m hm a (Real.arccos (2*(x : ℝ)-1))

/-- [The reflected polynomial of order m has degree at most 2(m − 1)](goal),
for every real shift angle, with subtraction truncated at zero and the zero
polynomial assigned degree zero. -/
lemma reflectedPolynomial_natDegree_le (m : ℕ) (a : ℝ) :
    (reflectedPolynomial m a).natDegree ≤ 2*(m-1) := by
  unfold reflectedPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  apply (Polynomial.natDegree_smul_le _ _).trans
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · apply (Polynomial.natDegree_smul_le _ _).trans
    rw [signedShiftedT_eq]
    apply (shiftedT_natDegree_le _).trans
    have hi := fejerFrequency_le m i
    have hj := fejerFrequency_le m j
    omega
  · apply (Polynomial.natDegree_smul_le _ _).trans
    rw [signedShiftedT_eq]
    apply (shiftedT_natDegree_le _).trans
    have hi := fejerFrequency_le m i
    have hj := fejerFrequency_le m j
    omega

/-- If [the absolute value of the integer order n is at most D](hyp:hn),
[the sum of the absolute coefficients of the signed shifted Chebyshev
polynomial of order n is at most 7 to the power D](goal). -/
lemma signedShiftedT_coeffOneNorm_le (n : ℤ) (D : ℕ) (hn : n.natAbs ≤ D) :
    polynomialCoeffOneNorm (signedShiftedT n) ≤ (7 : ℝ)^D := by
  rw [signedShiftedT_eq]
  exact (shiftedT_coeffOneNorm_le _).trans (pow_le_pow_right₀ (by norm_num) hn)

/-- If [the order m is positive](hyp:hm), [the sum of the absolute coefficients
of the reflected polynomial is at most 2 times 7 to the power 2(m − 1)](goal),
uniformly over the shift angle. -/
lemma reflectedPolynomial_coeffOneNorm_le (m : ℕ) (hm : 0 < m) (a : ℝ) :
    polynomialCoeffOneNorm (reflectedPolynomial m a) ≤ 2*(7 : ℝ)^(2*(m-1)) := by
  let B := (7 : ℝ)^(2*(m-1))
  have hmode (n : ℤ) (hn : n.natAbs ≤ 2*(m-1)) :
      polynomialCoeffOneNorm (Real.cos ((n : ℝ)*a) • signedShiftedT n) ≤ B := by
    rw [coeffOneNorm_smul]
    exact (mul_le_mul (Real.abs_cos_le_one _)
      (signedShiftedT_coeffOneNorm_le n _ hn) (coeffOneNorm_nonneg _) (by norm_num)).trans_eq
        (one_mul _)
  have hterm (i j : Option (Fin (m-1))) :
      polynomialCoeffOneNorm
        (Real.cos (((fejerFrequency m i : ℝ)-(fejerFrequency m j : ℝ))*a) •
          signedShiftedT ((fejerFrequency m i : ℤ)-(fejerFrequency m j : ℤ)) +
         Real.cos (((fejerFrequency m i : ℝ)+(fejerFrequency m j : ℝ))*a) •
          signedShiftedT ((fejerFrequency m i : ℤ)+(fejerFrequency m j : ℤ))) ≤ 2*B := by
    have hi := fejerFrequency_le m i
    have hj := fejerFrequency_le m j
    have hd := hmode ((fejerFrequency m i : ℤ)-(fejerFrequency m j : ℤ)) (by omega)
    have hs := hmode ((fejerFrequency m i : ℤ)+(fejerFrequency m j : ℤ)) (by omega)
    push_cast at hd hs
    exact (coeffOneNorm_add_le _ _).trans (by linarith)
  calc
    _ ≤ ∑ i, ∑ j, polynomialCoeffOneNorm
        ((fejerCoefficient m i * fejerCoefficient m j) •
          (Real.cos (((fejerFrequency m i : ℝ)-(fejerFrequency m j : ℝ))*a) •
            signedShiftedT ((fejerFrequency m i : ℤ)-(fejerFrequency m j : ℤ)) +
           Real.cos (((fejerFrequency m i : ℝ)+(fejerFrequency m j : ℝ))*a) •
            signedShiftedT ((fejerFrequency m i : ℤ)+(fejerFrequency m j : ℤ)))) := by
      apply (coeffOneNorm_sum_le _ _).trans
      exact Finset.sum_le_sum fun i _ => coeffOneNorm_sum_le _ _
    _ ≤ ∑ i, ∑ j, (fejerCoefficient m i * fejerCoefficient m j) * (2*B) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [coeffOneNorm_smul, abs_of_nonneg
        (mul_nonneg (fejerCoefficient_nonneg m i) (fejerCoefficient_nonneg m j))]
      exact mul_le_mul_of_nonneg_left (hterm i j)
        (mul_nonneg (fejerCoefficient_nonneg m i) (fejerCoefficient_nonneg m j))
    _ = 2*B := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [fejerCoefficient_sum m hm]
      ring

/-- For [a family of real univariate polynomials, one per coordinate](hyp:p),
the [product index set](goal) consists of choices of one nonnegative exponent
per coordinate, each no larger than the degree of that coordinate's polynomial,
with the zero polynomial assigned degree zero. -/
abbrev productIndex {d : ℕ} (p : Fin d → ℝ[X]) := ∀ j, Fin ((p j).natDegree+1)

/-- For [a family of coordinate polynomials](hyp:p) and [a choice of one exponent
per coordinate within the corresponding degree bound](hyp:a), the [product
exponent vector](goal) records these chosen exponents as a multivariate
monomial's exponents. -/
def productExponent {d : ℕ} (p : Fin d → ℝ[X]) (a : productIndex p) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => (a j).val)

/-- [Distinct admissible choices of coordinate exponents give distinct product
exponent vectors](goal), for every family of coordinate polynomials. -/
lemma productExponent_injective {d : ℕ} (p : Fin d → ℝ[X]) :
    Function.Injective (productExponent p) := by
  intro a b hab
  funext j
  apply Fin.ext
  exact congrArg (fun z : Fin d →₀ ℕ => z j) hab

/-- For [a family of real univariate polynomials, one per coordinate](hyp:p),
the [product polynomial](goal) is the multivariate polynomial obtained by summing
over all coordinate exponents up to their respective degrees, with each monomial's
coefficient equal to the product of the corresponding univariate coefficients. -/
def productPolynomial {d : ℕ} (p : Fin d → ℝ[X]) : MvPolynomial (Fin d) ℝ :=
  ∑ a : productIndex p, MvPolynomial.monomial (productExponent p a)
    (∏ j, (p j).coeff (a j).val)

/-- [The coefficient of the product polynomial at any admissible exponent vector
equals the product of the coordinate polynomials' coefficients at the chosen
exponents](goal). -/
lemma productPolynomial_coeff {d : ℕ} (p : Fin d → ℝ[X]) (a : productIndex p) :
    (productPolynomial p).coeff (productExponent p a) = ∏ j, (p j).coeff (a j).val := by
  classical
  simp [productPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    (productExponent_injective p).eq_iff]

/-- If [an exponent vector has a nonzero coefficient in the product
polynomial](hyp:hs), [it is the product exponent vector of some admissible
choice of coordinate exponents](goal). -/
lemma productPolynomial_support {d : ℕ} (p : Fin d → ℝ[X]) {s : Fin d →₀ ℕ}
    (hs : s ∈ (productPolynomial p).support) : ∃ a : productIndex p, productExponent p a = s := by
  classical
  by_contra h
  have hne : ∀ a : productIndex p, productExponent p a ≠ s := by simpa using h
  have hz : (productPolynomial p).coeff s = 0 := by
    simp [productPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hne]
  exact (MvPolynomial.mem_support_iff.mp hs) hz

/-- If [an exponent vector has a nonzero coefficient in the product
polynomial](hyp:hs), [its exponent in each coordinate is at most the degree of
that coordinate's polynomial](goal), with the zero polynomial assigned degree zero. -/
lemma productPolynomial_support_degree {d : ℕ} (p : Fin d → ℝ[X]) (s : Fin d →₀ ℕ)
    (hs : s ∈ (productPolynomial p).support) (j : Fin d) : s j ≤ (p j).natDegree := by
  obtain ⟨a, rfl⟩ := productPolynomial_support p hs
  exact Nat.le_of_lt_succ (a j).isLt

/-- [A real polynomial evaluated at x equals the sum of its coefficients times
the corresponding powers of x, with exponents from zero through its degree](goal),
where the zero polynomial is assigned degree zero. -/
lemma polynomial_eval_fin (p : ℝ[X]) (x : ℝ) :
    p.eval x = ∑ k : Fin (p.natDegree+1), p.coeff k.val*x^k.val := by
  exact (Polynomial.eval_eq_sum_range x).trans
    (Fin.sum_univ_eq_sum_range (fun k => p.coeff k*x^k) _).symm

/-- [The product polynomial evaluated at a coordinate vector equals the product
of the univariate coordinate polynomials evaluated at their respective
coordinates](goal). -/
lemma productPolynomial_eval {d : ℕ} (p : Fin d → ℝ[X]) (x : Fin d → ℝ) :
    MvPolynomial.eval x (productPolynomial p) = ∏ j, (p j).eval (x j) := by
  classical
  calc
    _ = ∑ a : productIndex p, ∏ j, (p j).coeff (a j).val * (x j)^(a j).val := by
      rw [productPolynomial, MvPolynomial.eval_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [MvPolynomial.eval_monomial, Finsupp.prod_pow]
      simp only [productExponent, Finsupp.coe_equivFunOnFinite_symm,
        Finset.prod_mul_distrib]
    _ = ∏ j, ∑ k : Fin ((p j).natDegree+1), (p j).coeff k.val * (x j)^k.val :=
      (Fintype.prod_sum (fun (j : Fin d) (k : Fin ((p j).natDegree+1)) =>
        (p j).coeff k.val * (x j)^k.val)).symm
    _ = _ := by simp_rw [← polynomial_eval_fin]

/-- [The sum of the absolute nonzero coefficients of the product polynomial
is at most the product, over coordinates, of the sums of the absolute
coefficients of the univariate polynomials](goal). -/
lemma productPolynomial_coeff_sum_le {d : ℕ} (p : Fin d → ℝ[X]) :
    (∑ s ∈ (productPolynomial p).support, |(productPolynomial p).coeff s|) ≤
      ∏ j, polynomialCoeffOneNorm (p j) := by
  classical
  have hsupp : (productPolynomial p).support ⊆ Finset.univ.image (productExponent p) := by
    intro s hs
    obtain ⟨a, ha⟩ := productPolynomial_support p hs
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩
  calc
    _ ≤ ∑ s ∈ Finset.univ.image (productExponent p), |(productPolynomial p).coeff s| :=
      Finset.sum_le_sum_of_subset_of_nonneg hsupp (fun _ _ _ => abs_nonneg _)
    _ = ∑ a : productIndex p, |∏ j, (p j).coeff (a j).val| := by
      rw [Finset.sum_image (fun a _ b _ hab => productExponent_injective p hab)]
      simp only [productPolynomial_coeff]
    _ = ∏ j, ∑ k : Fin ((p j).natDegree+1), |(p j).coeff k.val| := by
      simp only [Finset.abs_prod]
      exact (Fintype.prod_sum (fun (j : Fin d) (k : Fin ((p j).natDegree+1)) =>
        |(p j).coeff k.val|)).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro j _
      exact (Fin.sum_univ_eq_sum_range (fun k => |(p j).coeff k|) _).trans
        (polynomialCoeffOneNorm_range _ (Nat.lt_succ_self _)).symm

/-- For [a dimension d](hyp:d), [a natural-number order m](hyp:m), [a positive
Gaussian bandwidth sigma](hyp:sigma), and [one real shift angle per
coordinate](hyp:a), the [flat Gaussian reproducing kernel Hilbert space
member](goal) is the Gaussian-weighted product of the reflected coordinate
polynomials, multiplied by the d-th power of the square root of m. -/
def flatMember (d m : ℕ) (sigma : ℝ) [Fact (0 < sigma)] (a : Fin d → ℝ) :
    GaussianH d sigma :=
  (Real.sqrt m)^d • GaussianPolynomialCoercivity.polynomialMember d sigma
    (productPolynomial (fun j => reflectedPolynomial m (a j)))

/-- If [the order m is positive](hyp:hm), then for any positive Gaussian bandwidth,
shift vector, and point in the unit cube, [the flat Gaussian reproducing kernel
Hilbert space member equals the tensor product of the scalar packets evaluated
at their respective coordinates](goal). -/
lemma flatMember_apply (d m : ℕ) (hm : 0 < m) (sigma : ℝ) [Fact (0 < sigma)]
    (a : Fin d → ℝ) (x : Cube d) :
    flatMember d m sigma a x =
      GaussianFlatGram.tensorFunction (fun j : Fin d => scalarPacket m sigma (a j)) d
        (fun j => j) x := by
  rw [flatMember, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
    GaussianPolynomialCoercivity.polynomialMember_apply]
  unfold LegendreBounds.WeightedPolynomial.weightedEval LegendreBounds.WeightedPolynomial.evalCube
  rw [productPolynomial_eval]
  simp_rw [reflectedPolynomial_apply m hm]
  change (Real.sqrt m)^d *
      (LegendreBounds.WeightedPolynomial.weight d sigma x * _) =
    ∏ j, Real.sqrt m * Real.exp (-(x j : ℝ)^2/(2*sigma^2)) *
      reflectedPacket m (a j) (Real.arccos (2*(x j : ℝ)-1))
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← mul_assoc]
  congr 1
  congr 1
  unfold LegendreBounds.WeightedPolynomial.weight
  rw [← Real.exp_sum]
  congr 1
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

/-- If [the order m is positive](hyp:hm), [the squared Gaussian reproducing kernel
Hilbert space norm of the flat member is at most m to the power d times the
square of (2 times 7 to the power 2(m − 1)) to the power d, times max(1, sigma)
to the power 4d(m − 1), times the d-th power of the factorial of 2(m − 1)](goal),
for every positive bandwidth sigma and every shift vector in dimension d. -/
lemma flatMember_norm_sq_le (d m : ℕ) (hm : 0 < m) (sigma : ℝ) [Fact (0 < sigma)]
    (a : Fin d → ℝ) :
    ‖flatMember d m sigma a‖^2 ≤
      (m : ℝ)^d * ((2*(7 : ℝ)^(2*(m-1)))^d)^2 *
        (max 1 sigma)^(2*d*(2*(m-1))) * ((2*(m-1)).factorial : ℝ)^d := by
  let p := fun j : Fin d => reflectedPolynomial m (a j)
  have hc : (∑ α ∈ (productPolynomial p).support, |(productPolynomial p).coeff α|) ≤
      (2*(7 : ℝ)^(2*(m-1)))^d := by
    apply (productPolynomial_coeff_sum_le p).trans
    calc
      _ ≤ ∏ _j : Fin d, 2*(7 : ℝ)^(2*(m-1)) := Finset.prod_le_prod
        (fun j _ => coeffOneNorm_nonneg _) (fun j _ => reflectedPolynomial_coeffOneNorm_le m hm _)
      _ = _ := by simp
  have hn := GaussianPolynomialCoercivity.polynomialMember_norm_sq_le_degree d sigma
    (productPolynomial p) (2*(m-1)) (fun α hα j =>
      (productPolynomial_support_degree p α hα j).trans (reflectedPolynomial_natDegree_le m _))
  have hcoef := pow_le_pow_left₀
    (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hc 2
  have hsqrt : ((Real.sqrt (m : ℝ))^d)^2 = (m : ℝ)^d := by
    rw [← pow_mul, Nat.mul_comm d 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    _ = (m : ℝ)^d * ‖GaussianPolynomialCoercivity.polynomialMember d sigma
        (productPolynomial p)‖^2 := by
      rw [flatMember, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _), mul_pow, hsqrt]
    _ ≤ _ := by
      have hn' := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (m : ℝ)^d)
      apply hn'.trans
      have hb := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ (max 1 sigma)^(2*d*(2*(m-1)))))
        (by positivity : 0 ≤ ((2*(m-1)).factorial : ℝ)^d)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (m : ℝ)^d)

/-- For each dimension d and positive Gaussian bandwidth sigma, [there is a
positive constant C such that, for every integer order m at least two and every
shift vector, the squared Gaussian reproducing kernel Hilbert space norm of the
flat member is at most exp(C m log(e + m))](goal). -/
lemma flatMember_uniform_norm_bound (d : ℕ) (sigma : ℝ) [Fact (0 < sigma)] :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 2 ≤ m → ∀ a : Fin d → ℝ,
      ‖flatMember d m sigma a‖^2 ≤
        Real.exp (C*m*Real.log (Real.exp 1+m)) := by
  let C := 1+(d : ℝ)*(5+2*Real.log 2+4*Real.log 7+4*Real.log (max 1 sigma))
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl7 : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
  have hlB : 0 ≤ Real.log (max 1 sigma) := Real.log_nonneg (le_max_left _ _)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro m hm a
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hn : ((m-1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
  let D := 2*(m-1)
  have hD : (D : ℝ) ≤ 2*m := by dsimp [D]; push_cast; linarith
  let L := Real.log (Real.exp 1+(m : ℝ))
  have hL : 1 ≤ L := GaussianPolynomialGrowth.one_le_log_input hmpos.le
  have hmL : (m : ℝ) ≤ m*L := by nlinarith
  have hlogm : Real.log (m : ℝ) ≤ L :=
    Real.log_le_log hmpos (by linarith [Real.exp_pos 1])
  have hmlog : Real.log (m : ℝ) ≤ (m : ℝ)*L := hlogm.trans (by nlinarith)
  have hlogD : Real.log ((D : ℝ)+1) ≤ 2*L := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow : (D : ℝ)+1 ≤ (Real.exp 1+(m : ℝ))^2 := by nlinarith [sq_nonneg (m : ℝ)]
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (D : ℝ)+1) hpow
    simpa [Real.log_pow, L] using h
  have hfac : Real.log (D.factorial : ℝ) ≤ 4*(m : ℝ)*L := by
    have h := (GaussianPolynomialGrowth.log_factorial_le D).trans
      (mul_le_mul_of_nonneg_left hlogD (Nat.cast_nonneg D))
    exact h.trans (by nlinarith)
  let E := (m : ℝ)^d * ((2*(7 : ℝ)^(2*(m-1)))^d)^2 *
    (max 1 sigma)^(2*d*D) * (D.factorial : ℝ)^d
  have hE : 0 < E := by dsimp [E]; positivity
  apply (flatMember_norm_sq_le d m (by omega) sigma a).trans
  change E ≤ Real.exp (C*m*L)
  apply (Real.log_le_iff_le_exp hE).mp
  dsimp only [E]
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
    (by positivity : (7 : ℝ)^(2*(m-1)) ≠ 0)]
  push_cast
  have h0 := mul_le_mul_of_nonneg_left hmlog (Nat.cast_nonneg d)
  have h1 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ m*L by nlinarith)
    (show 0 ≤ 2*(d : ℝ)*Real.log 2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left (hn.trans hmL)
    (show 0 ≤ 4*(d : ℝ)*Real.log 7 by positivity)
  have h3 := mul_le_mul_of_nonneg_left (show (D : ℝ) ≤ 2*(m : ℝ)*L by nlinarith)
    (show 0 ≤ 2*(d : ℝ)*Real.log (max 1 sigma) by positivity)
  have h4 := mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg d)
  dsimp only [C]
  nlinarith

end
end Papers.CateLrNov22.Prior.GaussianFlatPolynomial
