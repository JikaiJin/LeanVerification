module
public import Papers.CateLrNov22.Prior.Helpers.LegendreBounds.PolynomialCoefficientNorm
public import Papers.CateLrNov22.Prior.Helpers.GaussianFiniteFeatures
public import Papers.CateLrNov22.Prior.Helpers.GaussianPolynomialGrowth
public import Mathlib.Tactic
@[expose] public section
namespace Papers.CateLrNov22.Prior
open MeasureTheory StatLean.NonparametricStatistics
open scoped BigOperators
noncomputable section
namespace GaussianPolynomialCoercivity
open LegendreBounds
/-- [At every point of the d-dimensional unit cube, the Gaussian feature weight
with bandwidth σ equals the weight used to evaluate weighted polynomials](goal). -/
lemma gaussianWeight_eq_weight (d : ℕ) (sigma : ℝ) (x : Cube d) :
    gaussianWeight d sigma x = WeightedPolynomial.weight d sigma x := by
  unfold gaussianWeight WeightedPolynomial.weight
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl
/-- For [positive Gaussian bandwidth σ](hyp:hsigma), [every polynomial P in d
variables has a Gaussian reproducing kernel Hilbert space representative whose
values equal its Gaussian-weighted evaluations and whose squared Hilbert norm is
at most the sum, over nonzero monomials, of the squared coefficient times σ raised
to twice the total degree times the product of the coordinate factorials](goal). -/
lemma exists_polynomial_realization (d : ℕ) (sigma : ℝ) (hsigma : 0 < sigma)
    (P : MvPolynomial (Fin d) ℝ) :
    ∃ F : GaussianH d sigma,
      (∀ x, F x = WeightedPolynomial.weightedEval d sigma P x) ∧
      ‖F‖^2 ≤ ∑ alpha ∈ P.support, (P.coeff alpha)^2 * sigma^(2*∑ j, alpha j) *
        ((∏ j, (alpha j).factorial : ℕ) : ℝ) := by
  classical
  let e : P.support → (Fin d → ℕ) := fun a j => a.1 j
  have he : Function.Injective e := by
    intro a b hab
    apply Subtype.ext
    exact Finsupp.ext (fun j => congrFun hab j)
  obtain ⟨A, hA, hnorm⟩ := gaussian_finite_feature_realization d sigma e he
  let v : P.support → ℝ := fun a => P.coeff a.1 * sigma^(∑ j, a.1 j) *
    Real.sqrt (∏ j, ((a.1 j).factorial : ℝ))
  have hterm (a : P.support) (x : Cube d) :
      v a * gaussianFeature d sigma (e a) x =
        gaussianWeight d sigma x * (P.coeff a.1 * ∏ j, (x j : ℝ)^(a.1 j)) := by
    have hroot : Real.sqrt (∏ j, ((a.1 j).factorial : ℝ)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    dsimp [v, e, gaussianFeature]
    field_simp [hsigma.ne', hroot]
    <;> ring
  have hvsq (a : P.support) : (v a)^2 =
      (P.coeff a.1)^2 * sigma^(2*∑ j, a.1 j) *
        ((∏ j, (a.1 j).factorial : ℕ) : ℝ) := by
    dsimp [v]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul,
      Nat.mul_comm (∑ j, a.1 j) 2]
    simp only [Nat.cast_prod]
  refine ⟨A v, ?_, ?_⟩
  · intro x
    rw [show (A v) x = ∑ a, v a * gaussianFeature d sigma (e a) x from hA v x]
    simp_rw [hterm]
    rw [← Finset.mul_sum, gaussianWeight_eq_weight]
    unfold WeightedPolynomial.weightedEval WeightedPolynomial.evalCube
    congr 1
    rw [Finset.sum_coe_sort P.support (fun a : Fin d →₀ ℕ =>
      P.coeff a * ∏ j, (x j : ℝ)^(a j))]
    exact (MvPolynomial.eval_eq' (fun j => (x j : ℝ)) P).symm
  · calc
      ‖A v‖^2 ≤ ∑ a, (v a)^2 := hnorm v
      _ = _ := by
        simp_rw [hvsq]
        exact Finset.sum_coe_sort P.support (fun a : Fin d →₀ ℕ =>
          (P.coeff a)^2 * sigma^(2*∑ j, a j) *
            ((∏ j, (a j).factorial : ℕ) : ℝ))

variable (d : ℕ) (σ : ℝ) [hσ : Fact (0 < σ)]
open GaussianPolynomialGrowth LegendreBounds.PolynomialCoefficientNorm
/-- For [dimension d](hyp:d), [positive Gaussian bandwidth σ](hyp:σ), and
[a polynomial P in d variables](hyp:P), [the canonical Gaussian Hilbert space
representative of P](goal) is chosen to have the Gaussian-weighted polynomial's
values and the factorial-weighted coefficient bound on its squared Hilbert norm. -/
def polynomialMember (P : MvPolynomial (Fin d) ℝ) : GaussianH d σ :=
  Classical.choose (exists_polynomial_realization d σ hσ.out P)
/-- [At each point x of the unit cube, the canonical Gaussian Hilbert space
representative of P equals the Gaussian weight times the evaluation of P at x](goal). -/
lemma polynomialMember_apply (P : MvPolynomial (Fin d) ℝ) (x : Cube d) :
    polynomialMember d σ P x = WeightedPolynomial.weightedEval d σ P x :=
  (Classical.choose_spec (exists_polynomial_realization d σ hσ.out P)).1 x
/-- [The squared Gaussian Hilbert norm of the canonical representative of P is
at most the sum, over its nonzero monomials, of the squared coefficient times σ
raised to twice the total degree times the product of the coordinate factorials](goal). -/
lemma polynomialMember_norm_sq_le (P : MvPolynomial (Fin d) ℝ) :
    ‖polynomialMember d σ P‖^2 ≤
      ∑ alpha ∈ P.support, (P.coeff alpha)^2 * σ^(2*∑ j, alpha j) *
        ((∏ j, (alpha j).factorial : ℕ) : ℝ) :=
  (Classical.choose_spec (exists_polynomial_realization d σ hσ.out P)).2
omit hσ in
/-- If [every coordinate of the exponent vector α is at most D](hyp:hα),
[the sum of its coordinates is at most d times D](goal). -/
theorem totalExponent_le (D : ℕ) (α : Fin d →₀ ℕ) (hα : ∀ j, α j ≤ D) :
    (∑ j, α j) ≤ d * D := by
  calc
    (∑ j, α j) ≤ ∑ _j : Fin d, D := Finset.sum_le_sum (fun j _ => hα j)
    _ = d * D := by simp

omit hσ in
/-- If [every coordinate of the exponent vector α is at most D](hyp:hα),
[the product of the coordinate factorials is at most the factorial of D raised to d](goal). -/
theorem multiFactorial_le (D : ℕ) (α : Fin d →₀ ℕ) (hα : ∀ j, α j ≤ D) :
    (∏ j, (α j).factorial) ≤ D.factorial ^ d := by
  calc
    (∏ j, (α j).factorial) ≤ ∏ _j : Fin d, D.factorial :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun j _ => Nat.factorial_le (hα j))
    _ = D.factorial ^ d := by simp

/-- If the bandwidth σ is strictly positive and [every coordinate of α is
at most D](hyp:hα), [σ raised to twice the total exponent times the product of the
coordinate factorials is at most max(1,σ) raised to 2dD times the factorial of D
raised to d](goal). -/
theorem coefficientWeight_le (D : ℕ) (α : Fin d →₀ ℕ) (hα : ∀ j, α j ≤ D) :
    σ ^ (2 * ∑ j, α j) * ((∏ j, (α j).factorial : ℕ) : ℝ) ≤
      max 1 σ ^ (2 * d * D) * (D.factorial : ℝ) ^ d := by
  have htotal := totalExponent_le d D α hα
  have hfac : ((∏ j, (α j).factorial : ℕ) : ℝ) ≤ (D.factorial : ℝ) ^ d := by
    exact_mod_cast multiFactorial_le d D α hα
  have hpow : σ ^ (2 * ∑ j, α j) ≤ max 1 σ ^ (2 * d * D) := by
    calc
      _ ≤ max 1 σ ^ (2 * ∑ j, α j) := pow_le_pow_left₀ hσ.out.le (le_max_right _ _) _
      _ ≤ _ := pow_le_pow_right₀ (le_max_left _ _) (by
        simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 htotal)
  exact mul_le_mul hpow hfac (by positivity) (by positivity)

/-- If the bandwidth σ is strictly positive and [every exponent vector in
P's support has all coordinates at most D](hyp:hdeg), [the squared Gaussian Hilbert
space norm of the member associated with P is at most the squared sum of absolute
coefficients times max(1,σ) raised to 2dD and the factorial of D raised to d](goal). -/
theorem polynomialMember_norm_sq_le_degree (P : MvPolynomial (Fin d) ℝ) (D : ℕ)
    (hdeg : ∀ α ∈ P.support, ∀ j, α j ≤ D) :
    ‖polynomialMember d σ P‖ ^ 2 ≤
      (∑ α ∈ P.support, |P.coeff α|) ^ 2 *
        max 1 σ ^ (2 * d * D) * (D.factorial : ℝ) ^ d := by
  classical
  let W : ℝ := max 1 σ ^ (2 * d * D) * (D.factorial : ℝ) ^ d
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hsquares : (∑ α ∈ P.support, P.coeff α ^ 2) ≤
      (∑ α ∈ P.support, |P.coeff α|) ^ 2 := by
    simpa only [sq_abs] using
      (Finset.sum_sq_le_sq_sum_of_nonneg (s := P.support) (fun α _ => abs_nonneg (P.coeff α)))
  calc
    ‖polynomialMember d σ P‖ ^ 2 ≤
        ∑ α ∈ P.support, P.coeff α ^ 2 * σ ^ (2 * ∑ j, α j) *
          ((∏ j, (α j).factorial : ℕ) : ℝ) := polynomialMember_norm_sq_le d σ P
    _ ≤ ∑ α ∈ P.support, P.coeff α ^ 2 * W := by
      apply Finset.sum_le_sum
      intro α hα
      have h := mul_le_mul_of_nonneg_left (coefficientWeight_le d σ D α (hdeg α hα))
        (sq_nonneg (P.coeff α))
      simpa only [W, mul_assoc] using h
    _ = (∑ α ∈ P.support, P.coeff α ^ 2) * W := (Finset.sum_mul ..).symm
    _ ≤ (∑ α ∈ P.support, |P.coeff α|) ^ 2 * W :=
      mul_le_mul_of_nonneg_right hsquares hW
    _ = _ := by dsimp [W]; ring

/-- If the bandwidth σ is strictly positive and [the degree of P in each
variable is at most D](hyp:hdeg), [the squared Gaussian Hilbert space norm of the
member associated with P is at most the squared sum of absolute coefficients times
max(1,σ) raised to 2dD and the factorial of D raised to d](goal). -/
theorem polynomialMember_norm_sq_le_degreeOf (P : MvPolynomial (Fin d) ℝ) (D : ℕ)
    (hdeg : ∀ j, P.degreeOf j ≤ D) :
    ‖polynomialMember d σ P‖ ^ 2 ≤
      (∑ α ∈ P.support, |P.coeff α|) ^ 2 *
        max 1 σ ^ (2 * d * D) * (D.factorial : ℝ) ^ d := by
  apply polynomialMember_norm_sq_le_degree d σ P D
  intro α hα j
  exact MvPolynomial.degreeOf_le_iff.mp (hdeg j) α hα

/-- [The squared population L² norm of the canonical Gaussian Hilbert space
representative of P equals the squared L² norm of its Gaussian-weighted polynomial,
both under the uniform distribution on the unit cube](goal). -/
lemma population_polynomialMember (P : MvPolynomial (Fin d) ℝ) :
    ‖kernelL2 (cubeMeasure d) (polynomialMember d σ P)‖^2 =
      ‖WeightedPolynomial.weightedPolyL2 d σ P‖^2 := by
  rw [gaussian_population_norm_sq d σ hσ.out]
  change (∫ x : Cube d, (polynomialMember d σ P x)^2 ∂cubeMeasure d) = _
  simp_rw [polynomialMember_apply]
  exact (WeightedPolynomial.norm_toLp_sq_eq_integral_sq d _
    (WeightedPolynomial.continuous_cube_memLp d _
      (WeightedPolynomial.continuous_weightedEval d σ P) 2)).symm
/-- [The squared L² norm of P under the uniform distribution on the unit cube
is at most exp(d/σ²) times the squared population L² norm of its canonical
Gaussian Hilbert space representative](goal). -/
lemma polynomial_l2_sq_le_embedding (P : MvPolynomial (Fin d) ℝ) :
    ‖WeightedPolynomial.polyL2 d P‖^2 ≤
      Real.exp ((d : ℝ)/σ^2) * ‖kernelL2 (cubeMeasure d) (polynomialMember d σ P)‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (WeightedPolynomial.polynomial_l2_le_weighted d σ hσ.out P) 2
  have he : Real.exp ((d : ℝ)/(2*σ^2))^2 = Real.exp ((d : ℝ)/σ^2) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [mul_pow, he, ← population_polynomialMember d σ P] at h
  exact h
/-- If [the degree of P in every coordinate is at most m](hyp:hdeg), then
[the squared Gaussian Hilbert norm of its canonical representative is at most the
polynomial comparison factor for d, σ, and m times that representative's squared
population L² norm under the uniform distribution on the unit cube](goal). -/
theorem polynomialMember_norm_sq_le_factor (m : ℕ) (P : MvPolynomial (Fin d) ℝ)
    (hdeg : ∀ j, P.degreeOf j ≤ m) :
    ‖polynomialMember d σ P‖ ^ 2 ≤
      polynomialFactor d σ m * ‖kernelL2 (cubeMeasure d) (polynomialMember d σ P)‖ ^ 2 := by
  let K : ℝ := ((m : ℝ) + 1) ^ (2 * d) * (64 : ℝ) ^ (d * m)
  let W : ℝ := (max 1 σ) ^ (2 * d * m) * (m.factorial : ℝ) ^ d
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  calc
    _ ≤ (∑ a ∈ P.support, |P.coeff a|) ^ 2 * W := by
      simpa only [W, mul_assoc] using polynomialMember_norm_sq_le_degreeOf d σ P m hdeg
    _ ≤ (K * ‖WeightedPolynomial.polyL2 d P‖ ^ 2) * W :=
      mul_le_mul_of_nonneg_right (coefficient_support_sum_sq_le d m P hdeg) hW
    _ ≤ (K * (Real.exp ((d : ℝ) / σ ^ 2) *
        ‖kernelL2 (cubeMeasure d) (polynomialMember d σ P)‖ ^ 2)) * W :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (polynomial_l2_sq_le_embedding d σ P) hK) hW
    _ = _ := by dsimp [K, W, polynomialFactor]; ring


end GaussianPolynomialCoercivity
end
end Papers.CateLrNov22.Prior
