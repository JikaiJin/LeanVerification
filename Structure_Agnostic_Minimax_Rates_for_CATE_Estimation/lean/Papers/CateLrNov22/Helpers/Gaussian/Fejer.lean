module
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Causalean.Mathlib.Analysis.Approximation.Chebyshev.Jackson.Coefficients
public import Papers.CateLrNov22.Prior.Helpers.LocalizedPolynomialNorms
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Gaussian.Definitions

/-! Current paper statements over the preserved Prior development. -/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open scoped ENNReal BigOperators Topology
noncomputable section

/-- For [a natural order m](hyp:m) and [real coefficients beta indexed from zero through
2m minus two](hyp:beta), the [cosine polynomial](goal) is the sum of beta at each index
times the corresponding first-kind Chebyshev polynomial evaluated at twice the variable
minus one; the sum is empty when m is zero. -/
def cosinePolynomial (m : ℕ) (beta : Fin (2*m-1) → ℝ) : Polynomial ℝ :=
  ∑ j, beta j • ((Polynomial.Chebyshev.T ℝ (j : ℕ)).comp (2*Polynomial.X-1))

/-- For [a real polynomial Q](hyp:Q), its [absolute coefficient sum](goal) is the sum
of the absolute values of its nonzero monomial coefficients. -/
def coefficientSum (Q : Polynomial ℝ) : ℝ := ∑ i ∈ Q.support, |Q.coeff i|

open Causalean.Mathlib.Analysis.JacksonApproximation
open Causalean.Mathlib.Analysis.Approximation.Chebyshev.Jackson
open Prior.LocalizedPolynomial Prior.LocalizedPolynomialNorms

-- @node: fejerKernel_eq_anglePacket
/-- For [an order m at least two](hyp:hm), [the Fejér kernel at any real angle equals
the endpoint packet polynomial evaluated at one half of one plus the cosine of that angle](goal). -/
lemma fejerKernel_eq_anglePacket (m : ℕ) (hm : 2 ≤ m) (t : ℝ) :
    fejerKernel m hm t = anglePacket m t := by
  rw [anglePacket_eq_jraw m (by omega)]
  by_cases ht : Real.sin (t/2) = 0
  · simp [fejerKernel, ht, jraw_eq_of_sin_eq_zero m ht,
      ne_of_gt (show (0 : ℝ) < m by exact_mod_cast (show 0 < m by omega))]
  · rw [jraw_eq_of_sin_ne_zero m ht]
    simp only [fejerKernel, ht, if_false, div_pow, mul_pow, div_div, mul_comm]

-- @node: fejerCosineCoefficient
/-- For [a natural order m](hyp:m) and [a natural frequency j](hyp:j), the [Fejér cosine
coefficient](goal) is the convolution of the triangular Fourier coefficients at j,
divided by m to the fourth power, with a multiplier of one at frequency zero and two
at positive frequencies; division by zero is taken as zero. -/
def fejerCosineCoefficient (m j : ℕ) : ℝ :=
  (if j = 0 then 1 else 2) * Causalean.Mathlib.Analysis.Approximation.Chebyshev.Jackson.convolution m j / (m : ℝ)^4

-- @node: fejerCosineCoefficient_nonneg
/-- [Every Fejér cosine coefficient is nonnegative, for every natural order and frequency](goal). -/
lemma fejerCosineCoefficient_nonneg (m j : ℕ) : 0 ≤ fejerCosineCoefficient m j := by
  have h : 0 ≤ Causalean.Mathlib.Analysis.Approximation.Chebyshev.Jackson.convolution m j := by
    unfold Causalean.Mathlib.Analysis.Approximation.Chebyshev.Jackson.convolution triangle
    positivity
  unfold fejerCosineCoefficient
  positivity

-- @node: fejerKernel_cosineExpansion
/-- For [an order m at least two](hyp:hm), [the Fejér kernel at every real angle t
equals the sum, over frequencies zero through 2m minus two, of its cosine coefficient
times the cosine of that frequency times t](goal). -/
lemma fejerKernel_cosineExpansion (m : ℕ) (hm : 2 ≤ m) (t : ℝ) :
    fejerKernel m hm t = ∑ j : Fin (2*m-1),
      fejerCosineCoefficient m j * Real.cos ((j : ℕ)*t) := by
  rw [fejerKernel_eq_anglePacket, anglePacket_eq_jraw m (by omega),
    raw_kernel_fourier m (by omega)]
  have heven : Function.Even (fun j : ℤ => Causalean.Mathlib.Analysis.Approximation.Chebyshev.Jackson.convolution m j * Real.cos ((j : ℝ)*t)) := by
    intro j
    simp [convolution_even, neg_mul, Real.cos_neg]
  rw [Finset.sum_Icc_of_even_eq_range heven]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
    fejerCosineCoefficient m j * Real.cos ((j : ℝ)*t))]
  rw [show 2*m-1 = (2*m-2)+1 by omega]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Int.cast_natCast, Int.cast_zero, zero_mul, Real.cos_zero, mul_one,
    fejerCosineCoefficient, Nat.cast_zero, ite_true, one_mul, two_smul]
  simp only [Nat.add_one_ne_zero, ite_false]
  simp_rw [div_mul_eq_mul_div, mul_assoc]
  rw [← Finset.sum_div, ← Finset.mul_sum]
  ring

-- PRIOR: Papers.CateLrNov22.Prior.gaussianAngularPacket_sine
-- @node: lem:fejer-kernel
/-- For [an order m at least two](hyp:hm), [the Fejér kernel is even and 2π-periodic,
and admits a cosine expansion through frequency 2m minus two with nonnegative
coefficients summing to one; it takes values between zero and one, is at most
$(\pi/(m|t|))^4$ when $0<|t|\leq\pi$, and is at least $(2/\pi)^4$ when $|t|\leq1/m$.
Every shifted Chebyshev polynomial of degree j has absolute coefficient sum at most
$7^j$, and the polynomial formed from the expansion has degree at most 2m minus two,
absolute coefficient sum at most $7^{2m-2}$, and evaluates to the kernel at t when
its argument is $(1+\cos t)/2$](goal). -/
lemma Results.fejerKernel (m : ℕ) (hm : 2 ≤ m) :
    Function.Even (fejerKernel m hm) ∧ Function.Periodic (fejerKernel m hm) (2*Real.pi) ∧
    ∃ beta : Fin (2*m-1) → ℝ, (∀ j, 0 ≤ beta j) ∧ (∑ j, beta j) = 1 ∧
      (∀ t : ℝ, fejerKernel m hm t = ∑ j, beta j*Real.cos ((j : ℕ)*t)) ∧
      (∀ t : ℝ, 0 ≤ fejerKernel m hm t ∧ fejerKernel m hm t ≤ 1) ∧
      (∀ t : ℝ, 0 < |t| → |t| ≤ Real.pi → fejerKernel m hm t ≤ (Real.pi/(m*|t|))^4) ∧
      (∀ t : ℝ, |t| ≤ 1/(m : ℝ) → (2/Real.pi)^4 ≤ fejerKernel m hm t) ∧
      (∀ j : ℕ, coefficientSum ((Polynomial.Chebyshev.T ℝ j).comp (2*Polynomial.X-1)) ≤ 7^j) ∧
      (cosinePolynomial m beta).natDegree ≤ 2*m-2 ∧
      coefficientSum (cosinePolynomial m beta) ≤ 7^(2*m-2) ∧
      ∀ t : ℝ, (cosinePolynomial m beta).eval ((1+Real.cos t)/2) = fejerKernel m hm t := by
  classical
  have hbridge := fejerKernel_eq_anglePacket m hm
  have heven : Function.Even (Papers.CateLrNov22.fejerKernel m hm) := by
    intro t
    simp only [hbridge, anglePacket, cosineMap, Real.cos_neg]
  have habs (t : ℝ) : Papers.CateLrNov22.fejerKernel m hm t = Papers.CateLrNov22.fejerKernel m hm |t| := by
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht, heven]
  have hsum : (∑ j : Fin (2*m-1), fejerCosineCoefficient m j) = 1 := by
    have h := fejerKernel_cosineExpansion m hm 0
    simpa [hbridge, anglePacket_zero m hm] using h.symm
  refine ⟨heven, ?_, (fun j => fejerCosineCoefficient m j), ?_, hsum,
    fejerKernel_cosineExpansion m hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    simp only [hbridge, anglePacket, cosineMap, Real.cos_add_two_pi]
  · intro j
    exact fejerCosineCoefficient_nonneg m j
  · intro t
    rw [hbridge]
    exact ⟨anglePacket_nonneg m t, anglePacket_le_one m hm t⟩
  · intro t ht htpi
    rw [habs, hbridge, div_pow]
    exact anglePacket_decay m hm ht htpi
  · intro t ht
    rw [habs, hbridge]
    exact anglePacket_lower_window m hm ⟨abs_nonneg t, ht⟩
  · intro j
    simpa [coefficientSum, shiftedT,
      Causalean.Mathlib.Analysis.Approximation.Chebyshev.polynomialCoeffOneNorm,
      polyCoeffL1, Polynomial.C_ofNat] using shiftedT_coeffOneNorm_le j
  · unfold cosinePolynomial
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    apply (Polynomial.natDegree_smul_le _ _).trans
    exact (shiftedT_natDegree_le j).trans (by omega)
  · change polyCoeffL1 _ ≤ _
    calc
      _ ≤ ∑ j : Fin (2*m-1), polyCoeffL1
          (fejerCosineCoefficient m j • (shiftedT j)) := coeffOneNorm_sum_le _ _
      _ = ∑ j : Fin (2*m-1), fejerCosineCoefficient m j * polyCoeffL1 (shiftedT j) := by
        apply Finset.sum_congr rfl
        intro j _
        simpa only [Causalean.Mathlib.Analysis.Approximation.Chebyshev.polynomialCoeffOneNorm,
          abs_of_nonneg (fejerCosineCoefficient_nonneg m j)] using
          coeffOneNorm_smul (fejerCosineCoefficient m j) (shiftedT j)
      _ ≤ ∑ j : Fin (2*m-1), fejerCosineCoefficient m j * (7 : ℝ)^(2*m-2) := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (fejerCosineCoefficient_nonneg m j)
        exact (shiftedT_coeffOneNorm_le j).trans
          (pow_le_pow_right₀ (by norm_num) (by omega))
      _ = (7 : ℝ)^(2*m-2) := by
        rw [← Finset.sum_mul]
        rw [hsum, one_mul]
  · intro t
    rw [fejerKernel_cosineExpansion m hm]
    simp only [cosinePolynomial, Polynomial.eval_finsetSum, Polynomial.eval_smul,
      smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [show ((Polynomial.Chebyshev.T ℝ (j : ℕ)).comp (2*Polynomial.X-1)) =
      shiftedT j by rfl, shiftedT_eval_cos]


end
end Papers.CateLrNov22
