module

public import Papers.CateLrNov22.Prior.Helpers.CubePolynomialAverage
public import Mathlib.Algebra.MvPolynomial.CommRing

/-! Cancellation of affine moments about the actual evaluation point. -/

@[expose] public section

namespace Papers.CateLrNov22.Prior.CubePolynomialAverage

open MeasureTheory
open LegendreBounds.WeightedPolynomial
open scoped BigOperators

noncomputable section

/-- If [the moment order k is positive](hyp:hk0) and [at most the polynomial
degree m](hyp:hkm), then [the integral of the degree-m polynomial evaluation
kernel times the k-th power of any linear combination of coordinate differences
from its center is zero under the uniform cube law](goal). -/
theorem integral_evaluationKernel_centered_linear_pow (d m k : ℕ)
    (hk0 : 0 < k) (hkm : k ≤ m) (a : Fin d → ℝ) (x : Papers.CateLrNov22.Prior.Cube d) :
    (∫ y, evaluationKernel d m x y *
      (∑ i : Fin d, a i * ((y i : ℝ) - (x i : ℝ))) ^ k
      ∂Papers.CateLrNov22.Prior.cubeMeasure d) = 0 := by
  classical
  let P : MvPolynomial (Fin d) ℝ :=
    ∑ i : Fin d, MvPolynomial.C (a i) * (MvPolynomial.X i - MvPolynomial.C (x i : ℝ))
  have hbase (i : Fin d) : P.degreeOf i ≤ 1 := by
    refine (MvPolynomial.degreeOf_sum_le i Finset.univ _).trans ?_
    apply Finset.sup_le
    intro j _
    refine (MvPolynomial.degreeOf_C_mul_le _ i (a j)).trans ?_
    refine (MvPolynomial.degreeOf_sub_le i _ _).trans ?_
    simp only [MvPolynomial.degreeOf_X, MvPolynomial.degreeOf_C]
    split_ifs <;> norm_num
  have hdeg (i : Fin d) : (P ^ k).degreeOf i ≤ m :=
    (MvPolynomial.degreeOf_pow_le i P k).trans
      ((Nat.mul_le_mul_left k (hbase i)).trans (by simpa using hkm))
  have h := integral_evaluationKernel_mul_polynomial d m x (P ^ k) hdeg
  simpa [evalCube, P, ne_of_gt hk0] using h

end
end Papers.CateLrNov22.Prior.CubePolynomialAverage
