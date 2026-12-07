module

public import Papers.CateLrNov22.Prior.Helpers.LegendreBounds.WeightedPolynomial

/-! Finite polynomial reproducing averages on the actual uniform cube.
These identities supply cancellation and the L2 cost of local averaging;
they do not assume or prove a Sobolev extension theorem. -/

@[expose] public section

namespace Papers.CateLrNov22.Prior.CubePolynomialAverage

open MeasureTheory
open LegendreBounds.WeightedPolynomial
open scoped BigOperators

noncomputable section

/-- For [dimension d and coordinate degree bound m](hyp:d,m) and [cube points x and y](hyp:x,y),
the [evaluation kernel](goal) is the sum of products of the tensor Legendre basis functions
at x and y, over all multi-indices with coordinates at most m. -/
def evaluationKernel (d m : ℕ) (x y : Papers.CateLrNov22.Prior.Cube d) : ℝ :=
  ∑ α : Box d m, tensorLegendre d m α x * tensorLegendre d m α y

/-- [For a fixed cube point x, the evaluation kernel is continuous in its other cube
argument](goal). -/
theorem continuous_evaluationKernel (d m : ℕ) (x : Papers.CateLrNov22.Prior.Cube d) :
    Continuous (evaluationKernel d m x) := by
  unfold evaluationKernel
  exact continuous_finsetSum _ (fun α _ =>
    continuous_const.mul (continuous_tensorLegendre d m α))

/-- [Integrating the evaluation kernel based at x against any tensor Legendre basis
function under the uniform cube measure gives that basis function's value at x](goal). -/
theorem integral_evaluationKernel_mul_basis (d m : ℕ)
    (x : Papers.CateLrNov22.Prior.Cube d) (β : Box d m) :
    (∫ y, evaluationKernel d m x y * tensorLegendre d m β y
      ∂Papers.CateLrNov22.Prior.cubeMeasure d) = tensorLegendre d m β x := by
  classical
  have hi (α : Box d m) : Integrable
      (fun y => tensorLegendre d m α x *
        (tensorLegendre d m α y * tensorLegendre d m β y))
      (Papers.CateLrNov22.Prior.cubeMeasure d) :=
    continuous_cube_integrable d _
      (continuous_const.mul ((continuous_tensorLegendre d m α).mul
        (continuous_tensorLegendre d m β)))
  simp only [evaluationKernel, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum Finset.univ (fun α _ => hi α)]
  simp_rw [integral_const_mul, tensor_legendre_gram]
  simp

/-- [Integrating the evaluation kernel based at x against a finite tensor Legendre
expansion under the uniform cube measure gives the expansion's value at x](goal). -/
theorem integral_evaluationKernel_mul_expansion (d m : ℕ)
    (x : Papers.CateLrNov22.Prior.Cube d) (a : Box d m → ℝ) :
    (∫ y, evaluationKernel d m x y *
        (∑ α : Box d m, a α * tensorLegendre d m α y)
      ∂Papers.CateLrNov22.Prior.cubeMeasure d) =
      ∑ α : Box d m, a α * tensorLegendre d m α x := by
  classical
  have hi (α : Box d m) : Integrable
      (fun y => a α * (evaluationKernel d m x y * tensorLegendre d m α y))
      (Papers.CateLrNov22.Prior.cubeMeasure d) :=
    continuous_cube_integrable d _
      (continuous_const.mul ((continuous_evaluationKernel d m x).mul
        (continuous_tensorLegendre d m α)))
  have he (y : Papers.CateLrNov22.Prior.Cube d) :
      evaluationKernel d m x y * (∑ α : Box d m, a α * tensorLegendre d m α y) =
        ∑ α : Box d m, a α * (evaluationKernel d m x y * tensorLegendre d m α y) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun α _ => by ring)
  simp_rw [he]
  rw [integral_finsetSum Finset.univ (fun α _ => hi α)]
  simp_rw [integral_const_mul, integral_evaluationKernel_mul_basis]

/-- If [the polynomial has degree at most m in every coordinate](hyp:hdeg),
[integrating it against the evaluation kernel based at x under the uniform cube measure
gives its value at x](goal). -/
theorem integral_evaluationKernel_mul_polynomial (d m : ℕ)
    (x : Papers.CateLrNov22.Prior.Cube d) (P : MvPolynomial (Fin d) ℝ)
    (hdeg : ∀ i, P.degreeOf i ≤ m) :
    (∫ y, evaluationKernel d m x y * evalCube d P y
      ∂Papers.CateLrNov22.Prior.cubeMeasure d) = evalCube d P x := by
  obtain ⟨a, ha⟩ := tensor_legendre_expansion d m P hdeg
  simp_rw [ha]
  exact integral_evaluationKernel_mul_expansion d m x a

/-- [The evaluation kernel based at any cube point has integral one under the uniform
cube measure](goal). -/
theorem integral_evaluationKernel (d m : ℕ) (x : Papers.CateLrNov22.Prior.Cube d) :
    (∫ y, evaluationKernel d m x y ∂Papers.CateLrNov22.Prior.cubeMeasure d) = 1 := by
  have h := integral_evaluationKernel_mul_polynomial d m x 1 (by simp)
  simpa [evalCube] using h

/-- [The integral of the squared evaluation kernel under the uniform cube measure equals
the sum of squared tensor Legendre basis values at its base point](goal). -/
theorem integral_evaluationKernel_sq (d m : ℕ) (x : Papers.CateLrNov22.Prior.Cube d) :
    (∫ y, (evaluationKernel d m x y) ^ 2 ∂Papers.CateLrNov22.Prior.cubeMeasure d) =
      ∑ α : Box d m, (tensorLegendre d m α x) ^ 2 := by
  exact tensor_legendre_parseval d m (fun α => tensorLegendre d m α x)

/-- [The integral of the squared evaluation kernel under the uniform cube measure is at
most $(m+1)^{2d}$, for every base point in the cube](goal). -/
theorem integral_evaluationKernel_sq_le (d m : ℕ) (x : Papers.CateLrNov22.Prior.Cube d) :
    (∫ y, (evaluationKernel d m x y) ^ 2 ∂Papers.CateLrNov22.Prior.cubeMeasure d) ≤
      (((m : ℝ) + 1) ^ d) ^ 2 := by
  rw [integral_evaluationKernel_sq]
  exact tensor_legendre_square_sum_le d m x

/-- If [the power k is at most the coordinate degree bound m](hyp:hk),
[integrating the k-th power of any linear form against the evaluation kernel based at x
under the uniform cube measure gives the k-th power of that linear form at x](goal). -/
theorem integral_evaluationKernel_mul_linear_pow (d m k : ℕ) (hk : k ≤ m)
    (x : Papers.CateLrNov22.Prior.Cube d) (a : Fin d → ℝ) :
    (∫ y, evaluationKernel d m x y * (∑ i : Fin d, a i * (y i : ℝ)) ^ k
      ∂Papers.CateLrNov22.Prior.cubeMeasure d) = (∑ i : Fin d, a i * (x i : ℝ)) ^ k := by
  classical
  let P : MvPolynomial (Fin d) ℝ := ∑ i : Fin d, MvPolynomial.C (a i) * MvPolynomial.X i
  have hbase (i : Fin d) : P.degreeOf i ≤ 1 := by
    refine (MvPolynomial.degreeOf_sum_le i Finset.univ _).trans ?_
    apply Finset.sup_le
    intro j _
    refine (MvPolynomial.degreeOf_C_mul_le (MvPolynomial.X j) i (a j)).trans ?_
    simp only [MvPolynomial.degreeOf_X]
    split_ifs <;> norm_num
  have hdeg (i : Fin d) : (P ^ k).degreeOf i ≤ m :=
    (MvPolynomial.degreeOf_pow_le i P k).trans
      ((Nat.mul_le_mul_left k (hbase i)).trans (by simpa using hk))
  have h := integral_evaluationKernel_mul_polynomial d m x (P ^ k) hdeg
  simpa [evalCube, P] using h

-- keep: Preserve the proved origin cancellation API alongside its centered generalization; earlier proof bodies must remain available for reuse.
/-- If [k is positive](hyp:hk0) and [k is at most the coordinate degree bound m](hyp:hkm),
[the integral of the k-th power of any linear form against the evaluation kernel based
at the origin under the uniform cube measure is zero](goal). -/
theorem integral_evaluationKernel_origin_linear_pow (d m k : ℕ)
    (hk0 : 0 < k) (hkm : k ≤ m) (a : Fin d → ℝ) :
    (∫ y, evaluationKernel d m 0 y * (∑ i : Fin d, a i * (y i : ℝ)) ^ k
      ∂Papers.CateLrNov22.Prior.cubeMeasure d) = 0 := by
  simpa [ne_of_gt hk0] using integral_evaluationKernel_mul_linear_pow d m k hkm 0 a

end
end Papers.CateLrNov22.Prior.CubePolynomialAverage
