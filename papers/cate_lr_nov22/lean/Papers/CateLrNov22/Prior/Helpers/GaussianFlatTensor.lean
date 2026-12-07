module
public import Papers.CateLrNov22.Prior.Helpers.GaussianFlatGram
public import Papers.CateLrNov22.Prior.Helpers.Common
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Actual uniform-cube Gram integrals for coordinate products in the Gaussian
flat family. The one-dimensional row estimates are kept separate from this exact
product-measure and quadratic-form calculation.
-/

@[expose] public section

namespace Papers.CateLrNov22.Prior.GaussianFlatGram
open MeasureTheory
open scoped BigOperators
noncomputable section

/-- Given [a family of continuous functions on the unit interval](hyp:phi),
[a dimension](hyp:d), [a choice of one family index for each coordinate](hyp:k),
and [a point in the unit cube](hyp:x), the [tensor function value](goal) is the
product of the chosen functions evaluated at their respective coordinates. -/
def tensorFunction {I : Type*} (phi : I → C(unitInterval, ℝ)) (d : ℕ)
    (k : Fin d → I) (x : Cube d) : ℝ := ∏ j, phi (k j) (x j)

/-- [Every coordinate product of continuous functions on the unit interval
is continuous on the unit cube](goal). -/
@[fun_prop] lemma tensorFunction_continuous {I : Type*} (phi : I → C(unitInterval, ℝ))
    (d : ℕ) (k : Fin d → I) : Continuous (tensorFunction phi d k) := by
  unfold tensorFunction
  fun_prop

/-- [The integral of the product of two tensor functions under the uniform
cube law equals the product, over coordinates, of the corresponding
one-dimensional Gram integrals](goal). -/
lemma tensorFunction_gram {I : Type*} (phi : I → C(unitInterval, ℝ))
    (d : ℕ) (k l : Fin d → I) :
    (∫ x, tensorFunction phi d k x * tensorFunction phi d l x ∂cubeMeasure d) =
      tensorGram (fun i j => ∫ t : unitInterval, phi i t * phi j t) d k l := by
  unfold tensorFunction tensorGram cubeMeasure
  simp only [← Finset.prod_mul_distrib]
  exact integral_fintype_prod_eq_prod (fun j t => phi (k j) t * phi (l j) t)

/-- [The integral of the square of any finite real linear combination of
tensor functions under the uniform cube law equals the double sum of each
pair of coefficients times the corresponding entry of the tensor product
of the one-dimensional Gram matrix](goal). -/
lemma tensorFunction_sum_square_integral {I : Type*} [Fintype I]
    (phi : I → C(unitInterval, ℝ)) (d : ℕ) (b : (Fin d → I) → ℝ) :
    (∫ x, (∑ k, b k * tensorFunction phi d k x)^2 ∂cubeMeasure d) =
      ∑ k, ∑ l, b k *
        tensorGram (fun i j => ∫ t : unitInterval, phi i t * phi j t) d k l * b l := by
  have hi (k l : Fin d → I) : Integrable (fun x : Cube d =>
      (b k*tensorFunction phi d k x)*(b l*tensorFunction phi d l x)) (cubeMeasure d) := by
    apply Continuous.integrable_of_hasCompactSupport
    · fun_prop
    · exact HasCompactSupport.of_compactSpace _
  simp_rw [pow_two, Fintype.sum_mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro l _
      calc
        _ = (b k*b l) * ∫ x, tensorFunction phi d k x * tensorFunction phi d l x ∂cubeMeasure d := by
          rw [← integral_const_mul]
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun x => by ring
        _ = _ := by rw [tensorFunction_gram]; ring
    · intro l _
      exact hi k l
  · intro k _
    exact integrable_finsetSum _ (fun l _ => hi k l)

/-- Suppose [the lower diagonal bound minus the row tolerance is
nonnegative](hyp:hc), [the upper diagonal bound plus the row tolerance is
nonnegative](hyp:hC), [each one-dimensional squared integral lies between
the lower and upper diagonal bounds](hyp:hdiag), and [each row's sum of
absolute off-diagonal Gram integrals is at most the row tolerance](hyp:hrow).
Then [the squared integral of every linear combination of tensor functions
under the uniform cube law lies between $(c-\delta)^d$ and $(C+\delta)^d$
times the sum of squared coefficients](goal). -/
lemma tensorFunction_riesz_of_row_bounds {I : Type*} [Fintype I] [DecidableEq I]
    (phi : I → C(unitInterval, ℝ)) (c C delta : ℝ)
    (hc : 0 ≤ c-delta) (hC : 0 ≤ C+delta)
    (hdiag : ∀ i, c ≤ ∫ t : unitInterval, (phi i t)^2 ∧
      (∫ t : unitInterval, (phi i t)^2) ≤ C)
    (hrow : ∀ i, ∑ j ∈ Finset.univ.erase i,
      |∫ t : unitInterval, phi i t * phi j t| ≤ delta)
    (d : ℕ) (b : (Fin d → I) → ℝ) :
    (c-delta)^d*(∑ k, b k^2) ≤
      (∫ x, (∑ k, b k*tensorFunction phi d k x)^2 ∂cubeMeasure d) ∧
    (∫ x, (∑ k, b k*tensorFunction phi d k x)^2 ∂cubeMeasure d) ≤
      (C+delta)^d*(∑ k, b k^2) := by
  rw [tensorFunction_sum_square_integral]
  apply tensorGram_riesz_of_row_bounds _ _ c C delta hc hC _ hrow d b
  · intro i j
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t => mul_comm _ _
  · simpa only [pow_two] using hdiag

/-- If [all functions in the scalar family are nonnegative](hyp:hpos),
[their sum at every point of the unit interval is at most $B$](hyp:hsum), and
[each tensor coefficient has absolute value at most one](hyp:homega), then
[the corresponding sum of tensor functions has absolute value at most $B^d$
at every point of the unit cube](goal). -/
lemma tensorFunction_signed_sum_bound {I : Type*} [Fintype I]
    (phi : I → C(unitInterval, ℝ)) (B : ℝ)
    (hpos : ∀ i t, 0 ≤ phi i t) (hsum : ∀ t, ∑ i, phi i t ≤ B)
    (d : ℕ) (omega : (Fin d → I) → ℝ) (homega : ∀ k, |omega k| ≤ 1)
    (x : Cube d) : |∑ k, omega k*tensorFunction phi d k x| ≤ B^d := by
  have ht (k : Fin d → I) : 0 ≤ tensorFunction phi d k x :=
    Finset.prod_nonneg fun j _ => hpos _ _
  calc
    |∑ k, omega k*tensorFunction phi d k x| ≤ ∑ k, |omega k*tensorFunction phi d k x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, tensorFunction phi d k x := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul, abs_of_nonneg (ht k)]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (homega k) (ht k)
    _ = ∏ j : Fin d, ∑ i, phi i (x j) := by
      simpa only [tensorFunction] using
        (Fintype.prod_sum (fun (j : Fin d) (i : I) => phi i (x j))).symm
    _ ≤ ∏ _j : Fin d, B := Finset.prod_le_prod
      (fun j _ => Finset.sum_nonneg fun i _ => hpos _ _) (fun j _ => hsum _)
    _ = B^d := by simp

end
end Papers.CateLrNov22.Prior.GaussianFlatGram
