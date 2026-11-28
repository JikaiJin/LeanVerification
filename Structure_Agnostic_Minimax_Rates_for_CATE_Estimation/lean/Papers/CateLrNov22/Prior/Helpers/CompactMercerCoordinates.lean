module
public import StatLean.NonparametricStatistics.RKHS.Mercer.SquareRoot
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Mercer coordinates for a continuous real RKHS under any full-support probability
measure on the compact cube. The normalized eigenfunctions are actual RKHS members.
The basis construction follows the Mercer square-root theorem; no completeness in
all of population L2 is asserted. -/

@[expose] public section

namespace Papers.CateLrNov22.Prior.CompactMercerCoordinates
open MeasureTheory StatLean.NonparametricStatistics
open scoped ENNReal BigOperators InnerProductSpace
noncomputable section
variable {X H : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
  (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
  (hK : Continuous fun p : X × X => scalarKernel H p.1 p.2)
  (κ : ℝ) (hκ : 0 ≤ κ) (hdiag : ∀ x, Real.sqrt (scalarKernel H x x) ≤ κ)

/-- If [the reproducing kernel is continuous](hyp:hK), the [linear map from the RKHS to continuous functions](goal) sends each member to its pointwise evaluation function. -/
def continuousMap : H →ₗ[ℝ] C(X, ℝ) where
  toFun f := ⟨fun x => f x, continuous_coe_of_continuous_scalarKernel hK f⟩
  map_add' f g := by ext x; exact congrFun (RKHS.coe_add f g) x
  map_smul' c f := by ext x; exact congrFun (RKHS.coe_smul f c) x

include hκ hdiag in
/-- If the reproducing kernel is continuous, κ is nonnegative, and the square root of every diagonal kernel value is at most κ, then [the supremum norm of any RKHS member f is at most κ times its RKHS norm](goal). -/
lemma continuousMap_bound (f : H) : ‖continuousMap hK f‖ ≤ κ * ‖f‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg hκ (norm_nonneg f))).mpr
  intro x
  change ‖f x‖ ≤ _
  apply (norm_apply_le f x).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg f)
  have he : ‖kernelFun H x‖ = Real.sqrt (scalarKernel H x x) := by
    rw [scalarKernel_eq_inner, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [he]
  exact hdiag x

/-- For [a population measure μ](hyp:μ), [a continuous reproducing kernel](hyp:hK), and [a bound κ](hyp:κ) that is [nonnegative](hyp:hκ) and [bounds the square root of every diagonal kernel value](hyp:hdiag), the [continuous linear embedding into population L²](goal) sends each RKHS member to its almost-everywhere equivalence class. -/
def embedding : H →L[ℝ] Lp ℝ 2 μ :=
  (ContinuousMap.toLp (E := ℝ) 2 μ ℝ).comp
    ((continuousMap hK).mkContinuous κ (continuousMap_bound hK κ hκ hdiag))

/-- If the reproducing kernel is continuous, κ is nonnegative, and the square root of every diagonal kernel value is at most κ, then [the population L² embedding of f agrees with its pointwise evaluations almost everywhere under μ](goal). -/
lemma embedding_ae (f : H) : embedding μ hK κ hκ hdiag f =ᵐ[μ] (fun x => f x) :=
  ContinuousMap.coeFn_toLp (E := ℝ) (p := 2) (𝕜 := ℝ) μ (continuousMap hK f)

variable (E : MercerEigensystem μ (scalarKernel H) hK)

/-- For [a population measure μ](hyp:μ), [a continuous reproducing kernel](hyp:hK), and [a Mercer eigensystem E](hyp:E), the [orthonormal Hilbert basis of the RKHS](goal) consists of the Mercer eigenfunctions multiplied by the square roots of their eigenvalues. -/
def basis : HilbertBasis E.ι ℝ H :=
  HilbertBasis.mk (Classical.choose_spec
    (exists_orthonormalBasis_sqrt_eigfun (H := H) E rfl)).2.1
    (by rw [(Classical.choose_spec
      (exists_orthonormalBasis_sqrt_eigfun (H := H) E rfl)).2.2])

/-- If the reproducing kernel is continuous, then [the value of the ith RKHS basis member at x equals the ith Mercer eigenfunction at x multiplied by the square root of its eigenvalue](goal). -/
lemma basis_apply (i : E.ι) (x : X) :
    basis μ hK E i x = Real.sqrt (E.eigval i) * E.eigfun i x := by
  simp only [basis, HilbertBasis.coe_mk]
  exact congrFun ((Classical.choose_spec
    (exists_orthonormalBasis_sqrt_eigfun (H := H) E rfl)).1 i) x

/-- For [a population measure μ](hyp:μ), [a continuous reproducing kernel](hyp:hK), [a Mercer eigensystem E](hyp:E), and [an eigenfunction index i](hyp:i), the [ith eigenfunction as an RKHS member](goal) is the ith orthonormal basis member divided by the square root of its eigenvalue. -/
def eigenfunction (i : E.ι) : H := (Real.sqrt (E.eigval i))⁻¹ • basis μ hK E i

/-- If the reproducing kernel is continuous, then [the ith eigenfunction constructed in the RKHS agrees at every point x with the ith Mercer eigenfunction](goal). -/
lemma eigenfunction_apply (i : E.ι) (x : X) : eigenfunction μ hK E i x = E.eigfun i x := by
  simp only [eigenfunction, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, basis_apply]
  rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (E.eigval_pos i)).ne', one_mul]

/-- If the reproducing kernel is continuous, κ is nonnegative, and the square root of every diagonal kernel value is at most κ, then [the population L² embedding of the ith RKHS eigenfunction is the almost-everywhere equivalence class of the ith Mercer eigenfunction](goal). -/
lemma embedding_eigenfunction (i : E.ι) :
    embedding μ hK κ hκ hdiag (eigenfunction μ hK E i) =
      ContinuousMap.toLp 2 μ ℝ (E.eigfun i) := by
  apply Lp.ext
  filter_upwards [embedding_ae μ hK κ hκ hdiag (eigenfunction μ hK E i),
    ContinuousMap.coeFn_toLp (E := ℝ) (p := 2) (𝕜 := ℝ) μ (E.eigfun i)] with x hx hy
  rw [hx, hy, eigenfunction_apply]

/-- If the reproducing kernel is continuous, κ is nonnegative, and the square root of every diagonal kernel value is at most κ, then [the population L² embedding of the ith RKHS basis member equals the ith Mercer eigenfunction class multiplied by the square root of its eigenvalue](goal). -/
lemma embedding_basis (i : E.ι) :
    embedding μ hK κ hκ hdiag (basis μ hK E i) =
      Real.sqrt (E.eigval i) • ContinuousMap.toLp 2 μ ℝ (E.eigfun i) := by
  have he : basis μ hK E i = Real.sqrt (E.eigval i) • eigenfunction μ hK E i := by
    rw [eigenfunction, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (E.eigval_pos i)).ne', one_smul]
  rw [he, map_smul, embedding_eigenfunction]

/-- For [a population measure μ](hyp:μ), [a continuous reproducing kernel](hyp:hK), [a bound κ](hyp:κ) that is [nonnegative](hyp:hκ) and [bounds the square root of every diagonal kernel value](hyp:hdiag), [a Mercer eigensystem E](hyp:E), [an RKHS member f](hyp:f), and [an index i](hyp:i), the [ith population coefficient of f](goal) is its population L² inner product with the ith Mercer eigenfunction. -/
def coefficient (f : H) (i : E.ι) : ℝ :=
  inner ℝ (ContinuousMap.toLp 2 μ ℝ (E.eigfun i)) (embedding μ hK κ hκ hdiag f)

/-- If the reproducing kernel is continuous, κ is nonnegative, and the square root of every diagonal kernel value is at most κ, then [the Mercer eigenfunction series with coefficients equal to the RKHS basis coordinates of f times the square roots of the eigenvalues converges in population L² to the embedding of f](goal). -/
lemma embedding_expansion (f : H) :
    HasSum (fun i => (Real.sqrt (E.eigval i) * inner ℝ (basis μ hK E i) f) •
      ContinuousMap.toLp 2 μ ℝ (E.eigfun i)) (embedding μ hK κ hκ hdiag f) := by
  have h := ((basis μ hK E).hasSum_repr f).mapL (embedding μ hK κ hκ hdiag)
  apply h.congr_fun
  intro i
  rw [HilbertBasis.repr_apply_apply, map_smul, embedding_basis, smul_smul, mul_comm]

/-- If the reproducing kernel is continuous, κ is nonnegative, and the square root of every diagonal kernel value is at most κ, then [the ith population coefficient of f equals its ith RKHS basis coordinate multiplied by the square root of the ith eigenvalue](goal). -/
lemma coefficient_relation (f : H) (i : E.ι) :
    coefficient μ hK κ hκ hdiag E f i =
      Real.sqrt (E.eigval i) * inner ℝ (basis μ hK E i) f := by
  classical
  let γ : E.ι → ℝ := fun j => Real.sqrt (E.eigval j) * inner ℝ (basis μ hK E j) f
  have h := (embedding_expansion μ hK κ hκ hdiag E f).mapL
    (innerSL ℝ (ContinuousMap.toLp 2 μ ℝ (E.eigfun i)))
  simp only [innerSL_apply_apply, inner_smul_right] at h
  have hs : HasSum (fun j => γ j * inner ℝ
      (ContinuousMap.toLp 2 μ ℝ (E.eigfun i)) (ContinuousMap.toLp 2 μ ℝ (E.eigfun j))) (γ i) := by
    convert hasSum_ite_eq i (γ i) using 1
    funext j
    by_cases hji : j = i
    · subst j
      rw [real_inner_self_eq_norm_sq, E.orthonormal.norm_eq_one]
      simp
    · rw [E.orthonormal.inner_eq_zero (Ne.symm hji)]
      simp [hji]
  exact h.unique hs

/-- If the reproducing kernel is continuous, κ is nonnegative, and the square root of every diagonal kernel value is at most κ, then [the series of RKHS eigenfunctions weighted by the population coefficients of f converges to f in the RKHS norm](goal). -/
lemma expansion (f : H) :
    HasSum (fun i => coefficient μ hK κ hκ hdiag E f i • eigenfunction μ hK E i) f := by
  apply ((basis μ hK E).hasSum_repr f).congr_fun
  intro i
  rw [HilbertBasis.repr_apply_apply, coefficient_relation, eigenfunction, smul_smul]
  congr 1
  field_simp [(Real.sqrt_pos.mpr (E.eigval_pos i)).ne']

/-- If the reproducing kernel is continuous, κ is nonnegative, and the square root of every diagonal kernel value is at most κ, then [the sum of the squared population coefficients of f divided by their eigenvalues equals the squared RKHS norm of f](goal). -/
lemma energy (f : H) :
    HasSum (fun i => (coefficient μ hK κ hκ hdiag E f i)^2 / E.eigval i) (‖f‖^2) := by
  have h := (basis μ hK E).hasSum_inner_mul_inner f f
  rw [real_inner_self_eq_norm_sq] at h
  apply h.congr_fun
  intro i
  rw [coefficient_relation, mul_pow, Real.sq_sqrt (E.eigval_pos i).le, real_inner_comm f]
  field_simp [(E.eigval_pos i).ne']

/-- If the reproducing kernel is continuous, κ is nonnegative, and the square root of every diagonal kernel value is at most κ, then [the Mercer eigenfunction series weighted by the population coefficients of f converges in population L² to the embedding of f](goal). -/
lemma population_expansion (f : H) :
    HasSum (fun i => coefficient μ hK κ hκ hdiag E f i •
      ContinuousMap.toLp 2 μ ℝ (E.eigfun i)) (embedding μ hK κ hκ hdiag f) := by
  apply (embedding_expansion μ hK κ hκ hdiag E f).congr_fun
  intro i
  rw [coefficient_relation]

/-- If the reproducing kernel is continuous, κ is nonnegative, and the square root of every diagonal kernel value is at most κ, then [the sum of the squared population coefficients of f equals the squared population L² norm of its embedding](goal). -/
lemma population_energy (f : H) :
    HasSum (fun i => (coefficient μ hK κ hκ hdiag E f i)^2)
      (‖embedding μ hK κ hκ hdiag f‖^2) := by
  have h := (population_expansion μ hK κ hκ hdiag E f).mapL
    (innerSL ℝ (embedding μ hK κ hκ hdiag f))
  simp only [innerSL_apply_apply, inner_smul_right, real_inner_self_eq_norm_sq] at h
  apply h.congr_fun
  intro i
  rw [← real_inner_comm (embedding μ hK κ hκ hdiag f) (ContinuousMap.toLp 2 μ ℝ (E.eigfun i))]
  change (coefficient μ hK κ hκ hdiag E f i)^2 =
    coefficient μ hK κ hκ hdiag E f i * coefficient μ hK κ hκ hdiag E f i
  ring

end
end Papers.CateLrNov22.Prior.CompactMercerCoordinates
