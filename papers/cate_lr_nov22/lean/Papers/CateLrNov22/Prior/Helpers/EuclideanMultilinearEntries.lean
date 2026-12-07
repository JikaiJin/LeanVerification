module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Multilinear.Basis
public import Mathlib.Tactic

/-! Real coordinate Schwartz characterization, adapted from preserved native proofs. -/

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Papers.CateLrNov22.Prior.EuclideanMultilinearEntries

/-- For [input dimension d](hyp:d) and [number of arguments n](hyp:n), the [space of multilinear forms](goal) consists of continuous real-multilinear maps from n Euclidean d-vectors to real numbers. -/
abbrev Space (d n : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin n => EuclideanSpace ℝ (Fin d)) ℝ

/-- For [input dimension d](hyp:d) and [number of arguments n](hyp:n), the [linear map of basis entries](goal) records a multilinear form's value on every selection of one standard coordinate vector for each argument. -/
def entries (d n : ℕ) : Space d n →ₗ[ℝ] ((Fin n → Fin d) → ℝ) where
  toFun A α := A (fun i => EuclideanSpace.single (α i) 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- [A continuous real-multilinear form on n Euclidean d-vectors is uniquely determined by its values on all tuples of standard coordinate vectors](goal). -/
lemma entries_injective (d n : ℕ) : Function.Injective (entries d n) := by
  classical
  intro A B hAB
  have hM : A.toMultilinearMap = B.toMultilinearMap := by
    apply Module.Basis.ext_multilinear
      (fun _ : Fin n => (EuclideanSpace.basisFun (Fin d) ℝ).toBasis)
    intro α
    simpa [entries, OrthonormalBasis.coe_toBasis] using congrFun hAB α
  apply DFunLike.ext
  intro v
  exact congrArg (fun T : MultilinearMap ℝ (fun _ : Fin n => EuclideanSpace ℝ (Fin d)) ℝ => T v) hM

/-- [The maximum absolute value of the basis entries of a multilinear form A is at most the sum of their absolute values](goal). -/
lemma norm_entries_le_sum (d n : ℕ) (A : Space d n) :
    ‖entries d n A‖ ≤ ∑ α : Fin n → Fin d, ‖A (fun i => EuclideanSpace.single (α i) 1)‖ := by
  classical
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))).mpr
  intro α
  exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ α)

/-- [There is a positive constant K, depending only on d and n, such that every continuous real-multilinear form on n Euclidean d-vectors has operator norm at most K times the sum of the absolute values of its basis entries](goal). -/
lemma norm_le_sum_entries (d n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : Space d n,
      ‖A‖ ≤ K * ∑ α : Fin n → Fin d, ‖A (fun i => EuclideanSpace.single (α i) 1)‖ := by
  classical
  let T := entries d n
  have hT : Function.Injective T := entries_injective d n
  letI : FiniteDimensional ℝ (Space d n) := FiniteDimensional.of_injective T hT
  obtain ⟨K, hK, hAnti⟩ := (LinearMap.injective_iff_antilipschitz T).mp hT
  refine ⟨K, by exact_mod_cast hK, ?_⟩
  intro A
  have hN : ‖A‖ ≤ (K : ℝ) * ‖T A‖ := by
    simpa only [map_zero, dist_zero_right] using hAnti.le_mul_dist A 0
  exact hN.trans (mul_le_mul_of_nonneg_left (norm_entries_le_sum d n A) (by positivity))

end Papers.CateLrNov22.Prior.EuclideanMultilinearEntries
