module
public import Papers.CateLrNov22.Prior.Helpers.Kernel
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Finite-dimensional comparison for the supplied ordered Mercer system.
The comparison uses the actual inclusion and its native-norm Parseval identity.
-/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory Module
open scoped BigOperators
noncomputable section

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

/-- Under [the RKHS setup with diagonal kernel bound kappa](hyp:hk), if [the n-th
ordered Mercer eigenvalue is positive](hyp:hn), [f belongs to the span of modes zero
through n](hyp:hf), and [j exceeds n](hyp:hj), then [the population L2 inner product
of the j-th mode with f is zero](goal). -/
lemma mercer_initial_span_coefficient_zero (kappa : ℝ)
    (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
    (n : ℕ) (hn : 0 < eigen.1.1 n) (f : H)
    (hf : f ∈ Submodule.span ℝ (Set.range (fun i : Fin (n+1) => eigen.1.2 i)))
    (j : ℕ) (hj : n < j) :
    inner ℝ (kernelL2 (cubeMeasure d) (eigen.1.2 j))
      (kernelL2 (cubeMeasure d) f) = 0 := by
  let J : H →ₗ[ℝ] L2 (cubeMeasure d) := (kernelL2_linear H kappa hk).mk' _
  change inner ℝ (J (eigen.1.2 j)) (J f) = 0
  by_cases hpj : 0 < eigen.1.1 j
  · have horth := eigen.2.2.2.2.1
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      have hpi : 0 < eigen.1.1 i := hn.trans_le (eigen.2.2.1 (by omega))
      have hne : (⟨j, hpj⟩ : {j : ℕ // 0 < eigen.1.1 j}) ≠ ⟨i, hpi⟩ := by
        intro he
        have he' : j = (i : ℕ) := congrArg Subtype.val he
        omega
      exact (orthonormal_iff_ite.mp horth _ _).trans (if_neg hne)
    | zero => simp
    | add x y hx hy hx0 hy0 => simp only [map_add, inner_add_right, hx0, hy0, add_zero]
    | smul a x hx hx0 => simp only [map_smul, inner_smul_right, hx0, mul_zero]
  · have hz : eigen.1.2 j = 0 :=
      (eigen.2.2.2.1 j).mp (le_antisymm (le_of_not_gt hpj) (eigen.2.1 j))
    simp [hz]

/-- Under [the RKHS setup with diagonal kernel bound kappa](hyp:hk), if [the n-th
ordered Mercer eigenvalue is positive](hyp:hn) and [f belongs to the span of modes
zero through n](hyp:hf), then [the n-th eigenvalue times the squared RKHS norm of f
is at most its squared population L2 norm](goal). -/
lemma mercer_initial_span_norm_comparison (kappa : ℝ)
    (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
    (n : ℕ) (hn : 0 < eigen.1.1 n) (f : H)
    (hf : f ∈ Submodule.span ℝ (Set.range (fun i : Fin (n+1) => eigen.1.2 i))) :
    eigen.1.1 n * ‖f‖^2 ≤ ‖kernelL2 (cubeMeasure d) f‖^2 := by
  let c : ℕ → ℝ := fun j => inner ℝ (kernelL2 (cubeMeasure d) (eigen.1.2 j))
    (kernelL2 (cubeMeasure d) f)
  have hz (j : ℕ) (hj : j ∉ Finset.range (n+1)) : c j = 0 :=
    mercer_initial_span_coefficient_zero kappa hk eigen n hn f hf j
      (by simpa only [Finset.mem_range, not_lt, Nat.add_one_le_iff] using hj)
  have henergy : ‖f‖^2 = ∑ j ∈ Finset.range (n+1), (c j)^2 / eigen.1.1 j := by
    rw [eigen.2.2.2.2.2.2.2.2 f]
    exact tsum_eq_sum (fun j hj => by
      simp only [c, hz j hj, zero_pow (by decide : 2 ≠ 0), zero_div])
  have hL : ‖kernelL2 (cubeMeasure d) f‖^2 = ∑ j ∈ Finset.range (n+1), (c j)^2 := by
    rw [eigen.2.2.2.2.2.2.2.1 f]
    exact tsum_eq_sum (fun j hj => by simp only [c, hz j hj, zero_pow (by decide : 2 ≠ 0)])
  rw [henergy, hL, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hle : eigen.1.1 n ≤ eigen.1.1 j := eigen.2.2.1 (by simpa using hj)
  have hp : 0 < eigen.1.1 j := hn.trans_le hle
  calc
    _ ≤ eigen.1.1 j * ((c j)^2 / eigen.1.1 j) :=
      mul_le_mul_of_nonneg_right hle (div_nonneg (sq_nonneg _) hp.le)
    _ = _ := mul_div_cancel₀ _ hp.ne'

/-- Under [the RKHS setup with diagonal kernel bound kappa](hyp:hk), if [the n-th
ordered Mercer eigenvalue is positive](hyp:hn), then [modes zero through n are
linearly independent over the reals in the RKHS](goal). -/
lemma mercer_initial_linearIndependent (kappa : ℝ)
    (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
    (n : ℕ) (hn : 0 < eigen.1.1 n) :
    LinearIndependent ℝ (fun i : Fin (n+1) => eigen.1.2 i) := by
  let J : H →ₗ[ℝ] L2 (cubeMeasure d) := (kernelL2_linear H kappa hk).mk' _
  let ix : Fin (n+1) → {j : ℕ // 0 < eigen.1.1 j} := fun i =>
    ⟨i, hn.trans_le (eigen.2.2.1 (by omega))⟩
  have hi : Function.Injective ix := fun i j h => Fin.ext (congrArg Subtype.val h)
  exact LinearIndependent.of_comp J ((eigen.2.2.2.2.1.comp ix hi).linearIndependent)

/-- Under [the RKHS setup with diagonal kernel bound kappa](hyp:hk), if [the n-th
ordered Mercer eigenvalue is positive](hyp:hn) and [the finite-dimensional target
of a linear observation has dimension at most n](hyp:hW), then [some nonzero
function in the span of modes zero through n has observation zero](goal). -/
lemma mercer_initial_span_killed (kappa : ℝ)
    (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
    (n : ℕ) (hn : 0 < eigen.1.1 n) {W : Type*}
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (A : H →ₗ[ℝ] W) (hW : finrank ℝ W ≤ n) :
    ∃ f : H, f ∈ Submodule.span ℝ (Set.range (fun i : Fin (n+1) => eigen.1.2 i)) ∧
      f ≠ 0 ∧ A f = 0 := by
  let U : Submodule ℝ H :=
    Submodule.span ℝ (Set.range (fun i : Fin (n+1) => eigen.1.2 i))
  let : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ
    (Set.finite_range (fun i : Fin (n+1) => eigen.1.2 i))
  have hU : finrank ℝ U = n+1 := by
    simpa only [U, Fintype.card_fin] using
      finrank_span_eq_card (mercer_initial_linearIndependent kappa hk eigen n hn)
  let B : U →ₗ[ℝ] W := A.comp U.subtype
  have hker : LinearMap.ker B ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (f := B) (by
    rw [hU]
    omega)
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨f, f.property, ?_, ?_⟩
  · intro h
    exact hf0 (Subtype.ext h)
  · exact LinearMap.mem_ker.mp hf

/-- Under [the RKHS setup with diagonal kernel bound kappa](hyp:hk), suppose [a linear
observation has a finite-dimensional target of dimension at most n](hyp:hW) and
[every function with observation zero has population L2 norm at most delta times
its RKHS norm](hyp:herror). Then [the n-th ordered Mercer eigenvalue is at most
delta squared](goal). -/
lemma mercer_finite_rank_upper (kappa : ℝ)
    (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
    (n : ℕ) {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (A : H →ₗ[ℝ] W) (hW : finrank ℝ W ≤ n) (delta : ℝ)
    (herror : ∀ f : H, A f = 0 → ‖kernelL2 (cubeMeasure d) f‖ ≤ delta * ‖f‖) :
    eigen.1.1 n ≤ delta^2 := by
  by_cases hn : 0 < eigen.1.1 n
  · obtain ⟨f, hf, hf0, hAf⟩ := mercer_initial_span_killed kappa hk eigen n hn A hW
    have hlo := mercer_initial_span_norm_comparison kappa hk eigen n hn f hf
    have hup := pow_le_pow_left₀ (norm_nonneg _) (herror f hAf) 2
    rw [mul_pow] at hup
    exact (mul_le_mul_iff_left₀ (sq_pos_of_pos (norm_pos_iff.mpr hf0))).mp
      (hlo.trans hup)
  · exact (le_of_not_gt hn).trans (sq_nonneg delta)

end
end Papers.CateLrNov22.Prior
