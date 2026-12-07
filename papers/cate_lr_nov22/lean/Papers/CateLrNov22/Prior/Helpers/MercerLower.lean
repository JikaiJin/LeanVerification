module
public import Papers.CateLrNov22.Prior.Helpers.MercerFiniteRank
public import Papers.CateLrNov22.Prior.Helpers.MercerInterpolation

/-! Lower min-max comparison for supplied ordered Mercer data. -/

public section
namespace Papers.CateLrNov22.Prior
open MeasureTheory Module
open scoped BigOperators
noncomputable section
variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

/-- If [f is population-L2 orthogonal to each of the first n Mercer eigenfunctions](hyp:hf),
then [its squared population L2 norm is at most the n-th eigenvalue times its squared
RKHS norm, including when that eigenvalue is zero or n is zero](goal). -/
lemma mercer_tail_norm_comparison
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
    (n : ℕ) (f : H)
    (hf : ∀ j < n, inner ℝ (kernelL2 (cubeMeasure d) (eigen.1.2 j))
      (kernelL2 (cubeMeasure d) f) = 0) :
    ‖kernelL2 (cubeMeasure d) f‖ ^ 2 ≤ eigen.1.1 n * ‖f‖ ^ 2 := by
  let c : ℕ → ℝ := fun j => inner ℝ (kernelL2 (cubeMeasure d) (eigen.1.2 j))
    (kernelL2 (cubeMeasure d) f)
  have hs := orderedMercer_coeff_summable (cubeMeasure d) eigen.1 eigen.2 f
  have hterm (j : ℕ) : (c j) ^ 2 ≤ eigen.1.1 n * ((c j) ^ 2 / eigen.1.1 j) := by
    by_cases hj : j < n
    · simp only [c, hf j hj, zero_pow (by decide : 2 ≠ 0), zero_div, mul_zero, le_refl]
    · by_cases hz : eigen.1.1 j = 0
      · have hc : c j = 0 := orderedMercer_coeff_zero (cubeMeasure d) eigen.1 eigen.2 f j hz
        simp only [hc, zero_pow (by decide : 2 ≠ 0), zero_div, mul_zero, le_refl]
      · have hp : 0 < eigen.1.1 j := lt_of_le_of_ne (eigen.2.1 j) (Ne.symm hz)
        calc
          (c j) ^ 2 = eigen.1.1 j * ((c j) ^ 2 / eigen.1.1 j) :=
            (mul_div_cancel₀ _ hp.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_right (eigen.2.2.1 (by omega))
            (div_nonneg (sq_nonneg _) hp.le)
  have h := hs.1.tsum_le_tsum hterm (hs.2.mul_left (eigen.1.1 n))
  rw [tsum_mul_left, ← eigen.2.2.2.2.2.2.2.1 f, ← eigen.2.2.2.2.2.2.2.2 f] at h
  exact h

/-- Under [the RKHS setup on the cube with kernel bound kappa](hyp:hk), if
[the finite-dimensional subspace V has dimension greater than n](hyp:hV), then
[V contains a nonzero function population-L2 orthogonal to all first n Mercer eigenfunctions](goal). -/
lemma mercer_subspace_tail_vector (kappa : ℝ) (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
    (n : ℕ) (V : Submodule ℝ H) [FiniteDimensional ℝ V]
    (hV : n < finrank ℝ V) :
    ∃ f : H, f ∈ V ∧ f ≠ 0 ∧ ∀ j < n,
      inner ℝ (kernelL2 (cubeMeasure d) (eigen.1.2 j))
        (kernelL2 (cubeMeasure d) f) = 0 := by
  classical
  let J : H →ₗ[ℝ] L2 (cubeMeasure d) := (kernelL2_linear H kappa hk).mk' _
  let A : V →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi fun i =>
    ((innerSL ℝ (J (eigen.1.2 i))).toLinearMap.comp J).comp V.subtype
  have hker : LinearMap.ker A ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (f := A) (by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hV)
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨f, f.property, ?_, ?_⟩
  · intro h
    exact hf0 (Subtype.ext h)
  · intro j hj
    exact congrFun (LinearMap.mem_ker.mp hf) ⟨j, hj⟩

/-- Under [the RKHS setup on the cube with kernel bound kappa](hyp:hk), if
[V has dimension greater than n](hyp:hV) and [every function in V has squared population
L2 norm at least b times its squared RKHS norm](hyp:hlower), then
[b is at most the n-th Mercer eigenvalue](goal). -/
lemma mercer_finite_subspace_lower (kappa : ℝ) (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
    (n : ℕ) (V : Submodule ℝ H) [FiniteDimensional ℝ V]
    (hV : n < finrank ℝ V) (b : ℝ)
    (hlower : ∀ f : H, f ∈ V → b * ‖f‖ ^ 2 ≤ ‖kernelL2 (cubeMeasure d) f‖ ^ 2) :
    b ≤ eigen.1.1 n := by
  obtain ⟨f, hf, hf0, htail⟩ := mercer_subspace_tail_vector kappa hk eigen n V hV
  have hlo := hlower f hf
  have hup := mercer_tail_norm_comparison eigen n f htail
  exact (mul_le_mul_iff_left₀ (sq_pos_of_pos (norm_pos_iff.mpr hf0))).mp (hlo.trans hup)

/-- Under [the RKHS setup on the cube with kernel bound kappa](hyp:hk), suppose
[b is positive](hyp:hb), [the squared RKHS norm of the linear image of any n + 1
coefficients is at most their sum of squares](hyp:hnorm), and [its squared population
L2 norm is at least b times that sum](hyp:hlower). Then [b is at most the n-th Mercer eigenvalue](goal). -/
lemma mercer_finite_feature_lower (kappa : ℝ) (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
    (n : ℕ) (A : (Fin (n + 1) → ℝ) →ₗ[ℝ] H) (b : ℝ) (hb : 0 < b)
    (hnorm : ∀ v, ‖A v‖ ^ 2 ≤ ∑ i, (v i) ^ 2)
    (hlower : ∀ v, b * (∑ i, (v i) ^ 2) ≤ ‖kernelL2 (cubeMeasure d) (A v)‖ ^ 2) :
    b ≤ eigen.1.1 n := by
  classical
  have hzero : kernelL2 (cubeMeasure d) (0 : H) = 0 := by
    simp [kernelL2, RKHS.coe_zero]
  have hinj : Function.Injective A := by
    intro v w hvw
    have hz : A (v - w) = 0 := by rw [map_sub, hvw, sub_self]
    have hlo := hlower (v - w)
    rw [hz, hzero, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hlo
    have hsum : (∑ i, ((v - w) i) ^ 2) ≤ 0 :=
      (mul_le_mul_iff_right₀ hb).mp (by simpa only [mul_zero] using hlo)
    funext i
    have hi := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg ((v - w) j))
      (Finset.mem_univ i)
    have heq : (v i - w i) ^ 2 = 0 := le_antisymm (hi.trans hsum) (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp heq)
  let V := LinearMap.range A
  have hdim : finrank ℝ V = n + 1 := by
    rw [LinearMap.finrank_range_of_inj hinj]
    simp
  apply mercer_finite_subspace_lower kappa hk eigen n V (by omega) b
  rintro f ⟨v, rfl⟩
  exact (mul_le_mul_of_nonneg_left (hnorm v) hb.le).trans (hlower v)

end
end Papers.CateLrNov22.Prior
