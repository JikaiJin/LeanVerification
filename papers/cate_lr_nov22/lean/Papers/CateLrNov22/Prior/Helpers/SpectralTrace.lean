module
public import Papers.CateLrNov22.Prior.Helpers.Kernel

/-! Trace summability of supplied Mercer data over a probability design law. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators Topology
variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
variable {PX : Measure (Cube d)} [IsProbabilityMeasure PX]

/-- For an ordered Mercer system and any RKHS function, [the squared population
L2 coefficients divided by their corresponding eigenvalues form a summable
sequence](goal). Division by a zero eigenvalue is interpreted as zero. -/
lemma mercer_inverse_coefficient_summable
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer PX data})
    (f : H) : Summable (fun j =>
      (inner ℝ (kernelL2 PX (eigen.1.2 j))
        (kernelL2 PX f))^2 / eigen.1.1 j) := by
  by_cases hf : f = 0
  · subst f
    have hz : kernelL2 PX (0 : H) = 0 := by
      simp [kernelL2, RKHS.coe_zero]
    simp only [hz, inner_zero_right, zero_pow (by decide : 2 ≠ 0), zero_div]
    exact summable_zero
  · by_contra hs
    have he := eigen.2.2.2.2.2.2.2.2 f
    rw [tsum_eq_zero_of_not_summable hs] at he
    exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr hf)) he

/-- Under [the RKHS setup assumption with diagonal bound kappa](hyp:hk),
[the population L2 representative of an RKHS function agrees with its pointwise
values almost everywhere under the population probability law](goal). -/
lemma spectral_kernelL2_coe (kappa : ℝ) (hk : assumption_rkhs_setup H kappa)
    (f : H) : (kernelL2 PX f : Cube d → ℝ) =ᵐ[PX] f := by
  have hr := kernel_measurable_memLp_probability (PX := PX) kappa hk f 2
  have hm : MemLp (fun x => f x) 2 PX :=
    ⟨hr.1.aestronglyMeasurable, hr.2⟩
  simp only [kernelL2, dif_pos hm]
  exact hm.coeFn_toLp

/-- Under [the RKHS setup assumption with diagonal bound kappa](hyp:hk),
[the population L2 inner product of a Mercer eigenfunction with the kernel section
at a point equals its eigenvalue times its value at that point](goal). -/
lemma spectral_kernelFun_coefficient (kappa : ℝ) (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer PX data})
    (j : ℕ) (x : Cube d) :
    inner ℝ (kernelL2 PX (eigen.1.2 j))
      (kernelL2 PX (StatLean.NonparametricStatistics.kernelFun H x)) =
      eigen.1.1 j * eigen.1.2 j x := by
  rw [L2.inner_def]
  rw [← eigen.2.2.2.2.2.1 j x]
  unfold integralKernel
  apply integral_congr_ae
  filter_upwards [spectral_kernelL2_coe (PX := PX) kappa hk
    (StatLean.NonparametricStatistics.kernelFun H x)] with y hy
  rw [hy]
  simp only [RCLike.inner_apply, conj_trivial]
  have hs := StatLean.NonparametricStatistics.scalarKernel_conj_symm (𝕜 := ℝ) H x y
  simpa [StatLean.NonparametricStatistics.scalarKernel, mul_comm] using
    congrArg (fun z : ℝ => z * (kernelL2 PX (eigen.1.2 j)) y) hs.symm

/-- Under [the RKHS setup assumption with diagonal bound kappa](hyp:hk),
[at every point, the sum over any finite set of Mercer modes of the eigenvalue
times the squared eigenfunction value is at most kappa squared](goal). -/
lemma spectral_diagonal_sum_le (kappa : ℝ) (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer PX data})
    (s : Finset ℕ) (x : Cube d) :
    (∑ j ∈ s, eigen.1.1 j * (eigen.1.2 j x)^2) ≤ kappa^2 := by
  have he (j : ℕ) :
      (inner ℝ (kernelL2 PX (eigen.1.2 j))
        (kernelL2 PX (StatLean.NonparametricStatistics.kernelFun H x)))^2 /
          eigen.1.1 j = eigen.1.1 j * (eigen.1.2 j x)^2 := by
    rw [spectral_kernelFun_coefficient kappa hk eigen]
    by_cases hz : eigen.1.1 j = 0
    · simp [hz]
    · field_simp
  have hb := (mercer_inverse_coefficient_summable eigen
    (StatLean.NonparametricStatistics.kernelFun H x)).sum_le_tsum s
      (fun j _ => div_nonneg (sq_nonneg _) (eigen.2.1 j))
  rw [← eigen.2.2.2.2.2.2.2.2] at hb
  simp_rw [he] at hb
  have hnorm : ‖StatLean.NonparametricStatistics.kernelFun H x‖ ≤ kappa := by
    have hh := hk.2.2.2.1 x
    have hx : StatLean.NonparametricStatistics.scalarKernel H x x =
        ‖StatLean.NonparametricStatistics.kernelFun H x‖^2 := by
      simpa using StatLean.NonparametricStatistics.scalarKernel_self (𝕜 := ℝ) H x
    rw [hx, Real.sqrt_sq (norm_nonneg _)] at hh
    exact hh
  exact hb.trans (by nlinarith [norm_nonneg (StatLean.NonparametricStatistics.kernelFun H x)])

/-- Under [the RKHS setup assumption with diagonal bound kappa](hyp:hk),
[each Mercer eigenfunction has population second moment zero if its eigenvalue
is zero, and one otherwise](goal). -/
lemma spectral_eigenfunction_second_moment (kappa : ℝ)
    (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer PX data})
    (j : ℕ) :
    (∫ x, (eigen.1.2 j x)^2 ∂PX) = if eigen.1.1 j = 0 then 0 else 1 := by
  by_cases hz : eigen.1.1 j = 0
  · simp [hz, (eigen.2.2.2.1 j).mp hz, RKHS.coe_zero]
  · rw [if_neg hz]
    have hj : 0 < eigen.1.1 j := lt_of_le_of_ne (eigen.2.1 j) (Ne.symm hz)
    have hu := eigen.2.2.2.2.1.norm_eq_one ⟨j, hj⟩
    have he := @real_inner_self_eq_norm_sq (L2 PX) _ _
      (kernelL2 PX (eigen.1.2 j))
    rw [L2.inner_def] at he
    have hrep := spectral_kernelL2_coe (PX := PX) kappa hk (eigen.1.2 j)
    have heq : (∫ x, inner ℝ ((kernelL2 PX (eigen.1.2 j)) x)
        ((kernelL2 PX (eigen.1.2 j)) x) ∂PX) =
        ∫ x, (eigen.1.2 j x)^2 ∂PX := by
      apply integral_congr_ae
      filter_upwards [hrep] with x hx
      simp [hx, pow_two]
    rw [heq, hu] at he
    simpa using he

/-- Under [the RKHS setup assumption with diagonal bound kappa](hyp:hk),
[the eigenvalue sequence of the ordered Mercer system for the population
probability law is summable](goal). -/
lemma spectral_eigenvalues_summable (kappa : ℝ) (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer PX data}) :
    Summable eigen.1.1 := by
  apply summable_of_sum_le eigen.2.1 (c := kappa^2)
  intro s
  have hi (j : ℕ) : Integrable (fun x => (eigen.1.2 j x)^2) PX := by
    have hr := kernel_measurable_memLp_probability (PX := PX) kappa hk (eigen.1.2 j) 2
    exact (show MemLp (fun x => eigen.1.2 j x) 2 PX from
      ⟨hr.1.aestronglyMeasurable, hr.2⟩).integrable_sq
  have hb := integral_mono
    (integrable_finsetSum s (fun j _ => (hi j).const_mul (eigen.1.1 j)))
    (integrable_const (kappa^2)) (spectral_diagonal_sum_le kappa hk eigen s)
  rw [integral_finsetSum _ (fun j _ => (hi j).const_mul (eigen.1.1 j))] at hb
  simp_rw [integral_const_mul, spectral_eigenfunction_second_moment kappa hk eigen] at hb
  have he (j : ℕ) : eigen.1.1 j * (if eigen.1.1 j = 0 then 0 else 1) =
      eigen.1.1 j := by split_ifs with h <;> simp [h]
  simpa [he, integral_const, measureReal_def] using hb


end Papers.CateLrNov22.Prior
