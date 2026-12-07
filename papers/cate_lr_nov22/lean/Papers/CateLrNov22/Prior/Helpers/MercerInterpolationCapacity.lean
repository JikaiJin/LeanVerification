module

public import Papers.CateLrNov22.Prior.Helpers.MercerFiniteRank
public import Papers.CateLrNov22.Prior.Helpers.MercerInterpolation
public import Papers.CateLrNov22.Prior.Helpers.SpectralTrace

/-! Capacity from the multiplicative L∞ interpolation inequality.
Only finite positive spectral segments are used; zero padding is retained. -/

@[expose] public section

namespace Papers.CateLrNov22.Prior

open MeasureTheory StatLean.NonparametricStatistics
open scoped BigOperators ENNReal

noncomputable section

/-- Under [the RKHS setup on the cube with kernel bound kappa](hyp:hk), if
[b is nonnegative](hyp:hb) and [f has essential supremum at most b](hyp:hf), then
[the absolute value of f is at most b at every point of the cube](goal). -/
lemma kernel_normBound_pointwise {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
    (kappa : ℝ) (hk : assumption_rkhs_setup H kappa) (f : H)
    (b : ℝ) (hb : 0 ≤ b) (hf : normBound (cubeMeasure d) ⊤ (fun x => f x) b) :
    ∀ x, |f x| ≤ b := by
  have hae : ∀ᵐ x ∂cubeMeasure d, |f x| ≤ b := by
    filter_upwards [ae_le_eLpNormEssSup (f := fun x => f x) (μ := cubeMeasure d)] with x hx
    apply (ENNReal.ofReal_le_ofReal_iff hb).mp
    rw [← Real.enorm_eq_ofReal_abs]
    exact hx.trans hf
  have hc : Continuous (fun x => |f x|) :=
    (continuous_coe_of_continuous_scalarKernel hk.2.1 f).abs
  have hs : {x | |f x| ≤ b} = Set.univ :=
    (isClosed_le hc continuous_const).ae_eq_univ_iff_eq.mp (by
      rw [ae_eq_univ]
      exact ae_iff.mp hae)
  intro x
  have hx : x ∈ {x | |f x| ≤ b} := by rw [hs]; trivial
  exact hx

/-- Under [the RKHS setup on the cube with kernel bound kappa](hyp:hk), if
[the n-th ordered Mercer eigenvalue is positive](hyp:hn), then [the squared population
L2 norm of any linear combination of the first n + 1 eigenfunctions equals the sum
of its squared coefficients](goal). -/
lemma mercer_initial_sum_L2_sq {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
    (kappa : ℝ) (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
    (n : ℕ) (hn : 0 < eigen.1.1 n) (b : Fin (n + 1) → ℝ) :
    ‖kernelL2 (cubeMeasure d) (∑ i, b i • eigen.1.2 i)‖ ^ 2 = ∑ i, b i ^ 2 := by
  let J : H →ₗ[ℝ] L2 (cubeMeasure d) := (kernelL2_linear H kappa hk).mk' _
  let ix : Fin (n + 1) → {j : ℕ // 0 < eigen.1.1 j} := fun i =>
    ⟨i, hn.trans_le (eigen.2.2.1 (by omega))⟩
  have hi : Function.Injective ix := fun i j h => Fin.ext (congrArg Subtype.val h)
  have ho := eigen.2.2.2.2.1.comp ix hi
  have hm : kernelL2 (cubeMeasure d) (∑ i, b i • eigen.1.2 i) =
      ∑ i, b i • kernelL2 (cubeMeasure d) (eigen.1.2 i) := by
    change J (∑ i, b i • eigen.1.2 i) = _
    simp only [map_sum, map_smul]
    rfl
  rw [hm, ← real_inner_self_eq_norm_sq]
  simpa only [ix, Function.comp_def, RCLike.conj_to_real, pow_two] using
    ho.inner_sum b b Finset.univ

/-- If [C is nonnegative](hyp:hC), [p is nonnegative](hyp:hp), [p is at most one](hyp:hp1),
[lambda is positive](hyp:hlam), [u is nonnegative](hyp:hu), [v is nonnegative](hyp:hv), and
[lambda times u squared is at most v squared](hyp:hcomp), then [C times u to the power p
times v to the power 1 minus p is at most C times the inverse square root of lambda
to the power p times v](goal). -/
lemma interpolation_of_sq_comparison (C p lam u v : ℝ)
    (hC : 0 ≤ C) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hlam : 0 < lam)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hcomp : lam * u ^ 2 ≤ v ^ 2) :
    C * u ^ p * v ^ (1 - p) ≤ C * ((Real.sqrt lam)⁻¹) ^ p * v := by
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  have hsu : Real.sqrt lam * u ≤ v :=
    (sq_le_sq₀ (mul_nonneg hs.le hu) hv).mp (by
      simpa only [mul_pow, Real.sq_sqrt hlam.le] using hcomp)
  have huv : u ≤ (Real.sqrt lam)⁻¹ * v := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hs).mpr (by simpa only [mul_comm] using hsu)
  calc
    _ ≤ C * (((Real.sqrt lam)⁻¹ * v) ^ p) * v ^ (1 - p) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu huv hp) hC)
        (Real.rpow_nonneg hv _)
    _ = C * ((Real.sqrt lam)⁻¹) ^ p * (v ^ p * v ^ (1 - p)) := by
      rw [Real.mul_rpow (inv_nonneg.mpr hs.le) hv]
      ring
    _ = _ := by
      rw [← Real.rpow_add_of_nonneg hv hp (sub_nonneg.mpr hp1)]
      simp

/-- If [M is nonnegative](hyp:hM) and [every linear combination of the finite vector v
has absolute value at most M times the Euclidean norm of its coefficients](hyp:h), then
[the sum of the squared entries of v is at most M squared](goal). -/
lemma finite_diagonal_le_of_linear_bound {ι : Type*} [Fintype ι]
    (v : ι → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ b : ι → ℝ, |∑ i, b i * v i| ≤ M * Real.sqrt (∑ i, b i ^ 2)) :
    (∑ i, v i ^ 2) ≤ M ^ 2 := by
  have hS : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hv := h v
  simp only [← pow_two, abs_of_nonneg hS] at hv
  have hs := Real.sq_sqrt hS
  have hu : Real.sqrt (∑ i, v i ^ 2) ≤ M := by
    by_contra hn
    have hp : 0 < Real.sqrt (∑ i, v i ^ 2) := hM.trans_lt (lt_of_not_ge hn)
    nlinarith [mul_pos hp (sub_pos.mpr (lt_of_not_ge hn))]
  nlinarith [Real.sqrt_nonneg (∑ i, v i ^ 2)]

/-- Under [the RKHS setup on the cube with kernel bound kappa](hyp:hk), assume
[p is nonnegative](hyp:hp), [p is at most one](hyp:hp1), and [every RKHS function has
essential supremum at most C times its RKHS norm to the power p times its population
L2 norm to the power 1 minus p](hyp:hinterp). If [the n-th Mercer eigenvalue is
positive](hyp:hn), then [at every x the sum of the squared first n + 1 eigenfunctions
is at most the square of C times the inverse square root of that eigenvalue to the power p](goal). -/
lemma mercer_initial_diagonal_of_interpolation {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Cube d) ℝ] (kappa : ℝ) (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
    (p C : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hinterp : assumption_l_infty (cubeMeasure d) H p C)
    (n : ℕ) (hn : 0 < eigen.1.1 n) (x : Cube d) :
    (∑ i : Fin (n + 1), (eigen.1.2 i x) ^ 2) ≤
      (C * ((Real.sqrt (eigen.1.1 n))⁻¹) ^ p) ^ 2 := by
  apply finite_diagonal_le_of_linear_bound
    (fun i : Fin (n + 1) => eigen.1.2 i x) _
    (mul_nonneg hinterp.1.le (Real.rpow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _))
  intro b
  let f : H := ∑ i : Fin (n + 1), b i • eigen.1.2 i
  have hf : f ∈ Submodule.span ℝ (Set.range (fun i : Fin (n + 1) => eigen.1.2 i)) := by
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have hcomp := mercer_initial_span_norm_comparison kappa hk eigen n hn f hf
  have hb := kernel_normBound_pointwise kappa hk f
    (C * ‖f‖ ^ p * kernelNorm (cubeMeasure d) 2 f ^ (1 - p)) (by
      exact mul_nonneg (mul_nonneg hinterp.1.le (Real.rpow_nonneg (norm_nonneg _) _))
        (Real.rpow_nonneg ENNReal.toReal_nonneg _)) (hinterp.2 f) x
  rw [← orderedMercer_norm_L2 (cubeMeasure d) eigen.1 eigen.2.2.2.2.2.2.1 f] at hb
  have hnum := interpolation_of_sq_comparison C p (eigen.1.1 n) ‖f‖
    ‖kernelL2 (cubeMeasure d) f‖ hinterp.1.le hp hp1 hn (norm_nonneg _) (norm_nonneg _) hcomp
  have hnorm : ‖kernelL2 (cubeMeasure d) f‖ = Real.sqrt (∑ i : Fin (n + 1), b i ^ 2) := by
    rw [← mercer_initial_sum_L2_sq kappa hk eigen n hn b, Real.sqrt_sq (norm_nonneg _)]
  have heval : f x = ∑ i : Fin (n + 1), b i * eigen.1.2 i x := by
    change ((ContinuousLinearMap.proj x).comp (RKHS.coeCLM ℝ))
      (∑ i : Fin (n + 1), b i • eigen.1.2 i) = _
    simp only [map_sum, map_smul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, RKHS.coeCLM_apply, smul_eq_mul]
  simpa only [heval, hnorm] using hb.trans hnum

/-- Under [the RKHS setup on the cube with kernel bound kappa](hyp:hk), assume
[p is nonnegative](hyp:hp), [p is at most one](hyp:hp1), and [the multiplicative
supremum interpolation inequality holds with exponent p and constant C](hyp:hinterp).
If [the n-th Mercer eigenvalue is positive](hyp:hn), then [n + 1 is at most the square
of C times the inverse square root of that eigenvalue to the power p](goal). -/
lemma mercer_initial_count_of_interpolation {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Cube d) ℝ] (kappa : ℝ) (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
    (p C : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hinterp : assumption_l_infty (cubeMeasure d) H p C)
    (n : ℕ) (hn : 0 < eigen.1.1 n) :
    ((n + 1 : ℕ) : ℝ) ≤ (C * ((Real.sqrt (eigen.1.1 n))⁻¹) ^ p) ^ 2 := by
  have hi (i : Fin (n + 1)) :
      Integrable (fun x => (eigen.1.2 i x) ^ 2) (cubeMeasure d) := by
    obtain ⟨hm, hf⟩ := kernel_measurable_memLp H kappa hk (eigen.1.2 i) 2
    exact (show MemLp (fun x => eigen.1.2 i x) 2 (cubeMeasure d) from
      ⟨hm.aestronglyMeasurable, hf⟩).integrable_sq
  have htrace : (∫ x, ∑ i : Fin (n + 1), (eigen.1.2 i x) ^ 2
      ∂cubeMeasure d) = ((n + 1 : ℕ) : ℝ) := by
    rw [integral_finsetSum Finset.univ (fun i _ => hi i)]
    have he (i : Fin (n + 1)) : (∫ x, (eigen.1.2 i x) ^ 2 ∂cubeMeasure d) = 1 := by
      rw [spectral_eigenfunction_second_moment kappa hk eigen i]
      exact if_neg (ne_of_gt (hn.trans_le (eigen.2.2.1 (by omega))))
    simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hbound := integral_mono (integrable_finsetSum _ (fun i _ => hi i))
    (integrable_const ((C * ((Real.sqrt (eigen.1.1 n))⁻¹) ^ p) ^ 2))
    (mercer_initial_diagonal_of_interpolation kappa hk eigen p C hp hp1 hinterp n hn)
  simpa only [htrace, integral_const, probReal_univ, one_smul] using hbound

/-- If [lambda is nonnegative](hyp:hlam), then [the square of its inverse square root
raised to p equals the inverse of lambda raised to p](goal). -/
lemma sqrt_inv_rpow_sq (lam p : ℝ) (hlam : 0 ≤ lam) :
    (((Real.sqrt lam)⁻¹) ^ p) ^ 2 = (lam ^ p)⁻¹ := by
  have hinv : (Real.sqrt lam)⁻¹ * (Real.sqrt lam)⁻¹ = lam⁻¹ := by
    rw [← pow_two, inv_pow, Real.sq_sqrt hlam]
  calc
    _ = ((Real.sqrt lam)⁻¹ * (Real.sqrt lam)⁻¹) ^ p := by
      rw [Real.mul_rpow (inv_nonneg.mpr (Real.sqrt_nonneg _))
        (inv_nonneg.mpr (Real.sqrt_nonneg _)), pow_two]
    _ = _ := by rw [hinv, Real.inv_rpow hlam]

/-- Under [the RKHS setup on the cube with kernel bound kappa](hyp:hk), if
[p is positive](hyp:hp), [p is at most one](hyp:hp1), and [the multiplicative supremum
interpolation inequality holds with exponent p and constant C](hyp:hinterp), then
[for every n, n + 1 times the n-th Mercer eigenvalue raised to p is at most C squared](goal). -/
lemma mercer_power_count_of_interpolation {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Cube d) ℝ] (kappa : ℝ) (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
    (p C : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (hinterp : assumption_l_infty (cubeMeasure d) H p C) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * (eigen.1.1 n) ^ p ≤ C ^ 2 := by
  by_cases hn : 0 < eigen.1.1 n
  · have hc := mercer_initial_count_of_interpolation kappa hk eigen p C hp.le hp1 hinterp n hn
    have he : (C * ((Real.sqrt (eigen.1.1 n))⁻¹) ^ p) ^ 2 =
        C ^ 2 / (eigen.1.1 n) ^ p := by
      rw [mul_pow, sqrt_inv_rpow_sq _ _ hn.le, div_eq_mul_inv]
    rw [he] at hc
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hn p)).mp hc
  · have hz : eigen.1.1 n = 0 := le_antisymm (le_of_not_gt hn) (eigen.2.1 n)
    simpa only [hz, Real.zero_rpow hp.ne', mul_zero] using sq_nonneg C

/-- If [all eigenvalues are nonnegative](hyp:hlam), [p is positive](hyp:hp),
[p is less than one](hyp:hp1), [C is positive](hyp:hC), and [n + 1 times the n-th
eigenvalue raised to p is at most C squared for every n](hyp:hcount), then
[the eigenvalue sequence satisfies the capacity bound with exponent p and constant
C squared raised to the power 1/p](goal). -/
lemma capacityAt_of_power_count (lam : ℕ → ℝ) (p C : ℝ)
    (hlam : ∀ n, 0 ≤ lam n) (hp : 0 < p) (hp1 : p < 1) (hC : 0 < C)
    (hcount : ∀ n, ((n + 1 : ℕ) : ℝ) * (lam n) ^ p ≤ C ^ 2) :
    capacityAt lam p ((C ^ 2) ^ (1 / p)) := by
  refine ⟨hp, hp1, Real.rpow_pos_of_pos (sq_pos_of_pos hC) _, ?_⟩
  intro n
  have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hc : (lam n) ^ p ≤ C ^ 2 / ((n + 1 : ℕ) : ℝ) :=
    (le_div_iff₀ hn).mpr (by simpa only [mul_comm] using hcount n)
  have h := Real.rpow_le_rpow (Real.rpow_nonneg (hlam n) _) hc
    (show 0 ≤ 1 / p from (one_div_pos.mpr hp).le)
  rw [← Real.rpow_mul (hlam n), show p * (1 / p) = 1 by field_simp,
    Real.rpow_one, Real.div_rpow (sq_nonneg C) hn.le] at h
  rw [neg_div, Real.rpow_neg hn.le]
  simpa only [div_eq_mul_inv] using h

/-- Under [the RKHS setup on the cube with kernel bound kappa](hyp:hk), if
[p is positive](hyp:hp), [p is less than one](hyp:hp1), and [the multiplicative supremum
interpolation inequality holds with exponent p and constant C](hyp:hinterp), then
[the ordered Mercer eigenvalues satisfy the capacity bound with exponent p and
constant C squared raised to the power 1/p](goal). -/
lemma mercer_capacity_of_interpolation {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Cube d) ℝ] (kappa : ℝ) (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
    (p C : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hinterp : assumption_l_infty (cubeMeasure d) H p C) :
    capacityAt eigen.1.1 p ((C ^ 2) ^ (1 / p)) := by
  exact capacityAt_of_power_count eigen.1.1 p C eigen.2.1 hp hp1 hinterp.1
    (mercer_power_count_of_interpolation kappa hk eigen p C hp hp1.le hinterp)

end
end Papers.CateLrNov22.Prior
