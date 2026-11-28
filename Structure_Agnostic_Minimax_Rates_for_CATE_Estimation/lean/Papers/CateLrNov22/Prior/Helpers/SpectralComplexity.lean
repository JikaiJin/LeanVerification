module
public import Papers.CateLrNov22.Prior.Helpers.ProcessDefinitions
public import Papers.CateLrNov22.Prior.Helpers.SpectralMoments
public import Toolkit.Foundations.Probability.Concentration.EmpiricalProcess

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators
variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

/-- If [the numerator is nonnegative](hyp:hb), [the first denominator is positive](hyp:hu),
and [the second denominator is nonnegative](hyp:hv), then [division by their minimum
is at most the sum of the two separate quotients](goal). Division by zero is interpreted as zero. -/
lemma spectral_div_min_le (b u v : ℝ) (hb : 0 ≤ b) (hu : 0 < u) (hv : 0 ≤ v) :
    b / min u v ≤ b / u + b / v := by
  by_cases huv : u ≤ v
  · rw [min_eq_left huv]
    exact le_add_of_nonneg_right (div_nonneg hb hv)
  · rw [min_eq_right (le_of_not_ge huv)]
    exact le_add_of_nonneg_left (div_nonneg hb hu.le)

/-- For an ordered Mercer system and any RKHS function, [the squares of its population
L2 coefficients against the Mercer eigenfunctions form a summable sequence](goal). -/
lemma mercer_coefficient_summable
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
    (f : H) : Summable (fun j =>
      (inner ℝ (kernelL2 (cubeMeasure d) (eigen.1.2 j))
        (kernelL2 (cubeMeasure d) f))^2) := by
  by_cases hf : kernelL2 (cubeMeasure d) f = 0
  · simp only [hf, inner_zero_right, zero_pow (by decide : 2 ≠ 0)]
    exact summable_zero
  · by_contra hs
    have he := eigen.2.2.2.2.2.2.2.1 f
    rw [tsum_eq_zero_of_not_summable hs] at he
    exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr hf)) he

/-- Under [the RKHS setup assumption with diagonal bound kappa](hyp:hk), with
[positive Hilbert radius R](hyp:hR) and [positive localization radius rho](hyp:hrho),
if [the function has RKHS norm at most twice R](hyp:hH) and
[population L2 norm at most rho](hyp:hL), then [over any finite set of Mercer modes,
the sum of squared L2 coefficients divided by the minimum of rho squared and
four R squared times the corresponding eigenvalue is at most two](goal). -/
lemma mercer_finite_coefficient_energy
    (kappa R : ℝ) (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
    (hR : 0 < R) (rho : ℝ) (hrho : 0 < rho) (f : H)
    (hH : ‖f‖ ≤ 2*R)
    (hL : normBound (cubeMeasure d) 2 (fun x => f x) rho) (s : Finset ℕ) :
    (∑ j ∈ s, (inner ℝ (kernelL2 (cubeMeasure d) (eigen.1.2 j))
      (kernelL2 (cubeMeasure d) f))^2 / min (rho^2) (4*R^2*eigen.1.1 j)) ≤ 2 := by
  let beta := fun j => inner ℝ (kernelL2 (cubeMeasure d) (eigen.1.2 j))
    (kernelL2 (cubeMeasure d) f)
  have hreg := kernel_measurable_memLp H kappa hk f 2
  have hmem : MemLp (fun x => f x) 2 (cubeMeasure d) :=
    ⟨hreg.1.aestronglyMeasurable, hreg.2⟩
  have hnorm : ‖kernelL2 (cubeMeasure d) f‖ ≤ rho := by
    rw [kernelL2, dif_pos hmem, Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal hrho.le hL
  have hhead : (∑ j ∈ s, beta j ^ 2) ≤ ‖kernelL2 (cubeMeasure d) f‖^2 := by
    rw [eigen.2.2.2.2.2.2.2.1 f]
    exact (mercer_coefficient_summable eigen f).sum_le_tsum s
      (fun j _ => sq_nonneg _)
  have htail : (∑ j ∈ s, beta j ^ 2 / eigen.1.1 j) ≤ ‖f‖^2 := by
    rw [eigen.2.2.2.2.2.2.2.2 f]
    exact (mercer_inverse_coefficient_summable eigen f).sum_le_tsum s
      (fun j _ => div_nonneg (sq_nonneg _) (eigen.2.1 j))
  have hhead1 : (∑ j ∈ s, beta j^2) / rho^2 ≤ 1 := by
    apply (div_le_iff₀ (sq_pos_of_pos hrho)).2
    nlinarith [norm_nonneg (kernelL2 (cubeMeasure d) f)]
  have hden : 0 < 4*R^2 := by positivity
  have htail1 : (∑ j ∈ s, beta j^2 / eigen.1.1 j) / (4*R^2) ≤ 1 := by
    apply (div_le_iff₀ hden).2
    nlinarith [norm_nonneg f]
  change (∑ j ∈ s, beta j^2 / min (rho^2) (4*R^2*eigen.1.1 j)) ≤ 2
  calc
    _ ≤ ∑ j ∈ s, (beta j^2 / rho^2 + beta j^2 / (4*R^2*eigen.1.1 j)) := by
      apply Finset.sum_le_sum
      intro j _
      exact spectral_div_min_le _ _ _ (sq_nonneg _) (sq_pos_of_pos hrho)
        (mul_nonneg hden.le (eigen.2.1 j))
    _ = (∑ j ∈ s, beta j^2) / rho^2 +
        (∑ j ∈ s, beta j^2 / eigen.1.1 j) / (4*R^2) := by
      have heq (j : ℕ) : beta j^2 / (4*R^2*eigen.1.1 j) =
          (beta j^2 / eigen.1.1 j) / (4*R^2) := by
        rw [mul_comm (4*R^2), div_mul_eq_div_div]
      simp_rw [heq]
      rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div]
    _ ≤ 2 := by linarith


/-- If [the weights are nonnegative](hyp:ha), [each coefficient vanishes whenever
its weight is zero](hyp:hz), and [the finite sum of squared coefficients divided
by their weights is at most two](hyp:henergy), then [the absolute coefficient-score
sum is at most the square root of two times the square root of the weighted sum
of squared scores over the same finite set](goal). -/
lemma spectral_finite_weighted_cauchy (s : Finset ℕ) (a beta t : ℕ → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hz : ∀ j, a j = 0 → beta j = 0)
    (henergy : (∑ j ∈ s, beta j^2 / a j) ≤ 2) :
    |∑ j ∈ s, beta j*t j| ≤ Real.sqrt 2 * Real.sqrt (∑ j ∈ s, a j*t j^2) := by
  let u := fun j => beta j / Real.sqrt (a j)
  let v := fun j => Real.sqrt (a j) * t j
  have huv (j : ℕ) : u j*v j = beta j*t j := by
    by_cases h : a j = 0
    · simp [u, v, h, hz j h]
    · dsimp [u, v]
      field_simp [(Real.sqrt_pos.mpr (lt_of_le_of_ne (ha j) (Ne.symm h))).ne']
  have hu (j : ℕ) : u j^2 = beta j^2 / a j := by
    dsimp [u]
    rw [div_pow, Real.sq_sqrt (ha j)]
  have hv (j : ℕ) : v j^2 = a j*t j^2 := by
    dsimp [v]
    rw [mul_pow, Real.sq_sqrt (ha j)]
  have hcs : (∑ j ∈ s, beta j*t j)^2 ≤
      (∑ j ∈ s, beta j^2 / a j) * (∑ j ∈ s, a j*t j^2) := by
    simpa only [huv, hu, hv] using Finset.sum_mul_sq_le_sq_mul_sq s u v
  have hscore : 0 ≤ ∑ j ∈ s, a j*t j^2 :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (ha j) (sq_nonneg _))
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply Real.le_sqrt_of_sq_le
  simpa only [sq_abs] using hcs.trans (mul_le_mul_of_nonneg_right henergy hscore)

/-- Under [the RKHS setup assumption with diagonal bound kappa](hyp:hk), with
[positive Hilbert radius R](hyp:hR) and [positive localization radius rho](hyp:hrho),
if [the function has RKHS norm at most twice R](hyp:hH) and
[population L2 norm at most rho](hyp:hL), then [any finite sum of its Mercer L2
coefficients times scores has absolute value at most the square root of two times
the square root of the sum of squared scores weighted by the minimum of rho squared
and four R squared times the corresponding eigenvalue](goal). -/
lemma mercer_finite_score_bound
    (kappa R : ℝ) (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
    (hR : 0 < R) (rho : ℝ) (hrho : 0 < rho) (f : H)
    (hH : ‖f‖ ≤ 2*R)
    (hL : normBound (cubeMeasure d) 2 (fun x => f x) rho)
    (s : Finset ℕ) (t : ℕ → ℝ) :
    |∑ j ∈ s, (inner ℝ (kernelL2 (cubeMeasure d) (eigen.1.2 j))
      (kernelL2 (cubeMeasure d) f))*t j| ≤
      Real.sqrt 2 * Real.sqrt (∑ j ∈ s, min (rho^2) (4*R^2*eigen.1.1 j)*t j^2) := by
  apply spectral_finite_weighted_cauchy
  · intro j
    exact le_min (sq_nonneg _) (mul_nonneg (by positivity) (eigen.2.1 j))
  · intro j hj
    have hzero : eigen.1.1 j = 0 := by
      by_contra hn
      have hpos : 0 < min (rho^2) (4*R^2*eigen.1.1 j) :=
        lt_min (sq_pos_of_pos hrho) (mul_pos (by positivity)
          (lt_of_le_of_ne (eigen.2.1 j) (Ne.symm hn)))
      rw [hj] at hpos
      exact (lt_irrefl 0) hpos
    have hphi := (eigen.2.2.2.1 j).mp hzero
    simp [hphi, kernelL2, RKHS.coe_zero]
  · exact mercer_finite_coefficient_energy kappa R hk eigen hR rho hrho f hH hL s

/-- For a center in the radius-R RKHS ball and [a positive localization radius rho](hyp:hrho),
if [a function belongs to the L2-localized class of differences from that center](hyp:hu),
then [it is pointwise equal to an RKHS function with RKHS norm at most twice R
and population L2 norm at most rho](goal). -/
lemma spectral_localization_difference (R : ℝ) (center : rkhs_ball H R)
    (rho : ℝ) (hrho : 0 < rho) (u : Cube d → ℝ)
    (hu : u ∈ ballRademacherLocalization (cubeMeasure d) R center rho hrho) :
    ∃ f : H, (fun x => f x) = u ∧ ‖f‖ ≤ 2*R ∧
      normBound (cubeMeasure d) 2 (fun x => f x) rho := by
  obtain ⟨⟨theta, htheta, heq⟩, hnorm⟩ := hu
  have hcenter : ‖center.element.1‖ ≤ R := by
    simpa only [dist_zero_right] using (Metric.mem_closedBall.mp center.element.2)
  have he : (fun x => (theta-center.element.1) x) = u := by
    simpa only [RKHS.coe_sub, Pi.sub_apply] using heq.symm
  refine ⟨theta-center.element.1, he, ?_, ?_⟩
  · exact (norm_sub_le _ _).trans (by linarith)
  · rw [he]
    exact hnorm

/-- For any RKHS function, sample points, and Boolean signs, [the series of its
Mercer L2 coefficients times the corresponding normalized signed eigenfunction
averages sums to the normalized signed average of the function itself](goal). -/
lemma mercer_hasSum_signed_average
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
    (f : H) (N : ℕ) (s : Fin N → Cube d) (eps : Fin N → Bool) :
    HasSum (fun j =>
      (inner ℝ (kernelL2 (cubeMeasure d) (eigen.1.2 j))
        (kernelL2 (cubeMeasure d) f)) *
        ((N : ℝ)⁻¹ * ∑ i, sign (eps i)*eigen.1.2 j (s i)))
      ((N : ℝ)⁻¹ * ∑ i, sign (eps i)*f (s i)) := by
  let L : H →L[ℝ] ℝ := (N : ℝ)⁻¹ • ∑ i : Fin N,
    sign (eps i) • ((ContinuousLinearMap.proj (s i)).comp (RKHS.coeCLM ℝ))
  have h := L.hasSum (eigen.2.2.2.2.2.2.1 f)
  simpa [L, RKHS.coeCLM_apply, RKHS.coe_smul, Finset.mul_sum, mul_assoc,
    mul_left_comm, mul_comm] using h


/-- If [the weights are nonnegative](hyp:ha), [the absolute value of every finite
coefficient-score sum is at most the square root of two times the square root
of the corresponding weighted sum of squared scores](hyp:hfinite),
and [the coefficient-score series sums to S](hyp:hS), then [the absolute value of S
is bounded by the square root of twice the infinite weighted sum of squared
scores, interpreted in the extended nonnegative reals](goal). -/
lemma spectral_hasSum_score_bound (a beta t : ℕ → ℝ) (S : ℝ)
    (ha : ∀ j, 0 ≤ a j)
    (hfinite : ∀ s : Finset ℕ, |∑ j ∈ s, beta j*t j| ≤
      Real.sqrt 2 * Real.sqrt (∑ j ∈ s, a j*t j^2))
    (hS : HasSum (fun j => beta j*t j) S) :
    ENNReal.ofReal |S| ≤
      (ENNReal.ofReal 2 * ∑' j, ENNReal.ofReal (a j*t j^2))^(1/2 : ℝ) := by
  have hbound (s : Finset ℕ) : ENNReal.ofReal |∑ j ∈ s, beta j*t j| ≤
      (ENNReal.ofReal 2 * ∑' j, ENNReal.ofReal (a j*t j^2))^(1/2 : ℝ) := by
    have hq : 0 ≤ ∑ j ∈ s, a j*t j^2 :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (ha j) (sq_nonneg _))
    calc
      _ ≤ ENNReal.ofReal (Real.sqrt 2 * Real.sqrt (∑ j ∈ s, a j*t j^2)) :=
        ENNReal.ofReal_le_ofReal (hfinite s)
      _ = (ENNReal.ofReal 2 * ∑ j ∈ s, ENNReal.ofReal (a j*t j^2))^(1/2 : ℝ) := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow,
          ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by norm_num) hq) (by norm_num),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (ha j) (sq_nonneg _))]
      _ ≤ _ := by
        apply ENNReal.rpow_le_rpow _ (by norm_num)
        simpa only [mul_comm] using
          (mul_le_mul_left
            (ENNReal.sum_le_tsum (f := fun j => ENNReal.ofReal (a j*t j^2)) s)
            (ENNReal.ofReal 2))
  have ht : Filter.Tendsto (fun s : Finset ℕ => ∑ j ∈ s, beta j*t j)
      Filter.atTop (nhds S) := hS
  apply le_of_tendsto (ENNReal.tendsto_ofReal (continuous_abs.continuousAt.tendsto.comp ht))
  exact Filter.Eventually.of_forall hbound

/-- Under [the RKHS setup assumption with diagonal bound kappa](hyp:hk), with
[positive Hilbert radius R](hyp:hR) and [positive localization radius rho](hyp:hrho),
if [the function has RKHS norm at most twice R](hyp:hH) and
[population L2 norm at most rho](hyp:hL), then [its absolute normalized signed sample
average is bounded by the square root of twice the infinite sum of squared signed
Mercer eigenfunction averages weighted by the minimum of rho squared and four R
squared times the eigenvalue, in the extended nonnegative reals](goal). -/
lemma mercer_signed_average_bound
    (kappa R : ℝ) (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
    (hR : 0 < R) (rho : ℝ) (hrho : 0 < rho) (f : H)
    (hH : ‖f‖ ≤ 2*R)
    (hL : normBound (cubeMeasure d) 2 (fun x => f x) rho)
    (N : ℕ) (s : Fin N → Cube d) (eps : Fin N → Bool) :
    ENNReal.ofReal |(N : ℝ)⁻¹ * ∑ i, sign (eps i)*f (s i)| ≤
      (ENNReal.ofReal 2 * ∑' j, ENNReal.ofReal
        (min (rho^2) (4*R^2*eigen.1.1 j) *
          ((N : ℝ)⁻¹ * ∑ i, sign (eps i)*eigen.1.2 j (s i))^2))^(1/2 : ℝ) := by
  apply spectral_hasSum_score_bound
  · intro j
    exact le_min (sq_nonneg _) (mul_nonneg (by positivity) (eigen.2.1 j))
  · intro indices
    exact mercer_finite_score_bound kappa R hk eigen hR rho hrho f hH hL indices _
  · exact mercer_hasSum_signed_average eigen f N s eps

/-- Under [the RKHS setup assumption with diagonal bound kappa](hyp:hk), with
[positive Hilbert radius R](hyp:hR) and [positive localization radius rho](hyp:hrho),
[the supremum of absolute normalized signed sample averages over the localized
differences from any center in the radius-R ball is bounded by the square root
of twice the infinite sum of squared signed Mercer eigenfunction averages weighted
by the minimum of rho squared and four R squared times the eigenvalue](goal).
The supremum and bound take values in the extended nonnegative reals. -/
lemma mercer_signedSupremum_bound
    (kappa R : ℝ) (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
    (hR : 0 < R) (center : rkhs_ball H R) (rho : ℝ) (hrho : 0 < rho)
    (N : ℕ) (s : Fin N → Cube d) (eps : Fin N → Bool) :
    signedSupremum (ballRademacherLocalization (cubeMeasure d) R center rho hrho) s eps ≤
      (ENNReal.ofReal 2 * ∑' j, ENNReal.ofReal
        (min (rho^2) (4*R^2*eigen.1.1 j) *
          ((N : ℝ)⁻¹ * ∑ i, sign (eps i)*eigen.1.2 j (s i))^2))^(1/2 : ℝ) := by
  apply iSup_le
  intro u
  obtain ⟨f, heq, hH, hL⟩ := spectral_localization_difference R center rho hrho u.1 u.2
  change ENNReal.ofReal |(N : ℝ)⁻¹ * ∑ i, sign (eps i)*u.1 (s i)| ≤ _
  rw [← heq]
  exact mercer_signed_average_bound kappa R hk eigen hR rho hrho f hH hL N s eps

/-- Under [the RKHS setup assumption with diagonal bound kappa](hyp:hk),
[a positive Hilbert radius R](hyp:hR), and [Hilbert-space reconstruction by the
Mercer series](hyp:hconv), for any center in the radius-R ball,
[positive localization radius rho](hyp:hrho), and [sample size N at least one](hyp:hN),
[the localized Rademacher average is at most the square root of two times the
square root of the sum of the minima of rho squared and four R squared times
each Mercer eigenvalue, divided by N](goal). -/
lemma crit_spectral (kappa R : ℝ) (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data}) (hR : 0 < R)
    (hconv : assumption_pin_20 (cubeMeasure d) (mercer_system (cubeMeasure d) eigen)) (center : rkhs_ball H R)
    (rho : ℝ) (hrho : 0 < rho) (N : ℕ) (hN : 1 ≤ N) :
    let data := mercer_system (cubeMeasure d) eigen
    rademacherAverage (cubeMeasure d) N
      (ballRademacherLocalization (cubeMeasure d) R center rho hrho) ≤
    Real.sqrt 2 * Real.sqrt ((∑' j, min (rho^2) (4*R^2*data.1 j))/(N : ℝ)) := by
  classical
  let : TopologicalSpace.SeparableSpace H := hk.1.some
  let Φ := StatLean.NonparametricStatistics.kernelFun H
  have hΦc : Continuous Φ := StatLean.NonparametricStatistics.continuous_kernelFun H hk.2.1
  have hΦ : StronglyMeasurable Φ := hΦc.stronglyMeasurable
  have hb : ∃ B : ℝ, ∀ x, ‖Φ x‖ ≤ B := by
    refine ⟨kappa, fun x => ?_⟩
    have he : ‖Φ x‖ = Real.sqrt (StatLean.NonparametricStatistics.scalarKernel H x x) := by
      rw [StatLean.NonparametricStatistics.scalarKernel_eq_inner, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [he]
    exact hk.2.2.2.1 x
  have hrep (u : H) (x : Cube d) : inner ℝ u (Φ x) = u x := by
    rw [real_inner_comm]
    exact StatLean.NonparametricStatistics.inner_kernelFun x u
  have hC (j : ℕ) : Toolkit.Foundations.Probability.Concentration.secondMomentOperator (cubeMeasure d) Φ (eigen.1.2 j) =
      eigen.1.1 j • eigen.1.2 j := by
    apply DFunLike.coe_injective
    funext x
    let L : H →L[ℝ] ℝ := (ContinuousLinearMap.proj x).comp (RKHS.coeCLM ℝ)
    have hi : Integrable (fun y => inner ℝ (eigen.1.2 j) (Φ y) • Φ y) (cubeMeasure d) :=
      ((continuous_const.inner hΦc).smul hΦc).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have he := L.integral_comp_comm hi
    change L (∫ y, inner ℝ (eigen.1.2 j) (Φ y) • Φ y ∂cubeMeasure d) = _
    rw [← he]
    change (∫ y, L (inner ℝ (eigen.1.2 j) (Φ y) • Φ y) ∂cubeMeasure d) = _
    simp only [map_smul, hrep, L, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, RKHS.coeCLM_apply, smul_eq_mul]
    change (∫ y, eigen.1.2 j y * StatLean.NonparametricStatistics.scalarKernel H x y ∂cubeMeasure d) = _
    simp only [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [← eigen.2.2.2.2.2.1 j x]
    apply integral_congr_ae
    filter_upwards [spectral_kernelL2_coe kappa hk (eigen.1.2 j)] with y hy
    simp [hy, mul_comm]
  have hcoef (j : ℕ) (u : H) :
      inner ℝ (kernelL2 (cubeMeasure d) (eigen.1.2 j)) (kernelL2 (cubeMeasure d) u) =
        eigen.1.1 j * inner ℝ (eigen.1.2 j) u := by
    rw [L2.inner_def]
    calc
      _ = ∫ x, inner ℝ (eigen.1.2 j) (Φ x) * inner ℝ u (Φ x) ∂cubeMeasure d := by
        apply integral_congr_ae
        filter_upwards [spectral_kernelL2_coe kappa hk (eigen.1.2 j),
          spectral_kernelL2_coe kappa hk u] with x hx hy
        simp [hx, hy, hrep, mul_comm]
      _ = inner ℝ u (Toolkit.Foundations.Probability.Concentration.secondMomentOperator (cubeMeasure d) Φ (eigen.1.2 j)) :=
        (Toolkit.Foundations.Probability.Concentration.inner_secondMomentOperator _ Φ hΦ hb _ _).symm
      _ = _ := by rw [hC, inner_smul_right, real_inner_comm]
  have hspectrum : Toolkit.Foundations.Probability.Concentration.IsSecondMomentSpectrum (cubeMeasure d) Φ eigen.1.1 := by
    let e : {j : ℕ // 0 < eigen.1.1 j} → H :=
      fun j => Real.sqrt (eigen.1.1 j) • eigen.1.2 j
    refine ⟨eigen.2.1, e, ?_, ?_, ?_⟩
    · rw [orthonormal_iff_ite]
      intro i j
      have hij := (orthonormal_iff_ite.mp eigen.2.2.2.2.1) i j
      rw [hcoef] at hij
      simp only [e, real_inner_smul_left, inner_smul_right]
      by_cases h : i = j
      · subst j
        simp only [ite_true] at hij ⊢
        rw [← mul_assoc, ← pow_two, Real.sq_sqrt (eigen.2.1 i), hij]
      · simp only [if_neg h] at hij ⊢
        have hz : inner ℝ (eigen.1.2 i) (eigen.1.2 j) = 0 :=
          (mul_eq_zero.mp hij).resolve_left (ne_of_gt i.2)
        rw [hz, mul_zero, mul_zero]
    · intro j
      change Toolkit.Foundations.Probability.Concentration.secondMomentOperator (cubeMeasure d) Φ
        (Real.sqrt (eigen.1.1 j) • eigen.1.2 j) = _
      unfold Toolkit.Foundations.Probability.Concentration.secondMomentOperator
      simp only [real_inner_smul_left, mul_smul]
      rw [integral_smul]
      change Real.sqrt (eigen.1.1 j) • Toolkit.Foundations.Probability.Concentration.secondMomentOperator (cubeMeasure d) Φ
        (eigen.1.2 j) = _
      rw [hC]
      exact smul_comm _ _ _
    · intro u hu
      have hz (j : ℕ) : inner ℝ (kernelL2 (cubeMeasure d) (eigen.1.2 j))
          (kernelL2 (cubeMeasure d) u) = 0 := by
        rw [hcoef]
        by_cases hj : 0 < eigen.1.1 j
        · have hh := hu ⟨j, hj⟩
          change inner ℝ (Real.sqrt (eigen.1.1 j) • eigen.1.2 j) u = 0 at hh
          rw [real_inner_smul_left] at hh
          rw [(mul_eq_zero.mp hh).resolve_left (Real.sqrt_pos.mpr hj).ne', mul_zero]
        · rw [le_antisymm (le_of_not_gt hj) (eigen.2.1 j), zero_mul]
      have hu0 : u = 0 := by
        have hh := (eigen.2.2.2.2.2.2.1 u).tsum_eq.symm
        simpa only [hz, zero_smul, tsum_zero] using hh
      subst u
      simp [Toolkit.Foundations.Probability.Concentration.secondMomentOperator]
  have hsignlaw : (spectralSignLaw N).map (fun eps i => sign (eps i)) =
      StatLean.ConcentrationInequalities.signVec N := by
    classical
    let β : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure
    have hβ (b : Bool) : β {b} = (2 : ℝ≥0∞)⁻¹ := by
      simp [β, PMF.uniformOfFintype_apply]
    have hpi : spectralSignLaw N = Measure.pi (fun _ : Fin N => β) := by
      apply Measure.ext_of_singleton
      intro eps
      rw [spectralSignLaw_singleton, Measure.pi_singleton]
      simp [hβ, ← ENNReal.inv_pow]
    have hm : Measurable sign := measurable_of_finite _
    have hmap : β.map sign = StatLean.ConcentrationInequalities.radLaw := by
      have he : ∀ᵐ b ∂β, sign b = 1 ∨ sign b = -1 :=
        Filter.Eventually.of_forall (fun b => by cases b <;> norm_num [sign])
      rw [(Measure.ae_eq_or_eq_iff_map_eq_dirac_add_dirac hm.aemeasurable
        (by norm_num : (1 : ℝ) ≠ -1)).mp he]
      have ht : sign ⁻¹' {(1 : ℝ)} = {true} := by ext b; cases b <;> norm_num [sign]
      have hf : sign ⁻¹' {(-1 : ℝ)} = {false} := by ext b; cases b <;> norm_num [sign]
      simp [ht, hf, hβ, StatLean.ConcentrationInequalities.radLaw]
    rw [hpi, Measure.pi_map_pi (fun _ => hm.aemeasurable)]
    simp only [hmap, StatLean.ConcentrationInequalities.signVec]
  have hmoment (u : H) : (∫ x, (inner ℝ u (Φ x))^2 ∂cubeMeasure d) =
      ‖kernelL2 (cubeMeasure d) u‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [spectral_kernelL2_coe kappa hk u] with x hx
    simp [hx, hrep, pow_two]
  let : IsProbabilityMeasure (sampleLaw (cubeMeasure d) N) := by
    unfold sampleLaw
    infer_instance
  let ν : Measure ((Fin N → Cube d) × (Fin N → ℝ)) := (sampleLaw (cubeMeasure d) N).prod
    (StatLean.ConcentrationInequalities.signVec N)
  let : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  let Xsample : Fin N → ((Fin N → Cube d) × (Fin N → ℝ)) → Cube d := fun i z => z.1 i
  let σ : Fin N → ((Fin N → Cube d) × (Fin N → ℝ)) → ℝ := fun i z => z.2 i
  have hfst : MeasurePreserving (Prod.fst : ((Fin N → Cube d) × (Fin N → ℝ)) → (Fin N → Cube d)) ν
      (sampleLaw (cubeMeasure d) N) := measurePreserving_fst
  have hsnd : MeasurePreserving (Prod.snd : ((Fin N → Cube d) × (Fin N → ℝ)) → (Fin N → ℝ)) ν
      (StatLean.ConcentrationInequalities.signVec N) := measurePreserving_snd
  have hX (i : Fin N) : ν.map (Xsample i) = cubeMeasure d :=
    ((measurePreserving_eval (fun _ : Fin N => cubeMeasure d) i).comp hfst).map_eq
  have hσ (i : Fin N) : ν.map (σ i) = StatLean.ConcentrationInequalities.radLaw :=
    ((StatLean.ConcentrationInequalities.measurePreserving_eval_signVec N i).comp hsnd).map_eq
  have hXi : ProbabilityTheory.iIndepFun Xsample ν := by
    apply (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map (fun i => (by fun_prop : Measurable (Xsample i)).aemeasurable)).2
    simp only [hX]
    exact hfst.map_eq
  have hσi : ProbabilityTheory.iIndepFun σ ν := by
    apply (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map (fun i => (by fun_prop : Measurable (σ i)).aemeasurable)).2
    simp only [hσ]
    exact hsnd.map_eq
  have hrad := Toolkit.Foundations.Probability.Concentration.rademacher_average_le_spectral_sum (cubeMeasure d) Φ hΦ hb
    eigen.1.1 hspectrum (R := 2*R) (ρ := rho) (by positivity) hrho.le ν N Xsample σ
    ⟨fun i => by fun_prop, hXi, hX⟩
    ⟨fun i => by fun_prop, hσi, hσ, ProbabilityTheory.indepFun_prod measurable_id measurable_id⟩
  let T : ((Fin N → Cube d) × (Fin N → ℝ)) → ℝ := fun z => Toolkit.Foundations.Probability.Concentration.localizedHilbertSupport (cubeMeasure d) Φ (2*R) rho
    ((N : ℝ)⁻¹ • ∑ i, z.2 i • Φ (z.1 i))
  have hTm : Measurable T :=
    Toolkit.Foundations.Probability.Concentration.measurable_localizedHilbertSupport_signed_sum _ Φ hΦ (by positivity) rho N
  have hTi : Integrable T ν :=
    Toolkit.Foundations.Probability.Concentration.integrable_localizedHilbertSupport_signed_sum _ Φ hΦ hb (by positivity) rho N
  have hTpos (z : ((Fin N → Cube d) × (Fin N → ℝ))) : 0 ≤ T z :=
    (Toolkit.Foundations.Probability.Concentration.localizedHilbertSupport_bounds _ Φ (by positivity) rho _).1
  have hsup (s : Fin N → Cube d) (eps : Fin N → Bool) :
      signedSupremum (ballRademacherLocalization (cubeMeasure d) R center rho hrho) s eps ≤
        ENNReal.ofReal (T (s, fun i => sign (eps i))) := by
    apply iSup_le
    intro u
    obtain ⟨f, heq, hH, hL⟩ := spectral_localization_difference R center rho hrho u.1 u.2
    have hp : f ∈ Toolkit.Foundations.Probability.Concentration.localizedHilbertParameters (cubeMeasure d) Φ (2*R) rho := by
      refine ⟨hH, ?_⟩
      rw [hmoment]
      have hr := kernel_measurable_memLp H kappa hk f 2
      have hm : MemLp (fun x => f x) 2 (cubeMeasure d) := ⟨hr.1.aestronglyMeasurable, hr.2⟩
      have hn : ‖kernelL2 (cubeMeasure d) f‖ ≤ rho := by
        rw [kernelL2, dif_pos hm, Lp.norm_toLp]
        exact ENNReal.toReal_le_of_le_ofReal hrho.le hL
      nlinarith [norm_nonneg (kernelL2 (cubeMeasure d) f)]
    apply ENNReal.ofReal_le_ofReal
    rw [← heq]
    have hbounded : BddAbove (Set.range (fun v : Toolkit.Foundations.Probability.Concentration.localizedHilbertParameters
        (cubeMeasure d) Φ (2*R) rho => |inner ℝ v.val
          ((N : ℝ)⁻¹ • ∑ i, sign (eps i) • Φ (s i))|)) := by
      refine ⟨(2*R) * ‖(N : ℝ)⁻¹ • ∑ i, sign (eps i) • Φ (s i)‖, ?_⟩
      rintro _ ⟨v, rfl⟩
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right v.property.1 (norm_nonneg _))
    have hh := le_ciSup hbounded (⟨f, hp⟩ : Toolkit.Foundations.Probability.Concentration.localizedHilbertParameters (cubeMeasure d) Φ (2*R) rho)
    simpa only [T, Toolkit.Foundations.Probability.Concentration.localizedHilbertSupport, inner_smul_right, inner_sum, hrep] using hh
  have hdom : (∫⁻ s, ∑ eps : Fin N → Bool,
      signedSupremum (ballRademacherLocalization (cubeMeasure d) R center rho hrho)
        s eps / (2 : ℝ≥0∞)^N ∂sampleLaw (cubeMeasure d) N) ≤
      ENNReal.ofReal (∫ z, T z ∂ν) := by
    calc
      _ = ∫⁻ s, ∫⁻ eps,
          signedSupremum (ballRademacherLocalization (cubeMeasure d) R center rho hrho)
            s eps ∂spectralSignLaw N ∂sampleLaw (cubeMeasure d) N := by
        simp_rw [spectralSignLaw_lintegral]
      _ ≤ ∫⁻ s, ∫⁻ eps, ENNReal.ofReal (T (s, fun i => sign (eps i)))
          ∂spectralSignLaw N ∂sampleLaw (cubeMeasure d) N :=
        lintegral_mono (fun s => lintegral_mono (hsup s))
      _ = ∫⁻ s, ∫⁻ r, ENNReal.ofReal (T (s,r))
          ∂StatLean.ConcentrationInequalities.signVec N ∂sampleLaw (cubeMeasure d) N := by
        apply lintegral_congr
        intro s
        rw [← hsignlaw, lintegral_map]
        · exact ENNReal.measurable_ofReal.comp (hTm.comp (measurable_const.prodMk measurable_id))
        · exact measurable_pi_lambda _ (fun i => (measurable_of_finite sign).comp (measurable_pi_apply i))
      _ = ∫⁻ z, ENNReal.ofReal (T z) ∂ν :=
        (lintegral_prod _ (ENNReal.measurable_ofReal.comp hTm).aemeasurable).symm
      _ = _ := (ofReal_integral_eq_lintegral_ofReal hTi (Filter.Eventually.of_forall hTpos)).symm
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdom
  rw [ENNReal.toReal_ofReal (integral_nonneg hTpos)] at hreal
  change rademacherAverage _ _ _ ≤ _ at hreal
  refine hreal.trans (hrad.trans_eq ?_)
  simp_rw [show (2*R)^2 = 4*R^2 by ring]
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  dsimp only [mercer_system]
  ring
end Papers.CateLrNov22.Prior
