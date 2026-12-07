module
public import Papers.CateLrNov22.Prior.Helpers.ProcessDefinitions
public import Papers.CateLrNov22.Prior.Helpers.SpectralMoments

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
  let a : ℕ → ℝ := fun j => min (rho^2) (4*R^2*eigen.1.1 j)
  let phi : ℕ → Cube d → ℝ := fun j x => eigen.1.2 j x
  have ha (j : ℕ) : 0 ≤ a j :=
    le_min (sq_nonneg _) (mul_nonneg (by positivity) (eigen.2.1 j))
  have hsum : Summable a := Summable.of_nonneg_of_le ha
    (fun j => min_le_right _ _) ((spectral_eigenvalues_summable kappa hk eigen).mul_left _)
  have hreg (j : ℕ) := kernel_measurable_memLp H kappa hk (eigen.1.2 j) 2
  have hm (j : ℕ) : Measurable (phi j) := (hreg j).1
  have hp (j : ℕ) : MemLp (phi j) 2 (cubeMeasure d) :=
    ⟨(hm j).aestronglyMeasurable, (hreg j).2⟩
  have hu (j : ℕ) : (∫ x, phi j x^2 ∂cubeMeasure d) ≤ 1 := by
    change (∫ x, (eigen.1.2 j x)^2 ∂cubeMeasure d) ≤ 1
    rw [spectral_eigenfunction_second_moment kappa hk eigen]
    split_ifs <;> norm_num
  have hdom : (∫⁻ s, ∑ eps : Fin N → Bool,
      signedSupremum (ballRademacherLocalization (cubeMeasure d) R center rho hrho)
        s eps / (2 : ℝ≥0∞)^N ∂sampleLaw (cubeMeasure d) N) ≤
      (∫⁻ s, ∫⁻ eps, (ENNReal.ofReal 2 * spectralScore a phi N s eps)^(1/2 : ℝ)
        ∂spectralSignLaw N ∂sampleLaw (cubeMeasure d) N) := by
    apply lintegral_mono
    intro s
    dsimp only
    rw [spectralSignLaw_lintegral]
    apply Finset.sum_le_sum
    intro eps _
    exact mul_le_mul_left (mercer_signedSupremum_bound kappa R hk eigen hR center
      rho hrho N s eps) _
  have hbound := hdom.trans (spectralScore_root_moment_le (cubeMeasure d)
    a ha phi hm hp hu N)
  have hconvert : (ENNReal.ofReal 2 * ENNReal.ofReal ((N : ℝ)⁻¹) *
      ∑' j, ENNReal.ofReal (a j))^(1/2 : ℝ) =
      ENNReal.ofReal (Real.sqrt 2 * Real.sqrt ((∑' j, a j)/(N : ℝ))) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg ha hsum,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ)⁻¹),
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by positivity) (tsum_nonneg ha))
        (by norm_num)]
    congr 1
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rw [hconvert] at hbound
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hreal
  exact hreal
end Papers.CateLrNov22.Prior
