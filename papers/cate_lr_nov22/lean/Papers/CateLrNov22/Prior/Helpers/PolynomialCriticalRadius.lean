module
public import Papers.CateLrNov22.Prior.Helpers.ScalarCriticalRadius
public import Papers.CateLrNov22.Prior.Helpers.InterpolationNumeric

/-! Polynomial spectral cutoff and critical-radius estimates. Adapted locally from
 the preserved numerical proof; the integral tail and cutoff optimization are
 supplied by the current paper's interpolation lemmas. -/

@[expose] public section

namespace Papers.CateLrNov22.Prior.PolynomialCriticalRadius
open scoped BigOperators
noncomputable section

/-- For [a sequence of spectral weights](hyp:w) that [is nonnegative](hyp:hw)
and [summable](hyp:hs), with [an RKHS radius R](hyp:R), [a localization radius r](hyp:r),
and [a truncation index N](hyp:N), [the sum of the minima of r squared and four
times R squared times each weight is at most N times r squared plus four times
R squared times the sum of weights from index N onward](goal). -/
theorem cutoff_split (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : Summable w)
    (R r : ℝ) (N : ℕ) :
    ScalarCriticalRadius.cutoffSum w R r ≤
      (N : ℝ) * r ^ 2 + 4 * R ^ 2 * ∑' k : ℕ, w (N + k) := by
  have hcut := ScalarCriticalRadius.cutoff_summable w hw hs R r
  have hsplit := hcut.sum_add_tsum_nat_add N
  have hhead : (∑ j ∈ Finset.range N, min (r ^ 2) (4 * R ^ 2 * w j)) ≤
      (N : ℝ) * r ^ 2 := by
    calc
      _ ≤ ∑ _j ∈ Finset.range N, r ^ 2 := Finset.sum_le_sum (fun _ _ => min_le_left _ _)
      _ = _ := by simp
  have htail : (∑' k : ℕ, min (r ^ 2) (4 * R ^ 2 * w (N + k))) ≤
      4 * R ^ 2 * ∑' k : ℕ, w (N + k) := by
    have hwN : Summable (fun k : ℕ => w (N + k)) := by
      simpa only [Nat.add_comm] using (summable_nat_add_iff N).2 hs
    have hcN : Summable (fun k : ℕ => min (r ^ 2) (4 * R ^ 2 * w (N + k))) := by
      simpa only [Nat.add_comm] using (summable_nat_add_iff N).2 hcut
    calc
      _ ≤ ∑' k : ℕ, 4 * R ^ 2 * w (N + k) :=
        Summable.tsum_le_tsum (fun _ => min_le_right _ _) hcN (hwN.mul_left _)
      _ = _ := tsum_mul_left
  unfold ScalarCriticalRadius.cutoffSum
  rw [← hsplit]
  simpa only [Nat.add_comm] using add_le_add hhead htail

/-- Suppose [the spectral weights](hyp:w) [are nonnegative](hyp:hw) and
[summable](hyp:hs), [the decay exponent p](hyp:p) [is positive](hyp:hp) and
[less than one](hyp:hp1), and [the decay constant C](hyp:C) [is nonnegative](hyp:hC),
with [weight j at most $C(j+1)^{-1/p}$](hyp:hcap). For [an RKHS radius R](hyp:R),
[a localization radius r](hyp:r), and [an integer cutoff N](hyp:N)
[of at least one](hyp:hN), [the spectral cutoff sum is at most
$Nr^2+4R^2 C N^{1-1/p}/(1-p)$](goal). -/
theorem cutoff_split_capacity (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : Summable w)
    (p C R r : ℝ) (hp : 0 < p) (hp1 : p < 1) (hC : 0 ≤ C)
    (hcap : ∀ j : ℕ, w j ≤ C * ((j + 1 : ℕ) : ℝ) ^ (-(1 / p)))
    (N : ℕ) (hN : 1 ≤ N) :
    ScalarCriticalRadius.cutoffSum w R r ≤ (N : ℝ) * r ^ 2 +
      4 * R ^ 2 * (C / (1 - p) * (N : ℝ) ^ (1 - 1 / p)) := by
  exact (cutoff_split w hw hs R r N).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (PolynomialInterpolation.polynomial_sequence_tail_le w hs p C hp hp1 hC hcap N hN)
      (show 0 ≤ 4 * R ^ 2 by positivity)))

/-- Suppose [the spectral weights](hyp:w) [are nonnegative](hyp:hw) and
[summable](hyp:hs), [p](hyp:p) [is positive](hyp:hp) and [less than one](hyp:hp1),
and [C](hyp:C) [is nonnegative](hyp:hC), with [weight j bounded by
$C(j+1)^{-1/p}$](hyp:hcap). For [an RKHS radius R](hyp:R) [that is positive](hyp:hR),
[a localization radius r](hyp:r) [that is positive](hyp:hr), and
[an integer cutoff N](hyp:N) [of at least one](hyp:hN), [the square root of the
spectral cutoff sum is at most $\sqrt{N}r+R\sqrt{4CN^{1-1/p}/(1-p)}$](goal). -/
theorem sqrt_cutoff_split (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : Summable w)
    (p C R r : ℝ) (hp : 0 < p) (hp1 : p < 1) (hC : 0 ≤ C)
    (hR : 0 < R) (hr : 0 < r)
    (hcap : ∀ j : ℕ, w j ≤ C * ((j + 1 : ℕ) : ℝ) ^ (-(1 / p)))
    (N : ℕ) (hN : 1 ≤ N) :
    Real.sqrt (ScalarCriticalRadius.cutoffSum w R r) ≤ Real.sqrt (N : ℝ) * r +
      R * Real.sqrt ((4 * C / (1 - p)) * (N : ℝ) ^ (1 - 1 / p)) := by
  have hb := cutoff_split_capacity w hw hs p C R r hp hp1 hC hcap N hN
  have hD : 0 ≤ (4 * C / (1 - p)) * (N : ℝ) ^ (1 - 1 / p) := by positivity
  have hhead : (Real.sqrt (N : ℝ) * r) ^ 2 = (N : ℝ) * r ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  have htail : (R * Real.sqrt ((4 * C / (1 - p)) * (N : ℝ) ^ (1 - 1 / p))) ^ 2 =
      4 * R ^ 2 * (C / (1 - p) * (N : ℝ) ^ (1 - 1 / p)) := by
    rw [mul_pow, Real.sq_sqrt hD]
    ring
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hcross := mul_nonneg
    (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) hr.le)
    (mul_nonneg hR.le (Real.sqrt_nonneg ((4 * C / (1 - p)) * (N : ℝ) ^ (1 - 1 / p))))
  nlinarith only [hb, hhead, htail, hcross]

/-- Let [the spectral weights](hyp:w) [be nonnegative](hyp:hw) and
[summable](hyp:hs), with [exponent p](hyp:p) [positive](hyp:hp) and
[less than one](hyp:hp1), and [constant C](hyp:C) [nonnegative](hyp:hC), such that
[weight j is at most $C(j+1)^{-1/p}$](hyp:hcap). If [the RKHS radius R](hyp:R)
[is positive](hyp:hR) and [the localization radius r](hyp:r) [is positive](hyp:hr)
and [no larger than R](hyp:hrR), then [the square root of the spectral cutoff
sum is at most $(1+\sqrt{2}+\sqrt{4C/(1-p)})R^p r^{1-p}$](goal). -/
theorem sqrt_cutoff_small (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : Summable w)
    (p C R r : ℝ) (hp : 0 < p) (hp1 : p < 1) (hC : 0 ≤ C)
    (hR : 0 < R) (hr : 0 < r) (hrR : r ≤ R)
    (hcap : ∀ j : ℕ, w j ≤ C * ((j + 1 : ℕ) : ℝ) ^ (-(1 / p))) :
    Real.sqrt (ScalarCriticalRadius.cutoffSum w R r) ≤
      (1 + Real.sqrt 2 + Real.sqrt (4 * C / (1 - p))) * R ^ p * r ^ (1 - p) := by
  have hD : 0 ≤ 4 * C / (1 - p) := by positivity
  have hsplit := sqrt_cutoff_split w hw hs p C R r hp hp1 hC hR hr hcap
  have h := PolynomialInterpolation.interpolation_numeric
    (Real.sqrt (ScalarCriticalRadius.cutoffSum w R r)) R r 1 (4 * C / (1 - p)) 1 p
    hR hr (by norm_num) hD (by norm_num) hp hp1 (by simpa using hrR)
    (by simpa only [one_mul] using hsplit)
  simpa only [Real.one_rpow, max_self, mul_one, one_mul, add_assoc] using h

/-- If [a spectral weight sequence](hyp:w) [is summable](hyp:hs),
[its exponent p](hyp:p) [is positive](hyp:hp) and [less than one](hyp:hp1),
and [a nonnegative decay constant C](hyp:C,hC) satisfies [weight j at most
$C(j+1)^{-1/p}$](hyp:hcap), then [the sum of all weights is at most
$C+C/(1-p)$](goal). -/
theorem trace_capacity (w : ℕ → ℝ) (hs : Summable w) (p C : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hC : 0 ≤ C)
    (hcap : ∀ j : ℕ, w j ≤ C * ((j + 1 : ℕ) : ℝ) ^ (-(1 / p))) :
    (∑' j, w j) ≤ C + C / (1 - p) := by
  have hfirst : w 0 ≤ C := by simpa using hcap 0
  have htail : (∑' k : ℕ, w (1 + k)) ≤ C / (1 - p) := by
    simpa using PolynomialInterpolation.polynomial_sequence_tail_le w hs p C hp hp1 hC hcap 1 le_rfl
  have hsplit : w 0 + (∑' k : ℕ, w (1 + k)) = ∑' j, w j := by
    simpa only [Finset.sum_range_one, Nat.add_comm] using hs.sum_add_tsum_nat_add 1
  rw [← hsplit]
  exact add_le_add hfirst htail

/-- For [a spectral exponent p](hyp:p) and [a decay constant C](hyp:C),
the [spectral cutoff bound constant](goal) is
$1+\sqrt{2}+\sqrt{4C/(1-p)}+2\sqrt{C+C/(1-p)}$. -/
def cutoffConstant (p C : ℝ) : ℝ :=
  1 + Real.sqrt 2 + Real.sqrt (4 * C / (1 - p)) +
    2 * Real.sqrt (C + C / (1 - p))

/-- For [any real exponent p](hyp:p) and [any real constant C](hyp:C),
[the spectral cutoff bound constant is strictly positive](goal). -/
theorem cutoffConstant_pos (p C : ℝ) : 0 < cutoffConstant p C := by
  unfold cutoffConstant
  positivity

/-- For [nonnegative](hyp:hw), [summable](hyp:hs) [spectral weights](hyp:w),
assume [the exponent p](hyp:p) [is positive](hyp:hp) and [less than one](hyp:hp1),
[the constant C](hyp:C) [is nonnegative](hyp:hC), and [weight j is at most
$C(j+1)^{-1/p}$](hyp:hcap). For [a positive RKHS radius R](hyp:R,hR) and
[a positive localization radius r](hyp:r,hr), [the square root of the spectral
cutoff sum is at most the spectral cutoff bound constant times $R^p r^{1-p}$](goal). -/
theorem sqrt_cutoff_bound (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : Summable w)
    (p C R r : ℝ) (hp : 0 < p) (hp1 : p < 1) (hC : 0 ≤ C)
    (hR : 0 < R) (hr : 0 < r)
    (hcap : ∀ j : ℕ, w j ≤ C * ((j + 1 : ℕ) : ℝ) ^ (-(1 / p))) :
    Real.sqrt (ScalarCriticalRadius.cutoffSum w R r) ≤
      cutoffConstant p C * R ^ p * r ^ (1 - p) := by
  have hT : 0 ≤ R ^ p * r ^ (1 - p) := by positivity
  by_cases hrR : r ≤ R
  · have hb := sqrt_cutoff_small w hw hs p C R r hp hp1 hC hR hr hrR hcap
    apply hb.trans
    have hc : 1 + Real.sqrt 2 + Real.sqrt (4 * C / (1 - p)) ≤ cutoffConstant p C := by
      unfold cutoffConstant
      nlinarith [Real.sqrt_nonneg (C + C / (1 - p))]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hc hT
  · have hRr : R ≤ r := le_of_not_ge hrR
    have hE : 0 ≤ C + C / (1 - p) := by positivity
    have htrace := (ScalarCriticalRadius.cutoffSum_le_trace w hw hs R r).trans
      (mul_le_mul_of_nonneg_left (trace_capacity w hs p C hp hp1 hC hcap)
        (show 0 ≤ 4 * R ^ 2 by positivity))
    have hsqrt : Real.sqrt (ScalarCriticalRadius.cutoffSum w R r) ≤
        2 * R * Real.sqrt (C + C / (1 - p)) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, mul_pow, Real.sq_sqrt hE]
      nlinarith only [htrace]
    have hhom : R ≤ R ^ p * r ^ (1 - p) := by
      calc
        R = R ^ p * R ^ (1 - p) := by
          rw [← Real.rpow_add hR, show p + (1 - p) = (1 : ℝ) by ring, Real.rpow_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hR.le hRr (by linarith)) (Real.rpow_nonneg hR.le _)
    calc
      _ ≤ 2 * R * Real.sqrt (C + C / (1 - p)) := hsqrt
      _ ≤ (2 * Real.sqrt (C + C / (1 - p))) * (R ^ p * r ^ (1 - p)) := by
        have hm := mul_le_mul_of_nonneg_left hhom
          (show 0 ≤ 2 * Real.sqrt (C + C / (1 - p)) by positivity)
        nlinarith only [hm]
      _ ≤ _ := by
        have hc : 2 * Real.sqrt (C + C / (1 - p)) ≤ cutoffConstant p C := by
          unfold cutoffConstant
          nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg (4 * C / (1 - p))]
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hc hT

/-- Let [the spectral weights](hyp:w) [be nonnegative](hyp:hw) and
[summable](hyp:hs), with [exponent p](hyp:p) [positive](hyp:hp) and
[less than one](hyp:hp1), [constant C](hyp:C) [nonnegative](hyp:hC), and
[weight j bounded by $C(j+1)^{-1/p}$](hyp:hcap). For [a nonnegative profile
multiplier C₀](hyp:C₀,hC₀), [a positive RKHS radius R](hyp:R,hR),
[a positive localization radius r](hyp:r,hr), and [a sample size n](hyp:n),
[the critical-radius profile at r is at most C₀ times the spectral cutoff bound
constant times $R^p r^{1-p}/\sqrt{n}$](goal). -/
theorem profile_bound (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : Summable w)
    (p C R r C₀ : ℝ) (n : ℕ) (hp : 0 < p) (hp1 : p < 1)
    (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hR : 0 < R) (hr : 0 < r)
    (hcap : ∀ j : ℕ, w j ≤ C * ((j + 1 : ℕ) : ℝ) ^ (-(1 / p))) :
    ScalarCriticalRadius.profile w R C₀ n r ≤
      (C₀ * cutoffConstant p C * R ^ p * Real.sqrt ((n : ℝ)⁻¹)) * r ^ (1 - p) := by
  have hb := sqrt_cutoff_bound w hw hs p C R r hp hp1 hC hR hr hcap
  unfold ScalarCriticalRadius.profile
  rw [Real.sqrt_mul (by positivity : 0 ≤ (n : ℝ)⁻¹)]
  have h := mul_le_mul_of_nonneg_left hb
    (mul_nonneg hC₀ (Real.sqrt_nonneg ((n : ℝ)⁻¹)))
  nlinarith only [h]

/-- For [a spectral exponent p](hyp:p), [a decay constant C](hyp:C),
[an RKHS radius R](hyp:R), [a profile multiplier C₀](hyp:C₀), and
[a sample size n](hyp:n), the [candidate critical radius](goal) is
the product of C₀, the spectral cutoff bound constant, $R^p$, and the square root
of the reciprocal sample size, raised to the power $1/(1+p)$. -/
def candidate (p C R C₀ : ℝ) (n : ℕ) : ℝ :=
  (C₀ * cutoffConstant p C * R ^ p * Real.sqrt ((n : ℝ)⁻¹)) ^ (1 / (1 + p))

/-- For [any spectral exponent p](hyp:p) and [decay constant C](hyp:C),
if [the profile multiplier C₀](hyp:C₀) [is positive](hyp:hC₀),
[the RKHS radius R](hyp:R) [is positive](hyp:hR), and [the sample size n](hyp:n)
[is positive](hyp:hn), then [the candidate critical radius is positive](goal). -/
theorem candidate_pos (p C R C₀ : ℝ) (n : ℕ)
    (hC₀ : 0 < C₀) (hR : 0 < R) (hn : 0 < n) : 0 < candidate p C R C₀ n := by
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold candidate
  exact Real.rpow_pos_of_pos
    (mul_pos (mul_pos (mul_pos hC₀ (cutoffConstant_pos p C))
      (Real.rpow_pos_of_pos hR _)) (Real.sqrt_pos.2 (inv_pos.2 hnreal))) _

/-- With [a positive spectral exponent p](hyp:p,hp) and [a decay constant C](hyp:C),
if [the profile multiplier C₀](hyp:C₀) [is positive](hyp:hC₀),
[the RKHS radius R](hyp:R) [is positive](hyp:hR), and [the sample size n](hyp:n)
[is positive](hyp:hn), then [the candidate critical radius to the power $1+p$
equals C₀ times the spectral cutoff bound constant times $R^p/\sqrt{n}$](goal). -/
theorem candidate_power (p C R C₀ : ℝ) (n : ℕ) (hp : 0 < p)
    (hC₀ : 0 < C₀) (hR : 0 < R) (hn : 0 < n) :
    candidate p C R C₀ n ^ (1 + p) =
      C₀ * cutoffConstant p C * R ^ p * Real.sqrt ((n : ℝ)⁻¹) := by
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hA : 0 ≤ C₀ * cutoffConstant p C * R ^ p * Real.sqrt ((n : ℝ)⁻¹) :=
    le_of_lt (mul_pos (mul_pos (mul_pos hC₀ (cutoffConstant_pos p C))
      (Real.rpow_pos_of_pos hR _)) (Real.sqrt_pos.2 (inv_pos.2 hnreal)))
  unfold candidate
  rw [← Real.rpow_mul hA, div_mul_cancel₀ 1 (show 1 + p ≠ 0 by linarith), Real.rpow_one]

/-- Suppose [the spectral weights](hyp:w) [are nonnegative](hyp:hw) and
[summable](hyp:hs), [the exponent p](hyp:p) [is positive](hyp:hp) and
[less than one](hyp:hp1), and [the constant C](hyp:C) [is nonnegative](hyp:hC),
with [weight j at most $C(j+1)^{-1/p}$](hyp:hcap). For [a positive RKHS radius
R](hyp:R,hR), [a positive profile multiplier C₀](hyp:C₀,hC₀), and
[a positive sample size n](hyp:n,hn), [the candidate critical radius is
admissible: it is positive and its critical-radius profile is at most its square](goal). -/
theorem candidate_admissible (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : Summable w)
    (p C R C₀ : ℝ) (n : ℕ) (hp : 0 < p) (hp1 : p < 1)
    (hC : 0 ≤ C) (hC₀ : 0 < C₀) (hR : 0 < R) (hn : 0 < n)
    (hcap : ∀ j : ℕ, w j ≤ C * ((j + 1 : ℕ) : ℝ) ^ (-(1 / p))) :
    candidate p C R C₀ n ∈ ScalarCriticalRadius.admissible w R C₀ n := by
  have ht := candidate_pos p C R C₀ n hC₀ hR hn
  refine ⟨ht, ?_⟩
  have hb := profile_bound w hw hs p C R (candidate p C R C₀ n) C₀ n
    hp hp1 hC hC₀.le hR ht hcap
  have he : candidate p C R C₀ n ^ (1 + p) *
      candidate p C R C₀ n ^ (1 - p) = candidate p C R C₀ n ^ 2 := by
    rw [← Real.rpow_add ht, show (1 + p) + (1 - p) = (2 : ℝ) by ring, Real.rpow_two]
  rw [candidate_power p C R C₀ n hp hC₀ hR hn] at he
  exact hb.trans he.le

/-- For [an exponent p](hyp:p) and [a decay constant C](hyp:C), if
[the profile multiplier C₀](hyp:C₀) [is positive](hyp:hC₀),
[the RKHS radius R](hyp:R) [is positive](hyp:hR), and [the sample size n](hyp:n)
[is positive](hyp:hn), then [the squared candidate critical radius equals
the product of C₀ and the spectral cutoff bound constant to the power
$2/(1+p)$, times $R^{2p/(1+p)}n^{-1/(1+p)}$](goal). -/
theorem candidate_sq (p C R C₀ : ℝ) (n : ℕ)
    (hC₀ : 0 < C₀) (hR : 0 < R) (hn : 0 < n) :
    candidate p C R C₀ n ^ 2 =
      (C₀ * cutoffConstant p C) ^ (2 / (1 + p)) *
        R ^ (2 * p / (1 + p)) * (n : ℝ) ^ (-(1 / (1 + p))) := by
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hK := mul_pos hC₀ (cutoffConstant_pos p C)
  have hA : 0 ≤ C₀ * cutoffConstant p C * R ^ p * Real.sqrt ((n : ℝ)⁻¹) := by
    exact mul_nonneg (mul_nonneg hK.le (Real.rpow_nonneg hR.le _)) (Real.sqrt_nonneg _)
  unfold candidate
  rw [← Real.rpow_two, ← Real.rpow_mul hA]
  have he : (1 / (1 + p)) * 2 = 2 / (1 + p) := by ring
  rw [he, Real.mul_rpow (mul_nonneg hK.le (Real.rpow_nonneg hR.le _))
    (Real.sqrt_nonneg _), Real.mul_rpow hK.le (Real.rpow_nonneg hR.le _),
    ← Real.rpow_mul hR.le, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (inv_nonneg.2 hnreal.le), ← Real.rpow_neg_one,
    ← Real.rpow_mul hnreal.le]
  congr 2 <;> ring

/-- Suppose [the spectral weights](hyp:w) [are nonnegative](hyp:hw) and
[summable](hyp:hs), [the exponent p](hyp:p) [is positive](hyp:hp) and
[less than one](hyp:hp1), and [the constant C](hyp:C) [is nonnegative](hyp:hC),
with [weight j at most $C(j+1)^{-1/p}$](hyp:hcap). For [a positive RKHS radius
R](hyp:R,hR), [a positive profile multiplier C₀](hyp:C₀,hC₀), and
[a positive sample size n](hyp:n,hn), if [ρ](hyp:ρ) [is the least admissible
critical radius](hyp:hρ), then [ρ squared is at most the product of C₀ and the
spectral cutoff bound constant to the power $2/(1+p)$, times
$R^{2p/(1+p)}n^{-1/(1+p)}$](goal). -/
theorem least_radius_sq_le (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : Summable w)
    (p C R C₀ : ℝ) (n : ℕ) (hp : 0 < p) (hp1 : p < 1)
    (hC : 0 ≤ C) (hC₀ : 0 < C₀) (hR : 0 < R) (hn : 0 < n)
    (hcap : ∀ j : ℕ, w j ≤ C * ((j + 1 : ℕ) : ℝ) ^ (-(1 / p)))
    (ρ : ℝ) (hρ : IsLeast (ScalarCriticalRadius.admissible w R C₀ n) ρ) :
    ρ ^ 2 ≤ (C₀ * cutoffConstant p C) ^ (2 / (1 + p)) *
      R ^ (2 * p / (1 + p)) * (n : ℝ) ^ (-(1 / (1 + p))) := by
  have hle := hρ.2 (candidate_admissible w hw hs p C R C₀ n hp hp1 hC hC₀ hR hn hcap)
  rw [← candidate_sq p C R C₀ n hC₀ hR hn]
  exact (sq_le_sq₀ hρ.1.1.le (candidate_pos p C R C₀ n hC₀ hR hn).le).2 hle

/-- Suppose [the spectral weights](hyp:w) [are nonnegative](hyp:hw) and
[summable](hyp:hs), [the exponent p](hyp:p) [is positive](hyp:hp) and
[less than one](hyp:hp1), and [the constant C](hyp:C) [is nonnegative](hyp:hC),
with [weight j at most $C(j+1)^{-1/p}$](hyp:hcap). For [a positive RKHS radius
R](hyp:R,hR), [a positive profile multiplier C₀](hyp:C₀,hC₀), and
[a positive sample size n](hyp:n,hn), let [ρ](hyp:ρ) [be the least admissible
critical radius](hyp:hρ) and [L](hyp:L) [be nonnegative](hyp:hL). Then
[the square of $\rho+\sqrt{C₀L/n}$ is at most twice the product of C₀ and the
spectral cutoff bound constant to the power $2/(1+p)$, times
$R^{2p/(1+p)}n^{-1/(1+p)}$, plus $2C₀L/n$](goal). -/
theorem confidence_radius_sq_le (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : Summable w)
    (p C R C₀ : ℝ) (n : ℕ) (hp : 0 < p) (hp1 : p < 1)
    (hC : 0 ≤ C) (hC₀ : 0 < C₀) (hR : 0 < R) (hn : 0 < n)
    (hcap : ∀ j : ℕ, w j ≤ C * ((j + 1 : ℕ) : ℝ) ^ (-(1 / p)))
    (ρ : ℝ) (hρ : IsLeast (ScalarCriticalRadius.admissible w R C₀ n) ρ)
    (L : ℝ) (hL : 0 ≤ L) :
    (ρ + Real.sqrt (C₀ * L / n)) ^ 2 ≤
      2 * (C₀ * cutoffConstant p C) ^ (2 / (1 + p)) *
        R ^ (2 * p / (1 + p)) * (n : ℝ) ^ (-(1 / (1 + p))) + 2 * C₀ * L / n := by
  have hb := least_radius_sq_le w hw hs p C R C₀ n hp hp1 hC hC₀ hR hn hcap ρ hρ
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hx : 0 ≤ C₀ * L / n := div_nonneg (mul_nonneg hC₀.le hL) hnreal.le
  have hsqrt := Real.sq_sqrt hx
  have hdiff := sq_nonneg (ρ - Real.sqrt (C₀ * L / n))
  have hsum : (ρ + Real.sqrt (C₀ * L / n)) ^ 2 ≤ 2 * ρ ^ 2 + 2 * (C₀ * L / n) := by
    nlinarith only [hsqrt, hdiff]
  calc
    _ ≤ 2 * ρ ^ 2 + 2 * (C₀ * L / n) := hsum
    _ ≤ 2 * ((C₀ * cutoffConstant p C) ^ (2 / (1 + p)) *
        R ^ (2 * p / (1 + p)) * (n : ℝ) ^ (-(1 / (1 + p)))) + 2 * (C₀ * L / n) :=
      add_le_add (mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 2 by norm_num)) le_rfl
    _ = _ := by ring


end
end Papers.CateLrNov22.Prior.PolynomialCriticalRadius
