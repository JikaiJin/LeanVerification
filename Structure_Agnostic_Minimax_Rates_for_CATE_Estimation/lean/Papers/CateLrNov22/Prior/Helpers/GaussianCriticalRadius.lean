module
public import Papers.CateLrNov22.Prior.Helpers.PolynomialCriticalRadius
public import Papers.CateLrNov22.Prior.Helpers.GaussianSpectralTail

/-! Gaussian cutoff budgets and scalar critical-radius comparison. The constants
are fixed before the sample size and confidence level. Numerical proof bodies are
adapted from the preserved GaussianCriticalRadius source. -/

@[expose] public section

namespace Papers.CateLrNov22.Prior.GaussianCriticalRadius

open scoped BigOperators

noncomputable section

/-- For [a profile multiplier C₀](hyp:C₀), [a spectral head budget B](hyp:B), and
[a spectral tail budget T](hyp:T), [the quadratic-bound constant](goal) is
$1 + 2 C₀^2 B + 8 C₀^2 T$. -/
def quadraticConstant (C₀ B T : ℝ) : ℝ := 1 + 2 * C₀ ^ 2 * B + 8 * C₀ ^ 2 * T

/-- If [the head budget B is nonnegative](hyp:hB) and [the tail budget T is
nonnegative](hyp:hT), then [the quadratic-bound constant D is at least one and satisfies
$C₀^2(BD + 4T) \le D^2$](goal). -/
theorem quadraticConstant_bounds (C₀ B T : ℝ) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    1 ≤ quadraticConstant C₀ B T ∧
      C₀ ^ 2 * (B * quadraticConstant C₀ B T + 4 * T) ≤
        quadraticConstant C₀ B T ^ 2 := by
  let D := quadraticConstant C₀ B T
  have hD : 1 ≤ D := by
    dsimp [D, quadraticConstant]
    nlinarith [mul_nonneg (sq_nonneg C₀) hB, mul_nonneg (sq_nonneg C₀) hT]
  have hDB : 2 * C₀ ^ 2 * B ≤ D := by
    dsimp [D, quadraticConstant]
    nlinarith [mul_nonneg (sq_nonneg C₀) hB, mul_nonneg (sq_nonneg C₀) hT]
  have hDT : 8 * C₀ ^ 2 * T ≤ D := by
    dsimp [D, quadraticConstant]
    nlinarith [mul_nonneg (sq_nonneg C₀) hB, mul_nonneg (sq_nonneg C₀) hT]
  have hDsq : D ≤ D ^ 2 := by nlinarith only [hD]
  have hBD := mul_le_mul_of_nonneg_right hDB (le_trans zero_le_one hD)
  have hTsq := hDT.trans hDsq
  refine ⟨hD, ?_⟩
  change C₀ ^ 2 * (B * D + 4 * T) ≤ D ^ 2
  nlinarith only [hBD, hTsq]

/-- Suppose [the spectral weights are nonnegative](hyp:hw) and [summable](hyp:hs),
[the radius R is positive](hyp:hR), [the profile multiplier C₀ is positive](hyp:hC₀),
[the head budget B is nonnegative](hyp:hB), [the tail budget T is nonnegative](hyp:hT),
[the scale L is at least one](hyp:hL), and [the sample size n is positive](hyp:hn).
If [the cutoff N is at most BL](hyp:hhead) and [n times R squared times the sum of
weights from N onward is at most T](hyp:htail), then [the square root of DL/n is an
admissible critical radius, where D is the quadratic-bound constant for C₀, B and T](goal). -/
theorem candidate_admissible (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : Summable w)
    (R C₀ B T L : ℝ) (n N : ℕ) (hR : 0 < R) (hC₀ : 0 < C₀)
    (hB : 0 ≤ B) (hT : 0 ≤ T) (hL : 1 ≤ L) (hn : 0 < n)
    (hhead : (N : ℝ) ≤ B * L)
    (htail : (n : ℝ) * R ^ 2 * (∑' k : ℕ, w (N + k)) ≤ T) :
    Real.sqrt (quadraticConstant C₀ B T * (L / n)) ∈
      ScalarCriticalRadius.admissible w R C₀ n := by
  let D := quadraticConstant C₀ B T
  let U := L / (n : ℝ)
  let r := Real.sqrt (D * U)
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hDU := quadraticConstant_bounds C₀ B T hB hT
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one hDU.1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hU : 0 < U := div_pos hLpos hnreal
  have hr : 0 < r := Real.sqrt_pos.2 (mul_pos hD hU)
  have hr2 : r ^ 2 = D * U := Real.sq_sqrt (mul_pos hD hU).le
  have hNnorm : (n : ℝ)⁻¹ * N ≤ B * U := by
    have h := div_le_div_of_nonneg_right hhead hnreal.le
    simpa only [U, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  have hinv : (n : ℝ)⁻¹ ≤ U := by
    have h := div_le_div_of_nonneg_right hL hnreal.le
    simpa only [U, one_div] using h
  have htn : R ^ 2 * (∑' k : ℕ, w (N + k)) ≤ T / n := by
    apply (le_div_iff₀ hnreal).2
    nlinarith only [htail]
  have htailnorm : (n : ℝ)⁻¹ * (R ^ 2 * ∑' k : ℕ, w (N + k)) ≤ T * U ^ 2 := by
    calc
      _ ≤ (n : ℝ)⁻¹ * (T / n) := mul_le_mul_of_nonneg_left htn (inv_nonneg.2 hnreal.le)
      _ = T * ((n : ℝ)⁻¹) ^ 2 := by rw [div_eq_mul_inv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (inv_nonneg.2 hnreal.le) hU.le).2 hinv) hT
  have hheadnorm : (n : ℝ)⁻¹ * N * r ^ 2 ≤ B * D * U ^ 2 := by
    rw [hr2]
    have h := mul_le_mul_of_nonneg_right hNnorm (mul_pos hD hU).le
    nlinarith only [h]
  have hcut := PolynomialCriticalRadius.cutoff_split w hw hs R r N
  have hS : (n : ℝ)⁻¹ * ScalarCriticalRadius.cutoffSum w R r ≤ (B * D + 4 * T) * U ^ 2 := by
    calc
      _ ≤ (n : ℝ)⁻¹ * ((N : ℝ) * r ^ 2 + 4 * R ^ 2 * ∑' k : ℕ, w (N + k)) :=
        mul_le_mul_of_nonneg_left hcut (inv_nonneg.2 hnreal.le)
      _ = (n : ℝ)⁻¹ * N * r ^ 2 + 4 * ((n : ℝ)⁻¹ * (R ^ 2 * ∑' k : ℕ, w (N + k))) := by ring
      _ ≤ B * D * U ^ 2 + 4 * (T * U ^ 2) :=
        add_le_add hheadnorm (mul_le_mul_of_nonneg_left htailnorm (by norm_num))
      _ = _ := by ring
  have hprof : ScalarCriticalRadius.profile w R C₀ n r ^ 2 =
      C₀ ^ 2 * ((n : ℝ)⁻¹ * ScalarCriticalRadius.cutoffSum w R r) := by
    rw [ScalarCriticalRadius.profile, mul_pow, Real.sq_sqrt
      (mul_nonneg (inv_nonneg.2 hnreal.le) (show 0 ≤ ScalarCriticalRadius.cutoffSum w R r from
        tsum_nonneg (ScalarCriticalRadius.cutoff_nonneg w hw R r)))]
  refine ⟨hr, ?_⟩
  apply (sq_le_sq₀ (mul_nonneg hC₀.le (Real.sqrt_nonneg _)) (sq_nonneg r)).1
  change ScalarCriticalRadius.profile w R C₀ n r ^ 2 ≤ (r ^ 2) ^ 2
  rw [hprof, hr2]
  calc
    _ ≤ C₀ ^ 2 * ((B * D + 4 * T) * U ^ 2) :=
      mul_le_mul_of_nonneg_left hS (sq_nonneg _)
    _ = (C₀ ^ 2 * (B * D + 4 * T)) * U ^ 2 := by ring
    _ ≤ D ^ 2 * U ^ 2 := mul_le_mul_of_nonneg_right hDU.2 (sq_nonneg U)
    _ = _ := by ring

/-- If [D is nonnegative](hyp:hD), [C₀ is nonnegative](hyp:hC₀), [L is
nonnegative](hyp:hL), [Q is nonnegative](hyp:hQ), [the sample size n is positive](hyp:hn),
and [the squared radius is at most DL/n](hyp:hρ), then [adding the confidence term
$\sqrt{C₀ Q/n}$ to the radius gives a squared value at most
$(2D + 2C₀)(L/n + Q/n)$](goal). -/
theorem confidence_bound (ρ D C₀ L Q : ℝ) (n : ℕ)
    (hD : 0 ≤ D) (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L) (hQ : 0 ≤ Q) (hn : 0 < n)
    (hρ : ρ ^ 2 ≤ D * L / n) :
    (ρ + Real.sqrt (C₀ * Q / n)) ^ 2 ≤ (2 * D + 2 * C₀) * (L / n + Q / n) := by
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hx := Real.sq_sqrt (div_nonneg (mul_nonneg hC₀ hQ) hnreal.le)
  have hdiff := sq_nonneg (ρ - Real.sqrt (C₀ * Q / n))
  have hsum : (ρ + Real.sqrt (C₀ * Q / n)) ^ 2 ≤ 2 * ρ ^ 2 + 2 * (C₀ * Q / n) := by
    nlinarith only [hx, hdiff]
  calc
    _ ≤ 2 * ρ ^ 2 + 2 * (C₀ * Q / n) := hsum
    _ ≤ 2 * (D * L / n) + 2 * (C₀ * Q / n) :=
      add_le_add (mul_le_mul_of_nonneg_left hρ (show (0 : ℝ) ≤ 2 by norm_num)) le_rfl
    _ ≤ _ := by
      have h1 := mul_nonneg hD (div_nonneg hQ hnreal.le)
      have h2 := mul_nonneg hC₀ (div_nonneg hL hnreal.le)
      apply sub_nonneg.mp
      have he : (2 * D + 2 * C₀) * (L / n + Q / n) -
          (2 * (D * L / n) + 2 * (C₀ * Q / n)) =
          2 * (D * (Q / n) + C₀ * (L / n)) := by ring
      rw [he]
      exact mul_nonneg (by norm_num) (add_nonneg h1 h2)

open GaussianSpectralTail GaussianLogScale

/-- Suppose [the dimension d is positive](hyp:hd), [the spectral weights are summable](hyp:hs),
[C is positive](hyp:hC), [c is positive](hyp:hc), and [for every index j ≥ 1 the
weight is at most C exp(−c (j+1)^(1/d) log(e+j+1))](hyp:hcap).
Then [there are positive constants B and T such that, for every z ≥ 1, a cutoff N
retains at most B times the d-th power of 1 + log(e+z)/log(e+log(e+z)),
while z times the sum of weights from N onward is at most T](goal). -/
theorem spectral_cutoff_budgets (d : ℕ) (hd : 0 < d)
    (w : ℕ → ℝ) (hs : Summable w) (C c : ℝ) (hC : 0 < C) (hc : 0 < c)
    (hcap : ∀ j : ℕ, 1 ≤ j → w j ≤ C * Real.exp (-c * indexGrowth d (j+1))) :
    ∃ B > 0, ∃ T > 0, ∀ z : ℝ, 1 ≤ z →
      ∃ N : ℕ, (N : ℝ) ≤ B * gauss_scale z ^ d ∧
        z * (∑' k : ℕ, w (N+k)) ≤ T := by
  let Btail := C * stretchedMass d (c/2)
  have hBtail : 0 < Btail :=
    mul_pos hC (stretchedMass_pos d hd (c/2) (by positivity))
  have htail (m : ℕ) : (∑' k : ℕ, w ((m+1)^d+k)) ≤
      Btail * Real.exp (-(c/2) * GaussianScalarTail.growth m) := by
    apply (spectral_tail_bound d hd w hs C c hC hc hcap ((m+1)^d)
      (Nat.one_le_pow d (m+1) (by omega))).trans
    apply mul_le_mul_of_nonneg_left _ hBtail.le
    apply Real.exp_le_exp.mpr
    nlinarith [rank_indexGrowth_ge d hd m]
  obtain ⟨A, hA, Ttail, hTtail, htrunc⟩ := exists_truncation_scale d (by positivity : 0 < c/2)
  have hApos : 0 < A+2 := by linarith
  refine ⟨(A+2)^d, pow_pos hApos _, Btail*Ttail, mul_pos hBtail hTtail, ?_⟩
  intro z hz
  let m : ℕ := ⌈A * gauss_scale z⌉₊
  let N : ℕ := (m+1)^d
  have hz0 : 0 ≤ z := zero_le_one.trans hz
  have hhead : (N : ℝ) ≤ (A+2)^d * gauss_scale z^d := by
    simpa only [N, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using
      (ceil_scale_pow_le d hA hz0)
  have hp : (1 : ℝ) ≤ ((m : ℝ)+1)^d := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
  let e : ℝ := Real.exp (-(c/2) * GaussianScalarTail.growth m)
  have he : 0 ≤ e := (Real.exp_pos _).le
  have htr : z * ((m : ℝ)+1)^d * e ≤ Ttail := by
    simpa only [e, GaussianScalarTail.growth, mul_assoc] using htrunc z hz
  have hsmall : z*e ≤ Ttail := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hz0) he
    simpa only [mul_one] using h.trans htr
  refine ⟨N, hhead, ?_⟩
  calc
    _ ≤ z*(Btail*e) := mul_le_mul_of_nonneg_left (htail m) hz0
    _ = Btail*(z*e) := by ring
    _ ≤ Btail*Ttail := mul_le_mul_of_nonneg_left hsmall hBtail.le

/-- Suppose [the spectral weights are nonnegative](hyp:hw) and [summable](hyp:hs),
[R is positive](hyp:hR), [C₀ is positive](hyp:hC₀), [B is nonnegative](hyp:hB),
[T is nonnegative](hyp:hT), [L is at least one](hyp:hL), and [n is positive](hyp:hn).
If [some cutoff N satisfies N ≤ BL and nR² times the sum of weights from N onward
is at most T](hyp:hbudget), and [ρ is the least admissible scalar critical radius](hyp:hrho),
then [ρ² is at most (1 + 2C₀²B + 8C₀²T)L/n](goal). -/
theorem least_radius_sq_le (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : Summable w)
    (R C₀ B T L : ℝ) (n : ℕ) (hR : 0 < R) (hC₀ : 0 < C₀)
    (hB : 0 ≤ B) (hT : 0 ≤ T) (hL : 1 ≤ L) (hn : 0 < n)
    (hbudget : ∃ N : ℕ, (N : ℝ) ≤ B*L ∧
      (n : ℝ)*R^2*(∑' k : ℕ, w (N+k)) ≤ T)
    (rho : ℝ) (hrho : IsLeast (ScalarCriticalRadius.admissible w R C₀ n) rho) :
    rho^2 ≤ quadraticConstant C₀ B T * L / n := by
  obtain ⟨N, hhead, htail⟩ := hbudget
  have hcand := candidate_admissible w hw hs R C₀ B T L n N
    hR hC₀ hB hT hL hn hhead htail
  have hD : 0 ≤ quadraticConstant C₀ B T :=
    zero_le_one.trans (quadraticConstant_bounds C₀ B T hB hT).1
  have hrad : 0 ≤ quadraticConstant C₀ B T * (L/n) := by positivity
  have hsq := (sq_le_sq₀ hrho.1.1.le (Real.sqrt_nonneg _)).2 (hrho.2 hcand)
  rw [Real.sq_sqrt hrad] at hsq
  simpa only [mul_div_assoc] using hsq

/-- For [a positive radius R](hyp:hR), [there is a positive integer sample threshold
such that nR² is at least one for every sample size n above that threshold](goal). -/
theorem exists_sample_threshold (R : ℝ) (hR : 0 < R) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n → 1 ≤ (n : ℝ) * R ^ 2 := by
  let n₀ : ℕ := ⌈max 1 (1 / R ^ 2)⌉₊
  have hn₀ : 1 ≤ n₀ := Nat.one_le_ceil_iff.mpr
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hfrac : 1 / R ^ 2 ≤ (n₀ : ℝ) :=
    (le_max_right _ _).trans (Nat.le_ceil _)
  refine ⟨n₀, by omega, ?_⟩
  intro n hn
  have hcast : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
  exact (div_le_iff₀ (sq_pos_of_pos hR)).1 (hfrac.trans hcast)

end
end Papers.CateLrNov22.Prior.GaussianCriticalRadius
