module
public import Papers.CateLrNov22.Prior.Helpers.Rates
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Order.Floor.Semiring

/-! Exact Gaussian log-scale comparison and cutoff estimates. Adapted from the
preserved GaussianLogScale proofs, using the current paper's scale definition. -/

@[expose] public section

namespace Papers.CateLrNov22.Prior.GaussianLogScale

open Filter Set

noncomputable section

/-- If [t is nonnegative](hyp:ht), then [log(e + t) is at least one](goal). -/
theorem one_le_log_input {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ Real.log (Real.exp 1 + t) := by
  calc
    1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos 1) (by linarith)

/-- If [t is nonnegative](hyp:ht), then [log(e + log(e + t)) is at least one](goal). -/
theorem one_le_denominator {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ Real.log (Real.exp 1 + Real.log (Real.exp 1 + t)) :=
  one_le_log_input (zero_le_one.trans (one_le_log_input ht))

/-- If [t is nonnegative](hyp:ht), then [log(e + log(e + t)) is strictly positive](goal). -/
theorem denominator_pos {t : ℝ} (ht : 0 ≤ t) :
    0 < Real.log (Real.exp 1 + Real.log (Real.exp 1 + t)) :=
  zero_lt_one.trans_le (one_le_denominator ht)

/-- If [t is nonnegative](hyp:ht), then [ℓ(t) is strictly greater than one](goal). -/
theorem one_lt_ell {t : ℝ} (ht : 0 ≤ t) : 1 < gauss_scale t := by
  unfold gauss_scale
  exact lt_add_of_pos_right 1 (div_pos
    (zero_lt_one.trans_le (one_le_log_input ht)) (denominator_pos ht))

/-- If [t is nonnegative](hyp:ht), then [ℓ(t) is at least one](goal). -/
theorem one_le_ell {t : ℝ} (ht : 0 ≤ t) : 1 ≤ gauss_scale t := (one_lt_ell ht).le

/-- If [t is nonnegative](hyp:ht), then [ℓ(t) is strictly positive](goal). -/
theorem ell_pos {t : ℝ} (ht : 0 ≤ t) : 0 < gauss_scale t :=
  zero_lt_one.trans (one_lt_ell ht)

/-- If [t is nonnegative](hyp:ht), then [ℓ(t) times log(e + log(e + t)) equals
log(e + log(e + t)) plus log(e + t)](goal). -/
theorem ell_mul_denominator {t : ℝ} (ht : 0 ≤ t) :
    gauss_scale t * Real.log (Real.exp 1 + Real.log (Real.exp 1 + t)) =
      Real.log (Real.exp 1 + Real.log (Real.exp 1 + t)) +
      Real.log (Real.exp 1 + t) := by
  unfold gauss_scale
  rw [add_mul, one_mul, div_mul_cancel₀ _ (denominator_pos ht).ne']

/-- If [t is nonnegative](hyp:ht), then [ℓ(t) is at most one plus log(e + t)](goal). -/
theorem ell_le_one_add_log {t : ℝ} (ht : 0 ≤ t) :
    gauss_scale t ≤ 1 + Real.log (Real.exp 1 + t) := by
  unfold gauss_scale
  have h := div_le_self (zero_le_one.trans (one_le_log_input ht)) (one_le_denominator ht)
  linarith

/-- If [t is nonnegative](hyp:ht), then [ℓ(t) is at most twice log(e + t)](goal). -/
theorem ell_le_two_log {t : ℝ} (ht : 0 ≤ t) :
    gauss_scale t ≤ 2 * Real.log (Real.exp 1 + t) := by
  have h := ell_le_one_add_log ht
  have h1 := one_le_log_input ht
  linarith

/-- For [a real input t](hyp:t), [the growth function](goal) is
ℓ(t) times log(e + ℓ(t)). -/
def scaleGrowth (t : ℝ) : ℝ := gauss_scale t * Real.log (Real.exp 1 + gauss_scale t)

/-- If [t is nonnegative](hyp:ht), then [log(e + log(e + t)) is at most
twice log(e + t)](goal). -/
theorem denominator_le_two_log {t : ℝ} (ht : 0 ≤ t) :
    Real.log (Real.exp 1 + Real.log (Real.exp 1 + t)) ≤
      2 * Real.log (Real.exp 1 + t) := by
  let u := Real.log (Real.exp 1 + t)
  have hu : 1 ≤ u := one_le_log_input ht
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have h := Real.log_le_log (by positivity : 0 < Real.exp 1 + u)
    (show Real.exp 1 + u ≤ Real.exp 1 * (1+u) by nlinarith)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at h
  have h' := Real.log_le_sub_one_of_pos (by linarith : 0 < 1+u)
  change Real.log (Real.exp 1 + u) ≤ 2*u
  linarith

/-- If [t is nonnegative](hyp:ht), then [the growth function at t is at most
six times log(e + t)](goal). -/
theorem scaleGrowth_le_six_log {t : ℝ} (ht : 0 ≤ t) :
    scaleGrowth t ≤ 6 * Real.log (Real.exp 1 + t) := by
  let u := Real.log (Real.exp 1 + t)
  let L := Real.log (Real.exp 1 + u)
  have hu : 1 ≤ u := one_le_log_input ht
  have hL : 0 < L := denominator_pos ht
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hell := ell_le_one_add_log ht
  change gauss_scale t ≤ 1+u at hell
  have harg : Real.exp 1 + gauss_scale t ≤ (Real.exp 1 + u)^2 := by
    have hp : 0 ≤ (Real.exp 1 + u) * (Real.exp 1 + u - 2) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hlog := Real.log_le_log (add_pos (Real.exp_pos 1) (ell_pos ht)) harg
  rw [Real.log_pow] at hlog
  have hmul := ell_mul_denominator ht
  have hLup := denominator_le_two_log ht
  change gauss_scale t * L = L + u at hmul
  change L ≤ 2*u at hLup
  change Real.log (Real.exp 1 + gauss_scale t) ≤ 2*L at hlog
  have hp := mul_le_mul_of_nonneg_left hlog (ell_pos ht).le
  unfold scaleGrowth
  nlinarith

/-- [There is a real threshold U at least one such that log(e + u) squared
is at most u for every real u at least U](goal). -/
theorem exists_log_sq_threshold :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ u : ℝ, U ≤ u → Real.log (Real.exp 1 + u)^2 ≤ u := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (show (0 : ℝ) < 1 by norm_num)).bound (show (0 : ℝ) < 1/2 by norm_num)
  simp only [Real.rpow_two, Real.rpow_one] at hsmall
  obtain ⟨N, hN⟩ := hsmall.exists_forall_of_atTop
  refine ⟨max 1 (max (Real.exp 1) N), le_max_left _ _, ?_⟩
  intro u hu
  have hue : Real.exp 1 ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have huN : N ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans hu)
  have hp : 0 ≤ Real.exp 1 + u := by linarith [Real.exp_pos 1]
  have h := hN (Real.exp 1 + u) (by linarith [Real.exp_pos 1])
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg hp] at h
  linarith

/-- If [t is nonnegative](hyp:ht) and [log(e + log(e + t)) squared is at most
log(e + t)](hyp:hsq), then [ℓ(t) times log(e + ℓ(t)) is at least half of
log(e + t)](goal). -/
theorem half_log_le_scaleGrowth_of_sq {t : ℝ} (ht : 0 ≤ t)
    (hsq : Real.log (Real.exp 1 + Real.log (Real.exp 1 + t)) ^ 2 ≤
      Real.log (Real.exp 1 + t)) :
    Real.log (Real.exp 1 + t) / 2 ≤ scaleGrowth t := by
  let u := Real.log (Real.exp 1 + t)
  let L := Real.log (Real.exp 1 + u)
  have hu : 1 ≤ u := one_le_log_input ht
  have hL : 0 < L := denominator_pos ht
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hell : 0 < gauss_scale t := ell_pos ht
  have hmul := ell_mul_denominator ht
  change gauss_scale t * L = L+u at hmul
  change L^2 ≤ u at hsq
  have hLe : L ≤ gauss_scale t := (mul_le_mul_iff_right₀ hL).mp (by nlinarith : L*L ≤ L*gauss_scale t)
  have hue : u ≤ (gauss_scale t)^2 := by
    have hp := mul_le_mul_of_nonneg_left hLe hell.le
    nlinarith
  have harg : Real.exp 1 + u ≤ (Real.exp 1 + gauss_scale t)^2 := by
    nlinarith [mul_nonneg (Real.exp_pos 1).le hell.le]
  have hlog := Real.log_le_log (by positivity : 0 < Real.exp 1 + u) harg
  rw [Real.log_pow] at hlog
  change L ≤ 2 * Real.log (Real.exp 1 + gauss_scale t) at hlog
  have hp := mul_le_mul_of_nonneg_left hlog hell.le
  change u/2 ≤ gauss_scale t * Real.log (Real.exp 1 + gauss_scale t)
  nlinarith

/-- [There is a real threshold T at least one such that, for every z at least T,
the growth function at z is at least half of log(e + z)](goal). -/
theorem exists_inverse_growth_threshold :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ z : ℝ, T ≤ z →
      Real.log (Real.exp 1 + z) / 2 ≤ scaleGrowth z := by
  obtain ⟨U, hU, hs⟩ := exists_log_sq_threshold
  refine ⟨Real.exp U, Real.one_le_exp (by linarith), ?_⟩
  intro z hz
  have hz0 : 0 ≤ z := (Real.exp_pos U).le.trans hz
  have hu : U ≤ Real.log (Real.exp 1 + z) :=
    (Real.le_log_iff_exp_le (by positivity)).2 (by linarith [Real.exp_pos 1])
  exact half_log_le_scaleGrowth_of_sq hz0 (hs _ hu)

/-- [There are positive constants k and K such that, for every real z at least one,
the growth function at z lies between k times log(e + z) and K times log(e + z)](goal). -/
theorem inverse_growth_comparison :
    ∃ k > 0, ∃ K > 0, ∀ z : ℝ, 1 ≤ z →
      k * Real.log (Real.exp 1 + z) ≤ scaleGrowth z ∧
      scaleGrowth z ≤ K * Real.log (Real.exp 1 + z) := by
  obtain ⟨T, hT, hlarge⟩ := exists_inverse_growth_threshold
  let k := min (1/2 : ℝ) (Real.log (Real.exp 1 + 1) / Real.log (Real.exp 1 + T))
  have hT0 : 0 ≤ T := by linarith
  have hlogT : 0 < Real.log (Real.exp 1 + T) :=
    zero_lt_one.trans_le (one_le_log_input hT0)
  have hlog1 : 0 < Real.log (Real.exp 1 + 1) :=
    zero_lt_one.trans_le (one_le_log_input (by norm_num))
  have hk : 0 < k := lt_min (by norm_num) (div_pos hlog1 hlogT)
  refine ⟨k, hk, 6, by norm_num, fun z hz => ⟨?_, scaleGrowth_le_six_log (by linarith)⟩⟩
  by_cases hTz : T ≤ z
  · have hkhalf : k ≤ (1/2 : ℝ) := min_le_left _ _
    have h := mul_le_mul_of_nonneg_right hkhalf
      (zero_le_one.trans (one_le_log_input (by linarith : 0 ≤ z)))
    exact h.trans (by simpa only [div_eq_mul_inv, mul_comm, one_mul] using hlarge z hTz)
  · have hz0 : 0 ≤ z := by linarith
    have hlogz : Real.log (Real.exp 1 + z) ≤ Real.log (Real.exp 1 + T) :=
      Real.log_le_log (by positivity) (by linarith)
    have hmin : k ≤ Real.log (Real.exp 1 + 1) / Real.log (Real.exp 1 + T) := min_le_right _ _
    have hbase : Real.log (Real.exp 1 + 1) ≤ scaleGrowth z := by
      have hlog := Real.log_le_log (by positivity : 0 < Real.exp 1 + 1)
        (show Real.exp 1 + 1 ≤ Real.exp 1 + gauss_scale z by linarith [one_le_ell hz0])
      have hpos := one_le_log_input (ell_pos hz0).le
      unfold scaleGrowth
      nlinarith [mul_nonneg (show 0 ≤ gauss_scale z - 1 by linarith [one_le_ell hz0])
        (show 0 ≤ Real.log (Real.exp 1 + gauss_scale z) by linarith)]
    calc
      k * Real.log (Real.exp 1 + z) ≤ k * Real.log (Real.exp 1 + T) :=
        mul_le_mul_of_nonneg_left hlogz hk.le
      _ ≤ (Real.log (Real.exp 1 + 1) / Real.log (Real.exp 1 + T)) *
          Real.log (Real.exp 1 + T) := mul_le_mul_of_nonneg_right hmin hlogT.le
      _ = Real.log (Real.exp 1 + 1) := div_mul_cancel₀ _ hlogT.ne'
      _ ≤ scaleGrowth z := hbase

/-- If [A is at least one](hyp:hA) and [z is nonnegative](hyp:hz), then
[the natural-number ceiling of Aℓ(z) is at least Aℓ(z), and that ceiling plus one
is at most (A + 2)ℓ(z)](goal). -/
theorem ceil_scale_bounds {A z : ℝ} (hA : 1 ≤ A) (hz : 0 ≤ z) :
    A * gauss_scale z ≤ (⌈A * gauss_scale z⌉₊ : ℝ) ∧
      (⌈A * gauss_scale z⌉₊ : ℝ) + 1 ≤ (A+2) * gauss_scale z := by
  have he := one_le_ell hz
  have h := Nat.ceil_lt_add_one (show 0 ≤ A * gauss_scale z by positivity)
  exact ⟨Nat.le_ceil _, by nlinarith⟩

/-- For any natural-number exponent d, if [u is nonnegative](hyp:hu), then
[u to the power d times exp(−u) is at most d factorial](goal). -/
theorem pow_mul_exp_neg_le_factorial (d : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u^d * Real.exp (-u) ≤ (d.factorial : ℝ) := by
  have hf : 0 < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have h := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp u hu d)
  calc
    u^d * Real.exp (-u) ≤ (Real.exp u * (d.factorial : ℝ)) * Real.exp (-u) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = (d.factorial : ℝ) := by
      rw [mul_right_comm, ← Real.exp_add]
      simp

/-- For any natural-number exponent d and [positive decay constant c](hyp:hc),
[there are constants A at least one and C strictly positive such that, for every
real z at least one, choosing m as the natural-number ceiling of Aℓ(z) bounds
z times (m + 1) to the power d times exp(−cm log(e + m)) by C](goal). -/
theorem exists_truncation_scale (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ C > 0, ∀ z : ℝ, 1 ≤ z →
      let m : ℕ := ⌈A * gauss_scale z⌉₊
      z * ((m : ℝ)+1)^d *
        Real.exp (-c * (m : ℝ) * Real.log (Real.exp 1 + (m : ℝ))) ≤ C := by
  obtain ⟨k, hk, K, hK, hcomp⟩ := inverse_growth_comparison
  let A := max 1 (2 / (c*k))
  have hA : 1 ≤ A := le_max_left _ _
  have hAk : 2 ≤ c*A*k := by
    have h := (div_le_iff₀ (mul_pos hc hk)).mp (le_max_right 1 (2 / (c*k)))
    dsimp [A]
    nlinarith
  let C := (2*(A+2))^d * (d.factorial : ℝ)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨A, hA, C, hC, ?_⟩
  intro z hz
  let m : ℕ := ⌈A * gauss_scale z⌉₊
  let u := Real.log (Real.exp 1 + z)
  have hz0 : 0 ≤ z := by linarith
  have hu : 1 ≤ u := one_le_log_input hz0
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have he : 0 < gauss_scale z := ell_pos hz0
  obtain ⟨hml, hmu⟩ := ceil_scale_bounds hA hz0
  change A * gauss_scale z ≤ (m : ℝ) at hml
  change (m : ℝ)+1 ≤ (A+2)*gauss_scale z at hmu
  have hem : gauss_scale z ≤ (m : ℝ) := by nlinarith
  have hlog := Real.log_le_log (by positivity : 0 < Real.exp 1 + gauss_scale z)
    (show Real.exp 1 + gauss_scale z ≤ Real.exp 1 + (m : ℝ) by linarith)
  have hlog0 : 0 ≤ Real.log (Real.exp 1 + gauss_scale z) :=
    zero_le_one.trans (one_le_log_input he.le)
  have hgrowth : A * scaleGrowth z ≤
      (m : ℝ) * Real.log (Real.exp 1 + (m : ℝ)) := by
    unfold scaleGrowth
    calc
      A * (gauss_scale z * Real.log (Real.exp 1 + gauss_scale z)) =
          (A*gauss_scale z) * Real.log (Real.exp 1 + gauss_scale z) := by ring
      _ ≤ _ := mul_le_mul hml hlog hlog0 hm0
  have hdecay : 2*u ≤ c * (m : ℝ) * Real.log (Real.exp 1 + (m : ℝ)) := by
    have hlow := (hcomp z hz).1
    change k*u ≤ scaleGrowth z at hlow
    have h1 := mul_le_mul_of_nonneg_right hAk (by linarith : 0 ≤ u)
    have h2 := mul_le_mul_of_nonneg_left hlow (show 0 ≤ c*A by positivity)
    have h3 := mul_le_mul_of_nonneg_left hgrowth hc.le
    nlinarith
  have hzexp : z ≤ Real.exp u := by
    dsimp [u]
    rw [Real.exp_log (by positivity)]
    linarith [Real.exp_pos 1]
  have hze : z * Real.exp (-c * (m : ℝ) * Real.log (Real.exp 1 + (m : ℝ))) ≤
      Real.exp (-u) := by
    calc
      _ ≤ Real.exp u * Real.exp (-2*u) :=
        mul_le_mul hzexp (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (-u) := by rw [← Real.exp_add]; congr 1; ring
  have hbase : (m : ℝ)+1 ≤ (2*(A+2))*u := by
    have hell := ell_le_two_log hz0
    change gauss_scale z ≤ 2*u at hell
    nlinarith
  have hpow : ((m : ℝ)+1)^d ≤ (2*(A+2))^d * u^d := by
    rw [← mul_pow]
    gcongr
  change z * ((m : ℝ)+1)^d *
    Real.exp (-c * (m : ℝ) * Real.log (Real.exp 1 + (m : ℝ))) ≤ C
  calc
    _ = ((m : ℝ)+1)^d *
        (z * Real.exp (-c * (m : ℝ) * Real.log (Real.exp 1 + (m : ℝ)))) := by ring
    _ ≤ ((m : ℝ)+1)^d * Real.exp (-u) :=
      mul_le_mul_of_nonneg_left hze (by positivity)
    _ ≤ ((2*(A+2))^d * u^d) * Real.exp (-u) :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (2*(A+2))^d * (u^d * Real.exp (-u)) := by ring
    _ ≤ C := mul_le_mul_of_nonneg_left
      (pow_mul_exp_neg_le_factorial d (by linarith)) (by positivity)

/-- For any natural-number exponent d, if [A is at least one](hyp:hA) and
[z is nonnegative](hyp:hz), then [the natural-number ceiling of Aℓ(z), plus one,
raised to the power d is at most (A + 2) to the power d times ℓ(z) to the power d](goal). -/
theorem ceil_scale_pow_le (d : ℕ) {A z : ℝ} (hA : 1 ≤ A) (hz : 0 ≤ z) :
    ((⌈A * gauss_scale z⌉₊ : ℝ)+1)^d ≤ (A+2)^d * (gauss_scale z)^d := by
  rw [← mul_pow]
  have h := (ceil_scale_bounds hA hz).2
  gcongr

end
end Papers.CateLrNov22.Prior.GaussianLogScale
