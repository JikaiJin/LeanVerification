module
public import Papers.CateLrNov22.Prior.Helpers.GaussianLogScale

/-! Uniform sampling-rate comparisons for a fixed effective-radius fraction. -/

public section

namespace Papers.CateLrNov22.Prior
open GaussianLogScale Set

/-- If [the first argument is at least one](hyp:hu) and [does not exceed the second](hyp:huv),
then [the first argument divided by the logarithm of Euler's number plus that argument
does not exceed the corresponding ratio for the second argument](goal). -/
theorem sampling_logFraction_mono {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    u / Real.log (Real.exp 1 + u) ≤ v / Real.log (Real.exp 1 + v) := by
  have hu0 : 0 ≤ u := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hea : 0 < Real.exp 1 + u := by positivity
  have heb : 0 < Real.exp 1 + v := by positivity
  have hLu := one_le_log_input hu0
  have hLv := one_le_log_input hv0
  have hmono : Real.log (Real.exp 1 + u) ≤ Real.log (Real.exp 1 + v) :=
    Real.log_le_log hea (by linarith)
  have hlog := Real.log_le_sub_one_of_pos (div_pos heb hea)
  rw [Real.log_div heb.ne' hea.ne'] at hlog
  have hquot : (Real.exp 1 + v) / (Real.exp 1 + u) - 1 =
      (v - u) / (Real.exp 1 + u) := by
    field_simp
    ring
  rw [hquot] at hlog
  have hm := (le_div_iff₀ hea).mp hlog
  have he := mul_nonneg (Real.exp_pos 1).le (sub_nonneg.mpr hmono)
  have hn := mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ Real.log (Real.exp 1 + u) - 1 by linarith)
  apply (div_le_div_iff₀ (by linarith : 0 < Real.log (Real.exp 1 + u))
    (by linarith : 0 < Real.log (Real.exp 1 + v))).2
  nlinarith

/-- [The scale ℓ is nondecreasing on the nonnegative real numbers, including zero](goal). -/
theorem sampling_gauss_monotone : MonotoneOn gauss_scale (Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hu := one_le_log_input hx0
  have huv : Real.log (Real.exp 1 + x) ≤ Real.log (Real.exp 1 + y) :=
    Real.log_le_log (by positivity) (by linarith)
  have h := sampling_logFraction_mono hu huv
  unfold gauss_scale
  linarith

/-- If [t is nonnegative](hyp:ht), then [ℓ(2t) is at most twice ℓ(t)](goal). -/
theorem sampling_gauss_double {t : ℝ} (ht : 0 ≤ t) : gauss_scale (2*t) ≤ 2*gauss_scale t := by
  let u := Real.log (Real.exp 1 + t)
  let v := Real.log (Real.exp 1 + 2*t)
  have hu : 1 ≤ u := one_le_log_input ht
  have huv : u ≤ v := Real.log_le_log (by positivity) (by linarith)
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hv : v ≤ 2*u := by
    have h := Real.log_le_log (by positivity : 0 < Real.exp 1 + 2*t)
      (show Real.exp 1 + 2*t ≤ 2*(Real.exp 1 + t) by linarith [Real.exp_pos 1])
    rw [Real.log_mul (by norm_num) (by positivity)] at h
    dsimp [v, u]
    dsimp [u] at hu
    linarith
  have hLu : 0 < Real.log (Real.exp 1 + u) :=
    zero_lt_one.trans_le (one_le_log_input (by linarith))
  have hLuv : Real.log (Real.exp 1 + u) ≤ Real.log (Real.exp 1 + v) :=
    Real.log_le_log (by positivity) (by linarith)
  have hfrac : v / Real.log (Real.exp 1 + v) ≤
      2*u / Real.log (Real.exp 1 + u) :=
    div_le_div₀ (by linarith) hv hLu hLuv
  change 1 + v / Real.log (Real.exp 1 + v) ≤
    2 * (1 + u / Real.log (Real.exp 1 + u))
  rw [mul_div_assoc] at hfrac
  linarith



/-- If [the argument is nonnegative](hyp:hx), then [multiplying it by two to any natural
power increases the Gaussian logarithmic scale by at most that same factor](goal). -/
lemma sampling_gauss_dyadic (m : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    gauss_scale ((2 : ℝ)^m*x) ≤ (2 : ℝ)^m*gauss_scale x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (2 : ℝ)^(m+1)*x = 2*((2 : ℝ)^m*x) by rw [pow_succ]; ring]
    exact (sampling_gauss_double (by positivity)).trans (by
      rw [pow_succ]
      nlinarith)

/-- [Every natural number is at most two raised to that number](goal). -/
lemma sampling_nat_le_two_pow (m : ℕ) : (m : ℝ) ≤ (2 : ℝ)^m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hp : (1 : ℝ) ≤ (2 : ℝ)^m := one_le_pow₀ (by norm_num)
    rw [Nat.cast_succ, pow_succ]
    linarith

/-- For [a positive radius multiplier](hyp:hb), [there exists a positive constant such that,
for every real radius and natural sample size, the Gaussian sampling rate at the multiplied
radius is at least that constant times the rate at the original radius](goal). -/
lemma sampling_gaussian_radius_comparison (d : ℕ) (b : ℝ) (hb : 0 < b) :
    ∃ B : ℝ, 0 < B ∧ ∀ (rho : ℝ) (n : ℕ),
      B*((n : ℝ)^(-1/2 : ℝ)*gauss_scale (n*rho^2)^((d : ℝ)/2)) ≤
      (n : ℝ)^(-1/2 : ℝ)*gauss_scale (n*(b*rho)^2)^((d : ℝ)/2) := by
  let m := ⌈1/b^2⌉₊
  let A := (2 : ℝ)^m
  have hA : 0 < A := by dsimp [A]; positivity
  have hscale : 1 ≤ A*b^2 := by
    have hh : 1/b^2 ≤ A := (Nat.le_ceil _).trans (sampling_nat_le_two_pow m)
    exact (div_le_iff₀ (sq_pos_of_pos hb)).mp hh
  refine ⟨1/A^((d : ℝ)/2), by positivity, ?_⟩
  intro rho n
  have harg : (n : ℝ)*rho^2 ≤ A*((n : ℝ)*(b*rho)^2) := by
    have hh := mul_le_mul_of_nonneg_right hscale (by positivity : 0 ≤ (n : ℝ)*rho^2)
    nlinarith only [hh]
  have he : gauss_scale ((n : ℝ)*rho^2) ≤ A*gauss_scale ((n : ℝ)*(b*rho)^2) :=
    (sampling_gauss_monotone (show 0 ≤ (n : ℝ)*rho^2 by positivity)
      (show 0 ≤ A*((n : ℝ)*(b*rho)^2) by positivity) harg).trans
      (sampling_gauss_dyadic m _ (by positivity))
  have hp := Real.rpow_le_rpow (ell_pos (by positivity : 0 ≤ (n : ℝ)*rho^2)).le he
    (by positivity : 0 ≤ (d : ℝ)/2)
  rw [Real.mul_rpow hA.le (ell_pos (by positivity : 0 ≤ (n : ℝ)*(b*rho)^2)).le] at hp
  have hdiv : gauss_scale ((n : ℝ)*rho^2)^((d : ℝ)/2)/A^((d : ℝ)/2) ≤
      gauss_scale ((n : ℝ)*(b*rho)^2)^((d : ℝ)/2) :=
    (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hp)
  have hh := mul_le_mul_of_nonneg_left hdiv
    (Real.rpow_nonneg (Nat.cast_nonneg n) (-1/2 : ℝ))
  convert hh using 1 <;> first | rfl | ring

/-- If [the nuisance radius and the comparison rate are nonnegative](hyp:heg,hs),
[both scaling constants are positive](hyp:hGamma,hB), and [the target rate is at least the
comparison rate times its scaling constant](hyp:hv), then [the minimum of the inverse
nuisance scaling constant and the rate scaling constant, multiplied by the minimum of the
nuisance radius and comparison rate, is at most the minimum of the scaled nuisance radius
and target rate](goal). -/
lemma sampling_min_rate (eg s v Gamma B : ℝ) (heg : 0 ≤ eg) (hs : 0 ≤ s)
    (hGamma : 0 < Gamma) (hB : 0 < B) (hv : B*s ≤ v) :
    min (1/Gamma) B * min eg s ≤ min (eg/Gamma) v := by
  apply le_min
  · calc
      _ ≤ (1/Gamma)*eg := mul_le_mul (min_le_left _ _) (min_le_left _ _)
        (le_min heg hs) (by positivity)
      _ = _ := by ring
  · exact (mul_le_mul (min_le_right _ _) (min_le_right _ _)
      (le_min heg hs) hB.le).trans hv

end Papers.CateLrNov22.Prior
