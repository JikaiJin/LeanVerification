module
public import Papers.CateLrNov22.Prior.Helpers.GaussianSpectralCounting
public import Papers.CateLrNov22.Prior.Helpers.GaussianLogScale
public import StatLean.NonparametricStatistics.ForMathlib.TailSumRpow

/-! The Gaussian spectral tail estimate by splitting the decay exponent in half.
This is the discrete counterpart of the roadmap's exponential integral estimate;
the remaining summable stretched exponential absorbs the polynomial volume factor.
The numerical proof is adapted from the preserved GaussianSpectralTail source. -/

@[expose] public section

namespace Papers.CateLrNov22.Prior.GaussianSpectralTail

open Papers.CateLrNov22.Prior.GaussianSpectralCounting
open StatLean.NonparametricStatistics
open scoped BigOperators

noncomputable section

/-- For [dimension d](hyp:d) and [index j](hyp:j), [the spectral growth exponent](goal)
is j to the power 1/d times log(e + j). -/
def indexGrowth (d j : ℕ) : ℝ :=
  indexRoot d j * Real.log (Real.exp 1 + (j : ℝ))

/-- [The spectral growth exponent at j is at least j to the power 1/d](goal). -/
theorem indexGrowth_ge_root (d j : ℕ) : indexRoot d j ≤ indexGrowth d j := by
  have hlog := GaussianLogScale.one_le_log_input (t := (j : ℝ)) (Nat.cast_nonneg j)
  unfold indexGrowth
  nlinarith [mul_nonneg (indexRoot_nonneg d j) (sub_nonneg.mpr hlog)]

/-- [For fixed dimension d, the spectral growth exponent is nondecreasing in its index](goal). -/
theorem indexGrowth_mono (d : ℕ) : Monotone (indexGrowth d) := by
  intro j k hjk
  have hcast : (j : ℝ) ≤ k := by exact_mod_cast hjk
  have hroot : indexRoot d j ≤ indexRoot d k :=
    Real.rpow_le_rpow (Nat.cast_nonneg j) hcast (by positivity)
  have hlog := Real.log_le_log (by positivity : 0 < Real.exp 1 + (j : ℝ))
    (show Real.exp 1 + (j : ℝ) ≤ Real.exp 1 + (k : ℝ) by linarith)
  exact mul_le_mul hroot hlog
    (le_trans (by norm_num) (GaussianLogScale.one_le_log_input
      (t := (j : ℝ)) (Nat.cast_nonneg j))) (indexRoot_nonneg d k)

/-- If [the dimension d is positive](hyp:hd), [the decay coefficient a is positive](hyp:ha),
and [the index j is positive](hyp:hj), then [exp(-a j^(1/d)) is at most
(2d)! divided by a^(2d), times j^(-2)](goal). -/
theorem stretched_exp_le_rpow (d : ℕ) (hd : 0 < d) (a : ℝ) (ha : 0 < a)
    (j : ℕ) (hj : 0 < j) :
    Real.exp (-a * indexRoot d j) ≤
      ((2 * d).factorial : ℝ) / a ^ (2 * d) * (j : ℝ) ^ (-(2 : ℝ)) := by
  have hjreal : 0 < (j : ℝ) := by exact_mod_cast hj
  have hroot : 0 < indexRoot d j := Real.rpow_pos_of_pos hjreal _
  have hrootpow : indexRoot d j ^ (2 * d) = (j : ℝ) ^ 2 := by
    rw [Nat.mul_comm 2 d, pow_mul, indexRoot_pow d hd j]
  have h := GaussianLogScale.pow_mul_exp_neg_le_factorial (2 * d) (mul_pos ha hroot).le
  rw [mul_pow, hrootpow] at h
  have hden : 0 < a ^ (2 * d) * (j : ℝ) ^ 2 := mul_pos (pow_pos ha _) (sq_pos_of_pos hjreal)
  calc
    _ ≤ ((2 * d).factorial : ℝ) / (a ^ (2 * d) * (j : ℝ) ^ 2) := by
      apply (le_div_iff₀ hden).2
      simpa only [neg_mul, mul_comm] using h
    _ = _ := by
      rw [Real.rpow_neg hjreal.le 2, Real.rpow_two]
      ring

/-- If [the dimension d is positive](hyp:hd) and [the decay coefficient a is positive](hyp:ha),
then [the series of exp(-a (k + 1)^(1/d)) over all nonnegative integers k converges](goal). -/
theorem stretched_exp_summable (d : ℕ) (hd : 0 < d) (a : ℝ) (ha : 0 < a) :
    Summable (fun k : ℕ => Real.exp (-a * indexRoot d (k + 1))) := by
  have hs : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ))) := by
    simpa only [Nat.add_comm] using summable_nat_add_rpow_neg (by norm_num : (1 : ℝ) < 2) 1
  exact Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
    (fun k => stretched_exp_le_rpow d hd a ha (k + 1) (by omega))
    (hs.mul_left (((2 * d).factorial : ℝ) / a ^ (2 * d)))

/-- For [dimension d](hyp:d) and [decay coefficient a](hyp:a), [the stretched-exponential
mass](goal) is the infinite sum of exp(-a (k + 1)^(1/d)) over nonnegative integers k. -/
def stretchedMass (d : ℕ) (a : ℝ) : ℝ :=
  ∑' k : ℕ, Real.exp (-a * indexRoot d (k + 1))

/-- If [the dimension d is positive](hyp:hd) and [the decay coefficient a is positive](hyp:ha),
then [the stretched-exponential mass is strictly positive](goal). -/
theorem stretchedMass_pos (d : ℕ) (hd : 0 < d) (a : ℝ) (ha : 0 < a) :
    0 < stretchedMass d a := by
  have h := le_hasSum (stretched_exp_summable d hd a ha).hasSum 0
    (fun k _ => (Real.exp_pos _).le)
  exact (Real.exp_pos _).trans_le h

/-- If [the dimension d is positive](hyp:hd) and [the decay coefficient a is positive](hyp:ha),
then [the sum of exp(-a (N + k + 1)^(1/d)) over nonnegative k is at most the full
stretched-exponential mass](goal). -/
theorem shifted_stretchedMass_le (d : ℕ) (hd : 0 < d) (a : ℝ) (ha : 0 < a) (N : ℕ) :
    (∑' k : ℕ, Real.exp (-a * indexRoot d (N + k + 1))) ≤ stretchedMass d a := by
  have hs := stretched_exp_summable d hd a ha
  have he := hs.sum_add_tsum_nat_add N
  have hp : 0 ≤ ∑ k ∈ Finset.range N, Real.exp (-a * indexRoot d (k + 1)) :=
    Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)
  have he' : (∑ k ∈ Finset.range N, Real.exp (-a * indexRoot d (k + 1))) +
      (∑' k : ℕ, Real.exp (-a * indexRoot d (N + k + 1))) = stretchedMass d a := by
    simpa only [Nat.add_comm, stretchedMass] using he
  linarith

/-- Suppose [d is positive](hyp:hd), [the sequence w is summable](hyp:hs),
[C is positive](hyp:hC), [c is positive](hyp:hc), and [for every j at least one,
w at j is at most C exp(-c (j + 1)^(1/d) log(e + j + 1))](hyp:hcap).
If [N is at least one](hyp:hN), then [the tail sum from N is at most C times the
stretched-exponential mass with coefficient c/2, times
exp(-(c/2) N^(1/d) log(e + N))](goal). -/
theorem spectral_tail_bound (d : ℕ) (hd : 0 < d) (w : ℕ → ℝ) (hs : Summable w)
    (C c : ℝ) (hC : 0 < C) (hc : 0 < c)
    (hcap : ∀ j : ℕ, 1 ≤ j → w j ≤ C * Real.exp (-c * indexGrowth d (j + 1)))
    (N : ℕ) (hN : 1 ≤ N) :
    (∑' k : ℕ, w (N + k)) ≤
      (C * stretchedMass d (c / 2)) * Real.exp (-(c / 2) * indexGrowth d N) := by
  have hhalf : 0 < c / 2 := by positivity
  have hsQ := stretched_exp_summable d hd (c / 2) hhalf
  have hsQN : Summable (fun k : ℕ => Real.exp (-(c / 2) * indexRoot d (N + k + 1))) := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff N).2 hsQ
  have hwN : Summable (fun k : ℕ => w (N + k)) := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff N).2 hs
  have hterm (k : ℕ) : w (N + k) ≤
      (C * Real.exp (-(c / 2) * indexGrowth d N)) *
        Real.exp (-(c / 2) * indexRoot d (N + k + 1)) := by
    have h1 := indexGrowth_mono d (show N ≤ N + k + 1 by omega)
    have h2 := indexGrowth_ge_root d (N + k + 1)
    have he : -c * indexGrowth d (N + k + 1) ≤
        -(c / 2) * indexGrowth d N - (c / 2) * indexRoot d (N + k + 1) := by
      nlinarith
    calc
      _ ≤ C * Real.exp (-c * indexGrowth d (N + k + 1)) := hcap (N + k) (by omega)
      _ ≤ C * Real.exp (-(c / 2) * indexGrowth d N -
          (c / 2) * indexRoot d (N + k + 1)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hC.le
      _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring
  calc
    _ ≤ ∑' k : ℕ, (C * Real.exp (-(c / 2) * indexGrowth d N)) *
        Real.exp (-(c / 2) * indexRoot d (N + k + 1)) :=
      Summable.tsum_le_tsum hterm hwN (hsQN.mul_left _)
    _ = (C * Real.exp (-(c / 2) * indexGrowth d N)) *
        ∑' k : ℕ, Real.exp (-(c / 2) * indexRoot d (N + k + 1)) := tsum_mul_left
    _ ≤ (C * Real.exp (-(c / 2) * indexGrowth d N)) * stretchedMass d (c / 2) :=
      mul_le_mul_of_nonneg_left (shifted_stretchedMass_le d hd (c / 2) hhalf N)
        (mul_pos hC (Real.exp_pos _)).le
    _ = _ := by ring

/-- If [the dimension d is positive](hyp:hd), then [m log(e + m) is at most the spectral
growth exponent evaluated at the retained-feature count (m + 1)^d](goal). -/
theorem rank_indexGrowth_ge (d : ℕ) (hd : 0 < d) (m : ℕ) :
    GaussianScalarTail.growth m ≤ indexGrowth d ((m + 1) ^ d) := by
  have hroot : indexRoot d ((m + 1) ^ d) = (m : ℝ) + 1 := by
    unfold indexRoot
    rw [Nat.cast_pow]
    simpa only [Nat.cast_add, Nat.cast_one, one_div] using
      Real.pow_rpow_inv_natCast (show (0 : ℝ) ≤ (m + 1 : ℕ) by positivity) hd.ne'
  have hpow : m + 1 ≤ (m + 1) ^ d := Nat.le_self_pow hd.ne' (m + 1)
  have hcast : (m : ℝ) ≤ ((m + 1) ^ d : ℕ) := by exact_mod_cast (Nat.le_succ m).trans hpow
  have hlog := Real.log_le_log (by positivity : 0 < Real.exp 1 + (m : ℝ))
    (show Real.exp 1 + (m : ℝ) ≤ Real.exp 1 + (((m + 1) ^ d : ℕ) : ℝ) by linarith)
  have hL : 0 ≤ Real.log (Real.exp 1 + (m : ℝ)) :=
    le_trans (by norm_num) (GaussianLogScale.one_le_log_input (t := (m : ℝ)) (Nat.cast_nonneg m))
  unfold indexGrowth GaussianScalarTail.growth
  rw [hroot]
  exact mul_le_mul (by linarith : (m : ℝ) ≤ (m : ℝ) + 1) hlog hL (by positivity)

end
end Papers.CateLrNov22.Prior.GaussianSpectralTail
