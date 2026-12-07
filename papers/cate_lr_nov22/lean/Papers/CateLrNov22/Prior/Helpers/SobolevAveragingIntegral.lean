module

public import Papers.CateLrNov22.Prior.Helpers.Common
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Tactic

/-! A scaled Bessel-weight bound for high-order averaging remainders.
Only the exact scaling exponent is needed, not a sharp integration constant. -/

@[expose] public section

namespace Papers.CateLrNov22.Prior.WeightedFourierRemainder

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- If [t is nonnegative](hyp:ht), [s is nonnegative](hyp:hs), and [K is at least
s](hyp:hK), then [the smaller of one and t to the power K, multiplied by
(one plus t) to the power s, is at most two to the power s times t to the power s](goal). -/
lemma min_rpow_one_add_le (t s K : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) (hK : s ≤ K) :
    min 1 (t ^ K) * (1 + t) ^ s ≤ (2 : ℝ) ^ s * t ^ s := by
  by_cases ht1 : t ≤ 1
  · have hm : min 1 (t ^ K) ≤ t ^ s :=
      (min_le_right _ _).trans (Real.rpow_le_rpow_of_exponent_ge' ht ht1 hs hK)
    have hb : (1 + t) ^ s ≤ (2 : ℝ) ^ s :=
      Real.rpow_le_rpow (by linarith) (by linarith) hs
    exact (mul_le_mul hm hb (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg ht _)).trans_eq
      (mul_comm _ _)
  · have ht1 : 1 ≤ t := le_of_not_ge ht1
    calc
      _ ≤ (1 + t) ^ s :=
        mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _) (min_le_left _ _)
      _ ≤ (2 * t) ^ s := Real.rpow_le_rpow (by linarith) (by linarith) hs
      _ = _ := Real.mul_rpow (by norm_num) ht

/-- If [the radius r is nonnegative](hyp:hr), [the scale eps is nonnegative](hyp:heps),
[s is nonnegative](hyp:hs), and [K is at least s](hyp:hK), then [the smaller of
one and (eps times r) to the power twice K, multiplied by (one plus r squared)
to the power minus s, is at most two to the power s times eps to the power twice s
times (one plus (eps times r) squared) to the power minus s](goal). -/
lemma scaled_bessel_majorant (r eps s K : ℝ) (hr : 0 ≤ r) (heps : 0 ≤ eps)
    (hs : 0 ≤ s) (hK : s ≤ K) :
    min 1 ((eps * r) ^ (2 * K)) * (1 + r ^ 2) ^ (-s) ≤
      (2 : ℝ) ^ s * eps ^ (2 * s) * (1 + (eps * r) ^ 2) ^ (-s) := by
  have hB : 0 < 1 + r ^ 2 := by positivity
  have hA : 0 < 1 + (eps * r) ^ 2 := by positivity
  rw [Real.rpow_neg hB.le, Real.rpow_neg hA.le]
  change min 1 ((eps * r) ^ (2 * K)) / (1 + r ^ 2) ^ s ≤
    ((2 : ℝ) ^ s * eps ^ (2 * s)) / (1 + (eps * r) ^ 2) ^ s
  apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hB _) (Real.rpow_pos_of_pos hA _)).mpr
  have hpow : (eps * r) ^ (2 * K) = ((eps * r) ^ 2) ^ K := by
    simpa using Real.rpow_natCast_mul (mul_nonneg heps hr) 2 K
  have hepspow : eps ^ (2 * s) = (eps ^ 2) ^ s := by
    simpa using Real.rpow_natCast_mul heps 2 s
  rw [hpow]
  calc
    _ ≤ (2 : ℝ) ^ s * ((eps * r) ^ 2) ^ s :=
      min_rpow_one_add_le _ s K (sq_nonneg _) hs hK
    _ = (2 : ℝ) ^ s * eps ^ (2 * s) * (r ^ 2) ^ s := by
      rw [mul_pow, Real.mul_rpow (sq_nonneg eps) (sq_nonneg r), ← hepspow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (sq_nonneg r) (by linarith) hs)
      (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg heps _))

/-- If [s exceeds half the dimension d](hyp:hs), then [the weight (one plus the
squared Euclidean norm) to the power minus s is Lebesgue integrable](goal). -/
lemma bessel_weight_integrable (d : ℕ) (s : ℝ) (hs : (d : ℝ) / 2 < s) :
    Integrable (fun xi : Euclid d => (1 + ‖xi‖ ^ 2) ^ (-s)) := by
  have hdim : (Module.finrank ℝ (Euclid d) : ℝ) < 2 * s := by
    simpa only [Euclid, finrank_euclideanSpace_fin] using
      (show (d : ℝ) < 2 * s by linarith)
  have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure (Euclid d))) hdim
  convert h using 1
  ext xi
  congr 1
  ring

/-- If [the scale eps is nonnegative](hyp:heps), then [the integral over
d-dimensional Euclidean space of (one plus (eps times the norm) squared) to the
power minus s equals the integral of (one plus the squared norm) to the power
minus s multiplied by the reciprocal of eps to the power d](goal).

The integrals and reciprocal use the totalized convention: a nonintegrable
function has integral zero, and the reciprocal of zero is zero. -/
lemma integral_scaled_bessel (d : ℕ) (s eps : ℝ) (heps : 0 ≤ eps) :
    (∫ xi : Euclid d, (1 + (eps * ‖xi‖) ^ 2) ^ (-s)) =
      (eps ^ d)⁻¹ * ∫ xi : Euclid d, (1 + ‖xi‖ ^ 2) ^ (-s) := by
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (Euclid d))
    (fun xi : Euclid d => (1 + ‖xi‖ ^ 2) ^ (-s)) eps (hR := heps)
  simpa only [norm_smul, Real.norm_of_nonneg heps, Euclid,
    finrank_euclideanSpace_fin, smul_eq_mul] using h

/-- If [s exceeds half the dimension d](hyp:hs), [K is at least s](hyp:hK), and
[the scale eps is strictly positive](hyp:heps), then [the smaller of one and
(eps times the frequency norm) to the power twice K, multiplied by (one plus
the squared frequency norm) to the power minus s, is integrable, and its
integral is at most two to the power s times the integral of (one plus the
squared frequency norm) to the power minus s times eps to the power (twice s
minus d)](goal). -/
lemma weighted_remainder_integral (d : ℕ) (s K eps : ℝ)
    (hs : (d : ℝ) / 2 < s) (hK : s ≤ K) (heps : 0 < eps) :
    Integrable (fun xi : Euclid d =>
      min 1 ((eps * ‖xi‖) ^ (2 * K)) * (1 + ‖xi‖ ^ 2) ^ (-s)) ∧
    (∫ xi : Euclid d, min 1 ((eps * ‖xi‖) ^ (2 * K)) * (1 + ‖xi‖ ^ 2) ^ (-s)) ≤
      ((2 : ℝ) ^ s * ∫ xi : Euclid d, (1 + ‖xi‖ ^ 2) ^ (-s)) *
        eps ^ (2 * s - (d : ℝ)) := by
  have hs0 : 0 ≤ s := (div_nonneg (Nat.cast_nonneg d) (by norm_num)).trans hs.le
  have hi : Integrable (fun xi : Euclid d => (1 + (eps * ‖xi‖) ^ 2) ^ (-s)) := by
    simpa only [norm_smul, Real.norm_of_nonneg heps.le] using
      (bessel_weight_integrable d s hs).comp_smul heps.ne'
  have hmajor := hi.const_mul ((2 : ℝ) ^ s * eps ^ (2 * s))
  have hb (xi : Euclid d) := scaled_bessel_majorant ‖xi‖ eps s K
    (norm_nonneg _) heps.le hs0 hK
  have hf : Integrable (fun xi : Euclid d =>
      min 1 ((eps * ‖xi‖) ^ (2 * K)) * (1 + ‖xi‖ ^ 2) ^ (-s)) :=
    hmajor.mono_nonneg (by fun_prop)
      (Filter.Eventually.of_forall (fun xi => mul_nonneg
        (le_min zero_le_one (Real.rpow_nonneg (by positivity) _))
        (Real.rpow_nonneg (by positivity) _))) (Filter.Eventually.of_forall hb)
  refine ⟨hf, ?_⟩
  calc
    _ ≤ ∫ xi : Euclid d,
        ((2 : ℝ) ^ s * eps ^ (2 * s)) * (1 + (eps * ‖xi‖) ^ 2) ^ (-s) :=
      integral_mono hf hmajor hb
    _ = _ := by
      rw [integral_const_mul, integral_scaled_bessel d s eps heps.le,
        Real.rpow_sub heps, Real.rpow_natCast]
      ring

end
end Papers.CateLrNov22.Prior.WeightedFourierRemainder
