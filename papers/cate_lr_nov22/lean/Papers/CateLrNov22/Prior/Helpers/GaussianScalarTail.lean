module
public import Causalean.Mathlib.Probability.GaussianMeanEmbedding.Taylor
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Scalar factorial tails for the Gaussian feature truncation, adapted from the
preserved native proof in OptimalCate/Helpers/GaussianScalarTail.lean. -/

@[expose] public section

namespace Papers.CateLrNov22.Prior.GaussianScalarTail

open scoped BigOperators

noncomputable section


/-- For [a real argument a](hyp:a) and [a natural cutoff m](hyp:m),
[the scalar exponential-series tail](goal) is the infinite sum of a raised to k
divided by k factorial over integers k strictly greater than m. -/
def scalarTail (a : ℝ) (m : ℕ) : ℝ :=
  ∑' k : {k : ℕ // m < k}, a ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)


/-- [For every real a and natural cutoff m, the terms a raised to k divided
by k factorial, indexed by integers k strictly greater than m, form an absolutely
summable series](goal). -/
theorem summable_scalarTail (a : ℝ) (m : ℕ) :
    Summable (fun k : {k : ℕ // m < k} => a ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) :=
  (Real.summable_pow_div_factorial a).subtype _


/-- [For every real a and natural cutoff m, the scalar exponential-series
tail equals exp(a) minus the sum of a raised to k divided by k factorial from
k = 0 through k = m](goal). -/
theorem scalarTail_eq_exp_sub (a : ℝ) (m : ℕ) :
    scalarTail a m = Real.exp a -
      ∑ k ∈ Finset.range (m + 1), a ^ k / (k.factorial : ℝ) := by
  have h := (Real.summable_pow_div_factorial a).sum_add_tsum_subtype_compl
    (Finset.range (m + 1))
  have hexp : (∑' k : ℕ, a ^ k / (k.factorial : ℝ)) = Real.exp a := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp a).tsum_eq
  rw [hexp] at h
  have hp : (fun k : ℕ => k ∉ Finset.range (m + 1)) = (fun k : ℕ => m < k) := by
    funext k
    apply propext
    simp only [Finset.mem_range]
    omega
  rw [hp] at h
  change _ + scalarTail a m = Real.exp a at h
  linarith


/-- If [a is nonnegative](hyp:ha), then [the scalar exponential-series
tail beyond any natural cutoff m is nonnegative](goal). -/
theorem scalarTail_nonneg (a : ℝ) (ha : 0 ≤ a) (m : ℕ) : 0 ≤ scalarTail a m :=
  tsum_nonneg (fun _ => div_nonneg (pow_nonneg ha _) (by positivity))


/-- If [a is nonnegative](hyp:ha), then [the scalar exponential-series
tail beyond any natural cutoff m is at most exp(a)](goal). -/
theorem scalarTail_le_exp (a : ℝ) (ha : 0 ≤ a) (m : ℕ) :
    scalarTail a m ≤ Real.exp a := by
  rw [scalarTail_eq_exp_sub]
  exact sub_le_self _ (Finset.sum_nonneg (fun k _ => by positivity))


/-- If [a is nonnegative](hyp:ha) and [a ≤ b](hyp:hab), then
[the scalar exponential-series tail at a is at most the tail at b for the same
natural cutoff m](goal). -/
theorem scalarTail_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (m : ℕ) :
    scalarTail a m ≤ scalarTail b m := by
  apply Summable.tsum_le_tsum _ (summable_scalarTail a m) (summable_scalarTail b m)
  intro k
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hab _) (by positivity)


/-- If [a is nonnegative](hyp:ha) and [2a ≤ m+1](hyp:hm), then
[the scalar exponential-series tail beyond m is at most twice a raised to m+1
divided by (m+1) factorial](goal). -/
theorem scalarTail_le_two_first (a : ℝ) (ha : 0 ≤ a) (m : ℕ)
    (hm : 2 * a ≤ (m : ℝ) + 1) :
    scalarTail a m ≤ 2 * a ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  have hden : a < (m : ℝ) + 2 := by
    have hm0 : (0 : ℝ) ≤ m := by positivity
    linarith
  have h := Causalean.Mathlib.Probability.GaussianMeanEmbedding.exp_series_tail_le_geometric
    m a ha hden
  have hratio : ((m : ℝ) + 2) / ((m : ℝ) + 2 - a) ≤ 2 := by
    apply (div_le_iff₀ (by linarith)).2
    linarith
  rw [scalarTail_eq_exp_sub]
  calc
    _ ≤ (a ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        (((m : ℝ) + 2) / ((m : ℝ) + 2 - a)) := h
    _ ≤ (a ^ (m + 1) / ((m + 1).factorial : ℝ)) * 2 :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := by ring


/-- For [a natural order m](hyp:m), [the factorial-tail growth scale](goal)
is m log(e+m). -/
def growth (m : ℕ) : ℝ := (m : ℝ) * Real.log (Real.exp 1 + (m : ℝ))

-- keep: Public RKHS/spectral interface retained for standalone checks and reuse.

/-- [For every natural order m, the growth scale m log(e+m) is nonnegative](goal). -/
theorem growth_nonneg (m : ℕ) : 0 ≤ growth m := by
  apply mul_nonneg (by positivity)
  apply Real.log_nonneg
  have he : (1 : ℝ) ≤ Real.exp 1 := (Real.one_le_exp_iff).2 (by norm_num)
  linarith [Nat.cast_nonneg (α := ℝ) m]


/-- [The growth scale m log(e+m) is nondecreasing as the natural order m
increases](goal). -/
theorem growth_mono : Monotone growth := by
  intro m n hmn
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have he : (1 : ℝ) ≤ Real.exp 1 := (Real.one_le_exp_iff).2 (by norm_num)
  have hlog : Real.log (Real.exp 1 + (m : ℝ)) ≤ Real.log (Real.exp 1 + (n : ℝ)) :=
    Real.log_le_log (by positivity) (by linarith)
  unfold growth
  exact mul_le_mul hmn' hlog
    (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])) (by positivity)


/-- For [a nonzero natural number n](hyp:hn), [the logarithm of n factorial
is at least n log(n) − n](goal). -/
theorem log_factorial_lower (n : ℕ) (hn : n ≠ 0) :
    (n : ℝ) * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hlog := Real.log_nonneg hn1
  have hpi : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by linarith [Real.two_le_pi])
  have h := Stirling.le_log_factorial_stirling hn
  linarith


/-- If [a ≥ 1](hyp:ha), [m ≥ 2](hyp:hm), and
[m+1 ≥ exp(2(log(a)+1))](hyp:hlarge), then [a raised to m+1 divided by
(m+1) factorial is at most exp(−m log(e+m)/4)](goal). -/
theorem firstTerm_le_decay (a : ℝ) (ha : 1 ≤ a) (m : ℕ) (hm : 2 ≤ m)
    (hlarge : Real.exp (2 * (Real.log a + 1)) ≤ (m : ℝ) + 1) :
    a ^ (m + 1) / ((m + 1).factorial : ℝ) ≤ Real.exp (-growth m / 4) := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hlogn : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hlarge' : 2 * (Real.log a + 1) ≤ Real.log ((m : ℝ) + 1) :=
    (Real.le_log_iff_exp_le hn0).2 hlarge
  have harg : Real.exp 1 + (m : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
    nlinarith [Real.exp_one_lt_three]
  have hlogcmp := Real.log_le_log (by positivity : 0 < Real.exp 1 + (m : ℝ)) harg
  rw [Real.log_pow] at hlogcmp
  norm_num only [Nat.cast_ofNat] at hlogcmp
  have hfac := log_factorial_lower (m + 1) (by omega)
  norm_num only [Nat.cast_add, Nat.cast_one] at hfac
  apply (Real.log_le_iff_le_exp (by positivity)).1
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow]
  norm_num only [Nat.cast_add, Nat.cast_one]
  unfold growth
  have h1 := mul_le_mul_of_nonneg_left hlarge' (le_of_lt hn0)
  have h2 := mul_le_mul_of_nonneg_left hlogcmp (show (0 : ℝ) ≤ m by positivity)
  nlinarith


/-- If [a is nonnegative](hyp:ha), then [there is a positive constant C
such that the scalar exponential-series tail beyond m is at most
C exp(−m log(e+m)/4) for every natural cutoff m](goal). -/
theorem scalarTail_le_fixed_decay (a : ℝ) (ha : 0 ≤ a) :
    ∃ C > 0, ∀ m : ℕ, scalarTail a m ≤ C * Real.exp (-growth m / 4) := by
  let b : ℝ := max 1 a
  have hb : 1 ≤ b := le_max_left _ _
  have hb0 : 0 ≤ b := le_trans zero_le_one hb
  have hab : a ≤ b := le_max_right _ _
  obtain ⟨N, hN⟩ := exists_nat_ge
    (max 2 (max (2 * b) (Real.exp (2 * (Real.log b + 1)))))
  have hN2 : (2 : ℝ) ≤ N := (le_max_left _ _).trans hN
  have hNb : 2 * b ≤ (N : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNe : Real.exp (2 * (Real.log b + 1)) ≤ (N : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  let C : ℝ := 2 + Real.exp (b + growth N / 4)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun m => ?_⟩
  have ham : scalarTail a m ≤ scalarTail b m := scalarTail_mono ha hab m
  by_cases hm : N ≤ m
  · have hmN : (N : ℝ) ≤ m := by exact_mod_cast hm
    have hm2 : 2 ≤ m := by exact_mod_cast (hN2.trans hmN)
    have ht := scalarTail_le_two_first b hb0 m (by linarith)
    have hf := firstTerm_le_decay b hb m hm2 (by linarith)
    have htwo : (2 : ℝ) ≤ C := by dsimp [C]; linarith [Real.exp_pos (b + growth N / 4)]
    calc
      scalarTail a m ≤ 2 * (b ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
        simpa only [mul_div_assoc] using ham.trans ht
      _ ≤ 2 * Real.exp (-growth m / 4) := mul_le_mul_of_nonneg_left hf (by norm_num)
      _ ≤ C * Real.exp (-growth m / 4) :=
        mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
  · have hg : growth m ≤ growth N := growth_mono (by omega)
    have hsmall : Real.exp b ≤
        Real.exp (b + growth N / 4) * Real.exp (-growth m / 4) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
    have heC : Real.exp (b + growth N / 4) ≤ C := by dsimp [C]; linarith
    exact (ham.trans (scalarTail_le_exp b hb0 m)).trans
      (hsmall.trans (mul_le_mul_of_nonneg_right heC (Real.exp_pos _).le))


/-- If [a is nonnegative](hyp:ha), then [there are positive constants C
and c such that, for every natural cutoff m, the sum of a raised to k divided by
k factorial over k > m is at most C exp(−cm log(e+m))](goal). -/
theorem scalarTail_exp_log_bound (a : ℝ) (ha : 0 ≤ a) :
    ∃ C > 0, ∃ c > 0, ∀ m : ℕ,
      (∑' k : {k : ℕ // m < k}, a ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) ≤
        C * Real.exp (-c * (m : ℝ) * Real.log (Real.exp 1 + (m : ℝ))) := by
  obtain ⟨C, hC, h⟩ := scalarTail_le_fixed_decay a ha
  refine ⟨C, hC, 1 / 4, by norm_num, fun m => ?_⟩
  have he : -growth m / 4 = -(1 / 4 : ℝ) * (m : ℝ) * Real.log (Real.exp 1 + (m : ℝ)) := by
    unfold growth
    ring
  simpa only [scalarTail, he] using h m

-- keep: Public RKHS/spectral interface retained for standalone checks and reuse.

/-- For [a positive Gaussian bandwidth σ](hyp:hσ), [there are positive
constants C and c such that, for every natural cutoff m, the sum of σ raised to
−2k divided by k factorial over k > m is at most C exp(−cm log(e+m))](goal). -/
theorem gaussianScalarTail_exp_log_bound (σ : ℝ) (hσ : 0 < σ) :
    ∃ C > 0, ∃ c > 0, ∀ m : ℕ,
      (∑' k : {k : ℕ // m < k}, ((σ ^ 2)⁻¹) ^ (k : ℕ) /
        ((k : ℕ).factorial : ℝ)) ≤
        C * Real.exp (-c * (m : ℝ) * Real.log (Real.exp 1 + (m : ℝ))) :=
  scalarTail_exp_log_bound _ (by positivity)

end
end Papers.CateLrNov22.Prior.GaussianScalarTail
