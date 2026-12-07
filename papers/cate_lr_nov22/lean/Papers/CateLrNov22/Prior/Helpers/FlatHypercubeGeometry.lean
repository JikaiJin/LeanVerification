module
public import Papers.CateLrNov22.Prior.Helpers.TestingDefinitions

/-! Actual signed RKHS families, their population distances and class membership. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory StatLean.NonparametricStatistics
open scoped ENNReal BigOperators

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]

/-- If [the square root of the kernel diagonal is bounded by κ at every point](hyp:hk),
then [the absolute value of any RKHS function at any point is at most κ times its RKHS norm](goal). -/
lemma packing_evaluation_bound (kappa : ℝ)
    (hk : ∀ x, Real.sqrt (scalarKernel H x x) ≤ kappa) (f : H) (x : X) :
    ‖f x‖ ≤ kappa * ‖f‖ := by
  have hn : ‖kernelFun H x‖ = Real.sqrt (scalarKernel H x x) := by
    rw [scalarKernel_eq_inner, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  exact (norm_apply_le f x).trans
    (mul_le_mul_of_nonneg_right (hn ▸ hk x) (norm_nonneg f))

/-- If [every RKHS function is measurable](hyp:hm) and [the square root of the kernel
diagonal is bounded by κ](hyp:hk), then [every RKHS function has a finite population
second moment under the probability measure](goal). -/
lemma packing_kernel_memLp (PX : Measure X) [IsProbabilityMeasure PX]
    (kappa : ℝ) (hm : ∀ f : H, Measurable (fun x => f x))
    (hk : ∀ x, Real.sqrt (scalarKernel H x x) ≤ kappa) (f : H) :
    MemLp (fun x => f x) 2 PX := by
  exact MemLp.of_bound (hm f).aestronglyMeasurable (kappa * ‖f‖)
    (ae_of_all _ (packing_evaluation_bound kappa hk f))

/-- If [every RKHS function is measurable](hyp:hm) and [the square root of the kernel
diagonal is bounded by κ](hyp:hk), then [the distance between the population L²
representatives of two functions equals the population L² norm of their difference](goal). -/
lemma packing_kernelL2_dist (PX : Measure X) [IsProbabilityMeasure PX]
    (kappa : ℝ) (hm : ∀ f : H, Measurable (fun x => f x))
    (hk : ∀ x, Real.sqrt (scalarKernel H x x) ≤ kappa) (f g : H) :
    dist (kernelL2 PX f) (kernelL2 PX g) = kernelNorm PX 2 (f-g) := by
  have hf := packing_kernel_memLp PX kappa hm hk f
  have hg := packing_kernel_memLp PX kappa hm hk g
  have hfg := packing_kernel_memLp PX kappa hm hk (f-g)
  have heq : kernelL2 PX (f-g) = kernelL2 PX f - kernelL2 PX g := by
    simp only [kernelL2, dif_pos hf, dif_pos hg, dif_pos hfg]
    simpa only [RKHS.coe_sub] using hf.toLp_sub hg
  rw [dist_eq_norm, ← heq, kernelL2, dif_pos hfg, Lp.norm_toLp]
  rfl

/-- For two Boolean sign vectors and an amplitude a, [the sum of squared differences
between their scaled signs equals four times a squared times their Hamming distance](goal). -/
lemma packing_sign_square_sum {J : ℕ} (omega omega' : Fin J → Bool) (a : ℝ) :
    (∑ j, (a * (sign (omega j) - sign (omega' j)))^2) =
      4*a^2*(hamming omega omega' : ℝ) := by
  classical
  rw [hamming, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  cases omega j <;> cases omega' j <;> simp [sign] <;> ring

/-- For any finite family of RKHS functions, two Boolean sign vectors and an amplitude a,
[the difference of the scaled signed sums is the sum of the functions weighted by
a times the corresponding sign differences](goal). -/
lemma packing_signed_sub {J : ℕ} (psi : Fin J → H) (omega omega' : Fin J → Bool)
    (a : ℝ) :
    a • (∑ j, sign (omega j) • psi j) - a • (∑ j, sign (omega' j) • psi j) =
      ∑ j, (a * (sign (omega j) - sign (omega' j))) • psi j := by
  simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, smul_smul, ← sub_smul,
    mul_sub]

/-- Suppose [every RKHS function is measurable](hyp:hm), [the square root of the kernel
diagonal is bounded by κ](hyp:hk), and, for [the Lʳ exponent r](hyp:r), [the family has
population Riesz bounds cR and CR, signed Lʳ bound Γ√J and signed RKHS energy bound ΛJ](hyp:hflat).
Then [the squared population L² distance between two amplitude-a signed sums is at
least 4cR a² times their Hamming distance, and the squared population L² norm of
their difference is at most 4CR a² times that distance](goal). -/
lemma packing_signed_dist_sq (PX : Measure X) [IsProbabilityMeasure PX]
    (kappa : ℝ) (hm : ∀ f : H, Measurable (fun x => f x))
    (hk : ∀ x, Real.sqrt (scalarKernel H x x) ≤ kappa)
    {J : ℕ} (psi : Fin J → H) (r : ℝ≥0∞) (cR CR Gamma Lambda a : ℝ)
    (hflat : flat_family PX r J psi cR CR Gamma Lambda)
    (omega omega' : Fin J → Bool) :
    4*cR*a^2*(hamming omega omega' : ℝ) ≤
      dist (kernelL2 PX (a • ∑ j, sign (omega j) • psi j))
        (kernelL2 PX (a • ∑ j, sign (omega' j) • psi j))^2 ∧
    kernelNorm PX 2 ((a • ∑ j, sign (omega j) • psi j) -
      (a • ∑ j, sign (omega' j) • psi j))^2 ≤
      4*CR*a^2*(hamming omega omega' : ℝ) := by
  have hb := (hflat.1 (fun j => a * (sign (omega j) - sign (omega' j)))).2
  rw [packing_sign_square_sum] at hb
  rw [packing_kernelL2_dist PX kappa hm hk, packing_signed_sub]
  constructor
  · nlinarith [hb.1]
  · nlinarith [hb.2]

/-- Suppose [κ is nonnegative](hyp:hk0), [the RKHS radius R₀ is positive](hyp:hR),
[the essential-supremum cap c∞ is positive](hyp:hc), and [the square root of the
kernel diagonal is bounded by κ](hyp:hk). For [the Lʳ exponent r](hyp:r), suppose
[the amplitude a is nonnegative](hyp:ha), [a²n is at most one](hyp:han),
[aΓ√J is at most t](hyp:hat), [the family has population Riesz bounds cR and CR,
signed Lʳ bound Γ√J and signed RKHS energy bound ΛJ](hyp:hflat), and
[JΛ is at most n times the square of the minimum of R₀ and c∞/(1+κ)](hyp:hbudget).
Then [every amplitude-a signed sum belongs to the class with RKHS norm at most R₀,
population Lʳ norm at most t and essential supremum at most c∞](goal). -/
lemma packing_signed_mem (PX : Measure X) [IsProbabilityMeasure PX]
    (kappa R0 cInfinity t : ℝ) (hk0 : 0 ≤ kappa) (hR : 0 < R0)
    (hc : 0 < cInfinity)
    (hk : ∀ x, Real.sqrt (scalarKernel H x x) ≤ kappa)
    {n J : ℕ} (psi : Fin J → H) (r : ℝ≥0∞) (cR CR Gamma Lambda a : ℝ)
    (ha : 0 ≤ a) (han : a^2*(n : ℝ) ≤ 1)
    (hat : a*(Gamma*Real.sqrt J) ≤ t)
    (hflat : flat_family PX r J psi cR CR Gamma Lambda)
    (hbudget : (J : ℝ)*Lambda ≤ n*(min R0 (cInfinity/(1+kappa)))^2)
    (omega : Fin J → Bool) :
    a • (∑ j, sign (omega j) • psi j) ∈ auxiliaryClass PX r R0 cInfinity t := by
  let Rstar := min R0 (cInfinity/(1+kappa))
  have hstar : 0 ≤ Rstar := le_min hR.le (div_nonneg hc.le (by linarith))
  have hH : ‖a • (∑ j, sign (omega j) • psi j)‖ ≤ Rstar := by
    have hsq := mul_le_mul_of_nonneg_left (hflat.2.2 omega) (sq_nonneg a)
    have hb := mul_le_mul_of_nonneg_left hbudget (sq_nonneg a)
    have hn := mul_le_mul_of_nonneg_right han (sq_nonneg Rstar)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    nlinarith [sq_nonneg (a * ‖∑ j, sign (omega j) • psi j‖ - Rstar)]
  refine ⟨hH.trans (min_le_left _ _), ?_, ?_⟩
  · have hs := (hflat.2.1 omega).2
    change eLpNorm (fun x => (a • (∑ j, sign (omega j) • psi j)) x) r PX ≤ _
    simp only [RKHS.coe_smul]
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg ha]
    exact (mul_le_mul_right hs _).trans
      ((ENNReal.ofReal_mul ha).symm.trans_le (ENNReal.ofReal_le_ofReal hat))
  · apply eLpNormEssSup_le_of_ae_bound
    apply ae_of_all
    intro x
    apply (packing_evaluation_bound kappa hk _ x).trans
    have he : Rstar*(1+kappa) ≤ cInfinity :=
      (le_div_iff₀ (by linarith : 0 < 1+kappa)).mp (min_le_right R0 _)
    nlinarith [mul_le_mul_of_nonneg_left hH hk0]

/-- If [n is positive](hyp:hn), [J is positive](hyp:hJ), [Γ is positive](hyp:hG),
[t is positive](hyp:ht), [ε is positive](hyp:heps), and [ε is at most one](hyp:heps1),
then [the amplitude a = ε min(1/√n, t/(Γ√J)) is positive, satisfies a²n ≤ ε² and
aΓ√J ≤ t, and obeys a√J = ε min(t/Γ, √(J/n))](goal). -/
lemma packing_amplitude_bounds (n J Gamma t eps : ℝ)
    (hn : 0 < n) (hJ : 0 < J) (hG : 0 < Gamma) (ht : 0 < t)
    (heps : 0 < eps) (heps1 : eps ≤ 1) :
    let a := eps * min (1/Real.sqrt n) (t/(Gamma*Real.sqrt J))
    0 < a ∧ a^2*n ≤ eps^2 ∧ a*(Gamma*Real.sqrt J) ≤ t ∧
      a*Real.sqrt J = eps*min (t/Gamma) (Real.sqrt (J/n)) := by
  dsimp only
  have hsn := Real.sqrt_pos.2 hn
  have hsJ := Real.sqrt_pos.2 hJ
  let q := min (1/Real.sqrt n) (t/(Gamma*Real.sqrt J))
  have hq : 0 < q := lt_min (div_pos one_pos hsn) (div_pos ht (mul_pos hG hsJ))
  have hqn : q*Real.sqrt n ≤ 1 :=
    (le_div_iff₀ hsn).mp (min_le_left _ _)
  have hqt : q*(Gamma*Real.sqrt J) ≤ t :=
    (le_div_iff₀ (mul_pos hG hsJ)).mp (min_le_right _ _)
  refine ⟨mul_pos heps hq, ?_, ?_, ?_⟩
  · have hsq : q^2*n ≤ 1 := by
      have hh := mul_self_le_mul_self (mul_nonneg hq.le hsn.le) hqn
      simpa only [← pow_two, mul_pow, Real.sq_sqrt hn.le, one_pow] using hh
    have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg eps)
    nlinarith
  · have hh := mul_le_mul_of_nonneg_left hqt heps.le
    have ht' := mul_le_mul_of_nonneg_right heps1 ht.le
    nlinarith
  · rw [mul_assoc, min_mul_of_nonneg _ _ hsJ.le, Real.sqrt_div hJ.le]
    congr 1
    rw [min_comm]
    congr 1 <;> field_simp

end Papers.CateLrNov22.Prior
