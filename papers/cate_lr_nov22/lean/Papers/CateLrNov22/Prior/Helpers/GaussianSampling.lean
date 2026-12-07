module
public import Papers.CateLrNov22.Prior.T22
public import Papers.CateLrNov22.Prior.Helpers.GaussianLowerScale

/-! Gaussian sampling families with radius-independent constants. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators

/-- If [B > 0](hyp:hB), [L > 0](hyp:hL), [n ≥ 1](hyp:hn), and
[the family size J is at least (BL) raised to d](hyp:hcount), then
[the square root of J/n is at least the square root of B raised to d times
n raised to −1/2 times L raised to d/2](goal). -/
lemma gaussian_sampling_size (d J n : ℕ) (B L : ℝ)
    (hB : 0 < B) (hL : 0 < L) (hn : 1 ≤ n)
    (hcount : (B*L)^d ≤ (J : ℝ)) :
    Real.sqrt (B^d) * (n : ℝ)^(-1/2 : ℝ) * L^((d : ℝ)/2) ≤
      Real.sqrt (J/(n : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have heq : Real.sqrt (B^d) * (n : ℝ)^(-1/2 : ℝ) * L^((d : ℝ)/2) =
      Real.sqrt ((B*L)^d/(n : ℝ)) := by
    rw [Real.sqrt_div (by positivity), mul_pow, Real.sqrt_mul (by positivity)]
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul hB.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    rw [show (-1/2 : ℝ) = -(1/2) by ring, Real.rpow_neg hn0.le]
    rw [show (d : ℝ)/2 = (d : ℝ)*(1/2) by ring]
    ring
  rw [heq]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hcount hn0.le)

/-- For [d ≥ 1](hyp:hd) and [positive Gaussian bandwidth σ](hyp:hsigma),
[there are positive constants c_R, C_R, Γ, and c_S, independent of the radius,
such that for every exponent r ≥ 2 and radius R⋆ > 0, all sufficiently large
sample sizes n ≥ 1 admit a localized Gaussian Hilbert space packing family of
size J with constants c_R, C_R, Γ and a localization parameter Λ, for which
√(J/n) is at least c_S n^(−1/2) times the Gaussian log-log scale of nR⋆²
raised to d/2](goal). -/
lemma gaussian_sampling_families_native (d : ℕ) (sigma : ℝ) (hd : 1 ≤ d)
    (hsigma : 0 < sigma) :
    ∃ cR CR Gamma cS : ℝ, 0 < cR ∧ 0 < CR ∧ 0 < Gamma ∧ 0 < cS ∧
      ∀ r : ℝ≥0∞, 2 ≤ r → ∀ Rstar : ℝ, 0 < Rstar → ∃ n0 : ℕ,
        ∀ n : ℕ, n0 ≤ n → 1 ≤ n →
          ∃ J : ℕ, ∃ psi : Fin J → GaussianH d sigma, ∃ Lambda : ℝ,
            assumption_localized_rkhs_packing_family (cubeMeasure d) r n J psi
              cR CR Gamma Lambda Rstar ∧
            cS*(n : ℝ)^(-1/2 : ℝ)*gauss_scale (n*Rstar^2)^((d : ℝ)/2) ≤
              Real.sqrt (J/(n : ℝ)) := by
  classical
  obtain ⟨A1, hA1, m0, hm0, cR, CR, Gamma, C, hcR, hCR, hGamma, hC, hfam⟩ :=
    gaussian_flat_family_native d hd sigma hsigma
  obtain ⟨A, Z, hA, hA1', hZ, hcut⟩ :=
    gaussian_lower_hilbert_cutoff C 1 0 hC zero_lt_one (le_refl 0)
  let B := A/(4*A1)
  have hA1pos : 0 < A1 := by linarith
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨cR, CR, Gamma, Real.sqrt (B^d), hcR, hCR, hGamma,
    Real.sqrt_pos.2 (pow_pos hB d), ?_⟩
  intro r hr Rstar hRstar
  obtain ⟨Z1, hZ1, hlarge⟩ := gaussian_lower_scale_eventually_large
    (2*((m0 : ℝ)+2)/A)
  obtain ⟨n0, hn0⟩ := exists_nat_ge (max Z Z1 / Rstar^2)
  refine ⟨n0, ?_⟩
  intro n hn hn1
  have hnreal : (n0 : ℝ) ≤ n := by exact_mod_cast hn
  have hR2 : 0 < Rstar^2 := sq_pos_of_pos hRstar
  have hz : max Z Z1 ≤ (n : ℝ)*Rstar^2 :=
    (div_le_iff₀ hR2).mp (hn0.trans hnreal)
  have hzZ := (le_max_left Z Z1).trans hz
  have hzZ1 := (le_max_right Z Z1).trans hz
  have hzpos : 0 < (n : ℝ)*Rstar^2 := lt_of_lt_of_le (by linarith : 0 < Z) hzZ
  have hL : 0 < gauss_scale ((n : ℝ)*Rstar^2) :=
    GaussianLogScale.ell_pos hzpos.le
  let W := A*gauss_scale ((n : ℝ)*Rstar^2)
  have hW : 2*((m0 : ℝ)+2) ≤ W := by
    have hh := (div_le_iff₀ hA).mp (hlarge _ hzZ1)
    simpa only [mul_comm] using hh
  let m := Nat.floor W
  have hmW : (m : ℝ) ≤ W := Nat.floor_le (by positivity)
  have hmhalf : W/2 ≤ (m : ℝ) := by
    have hh : W < (m : ℝ)+1 := Nat.lt_floor_add_one W
    linarith
  have hmm0 : m0 ≤ m := by
    have hh : (m0 : ℝ) ≤ m := by linarith
    exact_mod_cast hh
  have hm1 : (1 : ℝ) ≤ m := by linarith [(Nat.cast_nonneg m0 : (0 : ℝ) ≤ m0)]
  obtain ⟨hcount, psi, Lambda, hLambda, hflat, hbudget⟩ := hfam m hmm0
  let J := (⌊(m : ℝ)/A1⌋₊)^d
  have hcount' : (B*gauss_scale ((n : ℝ)*Rstar^2))^d ≤ (J : ℝ) := by
    apply le_trans (pow_le_pow_left₀ (by positivity) ?_ d) hcount
    dsimp only [B]
    apply (le_div_iff₀ (by positivity : 0 < 2*A1)).2
    dsimp only [W] at hmhalf
    convert hmhalf using 1 <;> first | rfl | (field_simp; ring)
  have hJ : 1 ≤ J := by
    have hh : (0 : ℝ) < J := (pow_pos (mul_pos hB hL) d).trans_le hcount'
    exact Nat.one_le_iff_ne_zero.2 (by exact_mod_cast ne_of_gt hh)
  refine ⟨J, psi, Lambda, ?_, gaussian_sampling_size d J n B _ hB hL hn1 hcount'⟩
  refine ⟨hJ, hcR, hCR, hGamma, hLambda, ?_, ?_⟩
  · refine ⟨hflat.1, ?_, hflat.2.2⟩
    intro omega
    refine ⟨(hflat.2.1 omega).1, ?_⟩
    have hm := (kernel_measurable_memLp (GaussianH d sigma) 1
      (gaussian_setup d sigma hsigma) (∑ k, sign (omega k) • psi k) ⊤).1
    exact (eLpNorm_le_eLpNorm_of_exponent_le le_top hm.aestronglyMeasurable).trans
      (hflat.2.1 omega).2
  · apply hbudget.trans
    simpa only [Real.rpow_zero, mul_one, one_mul] using
      hcut ((n : ℝ)*Rstar^2) m hzZ hm1 hmW

/-- Assume [d ≥ 1](hyp:hd), [positive Gaussian bandwidth σ](hyp:hsigma), and
[every Gaussian Hilbert space member converges in Hilbert norm to its
rectangular feature truncations as the cutoff tends to infinity](hyp:hconv). Then [there are positive
constants c_R, C_R, Γ, and c_S, independent of the radius, such that for every
r ≥ 2 and R⋆ > 0, all sufficiently large sample sizes n ≥ 1 admit a localized
Gaussian Hilbert space packing family of size J with constants c_R, C_R, Γ and
a localization parameter Λ, with √(J/n) at least c_S n^(−1/2) times the
Gaussian log-log scale of nR⋆² raised to d/2](goal). -/
lemma gaussian_sampling_families (d : ℕ) (sigma : ℝ) (hd : 1 ≤ d)
    (hsigma : 0 < sigma) (hconv : assumption_pin_22 d sigma) :
    ∃ cR CR Gamma cS : ℝ, 0 < cR ∧ 0 < CR ∧ 0 < Gamma ∧ 0 < cS ∧
      ∀ r : ℝ≥0∞, 2 ≤ r → ∀ Rstar : ℝ, 0 < Rstar → ∃ n0 : ℕ,
        ∀ n : ℕ, n0 ≤ n → 1 ≤ n →
          ∃ J : ℕ, ∃ psi : Fin J → GaussianH d sigma, ∃ Lambda : ℝ,
            assumption_localized_rkhs_packing_family (cubeMeasure d) r n J psi
              cR CR Gamma Lambda Rstar ∧
            cS*(n : ℝ)^(-1/2 : ℝ)*gauss_scale (n*Rstar^2)^((d : ℝ)/2) ≤
              Real.sqrt (J/(n : ℝ)) := by
  exact gaussian_sampling_families_native d sigma hd hsigma

end Papers.CateLrNov22.Prior
