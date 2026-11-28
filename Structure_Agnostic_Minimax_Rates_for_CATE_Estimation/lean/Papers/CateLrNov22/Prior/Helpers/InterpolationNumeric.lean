module
public import Papers.CateLrNov22.Prior.Helpers.Kernel
public import StatLean.NonparametricStatistics.ForMathlib.TailSumRpow

/-! Scalar tail and cutoff estimates for bounded Mercer eigenfunction interpolation.
Adapted from the preserved polynomial interpolation proof, without old-paper imports. -/

public section

namespace Papers.CateLrNov22.Prior.PolynomialInterpolation
open MeasureTheory Filter StatLean.NonparametricStatistics
open scoped BigOperators ENNReal Topology

/-- If [the real sequence $w$ is summable](hyp:hw), [$p>0$](hyp:hp),
[$p<1$](hyp:hp1), [$C\geq 0$](hyp:hC), and
[$w_j\leq C(j+1)^{-1/p}$ for every nonnegative integer $j$](hyp:hcap), then
for [an integer cutoff $N\geq 1$](hyp:hN),
[the sum of $w_j$ over $j\geq N$ is at most
$C N^{1-1/p}/(1-p)$](goal). -/
theorem polynomial_sequence_tail_le (w : ℕ → ℝ) (hw : Summable w)
    (p C : ℝ) (hp : 0 < p) (hp1 : p < 1) (hC : 0 ≤ C)
    (hcap : ∀ j : ℕ, w j ≤ C * ((j + 1 : ℕ) : ℝ) ^ (-(1 / p)))
    (N : ℕ) (hN : 1 ≤ N) :
    (∑' k : ℕ, w (N + k)) ≤ C / (1 - p) * (N : ℝ) ^ (1 - 1 / p) := by
  have hs : 1 < 1 / p := (lt_div_iff₀ hp).2 (by simpa using hp1)
  have hwN : Summable (fun k : ℕ => w (N + k)) := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff N).2 hw
  have hbN : Summable (fun k : ℕ => C * (((N + 1 + k : ℕ) : ℝ) ^ (-(1 / p)))) :=
    (summable_nat_add_rpow_neg hs (N + 1)).mul_left C
  have hcomp : (∑' k : ℕ, w (N + k)) ≤
      ∑' k : ℕ, C * (((N + 1 + k : ℕ) : ℝ) ^ (-(1 / p))) := by
    apply Summable.tsum_le_tsum _ hwN hbN
    intro k
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcap (N + k)
  have htail := tsum_nat_add_rpow_neg_le hs (n := N + 1) (by omega)
  have hconst : (1 / p) / (1 / p - 1) = 1 / (1 - p) := by
    have hp0 : p ≠ 0 := hp.ne'
    have hden : 1 / p - 1 ≠ 0 := by linarith
    have hden' : 1 - p ≠ 0 := by linarith
    field_simp [hp0, hden, hden']
  have htail' : (∑' k : ℕ, (((N + 1 + k : ℕ) : ℝ) ^ (-(1 / p)))) ≤
      (1 / (1 - p)) * (N : ℝ) ^ (1 - 1 / p) := by
    simpa only [hconst, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using htail
  calc
    _ ≤ _ := hcomp
    _ = C * ∑' k : ℕ, (((N + 1 + k : ℕ) : ℝ) ^ (-(1 / p))) := tsum_mul_left
    _ ≤ C * ((1 / (1 - p)) * (N : ℝ) ^ (1 - 1 / p)) :=
      mul_le_mul_of_nonneg_left htail' hC
    _ = _ := by ring

/-- For [$R>0$](hyp:hR) and [$t>0$](hyp:ht),
[$(R/t)^p t=R^p t^{1-p}$ for every real exponent $p$](goal). -/
theorem ratio_power_mul (R t p : ℝ) (hR : 0 < R) (ht : 0 < t) :
    (R / t) ^ p * t = R ^ p * t ^ (1 - p) := by
  rw [Real.div_rpow hR.le ht.le]
  have hprod : t ^ p * t ^ (1 - p) = t := by
    rw [← Real.rpow_add ht]
    rw [show p + (1 - p) = (1 : ℝ) by ring, Real.rpow_one]
  have htne : t ^ p ≠ 0 := (Real.rpow_pos_of_pos ht p).ne'
  calc
    (R ^ p / t ^ p) * t = R ^ p * (t / t ^ p) := by ring
    _ = R ^ p * t ^ (1 - p) := by
      congr 1
      apply (div_eq_iff htne).2
      simpa only [mul_comm] using hprod.symm


/-- For [$R>0$](hyp:hR) and [$t>0$](hyp:ht),
[the square root of $(R/t)^{2p}$, multiplied by $t$, equals
$R^p t^{1-p}$ for every real exponent $p$](goal). -/
theorem cutoff_head_identity (R t p : ℝ) (hR : 0 < R) (ht : 0 < t) :
    Real.sqrt ((R / t) ^ (2 * p)) * t = R ^ p * t ^ (1 - p) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (div_nonneg hR.le ht.le)]
  have he : (2 * p) * (1 / 2 : ℝ) = p := by ring
  rw [he]
  exact ratio_power_mul R t p hR ht


/-- For [$R>0$](hyp:hR), [$t>0$](hyp:ht), and [$p>0$](hyp:hp),
[$R$ times $(R/t)^{2p}$ raised to the power $(1-1/p)/2$ equals
$R^p t^{1-p}$](goal). -/
theorem cutoff_tail_identity (R t p : ℝ) (hR : 0 < R) (ht : 0 < t) (hp : 0 < p) :
    R * ((R / t) ^ (2 * p)) ^ ((1 - 1 / p) / 2) = R ^ p * t ^ (1 - p) := by
  have hx : 0 < R / t := div_pos hR ht
  rw [← Real.rpow_mul hx.le]
  have he : (2 * p) * ((1 - 1 / p) / 2) = p - 1 := by
    field_simp [hp.ne']
  rw [he]
  have hpow : (R / t) ^ (p - 1) * (R / t) = (R / t) ^ p := by
    calc
      _ = (R / t) ^ (p - 1) * (R / t) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (R / t) ^ ((p - 1) + 1) := (Real.rpow_add hx _ _).symm
      _ = _ := by congr 1; ring
  calc
    R * (R / t) ^ (p - 1) = ((R / t) ^ (p - 1) * (R / t)) * t := by
      rw [mul_assoc, div_mul_cancel₀ R ht.ne']
      ring
    _ = (R / t) ^ p * t := by rw [hpow]
    _ = _ := ratio_power_mul R t p hR ht


/-- Suppose [$R>0$](hyp:hR), [$t>0$](hyp:ht), [$B\geq 0$](hyp:hB),
[$D\geq 0$](hyp:hD), [$\kappa>0$](hyp:hκ), [$p>0$](hyp:hp),
[$p<1$](hyp:hp1), and [$t\leq\kappa R$](hyp:htκ).
If [for every integer $N\geq 1$, $a$ is at most
$B\sqrt{N}\,t+BR\sqrt{D N^{1-1/p}}$](hyp:hsplit), then
[$a\leq \bigl(1+B(\sqrt{2}\max\{1,\kappa^p\}+\sqrt{D})\bigr)
R^p t^{1-p}$](goal). -/
theorem interpolation_numeric (a R t B D κ p : ℝ)
    (hR : 0 < R) (ht : 0 < t) (hB : 0 ≤ B) (hD : 0 ≤ D) (hκ : 0 < κ)
    (hp : 0 < p) (hp1 : p < 1) (htκ : t ≤ κ * R)
    (hsplit : ∀ N : ℕ, 1 ≤ N →
      a ≤ B * Real.sqrt (N : ℝ) * t + B * R * Real.sqrt (D * (N : ℝ) ^ (1 - 1 / p))) :
    a ≤ (1 + B * (Real.sqrt 2 * max 1 (κ ^ p) + Real.sqrt D)) * R ^ p * t ^ (1 - p) := by
  let q := (R / t) ^ (2 * p)
  let T := R ^ p * t ^ (1 - p)
  let K := max 1 (κ ^ p)
  let N := Nat.ceil (max 1 q)
  have hq : 0 < q := Real.rpow_pos_of_pos (div_pos hR ht) _
  have hT : 0 < T := mul_pos (Real.rpow_pos_of_pos hR _) (Real.rpow_pos_of_pos ht _)
  have hK : 1 ≤ K := le_max_left _ _
  have hmax : (1 : ℝ) ≤ max 1 q := le_max_left _ _
  have hN : 1 ≤ N := Nat.one_le_ceil_iff.mpr (lt_of_lt_of_le zero_lt_one hmax)
  have hNq : q ≤ (N : ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
  have hNup : (N : ℝ) ≤ 2 * max 1 q := by
    have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ max 1 q by linarith)
    change (Nat.ceil (max 1 q) : ℝ) ≤ _
    linarith
  have htK : t ≤ K * T := by
    have hpw := Real.rpow_le_rpow ht.le htκ hp.le
    rw [Real.mul_rpow hκ.le hR.le] at hpw
    have hprod : t ^ p * t ^ (1 - p) = t := by
      rw [← Real.rpow_add ht]
      rw [show p + (1 - p) = (1 : ℝ) by ring, Real.rpow_one]
    calc
      t = t ^ p * t ^ (1 - p) := hprod.symm
      _ ≤ (κ ^ p * R ^ p) * t ^ (1 - p) :=
        mul_le_mul_of_nonneg_right hpw (Real.rpow_nonneg ht.le _)
      _ = κ ^ p * T := by dsimp [T]; ring
      _ ≤ K * T := mul_le_mul_of_nonneg_right (le_max_right _ _) hT.le
  have hhead : Real.sqrt (N : ℝ) * t ≤ Real.sqrt 2 * K * T := by
    by_cases hq1 : q ≤ 1
    · have hn2 : (N : ℝ) ≤ 2 := by simpa only [max_eq_left hq1, mul_one] using hNup
      calc
        _ ≤ Real.sqrt 2 * t := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hn2) ht.le
        _ ≤ Real.sqrt 2 * (K * T) := mul_le_mul_of_nonneg_left htK (Real.sqrt_nonneg _)
        _ = _ := by ring
    · have h1q : 1 ≤ q := le_of_not_ge hq1
      have hnq : (N : ℝ) ≤ 2 * q := by simpa only [max_eq_right h1q] using hNup
      have hscale : Real.sqrt q * t = T := cutoff_head_identity R t p hR ht
      have hTK : T ≤ K * T := by nlinarith [mul_nonneg (sub_nonneg.mpr hK) hT.le]
      calc
        _ ≤ Real.sqrt (2 * q) * t := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hnq) ht.le
        _ = Real.sqrt 2 * T := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc, hscale]
        _ ≤ Real.sqrt 2 * (K * T) := mul_le_mul_of_nonneg_left hTK (Real.sqrt_nonneg _)
        _ = _ := by ring
  have hs : 1 < 1 / p := (lt_div_iff₀ hp).2 (by simpa using hp1)
  have he : (1 - 1 / p) / 2 ≤ 0 := by linarith
  have hpN : (N : ℝ) ^ ((1 - 1 / p) / 2) ≤ q ^ ((1 - 1 / p) / 2) :=
    Real.rpow_le_rpow_of_nonpos hq hNq he
  have hsqrt : Real.sqrt ((N : ℝ) ^ (1 - 1 / p)) =
      (N : ℝ) ^ ((1 - 1 / p) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg N)]
    congr 1
    ring
  have htailCore : R * Real.sqrt ((N : ℝ) ^ (1 - 1 / p)) ≤ T := by
    rw [hsqrt]
    calc
      _ ≤ R * q ^ ((1 - 1 / p) / 2) := mul_le_mul_of_nonneg_left hpN hR.le
      _ = T := cutoff_tail_identity R t p hR ht hp
  have htail : R * Real.sqrt (D * (N : ℝ) ^ (1 - 1 / p)) ≤ Real.sqrt D * T := by
    rw [Real.sqrt_mul hD]
    calc
      _ = Real.sqrt D * (R * Real.sqrt ((N : ℝ) ^ (1 - 1 / p))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htailCore (Real.sqrt_nonneg _)
  calc
    a ≤ B * Real.sqrt (N : ℝ) * t + B * R * Real.sqrt (D * (N : ℝ) ^ (1 - 1 / p)) :=
      hsplit N hN
    _ = B * (Real.sqrt (N : ℝ) * t) + B * (R * Real.sqrt (D * (N : ℝ) ^ (1 - 1 / p))) := by ring
    _ ≤ B * (Real.sqrt 2 * K * T) + B * (Real.sqrt D * T) :=
      add_le_add (mul_le_mul_of_nonneg_left hhead hB) (mul_le_mul_of_nonneg_left htail hB)
    _ = (B * (Real.sqrt 2 * K + Real.sqrt D)) * T := by ring
    _ ≤ (1 + B * (Real.sqrt 2 * K + Real.sqrt D)) * T :=
      mul_le_mul_of_nonneg_right (by linarith) hT.le
    _ = _ := by dsimp [K, T]; ring



/-- If [all weights $a_i$ are nonnegative](hyp:ha) and
[$\beta_i=0$ whenever $a_i=0$](hyp:hz), then
[over any finite index set $s$, the square of $\sum_{i\in s}\beta_i t_i$
is at most the product of $\sum_{i\in s}\beta_i^2/a_i$ and
$\sum_{i\in s}a_i t_i^2$](goal).

Division by zero is interpreted as zero, so indices with zero weight contribute
zero to both factors. -/
lemma finite_weighted_cauchy_sq_nonneg {I : Type*} (s : Finset I) (a β t : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hz : ∀ i, a i = 0 → β i = 0) :
    (∑ i ∈ s, β i * t i)^2 ≤
      (∑ i ∈ s, β i^2 / a i) * (∑ i ∈ s, a i * t i^2) := by
  let u := fun i => β i / Real.sqrt (a i)
  let v := fun i => Real.sqrt (a i) * t i
  have huv (i : I) : u i * v i = β i * t i := by
    dsimp [u, v]
    by_cases h : a i = 0
    · simp [h, hz i h]
    · have hs : Real.sqrt (a i) ≠ 0 :=
        (Real.sqrt_pos.mpr (lt_of_le_of_ne (ha i) (Ne.symm h))).ne'
      field_simp [hs]
  have hu (i : I) : u i^2 = β i^2 / a i := by
    dsimp [u]
    rw [div_pow, Real.sq_sqrt (ha i)]
  have hv (i : I) : v i^2 = a i * t i^2 := by
    dsimp [v]
    rw [mul_pow, Real.sq_sqrt (ha i)]
  simpa only [huv, hu, hv] using Finset.sum_mul_sq_le_sq_mul_sq s u v

end Papers.CateLrNov22.Prior.PolynomialInterpolation
