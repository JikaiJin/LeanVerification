module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic

/-! Scalar conversion of finite periodic frequency counts into exact two-sided power bounds. -/

public section

noncomputable section
namespace Papers.CateLrNov22.Prior.PeriodicCapacityPower

/-- If [the natural number n is at least one](hyp:hn), [the real power
$n^{1/d}$ is at least one](goal). -/
lemma root_ge_one (d : ℕ) (n : ℕ) (hn : 1≤n) :
    1 ≤ (n : ℝ)^((d : ℝ)⁻¹) :=
  Real.one_le_rpow (by exact_mod_cast hn) (by positivity)

/-- If [the dimension d is positive](hyp:hd), [raising the real power
$n^{1/d}$ to the natural power d recovers n for every natural number n](goal). -/
lemma root_power (d : ℕ) (hd : 0<d) (n : ℕ) :
    ((n : ℝ)^((d : ℝ)⁻¹))^d = n :=
  Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) hd.ne'

/-- If [d is positive](hyp:hd), [raising the square of $n^{1/d}$ to the
power −s gives $n^{-2s/d}$ for every real s and natural number n](goal). -/
lemma root_energy (d : ℕ) (hd : 0<d) (s : ℝ) (n : ℕ) :
    (((n : ℝ)^((d : ℝ)⁻¹))^2)^(-s) = (n : ℝ)^(-(2*s/(d : ℝ))) := by
  rw [← Real.rpow_natCast,← Real.rpow_mul (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    ← Real.rpow_mul (Nat.cast_nonneg n)]
  congr 1
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp
  ring

/-- Suppose [d is positive](hyp:hd), [s is positive](hyp:hs), and
[the sequence w satisfies $w(n)≤(1+4π^2(m+1)^2)^{-s}$ whenever
$(2m+1)^d≤n$](hyp:hupper). For [n at least one](hyp:hn),
[the weight w(n) is at most $n^{-2s/d}$](goal). -/
lemma upper_power (d : ℕ) (hd : 0<d) (s : ℝ) (hs : 0<s) (w : ℕ → ℝ)
    (hupper : ∀ m n : ℕ, (2*m+1)^d ≤ n → w n ≤ (1+4*Real.pi^2*((m : ℝ)^2+1))^(-s))
    (n : ℕ) (hn : 1≤n) : w n ≤ (n : ℝ)^(-(2*s/(d : ℝ))) := by
  let r : ℝ := (n : ℝ)^((d : ℝ)⁻¹)
  let m : ℕ := ⌊(r-1)/2⌋₊
  have hr1 : 1≤r := root_ge_one d n hn
  have hm0 : (0 : ℝ)≤m := Nat.cast_nonneg m
  have hfloor : (m : ℝ) ≤ (r-1)/2 := Nat.floor_le (by linarith)
  have hmr : 2*(m : ℝ)+1 ≤ r := by linarith
  have hp : (2*(m : ℝ)+1)^d ≤ r^d := pow_le_pow_left₀ (by positivity) hmr d
  have hrpow : r^d = (n : ℝ) := root_power d hd n
  rw [hrpow] at hp
  have hrank : (2*m+1)^d ≤ n := by exact_mod_cast hp
  have hnext : (r-1)/2 < (m : ℝ)+1 := Nat.lt_floor_add_one _
  have hscale : r ≤ 3*((m : ℝ)+1) := by linarith
  have hsq : r^2 ≤ 9*((m : ℝ)+1)^2 := by
    have hprod : 0 ≤ (3*((m : ℝ)+1)-r)*(3*((m : ℝ)+1)+r) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hpi : (18 : ℝ) ≤ 4*Real.pi^2 := by nlinarith [Real.pi_gt_three]
  have hbase : r^2 ≤ 1+4*Real.pi^2*((m : ℝ)^2+1) := by
    have hm : ((m : ℝ)+1)^2 ≤ 2*((m : ℝ)^2+1) := by nlinarith [sq_nonneg ((m : ℝ)-1)]
    nlinarith [mul_le_mul_of_nonneg_right hpi (by positivity : 0 ≤ (m : ℝ)^2+1)]
  calc
    w n ≤ (1+4*Real.pi^2*((m : ℝ)^2+1))^(-s) := hupper m n hrank
    _ ≤ (r^2)^(-s) := Real.rpow_le_rpow_of_nonpos (by nlinarith) hbase (by linarith)
    _ = _ := root_energy d hd s n

/-- Suppose [d is positive](hyp:hd), [s is positive](hyp:hs),
[w is nonincreasing](hyp:hanti), and [for every m, the weight at index
$(2m+1)^d-1$ is at least $(1+4π^2d^2m^2)^{-s}$](hyp:hlower).
For [j at least one](hyp:hj), [the weight w(j−1) is at least
$(1+16π^2d^2)^{-s}j^{-2s/d}$](goal). -/
lemma lower_power (d : ℕ) (hd : 0<d) (s : ℝ) (hs : 0<s) (w : ℕ → ℝ)
    (hanti : Antitone w)
    (hlower : ∀ m : ℕ, (1+4*Real.pi^2*(d : ℝ)^2*(m : ℝ)^2)^(-s) ≤ w ((2*m+1)^d-1))
    (j : ℕ) (hj : 1≤j) :
    (1+16*Real.pi^2*(d : ℝ)^2)^(-s) * (j : ℝ)^(-(2*s/(d : ℝ))) ≤ w (j-1) := by
  let r : ℝ := (j : ℝ)^((d : ℝ)⁻¹)
  let m : ℕ := ⌈r⌉₊
  have hr1 : 1≤r := root_ge_one d j hj
  have hm0 : (0 : ℝ)≤m := Nat.cast_nonneg m
  have hceil : r ≤ (m : ℝ) := Nat.le_ceil _
  have hmhi : (m : ℝ) ≤ 2*r := by
    have hh : (m : ℝ)<r+1 := Nat.ceil_lt_add_one (by linarith : 0≤r)
    linarith
  have hmr : r ≤ 2*(m : ℝ)+1 := by linarith
  have hp : r^d ≤ (2*(m : ℝ)+1)^d := pow_le_pow_left₀ (by linarith) hmr d
  have hrpow : r^d = (j : ℝ) := root_power d hd j
  rw [hrpow] at hp
  have hrank : j ≤ (2*m+1)^d := by exact_mod_cast hp
  have hsq : (m : ℝ)^2 ≤ 4*r^2 := by
    have hprod : 0 ≤ (2*r-(m : ℝ))*(2*r+(m : ℝ)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hr2 : 1 ≤ r^2 := by nlinarith
  have hbase : 1+4*Real.pi^2*(d : ℝ)^2*(m : ℝ)^2 ≤
      (1+16*Real.pi^2*(d : ℝ)^2)*r^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0≤4*Real.pi^2*(d : ℝ)^2)]
  calc
    _ = ((1+16*Real.pi^2*(d : ℝ)^2)*r^2)^(-s) := by
      rw [Real.mul_rpow (by positivity) (sq_nonneg _),root_energy d hd s j]
    _ ≤ (1+4*Real.pi^2*(d : ℝ)^2*(m : ℝ)^2)^(-s) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith)
    _ ≤ w ((2*m+1)^d-1) := hlower m
    _ ≤ w (j-1) := hanti (Nat.sub_le_sub_right hrank 1)

/-- Suppose [d is positive](hyp:hd), [s is positive](hyp:hs),
[w is nonincreasing](hyp:hanti), [the bound
$w(n)≤(1+4π^2(m+1)^2)^{-s}$ holds whenever $(2m+1)^d≤n$](hyp:hupper),
and [for every m, $w((2m+1)^d-1)≥(1+4π^2dm^2)^{-s}$](hyp:hlower).
Then [there are constants $0<c≤C$ such that, for every positive integer j,
the weight w(j−1) lies between $cj^{-2s/d}$ and $Cj^{-2s/d}$](goal). -/
lemma source_bounds (d : ℕ) (hd : 0<d) (s : ℝ) (hs : 0<s) (w : ℕ → ℝ)
    (hanti : Antitone w)
    (hupper : ∀ m n : ℕ, (2*m+1)^d ≤ n → w n ≤ (1+4*Real.pi^2*((m : ℝ)^2+1))^(-s))
    (hlower : ∀ m : ℕ, (1+4*Real.pi^2*(d : ℝ)^2*(m : ℝ)^2)^(-s) ≤ w ((2*m+1)^d-1)) :
    ∃ c C : ℝ, 0<c ∧ c≤C ∧ ∀ j : ℕ, 1≤j →
      c*(j : ℝ)^(-(2*s/(d : ℝ))) ≤ w (j-1) ∧
      w (j-1) ≤ C*(j : ℝ)^(-(2*s/(d : ℝ))) := by
  let c : ℝ := (1+16*Real.pi^2*(d : ℝ)^2)^(-s)
  let e : ℝ := 2*s/(d : ℝ)
  let C : ℝ := max c (max (w 0) (2^e))
  have hc : 0<c := by dsimp [c];positivity
  have hC : c≤C := le_max_left _ _
  have he : 0<e := div_pos (by positivity) (by exact_mod_cast hd)
  refine ⟨c,C,hc,hC,?_⟩
  intro j hj
  refine ⟨lower_power d hd s hs w hanti hlower j hj,?_⟩
  by_cases hj1 : j=1
  · subst j
    simp only [Nat.sub_self,Nat.cast_one,Real.one_rpow,mul_one]
    exact (le_max_left (w 0) (2^e)).trans (le_max_right c _)
  · have hj2 : 2≤j := by omega
    let n : ℕ := j-1
    have hn : 1≤n := by dsimp [n];omega
    have hnR : (n : ℝ) = (j : ℝ)-1 := by
      dsimp [n]
      rw [Nat.cast_sub (by omega : 1≤j)]
      norm_num
    have hhalf : (j : ℝ)/2 ≤ (n : ℝ) := by
      have hjR : (2 : ℝ)≤j := by exact_mod_cast hj2
      linarith
    have heC : (2 : ℝ)^e ≤ C := (le_max_right (w 0) _).trans (le_max_right c _)
    calc
      _ ≤ (n : ℝ)^(-e) := upper_power d hd s hs w hupper n hn
      _ ≤ ((j : ℝ)/2)^(-e) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (by linarith)
      _ = (2 : ℝ)^e * (j : ℝ)^(-e) := by
        rw [Real.div_rpow (Nat.cast_nonneg j) (by positivity),Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),div_inv_eq_mul]
        ring
      _ ≤ C*(j : ℝ)^(-e) := mul_le_mul_of_nonneg_right heC (Real.rpow_nonneg (Nat.cast_nonneg j) _)

end Papers.CateLrNov22.Prior.PeriodicCapacityPower
