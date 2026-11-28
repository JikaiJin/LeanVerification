module
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic

/-! Polynomial scale selection and exact sampling-rate algebra. -/

public section

namespace Papers.CateLrNov22.Prior
open Filter
open scoped Topology

/-- If [D is positive](hyp:hD), [the radius R is positive](hyp:hR), [the exponent p is
positive](hyp:hp), [the sample size n is at least one](hyp:hn), and [the family size J is
at least D times the product of n and R squared, with that product raised to power p
divided by one plus p](hyp:hcount), then [the square root of the ratio of J to n is at
least the square root of D times R to power
p divided by one plus p, times n to power minus one divided by twice one plus p](goal). -/
lemma polynomial_sampling_size (p D R : ℝ) (J n : ℕ) (hD : 0 < D)
    (hR : 0 < R) (hp : 0 < p) (hn : 1 ≤ n)
    (hcount : D*((n : ℝ)*R^2)^(p/(1+p)) ≤ (J : ℝ)) :
    Real.sqrt D*R^(p/(1+p))*(n : ℝ)^(-1/(2*(1+p))) ≤
      Real.sqrt (J/(n : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hp1 : 1+p ≠ 0 := ne_of_gt (by linarith : 0 < 1+p)
  have heq : Real.sqrt (D*((n : ℝ)*R^2)^(p/(1+p))/(n : ℝ)) =
      Real.sqrt D*R^(p/(1+p))*(n : ℝ)^(-1/(2*(1+p))) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hD.le]
    simp only [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ)*R^2),
      Real.mul_rpow hn0.le (sq_nonneg R), ← Real.rpow_natCast,
      ← Real.rpow_mul hR.le]
    have heR : (2 : ℝ)*(p/(1+p)*(1/2)) = p/(1+p) := by ring
    norm_num only [Nat.cast_ofNat]
    rw [heR]
    have hen : p/(1+p)*(1/2) - 1/2 = -1/(2*(1+p)) := by
      field_simp
      ring
    rw [mul_assoc, mul_comm ((n : ℝ) ^ _) (R ^ _), ← mul_assoc,
      mul_div_assoc, ← Real.rpow_sub hn0, hen]
    ring
  rw [← heq]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hcount hn0.le)

/-- If [the exponent p is positive](hyp:hp), [the scale cutoff tau0 is positive](hyp:htau0),
[the family-size constant cN is positive](hyp:hcN), and [the Hilbert energy constant CH
is positive](hyp:hCH), then [there is a positive constant D such that, for every positive
radius R and all sufficiently large positive sample sizes n, some positive tau at most
tau0 makes cN times tau to power minus twice p at least one and equal to D times the
product of n and R squared raised to power p divided by one plus p, while rounding this count up and
multiplying by CH divided by tau squared stays within n times R squared](goal). -/
lemma tiled_sampling_scale (p tau0 cN CH : ℝ) (hp : 0 < p)
    (htau0 : 0 < tau0) (hcN : 0 < cN) (hCH : 0 < CH) :
    ∃ D : ℝ, 0 < D ∧ ∀ R : ℝ, 0 < R → ∃ n0 : ℕ,
      ∀ n : ℕ, n0 ≤ n → 1 ≤ n → ∃ tau : ℝ,
        0 < tau ∧ tau ≤ tau0 ∧ 1 ≤ cN*tau^(-2*p) ∧
        (⌈cN*tau^(-2*p)⌉₊ : ℝ)*(CH/tau^2) ≤ (n : ℝ)*R^2 ∧
        cN*tau^(-2*p) = D*((n : ℝ)*R^2)^(p/(1+p)) := by
  let q := 1/(2*(1+p))
  let A := (2*cN*CH)^q
  let D := cN*A^(-2*p)
  have hp1 : 0 < 1+p := by linarith
  have hq : 0 < q := by dsimp [q]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hbudgetA : 2*cN*CH*A^(-2*(1+p)) = 1 := by
    dsimp only [A]
    rw [← Real.rpow_mul (by positivity : 0 ≤ 2*cN*CH)]
    have hpow : q*(-2*(1+p)) = -1 := by dsimp [q]; field_simp <;> ring
    rw [hpow, Real.rpow_neg_one, mul_inv_cancel₀ (by positivity)]
  refine ⟨D, hD, ?_⟩
  intro R hR
  have hR2 : 0 < R^2 := sq_pos_of_pos hR
  have hz : Tendsto (fun n : ℕ => (n : ℝ)*R^2) atTop atTop :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).atTop_mul_const hR2
  have ht : Tendsto (fun n : ℕ => A*((n : ℝ)*R^2)^(-q)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using ((tendsto_rpow_neg_atTop hq).comp hz).const_mul A
  have hcount : Tendsto (fun n : ℕ => D*((n : ℝ)*R^2)^(p/(1+p))) atTop atTop :=
    ((tendsto_rpow_atTop (div_pos hp hp1)).comp hz).const_mul_atTop hD
  have hsmall := ht.eventually (gt_mem_nhds htau0)
  have hlarge := hcount.eventually (eventually_ge_atTop 1)
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (hsmall.and hlarge)
  refine ⟨n0, ?_⟩
  intro n hn hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
  let z := (n : ℝ)*R^2
  have hzpos : 0 < z := mul_pos hnpos hR2
  let tau := A*z^(-q)
  have htau : 0 < tau := by dsimp [tau]; positivity
  have hpower (a : ℝ) : tau^a = A^a*z^(-q*a) := by
    dsimp only [tau]
    rw [Real.mul_rpow hA.le (by positivity), ← Real.rpow_mul hzpos.le]
  have hidentity : cN*tau^(-2*p) = D*z^(p/(1+p)) := by
    rw [hpower]
    dsimp only [D]
    have he : -q*(-2*p) = p/(1+p) := by dsimp [q]; field_simp <;> ring
    rw [he]
    ring
  have hlarge' : 1 ≤ cN*tau^(-2*p) := by rw [hidentity]; exact (hn0 n hn).2
  refine ⟨tau, htau, (hn0 n hn).1.le, hlarge', ?_, hidentity⟩
  have hceil : (⌈cN*tau^(-2*p)⌉₊ : ℝ) ≤ 2*cN*tau^(-2*p) := by
    have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ cN*tau^(-2*p))
    linarith
  have hbudget : (2*cN*tau^(-2*p))*(CH/tau^2) = z := by
    rw [show tau^2 = tau^(2 : ℝ) by rw [Real.rpow_two],
      div_eq_mul_inv, ← Real.rpow_neg htau.le]
    calc
      2*cN*tau^(-2*p)*(CH*tau^(-(2 : ℝ))) =
          2*cN*CH*(tau^(-2*p)*tau^(-(2 : ℝ))) := by ring
      _ = 2*cN*CH*tau^(-2*(1+p)) := by rw [← Real.rpow_add htau]; congr 2 <;> ring
      _ = (2*cN*CH*A^(-2*(1+p)))*z := by
        rw [hpower]
        have he : -q*(-2*(1+p)) = 1 := by dsimp [q]; field_simp <;> ring
        rw [he, Real.rpow_one]
        ring
      _ = z := by rw [hbudgetA, one_mul]
  exact (mul_le_mul_of_nonneg_right hceil (by positivity : 0 ≤ CH/tau^2)).trans_eq hbudget

end Papers.CateLrNov22.Prior
