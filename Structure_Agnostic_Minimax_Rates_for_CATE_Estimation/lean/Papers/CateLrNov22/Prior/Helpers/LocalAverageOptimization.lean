module
public import Papers.CateLrNov22.Prior.Helpers.InterpolationNumeric

/-! Optimization of a local averaging inequality at the exact Sobolev exponent. -/

public section

namespace Papers.CateLrNov22.Prior

/-- If [the Hilbert-norm radius is positive](hyp:hR), [the L2-norm scale is
positive](hyp:ht), [the averaging coefficient](hyp:hB), [the remainder
coefficient](hyp:hD), and [the pointwise-bound coefficient](hyp:hk) are nonnegative,
[the averaging exponent is nonnegative](hyp:hb) and [strictly below the smoothness
exponent](hyp:hbs), [the quantity is bounded by the pointwise coefficient times the
radius](hyp:hpoint), and [at every averaging scale $0<\varepsilon\leq 1$ the quantity
is at most $B\varepsilon^{-b}t+D\varepsilon^{s-b}R$](hyp:hsplit), then [it is at most
the sum of the three coefficients and one, times the radius to the ratio of the
averaging and smoothness exponents, times the L2 scale to one minus that ratio](goal). -/
theorem local_average_optimization (a R t B D k s b : ℝ)
    (hR : 0 < R) (ht : 0 < t) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hk : 0 ≤ k) (hb : 0 ≤ b) (hbs : b < s)
    (hpoint : a ≤ k * R)
    (hsplit : ∀ eps : ℝ, 0 < eps → eps ≤ 1 →
      a ≤ B * eps ^ (-b) * t + D * eps ^ (s - b) * R) :
    a ≤ (B + D + k + 1) * R ^ (b / s) * t ^ (1 - b / s) := by
  have hs : 0 < s := lt_of_le_of_lt hb hbs
  have hp1 : 0 ≤ 1 - b / s := by
    have := (div_lt_one hs).mpr hbs
    linarith
  let T := R ^ (b / s) * t ^ (1 - b / s)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hprod : R ^ (b / s) * R ^ (1 - b / s) = R := by
    rw [← Real.rpow_add hR]
    simp
  rw [mul_assoc]
  change a ≤ (B + D + k + 1) * T
  by_cases htR : t ≤ R
  · let eps := (t / R) ^ (1 / s)
    have heps : 0 < eps := Real.rpow_pos_of_pos (div_pos ht hR) _
    have heps1 : eps ≤ 1 := Real.rpow_le_one (div_nonneg ht.le hR.le)
      ((div_le_one hR).mpr htR) (by positivity)
    have hhead : eps ^ (-b) * t = T := by
      dsimp [eps, T]
      rw [← Real.rpow_mul (div_nonneg ht.le hR.le)]
      rw [show (1 / s) * (-b) = -(b / s) by ring]
      rw [Real.rpow_neg (div_nonneg ht.le hR.le),
        ← Real.inv_rpow (div_nonneg ht.le hR.le), inv_div]
      exact PolynomialInterpolation.ratio_power_mul R t (b / s) hR ht
    have htail : eps ^ (s - b) * R = T := by
      dsimp [eps, T]
      rw [← Real.rpow_mul (div_nonneg ht.le hR.le)]
      rw [show (1 / s) * (s - b) = 1 - b / s by field_simp]
      rw [Real.div_rpow ht.le hR.le]
      have hn : R ^ (1 - b / s) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
      apply (mul_right_cancel₀ hn)
      calc
        _ = t ^ (1 - b / s) * R := by field_simp
        _ = t ^ (1 - b / s) * (R ^ (b / s) * R ^ (1 - b / s)) := by rw [hprod]
        _ = _ := by ring
    calc
      a ≤ B * eps ^ (-b) * t + D * eps ^ (s - b) * R := hsplit eps heps heps1
      _ = (B + D) * T := by rw [mul_assoc B, mul_assoc D, hhead, htail]; ring
      _ ≤ (B + D + k + 1) * T := mul_le_mul_of_nonneg_right (by linarith) hT
  · have hRT : R ≤ T := by
      rw [← hprod]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hR.le (le_of_not_ge htR) hp1)
        (Real.rpow_nonneg hR.le _)
    exact hpoint.trans ((mul_le_mul_of_nonneg_left hRT hk).trans
      (mul_le_mul_of_nonneg_right (by linarith) hT))

end Papers.CateLrNov22.Prior
