module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! Numerical scale selection for the polynomial lower bound, with distinct cap and signal powers. -/

public section

namespace Papers.CateLrNov22.Prior
noncomputable section

/-- If [x is strictly positive](hyp:hx) and [b is strictly positive](hyp:hb),
[raising the b-th root of x to the power −b gives the reciprocal of x](goal). -/
lemma polynomial_lower_root_neg_power {x b : ℝ} (hx : 0 < x) (hb : 0 < b) :
    (x^(1/b))^(-b) = x⁻¹ := by
  rw [Real.rpow_neg (by positivity), one_div, Real.rpow_inv_rpow hx.le hb.ne']

/-- If [x is strictly positive](hyp:hx), [y is strictly positive](hyp:hy), and
[a is nonnegative](hyp:ha), then [the maximum of x and y raised to the power −a
equals the minimum of their individual powers −a](goal). -/
lemma polynomial_lower_max_neg_power {x y a : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) : (max x y)^(-a) = min (x^(-a)) (y^(-a)) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_right (Real.rpow_le_rpow_of_nonpos hx h (by linarith))]
  · rw [max_eq_left h, min_eq_left (Real.rpow_le_rpow_of_nonpos hy h (by linarith))]

/-- If [the budget R is strictly positive](hyp:hR), [the upper scale limit tau0
is strictly positive](hyp:htau0), [the budget coefficient CH is strictly positive](hyp:hCH),
[the cap coefficient CS is strictly positive](hyp:hCS), [the cap constant c is
strictly positive](hyp:hc), [the signal exponent a is nonnegative](hyp:ha), and
[the cap exponent b is strictly positive](hyp:hb), then [there are positive constants
eps0 and k such that, for any positive errors eg and em at most eps0, there is a
positive scale tau at most tau0 for which CS times the larger error times tau to
the power −b is at most c/8, CH times the error product times tau to the power
−(1+a) is at most R, and the error product times tau to the power −a is at least
k times the smaller of the error product times the larger error to the power
−a/b and the error product times the ratio of the error product to R to the power
−a/(1+a)](goal).

The signal exponent may be zero, so the index-four endpoint is retained. -/
lemma polynomial_lower_scale_exists (R tau0 CH CS c a b : ℝ)
    (hR : 0 < R) (htau0 : 0 < tau0) (hCH : 0 < CH) (hCS : 0 < CS)
    (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 < b) :
    ∃ eps0 k : ℝ, 0 < eps0 ∧ 0 < k ∧
      ∀ eg em : ℝ, 0 < eg → 0 < em → eg ≤ eps0 → em ≤ eps0 →
      ∃ tau : ℝ, 0 < tau ∧ tau ≤ tau0 ∧
        CS*max eg em*tau^(-b) ≤ c/8 ∧
        CH*(eg*em)*tau^(-(1+a)) ≤ R ∧
        k * min ((eg*em)*(max eg em)^(-a/b))
          ((eg*em)*(eg*em/R)^(-a/(1+a))) ≤ (eg*em)*tau^(-a) := by
  have he : 0 < 1+a := by linarith
  let A := 1 + (8*CS/c)^(1/b) + CH^(1/(1+a))
  have hA : 0 < A := by dsimp [A]; positivity
  have hAb : 8*CS/c ≤ A^b := by
    calc
      _ = ((8*CS/c)^(1/b))^b := (by rw [one_div, Real.rpow_inv_rpow (by positivity) hb.ne'])
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by dsimp [A]; linarith [Real.rpow_nonneg hCH.le (1/(1+a))]) hb.le
  have hAe : CH ≤ A^(1+a) := by
    calc
      _ = (CH^(1/(1+a)))^(1+a) := (by rw [one_div, Real.rpow_inv_rpow hCH.le he.ne'])
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by dsimp [A]; linarith [Real.rpow_nonneg (by positivity : 0 ≤ 8*CS/c) (1/b)]) he.le
  have hAcap : CS*A^(-b) ≤ c/8 := by
    have hi := one_div_le_one_div_of_le (by positivity : 0 < 8*CS/c) hAb
    rw [one_div, ← Real.rpow_neg hA.le] at hi
    calc
      _ ≤ CS*(1/(8*CS/c)) := mul_le_mul_of_nonneg_left hi hCS.le
      _ = _ := by field_simp
  have hAbudget : CH*A^(-(1+a)) ≤ 1 := by
    have hi := one_div_le_one_div_of_le hCH hAe
    rw [one_div, ← Real.rpow_neg hA.le] at hi
    simpa [hCH.ne'] using mul_le_mul_of_nonneg_left hi hCH.le
  let z := tau0/A
  have hz : 0 < z := div_pos htau0 hA
  let delta := min 1 (min (z^b) (R*z^(1+a)))
  have hdelta : 0 < delta := by dsimp [delta]; positivity
  have hd1 : delta ≤ 1 := min_le_left _ _
  have hdb : delta ≤ z^b := (min_le_right _ _).trans (min_le_left _ _)
  have hde : delta ≤ R*z^(1+a) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨delta, A^(-a), hdelta, by positivity, ?_⟩
  intro eg em heg hem hegD hemD
  have hq : 0 < eg*em := mul_pos heg hem
  have hmax : 0 < max eg em := lt_max_of_lt_left heg
  let W := max ((max eg em)^(1/b)) ((eg*em/R)^(1/(1+a)))
  have hW : 0 < W := lt_max_of_lt_left (Real.rpow_pos_of_pos hmax _)
  have hmaxD : max eg em ≤ delta := max_le hegD hemD
  have hqD : eg*em ≤ delta :=
    (mul_le_mul_of_nonneg_right (hegD.trans hd1) hem.le).trans (by simpa using hemD)
  have hWz : W ≤ z := by
    apply max_le
    · calc
        _ ≤ (z^b)^(1/b) := Real.rpow_le_rpow hmax.le (hmaxD.trans hdb) (by positivity)
        _ = z := by rw [one_div, Real.rpow_rpow_inv hz.le hb.ne']
    · have hqz : eg*em/R ≤ z^(1+a) := (div_le_iff₀ hR).mpr (by linarith [hqD.trans hde])
      calc
        _ ≤ (z^(1+a))^(1/(1+a)) := Real.rpow_le_rpow (by positivity) hqz (by positivity)
        _ = z := by rw [one_div, Real.rpow_rpow_inv hz.le he.ne']
  refine ⟨A*W, mul_pos hA hW, ?_, ?_, ?_, ?_⟩
  · calc
      A*W ≤ A*z := mul_le_mul_of_nonneg_left hWz hA.le
      _ = tau0 := by dsimp [z]; field_simp
  · have hi := Real.rpow_le_rpow_of_nonpos
      (Real.rpow_pos_of_pos hmax (1/b)) (show (max eg em)^(1/b) ≤ W from le_max_left _ _)
      (by linarith : -b ≤ 0)
    rw [polynomial_lower_root_neg_power hmax hb] at hi
    have hrad : max eg em * W^(-b) ≤ 1 := by
      simpa [hmax.ne'] using mul_le_mul_of_nonneg_left hi hmax.le
    rw [Real.mul_rpow hA.le hW.le]
    calc
      _ = (CS*A^(-b))*(max eg em*W^(-b)) := by ring
      _ ≤ (c/8)*1 := mul_le_mul hAcap hrad (by positivity) (by positivity)
      _ = _ := mul_one _
  · have hi := Real.rpow_le_rpow_of_nonpos
      (Real.rpow_pos_of_pos (div_pos hq hR) (1/(1+a)))
      (show (eg*em/R)^(1/(1+a)) ≤ W from le_max_right _ _) (by linarith : -(1+a) ≤ 0)
    rw [polynomial_lower_root_neg_power (div_pos hq hR) he] at hi
    have hnorm : eg*em*W^(-(1+a)) ≤ R := by
      calc
        _ ≤ eg*em*(eg*em/R)⁻¹ := mul_le_mul_of_nonneg_left hi hq.le
        _ = R := by rw [inv_div]; field_simp
    rw [Real.mul_rpow hA.le hW.le]
    calc
      _ = (CH*A^(-(1+a)))*(eg*em*W^(-(1+a))) := by ring
      _ ≤ 1*R := mul_le_mul hAbudget hnorm (by positivity) zero_le_one
      _ = _ := one_mul _
  · have hsignal : W^(-a) = min ((max eg em)^(-a/b)) ((eg*em/R)^(-a/(1+a))) := by
      dsimp [W]
      rw [polynomial_lower_max_neg_power (by positivity) (by positivity) ha,
        ← Real.rpow_mul hmax.le, ← Real.rpow_mul (by positivity : 0 ≤ eg*em/R)]
      congr 2 <;> ring
    rw [Real.mul_rpow hA.le hW.le, hsignal, ← mul_min_of_nonneg _ _ hq.le]
    exact le_of_eq (by ring)

end
end Papers.CateLrNov22.Prior
