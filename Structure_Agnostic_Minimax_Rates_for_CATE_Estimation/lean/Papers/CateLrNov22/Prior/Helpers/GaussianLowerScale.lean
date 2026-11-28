module
public import Papers.CateLrNov22.Prior.Helpers.GaussianLogScale
public import Mathlib.Tactic

/-! Integer cutoff and numerical budgets for the Gaussian nuisance lower construction. -/

public section

namespace Papers.CateLrNov22.Prior
open Filter
open GaussianLogScale
noncomputable section

/-- [For every real M there is a threshold Z ≥ 1 beyond which the Gaussian
log-log scale is at least M](goal). -/
lemma gaussian_lower_scale_eventually_large (M : ℝ) :
    ∃ Z : ℝ, 1 ≤ Z ∧ ∀ z : ℝ, Z ≤ z → M ≤ gauss_scale z := by
  obtain ⟨U, hU, hs⟩ := exists_log_sq_threshold
  let V := max U ((max 1 M)^2)
  refine ⟨Real.exp V, Real.one_le_exp (zero_le_one.trans (hU.trans (le_max_left _ _))), ?_⟩
  intro z hz
  have hz0 : 0 ≤ z := (Real.exp_pos V).le.trans hz
  let u := Real.log (Real.exp 1+z)
  let L := Real.log (Real.exp 1+u)
  have hu : V ≤ u := (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith [Real.exp_pos 1])
  have hsq : L^2 ≤ u := hs u ((le_max_left _ _).trans hu)
  have hlarge : (max 1 M)^2 ≤ u := (le_max_right _ _).trans hu
  have hL : 0 < L := denominator_pos hz0
  have he : 0 < gauss_scale z := ell_pos hz0
  have hid : gauss_scale z * L = L+u := ell_mul_denominator hz0
  have hLe : L ≤ gauss_scale z := by nlinarith
  have hue : u ≤ (gauss_scale z)^2 := by
    have hm := mul_le_mul_of_nonneg_left hLe he.le
    nlinarith
  have hmax : 0 ≤ max 1 M := le_trans zero_le_one (le_max_left _ _)
  have hbound : max 1 M ≤ gauss_scale z := by nlinarith
  exact (le_max_right _ _).trans hbound

/-- For [C > 0](hyp:hC), [C_H > 0](hyp:hCH), and [b ≥ 0](hyp:hb),
[there exist a fraction a with 0 < a ≤ 1 and a threshold Z ≥ 1 such that,
whenever z ≥ Z and 1 ≤ x ≤ a times the Gaussian log-log scale of z,
C_H x^b exp(Cx log(e+x)) ≤ z](goal). -/
lemma gaussian_lower_hilbert_cutoff (C CH b : ℝ) (hC : 0 < C) (hCH : 0 < CH) (hb : 0 ≤ b) :
    ∃ a Z : ℝ, 0 < a ∧ a ≤ 1 ∧ 1 ≤ Z ∧
      ∀ z x : ℝ, Z ≤ z → 1 ≤ x → x ≤ a*gauss_scale z →
        CH*x^b*Real.exp (C*x*Real.log (Real.exp 1+x)) ≤ z := by
  let a := min 1 (1/(24*(C+b+1)))
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := min_le_left _ _
  have haK : 12*(C+b)*a ≤ 1/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 24*(C+b+1))).mp
      (show a ≤ 1/(24*(C+b+1)) from min_le_right _ _)
    nlinarith
  let Z := max 4 (max (Real.exp 1) (CH^2))
  refine ⟨a, Z, ha, ha1, (by dsimp [Z]; exact le_trans (by norm_num) (le_max_left _ _)), ?_⟩
  intro z x hz hx hxscale
  have hz4 : 4 ≤ z := (le_max_left _ _).trans hz
  have hze : Real.exp 1 ≤ z := (le_max_left _ _).trans ((le_max_right _ _).trans hz)
  have hzCH : CH^2 ≤ z := (le_max_right _ _).trans ((le_max_right _ _).trans hz)
  have hzpos : 0 < z := by linarith
  have hxpos : 0 < x := by linarith
  have hzlog : 0 ≤ Real.log z := Real.log_nonneg (by linarith)
  have hxell : x ≤ gauss_scale z := by
    calc
      x ≤ a*gauss_scale z := hxscale
      _ ≤ 1*gauss_scale z := mul_le_mul_of_nonneg_right ha1 (ell_pos hzpos.le).le
      _ = _ := one_mul _
  have hlog : Real.log (Real.exp 1+x) ≤ Real.log (Real.exp 1+gauss_scale z) :=
    Real.log_le_log (by positivity) (by linarith)
  have hgrowth : x*Real.log (Real.exp 1+x) ≤ a*scaleGrowth z := by
    calc
      _ ≤ (a*gauss_scale z)*Real.log (Real.exp 1+gauss_scale z) :=
        mul_le_mul hxscale hlog (by linarith [one_le_log_input hxpos.le]) (mul_nonneg ha.le (ell_pos hzpos.le).le)
      _ = _ := by unfold scaleGrowth; ring
  have hlogz : Real.log (Real.exp 1+z) ≤ 2*Real.log z := by
    have hh : Real.exp 1+z ≤ z^2 := by nlinarith
    have hh' := Real.log_le_log (by positivity : 0 < Real.exp 1+z) hh
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh'
  have hgrowth' : x*Real.log (Real.exp 1+x) ≤ 12*a*Real.log z := by
    calc
      _ ≤ a*scaleGrowth z := hgrowth
      _ ≤ a*(6*Real.log (Real.exp 1+z)) :=
        mul_le_mul_of_nonneg_left (scaleGrowth_le_six_log hzpos.le) ha.le
      _ ≤ a*(6*(2*Real.log z)) := by gcongr
      _ = _ := by ring
  have hlogx : Real.log x ≤ x*Real.log (Real.exp 1+x) := by
    have h1 := Real.log_le_log hxpos (show x ≤ Real.exp 1+x by linarith [Real.exp_pos 1])
    exact h1.trans (le_mul_of_one_le_left (by linarith [one_le_log_input hxpos.le]) hx)
  have hexponent : b*Real.log x + C*x*Real.log (Real.exp 1+x) ≤ (1/2)*Real.log z := by
    calc
      _ ≤ (C+b)*(x*Real.log (Real.exp 1+x)) := by nlinarith [mul_le_mul_of_nonneg_left hlogx hb]
      _ ≤ (C+b)*(12*a*Real.log z) := mul_le_mul_of_nonneg_left hgrowth' (by positivity)
      _ ≤ (1/2)*Real.log z := by nlinarith [mul_le_mul_of_nonneg_right haK hzlog]
  have hroot : CH ≤ Real.sqrt z := (Real.le_sqrt (by positivity) hzpos.le).mpr hzCH
  calc
    CH*x^b*Real.exp (C*x*Real.log (Real.exp 1+x)) =
        CH*Real.exp (b*Real.log x + C*x*Real.log (Real.exp 1+x)) := by
      rw [Real.exp_add, Real.rpow_def_of_pos hxpos]
      ring
    _ ≤ CH*Real.exp ((1/2)*Real.log z) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) hCH.le
    _ = CH*Real.sqrt z := by rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hzpos]; congr 2 <;> ring
    _ ≤ Real.sqrt z*Real.sqrt z := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg z)
    _ = z := Real.mul_self_sqrt hzpos.le

/-- For [R > 0](hyp:hR), [c > 0](hyp:hc), [C > 0](hyp:hC),
[C_H > 0](hyp:hCH), [C_S > 0](hyp:hCS), [a ≥ 0](hyp:ha), and [b > 0](hyp:hb),
[there are positive constants ε₀ and k such that any positive nuisance radii
ε_g, ε_m ≤ ε₀ admit an integer m ≥ 2 satisfying both
C_S max(ε_g,ε_m)m^b ≤ c/8 and
C_H ε_g ε_m m^(2b) exp(Cm log(e+m)) ≤ R, while ε_g ε_m m^a is at least k
times the minimum of ε_g ε_m max(ε_g,ε_m)^(−a/b) and ε_g ε_m times the
Gaussian log-log scale of R/(ε_g ε_m) raised to a](goal). -/
lemma gaussian_lower_scale_exists (R c C CH CS a b : ℝ)
    (hR : 0 < R) (hc : 0 < c) (hC : 0 < C) (hCH : 0 < CH) (hCS : 0 < CS)
    (ha : 0 ≤ a) (hb : 0 < b) :
    ∃ eps0 k : ℝ, 0 < eps0 ∧ 0 < k ∧
      ∀ eg em : ℝ, 0 < eg → 0 < em → eg ≤ eps0 → em ≤ eps0 →
      ∃ m : ℕ, 2 ≤ m ∧
        CS*max eg em*(m : ℝ)^b ≤ c/8 ∧
        CH*(eg*em)*(m : ℝ)^(2*b)*Real.exp (C*m*Real.log (Real.exp 1+m)) ≤ R ∧
        k * min ((eg*em)*(max eg em)^(-a/b))
          ((eg*em)*gauss_scale (R/(eg*em))^a) ≤ (eg*em)*(m : ℝ)^a := by
  obtain ⟨A, Z, hA, hA1, hZ, hbudget⟩ :=
    gaussian_lower_hilbert_cutoff C CH (2*b) hC hCH (by positivity)
  obtain ⟨Z1, hZ1, hell⟩ := gaussian_lower_scale_eventually_large (4/A)
  let B := min 1 ((c/(8*CS))^(1/b))
  have hB : 0 < B := by dsimp [B]; positivity
  have hBb : B^b ≤ c/(8*CS) := by
    calc
      _ ≤ ((c/(8*CS))^(1/b))^b := Real.rpow_le_rpow hB.le (min_le_right _ _) hb.le
      _ = _ := by rw [one_div, Real.rpow_inv_rpow (by positivity) hb.ne']
  let eps0 := min 1 (min (R/(max Z Z1)) ((B/4)^b))
  have heps0 : 0 < eps0 := by dsimp [eps0]; positivity
  let k := min ((A/2)^a) ((B/2)^a)
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨eps0, k, heps0, hk, ?_⟩
  intro eg em heg hem hegE hemE
  have hq : 0 < eg*em := mul_pos heg hem
  have hmax : 0 < max eg em := lt_max_of_lt_left heg
  have hE1 : eps0 ≤ 1 := min_le_left _ _
  have hEZ : eps0 ≤ R/(max Z Z1) := (min_le_right _ _).trans (min_le_left _ _)
  have hEB : eps0 ≤ (B/4)^b := (min_le_right _ _).trans (min_le_right _ _)
  have hqE : eg*em ≤ eps0 :=
    (mul_le_mul_of_nonneg_right (hegE.trans hE1) hem.le).trans (by simpa using hemE)
  have hz : max Z Z1 ≤ R/(eg*em) := by
    apply (le_div_iff₀ hq).mpr
    have hh := (le_div_iff₀ (by positivity : 0 < max Z Z1)).mp (hqE.trans hEZ)
    nlinarith
  have hz0 : 0 < R/(eg*em) := div_pos hR hq
  have hEll : 0 < gauss_scale (R/(eg*em)) := ell_pos hz0.le
  have hcutA : 4 ≤ A*gauss_scale (R/(eg*em)) := by
    have hh := (div_le_iff₀ hA).mp (hell _ ((le_max_right _ _).trans hz))
    nlinarith
  have hcutB : 4 ≤ B*(max eg em)^(-1/b) := by
    have hh := Real.rpow_le_rpow_of_nonpos hmax
      ((max_le hegE hemE).trans hEB) (div_nonpos_of_nonpos_of_nonneg (by norm_num) hb.le : -1/b ≤ 0)
    have heq : ((B/4)^b)^(-1/b) = 4/B := by
      rw [← Real.rpow_mul (by positivity : 0 ≤ B/4),
        show b*(-1/b) = -1 by field_simp, Real.rpow_neg_one]
      field_simp
    rw [heq] at hh
    have hh' := mul_le_mul_of_nonneg_left hh hB.le
    have hne := hB.ne'
    field_simp at hh'
    simpa only [neg_div] using hh'
  let W := min (A*gauss_scale (R/(eg*em))) (B*(max eg em)^(-1/b))
  have hW : 4 ≤ W := le_min hcutA hcutB
  let m := Nat.floor W
  have hmW : (m : ℝ) ≤ W := Nat.floor_le (by linarith : 0 ≤ W)
  have hmhalf : W/2 ≤ (m : ℝ) := by
    have hh : W < (m : ℝ)+1 := Nat.lt_floor_add_one W
    linarith
  have hm : 2 ≤ m := by
    have hh : (2 : ℝ) ≤ m := by linarith
    exact_mod_cast hh
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmA : (m : ℝ) ≤ A*gauss_scale (R/(eg*em)) := hmW.trans (min_le_left _ _)
  have hmB : (m : ℝ) ≤ B*(max eg em)^(-1/b) := hmW.trans (min_le_right _ _)
  refine ⟨m, hm, ?_, ?_, ?_⟩
  · have hh := Real.rpow_le_rpow hmpos.le hmB hb.le
    rw [Real.mul_rpow hB.le (by positivity), ← Real.rpow_mul hmax.le,
      show (-1/b)*b = -1 by field_simp, Real.rpow_neg_one] at hh
    calc
      _ ≤ CS*max eg em*(B^b*(max eg em)⁻¹) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = CS*B^b := by field_simp <;> ring
      _ ≤ CS*(c/(8*CS)) := mul_le_mul_of_nonneg_left hBb hCS.le
      _ = _ := by field_simp
  · have hh := hbudget (R/(eg*em)) m ((le_max_left _ _).trans hz) (by exact_mod_cast (show 1 ≤ m by omega)) hmA
    have hh' := mul_le_mul_of_nonneg_left hh hq.le
    calc
      _ = (eg*em)*(CH*(m : ℝ)^(2*b)*Real.exp (C*m*Real.log (Real.exp 1+m))) := by ring
      _ ≤ (eg*em)*(R/(eg*em)) := hh'
      _ = R := by field_simp
  · have hp : k*min ((max eg em)^(-a/b)) (gauss_scale (R/(eg*em))^a) ≤ (m : ℝ)^a := by
      have hs := Real.rpow_le_rpow (by linarith : 0 ≤ W/2) hmhalf ha
      apply le_trans _ hs
      rcases le_total (A*gauss_scale (R/(eg*em))) (B*(max eg em)^(-1/b)) with h | h
      · rw [show W = A*gauss_scale (R/(eg*em)) from min_eq_left h,
          show A*gauss_scale (R/(eg*em))/2 = (A/2)*gauss_scale (R/(eg*em)) by ring,
          Real.mul_rpow (by positivity) hEll.le]
        exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (by positivity) (by positivity)
      · rw [show W = B*(max eg em)^(-1/b) from min_eq_right h,
          show B*(max eg em)^(-1/b)/2 = (B/2)*(max eg em)^(-1/b) by ring,
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hmax.le,
          show (-1/b)*a = -a/b by ring]
        exact mul_le_mul (min_le_right _ _) (min_le_left _ _) (by positivity) (by positivity)
    rw [← mul_min_of_nonneg _ _ hq.le]
    nlinarith [mul_le_mul_of_nonneg_left hp hq.le]

end
end Papers.CateLrNov22.Prior
