module
public import Papers.CateLrNov22.Prior.Helpers.UpperScalarAbsorption
public import Papers.CateLrNov22.Prior.Helpers.GaussianLogScale

/-! Exact source-scale absorption for the two RKHS upper-bound alternatives.
Constants are chosen before nuisance radii and error size. -/

public section

set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal
noncomputable section

/-- If [u is at least one](hyp:hu) and [u is at most v](hyp:huv), then [u divided by log(e + u) is at most v divided by log(e + v)](goal). -/
theorem logFraction_mono {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    u / Real.log (Real.exp 1 + u) ≤ v / Real.log (Real.exp 1 + v) := by
  have hu0 : 0 ≤ u := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hea : 0 < Real.exp 1 + u := by positivity
  have heb : 0 < Real.exp 1 + v := by positivity
  have hLu := GaussianLogScale.one_le_log_input hu0
  have hLv := GaussianLogScale.one_le_log_input hv0
  have hmono : Real.log (Real.exp 1 + u) ≤ Real.log (Real.exp 1 + v) :=
    Real.log_le_log hea (by linarith)
  have hlog := Real.log_le_sub_one_of_pos (div_pos heb hea)
  rw [Real.log_div heb.ne' hea.ne'] at hlog
  have hquot : (Real.exp 1 + v) / (Real.exp 1 + u) - 1 =
      (v - u) / (Real.exp 1 + u) := by
    field_simp
    ring
  rw [hquot] at hlog
  have hm := (le_div_iff₀ hea).mp hlog
  have he := mul_nonneg (Real.exp_pos 1).le (sub_nonneg.mpr hmono)
  have hn := mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ Real.log (Real.exp 1 + u) - 1 by linarith)
  apply (div_le_div_iff₀ (by linarith : 0 < Real.log (Real.exp 1 + u))
    (by linarith : 0 < Real.log (Real.exp 1 + v))).2
  nlinarith

/-- [The scale ℓ is nondecreasing on the nonnegative real numbers, including zero](goal). -/
theorem monotoneOn_gauss_scale : MonotoneOn gauss_scale (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hu := GaussianLogScale.one_le_log_input hx0
  have huv : Real.log (Real.exp 1 + x) ≤ Real.log (Real.exp 1 + y) :=
    Real.log_le_log (by positivity) (by linarith)
  have h := logFraction_mono hu huv
  unfold gauss_scale
  linarith

/-- If [t is nonnegative](hyp:ht), then [ℓ(2t) is at most twice ℓ(t)](goal). -/
theorem gauss_scale_double_le {t : ℝ} (ht : 0 ≤ t) : gauss_scale (2*t) ≤ 2*gauss_scale t := by
  let u := Real.log (Real.exp 1 + t)
  let v := Real.log (Real.exp 1 + 2*t)
  have hu : 1 ≤ u := GaussianLogScale.one_le_log_input ht
  have huv : u ≤ v := Real.log_le_log (by positivity) (by linarith)
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hv : v ≤ 2*u := by
    have h := Real.log_le_log (by positivity : 0 < Real.exp 1 + 2*t)
      (show Real.exp 1 + 2*t ≤ 2*(Real.exp 1 + t) by linarith [Real.exp_pos 1])
    rw [Real.log_mul (by norm_num) (by positivity)] at h
    dsimp [v, u]
    dsimp [u] at hu
    linarith
  have hLu : 0 < Real.log (Real.exp 1 + u) :=
    zero_lt_one.trans_le (GaussianLogScale.one_le_log_input (by linarith))
  have hLuv : Real.log (Real.exp 1 + u) ≤ Real.log (Real.exp 1 + v) :=
    Real.log_le_log (by positivity) (by linarith)
  have hfrac : v / Real.log (Real.exp 1 + v) ≤
      2*u / Real.log (Real.exp 1 + u) :=
    div_le_div₀ (by linarith) hv hLu hLuv
  change 1 + v / Real.log (Real.exp 1 + v) ≤
    2 * (1 + u / Real.log (Real.exp 1 + u))
  rw [mul_div_assoc] at hfrac
  linarith

/-- For [an extended nonnegative exponent r](hyp:r) that [is at least two](hyp:hr), [four divided by its truncated exponent minus one lies between zero and one](goal). -/
lemma upper_alpha_range (r : ℝ≥0∞) (hr : 2 ≤ r) :
    0 ≤ 4 / truncatedExponent r - 1 ∧ 4 / truncatedExponent r - 1 ≤ 1 := by
  have hb : 2 ≤ truncatedExponent r ∧ truncatedExponent r ≤ 4 := by
    unfold truncatedExponent
    split_ifs with htop
    · norm_num
    · have hr' : (2 : ℝ) ≤ r.toReal := by
        simpa using ENNReal.toReal_mono htop hr
      exact ⟨le_min hr' (by norm_num), min_le_right _ _⟩
  have hpos : 0 < truncatedExponent r := by linarith
  constructor
  · have : (1 : ℝ) ≤ 4 / truncatedExponent r := (le_div_iff₀ hpos).mpr (by simpa using hb.2)
    linarith
  · have := (div_le_iff₀ hpos).mpr (show 4 ≤ 2 * truncatedExponent r by linarith)
    linarith

/-- If [t, A and B are nonnegative](hyp:ht,hA,hB) and [t² is at most A² + Bt](hyp:h), then [t is at most A + B](goal). -/
lemma upper_quadratic_absorption {t A B : ℝ}
    (ht : 0 ≤ t) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : t^2 ≤ A^2+B*t) : t ≤ A+B := by
  by_contra hn
  have hp := mul_pos (show 0 < t-A-B by linarith) (show 0 < t+A by linarith)
  nlinarith [mul_nonneg hA hB]

/-- If [t is at most K(A + u)](hyp:hu) and [t is at most K(A + v)](hyp:hv), then [t is at most K multiplied by the sum of A and the smaller of u and v](goal). -/
lemma upper_min_bounds {t A u v K : ℝ}
    (hu : t ≤ K*(A+u)) (hv : t ≤ K*(A+v)) :
    t ≤ K*(A+min u v) := by
  rcases le_total u v with h | h
  · simpa only [min_eq_left h] using hu
  · simpa only [min_eq_right h] using hv

/-- For [an extended nonnegative exponent r](hyp:r) with [r at least two](hyp:hr), [radius R](hyp:R), [exponent p](hyp:p) and [constant C](hyp:C) satisfying [R positive](hyp:hR), [p nonnegative](hyp:hp) and [C nonnegative](hyp:hC), [there is a positive K, chosen independently of t, A, eg and em, such that whenever these four quantities are nonnegative and t² is bounded both by A² + C min(eg, em) max(eg, em)^(s/2 − 1)t and by A² + C eg em R^(p(4/s − 1))t^(1 − p(4/s − 1)), t is at most K multiplied by the sum of A and the polynomial nuisance rate, where s is the truncated exponent of r](goal). -/
lemma upper_polynomial_nuisance_absorption (r : ℝ≥0∞) (hr : 2 ≤ r)
    (R p C : ℝ) (hR : 0 < R) (hp : 0 ≤ p) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ t A eg em : ℝ,
      0 ≤ t → 0 ≤ A → 0 ≤ eg → 0 ≤ em →
      t^2 ≤ A^2+C*(min eg em*(max eg em)^(truncatedExponent r/2-1))*t →
      t^2 ≤ A^2+C*(eg*em)*R^(p*(4/truncatedExponent r-1))*
        t^(1-p*(4/truncatedExponent r-1)) →
      t ≤ K*(A+polynomialNuisance r eg em R p) := by
  let beta := p*(4/truncatedExponent r-1)
  have hb : 0 ≤ beta := mul_nonneg hp (upper_alpha_range r hr).1
  let D := (2*C)^(1/(1+beta))
  let K := max (max 2 C) D
  have hK2 : 2 ≤ K := (le_max_left 2 C).trans (le_max_left _ _)
  have hKC : C ≤ K := (le_max_right 2 C).trans (le_max_left _ _)
  have hKD : D ≤ K := le_max_right _ _
  refine ⟨K, lt_of_lt_of_le (by norm_num) hK2, ?_⟩
  intro t A eg em ht hA heg hem hcap hinterp
  by_cases hq : eg*em = 0
  · have htA : t ≤ A := by
      simp only [hq, mul_zero, zero_mul, add_zero] at hinterp
      nlinarith
    have hformula : polynomialNuisance r eg em R p = 0 := by
      simp [polynomialNuisance, lr_scales, hq]
    rw [hformula, add_zero]
    exact htA.trans (le_mul_of_one_le_left hA (by linarith))
  let cap := min eg em*(max eg em)^(truncatedExponent r/2-1)
  let rate := R^(beta/(1+beta))*(eg*em)^(1/(1+beta))
  have hcap0 : 0 ≤ cap := mul_nonneg (le_min heg hem)
    (Real.rpow_nonneg (le_max_of_le_left heg) _)
  have hrate0 : 0 ≤ rate := mul_nonneg (Real.rpow_nonneg hR.le _)
    (Real.rpow_nonneg (mul_nonneg heg hem) _)
  have hboundcap : t ≤ K*(A+cap) := by
    have hh := upper_quadratic_absorption ht hA (mul_nonneg hC hcap0) hcap
    calc
      t ≤ A+C*cap := hh
      _ ≤ K*A+K*cap := add_le_add
        (le_mul_of_one_le_left hA (by linarith)) (mul_le_mul_of_nonneg_right hKC hcap0)
      _ = _ := by ring
  have hboundrate : t ≤ K*(A+rate) := by
    have hh := polynomial_absorption ht hA
      (mul_nonneg (mul_nonneg hC (mul_nonneg heg hem)) (Real.rpow_nonneg hR.le _)) hb hinterp
    have heq : (2*(C*(eg*em)*R^beta))^(1/(1+beta)) = D*rate := by
      rw [show 2*(C*(eg*em)*R^beta) = (2*C)*(eg*em)*R^beta by ring,
        Real.mul_rpow (mul_nonneg (by positivity) (mul_nonneg heg hem)) (Real.rpow_nonneg hR.le _),
        Real.mul_rpow (by positivity) (mul_nonneg heg hem), ← Real.rpow_mul hR.le]
      dsimp only [D, rate]
      rw [div_eq_mul_inv beta]
      ring
    rw [heq] at hh
    calc
      t ≤ 2*A+D*rate := hh
      _ ≤ K*A+K*rate := add_le_add (mul_le_mul_of_nonneg_right hK2 hA)
        (mul_le_mul_of_nonneg_right hKD hrate0)
      _ = _ := by ring
  have hh := upper_min_bounds hboundcap hboundrate
  simpa only [polynomialNuisance, lr_scales, hq, if_false, beta, cap, rate] using hh

/-- For [an extended nonnegative exponent r](hyp:r) with [r at least two](hyp:hr), [radius R](hyp:R), [constant C](hyp:C) and [natural-number dimension d](hyp:d), if [R and C are nonnegative](hyp:hR,hC), then [there is a positive K, independent of t, A, eg and em, such that for nonnegative values of these four quantities, bounds on t² by both A² + C min(eg, em) max(eg, em)^(s/2 − 1)t and A² + C eg em t times the Gaussian scale at R/t raised to d(4/s − 1) imply that t is at most K multiplied by the sum of A and the Gaussian nuisance rate, where s is the truncated exponent of r](goal). -/
lemma upper_gaussian_nuisance_absorption (r : ℝ≥0∞) (hr : 2 ≤ r)
    (R C : ℝ) (d : ℕ) (hR : 0 ≤ R) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ t A eg em : ℝ,
      0 ≤ t → 0 ≤ A → 0 ≤ eg → 0 ≤ em →
      t^2 ≤ A^2+C*(min eg em*(max eg em)^(truncatedExponent r/2-1))*t →
      t^2 ≤ A^2+C*(eg*em)*t*gauss_scale (R/t)^((d : ℝ)*(4/truncatedExponent r-1)) →
      t ≤ K*(A+gaussianNuisance r eg em R d) := by
  let beta := (d : ℝ)*(4/truncatedExponent r-1)
  have hb : 0 ≤ beta := mul_nonneg (Nat.cast_nonneg d) (upper_alpha_range r hr).1
  let K := max 1 C
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKC : C ≤ K := le_max_right _ _
  refine ⟨K, zero_lt_one.trans_le hK1, ?_⟩
  intro t A eg em ht hA heg hem hcap hinterp
  by_cases hq : eg*em = 0
  · have htA : t ≤ A := by
      simp only [hq, mul_zero, zero_mul, add_zero] at hinterp
      nlinarith
    have hformula : gaussianNuisance r eg em R d = 0 := by
      simp [gaussianNuisance, lr_scales, hq]
    rw [hformula, add_zero]
    exact htA.trans (le_mul_of_one_le_left hA hK1)
  let cap := min eg em*(max eg em)^(truncatedExponent r/2-1)
  let rate := (eg*em)*gauss_scale (R/(eg*em))^beta
  have hcap0 : 0 ≤ cap := mul_nonneg (le_min heg hem)
    (Real.rpow_nonneg (le_max_of_le_left heg) _)
  have hcapbound : t ≤ K*(A+cap) := by
    have hh := upper_quadratic_absorption ht hA (mul_nonneg hC hcap0) hcap
    calc
      t ≤ A+C*cap := hh
      _ ≤ K*A+K*cap := add_le_add (le_mul_of_one_le_left hA hK1)
        (mul_le_mul_of_nonneg_right hKC hcap0)
      _ = _ := by ring
  have hratebound : t ≤ K*(A+rate) := by
    have hh := decreasing_profile_absorption (fun x => gauss_scale (R/x)^beta)
      ht hA hC (mul_nonneg heg hem)
      (fun x hx => Real.one_le_rpow (GaussianLogScale.one_le_ell (div_nonneg hR hx)) hb)
      (by
        intro x hx y hy hxy
        apply Real.rpow_le_rpow (gauss_scale_pos _ (div_nonneg hR hy.le)).le
        · apply monotoneOn_gauss_scale (div_nonneg hR hy.le) (div_nonneg hR hx.le)
          exact div_le_div_of_nonneg_left hR hx hxy
        · exact hb) hinterp
    have hh' : t ≤ A+K*rate := by simpa only [K, rate, mul_assoc] using hh
    calc
      t ≤ A+K*rate := hh'
      _ ≤ K*A+K*rate := add_le_add (le_mul_of_one_le_left hA hK1) le_rfl
      _ = _ := by ring
  have hh := upper_min_bounds hcapbound hratebound
  simpa only [gaussianNuisance, lr_scales, hq, if_false, beta, cap, rate] using hh

end
end Papers.CateLrNov22.Prior
