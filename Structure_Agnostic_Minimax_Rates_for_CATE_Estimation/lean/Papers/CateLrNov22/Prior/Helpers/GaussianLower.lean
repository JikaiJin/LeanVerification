module
public import Papers.CateLrNov22.Prior.Helpers.GaussianLowerPacket
public import Papers.CateLrNov22.Prior.Helpers.GaussianLowerScale

/-! Assembly of the Gaussian nuisance lower rate from actual packets and integer cutoffs. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal
noncomputable section
variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

/-- Suppose [the dimension d is at least one](hyp:hd), [r is a nonnegative
extended-real nuisance exponent](hyp:r), [t is positive](hyp:ht), [eg is
positive](hyp:heg), [em is positive](hyp:hem), and [the truncated exponent of r
equals 2t](hyp:htr). Then [the minimum of eg em times max(eg, em) to the power
−d(2/t − 1)/(d/t) and eg em times ℓ(R/(eg em)) to the power d(2/t − 1)
equals the Gaussian nuisance rate at r, eg, em, R, and d](goal). -/
lemma gaussian_lower_profile_identity (hd : 1 ≤ d) (r : ℝ≥0∞) (t R eg em : ℝ)
    (ht : 0 < t) (heg : 0 < eg) (hem : 0 < em)
    (htr : truncatedExponent r = 2*t) :
    min ((eg*em)*(max eg em)^(-((d : ℝ)*(2/t-1))/((d : ℝ)/t)))
      ((eg*em)*gauss_scale (R/(eg*em))^((d : ℝ)*(2/t-1))) =
      gaussianNuisance r eg em R d := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hq : 0 < eg*em := mul_pos heg hem
  have hm : 0 < max eg em := lt_max_of_lt_left heg
  have hexp : -((d : ℝ)*(2/t-1))/((d : ℝ)/t) = t-2 := by field_simp; ring
  have hcap : (eg*em)*(max eg em)^(t-2) = min eg em*(max eg em)^(t-1) := by
    rw [← min_mul_max eg em, mul_assoc]
    congr 1
    conv_lhs => lhs; rw [← Real.rpow_one (max eg em)]
    rw [← Real.rpow_add hm]
    congr 1
    ring
  rw [hexp, hcap]
  dsimp only [gaussianNuisance, lr_scales]
  rw [if_neg hq.ne', htr]
  congr 2 <;> congr 1 <;> ring

/-- Suppose [d is at least one](hyp:hd), [r is a nonnegative extended-real
nuisance exponent](hyp:r) with [r at least two](hyp:hr) and [r at most
four](hyp:hr4), [R is positive](hyp:hR), [c is positive](hyp:hc) and [less than
one quarter](hyp:hc1), and [γ is positive](hyp:hg) and [less than one
half](hyp:hg1). If [H is separable with a continuous kernel and κ is its
nonnegative supremum of square-root diagonal kernel values](hyp:hk), and [σ
is positive and H is linearly isometric to the Gaussian RKHS with bandwidth σ,
preserving function values](hyp:hcase), then [there are positive constants cr
and ε₀ such that, for every sample size n at least one and nuisance radii eg
and em in `(0, ε₀]`, the local minimax risk at the constant pair over the
projected radius-R ball in H is at least cr times the Gaussian nuisance rate](goal). -/
lemma lr_rkhs_lower_gaussian_two_four (hd : 1 ≤ d) (r : ℝ≥0∞)
    (hr : 2 ≤ r) (hr4 : r ≤ 4) (R c gamma kappa sigma : ℝ)
    (hR : 0 < R) (hc : 0 < c) (hc1 : c < 1/4) (hg : 0 < gamma) (hg1 : gamma < 1/2)
    (hk : assumption_rkhs_setup H kappa)
    (hcase : assumption_lr_minimax_gaussian_case d sigma (H := H)) :
    ∃ cr eps0 : ℝ, 0 < cr ∧ 0 < eps0 ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ eg em : ℝ, 0 < eg → eg ≤ eps0 → 0 < em → em ≤ eps0 →
        ENNReal.ofReal (cr*gaussianNuisance r eg em R d) ≤
          local_minimax_risk n gamma r c eg em (constantPair (Cube d))
            (ballProjection H kappa R hk hR) := by
  have hrtop : r ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hr4 (by norm_num))
  have hrlo : (2 : ℝ) ≤ r.toReal := by simpa using ENNReal.toReal_mono hrtop hr
  have hrhi : r.toReal ≤ 4 := by simpa using ENNReal.toReal_mono (by norm_num) hr4
  let t := r.toReal/2
  have ht1 : 1 ≤ t := by dsimp [t]; linarith
  have ht2 : t ≤ 2 := by dsimp [t]; linarith
  have ht : 0 < t := by linarith
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hrid : ENNReal.ofReal (2*t) = r := by
    dsimp [t]
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.ofReal_toReal hrtop]
  have htr : truncatedExponent r = 2*t := by
    simp only [truncatedExponent, if_neg hrtop, min_eq_left hrhi]
    dsimp [t]
    ring
  have ha : 0 ≤ (d : ℝ)*(2/t-1) := mul_nonneg hdpos.le (by
    have hdiv : 1 ≤ 2/t := (le_div_iff₀ ht).mpr (by linarith)
    linarith)
  have hb : 0 < (d : ℝ)/t := div_pos hdpos ht
  obtain ⟨C, CH, CS, Csep, hC, hCH, hCS, hCsep, hprofile⟩ :=
    gaussian_packet_minimax_profile hd t ht1 ht2 R c gamma kappa sigma
      hR hc hc1 hg hg1 hk hcase
  obtain ⟨eps0, k, heps0, hkpos, hscale⟩ := gaussian_lower_scale_exists
    R c C CH CS ((d : ℝ)*(2/t-1)) ((d : ℝ)/t) hR hc hC hCH hCS ha hb
  refine ⟨Csep*k, eps0, mul_pos hCsep hkpos, heps0, ?_⟩
  intro n hn eg em heg hegE hem hemE
  obtain ⟨m, hm, hcap, hbudget, hsignal⟩ := hscale eg em heg hem hegE hemE
  have hbudget' : CH*(eg*em)*(m : ℝ)^(2*(d : ℝ)/t)*
      Real.exp (C*m*Real.log (Real.exp 1+m)) ≤ R := by
    simpa only [mul_div_assoc] using hbudget
  have hlower := hprofile m hm eg em heg.le hem.le hcap hbudget' n hn
  rw [hrid] at hlower
  rw [gaussian_lower_profile_identity hd r t R eg em ht heg hem htr] at hsignal
  apply le_trans (b := ENNReal.ofReal (Csep*(eg*em)*(m : ℝ)^((d : ℝ)*(2/t-1)))) _ hlower
  apply ENNReal.ofReal_le_ofReal
  have hs := mul_le_mul_of_nonneg_left hsignal hCsep.le
  simpa only [mul_assoc] using hs

end
end Papers.CateLrNov22.Prior
