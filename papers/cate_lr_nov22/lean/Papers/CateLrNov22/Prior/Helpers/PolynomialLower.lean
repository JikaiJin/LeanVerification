module
public import Papers.CateLrNov22.Prior.Helpers.LocalizedPacketInterpolation
public import Papers.CateLrNov22.Prior.Helpers.PolynomialLowerScale
public import Papers.CateLrNov22.Prior.Helpers.KernelCases

/-! Assembly of the polynomial nuisance lower bound from actual localized packets. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal
noncomputable section
variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

/-- For [a positive signal q](hyp:q,hq), [a positive RKHS radius R](hyp:R,hR),
and [a nonnegative exponent a](hyp:a,ha), [the budget expression
$q(q/R)^{-a/(1+a)}$ equals $R^{a/(1+a)}q^{1/(1+a)}$](goal). -/
lemma polynomial_lower_budget_identity (q R a : ℝ) (hq : 0 < q) (hR : 0 < R)
    (ha : 0 ≤ a) : q*(q/R)^(-a/(1+a)) = R^(a/(1+a))*q^(1/(1+a)) := by
  have he : 1+a ≠ 0 := by positivity
  rw [show -a/(1+a) = -(a/(1+a)) by ring,
    Real.rpow_neg (by positivity : 0 ≤ q/R), Real.div_rpow hq.le hR.le, inv_div]
  calc
    _ = R^(a/(1+a))*(q/q^(a/(1+a))) := by ring
    _ = R^(a/(1+a))*q^(1-a/(1+a)) := by rw [Real.rpow_sub hq, Real.rpow_one]
    _ = _ := by congr 2; field_simp; ring

/-- For [a nuisance exponent r](hyp:r), [a positive half-exponent t](hyp:t,ht),
[a positive spectral exponent p](hyp:p,hp), [a positive RKHS radius R](hyp:R,hR),
and [positive outcome and propensity radii eg and em](hyp:eg,em,heg,hem), assume
[the truncated nuisance exponent equals twice t](hyp:htr) and
[$p(2/t-1)$ is nonnegative](hyp:ha). Then [the minimum of
$(eg\,em)(\max(eg,em))^{-p(2/t-1)/(p/t)}$ and
$(eg\,em)(eg\,em/R)^{-p(2/t-1)/(1+p(2/t-1))}$ equals the polynomial nuisance
rate at r, eg, em, R and p](goal). -/
lemma polynomial_lower_profile_identity (r : ℝ≥0∞) (t p R eg em : ℝ)
    (ht : 0 < t) (hp : 0 < p) (hR : 0 < R) (heg : 0 < eg) (hem : 0 < em)
    (htr : truncatedExponent r = 2*t) (ha : 0 ≤ p*(2/t-1)) :
    min ((eg*em)*(max eg em)^(-(p*(2/t-1))/(p/t)))
      ((eg*em)*(eg*em/R)^(-(p*(2/t-1))/(1+p*(2/t-1)))) =
      polynomialNuisance r eg em R p := by
  have hq : 0 < eg*em := mul_pos heg hem
  have hm : 0 < max eg em := lt_max_of_lt_left heg
  have hexp : -(p*(2/t-1))/(p/t) = t-2 := by field_simp; ring
  have hcap : (eg*em)*(max eg em)^(t-2) = min eg em*(max eg em)^(t-1) := by
    rw [← min_mul_max eg em, mul_assoc]
    congr 1
    conv_lhs => lhs; rw [← Real.rpow_one (max eg em)]
    rw [← Real.rpow_add hm]
    congr 1
    ring
  rw [hexp, hcap, polynomial_lower_budget_identity (eg*em) R (p*(2/t-1)) hq hR ha]
  dsimp only [polynomialNuisance, lr_scales]
  rw [if_neg hq.ne', htr]
  have he : 4/(2*t)-1 = 2/t-1 := by ring
  simp only [he, mul_div_cancel_left₀ t (by norm_num : (2 : ℝ) ≠ 0)]

/-- In [dimension at least one](hyp:hd), let [the nuisance exponent r](hyp:r)
[be at least two](hyp:hr) and [at most four](hyp:hr4). Take
[an RKHS radius R](hyp:R) [that is positive](hyp:hR), [a margin c](hyp:c)
[that is positive](hyp:hc) and [less than one quarter](hyp:hc1), and
[a confidence error probability gamma](hyp:gamma) [that is positive](hyp:hg)
and [less than one half](hyp:hg1). Suppose [the RKHS is separable with a
continuous kernel whose square-root diagonal has exact supremum kappa](hyp:hk),
where [kappa is the kernel bound](hyp:kappa), [the packet exponent p](hyp:p)
[lies strictly between zero and one](hyp:hp), and [localized packets with the
required L1, L2 and essential-supremum bounds exist at every sufficiently small
scale under the uniform cube measure](hyp:hpackets). Then [there are positive
constants cr and eps0 such that, for every sample size of at least one and all
positive nuisance radii eg and em at most eps0, the local minimax risk around
the constant one-half nuisance pair for projection onto the RKHS ball of radius
R is at least cr times the polynomial nuisance rate](goal). -/
lemma lr_rkhs_lower_polynomial_two_four (hd : 1 ≤ d) (r : ℝ≥0∞)
    (hr : 2 ≤ r) (hr4 : r ≤ 4) (R c gamma kappa p : ℝ)
    (hR : 0 < R) (hc : 0 < c) (hc1 : c < 1/4) (hg : 0 < gamma) (hg1 : gamma < 1/2)
    (hk : assumption_rkhs_setup H kappa) (hp : assumption_localized_packet_setting p)
    (hpackets : assumption_localized_packet (cubeMeasure d) H p) :
    ∃ cr eps0 : ℝ, 0 < cr ∧ 0 < eps0 ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ eg em : ℝ, 0 < eg → eg ≤ eps0 → 0 < em → em ≤ eps0 →
        ENNReal.ofReal (cr*polynomialNuisance r eg em R p) ≤
          local_minimax_risk n gamma r c eg em (constantPair (Cube d))
            (ballProjection H kappa R hk hR) := by
  have hrtop : r ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hr4 (by norm_num))
  have hrlo : (2 : ℝ) ≤ r.toReal := by simpa using ENNReal.toReal_mono hrtop hr
  have hrhi : r.toReal ≤ 4 := by simpa using ENNReal.toReal_mono (by norm_num) hr4
  let t := r.toReal/2
  have ht1 : 1 ≤ t := by dsimp [t]; linarith
  have ht2 : t ≤ 2 := by dsimp [t]; linarith
  have ht : 0 < t := by linarith
  have hrid : ENNReal.ofReal (2*t) = r := by
    dsimp [t]
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.ofReal_toReal hrtop]
  have htr : truncatedExponent r = 2*t := by
    simp only [truncatedExponent, if_neg hrtop, min_eq_left hrhi]
    dsimp [t]
    ring
  have ha : 0 ≤ p*(2/t-1) := mul_nonneg hp.1.le (by
    have hdiv : 1 ≤ 2/t := (le_div_iff₀ ht).mpr (by linarith)
    linarith)
  have hb : 0 < p/t := div_pos hp.1 ht
  obtain ⟨tau0, CH, CS, Csep, htau0, hCH, hCS, hCsep, hprofile⟩ :=
    localized_packet_minimax_profile hd t ht1 ht2 R c gamma kappa p
      hR hc hc1 hg hg1 hk hpackets
  obtain ⟨eps0, k, heps0, hkpos, hscale⟩ := polynomial_lower_scale_exists
    R tau0 CH CS c (p*(2/t-1)) (p/t) hR htau0 hCH hCS hc ha hb
  refine ⟨Csep*k, eps0, mul_pos hCsep hkpos, heps0, ?_⟩
  intro n hn eg em heg hegE hem hemE
  obtain ⟨tau, htau, htau0', hcap, hbudget, hsignal⟩ := hscale eg em heg hem hegE hemE
  have he : 1-p+2*p/t = 1+p*(2/t-1) := by ring
  have hlower := hprofile tau htau htau0' eg em heg.le hem.le
    (by simpa only [neg_div] using hcap) (by simpa only [he] using hbudget) n hn
  rw [hrid] at hlower
  have hid := polynomial_lower_profile_identity r t p R eg em ht hp.1 hR heg hem htr ha
  rw [hid] at hsignal
  apply le_trans (b := ENNReal.ofReal (Csep*(eg*em)*tau^(-p*(2/t-1)))) _ hlower
  apply ENNReal.ofReal_le_ofReal
  have hs := mul_le_mul_of_nonneg_left hsignal hCsep.le
  simpa only [neg_mul, mul_assoc] using hs

end
end Papers.CateLrNov22.Prior
