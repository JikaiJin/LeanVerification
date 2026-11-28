module
public import Papers.CateLrNov22.Prior.T3
public import Papers.CateLrNov22.Prior.T4
public import Papers.CateLrNov22.Prior.Helpers.ConfidenceTwoPoint
public import Papers.CateLrNov22.Prior.Helpers.CubeNativePackets

/-! Confidence monotonicity and the fixed direction for the matching lower bound. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal
noncomputable section
variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

/-- For [moment exponent r](hyp:r), if [gamma is at most gamma prime](hyp:hg), then
[the local minimax risk at gamma prime is at most the risk at gamma, with sample
size, radii, reference candidate, and projection held fixed](goal). -/
lemma local_minimax_risk_antitone_confidence (n : ℕ) (r : ℝ≥0∞)
    (c eg em : ℝ) (ref : Candidate (Cube d)) (proj : MetricProjection (cubeMeasure d))
    {gamma gamma' : ℝ} (hg : gamma ≤ gamma') :
    local_minimax_risk n gamma' r c eg em ref proj ≤
      local_minimax_risk n gamma r c eg em ref proj := by
  apply iInf_mono
  intro T
  apply iSup_mono
  intro z
  apply EReal.toENNReal_le_toENNReal
  apply sInf_le_sInf
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨t, (ENNReal.ofReal_le_ofReal (by linarith)).trans ht, rfl⟩

/-- For [moment exponent r](hyp:r), [the canonical polynomial or Gaussian minimax
case](hyp:hcase) implies [both a localized-packet or Gaussian alternative and a
polynomial-sampling or Gaussian alternative, each with its corresponding canonical
scales](goal). -/
lemma matching_lower_cases (r : ℝ≥0∞) (R p cLambda CLambda CInfinity sigma : ℝ)
    (data : (ℕ → ℝ) × (ℕ → H)) (sc : Scales)
    (hcase : canonicalMinimaxCase data r R p cLambda CLambda CInfinity sigma sc) :
    ((assumption_localized_packet_setting p ∧ assumption_localized_packet (cubeMeasure d) H p ∧
        sc = polynomialScales r R p) ∨
      (assumption_lr_minimax_gaussian_case d sigma (H := H) ∧ sc = gaussianScales r R d)) ∧
    ((assumption_rkhs_sampling_polynomial_case (H := H) (cubeMeasure d) data.1 r p cLambda CLambda ∧
        sc = polynomialScales r R p) ∨
      (assumption_lr_minimax_gaussian_case d sigma (H := H) ∧ sc = gaussianScales r R d)) := by
  rcases hcase with ⟨hp, hs⟩ | hg
  · have hsetting : assumption_localized_packet_setting p := ⟨hp.1.1, hp.1.2.1⟩
    rcases hp.2.2 with ht | ⟨hr, hl, hc⟩
    · exact ⟨Or.inl ⟨hsetting, localized_packet_of_tiled _ _ ht, hs⟩,
        Or.inl ⟨Or.inl ⟨hsetting, ht⟩, hs⟩⟩
    · exact ⟨Or.inl ⟨hsetting, hl, hs⟩, Or.inl ⟨Or.inr ⟨hr, hc⟩, hs⟩⟩
  · exact ⟨Or.inr hg, Or.inr hg⟩

/-- For [moment exponent r](hyp:r), if [r is at least two](hyp:hr), [the RKHS setup
holds with diagonal kernel bound kappa](hyp:hk), and [the canonical polynomial or
Gaussian minimax case holds](hyp:hcase), then [there exists an RKHS direction with
population L2 norm one and finite essential supremum, with r at least two](goal). -/
lemma matching_lower_unit_direction (r : ℝ≥0∞) (hr : 2 ≤ r)
    (R p cLambda CLambda CInfinity sigma kappa : ℝ)
    (data : (ℕ → ℝ) × (ℕ → H)) (sc : Scales)
    (hk : assumption_rkhs_setup H kappa)
    (hcase : canonicalMinimaxCase data r R p cLambda CLambda CInfinity sigma sc) :
    ∃ h0 : H, assumption_confidence_two_point_direction (cubeMeasure d) r h0 := by
  have hcases := (matching_lower_cases r R p cLambda CLambda CInfinity sigma data sc hcase).1
  obtain ⟨h, hh⟩ := lower_case_nonzero_direction p sigma kappa hk (by
    rcases hcases with hp | hg
    · exact Or.inl hp.2.1
    · exact Or.inr hg.1)
  let a := (kernelNorm (cubeMeasure d) 2 h)⁻¹
  refine ⟨a • h, hr, ?_, (kernel_measurable_memLp H kappa hk _ ⊤).2⟩
  unfold kernelNorm populationNorm
  rw [RKHS.coe_smul, eLpNorm_const_smul, ENNReal.toReal_mul,
    Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.mpr hh)]
  exact inv_mul_cancel₀ hh.ne'

/-- For [moment exponent r](hyp:r), if [the scales satisfy the canonical polynomial
or Gaussian minimax case](hyp:hcase) and [at least one of the two nuisance radii is
zero](hyp:hz), then [the nuisance scale at those radii is zero](goal). -/
lemma matching_lower_nuisance_zero (r : ℝ≥0∞) (R p cLambda CLambda CInfinity sigma : ℝ)
    (data : (ℕ → ℝ) × (ℕ → H)) (sc : Scales)
    (hcase : canonicalMinimaxCase data r R p cLambda CLambda CInfinity sigma sc)
    (eg em : ℝ) (hz : eg = 0 ∨ em = 0) : sc.2 eg em = 0 := by
  rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases hz with rfl | rfl <;>
    simp [polynomialScales, gaussianScales, polynomialNuisance, gaussianNuisance, lr_scales]

/-- For [moment exponent r](hyp:r), if [the RKHS radius R is positive](hyp:hR) and
[the scales satisfy the canonical polynomial or Gaussian minimax case](hyp:hcase),
then [there is a positive constant b such that the sampling scale is at least
b divided by the square root of n for every sample size n at least one](goal). -/
lemma matching_lower_sampling_floor (r : ℝ≥0∞) (R p cLambda CLambda CInfinity sigma : ℝ)
    (hR : 0 < R) (data : (ℕ → ℝ) × (ℕ → H)) (sc : Scales)
    (hcase : canonicalMinimaxCase data r R p cLambda CLambda CInfinity sigma sc) :
    ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ, 1 ≤ n → b / Real.sqrt n ≤ sc.1 n := by
  rcases hcase with ⟨hp, rfl⟩ | ⟨hg, rfl⟩
  · refine ⟨R^(p/(1+p)), Real.rpow_pos_of_pos hR _, ?_⟩
    intro n hn
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hp0 : 0 < p := hp.1.1
    have hpower : -(1/2 : ℝ) ≤ -(1/(2*(1+p))) := by
      have hh : 1/(2*(1+p)) ≤ (1/2 : ℝ) :=
        (div_le_div_iff₀ (by positivity : 0 < 2*(1+p)) (by norm_num : (0 : ℝ) < 2)).mpr
          (by nlinarith)
      linarith
    have hbase : (n : ℝ)^(-(1/2 : ℝ)) = 1/Real.sqrt n := by
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, one_div]
    change _ ≤ R^(p/(1+p))*(n : ℝ)^(-(1/(2*(1+p))))
    calc
      _ = R^(p/(1+p))*(n : ℝ)^(-(1/2 : ℝ)) := by rw [hbase]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hnR hpower) (Real.rpow_nonneg hR.le _)
  · refine ⟨1, zero_lt_one, ?_⟩
    intro n hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    have ht : 0 ≤ (n : ℝ)*R^2 := by positivity
    have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hlog : 0 < Real.log (Real.exp 1+(n : ℝ)*R^2) := Real.log_pos (by linarith)
    have hden : 0 < Real.log (Real.exp 1+Real.log (Real.exp 1+(n : ℝ)*R^2)) :=
      Real.log_pos (by linarith)
    have hscale : 1 ≤ gauss_scale ((n : ℝ)*R^2) := by
      unfold gauss_scale
      linarith [div_pos hlog hden]
    have hpow : 1 ≤ gauss_scale ((n : ℝ)*R^2)^((d : ℝ)/2) :=
      Real.one_le_rpow hscale (by positivity)
    change _ ≤ (n : ℝ)^(-(1/2 : ℝ))*_
    have hbase : (n : ℝ)^(-(1/2 : ℝ)) = 1/Real.sqrt n := by
      rw [Real.rpow_neg hnR.le, ← Real.sqrt_eq_rpow, one_div]
    rw [hbase]
    exact le_mul_of_one_le_right (by positivity) hpow

/-- For [moment exponent r](hyp:r), if [the RKHS radius R is positive](hyp:hR) and
[the polynomial or Gaussian minimax assumptions hold with scale agreement on
nonnegative nuisance radii](hyp:hcase), then [there is a positive constant b such
that the sampling scale is at least b divided by the square root of n for every
sample size n at least one](goal). -/
lemma matching_lower_sampling_floor_on_domain (r : ℝ≥0∞) (R p cLambda CLambda CInfinity sigma : ℝ)
    (hR : 0 < R) (data : (ℕ → ℝ) × (ℕ → H)) (sc : Scales)
    (hcase : assumption_pin_2 data r R p cLambda CLambda CInfinity sigma sc) :
    ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ, 1 ≤ n → b / Real.sqrt n ≤ sc.1 n := by
  rcases hcase with ⟨hp,hs⟩ | ⟨hg,hs⟩
  · rw [hs.1]
    exact matching_lower_sampling_floor r R p cLambda CLambda CInfinity sigma hR data
      _ (Or.inl ⟨hp,rfl⟩)
  · rw [hs.1]
    exact matching_lower_sampling_floor r R p cLambda CLambda CInfinity sigma hR data
      _ (Or.inr ⟨hg,rfl⟩)

/-- If [a is nonnegative](hyp:ha), [b is nonnegative](hyp:hb), and [e is
nonnegative](hyp:he), then [the minimum of a and b + e is at most the sum of the
minimum of a and b and the minimum of a and e](goal). -/
lemma matching_lower_min_add (a b e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) :
    min a (b+e) ≤ min a b + min a e := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min ha he))
  · rcases le_total a e with hae | hea
    · rw [min_eq_left hae]
      exact (min_le_left _ _).trans (le_add_of_nonneg_left (le_min ha hb))
    · rw [min_eq_right hba, min_eq_right hea]
      exact min_le_right _ _

/-- Suppose [a is positive](hyp:ha), [b is positive](hyp:hb), [the nuisance radius
eg is nonnegative](hyp:heg), [S is nonnegative](hyp:hS), [t is nonnegative](hyp:ht),
and [N is nonnegative](hyp:hN). If [a nonnegative, possibly infinite risk](hyp:risk)
is bounded below by [a times N](hyp:h1),
[a times the minimum of eg and S](hyp:h2), and [b times the minimum of eg and
t](hyp:h3), then [it is bounded below by one third of the minimum of a and b times
the sum of N and the minimum of eg and S + t](goal). -/
lemma matching_lower_three_bounds (a b eg S t N : ℝ) (risk : ℝ≥0∞)
    (ha : 0 < a) (hb : 0 < b) (heg : 0 ≤ eg) (hS : 0 ≤ S) (ht : 0 ≤ t) (hN : 0 ≤ N)
    (h1 : ENNReal.ofReal (a*N) ≤ risk)
    (h2 : ENNReal.ofReal (a*min eg S) ≤ risk)
    (h3 : ENNReal.ofReal (b*min eg t) ≤ risk) :
    ENNReal.ofReal (min a b/3*(min eg (S+t)+N)) ≤ risk := by
  by_cases htop : risk = ⊤
  · rw [htop]; exact le_top
  have h1' := (ENNReal.ofReal_le_iff_le_toReal htop).mp h1
  have h2' := (ENNReal.ofReal_le_iff_le_toReal htop).mp h2
  have h3' := (ENNReal.ofReal_le_iff_le_toReal htop).mp h3
  apply (ENNReal.ofReal_le_iff_le_toReal htop).mpr
  have hmin := matching_lower_min_add eg S t heg hS ht
  have hN' := mul_le_mul_of_nonneg_right (min_le_left a b) hN
  have hS' := mul_le_mul_of_nonneg_right (min_le_left a b) (le_min heg hS)
  have ht' := mul_le_mul_of_nonneg_right (min_le_right a b) (le_min heg ht)
  have hh := mul_le_mul_of_nonneg_left hmin (le_min ha.le hb.le)
  nlinarith

/-- If [the sample size n is at least one](hyp:hn), [gamma exceeds 1/16](hyp:hg),
[b is positive](hyp:hb), and [S is at least b divided by the square root of
n](hyp:hS), then [the square root of the ratio log(1/gamma)/n is at most S times
the square root of log 16 divided by b](goal). -/
lemma matching_lower_confidence_large (n : ℕ) (hn : 1 ≤ n) (gamma b S : ℝ)
    (hg : 1/16 < gamma) (hb : 0 < b) (hS : b/Real.sqrt n ≤ S) :
    Real.sqrt (Real.log (1/gamma)/n) ≤ (Real.sqrt (Real.log 16)/b)*S := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hg0 : 0 < gamma := by linarith
  have hlog : Real.log (1/gamma) ≤ Real.log 16 :=
    Real.log_le_log (by positivity) ((div_le_iff₀ hg0).mpr (by linarith))
  calc
    _ ≤ Real.sqrt (Real.log 16/(n : ℝ)) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlog hnR.le)
    _ = Real.sqrt (Real.log 16)/Real.sqrt n := Real.sqrt_div (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 16)) (n : ℝ)
    _ = (Real.sqrt (Real.log 16)/b)*(b/Real.sqrt n) := by field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hS (by positivity)

/-- If [eg is nonnegative](hyp:heg), [S is nonnegative](hyp:hS), [D is
nonnegative](hyp:hD), and [t is at most D times S](hyp:ht), then [the minimum of
eg and t is at most (1 + D) times the minimum of eg and S](goal). -/
lemma matching_lower_scaled_min (eg S t D : ℝ) (heg : 0 ≤ eg) (hS : 0 ≤ S)
    (hD : 0 ≤ D) (ht : t ≤ D*S) : min eg t ≤ (1+D)*min eg S := by
  rcases le_total eg S with he | he
  · rw [min_eq_left he]
    exact (min_le_left _ _).trans (by nlinarith)
  · rw [min_eq_right he]
    exact (min_le_right _ _).trans (by nlinarith)

/-- If [eg is nonnegative](hyp:heg), [t is nonnegative](hyp:ht), and [B is
positive](hyp:hB), then [one half of the minimum of 1/B and the square root of
1/8, multiplied by the minimum of eg and t, is at most one half of the minimum
of eg/B and t times the square root of 1/8](goal). -/
lemma matching_lower_confidence_small (eg t B : ℝ) (heg : 0 ≤ eg) (ht : 0 ≤ t)
    (hB : 0 < B) :
    (1/2*min (1/B) (Real.sqrt (1/8 : ℝ)))*min eg t ≤
      1/2*min (eg/B) (Real.sqrt (1/8 : ℝ)*t) := by
  let q := min (1/B) (Real.sqrt (1/8 : ℝ))
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hh : q*min eg t ≤ min (eg/B) (Real.sqrt (1/8 : ℝ)*t) := by
    apply le_min
    · calc
        _ ≤ q*eg := mul_le_mul_of_nonneg_left (min_le_left _ _) hq
        _ ≤ (1/B)*eg := mul_le_mul_of_nonneg_right (min_le_left _ _) heg
        _ = _ := by ring
    · exact (mul_le_mul_of_nonneg_left (min_le_right eg t) hq).trans
        (mul_le_mul_of_nonneg_right (min_le_right _ _) ht)
  exact (by simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 1/2))

end
end Papers.CateLrNov22.Prior
