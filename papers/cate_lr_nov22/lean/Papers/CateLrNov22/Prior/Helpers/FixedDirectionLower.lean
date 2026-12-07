module
public import Papers.CateLrNov22.Prior.Helpers.SquareRootLower
public import Papers.CateLrNov22.Prior.Helpers.KernelCases
public import Papers.CateLrNov22.Prior.Helpers.GaussianPacket

/-! The fixed-direction branch of the RKHS lower theorem, at and above exponent four. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal
noncomputable section
variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

/-- For [norm exponent r](hyp:r), if [r is at least four](hyp:hr), then [its truncated exponent
equals four](goal). -/
lemma truncatedExponent_of_four_le (r : ℝ≥0∞) (hr : 4 ≤ r) : truncatedExponent r = 4 := by
  unfold truncatedExponent
  split_ifs with ht
  · rfl
  · exact min_eq_right (by simpa using ENNReal.toReal_mono ht hr)

/-- For [norm exponent r](hyp:r), if [r is at least four](hyp:hr), then [the polynomial-case
nuisance scale equals the product of the two nuisance radii](goal). -/
lemma polynomialNuisance_of_four_le (r : ℝ≥0∞) (hr : 4 ≤ r) (eg em R p : ℝ) :
    polynomialNuisance r eg em R p = eg*em := by
  unfold polynomialNuisance lr_scales
  rw [truncatedExponent_of_four_le r hr]
  norm_num

/-- For [norm exponent r](hyp:r), if [r is at least four](hyp:hr), then [the Gaussian-case
nuisance scale equals the product of the two nuisance radii](goal). -/
lemma gaussianNuisance_of_four_le (r : ℝ≥0∞) (hr : 4 ≤ r) (eg em R : ℝ) (d : ℕ) :
    gaussianNuisance r eg em R d = eg*em := by
  unfold gaussianNuisance lr_scales
  rw [truncatedExponent_of_four_le r hr]
  norm_num

/-- If [the reproducing kernel Hilbert space is separable with a continuous kernel
whose square-root diagonal has the specified nonnegative supremum](hyp:hk), and
[it admits a localized packet family or is isometrically equivalent to the Gaussian
space with the same pointwise function values and positive bandwidth](hyp:hcase),
then [it contains a function with strictly positive population square-integrable norm
under the uniform cube measure](goal). -/
lemma lower_case_nonzero_direction (p sigma kappa : ℝ) (hk : assumption_rkhs_setup H kappa)
    (hcase : assumption_localized_packet (cubeMeasure d) H p ∨
      assumption_lr_minimax_gaussian_case d sigma (H := H)) :
    ∃ h : H, 0 < kernelNorm (cubeMeasure d) 2 h := by
  rcases hcase with hpoly | hgau
  · obtain ⟨t, c2, C2, c1, C1, Ci, ht, hc2, hC2, hc1, hC1, hCi, hp⟩ := hpoly
    obtain ⟨h, hh⟩ := hp t ht le_rfl
    exact ⟨h, (mul_pos hc2 ht).trans_le hh.2.2.1⟩
  · obtain ⟨hsigma, e, he⟩ := hgau
    letI : Fact (0 < sigma) := ⟨hsigma⟩
    let F := GaussianPacket.packetMember d sigma 2
    obtain ⟨a, ha, b, hb, hp⟩ := GaussianPacket.packet_spatial_scales d sigma
    have hF : 0 < GaussianPacket.packetNorm d sigma 2 2 :=
      (div_pos (Real.sqrt_pos.mpr ha) (by positivity)).trans_le (hp 2 le_rfl).2.2.1
    refine ⟨e.symm F, ?_⟩
    have heq : (fun x => (e.symm F) x) = (fun x => F x) := by
      funext x
      exact (he (e.symm F) x).symm.trans (by simp)
    simpa only [kernelNorm, populationNorm, heq, GaussianPacket.packetNorm, F] using hF

/-- If [the covariate dimension is positive](hyp:hd), [the nuisance norm exponent](hyp:r)
[is at least four](hyp:hr), [the Hilbert ball radius is positive](hyp:hR),
[the overlap margin is positive](hyp:hc) and [less than one quarter](hyp:hc1),
[the tail probability is positive](hyp:hg) and [less than one half](hyp:hg1),
[the reproducing kernel Hilbert space is separable with a continuous kernel whose
square-root diagonal has the specified nonnegative supremum](hyp:hk), and
[either a localized packet family with exponent strictly between zero and one
exists and the scales are the polynomial scales, or the space is pointwise
isometrically equivalent to the positive-bandwidth Gaussian space and the scales
are the Gaussian scales](hyp:hcase), then [there are positive constants, independent
of sample size and nuisance radii, such that for every positive sample size and
every pair of positive nuisance radii below the resulting threshold, the local
minimax quantile risk at the constant reference pair for projection onto the Hilbert
ball is bounded below by the first constant times the nuisance component of the scales](goal). -/
lemma lr_rkhs_lower_four_le (hd : 1 ≤ d) (r : ℝ≥0∞) (hr : 4 ≤ r)
    (R c gamma kappa p sigma : ℝ) (hR : 0 < R) (hc : 0 < c) (hc1 : c < 1/4)
    (hg : 0 < gamma) (hg1 : gamma < 1/2) (hk : assumption_rkhs_setup H kappa)
    (sc : Scales)
    (hcase : ((assumption_localized_packet_setting p ∧
        assumption_localized_packet (cubeMeasure d) H p ∧ sc = polynomialScales r R p) ∨
      (assumption_lr_minimax_gaussian_case d sigma (H := H) ∧ sc = gaussianScales r R d))) :
    ∃ cr eps0 : ℝ, 0 < cr ∧ 0 < eps0 ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ eg em : ℝ, 0 < eg → eg ≤ eps0 → 0 < em → em ≤ eps0 →
        ENNReal.ofReal (cr*sc.2 eg em) ≤ local_minimax_risk n gamma r c eg em
          (constantPair (Cube d)) (ballProjection H kappa R hk hR) := by
  have hr2 : (2 : ℝ≥0∞) ≤ r := (by norm_num : (2 : ℝ≥0∞) ≤ 4).trans hr
  have hex : ∃ h : H, 0 < kernelNorm (cubeMeasure d) 2 h := by
    apply lower_case_nonzero_direction p sigma kappa hk
    rcases hcase with hp | hg
    · exact Or.inl hp.2.1
    · exact Or.inr hg.1
  obtain ⟨h, h2⟩ := hex
  have ht := kernelNorm_pos_of_L2_pos kappa hk h h2 (r/2)
    (ne_of_gt (ENNReal.div_pos (ne_of_gt (lt_of_lt_of_le (by norm_num) hr2)) (by norm_num)))
  obtain ⟨cr, eps0, hcr, heps, hlower⟩ := fixed_direction_product_minimax_lower
    hd r hr2 R c gamma kappa hR hc hc1 hg hg1 hk h h2 ht
  refine ⟨cr, eps0, hcr, heps, ?_⟩
  intro n hn eg em heg hegE hem hemE
  have heq : sc.2 eg em = eg*em := by
    rcases hcase with hp | hg
    · rw [hp.2.2]
      exact polynomialNuisance_of_four_le r hr eg em R p
    · rw [hg.2]
      exact gaussianNuisance_of_four_le r hr eg em R d
  rw [heq]
  exact hlower n hn eg em heg.le hegE hem.le hemE

end
end Papers.CateLrNov22.Prior
