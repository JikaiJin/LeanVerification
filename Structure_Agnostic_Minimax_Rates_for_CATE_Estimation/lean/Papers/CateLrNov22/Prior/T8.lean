module
public import Papers.CateLrNov22.Prior.T3

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

/-- Suppose [the covariate dimension is positive](hyp:hd), [the RKHS radius R is
positive](hyp:hR), [the overlap margin c is positive](hyp:hc) and [less than one
quarter](hyp:hc1), [the tail probability gamma is positive](hyp:hg) and [less than
one half](hyp:hg1), [the RKHS is separable with a continuous kernel whose exact
supremum of square-root diagonal values is kappa](hyp:hk), and [the second-moment
lower-bound assumptions hold at every positive sample size](hyp:hpin). Then
[the local minimax quantile risk for projection onto the radius-R RKHS ball at
the constant reference pair has the following two lower bounds under L2 nuisance
control: if the localized packet setting and packet existence assumptions hold
at exponent p, there are positive constants a and eps0 such that, for every
positive sample size and error radii eg and em in $(0,\mathrm{eps0}]$, the risk
is at least $a\min\{eg,em,R^{p/(1+p)}(eg\,em)^{1/(1+p)}\}$; if the RKHS satisfies
the Gaussian kernel assumption with bandwidth sigma, there are positive constants
a and eps0 such that, over the same range of sample sizes and error radii, the
risk is at least $a\min\{eg,em,eg\,em\,\ell(R/(eg\,em))^d\}$](goal).

Here $\ell(t)=1+\log(e+t)/\log(e+\log(e+t))$ is the Gaussian logarithmic scale;
the constants may differ between the two cases. -/
theorem l2_nuisance_lb (hd : 1 ≤ d) (R c gamma kappa p sigma : ℝ)
    (hR : 0 < R) (hc : 0 < c) (hc1 : c < 1/4) (hg : 0 < gamma) (hg1 : gamma < 1/2)
    (hk : assumption_rkhs_setup H kappa) (hpin : ∀ n : ℕ, 1 ≤ n → assumption_pin_4 (H := H) R c gamma kappa p sigma n) :
    (assumption_localized_packet_setting p → assumption_localized_packet (cubeMeasure d) H p →
      ∃ a eps0 : ℝ, 0 < a ∧ 0 < eps0 ∧ ∀ n : ℕ, 1 ≤ n → ∀ eg em : ℝ,
        0 < eg → eg ≤ eps0 → 0 < em → em ≤ eps0 →
        ENNReal.ofReal (a*min eg (min em (R^(p/(1+p))*(eg*em)^(1/(1+p))))) ≤
          local_minimax_risk n gamma 2 c eg em (constantPair (Cube d)) (ballProjection H kappa R hk hR)) ∧
    (assumption_lr_minimax_gaussian_case d sigma (H := H) →
      ∃ a eps0 : ℝ, 0 < a ∧ 0 < eps0 ∧ ∀ n : ℕ, 1 ≤ n → ∀ eg em : ℝ,
        0 < eg → eg ≤ eps0 → 0 < em → em ≤ eps0 →
        ENNReal.ofReal (a*min eg (min em (eg*em*gauss_scale (R/(eg*em))^(d : ℝ)))) ≤
          local_minimax_risk n gamma 2 c eg em (constantPair (Cube d)) (ballProjection H kappa R hk hR)) := by
  constructor
  · intro hp hpacket
    obtain ⟨a, eps0, ha, heps, hlower⟩ :=
      lr_rkhs_lower hd 2 le_rfl R c gamma kappa p sigma
        hR hc hc1 hg hg1 hk (polynomialScales 2 R p)
        (Or.inl ⟨hp, hpacket, rfl⟩)
    refine ⟨a, eps0, ha, heps, ?_⟩
    intro n hn eg em heg heg0 hem hem0
    have h := hlower n hn eg em heg heg0 hem hem0
    norm_num [polynomialScales, polynomialNuisance, lr_scales, truncatedExponent,
      ne_of_gt heg, ne_of_gt hem, min_assoc] at h
    simpa only [one_div] using h
  · intro hgauss
    obtain ⟨a, eps0, ha, heps, hlower⟩ :=
      lr_rkhs_lower hd 2 le_rfl R c gamma kappa p sigma
        hR hc hc1 hg hg1 hk (gaussianScales 2 R d)
        (Or.inr ⟨hgauss, rfl⟩)
    refine ⟨a, eps0, ha, heps, ?_⟩
    intro n hn eg em heg heg0 hem hem0
    have h := hlower n hn eg em heg heg0 hem hem0
    norm_num [gaussianScales, gaussianNuisance, lr_scales, truncatedExponent,
      ne_of_gt heg, ne_of_gt hem, min_assoc] at h
    simpa only [Real.rpow_natCast] using h

end
end Papers.CateLrNov22.Prior
