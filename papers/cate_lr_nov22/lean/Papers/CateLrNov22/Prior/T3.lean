module
public import Papers.CateLrNov22.Prior.Helpers.FixedDirectionLower
public import Papers.CateLrNov22.Prior.Helpers.PolynomialLower
public import Papers.CateLrNov22.Prior.Helpers.GaussianLower
public import Papers.CateLrNov22.Prior.Helpers.RKHSLearners
public import Papers.CateLrNov22.Prior.T21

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

/-- In [positive dimension](hyp:hd), for [a population norm exponent](hyp:r)
[at least two](hyp:hr), assume [a positive RKHS radius](hyp:hR),
[positive overlap](hyp:hc) [below one quarter](hyp:hc1),
[positive confidence error](hyp:hg) [below one half](hyp:hg1), and
[the separable continuous-kernel RKHS setup with bounded kernel diagonal](hyp:hk).
Then [under either polynomial localized-packet assumptions with the polynomial
scales or Gaussian assumptions with the Gaussian scales, there are positive
constants such that the local minimax risk around the constant reference pair is
at least a constant times the nuisance scale for every positive sample size and
sufficiently small positive nuisance radii](goal). -/
theorem lr_rkhs_lower (hd : 1 ≤ d) (r : ℝ≥0∞) (hr : 2 ≤ r) (R c gamma kappa p sigma : ℝ)
    (hR : 0 < R) (hc : 0 < c) (hc1 : c < 1/4) (hg : 0 < gamma) (hg1 : gamma < 1/2)
    (hk : assumption_rkhs_setup H kappa) :
    ∀ sc : Scales,
      ((assumption_localized_packet_setting p ∧ assumption_localized_packet (cubeMeasure d) H p ∧
        sc = polynomialScales r R p) ∨
      (assumption_lr_minimax_gaussian_case d sigma (H := H) ∧ sc = gaussianScales r R d)) →
    ∃ cr eps0 : ℝ, 0 < cr ∧ 0 < eps0 ∧ ∀ n : ℕ, 1 ≤ n →
    ∀ eg em : ℝ, 0 < eg → eg ≤ eps0 → 0 < em → em ≤ eps0 →
      ENNReal.ofReal (cr*sc.2 eg em) ≤ local_minimax_risk n gamma r c eg em
        (constantPair (Cube d)) (ballProjection H kappa R hk hR) := by
  intro sc hcase
  by_cases hr4 : 4 ≤ r
  · exact lr_rkhs_lower_four_le hd r hr4 R c gamma kappa p sigma
      hR hc hc1 hg hg1 hk sc hcase
  · rcases hcase with hpoly | hgau
    · rcases hpoly with ⟨hp, hpacket, rfl⟩
      exact lr_rkhs_lower_polynomial_two_four hd r hr (le_of_lt (lt_of_not_ge hr4))
        R c gamma kappa p hR hc hc1 hg hg1 hk hp hpacket
    · rcases hgau with ⟨hgauss, rfl⟩
      exact lr_rkhs_lower_gaussian_two_four hd r hr (le_of_lt (lt_of_not_ge hr4))
        R c gamma kappa sigma hR hc hc1 hg hg1 hk hgauss

end
end Papers.CateLrNov22.Prior
