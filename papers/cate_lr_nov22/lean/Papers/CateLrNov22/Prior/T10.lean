module
public import Papers.CateLrNov22.Prior.T6

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

/-- For [positive overlap](hyp:hc) [below one quarter](hyp:hc1) and
[positive confidence error](hyp:hg) [below one half](hyp:hg1), [there are positive
comparison constants and a radius threshold such that, in positive covariate
dimension with measurable features, positive definite covariance, whitened
isotropy, directional subgaussian bounds and their exponential-integral formula,
and a measurable reference family with overlap c containing the constant pair,
the global BLP risk at population exponent two is comparable to the
smaller of the regression radius and the sum of the square root of feature
dimension over sample size and the BLP product functional at half radii and caps
c/4 and c/8, for small nonnegative nuisance radii and positive sample sizes above
a constant times feature dimension](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
theorem blp_lb_combined (c gamma K2 : ℝ) (hc : 0 < c) (hc1 : c < 1/4) (hg : 0 < gamma) (hg1 : gamma < 1/2) :
    ∃ a b eps0 Cgamma : ℝ, 0 < a ∧ 0 < b ∧ 0 < eps0 ∧ 0 < Cgamma ∧
    ∀ (d k : ℕ) (eta : Cube d → Euclid k)
      (C : {C : Set (Candidate (Cube d)) // constantPair (Cube d) ∈ C}),
      assumption_pin_5 eta 2 c gamma K2 C →
    ∀ n : ℕ, 1 ≤ n → Cgamma*k ≤ n → ∀ eg em : ℝ,
      0 ≤ eg → eg ≤ eps0 → 0 ≤ em → em ≤ eps0 →
      let scale := min (ENNReal.ofReal eg) (ENNReal.ofReal (Real.sqrt (k/(n : ℝ)))+
        blp_product (cubeMeasure d) eta 2 (em/2) (eg/2) (c/4) (c/8))
      ENNReal.ofReal a*scale ≤ blp_global_risk eta C.1 n gamma 2 c eg em ∧
      blp_global_risk eta C.1 n gamma 2 c eg em ≤ ENNReal.ofReal b*scale := by
  obtain ⟨a, b, eps0, Cgamma, ha, hb, heps, hC, hbound⟩ :=
    lr_blp_minimax 2 le_rfl c gamma K2 1 hc hc1 hg hg1
  refine ⟨a, b, eps0, Cgamma, ha, hb, heps, hC, ?_⟩
  intro d k eta C hscope n hn hnlarge eg em heg hegE hem hemE
  rcases hscope with ⟨_, hd, _, _, _, _, heta, hcov, hiso, htail, hpin, hfamily, hmeas⟩
  have hinfty : assumption_lr_blp_minimax_infty (cubeMeasure d) eta 2 1 := by
    refine ⟨zero_lt_one, ?_⟩
    intro htop
    norm_num at htop
  have h := hbound d k hd eta heta hcov hiso htail hinfty hpin C hfamily hmeas
    n hn hnlarge eg em heg hegE hem hemE
  exact ⟨h.1, h.2.1⟩

end
end Papers.CateLrNov22.Prior
