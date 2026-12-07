module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Kernel
public import Papers.CateLrNov22.Helpers.Localization
public import Papers.CateLrNov22.Helpers.Rates
public import Papers.CateLrNov22.Helpers.Testing
public import Papers.CateLrNov22.Prior.Helpers.Experiments
public import Papers.CateLrNov22.Prior.Helpers.GaussianFeatures
public import Papers.CateLrNov22.Prior.Helpers.Kernel
public import Papers.CateLrNov22.Prior.Helpers.Rates
public import Papers.CateLrNov22.Prior.T8

/-! Current paper statements over the preserved Prior development. -/

public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open StatLean.NonparametricStatistics
open scoped ENNReal BigOperators Topology
noncomputable section

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

-- PRIOR: Papers.CateLrNov22.Prior.l2_nuisance_lb
-- @node: thm:l2-nuisance-lb
/-- Suppose [the covariate dimension is positive](hyp:hd), [the RKHS radius is positive](hyp:hR), [the overlap margin is positive](hyp:hc) [and below one quarter](hyp:hc1), [the failure probability is positive](hyp:hg) [and below one half](hyp:hg1), [the RKHS is separable with a continuous nonzero kernel](hyp:hk), and [either valid polynomial localized packets or the Gaussian kernel condition is available](hyp:hpin). Then [at exponent two, positive constants give a constant-reference local minimax lower bound at every positive sample size and all sufficiently small positive nuisance radii: in the localized-packet case it is a constant times the minimum of the two radii and the product of $R^{p/(1+p)}$ and $(e_g e_m)^{1/(1+p)}$; in the Gaussian case it is a constant times the minimum of the two radii and their product multiplied by the d-th power of the Gaussian scale evaluated at $R/(e_g e_m)$](goal). -/
theorem Results.l2NuisanceLb (hd : 1 ≤ d) (R c gamma p sigma : ℝ)
    (hR : 0 < R) (hc : 0 < c) (hc1 : c < 1/4) (hg : 0 < gamma) (hg1 : gamma < 1/2)
    (hk : Assumptions.rkhsSetup H)  (hpin : Assumptions.pin3 (H := H) p sigma) :
    (Assumptions.localizedPacketIndex p → Assumptions.localizedPacket (H := H) (cubeMeasure d) p →
      ∃ a eps0 : ℝ, 0 < a ∧ 0 < eps0 ∧ ∀ n : ℕ, 1 ≤ n → ∀ eg em : ℝ,
        0 < eg → eg ≤ eps0 → 0 < em → em ≤ eps0 →
        ENNReal.ofReal (a*min eg (min em (R^(p/(1+p))*(eg*em)^(1/(1+p))))) ≤
          localMinimaxRisk n gamma 2 c eg em (constantPair (Cube d)) (ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR)) ∧
    (assumption_lr_minimax_gaussian_case d sigma (H := H) →
      ∃ a eps0 : ℝ, 0 < a ∧ 0 < eps0 ∧ ∀ n : ℕ, 1 ≤ n → ∀ eg em : ℝ,
        0 < eg → eg ≤ eps0 → 0 < em → em ≤ eps0 →
        ENNReal.ofReal (a*min eg (min em (eg*em*gauss_scale (R/(eg*em))^(d : ℝ)))) ≤
          localMinimaxRisk n gamma 2 c eg em (constantPair (Cube d)) (ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR)) := by
  have hcase :
      (Prior.assumption_localized_packet_setting p ∧
        Prior.assumption_localized_packet (cubeMeasure d) H p) ∨
      Prior.assumption_lr_minimax_gaussian_case d sigma (H := H) := by
    rcases hpin with ⟨hp, hpacket⟩ | hgauss
    · obtain ⟨tau0, ch, Ch, htau0, hch, hchCh, hpacket⟩ := hpacket
      have hCh : 0 < Ch := hch.trans_le hchCh
      exact Or.inl ⟨hp,
        ⟨tau0, ch, Ch, ch, Ch, Ch, htau0, hch, hCh, hch, hCh, hCh, hpacket⟩⟩
    · exact Or.inr hgauss
  have hscope : ∀ n : ℕ, 1 ≤ n →
      Prior.assumption_pin_4 (H := H) R c gamma (kernelBound H) p sigma n := by
    intro n hn
    exact ⟨hd, le_rfl, hR, hc, hc1, hg, hg1, hn, priorKernelSetup H hk, hcase⟩
  obtain ⟨hpoly, hgauss⟩ := Prior.l2_nuisance_lb hd R c gamma (kernelBound H) p sigma
    hR hc hc1 hg hg1 (priorKernelSetup H hk) hscope
  refine ⟨?_, hgauss⟩
  intro hp hpacket
  obtain ⟨tau0, ch, Ch, htau0, hch, hchCh, hpacket⟩ := hpacket
  have hCh : 0 < Ch := hch.trans_le hchCh
  exact hpoly hp
    ⟨tau0, ch, Ch, ch, Ch, Ch, htau0, hch, hCh, hch, hCh, hCh, hpacket⟩

end
end Papers.CateLrNov22
