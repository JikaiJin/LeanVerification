module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Kernel
public import Papers.CateLrNov22.Helpers.Localization
public import Papers.CateLrNov22.Helpers.Testing
public import Papers.CateLrNov22.Prior.Helpers.Experiments
public import Papers.CateLrNov22.Prior.Helpers.GaussianFeatures
public import Papers.CateLrNov22.Prior.Helpers.Kernel
public import Papers.CateLrNov22.Prior.Helpers.KernelCases
public import Papers.CateLrNov22.Prior.T3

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

-- PRIOR: Papers.CateLrNov22.Prior.lr_rkhs_lower
-- @node: thm:lr-rkhs-lower
/-- For [a population norm exponent](hyp:r), suppose [the covariate dimension is positive](hyp:hd), [the exponent is at least two](hyp:hr), [the RKHS radius is positive](hyp:hR), [the overlap margin is positive](hyp:hc) [and below one quarter](hyp:hc1), [the failure probability is positive](hyp:hg) [and below one half](hyp:hg1), and [the RKHS is separable with a continuous nonzero kernel](hyp:hk). Then [for either the localized-packet polynomial scales or the Gaussian scales with their corresponding kernel assumptions, positive constants exist such that the local minimax risk around the constant propensity–regression pair is at least a constant times the nuisance scale, at every positive sample size and every pair of sufficiently small positive nuisance radii](goal). -/
theorem Results.lrRkhsLower (hd : 1 ≤ d) (r : ℝ≥0∞) (hr : 2 ≤ r) (R c gamma p sigma : ℝ)
    (hR : 0 < R) (hc : 0 < c) (hc1 : c < 1/4) (hg : 0 < gamma) (hg1 : gamma < 1/2)
    (hk : Assumptions.rkhsSetup H) :
    ∀ sc : Scales,
      ((Assumptions.localizedPacketIndex p ∧ Assumptions.localizedPacket (H := H) (cubeMeasure d) p ∧
        sc = polynomialScales r R p) ∨
      (assumption_lr_minimax_gaussian_case d sigma (H := H) ∧ sc = gaussianScales r R d)) →
    ∃ cr eps0 : ℝ, 0 < cr ∧ 0 < eps0 ∧ ∀ n : ℕ, 1 ≤ n → -- @realizes c_r(positive nuisance lower-bound constant chosen before every sample size and both radii) ; @realizes \varepsilon_0(positive common nuisance-radius threshold chosen before sample size)
    ∀ eg em : ℝ, 0 < eg → eg ≤ eps0 → 0 < em → em ≤ eps0 →
      ENNReal.ofReal (cr*sc.2 eg em) ≤ localMinimaxRisk n gamma r c eg em
        (constantPair (Cube d)) (ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR) := by
  intro sc hcase
  have hprior :
      (Prior.assumption_localized_packet_setting p ∧
        Prior.assumption_localized_packet (cubeMeasure d) H p ∧
        sc = polynomialScales r R p) ∨
      (assumption_lr_minimax_gaussian_case d sigma (H := H) ∧
        sc = gaussianScales r R d) := by
    rcases hcase with ⟨hp, hpacket, hsc⟩ | hgauss
    · obtain ⟨tau0, ch, Ch, htau0, hch, hchCh, hpacket⟩ := hpacket
      have hCh : 0 < Ch := hch.trans_le hchCh
      exact Or.inl ⟨hp,
        ⟨tau0, ch, Ch, ch, Ch, Ch, htau0, hch, hCh, hch, hCh, hCh, hpacket⟩,
        hsc⟩
    · exact Or.inr hgauss
  exact Prior.lr_rkhs_lower hd r hr R c gamma (kernelBound H) p sigma
    hR hc hc1 hg hg1 (priorKernelSetup H hk) sc hprior

end
end Papers.CateLrNov22
