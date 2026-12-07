module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Kernel
public import Papers.CateLrNov22.Helpers.Rates
public import Papers.CateLrNov22.Helpers.Testing
public import Papers.CateLrNov22.Prior.T12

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

-- PRIOR: Papers.CateLrNov22.Prior.l4_weakest
-- @node: thm:l4-weakest
/-- For [a population norm exponent](hyp:r), suppose [the covariate dimension is positive](hyp:hd), [the RKHS radius is positive](hyp:hR), [the overlap margin is positive](hyp:hc) [and below one quarter](hyp:hc1), [the failure probability is positive](hyp:hg) [and below one half](hyp:hg1), [the RKHS is separable with a continuous nonzero kernel](hyp:hk), [valid localized polynomial packets or the Gaussian kernel condition hold](hyp:hpin), [the exponent is at least one](hyp:hr) [and less than four](hyp:hr4), and [the sample size is positive](hyp:hn). Then [as a common positive nuisance radius tends to zero with sample size fixed, the constant-reference local minimax risk divided by the squared radius tends to infinity](goal). -/
theorem Results.l4Weakest {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ] (hd : 1 ≤ d) (R c gamma p sigma : ℝ)
    (hR : 0 < R) (hc : 0 < c) (hc1 : c < 1/4) (hg : 0 < gamma) (hg1 : gamma < 1/2)
    (hk : Assumptions.rkhsSetup H) (hpin : Assumptions.pin6 (H := H) p sigma)
    (r : ℝ≥0∞) (hr : 1 ≤ r) (hr4 : r < 4) (n : ℕ) (hn : 1 ≤ n) :
    Filter.Tendsto (fun eps : ℝ => ENNReal.ofReal (eps^(-2 : ℤ)) * -- @realizes \varepsilon(common positive nuisance radius tending to zero with sample size fixed)
      localMinimaxRisk n gamma r c eps eps (Prior.constantPair (Cube d))
        (Prior.ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ⊤) := by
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
  have hr2 : (2 : ℝ≥0∞) ≤ (if r < 2 then 2 else r) := by
    split_ifs with h
    · exact le_rfl
    · exact le_of_not_gt h
  exact (Prior.l4_weakest hd R (kernelBound H) c gamma hR (priorKernelSetup H hk)
    (paddedMercer H hk) hc hc1 hg hg1 p sigma 0 0).1 r hr hr4 n hn
    ⟨hd, hr2, hR, hc, hc1, hg, hg1, hn, priorKernelSetup H hk, hcase⟩

end
end Papers.CateLrNov22
