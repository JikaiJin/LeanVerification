module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Kernel
public import Papers.CateLrNov22.Helpers.Testing
public import Papers.CateLrNov22.Prior.Helpers.TestingDefinitions
public import Papers.CateLrNov22.Prior.Helpers.ConfidenceTwoPoint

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

-- PRIOR: Papers.CateLrNov22.Prior.confidence_two_point
-- @node: lem:confidence-two-point
/-- For [a population norm exponent](hyp:r), assume [at least one covariate](hyp:hd), [a positive RKHS ball
radius](hyp:hR), [a positive overlap margin](hyp:hc) [below one
quarter](hyp:hc1), and [a separable RKHS with continuous reproducing kernel
that is nonzero somewhere](hyp:hk). For [an RKHS direction](hyp:h0) with
[unit population L² norm and finite essential supremum, at an Lr exponent
at least two](hyp:hdir), [at least one observation](hyp:hn), [a positive tail
probability](hyp:hg) [at most one sixteenth](hyp:hg1), [nonnegative propensity
and regression error radii](hyp:hem,heg), and [a regression radius no larger
than both half the overlap margin and the ball radius times the direction's
essential supremum divided by its Hilbert norm](hyp:hcap), [the local minimax
quantile risk after projection onto the RKHS ball around the constant reference
is at least half the smaller of the regression radius divided by the
direction's essential supremum and the square root of the logarithm of the
reciprocal tail probability divided by eight times the sample size](goal). -/
lemma Results.confidenceTwoPoint (hd : 1 ≤ d) (r : ℝ≥0∞) (R c : ℝ)
    (hR : 0 < R) (hc : 0 < c) (hc1 : c < 1/4) (hk : Assumptions.rkhsSetup H)
    (h0 : H) (hdir : Assumptions.confidenceDirection (cubeMeasure d) r h0) -- @realizes h_0(the same bounded unit-population-L2 direction in H)
    (n : ℕ) (hn : 1 ≤ n) (gamma eg em : ℝ) (hg : 0 < gamma) (hg1 : gamma ≤ 1/16)
    (hem : 0 ≤ em) (heg : 0 ≤ eg)
    (hcap : eg ≤ min (c/2) (R*kernelNorm (cubeMeasure d) ⊤ h0/‖h0‖)) :
    ENNReal.ofReal (1/2*min (eg/kernelNorm (cubeMeasure d) ⊤ h0)
      (Real.sqrt (Real.log (1/gamma)/(8*n)))) ≤
    localMinimaxRisk n gamma r c eg em (constantPair (Cube d)) (ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR) := by
  exact Prior.confidence_two_point hd r R c (kernelBound H) hR hc hc1
    (priorKernelSetup H hk) h0 hdir n hn gamma eg em hg hg1 hem heg hcap

end
end Papers.CateLrNov22
