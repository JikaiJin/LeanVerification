module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.BinaryModel
public import Papers.CateLrNov22.Helpers.Kernel
public import Papers.CateLrNov22.Helpers.Rates
public import Papers.CateLrNov22.Prior.Helpers.Experiments
public import Papers.CateLrNov22.Prior.Helpers.Kernel
public import Papers.CateLrNov22.Prior.Helpers.KernelCases
public import Papers.CateLrNov22.Prior.Helpers.RKHSLearners
public import Papers.CateLrNov22.Prior.T1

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

-- PRIOR: Papers.CateLrNov22.Prior.lr_minimax
-- @node: thm:lr-minimax
/-- For [a population norm exponent](hyp:r) and [a reference family containing the constant propensity–regression pair](hyp:C), suppose [the covariate dimension is positive](hyp:hd), [the exponent is at least two](hyp:hr), [the RKHS radius is positive](hyp:hR), [the overlap margin is positive](hyp:hc) [and below one quarter](hyp:hc1), [the failure probability is positive](hyp:hg) [and below one half](hyp:hg1), [the comparison factor is positive](hyp:hc0), [the RKHS is separable with a continuous nonzero kernel](hyp:hk), and [the reference family satisfies the overlap and boundedness conditions](hyp:hfamily) [and consists of measurable propensity–regression pairs](hyp:hmeas). Then [for every pair of sampling and nuisance scales satisfying the polynomial or Gaussian rate assumptions for the given Mercer system, the global minimax risk is comparable to the smaller of the regression error radius and the sum of those scales, uniformly over sufficiently small nonnegative nuisance radii and sufficiently large sample sizes; the switching procedure attains the upper bound, as does the doubly robust procedure alone when the regression radius exceeds the comparison factor times the sampling scale](goal). -/
theorem Results.lrMinimax (hd : 1 ≤ d) (r : ℝ≥0∞) (hr : 2 ≤ r) (R c gamma c0 : ℝ)
    (hR : 0 < R) (hc : 0 < c) (hc1 : c < 1/4) (hg : 0 < gamma) (hg1 : gamma < 1/2) (hc0 : 0 < c0)
    (hk : Assumptions.rkhsSetup H)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer (cubeMeasure d) data})
     (p cLambda CLambda CInfinity sigma : ℝ)
    (C : {C : Set (Candidate (Cube d)) // constantPair (Cube d) ∈ C})
    (hfamily : referenceFamily c C) (hmeas : ∀ ref ∈ C.1, measurablePair ref) :
    let data := mercer_system (cubeMeasure d) eigen
    ∀ sc : Scales, Assumptions.pin2 data r R p cLambda CLambda CInfinity sigma sc →
      rkhsMinimaxConclusion r R c gamma c0 (kernelBound H) (priorKernelSetup H hk) hR hc hc1 C.1 sc := by
  dsimp only
  intro sc hcase
  obtain ⟨sc', hsc, hprior⟩ := pin2_priorScales (mercer_system (cubeMeasure d) eigen)
    r R p cLambda CLambda CInfinity sigma sc hcase
  have hbound := Prior.lr_minimax hd r hr R c gamma c0 (kernelBound H) hR hc hc1 hg hg1 hc0
    (priorKernelSetup H hk) eigen p cLambda CLambda CInfinity sigma C ⟨hfamily.margins⟩
    hmeas sc' hprior
  obtain ⟨a, b, eps0, ha, hb, heps, n0, hbound⟩ := hbound
  refine ⟨a, b, eps0, ha, hb, heps, n0, ?_⟩
  intro n hn hn1 eg em heg hegE hem hemE
  have h := hbound n hn hn1 eg em heg hegE hem hemE
  dsimp only at h ⊢
  rw [← hsc.1 n hn1, ← hsc.2 eg em heg hem] at h
  exact h

end
end Papers.CateLrNov22
