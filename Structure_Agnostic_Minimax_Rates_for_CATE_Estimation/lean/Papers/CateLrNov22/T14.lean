module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.BinaryModel
public import Papers.CateLrNov22.Helpers.Kernel
public import Papers.CateLrNov22.Helpers.Rates
public import Papers.CateLrNov22.Helpers.Testing
public import Papers.CateLrNov22.Prior.Helpers.Experiments
public import Papers.CateLrNov22.Prior.Helpers.Kernel
public import Papers.CateLrNov22.Prior.Helpers.KernelCases
public import Papers.CateLrNov22.Prior.T9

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

-- PRIOR: Papers.CateLrNov22.Prior.matching_rates_rkhs
-- @node: thm:matching-rates-rkhs
/-- For [a reference family containing the constant propensity–regression pair](hyp:C), suppose [the covariate dimension is positive](hyp:hd), [the RKHS radius is positive](hyp:hR), [the overlap margin is positive](hyp:hc) [and below one quarter](hyp:hc1), [the failure probability is positive](hyp:hg) [and below one half](hyp:hg1), [the RKHS is separable with a continuous nonzero kernel](hyp:hk), [the Mercer system, scales, and reference family satisfy the polynomial or Gaussian rate assumptions at exponent two](hyp:hcase), and [the reference family satisfies the overlap and boundedness conditions](hyp:hfamily) [and consists of measurable propensity–regression pairs](hyp:hmeas). Then [positive comparison constants and thresholds exist such that, at all sufficiently large positive sample sizes and sufficiently small nonnegative nuisance radii, the global minimax risk is bounded above and below by those constants times the smaller of the regression radius and the sum of the sampling and nuisance scales](goal). -/
theorem Results.matchingRatesRkhs (hd : 1 ≤ d) (R c gamma : ℝ)
    (hR : 0 < R) (hc : 0 < c) (hc1 : c < 1/4) (hg : 0 < gamma) (hg1 : gamma < 1/2)
    (hk : Assumptions.rkhsSetup H)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer (cubeMeasure d) data})
    (p cLambda CLambda CInfinity sigma : ℝ) (sc : Scales)
    (C : {C : Set (Candidate (Cube d)) // constantPair (Cube d) ∈ C})
    (hcase : Assumptions.pin4 (mercer_system (cubeMeasure d) eigen) R p cLambda CLambda CInfinity sigma sc c C)
    (hfamily : referenceFamily c C) (hmeas : ∀ ref ∈ C.1, measurablePair ref) :
    ∃ a b eps0 : ℝ, 0 < a ∧ 0 < b ∧ 0 < eps0 ∧ ∃ n0 : ℕ,
    ∀ n : ℕ, n0 ≤ n → 1 ≤ n → ∀ eg em : ℝ, 0 ≤ eg → eg ≤ eps0 → 0 ≤ em → em ≤ eps0 →
      let risk := saGlobalRisk n gamma 2 c eg em C.1 (ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR)
      ENNReal.ofReal (a*min eg (sc.1 n+sc.2 eg em)) ≤ risk ∧ risk ≤ ENNReal.ofReal (b*min eg (sc.1 n+sc.2 eg em)) := by
  obtain ⟨sc', hsc, hprior⟩ := pin2_priorScales (mercer_system (cubeMeasure d) eigen)
    2 R p cLambda CLambda CInfinity sigma sc hcase.2
  have hbound := Prior.matching_rates_rkhs hd R c gamma (kernelBound H) hR hc hc1 hg hg1
    (priorKernelSetup H hk) eigen p cLambda CLambda CInfinity sigma sc' hprior C
    ⟨hfamily.margins⟩ hmeas
  obtain ⟨a, b, eps0, ha, hb, heps, n0, hbound⟩ := hbound
  refine ⟨a, b, eps0, ha, hb, heps, n0, ?_⟩
  intro n hn hn1 eg em heg hegE hem hemE
  have h := hbound n hn hn1 eg em heg hegE hem hemE
  dsimp only at h ⊢
  rw [← hsc.1 n hn1, ← hsc.2 eg em heg hem] at h
  unfold saGlobalRisk
  exact h

end
end Papers.CateLrNov22
