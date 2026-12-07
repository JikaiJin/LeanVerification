module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.BinaryModel
public import Papers.CateLrNov22.Helpers.Kernel
public import Papers.CateLrNov22.Helpers.Rates
public import Papers.CateLrNov22.Helpers.Testing
public import Papers.CateLrNov22.Prior.Helpers.Experiments
public import Papers.CateLrNov22.Prior.Helpers.Kernel
public import Papers.CateLrNov22.Prior.Helpers.KernelCases
public import Papers.CateLrNov22.Prior.T11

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

-- PRIOR: Papers.CateLrNov22.Prior.l4_rates
-- @node: thm:l4-rates
/-- For [a population norm exponent](hyp:r) and [a reference family containing the constant propensity–regression pair](hyp:C), suppose [the covariate dimension is positive](hyp:hd), [the RKHS radius is positive](hyp:hR), [the overlap margin is positive](hyp:hc) [and below one quarter](hyp:hc1), [the failure probability is positive](hyp:hg) [and below one half](hyp:hg1), [the RKHS is separable with a continuous nonzero kernel](hyp:hk), [the exponent is at least four and the Mercer system, sampling scale, and reference family satisfy the polynomial tiled-packet or Gaussian rate assumptions](hyp:hcase), and [the reference family satisfies the overlap and boundedness conditions](hyp:hfamily) [and consists of measurable propensity–regression pairs](hyp:hmeas). Then [for sufficiently large positive sample sizes and sufficiently small nonnegative nuisance radii, the global minimax risk is bounded above and below by positive constants times the smaller of the regression radius and the sum of the sampling scale and the product of the nuisance radii](goal). -/
theorem Results.l4Rates (hd : 1 ≤ d) (r : ℝ≥0∞) (R c gamma : ℝ)
    (hR : 0 < R) (hc : 0 < c) (hc1 : c < 1/4) (hg : 0 < gamma) (hg1 : gamma < 1/2)
    (hk : Assumptions.rkhsSetup H)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer (cubeMeasure d) data})
    (p cLambda CLambda CInfinity sigma : ℝ) (sc : Scales)
    (C : {C : Set (Candidate (Cube d)) // constantPair (Cube d) ∈ C})
    (hcase : Assumptions.pin5 (mercer_system (cubeMeasure d) eigen) r R p cLambda CLambda CInfinity sigma sc c C)
    (hfamily : referenceFamily c C) (hmeas : ∀ ref ∈ C.1, measurablePair ref) :
    ∃ a b eps0 : ℝ, 0 < a ∧ 0 < b ∧ 0 < eps0 ∧ ∃ n0 : ℕ,
    ∀ n : ℕ, n0 ≤ n → 1 ≤ n → ∀ eg em : ℝ, 0 ≤ eg → eg ≤ eps0 → 0 ≤ em → em ≤ eps0 →
      let risk := saGlobalRisk n gamma r c eg em C.1 (ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR)
      ENNReal.ofReal (a*min eg (sc.1 n+eg*em)) ≤ risk ∧ risk ≤ ENNReal.ofReal (b*min eg (sc.1 n+eg*em)) := by
  obtain ⟨sc', hsc, hprior⟩ := pin5_priorScales (mercer_system (cubeMeasure d) eigen)
    r R p cLambda CLambda CInfinity sigma sc c C hcase
  have hbound := Prior.l4_rates hd r R c gamma (kernelBound H) hR hc hc1 hg hg1
    (priorKernelSetup H hk) eigen p cLambda CLambda CInfinity sigma sc' hprior C
    ⟨hfamily.margins⟩ hmeas
  obtain ⟨a, b, eps0, ha, hb, heps, n0, hbound⟩ := hbound
  refine ⟨a, b, eps0, ha, hb, heps, n0, ?_⟩
  intro n hn hn1 eg em heg hegE hem hemE
  have h := hbound n hn hn1 eg em heg hegE hem hemE
  dsimp only at h ⊢
  rw [← hsc.1 n hn1] at h
  unfold saGlobalRisk
  exact h

end
end Papers.CateLrNov22
