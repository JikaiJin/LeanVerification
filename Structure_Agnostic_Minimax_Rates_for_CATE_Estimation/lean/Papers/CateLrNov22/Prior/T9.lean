module
public import Papers.CateLrNov22.Prior.T1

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
one half](hyp:hg1), and [the RKHS is separable with a continuous kernel whose exact
supremum of square-root diagonal values is kappa](hyp:hk). Given [an ordered Mercer
eigensystem](hyp:eigen), assume [the polynomial minimax conditions with spectral
exponent p, spectral constants cLambda and CLambda, and sup-norm interpolation
constant CInfinity, or the Gaussian kernel condition with bandwidth sigma, hold
with the corresponding second-moment sampling and nuisance scales](hyp:hcase),
and take [a reference family containing the constant pair](hyp:C) whose [propensity
and both outcome regressions lie between 2c and 1 minus 2c almost everywhere for
every member](hyp:hfamily) and that [consists of measurable
pairs](hyp:hmeas); then [there are positive constants a, b, and eps0 and a sample
size threshold such that, at every positive sample size n above that threshold
and all error radii eg and em in $[0,\mathrm{eps0}]$, the global minimax quantile
risk for reference-aware procedures, L2 nuisance control, and projection onto
the radius-R RKHS ball lies between a and b times the minimum of eg and the sum
of the sampling scale at n and the nuisance scale at eg and em](goal). -/
theorem matching_rates_rkhs (hd : 1 ≤ d) (R c gamma kappa : ℝ)
    (hR : 0 < R) (hc : 0 < c) (hc1 : c < 1/4) (hg : 0 < gamma) (hg1 : gamma < 1/2)
    (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data}) (p cLambda CLambda CInfinity sigma : ℝ) (sc : Scales)
    (hcase : assumption_pin_8 (mercer_system (cubeMeasure d) eigen) R p cLambda CLambda CInfinity sigma sc)
    (C : {C : Set (Candidate (Cube d)) // constantPair (Cube d) ∈ C})
    (hfamily : reference_family c C) (hmeas : ∀ ref ∈ C.1, measurablePair ref) :
    ∃ a b eps0 : ℝ, 0 < a ∧ 0 < b ∧ 0 < eps0 ∧ ∃ n0 : ℕ,
    ∀ n : ℕ, n0 ≤ n → 1 ≤ n → ∀ eg em : ℝ, 0 ≤ eg → eg ≤ eps0 → 0 ≤ em → em ≤ eps0 →
      let risk := sa_global_risk n gamma 2 c eg em C.1 (ballProjection H kappa R hk hR)
      ENNReal.ofReal (a*min eg (sc.1 n+sc.2 eg em)) ≤ risk ∧ risk ≤ ENNReal.ofReal (b*min eg (sc.1 n+sc.2 eg em)) := by
  obtain ⟨a, b, eps0, ha, hb, heps, n0, hbound⟩ :=
    lr_minimax hd 2 le_rfl R c gamma 1 kappa hR hc hc1 hg hg1 zero_lt_one
      hk eigen p cLambda CLambda CInfinity sigma C hfamily hmeas sc hcase
  refine ⟨a, b, eps0, ha, hb, heps, n0, ?_⟩
  intro n hn hn1 eg em heg hegE hem hemE
  have h := hbound n hn hn1 eg em heg hegE hem hemE
  exact ⟨h.1, h.2.1⟩

end
end Papers.CateLrNov22.Prior
