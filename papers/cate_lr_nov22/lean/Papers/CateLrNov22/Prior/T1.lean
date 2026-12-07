module
public import Papers.CateLrNov22.Prior.T2
public import Papers.CateLrNov22.Prior.T3
public import Papers.CateLrNov22.Prior.T4
public import Papers.CateLrNov22.Prior.Helpers.MinimaxLower
public import Papers.CateLrNov22.Prior.Helpers.BinaryRealization
public import Papers.CateLrNov22.Prior.Helpers.RKHSLearners
public import Papers.CateLrNov22.Prior.Helpers.MinimaxUpperObservation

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
[positive confidence error](hyp:hg) [below one half](hyp:hg1),
[a positive threshold constant for using the doubly robust estimator](hyp:hc0), and
[the separable continuous-kernel RKHS setup with bounded kernel diagonal](hyp:hk).
For [a reference family containing the constant pair](hyp:C)
[whose propensities and outcome regressions lie between twice c and one minus twice c](hyp:hfamily)
[whose pairs are measurable](hyp:hmeas), [the polynomial or Gaussian minimax kernel
assumptions imply that the global minimax risk is comparable to the smaller of the
regression error radius and the sum of the sampling and nuisance scales, uniformly
for sufficiently large samples and small nonnegative radii; switching between the
reference and an admissible doubly robust estimator attains the upper bound, and
the doubly robust estimator alone does so when the regression radius exceeds the
prescribed multiple of the sampling scale](goal). -/
theorem lr_minimax (hd : 1 ≤ d) (r : ℝ≥0∞) (hr : 2 ≤ r) (R c gamma c0 kappa : ℝ)
    (hR : 0 < R) (hc : 0 < c) (hc1 : c < 1/4) (hg : 0 < gamma) (hg1 : gamma < 1/2) (hc0 : 0 < c0)
    (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data}) (p cLambda CLambda CInfinity sigma : ℝ)
    (C : {C : Set (Candidate (Cube d)) // constantPair (Cube d) ∈ C})
    (hfamily : reference_family c C) (hmeas : ∀ ref ∈ C.1, measurablePair ref) :
    let data := mercer_system (cubeMeasure d) eigen
    ∀ sc : Scales, assumption_pin_2 data r R p cLambda CLambda CInfinity sigma sc →
      rkhsMinimaxConclusion r R c gamma c0 kappa hk hR hc hc1 C.1 sc := by
  dsimp only
  intro sc hcase
  obtain ⟨a, epsA, ha, hepsA, nA, hLower⟩ := rkhs_global_minimax_lower hd r hr
    R c gamma kappa hR hc hc1 hg hg1 hk eigen p cLambda CLambda CInfinity sigma sc hcase C
  obtain ⟨b, epsB, hb, hepsB, nB, hUpper⟩ := rkhs_global_minimax_upper hd r hr
    R c gamma c0 kappa hR hc hc1 hg hg1 hc0 hk eigen p cLambda CLambda CInfinity sigma
    sc hcase C hfamily hmeas
  refine ⟨a, b, min epsA epsB, ha, hb, lt_min hepsA hepsB, max nA nB, ?_⟩
  intro n hn hn1 eg em heg hegE hem hemE
  have hlower := hLower n ((le_max_left nA nB).trans hn) hn1 eg em
    heg (hegE.trans (min_le_left _ _)) hem (hemE.trans (min_le_left _ _))
  have hupper := hUpper n ((le_max_right nA nB).trans hn) hn1 eg em
    heg (hegE.trans (min_le_right _ _)) hem (hemE.trans (min_le_right _ _))
  exact ⟨hlower, hupper.1, hupper.2⟩

end
end Papers.CateLrNov22.Prior
