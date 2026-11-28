module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Kernel
public import Papers.CateLrNov22.Helpers.Rates
public import Papers.CateLrNov22.Helpers.Testing
public import Papers.CateLrNov22.Prior.Helpers.Experiments
public import Papers.CateLrNov22.Prior.Helpers.Kernel
public import Papers.CateLrNov22.Prior.Helpers.KernelCases
public import Papers.CateLrNov22.Prior.T5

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

-- PRIOR: Papers.CateLrNov22.Prior.lr_rkhs_matching_lower
-- @node: thm:lr-rkhs-matching-lower
/-- For [a population norm exponent](hyp:r), suppose [the covariate dimension is positive](hyp:hd), [the exponent is at least two](hyp:hr), [the RKHS radius is positive](hyp:hR), [the overlap margin is positive](hyp:hc) [and below one quarter](hyp:hc1), [the upper confidence endpoint is positive](hyp:hg) [and below one half](hyp:hg1), [the RKHS is separable with a continuous nonzero kernel](hyp:hk), and [the Mercer system and scales satisfy the polynomial or Gaussian rate assumptions](hyp:hcase). Then [positive constants and a sample-size threshold exist such that, uniformly over positive failure probabilities up to that endpoint and sufficiently small nonnegative nuisance radii, the constant-reference local minimax risk is bounded below by a constant times the sum of the nuisance scale and the smaller of the regression radius and the sampling scale augmented by the square-root logarithmic confidence term; whenever the regression radius dominates that augmented sampling scale by a positive factor, a lower bound holds for their full sum with the additional multiplier equal to the smaller of one and that factor](goal). -/
theorem Results.lrRkhsMatchingLower (hd : 1 ≤ d) (r : ℝ≥0∞) (hr : 2 ≤ r) (R c gamma1 : ℝ) -- @realizes \gamma_1(fixed upper confidence endpoint below one half)
    (hR : 0 < R) (hc : 0 < c) (hc1 : c < 1/4) (hg : 0 < gamma1) (hg1 : gamma1 < 1/2) 
    (hk : Assumptions.rkhsSetup H)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer (cubeMeasure d) data})
    (p cLambda CLambda CInfinity sigma : ℝ) (sc : Scales)
    (hcase : Assumptions.pin2 (mercer_system (cubeMeasure d) eigen) r R p cLambda CLambda CInfinity sigma sc) :
    ∃ c1 eps0 : ℝ, 0 < c1 ∧ 0 < eps0 ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → 1 ≤ n →
    ∀ gamma : ℝ, 0 < gamma → gamma ≤ gamma1 → ∀ eg em : ℝ,
      0 ≤ eg → eg ≤ eps0 → 0 ≤ em → em ≤ eps0 →
      let risk := localMinimaxRisk n gamma r c eg em (constantPair (Cube d)) (ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR)
      let sampling := sc.1 n+Real.sqrt (Real.log (1/gamma)/n)
      ENNReal.ofReal (c1*(min eg sampling + sc.2 eg em)) ≤ risk ∧
      (∀ c0 : ℝ, 0 < c0 → c0*sampling ≤ eg → ENNReal.ofReal (c1*min 1 c0*(sampling+sc.2 eg em)) ≤ risk)  := by
  obtain ⟨sc', hsc, hprior⟩ := pin2_priorScales (mercer_system (cubeMeasure d) eigen)
    r R p cLambda CLambda CInfinity sigma sc hcase
  obtain ⟨c1, eps0, hcpos, heps, n0, hbound⟩ :=
    Prior.lr_rkhs_matching_lower hd r hr R c gamma1 1 (kernelBound H)
      hR hc hc1 hg hg1 (by norm_num) (priorKernelSetup H hk) eigen
      p cLambda CLambda CInfinity sigma sc' hprior
  refine ⟨c1, eps0, hcpos, heps, n0, ?_⟩
  intro n hn hn1 gamma hgamma hgamma1 eg em heg hegE hem hemE
  have hbase := (hbound n hn hn1 gamma hgamma hgamma1 eg em heg hegE hem hemE).1
  dsimp only at hbase ⊢
  rw [← hsc.1 n hn1, ← hsc.2 eg em heg hem] at hbase
  refine ⟨hbase, ?_⟩
  intro c0 hc0 hcap
  have hS : 0 ≤ sc.1 n := by
    rw [hsc.1 n hn1]
    exact (Prior.samplingScale_pos _ r R p cLambda CLambda CInfinity sigma hR sc'
      hprior n hn1).le
  have hN : 0 ≤ sc.2 eg em := by
    rw [hsc.2 eg em heg hem]
    rcases hprior with ⟨hp, hs⟩ | ⟨_, hs⟩
    · rw [hs.2 eg em heg hem]
      exact Prior.sourcePolynomialNuisance_nonneg r eg em hr heg hem R p hR
        hp.1.1 hp.1.2.1
    · rw [hs.2 eg em heg hem]
      exact Prior.sourceGaussianNuisance_nonneg r eg em hr heg hem R hR d
  have hs : 0 ≤ sc.1 n + Real.sqrt (Real.log (1/gamma)/n) :=
    add_nonneg hS (Real.sqrt_nonneg _)
  apply le_trans _ hbase
  apply ENNReal.ofReal_le_ofReal
  have hmin : min 1 c0 * (sc.1 n + Real.sqrt (Real.log (1/gamma)/n)) ≤
      min eg (sc.1 n + Real.sqrt (Real.log (1/gamma)/n)) := by
    apply le_min
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hs).trans hcap
    · simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) c0) hs
  have hN' : min 1 c0 * sc.2 eg em ≤ sc.2 eg em := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) c0) hN
  calc
    c1 * min 1 c0 * (sc.1 n + Real.sqrt (Real.log (1/gamma)/n) + sc.2 eg em) =
        c1 * (min 1 c0 * (sc.1 n + Real.sqrt (Real.log (1/gamma)/n)) +
          min 1 c0 * sc.2 eg em) := by ring
    _ ≤ c1 * (min eg (sc.1 n + Real.sqrt (Real.log (1/gamma)/n)) + sc.2 eg em) :=
      mul_le_mul_of_nonneg_left (add_le_add hmin hN') hcpos.le

end
end Papers.CateLrNov22
