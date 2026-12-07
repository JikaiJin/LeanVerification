module

public import Papers.GeneralFunctional.Helpers.Readings
public import Papers.GeneralFunctional.TestingComponents
public import Toolkit.Foundations.Statistics.Estimation.TwoFuzzyHypotheses

/-!
# Fuzzy testing bound

Source: Alexandre B. Tsybakov (2008), Introduction to Nonparametric Estimation,
Theorem 2.15; handle `cite:tsybakov2008introduction`.
Manuscript: `sections/appendix/sec_fuzzy.tex:434–454`.
The full-sample experiment is used in the threshold-test reduction. This is a
paper-owned proof obligation, not a cited logical gate.
-/

public section

open MeasureTheory ProbabilityTheory

namespace Papers.GeneralFunctional

-- @node: thm:fuzzy-thm
/-- If [the prior assigns probability one to alternatives whose target is separated from the baseline by at least twice the error threshold](hyp:hseparation), and [the squared Hellinger distance between the baseline sample law and the prior mixture is at most delta, with delta below two](hyp:hhellinger), then [the minimax probability of estimation error at least the threshold is bounded below by the Hellinger testing expression](goal). The experiment uses [measurable candidate probabilities of sample events](hyp:hreading20) and [the absolute-error tail under each candidate sample law](hyp:_hreading26). -/
lemma FuzzyThm {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (P : Θ → ProbabilityMeasure X) (π : ProbabilityMeasure Θ)
    (T : Measure X → ℝ) (θ₀ : Θ) (n : ℕ) (c s δ : ℝ)
    (hseparation : Assumptions.FuzzySeparation P π T θ₀ c s)
    (hhellinger : Assumptions.FuzzyHellinger P π θ₀ n δ)
    (hreading20 : Assumptions.Pin20 P n)
    (_hreading26 : Assumptions.Pin26 P T n) :
    (1 - Real.sqrt (δ * (1 - δ / 4))) / 2 ≤
      testingMinimaxErrorProbability P T n s := by
  exact TestingComponents.fuzzy_iid_minimax_error_ge
    P π T θ₀ n c s δ hseparation hhellinger hreading20

end Papers.GeneralFunctional
