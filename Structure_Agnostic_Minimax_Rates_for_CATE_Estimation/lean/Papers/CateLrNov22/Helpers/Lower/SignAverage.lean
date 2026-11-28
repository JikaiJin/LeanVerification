module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.BinaryModel
public import Papers.CateLrNov22.Prior.Helpers.Experiments
public import Papers.CateLrNov22.Prior.T13

/-! Current paper statements over the preserved Prior development. -/

public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open scoped ENNReal BigOperators Topology
noncomputable section

-- PRIOR: Papers.CateLrNov22.Prior.lambda_avg_1
-- @node: lem:lambda-avg-1
/-- For [a population norm exponent](hyp:r), with [at least one covariate](hyp:hd), [a positive overlap margin](hyp:hc)
[below one quarter](hyp:hc1), [measurable nuisance perturbations satisfying
the lower-experiment Lr and essential supremum bounds](hyp:h), [at least
one partition cell](hyp:hN), [a measurable partition into cells of equal
uniform cube probability](hyp:hpartition), and [conditional binary masses
equal to the products of the treatment and conditional outcome Bernoulli
masses without probability clipping](hyp:hkernel), [averaging uniformly over
all cell-sign assignments gives conditional probability one quarter for each
treatment-outcome pair at every covariate point](goal). -/
lemma Results.lambdaAvg1 {d : ℕ} (hd : 1 ≤ d) (r : ℝ≥0∞) (c eg em : ℝ)
    (hc : 0 < c) (hc1 : c < 1/4) (u v : Cube d → ℝ)
    (h : Assumptions.lrLowerConstraints r c eg em u v) (N : ℕ) (hN : 1 ≤ N) (cellOf : Cube d → Fin N)
    (hpartition : equalMassPartition N cellOf)
    (hkernel : assumption_pin_11 c u v N hd hN cellOf hpartition) :
    ∀ (x : Cube d) (a y : Bool),
      (∑ lam : Fin N → Bool,
        binaryMeasure (cate_main_construction c u v N hd hN cellOf hpartition lam) x {(a,y)}) /
        (2 : ℝ≥0∞)^N = 1/4 := by
  exact Prior.lambda_avg_1 hd r c eg em hc hc1 u v h N hN cellOf hpartition hkernel

end
end Papers.CateLrNov22
