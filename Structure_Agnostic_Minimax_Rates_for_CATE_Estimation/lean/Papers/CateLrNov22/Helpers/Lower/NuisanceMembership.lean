module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.BinaryModel
public import Papers.CateLrNov22.Prior.Helpers.Experiments
public import Papers.CateLrNov22.Prior.Helpers.PerturbationBounds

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

-- PRIOR: Papers.CateLrNov22.Prior.nuisance_radius_1
-- @node: lem:nuisance-radius-1
/-- For [a population norm exponent](hyp:r), with [at least one covariate](hyp:hd), [a positive overlap margin](hyp:hc)
[below one quarter](hyp:hc1), [nonnegative regression](hyp:heg) and
[propensity error radii](hyp:hem), [measurable perturbations satisfying the
Lr and essential supremum bounds for these radii](hyp:h), [at least one
partition cell](hyp:hN), and [a measurable partition into cells of equal
uniform cube probability](hyp:hpartition), [every assignment of cell signs
produces a candidate in the local nuisance class around the constant reference,
with regression and propensity Lr errors within their respective radii and
propensity and both outcome regressions between the overlap margin and one
minus that margin almost everywhere](goal). -/
lemma Results.nuisanceRadius1 {d : ℕ} (hd : 1 ≤ d) (r : ℝ≥0∞) (c eg em : ℝ)
    (hc : 0 < c) (hc1 : c < 1/4) (heg : 0 ≤ eg) (hem : 0 ≤ em)
    (u v : Cube d → ℝ) (h : Assumptions.lrLowerConstraints r c eg em u v)
    (N : ℕ) (hN : 1 ≤ N) (cellOf : Cube d → Fin N)
    (hpartition : equalMassPartition N cellOf) : ∀ lam : Fin N → Bool,
    ∃ z : local_set_2 r c eg em (constantPair (Cube d)),
      z.pair.1 = cate_main_construction c u v N hd hN cellOf hpartition lam := by
  exact Prior.nuisance_radius_1 hd r c eg em hc hc1 heg hem u v h N hN cellOf hpartition

end
end Papers.CateLrNov22
