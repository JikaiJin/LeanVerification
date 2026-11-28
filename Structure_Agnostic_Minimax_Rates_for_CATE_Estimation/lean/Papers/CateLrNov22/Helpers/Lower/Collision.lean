module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.BinaryModel
public import Papers.CateLrNov22.Prior.Helpers.Experiments
public import Papers.CateLrNov22.Prior.Helpers.TestingDefinitions
public import Papers.CateLrNov22.Prior.Helpers.ProductMixture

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

-- PRIOR: Papers.CateLrNov22.Prior.ate_case1_hellinger_bound
-- @node: lem:ate-case1-hellinger-bound
/-- For [a population norm exponent](hyp:r), with [at least one covariate](hyp:hd), [an overlap margin greater than
zero](hyp:hc) and [less than one quarter](hyp:hc1), [measurable nuisance
perturbations satisfying the Lr and essential supremum bounds for the given
error radii](hyp:h), [at least one partition cell](hyp:hN), and [a measurable
partition into cells of equal uniform cube probability](hyp:hpartition),
[the total variation distance between the n-observation constant-model law
and the uniform mixture of n-observation laws sharing one cell-sign vector
is at most n times n minus one divided by twice the number of cells](goal). -/
lemma Results.ateCase1HellingerBound {d : ℕ} (hd : 1 ≤ d) (r : ℝ≥0∞) (c eg em : ℝ)
    (hc : 0 < c) (hc1 : c < 1/4) (u v : Cube d → ℝ)
    (h : Assumptions.lrLowerConstraints r c eg em u v) (N : ℕ) (hN : 1 ≤ N) (cellOf : Cube d → Fin N)
    (hpartition : equalMassPartition N cellOf)
     (n : ℕ)
     :
    total_variation
      (sampleLaw (observationLaw (cubeMeasure d) (constantPair (Cube d))) n)
      (((2 : ℝ≥0∞)^N)⁻¹ • ∑ lam : Fin N → Bool, sampleLaw
        (observationLaw (cubeMeasure d) (cate_main_construction c u v N hd hN cellOf hpartition lam)) n) ≤
      (n : ℝ)*(n-1)/(2*N) := by
  classical
  have hu : Measurable u := h.2.1
  have hv : Measurable v := h.2.2.1
  have hz (lam : Fin N → Bool) : measurablePair
      (cate_main_construction c u v N hd hN cellOf hpartition lam) := by
    have hs : Measurable (Prior.partitionSign cellOf lam) :=
      (measurable_of_finite (fun j => sign (lam j))).comp hpartition.1
    constructor
    · dsimp [cate_main_construction, Prior.perturbationPair]
      fun_prop
    · intro a
      dsimp [cate_main_construction, Prior.perturbationPair]
      fun_prop
  have href : measurablePair (constantPair (Cube d)) := by
    constructor
    · fun_prop
    · intro a
      fun_prop
  let P := fun lam : Fin N → Bool => sampleLaw
    (observationLaw (cubeMeasure d)
      (cate_main_construction c u v N hd hN cellOf hpartition lam)) n
  let (lam : Fin N → Bool) := observationLaw_probability (cubeMeasure d)
    (cate_main_construction c u v N hd hN cellOf hpartition lam) (hz lam)
  let := observationLaw_probability (cubeMeasure d) (constantPair (Cube d)) href
  let (lam : Fin N → Bool) : IsProbabilityMeasure (P lam) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin n =>
      observationLaw (cubeMeasure d)
        (cate_main_construction c u v N hd hN cellOf hpartition lam)))
  have hmix : IsProbabilityMeasure ((SharedSignCollision.signPrior N).bind P) :=
    isProbabilityMeasure_bind (measurable_of_finite P).aemeasurable
      (Filter.Eventually.of_forall fun _ => inferInstance)
  have hTV : assumption_pin_21
      (sampleLaw (observationLaw (cubeMeasure d) (constantPair (Cube d))) n)
      (((2 : ℝ≥0∞)^N)⁻¹ • ∑ lam, P lam) := by
    rw [← SharedSignCollision.signPrior_bind]
    exact ⟨inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin n =>
      observationLaw (cubeMeasure d) (constantPair (Cube d)))), hmix⟩
  exact Prior.ate_case1_hellinger_bound hd r c eg em hc hc1 u v h N hN cellOf hpartition
    (Prior.product_alternative_kernel c hc hc1 u v N hd hN cellOf hpartition) n hTV

end
end Papers.CateLrNov22
