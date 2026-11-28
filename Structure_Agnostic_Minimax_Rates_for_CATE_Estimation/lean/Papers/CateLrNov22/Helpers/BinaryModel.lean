module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Prior.Helpers.Experiments

/-! Current paper statements over the preserved Prior development. -/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open scoped ENNReal BigOperators Topology
noncomputable section

-- PRIOR: Papers.CateLrNov22.Prior.assumption_estimator_bounded
-- @node: ass:estimator-bounded
/-- In [dimension d](hyp:d), for [a covariate measure](hyp:PX), [a margin](hyp:c), and [a reference propensity and outcome regression pair](hyp:ref), the [reference boundedness assumption](goal) requires the margin to lie strictly between zero and one quarter and the propensity and both outcome regressions to lie between twice the margin and one minus twice the margin almost everywhere. -/
def Assumptions.estimatorBounded := @Papers.CateLrNov22.Prior.assumption_estimator_bounded -- @realizes c(local-class margin strictly between zero and one quarter)

-- PRIOR: Papers.CateLrNov22.Prior.reference_family
-- @node: def:reference-family
/-- At [a margin](hyp:c), [a family of propensity and outcome regression pairs containing the constant one-half pair](hyp:C) is a [reference family](goal) if [every member satisfies the reference boundedness assumption under the uniform cube measure](step:1) and [every member has measurable propensity and outcome regressions in both arms](step:2). -/
structure referenceFamily {d : ℕ} (c : ℝ)
    (C : {C : Set (Prior.Candidate (Cube d)) // Prior.constantPair (Cube d) ∈ C}) : Prop where
  margins : ∀ ref ∈ C.1, Assumptions.estimatorBounded (cubeMeasure d) c ref -- @realizes \mathcal C(reference family containing the constant pair and satisfying the stated margins) ; @realizes \bar m(reference propensity has the stated margins almost everywhere) ; @realizes \bar g(both reference regression arms have the stated margins almost everywhere)
  measurable : ∀ ref ∈ C.1, Prior.measurablePair ref -- @realizes \mathcal C(both regression arms and propensity of every member are measurable)

-- PRIOR: Papers.CateLrNov22.Prior.local_set_2
-- @node: def:local-set
/-- For [a norm exponent](hyp:r), [a margin](hyp:c), [an outcome regression radius](hyp:epsilonG), [a propensity radius](hyp:epsilonM), and [a reference propensity and outcome regression pair](hyp:ref) whose [propensity lies in the closed unit interval everywhere](hyp:href), the [local candidate class](goal) consists of measurable pairs whose population Lʳ deviations from the reference are within the respective radii and whose propensity and both outcome regressions lie between the margin and one minus the margin almost everywhere under the uniform cube measure. Membership also requires a positive exponent, a margin strictly between zero and one quarter, and nonnegative radii. -/
abbrev localSet {d : ℕ} (r : ℝ≥0∞) (c epsilonG epsilonM : ℝ)
    (ref : Prior.Candidate (Cube d)) -- @realizes \bar m(real propensity carrier on the supplied covariate cube) ; @realizes \bar g(two real regression sections on the supplied covariate cube)
    (href : ∀ x, 0 ≤ ref.1 x ∧ ref.1 x ≤ 1) := -- @realizes \bar m(the supplied ref.1 propensity lies pointwise in the closed unit interval) ; @realizes \bar g(the supplied reference regressions are ref.2)
  Prior.local_set_2 r c epsilonG epsilonM ref -- @realizes \gF^{(r)}_{\bar g,\bar m}(Prior local-class carrier with population Lr radii and a.e. range constraints)

-- PRIOR: Papers.CateLrNov22.Prior.constantPair
-- @node: def:constant-reference
/-- On [a covariate space](hyp:X), the [constant reference pair](goal) has propensity and outcome regressions in both arms identically equal to one half. -/
def constantReference := @Papers.CateLrNov22.Prior.constantPair -- @realizes \bar m_\circ(constant one-half propensity and both one-half arm regressions) ; @realizes \bar g_\circ(constant one-half propensity and both one-half arm regressions)

-- PRIOR: Papers.CateLrNov22.Prior.assumption_lr_lower_constraints
-- @node: ass:lr-lower-constraints
/-- In [dimension d](hyp:d), for [a norm exponent](hyp:r), [a margin](hyp:c), [an outcome regression radius](hyp:epsilonG), [a propensity radius](hyp:epsilonM), [a propensity perturbation](hyp:u), and [an outcome perturbation](hyp:v), the [lower-bound perturbation constraints](goal) require an exponent at least two, measurable perturbations, population Lʳ norms bounded by half the respective radii, and essential supremum norms bounded by one quarter of the margin for the propensity perturbation and one eighth for the outcome perturbation, under the uniform cube measure. -/
def Assumptions.lrLowerConstraints := @Papers.CateLrNov22.Prior.assumption_lr_lower_constraints

-- @node: ass:bernoulli-kl-pairs
/-- For [a common propensity](hyp:m) and [two outcome regression pairs](hyp:g,g'), the [Bernoulli divergence assumptions](goal) require [a measurable propensity](step:1), [measurable regressions in both arms for the first pair](step:2), [measurable regressions in both arms for the second pair](step:3), [propensity values strictly between zero and one everywhere](step:4), [the same strict bounds for both arms of the first regression pair](step:5), [the same strict bounds for both arms of the second regression pair](step:6), and [control-arm regressions that agree almost everywhere under the uniform cube measure](step:7). -/
def Assumptions.bernoulliKlPairs {d : ℕ} (m : Cube d → ℝ) -- @realizes m(fixed propensity function with values in the open unit interval)
    (g g' : Bool → Cube d → ℝ) : Prop := -- @realizes g'(second measurable two-arm regression with the same control arm as the first)
  Measurable m ∧ (∀ a, Measurable (g a)) ∧ (∀ a, Measurable (g' a)) ∧
  (∀ x, 0 < m x ∧ m x < 1) ∧
  (∀ a x, 0 < g a x ∧ g a x < 1) ∧
  (∀ a x, 0 < g' a x ∧ g' a x < 1) ∧ g false =ᵐ[cubeMeasure d] g' false

-- PRIOR: Papers.CateLrNov22.Prior.firstCoordinateConstruction
-- @node: def:sign-perturbations
/-- Given [at least one covariate](hyp:hd), [a norm exponent](hyp:r), [a margin](hyp:c), [outcome and propensity radii](hyp:eg,em), [a positive margin](hyp:hc) [below one quarter](hyp:hc1), and [propensity and outcome perturbations](hyp:u,v) satisfying [the lower-bound perturbation constraints](hyp:hconstraints), the [sign perturbation construction](goal) uses [a number of cells](hyp:N) with [at least one cell](hyp:hN), [a covariate-to-cell assignment](hyp:cellOf) that [is measurable and gives every cell equal uniform cube mass](hyp:hpartition), and [a Boolean sign assignment to the cells](hyp:lam). It [caps the propensity perturbation at one quarter of the margin](step:1), [caps the outcome perturbation at one eighth of the margin](step:2), [forms the candidate pair using the assigned cell signs](step:3), and [returns that pair, its observation law, the constant-reference observation law, and the law of independent fair Boolean signs for all cells](step:4). -/
def signPerturbations {d : ℕ} (hd : 1 ≤ d) (r : ℝ≥0∞) (c eg em : ℝ)
    (hc : 0 < c) (hc1 : c < 1/4) (u v : Cube d → ℝ)
    (hconstraints : Assumptions.lrLowerConstraints r c eg em u v)
    (N : ℕ) (hN : 1 ≤ N)
    (cellOf : Cube d → Fin N) (hpartition : Prior.equalMassPartition N cellOf)
    (lam : Fin N → Bool) :=
  let U := Prior.capped (c/4) u -- @realizes u(one measurable bounded version used in every perturbation formula and law)
  let V := Prior.capped (c/8) v -- @realizes v(one measurable bounded version used in every perturbation formula and law)
  let pair := Prior.perturbationPair U V (Prior.partitionSign cellOf lam)
  (pair, Prior.observationLaw (cubeMeasure d) pair, Prior.constantLaw d,
    sampleLaw ((1/2 : ℝ≥0∞) • Measure.dirac false + (1/2 : ℝ≥0∞) • Measure.dirac true) N)

-- PRIOR: Papers.CateLrNov22.Prior.assumption_pin_11
-- @node: ass:pin-7
/-- In [dimension d](hyp:d), for [a margin](hyp:c), [propensity and outcome perturbations](hyp:u,v), [a number of cells](hyp:N), [at least one covariate](hyp:hd), [at least one cell](hyp:hN), and [a covariate-to-cell assignment](hyp:cellOf) that [is measurable with equal uniform cube masses](hyp:hpartition), the [conditional binary mass assumption](goal) requires that, for every sign assignment and covariate value, the capped construction's mass at each treatment and outcome pair equal the nonnegative part of the product of the treatment and conditional outcome Bernoulli masses without clipping their probabilities. -/
def Assumptions.pin7 := @Prior.assumption_pin_11

/-- For [a covariate measure](hyp:PX) and [a propensity and outcome regression pair](hyp:z), the [binary observation law](goal) integrates the conditional treatment and outcome masses against the covariate measure, with probabilities clipped to the unit interval and the outcome recorded as zero or one. -/
abbrev binaryObservationLaw := @Papers.CateLrNov22.Prior.observationLaw -- @realizes P_{m,g}(actual binary observation law with the supplied propensity and regressions)

/-- For [a propensity and outcome regression pair](hyp:z), [a covariate value](hyp:x), [a treatment indicator](hyp:a), and [an outcome indicator](hyp:y), the [conditional binary density](goal) is the product of the treatment and conditional outcome Bernoulli masses after clipping their probabilities to the unit interval. -/
abbrev binaryDensity := @Papers.CateLrNov22.Prior.binaryMass -- @realizes p_{m,g}(actual four conditional binary masses relative to covariate law and counting measure)

/-- In [dimension d](hyp:d), for [a norm exponent](hyp:r), [a margin](hyp:c), and [outcome and propensity radii](hyp:eg,em), the [constant-reference local class](goal) is the local candidate class around propensity and both outcome regressions equal to one half, with deviations measured in population Lʳ under the uniform cube measure. -/
abbrev constantLocalClass := @Papers.CateLrNov22.Prior.constantLocalClass -- @realizes \gF^{(r)}_\circ(same local nuisance class specialized to the constant pair) ; @realizes \gF_\circ^{(r)}(same local nuisance class specialized to the constant pair)

/-- In [dimension d](hyp:d), for [a margin](hyp:c) and [outcome and propensity radii](hyp:eg,em), the [constant-reference L² local class](goal) is the local candidate class with exponent two around propensity and both outcome regressions equal to one half. -/
abbrev constantLocalClassL2 := @Papers.CateLrNov22.Prior.constantLocalClassL2 -- @realizes \gF_\circ(same constant-pair local class at exponent two)

/-- In [dimension d](hyp:d), for [a number of cells](hyp:N), [at least one covariate](hyp:hd), [at least one cell](hyp:hN), and [a cell index](hyp:j), the [partition cell](goal) consists of cube points whose first coordinate, multiplied by the cell count and rounded down, equals that index after capping at one less than the cell count. -/
abbrev partitionCell := @Papers.CateLrNov22.Prior.cell -- @realizes B_j(equal-probability measurable first-coordinate partition cell)

/-- In [dimension d](hyp:d), for [a number of cells](hyp:N), [at least one covariate](hyp:hd), [at least one cell](hyp:hN), [a Boolean assignment to the cells](hyp:lam), and [a cube point](hyp:x), the [partition sign](goal) is one when the assignment to the point's first-coordinate partition cell is true and minus one otherwise. -/
abbrev partitionSign := @Papers.CateLrNov22.Prior.cellSign -- @realizes \Delta_\varsigma(the sign attached to the unique partition cell of a point)

/-- For [a propensity perturbation](hyp:u), [an outcome perturbation](hyp:v), and [a covariate-dependent multiplier](hyp:delta), with [measurable propensity perturbation](hyp:hu), [measurable outcome perturbation](hyp:hv), and [measurable multiplier](hyp:hdelta), the [perturbed candidate pair](goal) has propensity one half plus the propensity perturbation times the multiplier. Its outcome regression is one half plus the outcome perturbation times the multiplier times a factor equal to one half minus the propensity perturbation times the multiplier in the treated arm, and one half plus that product in the control arm; [the propensity formula must lie in the closed unit interval everywhere](hyp:hm), and [both outcome regression formulas must also lie in that interval everywhere](hyp:hg). -/
def perturbationPair {d : ℕ} (u v delta : Cube d → ℝ)
    (hu : Measurable u) (hv : Measurable v) (hdelta : Measurable delta)
    (hm : ∀ x, 0 ≤ 1/2 + u x * delta x ∧ 1/2 + u x * delta x ≤ 1) -- @realizes m_\varsigma(the exact propensity formula lies in the closed unit interval at every point)
    (hg : ∀ a x, 0 ≤ (Prior.perturbationPair u v delta).2 a x ∧
      (Prior.perturbationPair u v delta).2 a x ≤ 1) := -- @realizes g_\varsigma(the exact regression formulas lie in the closed unit interval at every point)
  Prior.perturbationPair u v delta -- @realizes \theta_\varsigma(the exact symmetric formulas yield the sign-independent contrast when delta squared is one)

-- PRIOR: Papers.CateLrNov22.Prior.capped_ae
-- @node: signPerturbations_versions
/-- For [a population norm exponent](hyp:r), if [the margin is positive](hyp:hc) and [the norm exponent is at least two, both perturbations are measurable, their population Lʳ norms are at most half their respective radii, and their essential supremum norms are at most one quarter of the margin for propensity and one eighth for outcomes](hyp:hconstraints), then [capping the propensity perturbation at one quarter of the margin and the outcome perturbation at one eighth leaves both functions unchanged almost everywhere under the uniform cube measure](goal). -/
lemma signPerturbations_versions {d : ℕ} (r : ℝ≥0∞) (c eg em : ℝ)
    (hc : 0 < c) (u v : Cube d → ℝ)
    (hconstraints : Assumptions.lrLowerConstraints r c eg em u v) :
    Prior.capped (c/4) u =ᵐ[cubeMeasure d] u ∧
    Prior.capped (c/8) v =ᵐ[cubeMeasure d] v := by
  constructor
  · exact Prior.capped_ae (cubeMeasure d) (c/4) (by positivity) u
      hconstraints.2.2.2.2.1
  · exact Prior.capped_ae (cubeMeasure d) (c/8) (by positivity) v
      hconstraints.2.2.2.2.2.2

/-- In [dimension d](hyp:d), the [constant-reference observation law](goal) uses uniform cube covariates with propensity and outcome regressions in both arms identically one half. -/
abbrev constantLaw := @Papers.CateLrNov22.Prior.constantLaw -- @realizes P_\circ(actual observation law at the constant reference pair)

end
end Papers.CateLrNov22
