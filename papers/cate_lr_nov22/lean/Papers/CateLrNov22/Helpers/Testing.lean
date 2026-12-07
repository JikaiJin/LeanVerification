module
public import Mathlib.InformationTheory.Hamming
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Prior.Helpers.Experiments
public import Papers.CateLrNov22.Prior.Helpers.Kernel
public import Papers.CateLrNov22.Prior.Helpers.TestingDefinitions

/-! Current paper statements over the preserved Prior development. -/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open StatLean.NonparametricStatistics
open scoped ENNReal BigOperators Topology
noncomputable section

-- @env: S7
variable {Z I T : Type*} [MeasurableSpace Z] [MeasurableSpace I] [MetricSpace T]

-- PRIOR: Papers.CateLrNov22.Prior.assumption_confidence_two_point_direction
-- @node: ass:confidence-direction
/-- For [a population measure](hyp:PX), [a norm exponent](hyp:r), and [an RKHS direction](hyp:h0), the [confidence two-point direction condition](goal) requires [an exponent at least two](step:1), [population L2 norm one for the direction](step:2), and [a finite essential supremum for that direction](step:3). -/
def Assumptions.confidenceDirection := @Papers.CateLrNov22.Prior.assumption_confidence_two_point_direction

-- PRIOR: Papers.CateLrNov22.Prior.sourceQuantile
-- @node: def:quantile
/-- For [a measure](hyp:P), [a quantile level in the closed unit interval](hyp:u), and [a real-valued random variable](hyp:W), the [quantile](goal) is the extended-real infimum of real thresholds for which the measure of observations at or below the threshold is at least the quantile level. -/
def quantile := @Papers.CateLrNov22.Prior.sourceQuantile -- @realizes \gQ_{P,u}(extended-real threshold infimum of the supplied real random variable) ; @realizes W(extended-real threshold infimum of the supplied real random variable); @realizes u(quantile level in the closed unit interval)

-- PRIOR: Papers.CateLrNov22.Prior.local_minimax_risk
-- @node: def:local-minimax-risk
/-- For [a sample size](hyp:n), [a tail probability](hyp:gamma), [a norm exponent](hyp:r), [an overlap margin](hyp:c), [outcome-regression and propensity error radii](hyp:epsilonG,epsilonM), [a reference pair](hyp:ref), and [a metric projection](hyp:proj), the [local minimax quantile risk](goal) is the infimum over measurable estimators of the worst-case nonnegative quantile at one minus the tail probability of the population L2 distance between projected estimate and projected treatment effect, over candidates in the local class and samples from their observation laws. -/
def localMinimaxRisk := @Papers.CateLrNov22.Prior.local_minimax_risk -- @realizes \mathfrak M_{n,\gamma}(infimum over measurable estimators of the actual local quantile risk)

-- PRIOR: Papers.CateLrNov22.Prior.sa_global_risk
-- @node: def:sa-global-risk
/-- For [a sample size](hyp:n), [a tail probability](hyp:gamma), [a norm exponent](hyp:r), [an overlap margin](hyp:c), [outcome-regression and propensity error radii](hyp:epsilonG,epsilonM), [a reference family](hyp:C), and [a metric projection](hyp:proj), the [global minimax quantile risk for reference-aware procedures](goal) is the infimum over procedures that may depend on the reference pair of the worst-case nonnegative quantile at one minus the tail probability of the projected population L2 estimation error, over reference pairs in the family and candidates in their local classes. -/
def saGlobalRisk := @Papers.CateLrNov22.Prior.sa_global_risk -- @realizes \mathfrak M^{{\rm sa},(r)}_{n,\gamma}(one reference-dependent procedure is chosen before both law suprema)

-- PRIOR: Papers.CateLrNov22.Prior.assumption_hypercube_prob_separation
-- @node: ass:hypercube-separation
/-- For [targets indexed by Boolean vectors](hyp:target) and [a separation constant b](hyp:b), the [hypercube separation condition](goal) requires [b to be positive](step:1) and [the distance between every pair of targets to be at least b times the square root of the Hamming distance between their indices](step:2). -/
def Assumptions.hypercubeSeparation := @Papers.CateLrNov22.Prior.assumption_hypercube_prob_separation

-- PRIOR: Papers.CateLrNov22.Prior.assumption_hypercube_prob_neighbors
-- @node: ass:hypercube-tv
/-- For [observation laws indexed by Boolean vectors](hyp:P) and [a testing margin gamma](hyp:gamma), the [neighboring-law condition](goal) requires [at least one coordinate](step:1), [a positive testing margin](step:2), [a testing margin less than one half](step:3), and [total variation distance at most one quarter of one minus twice the testing margin between laws whose indices differ in exactly one coordinate](step:4). -/
def Assumptions.hypercubeTv := @Papers.CateLrNov22.Prior.assumption_hypercube_prob_neighbors

-- PRIOR: Papers.CateLrNov22.Prior.total_variation
-- @node: def:total-variation
/-- For [a measure P](hyp:P) and [a measure Q on the same measurable space](hyp:Q), their [total variation distance](goal) is the supremum of the absolute differences between their real-valued masses over measurable events, with any infinite mass converted to zero. -/
def totalVariation := @Prior.total_variation -- @realizes Q(comparison probability law on the common measurable space)

-- @node: ass:mixture-laws
/-- For [a null observation measure](hyp:P0), [a family of alternative observation measures](hyp:Q), and [an index measure](hyp:pi), the [mixture probability-law condition](goal) requires [the null measure to be a probability measure](step:1), [every alternative measure to be a probability measure](step:2), and [the index measure to be a probability measure](step:3). -/
def Assumptions.mixtureLaws {Z I : Type*} [MeasurableSpace Z] [MeasurableSpace I] -- @realizes S(measurable index carrier for the alternative observation laws)
    (P0 : Measure Z) (Q : I → Measure Z) (pi : Measure I) : Prop :=
  IsProbabilityMeasure P0 ∧ (∀ i, IsProbabilityMeasure (Q i)) ∧ IsProbabilityMeasure pi

-- @node: ass:bk-2
/-- For [a family of observation measures](hyp:Q), [an index measure](hyp:pi), and [a sample size n](hyp:n), the [mixture measurability condition](goal) requires the measure assigned to every measurable event in an n-observation sample to be a measurable function of the common index. -/
def Assumptions.bk2 {Z I : Type*} [MeasurableSpace Z] [MeasurableSpace I]
    (Q : I → Measure Z) (pi : Measure I) (n : ℕ) : Prop :=
  ∀ A : Set (Fin n → Z), MeasurableSet A → Measurable fun i => sampleLaw (Q i) n A

-- @node: def:mixture-law
/-- For [a family of observation measures](hyp:Q), [an index measure](hyp:pi), and [a sample size n](hyp:n), the [mixture sample law](goal) integrates the law of n independent observations from each indexed measure against the index measure, using one common index for all observations. -/
def mixtureLaw {Z I : Type*} [MeasurableSpace Z] [MeasurableSpace I] -- @realizes Q_n(mixture of whole product-sample laws under one common index)
    (Q : I → Measure Z) (pi : Measure I) (n : ℕ) : Measure (Fin n → Z) :=
  pi.bind (fun i => sampleLaw (Q i) n)

-- @node: ass:mixture-targets
/-- For [a null observation measure](hyp:P0), [alternative observation measures](hyp:Q), [an experiment assigning a measure and a target to the null and each alternative](hyp:experiment), [a null target](hyp:T0), [a common alternative target](hyp:T1), and [a separation threshold Delta](hyp:Delta), the [mixture target condition](goal) requires [the null experiment's measure to equal the null measure](step:1), [each alternative experiment's measure to equal its indexed measure](step:2), [the null experiment's target to equal the null target](step:3), [every alternative target to equal the common alternative target](step:4), [Delta to be nonnegative](step:5), and [the distance between the two targets to be at least twice Delta](step:6). -/
def Assumptions.mixtureTargets {Z I T : Type*} [MeasurableSpace Z] [MetricSpace T]
    (P0 : Measure Z) (Q : I → Measure Z) (experiment : Option I → Measure Z × T)
    (T0 T1 : T) (Delta : ℝ) : Prop :=
  (experiment none).1 = P0 ∧ (∀ i, (experiment (some i)).1 = Q i) ∧
  (experiment none).2 = T0 ∧ (∀ i, (experiment (some i)).2 = T1) ∧
  0 ≤ Delta ∧ 2*Delta ≤ dist T0 T1

-- @node: ass:hypercube-laws
/-- For [observation measures indexed by Boolean vectors](hyp:Q), the [hypercube probability-law condition](goal) requires every indexed measure to be a probability measure. -/
def Assumptions.hypercubeLaws {Z : Type*} [MeasurableSpace Z] {J : ℕ}
    (Q : (Fin J → Bool) → Measure Z) : Prop := ∀ w, IsProbabilityMeasure (Q w)

-- @node: def:hypercube-constants
/-- For [a testing margin gamma](hyp:gamma), the [three hypercube constants](goal) are computed by [setting tau to one quarter of one minus twice gamma](step:1), [setting a to one eighth of one minus twice gamma](step:2), and [returning tau, a, and the ratio of one half of one minus tau minus a to one minus a](step:3). -/
def hypercubeConstants (gamma : ℝ) : ℝ × ℝ × ℝ := -- @realizes \tau_\gamma(the three displayed exact rational functions of gamma) ; @realizes a_\gamma(the three displayed exact rational functions of gamma) ; @realizes p_\gamma(the three displayed exact rational functions of gamma)
  let tau := (1-2*gamma)/4
  let a := (1-2*gamma)/8
  (tau,a,((1-tau)/2-a)/(1-a))

-- @node: def:confidence-direction-norms
/-- For [a population measure](hyp:PX) and [an RKHS direction](hyp:h) [with population L2 norm one](hyp:hunit) [and finite essential supremum](hyp:hbounded), the [pair of direction norms](goal) consists of its population essential supremum and its RKHS norm. -/
def confidenceDirectionNorms {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] -- @realizes B_\infty(essential-supremum and Hilbert norms of the same fixed unit-L2 direction) ; @realizes B_H(essential-supremum and Hilbert norms of the same fixed unit-L2 direction)
    [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] (PX : Measure X) (h : H)
    (hunit : eLpNorm (fun x => h x) 2 PX = 1) -- @realizes B_H(the same nonzero direction has population L2 norm one)
    (hbounded : eLpNorm (fun x => h x) ⊤ PX < ⊤) : ℝ≥0∞ × ℝ := -- @realizes B_\infty(the same direction has finite essential supremum)
  (eLpNorm (fun x => h x) ⊤ PX, ‖h‖)

-- @node: def:hamming-distance
/-- For [a Boolean vector](hyp:omega) and [a second Boolean vector of the same length](hyp:omega'), their [Hamming distance](goal) is the number of coordinates at which they differ. -/
def hammingDistance {J : ℕ} (omega omega' : Fin J → Bool) : ℕ := hammingDist omega omega'

/-- For [a Boolean vector](hyp:omega) and [a second Boolean vector of the same length](hyp:omega'), their [Hamming error count](goal) is the number of coordinates at which they differ, recorded as an integer between zero and their common length, inclusive. -/
def hammingCount {J : ℕ} (omega omega' : Fin J → Bool) : Fin (J+1) := -- @realizes H(Hamming error count in the integers from zero through J)
  ⟨hammingDistance omega omega', Nat.lt_succ_of_le
    (le_trans hammingDist_le_card_fintype (le_of_eq (Fintype.card_fin J)))⟩

/-- For [a sample size](hyp:n), [a tail probability](hyp:gamma), [an overlap margin](hyp:c), [outcome-regression and propensity error radii](hyp:eg,em), [a reference family](hyp:C), and [a metric projection](hyp:proj), the [global minimax quantile risk under population L2 nuisance control](goal) is the infimum over reference-aware procedures of their worst-case nonnegative quantile at one minus the tail probability of projected population L2 estimation error, over references in the family and candidates in their local classes with norm exponent two. -/
abbrev globalRiskL2 := @Papers.CateLrNov22.Prior.sa_global_risk_l2 -- @realizes \mathfrak M^{\rm sa}_{n,\gamma}(the same global minimax functional specialized to exponent two)

end
end Papers.CateLrNov22
