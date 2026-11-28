module
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Papers.CateLrNov22.Prior.Helpers.Common
public import Papers.CateLrNov22.Prior.Helpers.Experiments
public import Papers.CateLrNov22.Prior.Helpers.Observation
public import StatLean.ConcentrationInequalities.Orlicz.Defs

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

/-- The [unit cube](goal) in [dimension d](hyp:d) consists of vectors with d coordinates in the closed unit interval. -/
abbrev Cube := Prior.Cube -- @realizes \gX(cube covariate carrier for cube results)
/-- The [Euclidean space](goal) in [dimension d](hyp:d) is the space of d real coordinates with the Euclidean norm. -/
abbrev Euclid := Prior.Euclid
/-- For [a covariate space](hyp:X), an [observation](goal) consists of a covariate, a binary treatment indicator, and a real outcome. -/
abbrev Observation := Prior.Observation -- @realizes \gZ(Prior observation triple with binary treatment and real outcome) ; @realizes \gY(Prior observation triple with binary treatment and real outcome)
/-- For [a covariate space](hyp:X) and [a sample size](hyp:n), a [sample](goal) is an indexed collection of that many observations. -/
abbrev Sample := Prior.Sample
/-- Under [a measure](hyp:μ), the [real L² space](goal) consists of square-integrable real functions, identified when they agree almost everywhere. -/
abbrev L2 := @Prior.L2
/-- In [dimension d](hyp:d), the [uniform cube measure](goal) is the product of the uniform measures on the d coordinate intervals. -/
abbrev cubeMeasure := Prior.cubeMeasure
/-- Given [a measure for one draw](hyp:μ) and [a sample size](hyp:n), the [sample law](goal) is the product measure for that many independent draws from the same measure. -/
abbrev sampleLaw := @Prior.sampleLaw

-- @node: def:lp-norms
/-- For [a function](hyp:f), [an exponent](hyp:p), and [a measure](hyp:μ), the [extended population Lᵖ seminorm](goal) is zero at exponent zero, the essential supremum of the function's norm at exponent infinity, and otherwise the p-th root of the integral of its norm raised to p. -/
def lpNorms := @MeasureTheory.eLpNorm

-- PRIOR: Papers.CateLrNov22.Prior.assumption_nuisance_error_1
-- @node: ass:nuisance-error-index
/-- For [a nuisance-error norm exponent, possibly infinity](hyp:r), the [nuisance-error index assumption](goal) requires that the exponent be at least one. -/
def Assumptions.nuisanceErrorIndex := @Papers.CateLrNov22.Prior.assumption_nuisance_error_1 -- @realizes r(fixed norm index in its full declared range, 1 <= r <= infinity; each result restricts it further in its own hypotheses)

-- PRIOR: Papers.CateLrNov22.Prior.assumption_nuisance_error_3
-- @node: ass:nuisance-error-radii
/-- For [an outcome regression error radius](hyp:epsilonG) and [a propensity error radius](hyp:epsilonM), the [nuisance-error radii assumption](goal) requires both radii to be nonnegative. -/
def Assumptions.nuisanceErrorRadii := @Papers.CateLrNov22.Prior.assumption_nuisance_error_3 -- @realizes \varepsilon_g(nonrandom nonnegative outcome-regression error radius) ; @realizes \varepsilon_m(nonrandom nonnegative propensity error radius)

-- PRIOR: Papers.CateLrNov22.Prior.assumption_bk_1
-- @node: ass:bk-1
/-- For [an outcome bound](hyp:MY), the [outcome-bound assumption](goal) requires that the bound be strictly positive. -/
def Assumptions.bk1 := @Papers.CateLrNov22.Prior.assumption_bk_1

-- @node: def:orlicz-norms
/-- For [a measure](hyp:μ), [an exponent equal to one or two](hyp:a), and [a real-valued random variable](hyp:V), the [Orlicz norm](goal) is the sub-exponential norm when the exponent is one and the sub-Gaussian norm when it is two. -/
def orliczNorms {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (a : {a : ℕ // a = 1 ∨ a = 2}) (V : Ω → ℝ) : ℝ≥0∞ :=
  if a.1 = 1 then StatLean.ConcentrationInequalities.subExponentialNorm V μ
  else StatLean.ConcentrationInequalities.subGaussianNorm V μ

-- @node: ass:pin-16
/-- For [a measure](hyp:μ), [an exponent equal to one or two](hyp:a), and [a real-valued random variable](hyp:V), the [Orlicz norm characterization](goal) requires [the measure to have total mass one](step:1) and [the norm to equal the infimum of positive scales for which the integral of exp((|V|/s)ᵃ), where s is the scale, is at most two](step:2). -/
def Assumptions.pin16 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (a : {a : ℕ // a = 1 ∨ a = 2}) (V : Ω → ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
  orliczNorms μ a V = sInf {t : ℝ≥0∞ | ∃ s : ℝ, 0 < s ∧ t = ENNReal.ofReal s ∧
    (∫⁻ ω, ENNReal.ofReal (Real.exp (|V ω| ^ a.1 / s ^ a.1)) ∂μ) ≤ 2}

-- @node: ass:pin-8
/-- For [a sample size](hyp:n), [a common propensity](hyp:m), and [two outcome regression pairs](hyp:g,g'), the [pair of divergence-bound quantities](goal) consists of the Kullback–Leibler divergence from the first pair's independent-sample observation law to the second pair's law and the sample size times the uniform-cube integral of the nonnegative part of the propensity times the squared treated-arm regression difference divided by the second treated-arm regression times one minus itself. Both quantities may be infinite.

This defines the two sides of the Bernoulli divergence inequality; it does not assert the inequality. -/
def Assumptions.pin8 {d : ℕ} (n : ℕ) (m : Cube d → ℝ)
    (g g' : Bool → Cube d → ℝ) : ℝ≥0∞ × ℝ≥0∞ :=
  (InformationTheory.klDiv
    (sampleLaw (Prior.observationLaw (cubeMeasure d) (m,g)) n)
    (sampleLaw (Prior.observationLaw (cubeMeasure d) (m,g')) n),
  (n : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal
    (m x * (g true x - g' true x)^2 / (g' true x * (1-g' true x))) ∂cubeMeasure d)

/-- For [a sample](hyp:s) and [an observation index](hyp:i), the [selected observation](goal) is the covariate, treatment, and outcome triple at that index. -/
def sampleObservation {X : Type*} {n : ℕ} (s : Sample X n) (i : Fin n) : Observation X := s i -- @realizes Z_i(the i-th iid sample observation)
/-- For [a sample](hyp:s) and [an observation index](hyp:i), the [selected covariate](goal) is the covariate component of that observation. -/
def sampleCovariate {X : Type*} {n : ℕ} (s : Sample X n) (i : Fin n) : X := (s i).1 -- @realizes X_i(covariate component of the i-th observation)
/-- For [a sample](hyp:s) and [an observation index](hyp:i), the [selected treatment](goal) is the binary treatment indicator of that observation. -/
def sampleTreatment {X : Type*} {n : ℕ} (s : Sample X n) (i : Fin n) : Bool := (s i).2.1 -- @realizes D_i(binary treatment component of the i-th observation)
/-- For [a sample](hyp:s) and [an observation index](hyp:i), the [selected outcome](goal) is the real outcome of that observation. -/
def sampleOutcome {X : Type*} {n : ℕ} (s : Sample X n) (i : Fin n) : ℝ := (s i).2.2 -- @realizes Y_i(real outcome component of the i-th observation)

end
end Papers.CateLrNov22
