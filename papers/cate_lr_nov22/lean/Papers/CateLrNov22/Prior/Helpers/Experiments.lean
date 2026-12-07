module
public import Papers.CateLrNov22.Prior.Helpers.Representatives
public import Papers.CateLrNov22.Prior.Helpers.Projection
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.Floor

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

@[expose] public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {d : ℕ}
/-- For [a covariate space](hyp:X), a [candidate](goal) consists of a real-valued
propensity function and two real-valued outcome regression functions, one for each treatment arm. -/
abbrev Candidate (X : Type*) := (X → ℝ) × (Bool → X → ℝ)
/-- On [a covariate space](hyp:X), the [constant candidate](goal) has propensity
and both outcome regressions identically equal to one half. -/
def constantPair (X : Type*) : Candidate X := (fun _ => 1/2, fun _ _ => 1/2)
/-- For [a candidate propensity and outcome regression pair](hyp:z),
[measurability](goal) requires [a measurable propensity](step:1) and
[a measurable outcome regression in each treatment arm](step:2). -/
def measurablePair {X : Type*} [MeasurableSpace X] (z : Candidate X) : Prop :=
  Measurable z.1 ∧ ∀ a, Measurable (z.2 a)
/-- For [a real number](hyp:t), its [clipped probability](goal) is obtained by
replacing values below zero by zero and values above one by one. -/
def clipProbability (t : ℝ) : ℝ := min (max t 0) 1
/-- For [a real-valued Bernoulli parameter](hyp:p) and [a Boolean outcome](hyp:a), the
[Bernoulli mass](goal) is that value for true and one minus that value for false. -/
def bitMass (p : ℝ) (a : Bool) : ℝ := if a then p else 1-p
/-- Given [a candidate propensity and outcome regression pair](hyp:z) at
[a covariate value](hyp:x), the [joint binary mass](goal) for
[a treatment indicator](hyp:a) and [an outcome indicator](hyp:y) is the treatment's
Bernoulli mass times the outcome's conditional Bernoulli mass, with both probabilities clipped to the unit interval. -/
def binaryMass {X : Type*} (z : Candidate X) (x : X) (a y : Bool) : ℝ :=
  bitMass (clipProbability (z.1 x)) a * bitMass (clipProbability (z.2 a x)) y
/-- For [a candidate propensity and outcome regression pair](hyp:z) and
[a covariate value](hyp:x), the [conditional treatment and outcome measure](goal)
puts the corresponding joint binary mass on each of the four indicator pairs. -/
def binaryMeasure {X : Type*} (z : Candidate X) (x : X) : Measure (Bool × Bool) :=
  ∑ a : Bool, ∑ y : Bool, ENNReal.ofReal (binaryMass z x a y) • Measure.dirac (a,y)
/-- For [a candidate pair](hyp:z) with [measurable propensity and arm regressions](hyp:hz),
the joint mass of [a treatment indicator](hyp:a) and [an outcome indicator](hyp:y)
is [a measurable function of the covariates](goal). -/
@[fun_prop] lemma binaryMass_measurable {X : Type*} [MeasurableSpace X]
    (z : Candidate X) (hz : measurablePair z) (a y : Bool) :
    Measurable (fun x => binaryMass z x a y) := by
  rcases hz with ⟨hm, hg⟩
  cases a <;> cases y <;> simp only [binaryMass, bitMass, clipProbability, Bool.false_eq_true, if_false, if_true] <;> fun_prop

/-- For [a candidate pair](hyp:z) whose [propensity and arm regressions are measurable](hyp:hz),
the [conditional treatment and outcome measure varies measurably with the covariates](goal). -/
@[fun_prop] lemma binaryMeasure_measurable {X : Type*} [MeasurableSpace X] (z : Candidate X)
    (hz : measurablePair z) : Measurable (binaryMeasure z) := by
  unfold binaryMeasure
  fun_prop
/-- A [candidate pair](hyp:z) with [measurable propensity and arm regressions](hyp:hz)
defines a [conditional treatment and outcome kernel](goal) by assigning its joint
binary measure to each covariate value. -/
def binaryKernel {X : Type*} [MeasurableSpace X] (z : Candidate X)
    (hz : measurablePair z) : Kernel X (Bool × Bool) :=
  ⟨binaryMeasure z, binaryMeasure_measurable z hz⟩
/-- For [any candidate pair](hyp:z), [covariate value](hyp:x),
[treatment indicator](hyp:a), and [outcome indicator](hyp:y), the
[joint binary mass is nonnegative](goal). -/
lemma binaryMass_nonneg {X : Type*} (z : Candidate X) (x : X) (a y : Bool) :
    0 ≤ binaryMass z x a y := by
  have hclip (t : ℝ) : 0 ≤ clipProbability t ∧ clipProbability t ≤ 1 :=
    ⟨le_min (le_max_right _ _) (by norm_num), min_le_right _ _⟩
  have hbit (p : ℝ) (b : Bool) : 0 ≤ bitMass (clipProbability p) b := by
    cases b <;> simp only [bitMass, Bool.false_eq_true, if_false, if_true]
    · linarith [(hclip p).2]
    · exact (hclip p).1
  exact mul_nonneg (hbit _ a) (hbit _ y)

/-- For [any candidate pair](hyp:z) at [any covariate value](hyp:x),
[the joint binary masses sum to one over all treatment and outcome indicator pairs](goal). -/
lemma binaryMass_sum {X : Type*} (z : Candidate X) (x : X) :
    ∑ a : Bool, ∑ y : Bool, ENNReal.ofReal (binaryMass z x a y) = 1 := by
  have hinner (a : Bool) :
      (∑ y : Bool, ENNReal.ofReal (binaryMass z x a y)) =
        ENNReal.ofReal (bitMass (clipProbability (z.1 x)) a) := by
    simp only [Fintype.sum_bool]
    rw [← ENNReal.ofReal_add (binaryMass_nonneg z x a true)
      (binaryMass_nonneg z x a false)]
    congr 1
    simp only [binaryMass, bitMass, if_true, Bool.false_eq_true, if_false]
    ring
  simp only [hinner, Fintype.sum_bool, bitMass, if_true, Bool.false_eq_true, if_false]
  unfold clipProbability
  rw [← ENNReal.ofReal_add
    (le_min (le_max_right _ _) (by norm_num))
    (sub_nonneg.mpr (min_le_right _ _))]
  simp

/-- For [a candidate pair](hyp:z) whose [propensity and arm regressions are measurable](hyp:hz),
[its conditional treatment and outcome kernel assigns a probability measure to every covariate value](goal). -/
lemma binaryKernel_markov {X : Type*} [MeasurableSpace X] (z : Candidate X)
    (hz : measurablePair z) : IsMarkovKernel (binaryKernel z hz) := by
  constructor
  intro x
  apply isProbabilityMeasure_iff.mpr
  change binaryMeasure z x Set.univ = 1
  simpa only [binaryMeasure, Measure.finsetSum_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one] using
      binaryMass_sum z x
/-- Given [a covariate measure](hyp:PX) and [a candidate propensity and outcome regression pair](hyp:z),
the [observation law](goal) integrates the joint binary masses against the covariate
measure and records the outcome as the real number zero or one. -/
def observationLaw {X : Type*} [MeasurableSpace X] (PX : Measure X)
    (z : Candidate X) : Measure (Observation X) :=
  ∑ a : Bool, ∑ y : Bool,
    (PX.withDensity (fun x => ENNReal.ofReal (binaryMass z x a y))).map
      (fun x => (x,a, if y then (1 : ℝ) else 0))
/-- In [the specified covariate dimension](hyp:d), the [constant observation law](goal)
uses the uniform cube covariate measure and propensity and outcome regressions equal to one half. -/
def constantLaw (d : ℕ) : Measure (Observation (Cube d)) :=
  observationLaw (cubeMeasure d) (constantPair (Cube d))
/-- For [a probability measure on covariates](hyp:PX) and [a candidate pair](hyp:z)
with [measurable propensity and arm regressions](hyp:hz),
[the integrated observation law is a probability measure](goal). -/
lemma observationLaw_probability {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] (z : Candidate X)
    (hz : measurablePair z) : IsProbabilityMeasure (observationLaw PX z) := by
  apply isProbabilityMeasure_iff.mpr
  have hmap (a y : Bool) :
      Measurable (fun x : X => (x, a, if y then (1 : ℝ) else 0)) := by fun_prop
  simp only [observationLaw, Measure.finsetSum_apply,
    Measure.map_apply (hmap _ _) MeasurableSet.univ, Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hinner (a : Bool) := lintegral_finsetSum (μ := PX) Finset.univ
    (fun y _ => (binaryMass_measurable z hz a y).ennreal_ofReal)
  simp_rw [← hinner]
  rw [← lintegral_finsetSum Finset.univ (fun a _ => by fun_prop)]
  simp only [binaryMass_sum, lintegral_const, measure_univ, mul_one]
/-- Under [a covariate measure](hyp:PX), suppose [two candidate pairs](hyp:z,z')
have [measurable propensity and arm regressions](hyp:hz,hz'),
[their propensities agree almost everywhere](hyp:hm), and
[their outcome regressions agree almost everywhere in each arm](hyp:hg).
Then [their observation laws are equal](goal). -/
lemma observationLaw_congr_ae {X : Type*} [MeasurableSpace X] (PX : Measure X)
    (z z' : Candidate X) (hz : measurablePair z) (hz' : measurablePair z')
    (hm : z.1 =ᵐ[PX] z'.1) (hg : ∀ a, z.2 a =ᵐ[PX] z'.2 a) :
    observationLaw PX z = observationLaw PX z' := by
  unfold observationLaw
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro y hy
  congr 1
  apply withDensity_congr_ae
  filter_upwards [hm, hg a] with x hx hax
  simp only [binaryMass, hx, hax]
/-- In [the specified covariate dimension](hyp:d), the [reference margin assumption](goal)
for [a covariate measure](hyp:PX), [a margin](hyp:c), and [a reference pair](hyp:ref)
requires [a positive margin](step:1), [a margin below one quarter](step:2),
[reference propensity between twice the margin and one minus twice the margin almost everywhere](step:3),
and [the same bounds for both reference outcome regressions almost everywhere](step:4). -/
def assumption_estimator_bounded (PX : Measure (Cube d)) (c : ℝ)
    (ref : Candidate (Cube d)) : Prop :=
  0 < c ∧ c < 1/4 ∧
  (∀ᵐ x ∂PX, 2*c ≤ ref.1 x ∧ ref.1 x ≤ 1-2*c) ∧
  (∀ a, ∀ᵐ x ∂PX, 2*c ≤ ref.2 a x ∧ ref.2 a x ≤ 1-2*c)
/-- In [the specified covariate dimension](hyp:d), the [local candidate class](goal)
with [norm exponent](hyp:r), [margin](hyp:c), [outcome regression radius](hyp:epsilonG),
[propensity radius](hyp:epsilonM), and [reference pair](hyp:ref) contains
[measurable candidate pairs with positive exponent, margin strictly between zero and one quarter,
nonnegative radii, armwise outcome and propensity deviations within their respective population
norm radii, and propensity and both outcome regressions between the margin and one minus the
margin almost everywhere under the uniform cube measure](step:1). -/
structure local_set_2 (r : ℝ≥0∞) (c epsilonG epsilonM : ℝ)
    (ref : Candidate (Cube d)) where
  pair : {z : Candidate (Cube d) //
    0 < r ∧
    0 < c ∧ c < 1/4 ∧
    0 ≤ epsilonG ∧ 0 ≤ epsilonM ∧
    measurablePair z ∧
    (∀ a, normBound (cubeMeasure d) r (fun x => z.2 a x-ref.2 a x) epsilonG) ∧
    normBound (cubeMeasure d) r (fun x => z.1 x-ref.1 x) epsilonM ∧
    (∀ᵐ x ∂cubeMeasure d, c ≤ z.1 x ∧ z.1 x ≤ 1-c) ∧
    (∀ a, ∀ᵐ x ∂cubeMeasure d, c ≤ z.2 a x ∧ z.2 a x ≤ 1-c)}
/-- In [the specified covariate dimension](hyp:d), a [reference family satisfying the margin assumption](goal)
at [a margin](hyp:c) is [a family containing the constant pair](hyp:C) for which
[every member has propensity and both outcome regressions between twice the margin and one
minus twice the margin almost everywhere, with the margin strictly between zero and one quarter](step:1). -/
structure reference_family (c : ℝ)
    (C : {C : Set (Candidate (Cube d)) // constantPair (Cube d) ∈ C}) : Prop where
  margins : ∀ ref ∈ C.1, assumption_estimator_bounded (cubeMeasure d) c ref
/-- For [a measure](hyp:P), [a real quantile level](hyp:u), and [a real-valued variable](hyp:W),
the [extended-real quantile](goal) is the infimum of all real thresholds whose lower-tail
measure is at least the level after truncating negative levels to zero. -/
def quantile {X : Type*} [MeasurableSpace X] (P : Measure X) (u : ℝ)
    (W : X → ℝ) : EReal :=
  sInf ((fun t : ℝ => (t : EReal)) '' {t | ENNReal.ofReal u ≤ P {x | W x ≤ t}})
/-- For [a measure](hyp:P), [a quantile level in the closed unit interval](hyp:u),
and [a real-valued variable](hyp:W), the [source quantile](goal) is the extended-real
infimum of real thresholds whose lower-tail measure is at least that level. -/
def sourceQuantile {X : Type*} [MeasurableSpace X] (P : Measure X)
    (u : Set.Icc (0 : ℝ) 1) (W : X → ℝ) : EReal :=
  quantile P u.1 W
/-- For [a measure](hyp:P), [a real quantile level](hyp:u), and [a real-valued variable](hyp:W),
the [nonnegative quantile](goal) converts the extended-real generalized inverse to an
extended nonnegative value, sending negative values to zero and positive infinity to infinity. -/
def nonnegativeQuantile {X : Type*} [MeasurableSpace X] (P : Measure X) (u : ℝ)
    (W : X → ℝ) : ℝ≥0∞ := (quantile P u W).toENNReal
/-- For [a covariate dimension](hyp:d) and [a sample size](hyp:n), an
[estimation procedure](goal) is a measurable map from samples to square-integrable
functions under the uniform cube measure. -/
abbrev Procedure (d n : ℕ) := {f : Sample (Cube d) n → L2 (cubeMeasure d) // Measurable f}
/-- For [a covariate measure](hyp:PX) and [two outcome regression functions](hyp:g),
the [candidate treatment effect target](goal) is their treated-minus-control difference
as a square-integrable function when that difference is square-integrable, and zero otherwise. -/
def candidateTargetGeneral {X : Type*} [MeasurableSpace X] (PX : Measure X) (g : Bool → X → ℝ) : L2 PX :=
  if h : MemLp (fun x => g true x-g false x) 2 PX then h.toLp _ else 0
/-- In [the specified covariate dimension](hyp:d), the [treatment effect target](goal)
of [a candidate pair](hyp:z) is its treated-minus-control outcome regression difference
under the uniform cube measure, with zero used if the difference is not square-integrable. -/
def candidateTarget (z : Candidate (Cube d)) : L2 (cubeMeasure d) :=
  candidateTargetGeneral (cubeMeasure d) z.2
/-- In [the specified covariate dimension](hyp:d), the [local minimax quantile risk](goal)
for [sample size](hyp:n), [tail probability](hyp:gamma), [norm exponent](hyp:r),
[margin](hyp:c), [outcome regression radius](hyp:epsilonG), [propensity radius](hyp:epsilonM),
[reference pair](hyp:ref), and [metric projection](hyp:proj) is the infimum over measurable
procedures of the worst-case nonnegative quantile, at one minus the tail probability,
of the norm of the difference between the projected estimate and projected treatment effect
target, over candidates in the local class and samples from their observation laws. -/
def local_minimax_risk (n : ℕ) (gamma : ℝ) (r : ℝ≥0∞) (c epsilonG epsilonM : ℝ)
    (ref : Candidate (Cube d)) (proj : MetricProjection (cubeMeasure d)) : ℝ≥0∞ :=
  ⨅ T : Procedure d n, ⨆ z : local_set_2 r c epsilonG epsilonM ref,
    nonnegativeQuantile (sampleLaw (observationLaw (cubeMeasure d) z.pair.1) n)
      (1-gamma) (fun s => ‖proj (T.1 s)-proj (candidateTarget z.pair.1)‖)
/-- For [a covariate dimension](hyp:d) and [a sample size](hyp:n), a
[reference-aware estimation procedure](goal) maps a reference pair and a sample to
a square-integrable function, measurably in the sample for every fixed reference pair. -/
abbrev ReferenceProcedure (d n : ℕ) :=
  {f : Candidate (Cube d) → Sample (Cube d) n → L2 (cubeMeasure d) // ∀ ref, Measurable (f ref)}
/-- In [the specified covariate dimension](hyp:d), the [risk](goal) of
[a reference-aware procedure](hyp:T) for [sample size](hyp:n), [tail probability](hyp:gamma),
[norm exponent](hyp:r), [margin](hyp:c), [outcome regression radius](hyp:epsilonG),
[propensity radius](hyp:epsilonM), [reference family](hyp:C), and [metric projection](hyp:proj)
is the supremum over references in the family and candidates in their local classes of the
nonnegative quantile, at one minus the tail probability, of the norm of the difference
between projected estimate and projected treatment effect target under the candidate's sample law. -/
def procedureRisk (n : ℕ) (gamma : ℝ) (r : ℝ≥0∞) (c epsilonG epsilonM : ℝ)
    (C : Set (Candidate (Cube d))) (proj : MetricProjection (cubeMeasure d))
    (T : ReferenceProcedure d n) : ℝ≥0∞ :=
  ⨆ ref ∈ C, ⨆ z : local_set_2 r c epsilonG epsilonM ref,
    nonnegativeQuantile (sampleLaw (observationLaw (cubeMeasure d) z.pair.1) n)
      (1-gamma) (fun s => ‖proj (T.1 ref s)-proj (candidateTarget z.pair.1)‖)
/-- In [the specified covariate dimension](hyp:d), the [global minimax risk for reference-aware procedures](goal)
at [sample size](hyp:n), [tail probability](hyp:gamma), [norm exponent](hyp:r),
[margin](hyp:c), [outcome regression radius](hyp:epsilonG), [propensity radius](hyp:epsilonM),
[reference family](hyp:C), and [metric projection](hyp:proj) is the infimum over
reference-aware procedures of their worst-case quantile risk across references in the family
and candidates in the corresponding local classes. -/
def sa_global_risk (n : ℕ) (gamma : ℝ) (r : ℝ≥0∞) (c epsilonG epsilonM : ℝ)
    (C : Set (Candidate (Cube d))) (proj : MetricProjection (cubeMeasure d)) : ℝ≥0∞ :=
  ⨅ T : ReferenceProcedure d n, procedureRisk n gamma r c epsilonG epsilonM C proj T
/-- In [the specified covariate dimension](hyp:d), the [lower-bound perturbation constraints](goal)
for [norm exponent](hyp:r), [margin](hyp:c), [outcome regression radius](hyp:epsilonG),
[propensity radius](hyp:epsilonM), [a propensity perturbation](hyp:u), and
[an outcome perturbation](hyp:v) require [exponent at least two](step:1),
[measurability of the propensity perturbation](step:2),
[measurability of the outcome perturbation](step:3),
[propensity perturbation population norm at most half the propensity radius](step:4),
[propensity perturbation essential supremum norm at most one quarter of the margin](step:5),
[outcome perturbation population norm at most half the outcome regression radius](step:6),
and [outcome perturbation essential supremum norm at most one eighth of the margin](step:7),
with all norms taken under the uniform cube measure. -/
def assumption_lr_lower_constraints (r : ℝ≥0∞) (c epsilonG epsilonM : ℝ)
    (u v : Cube d → ℝ) : Prop :=
  2 ≤ r ∧ Measurable u ∧ Measurable v ∧
  normBound (cubeMeasure d) r u (epsilonM/2) ∧
  normBound (cubeMeasure d) ⊤ u (c/4) ∧
  normBound (cubeMeasure d) r v (epsilonG/2) ∧
  normBound (cubeMeasure d) ⊤ v (c/8)
/-- For [a natural number of cells](hyp:N) and [any natural index](hyp:a),
if [there is at least one cell](hyp:hN), then
[the smaller of the index and one less than the cell count is strictly below the cell count](goal). -/
lemma cellIndex_valid (N a : ℕ) (hN : 1 ≤ N) : min a (N-1) < N := by
  exact lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN (by decide))
/-- For [a covariate dimension](hyp:d) and [a number of cells](hyp:N), with
[at least one covariate](hyp:hd) and [at least one cell](hyp:hN), the
[cell index](goal) of [a cube point](hyp:x) is the integer part of the first
coordinate times the cell count, capped at one less than that count. -/
def cellIndex (d N : ℕ) (hd : 1 ≤ d) (hN : 1 ≤ N) (x : Cube d) : Fin N :=
  ⟨min (⌊(N : ℝ) * (x ⟨0,hd⟩ : ℝ)⌋₊) (N-1), cellIndex_valid N _ hN⟩
/-- For [a covariate dimension](hyp:d) and [a number of cells](hyp:N), with
[at least one covariate](hyp:hd) and [at least one cell](hyp:hN), the
[cell](goal) with [a specified index](hyp:j) consists of cube points whose
first-coordinate cell index equals that index. -/
def cell (d N : ℕ) (hd : 1 ≤ d) (hN : 1 ≤ N) (j : Fin N) : Set (Cube d) :=
  {x | cellIndex d N hd hN x = j}
/-- The [sign](goal) associated with [a Boolean value](hyp:a) is one for true
and minus one for false. -/
def sign (a : Bool) : ℝ := if a then 1 else -1
/-- In [the specified covariate dimension](hyp:d), for [a number of cells](hyp:N),
[at least one covariate](hyp:hd), [at least one cell](hyp:hN), and
[a Boolean assignment to the cells](hyp:lam), the [cellwise sign](goal) at
[a cube point](hyp:x) is one or minus one according to the Boolean assigned to
its first-coordinate cell. -/
def cellSign (N : ℕ) (hd : 1 ≤ d) (hN : 1 ≤ N) (lam : Fin N → Bool) (x : Cube d) : ℝ :=
  sign (lam (cellIndex d N hd hN x))
/-- In [the specified covariate dimension](hyp:d), [a propensity perturbation](hyp:u),
[an outcome perturbation](hyp:v), and [a covariate-dependent multiplier](hyp:delta)
define a [candidate pair](goal): the propensity is one half plus the propensity
perturbation times the multiplier, and each outcome regression is one half plus
the outcome perturbation times the multiplier times a factor equal to one half
minus the propensity perturbation times the multiplier in the treated arm, or
one half plus that product in the control arm. -/
def perturbationPair (u v delta : Cube d → ℝ) : Candidate (Cube d) :=
  (fun x => 1/2+u x*delta x,
   fun a x => 1/2+(1/2+(if a then -1 else 1)*u x*delta x)*v x*delta x)
/-- In [the specified covariate dimension](hyp:d), an [equal-mass partition](goal)
with [a number of cells](hyp:N) and [an assignment of each cube point to a cell](hyp:cellOf)
requires [the assignment to be measurable](step:1) and
[every cell to have uniform cube measure equal to the reciprocal of the cell count](step:2). -/
def equalMassPartition (N : ℕ) (cellOf : Cube d → Fin N) : Prop :=
  Measurable cellOf ∧
  ∀ j : Fin N, cubeMeasure d {x | cellOf x = j} = (N : ℝ≥0∞)⁻¹
/-- For [a number of cells](hyp:N), if [there is at least one covariate](hyp:hd)
and [at least one cell](hyp:hN), then
[the first-coordinate cell assignment is measurable and every cell has uniform cube measure equal to the reciprocal of the cell count](goal). -/
lemma firstCoordinate_equalMass (N : ℕ) (hd : 1 ≤ d) (hN : 1 ≤ N) :
    equalMassPartition N (cellIndex d N hd hN) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let idx : unitInterval → Fin N := fun t =>
    ⟨min (⌊(N : ℝ)*(t : ℝ)⌋₊) (N-1), cellIndex_valid N _ hN⟩
  have hm : Measurable idx := by
    exact (measurable_of_countable (fun a : ℕ =>
      (⟨min a (N-1), cellIndex_valid N a hN⟩ : Fin N))).comp
        (measurable_const.mul measurable_subtype_coe).nat_floor
  have hp : MeasurePreserving (fun x : Cube d => x ⟨0, hd⟩)
      (cubeMeasure d) (volume : Measure unitInterval) :=
    measurePreserving_eval (fun _ : Fin d => (volume : Measure unitInterval)) ⟨0, hd⟩
  refine ⟨hm.comp hp.measurable, ?_⟩
  intro j
  let a : unitInterval := ⟨(j : ℝ)/N, by positivity,
    (div_le_one hNr).mpr (by exact_mod_cast j.isLt.le)⟩
  let b : unitInterval := ⟨((j : ℝ)+1)/N, by positivity,
    (div_le_one hNr).mpr (by exact_mod_cast Nat.succ_le_of_lt j.isLt)⟩
  have hae : ∀ᵐ t : unitInterval ∂volume, t ≠ 1 := volume.ae_ne 1
  have heq : {t : unitInterval | idx t = j} =ᵐ[volume] Set.Ico a b := by
    filter_upwards [hae] with t ht
    have htlt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (by
      intro he
      apply ht
      exact Subtype.ext he)
    have hprod : 0 ≤ (N : ℝ)*(t : ℝ) := mul_nonneg hNr.le t.2.1
    have hfloor : ⌊(N : ℝ)*(t : ℝ)⌋₊ < N :=
      (Nat.floor_lt hprod).mpr (by nlinarith)
    have hmin : min ⌊(N : ℝ)*(t : ℝ)⌋₊ (N-1) = ⌊(N : ℝ)*(t : ℝ)⌋₊ :=
      min_eq_left (by omega)
    apply propext
    change (idx t = j) ↔ (a ≤ t ∧ t < b)
    rw [Fin.ext_iff]
    change min ⌊(N : ℝ)*(t : ℝ)⌋₊ (N-1) = j.val ↔ _
    rw [hmin, Nat.floor_eq_iff hprod]
    change ((j : ℝ) ≤ (N : ℝ)*(t : ℝ) ∧ (N : ℝ)*(t : ℝ) < (j : ℝ)+1) ↔
      ((j : ℝ)/N ≤ (t : ℝ) ∧ (t : ℝ) < ((j : ℝ)+1)/N)
    rw [div_le_iff₀ hNr, lt_div_iff₀ hNr]
    simp only [mul_comm]
  calc
    cubeMeasure d {x | cellIndex d N hd hN x = j} =
        volume {t : unitInterval | idx t = j} :=
      hp.measure_preimage (hm (measurableSet_singleton j)).nullMeasurableSet
    _ = volume (Set.Ico a b) := measure_congr heq
    _ = ENNReal.ofReal (1/(N : ℝ)) := by
      rw [unitInterval.volume_Ico]
      congr 1
      change ((j : ℝ)+1)/N - (j : ℝ)/N = 1/N
      ring
    _ = (N : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos hNr]
      simp

/-- In [the specified covariate dimension](hyp:d), given
[an assignment of cube points to cells](hyp:cellOf) and [a Boolean assignment to the cells](hyp:lam),
the [partition sign](goal) at [a cube point](hyp:x) is one if its assigned cell
has Boolean value true, and minus one otherwise. -/
def partitionSign {N : ℕ} (cellOf : Cube d → Fin N)
    (lam : Fin N → Bool)
    (x : Cube d) : ℝ :=
  sign (lam (cellOf x))
/-- In [the covariate dimension](hyp:d), for [a margin](hyp:c),
[propensity and outcome perturbations](hyp:u,v), and [a number of cells](hyp:N),
with [at least one covariate](hyp:hd) and [at least one cell](hyp:hN), the
[constructed candidate pair](goal) caps the perturbations at one quarter and one eighth
of the margin, respectively, and applies the signs given by [a Boolean assignment to cells](hyp:lam)
through [an assignment of covariate points to cells](hyp:cellOf)
that [is measurable and gives every cell equal uniform cube measure](hyp:hpartition). -/
def cate_main_construction (c : ℝ) (u v : Cube d → ℝ) (N : ℕ)
    (hd : 1 ≤ d) (hN : 1 ≤ N) (cellOf : Cube d → Fin N)
    (hpartition : equalMassPartition N cellOf) (lam : Fin N → Bool) : Candidate (Cube d) :=
  perturbationPair (capped (c/4) u) (capped (c/8) v) (partitionSign cellOf lam)
/-- In [the covariate dimension](hyp:d), for [a population norm exponent](hyp:r),
[a margin](hyp:c), [outcome and propensity radii](hyp:eg,em),
[a positive margin](hyp:hc) [below one quarter](hyp:hc1), and
[propensity and outcome perturbations](hyp:u,v) satisfying
[an exponent at least two, measurability of both perturbations, population norms at most
half their respective radii, and essential supremum norms at most one quarter of the
margin for propensity and one eighth for outcomes](hyp:hconstraints),
the [admissible candidate pair](goal) uses those perturbations capped at one quarter
and one eighth of the margin. It applies [Boolean cell signs](hyp:lam) on
[a number of cells](hyp:N), with [at least one covariate](hyp:hd),
[at least one cell](hyp:hN), and [a covariate-to-cell assignment](hyp:cellOf)
that [is measurable and gives each cell equal uniform cube measure](hyp:hpartition). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
def admissible_cate_main_construction (r : ℝ≥0∞) (c eg em : ℝ)
    (hc : 0 < c) (hc1 : c < 1/4) (u v : Cube d → ℝ)
    (hconstraints : assumption_lr_lower_constraints r c eg em u v)
    (N : ℕ) (hd : 1 ≤ d) (hN : 1 ≤ N) (cellOf : Cube d → Fin N)
    (hpartition : equalMassPartition N cellOf) (lam : Fin N → Bool) : Candidate (Cube d) :=
  cate_main_construction c u v N hd hN cellOf hpartition lam
/-- Given a margin that [is positive](hyp:hc) and [less than one quarter](hyp:hc1),
[at least one covariate](hyp:hd), [at least one cell](hyp:hN), and
[a measurable cell assignment with equal uniform cube masses](hyp:hpartition),
[the constructed propensity and both outcome regressions lie in the closed unit interval
at every covariate point](goal). -/
lemma cate_main_construction_range (c : ℝ) (hc : 0 < c) (hc1 : c < 1/4)
    (u v : Cube d → ℝ) (N : ℕ) (hd : 1 ≤ d) (hN : 1 ≤ N)
    (cellOf : Cube d → Fin N) (hpartition : equalMassPartition N cellOf)
    (lam : Fin N → Bool) :
    ∀ x, (cate_main_construction c u v N hd hN cellOf hpartition lam).1 x ∈ Set.Icc 0 1 ∧
      ∀ a, (cate_main_construction c u v N hd hN cellOf hpartition lam).2 a x ∈ Set.Icc 0 1 := by
  intro x
  have hu := capped_bounds (c/4) (by positivity) u x
  have hv := capped_bounds (c/8) (by positivity) v x
  have hs : |partitionSign cellOf lam x| = 1 := by
    unfold partitionSign sign
    cases lam (cellOf x) <;> norm_num
  have hud : |capped (c/4) u x * partitionSign cellOf lam x| ≤ c/4 := by
    simpa only [abs_mul, hs, mul_one] using hu
  have hvd : |capped (c/8) v x * partitionSign cellOf lam x| ≤ c/8 := by
    simpa only [abs_mul, hs, mul_one] using hv
  change (1/2+capped (c/4) u x*partitionSign cellOf lam x) ∈ Set.Icc 0 1 ∧ _
  refine ⟨?_, ?_⟩
  · rcases abs_le.mp hud with ⟨hl, hh⟩
    constructor <;> linarith
  · intro a
    have hf : |1/2+(if a then -1 else 1)*capped (c/4) u x*
        partitionSign cellOf lam x| ≤ 1 := by
      rcases abs_le.mp hud with ⟨hl, hh⟩
      cases a <;> simp only [Bool.false_eq_true, eq_self, ite_true, ite_false,
        one_mul, neg_one_mul, neg_mul] <;> apply abs_le.mpr <;>
        constructor <;> linarith
    have hp := mul_le_mul hf hvd (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    rw [← abs_mul] at hp
    have hp' : |(1/2+(if a then -1 else 1)*capped (c/4) u x*
        partitionSign cellOf lam x)*capped (c/8) v x*partitionSign cellOf lam x| ≤ c/8 := by
      simpa only [mul_assoc, one_mul] using hp
    rcases abs_le.mp hp' with ⟨hl, hh⟩
    change 0 ≤ 1/2+_ ∧ 1/2+_ ≤ 1
    constructor <;> linarith
-- keep: Retain the explicit first-coordinate realization of the generic partition experiment as a checked source construction.
/-- In [the covariate dimension](hyp:d), for [a margin](hyp:c),
[propensity and outcome perturbations](hyp:u,v), [a number of cells](hyp:N),
[at least one covariate](hyp:hd), [at least one cell](hyp:hN), and
[a Boolean assignment to cells](hyp:lam), the [first-coordinate candidate pair](goal)
uses the capped perturbations and the signs of the equal-width cells along the first coordinate. -/
def firstCoordinateConstruction (c : ℝ) (u v : Cube d → ℝ) (N : ℕ)
    (hd : 1 ≤ d) (hN : 1 ≤ N) (lam : Fin N → Bool) : Candidate (Cube d) :=
  cate_main_construction c u v N hd hN (cellIndex d N hd hN)
    (firstCoordinate_equalMass N hd hN) lam
/-- For [nuisance norm exponent r](hyp:r), if [the margin is positive](hyp:hc), [the exponent is at least two, both perturbations
are measurable, their population norms are at most half their respective radii, and their
essential supremum norms are at most one quarter of the margin for propensity and one eighth
for outcomes](hyp:h), [there is at least one covariate](hyp:hd),
[there is at least one cell](hyp:hN), and [the cell assignment is measurable with equal
uniform cube masses](hyp:hpartition), then [capping preserves both perturbations' population
norms at every exponent, preserves twice their product almost everywhere and its population
L2 norm, and leaves the constructed observation law equal to the law using uncapped
perturbations with the same cell signs](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma perturbation_representative_bridge (r : ℝ≥0∞) (c eg em : ℝ)
    (hc : 0 < c) (u v : Cube d → ℝ)
    (h : assumption_lr_lower_constraints r c eg em u v)
    (N : ℕ) (hd : 1 ≤ d) (hN : 1 ≤ N) (cellOf : Cube d → Fin N)
    (hpartition : equalMassPartition N cellOf) (lam : Fin N → Bool) :
    (∀ s : ℝ≥0∞, eLpNorm (capped (c/4) u) s (cubeMeasure d) = eLpNorm u s (cubeMeasure d)) ∧
    (∀ s : ℝ≥0∞, eLpNorm (capped (c/8) v) s (cubeMeasure d) = eLpNorm v s (cubeMeasure d)) ∧
    (fun x => 2*capped (c/4) u x*capped (c/8) v x) =ᵐ[cubeMeasure d]
      (fun x => 2*u x*v x) ∧
    eLpNorm (fun x => 2*capped (c/4) u x*capped (c/8) v x) 2 (cubeMeasure d) =
      eLpNorm (fun x => 2*u x*v x) 2 (cubeMeasure d) ∧
    observationLaw (cubeMeasure d) (cate_main_construction c u v N hd hN cellOf hpartition lam) =
      observationLaw (cubeMeasure d) (perturbationPair u v (partitionSign cellOf lam)) := by
  have hu := h.2.2.2.2.1
  have hv := h.2.2.2.2.2.2
  have hcu := capped_ae (cubeMeasure d) (c/4) (by positivity) u hu
  have hcv := capped_ae (cubeMeasure d) (c/8) (by positivity) v hv
  obtain ⟨hprod, hnorm⟩ := capped_product (cubeMeasure d) (c/4) (c/8)
    (by positivity) (by positivity) u v hu hv
  refine ⟨capped_eLpNorm _ _ (by positivity) u hu,
    capped_eLpNorm _ _ (by positivity) v hv, hprod, hnorm, ?_⟩
  have hmu : Measurable u := h.2.1
  have hmv : Measurable v := h.2.2.1
  have hs : Measurable (partitionSign cellOf lam) := by
    exact (measurable_of_finite (fun j => sign (lam j))).comp hpartition.1
  have hmeas (u v delta : Cube d → ℝ) (hu : Measurable u) (hv : Measurable v)
      (hdelta : Measurable delta) : measurablePair (perturbationPair u v delta) := by
    constructor
    · dsimp only [perturbationPair]
      fun_prop
    · intro a
      dsimp only [perturbationPair]
      fun_prop
  have hraw := hmeas u v (partitionSign cellOf lam) h.2.1 h.2.2.1 hs
  have hcap := hmeas (capped (c/4) u) (capped (c/8) v)
    (partitionSign cellOf lam) (by fun_prop) (by fun_prop) hs
  apply observationLaw_congr_ae _ _ _ hcap hraw
  · filter_upwards [hcu] with x hx
    simp only [cate_main_construction, perturbationPair, hx]
  · intro a
    filter_upwards [hcu, hcv] with x hx hy
    simp only [cate_main_construction, perturbationPair, hx, hy]
/-- In [the covariate dimension](hyp:d), for [a margin](hyp:c),
[propensity and outcome perturbations](hyp:u,v), [a number of cells](hyp:N),
[at least one covariate](hyp:hd), [at least one cell](hyp:hN), and
[a covariate-to-cell assignment](hyp:cellOf) that [is measurable with equal uniform
cube masses](hyp:hpartition), the [pointwise binary mass assumption](goal) requires
that, for every assignment of signs, covariate point, treatment, and outcome,
[the capped construction's conditional mass equals the product of its treatment and
conditional outcome Bernoulli masses without clipping their probabilities](step:1). -/
def assumption_pin_11 (c : ℝ) (u v : Cube d → ℝ) (N : ℕ)
    (hd : 1 ≤ d) (hN : 1 ≤ N) (cellOf : Cube d → Fin N)
    (hpartition : equalMassPartition N cellOf) : Prop :=
  ∀ lam x a y, let z := cate_main_construction c u v N hd hN cellOf hpartition lam
    binaryMeasure z x {(a,y)} = ENNReal.ofReal (bitMass (z.1 x) a * bitMass (z.2 a x) y)
/-- With [at least one covariate](hyp:hd), [at least one cell](hyp:hN), and
[a measurable cell assignment with equal uniform cube masses](hyp:hpartition),
[the constructed treated-minus-control outcome regression equals minus twice the product
of the propensity perturbation capped at one quarter of the margin and the outcome
perturbation capped at one eighth of the margin, at every covariate point](goal). -/
lemma common_cate (c : ℝ) (u v : Cube d → ℝ) (N : ℕ)
    (hd : 1 ≤ d) (hN : 1 ≤ N) (cellOf : Cube d → Fin N)
    (hpartition : equalMassPartition N cellOf) (lam : Fin N → Bool) :
    ∀ x, (cate_main_construction c u v N hd hN cellOf hpartition lam).2 true x -
      (cate_main_construction c u v N hd hN cellOf hpartition lam).2 false x =
        -2*capped (c/4) u x*capped (c/8) v x := by
  intro x
  unfold cate_main_construction perturbationPair partitionSign
  dsimp only
  cases hs : lam (cellOf x) <;> simp only [hs, sign, Bool.false_eq_true, if_false, if_true] <;> ring

/-- For [nuisance norm exponent r](hyp:r), if [the margin is positive](hyp:hc) and [the exponent is at least two, both perturbations
are measurable, their population norms are at most half their respective radii, and their
essential supremum norms are at most one quarter of the margin for propensity and one eighth
for outcomes](hyp:h),
[the treatment effect target obtained from twice the product of the capped perturbations
equals the target obtained from twice their uncapped product in population L2](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma capped_product_L2 (r : ℝ≥0∞) (c eg em : ℝ) (hc : 0 < c) (u v : Cube d → ℝ)
    (h : assumption_lr_lower_constraints r c eg em u v) :
    candidateTargetGeneral (cubeMeasure d) (fun a x => if a then 2*capped (c/4) u x*capped (c/8) v x else 0) =
      candidateTargetGeneral (cubeMeasure d) (fun a x => if a then 2*u x*v x else 0) := by
  have heq := (capped_product (cubeMeasure d) (c/4) (c/8)
    (by positivity) (by positivity) u v h.2.2.2.2.1 h.2.2.2.2.2.2).1
  simp only [candidateTargetGeneral, Bool.false_eq_true, eq_self, ite_true, ite_false, sub_zero]
  split_ifs with hcap hraw hraw
  · exact hcap.toLp_congr hraw heq
  · exact False.elim (hraw ((memLp_congr_ae heq).mp hcap))
  · exact False.elim (hcap ((memLp_congr_ae heq).mpr hraw))
  · rfl
/-- In [the covariate dimension](hyp:d), the [constant-reference local class](goal)
at [a population norm exponent](hyp:r), [a margin](hyp:c), and
[outcome and propensity radii](hyp:eg,em) consists of the local candidates around
the reference pair whose propensity and both outcome regressions are one half. -/
abbrev constantLocalClass (r : ℝ≥0∞) (c eg em : ℝ) := local_set_2 r c eg em (constantPair (Cube d))
/-- In [the covariate dimension](hyp:d), the [constant-reference population L2 local class](goal)
at [a margin](hyp:c) and [outcome and propensity radii](hyp:eg,em) is the local class
with exponent two around the pair whose propensity and both outcome regressions are one half. -/
abbrev constantLocalClassL2 (c eg em : ℝ) := constantLocalClass (d := d) 2 c eg em
/-- In [the covariate dimension](hyp:d), the [global minimax risk under population L2
nuisance control](goal) for [a sample size](hyp:n), [a tail probability](hyp:gamma),
[a margin](hyp:c), [outcome and propensity radii](hyp:eg,em),
[a reference family](hyp:C), and [a metric projection](hyp:proj) is the global
minimax quantile risk for reference-aware procedures with norm exponent two. -/
def sa_global_risk_l2 (n : ℕ) (gamma c eg em : ℝ) (C : Set (Candidate (Cube d)))
    (proj : MetricProjection (cubeMeasure d)) : ℝ≥0∞ := sa_global_risk n gamma 2 c eg em C proj

/-- [For every sample size, there exists a measurable procedure taking samples to
population L2 treatment effect estimates](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma procedure_nonempty (n : ℕ) : Nonempty (Procedure d n) := by
  exact ⟨⟨fun _ => 0, by fun_prop⟩⟩
/-- [For every sample size, there exists a reference-aware procedure taking each
reference pair and sample to a population L2 estimate, measurably in the sample](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma referenceProcedure_nonempty (n : ℕ) : Nonempty (ReferenceProcedure d n) := by
  exact ⟨⟨fun _ _ => 0, fun _ => by fun_prop⟩⟩
/-- For [population norm exponent r](hyp:r), if [the population norm exponent is positive](hyp:hr),
[the outcome radius is nonnegative](hyp:heg), [the propensity radius is nonnegative](hyp:hem),
[the reference propensity and both outcome regressions are measurable](hyp:href), and
[the margin is positive and below one quarter and all reference functions lie between
twice the margin and one minus twice the margin almost everywhere](hyp:hmargins),
then [the local candidate class around that reference is nonempty](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma local_set_nonempty_of_reference (r : ℝ≥0∞) (c eg em : ℝ) (hr : 0 < r)
    (heg : 0 ≤ eg) (hem : 0 ≤ em) (ref : Candidate (Cube d))
    (href : measurablePair ref) (hmargins : assumption_estimator_bounded (cubeMeasure d) c ref) :
    Nonempty (local_set_2 r c eg em ref) := by
  refine ⟨⟨⟨ref, hr, hmargins.1, hmargins.2.1, heg, hem, href, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro a
    simp [normBound]
  · simp [normBound]
  · filter_upwards [hmargins.2.2.1] with x hx
    constructor <;> linarith [hmargins.1]
  · intro a
    filter_upwards [hmargins.2.2.2 a] with x hx
    constructor <;> linarith [hmargins.1]
end
end Papers.CateLrNov22.Prior
