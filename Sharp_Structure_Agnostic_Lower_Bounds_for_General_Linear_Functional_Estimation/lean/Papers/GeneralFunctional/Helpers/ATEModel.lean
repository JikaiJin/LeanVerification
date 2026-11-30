module

public import Papers.GeneralFunctional.Helpers.MeasureModel
public import Papers.GeneralFunctional.BinaryProbabilityComponents
public import Papers.GeneralFunctional.Helpers.Risk
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Uniform

/-!
# Binary ATE laws and nuisance neighborhoods

The lower-bound covariates live on the unit cube and have its fixed uniform
law. The single-observation Bernoulli density determines the sampling law.
The upper-bound score can also be evaluated on arbitrary covariates and real
responses. No causal identification is built into the observed-data score.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional

/-- For [the dimension `K`](hyp:K), [Define the K-dimensional unit cube as real coordinate vectors whose every coordinate lies in the closed unit interval](goal).

The covariate support in the single-sample binary ATE experiment. -/
-- @realizes \gX(unit cube covariate support)
-- @realizes X(finite-dimensional cube covariate carrier)
abbrev AteCube (K : ℕ) := {x : Fin K → ℝ // ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

/-- Assume [the natural-number parameter `K`](hyp:K). Then [The fixed product Lebesgue probability reference, transported to the cube](goal). -/
noncomputable def ateCubeReference (K : ℕ) : Measure (AteCube K) :=
  (Measure.pi (fun _ : Fin K => volume.restrict (Set.Icc (0 : ℝ) 1))).comap Subtype.val

/-- For [the propensity function `m`](hyp:m), [the arm-regression function `g`](hyp:g), [the observation evaluation point `o`](hyp:o), define [the Bernoulli treatment-cell probability from m multiplied by the Bernoulli outcome-cell probability from g in the observed arm](goal).

The exact four-cell density, with no trimming or renormalization. -/
def ateBinaryDensity {X : Type*} (m : X → ℝ) (g : Bool → X → ℝ)
    (o : (X × Bool) × Bool) : ℝ :=
  (if o.1.2 then m o.1.1 else 1 - m o.1.1) *
    (if o.2 then g o.1.2 o.1.1 else 1 - g o.1.2 o.1.1)

/-- For [the candidate propensity `m`](hyp:m), [the candidate arm regressions `g`](hyp:g), define [measurability of the propensity and each arm regression and their pointwise ranges in the closed unit interval](goal).

Admissible Bernoulli nuisance pairs. They carry only measurability and
probability ranges, with no overlap margin imposed on candidates. -/
def IsAteNuisancePair {X : Type*} [MeasurableSpace X]
    (m : X → ℝ) (g : Bool → X → ℝ) : Prop :=
  Measurable m ∧ (∀ d, Measurable (g d)) ∧
    (∀ x, 0 ≤ m x ∧ m x ≤ 1) ∧ (∀ d x, 0 ≤ g d x ∧ g d x ≤ 1)

/-- [Weighting the covariate probability law times the two binary counting measures by the literal Bernoulli density gives a probability measure](goal).

The conclusion in notation is `IsProbabilityMeasure ((((↑PX).prod Measure.count).prod Measure.count).withDensity fun o => ENNReal.ofReal (ateBinaryDensity m g o))`. -/
lemma ateBinaryDensity_isProbability {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (m : X → ℝ) (g : Bool → X → ℝ)
    (h : IsAteNuisancePair m g) :
    IsProbabilityMeasure
      ((((PX : Measure X).prod (Measure.count : Measure Bool)).prod
        (Measure.count : Measure Bool)).withDensity
          (fun o => ENNReal.ofReal (ateBinaryDensity m g o))) := by
  exact BinaryProbabilityComponents.binary_density_probability PX m g h.1 h.2.1 h.2.2.1
    h.2.2.2

/-- For [the probability law `PX` on `X`](hyp:PX); [the function `m` with input and output type `X → ℝ`](hyp:m); [the function `g` with input and output type `Bool → X → ℝ`](hyp:g); [measurable propensity and arm regressions taking values between zero and one, without an added overlap margin for `m g`](hyp:h), [The actual law specified by the given candidate nuisance pair](goal). -/
noncomputable def ateBinaryLaw {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (m : X → ℝ) (g : Bool → X → ℝ)
    (h : IsAteNuisancePair m g) : ProbabilityMeasure ((X × Bool) × Bool) :=
  ⟨(((PX : Measure X).prod (Measure.count : Measure Bool)).prod
    (Measure.count : Measure Bool)).withDensity
      (fun o => ENNReal.ofReal (ateBinaryDensity m g o)),
    ateBinaryDensity_isProbability PX m g h⟩

namespace Assumptions

/-- For [the function `mhat` with type `X → ℝ`](hyp:mhat), and [the function `ghat` with type `Bool → X → ℝ`](hyp:ghat), and [the scalar `c`](hyp:c), [Require one margin c strictly between zero and one half that bounds the fitted propensity and both fitted arm means between c and 1−c everywhere](goal).

Quantitative bounds at one chosen common margin, shared by the
alternative construction and its sample-size conditions. -/
def EstimatorMargin {X : Type*} (mhat : X → ℝ) (ghat : Bool → X → ℝ)
    -- @realizes \hat m(fitted covariate propensity)
    -- @realizes \hat g(both fitted arm response regressions)
    (c : ℝ) : Prop :=
  -- @realizes \hat m(pointwise c to 1-c propensity range)
  -- @realizes \hat g(the same pointwise arm-regression range)
  0 < c ∧ c < 1 / 2 ∧ (∀ x, c ≤ mhat x ∧ mhat x ≤ 1 - c) ∧
    ∀ d x, c ≤ ghat d x ∧ ghat d x ≤ 1 - c

-- @node: ass:estimator-bounded
/-- For [the fitted propensity `mhat`](hyp:mhat), [the two fitted arm regressions `ghat`](hyp:ghat), define [existence of one positive overlap margin below one half that simultaneously bounds the fitted propensity and both fitted arm regressions away from zero and one](goal).

A common overlap margin exists for the fitted propensity and both
fitted arm regressions; it is chosen before the tolerance sequences. -/
def EstimatorBounded {X : Type*} (mhat : X → ℝ) (ghat : Bool → X → ℝ) : Prop :=
  ∃ c : ℝ, EstimatorMargin mhat ghat c

-- @node: ass:ate-nuisance-estimation-error
/-- For [the fixed covariate probability law `PX`](hyp:PX), [the propensity function `m` and the fitted propensity `mhat`](hyp:m,mhat), [the arm-regression function `g` and the fitted arm regressions `ghat`](hyp:g,ghat), [the propensity L2 error radius `εm` and the arm-regression L2 error radius `εg`](hyp:εm,εg), define [both arm-regression unsquared L2 errors being at most εg and the propensity unsquared L2 error being at most εm under PX](goal).

The propensity and both arm regressions have the stated unsquared L2
errors under the common covariate law. -/
def AteNuisanceEstimationError {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (m mhat : X → ℝ) (g ghat : Bool → X → ℝ)
    -- @realizes \eps_{n,m}(nonnegative unsquared propensity error radius)
    -- @realizes \eps_{n,g}(nonnegative unsquared arm-regression radius)
    (εm εg : ℝ≥0) : Prop :=
  (∀ d, l2Error (PX : Measure X) (ghat d) (g d) ≤ (εg : ℝ≥0∞)) ∧
    l2Error (PX : Measure X) mhat m ≤ (εm : ℝ≥0∞)

-- @node: ass:ate-radii-vanish
/-- For [the function `εm, εg` with input and output type `ℕ → NNReal`](hyp:εm,εg), [Both nonnegative radius sequences converge to zero after coercion to the reals](goal). -/
def AteRadiiVanish (εm εg : ℕ → ℝ≥0) : Prop :=
  Tendsto (fun n => (εm n : ℝ)) atTop (nhds 0) ∧
    Tendsto (fun n => (εg n : ℝ)) atTop (nhds 0)

-- @node: ass:ate-only-quantile
/-- For [the confidence level `ξ`](hyp:ξ), [Require the confidence level to lie strictly between one half and one](goal).

The fixed lower-bound confidence level. -/
def AteOnlyQuantile (ξ : ℝ) : Prop := 1 / 2 < ξ ∧ ξ < 1

-- @node: ass:ate-alternative-radii-small
/-- Assume [the nonnegative radiuss `εm εg`](hyp:εm,εg); [the real parameter `c`](hyp:c). Then [The small-radius condition requires both nonnegative tolerances to be at most `c`](goal). -/
def AteAlternativeRadiiSmall (εm εg : ℝ≥0) (c : ℝ) : Prop :=
  (εm : ℝ) ≤ c ∧ (εg : ℝ) ≤ c

-- @node: ass:ate-constant
/-- For [the real parameter `c`](hyp:c), [The overlap parameter c lies strictly between zero and one half](goal). -/
def AteConstant (c : ℝ) : Prop := 0 < c ∧ c < 1 / 2

-- @node: ass:ate-anchor-overlap
/-- For [the function `π` with type `X → ℝ`](hyp:π), and [the function `g` with type `Bool → X → ℝ`](hyp:g), and [the scalar `c`](hyp:c), [Require propensity and both arm means to lie between c and 1−c at every covariate](goal).

The anchor overlap bounds hold for each arm and every covariate. -/
def AteAnchorOverlap {X : Type*} (π : X → ℝ) (g : Bool → X → ℝ) (c : ℝ) : Prop :=
  (∀ x, c ≤ π x ∧ π x ≤ 1 - c) ∧
    ∀ d x, c ≤ g d x ∧ g d x ≤ 1 - c

-- @node: ass:ate-anchor-marginal-bounds
/-- For [the raw covariate density `pX`](hyp:pX), [the density lower bound `l` and the density upper bound `u`](hyp:l,u), define [strict positivity of both constants and the pointwise bounds l ≤ pX x ≤ u for every covariate x](goal).

Bounds on the anchor covariate density, allowing a nonuniform marginal. -/
def AteAnchorMarginalBounds {X : Type*} (pX : X → ℝ) (l u : ℝ) : Prop :=
  0 < l ∧ 0 < u ∧ ∀ x, l ≤ pX x ∧ pX x ≤ u

end Assumptions

namespace Definitions

-- @node: def:ate-debias-estimator
/-- For [the natural-number parameter `n`](hyp:n); [strict positivity of `n`](hyp:_hn); [the function `ghat` with input and output type `Bool → X → ℝ`](hyp:ghat); [the function `mhat` with input and output type `X → ℝ`](hyp:mhat); [the function `sample` with input and output type `Fin n → (X × Bool) × ℝ`](hyp:sample), [The displayed empirical AIPW score uses supplied fits and real outcomes.
@realizes \hat\theta^{\ate}(the empirical doubly robust ATE estimator)](goal). -/
noncomputable def AteDebiasEstimator {X : Type*} (n : ℕ) (_hn : 0 < n)
    (ghat : Bool → X → ℝ) (mhat : X → ℝ)
    (sample : Fin n → (X × Bool) × ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i,
    (ghat true (sample i).1.1 - ghat false (sample i).1.1 +
      ((if (sample i).1.2 then (1 : ℝ) else 0) - mhat (sample i).1.1) /
        (mhat (sample i).1.1 * (1 - mhat (sample i).1.1)) *
        ((sample i).2 - ghat (sample i).1.2 (sample i).1.1))

/-- For [the cube dimension](hyp:K), [the covariate law](hyp:PX), [its equality to the uniform cube reference](hyp:_hUniform), [fitted propensity and outcome regressions](hyp:mhat,ghat), and [their error tolerances](hyp:εm,εg), [the local accuracy condition](goal) requires [the candidate binary nuisance pair](hyp:candidate) to satisfy both original covariate-law error bounds. -/
structure AteLocalSet (K : ℕ) (PX : ProbabilityMeasure (AteCube K))
    (_hUniform : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ)
    (εm εg : ℝ≥0)
    (candidate : {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) //
      IsAteNuisancePair mg.1 mg.2}) : Prop where
  accuracy : Assumptions.AteNuisanceEstimationError PX
    candidate.val.1 mhat candidate.val.2 ghat εm εg

-- @node: def:ate-alternatives
/-- For [the function `mhat` with type `X → ℝ`](hyp:mhat), and [the function `ghat` with type `Bool → X → ℝ`](hyp:ghat), and [the scalar inputs `εm, εg`](hyp:εm,εg), and [the function `Δ` with type `X → ℝ`](hyp:Δ), [Define the alternative propensity as mhat+εm·Δ; define the treated mean as ghat(true)+εg·Δ·(mhat−εm·Δ), and the control mean as ghat(false)+εg·Δ·(1−mhat+εm·Δ)](goal).

The three exact polynomial perturbations in the supplied fits and bump. -/
def AteAlternatives {X : Type*} (mhat : X → ℝ) (ghat : Bool → X → ℝ)
    (εm εg : ℝ≥0) (Δ : X → ℝ) : (X → ℝ) × (Bool → X → ℝ) :=
  (fun x => mhat x + (εm : ℝ) * Δ x,
    fun d x => if d then
      ghat true x + (εg : ℝ) * Δ x * (mhat x - (εm : ℝ) * Δ x)
    else ghat false x + (εg : ℝ) * Δ x * (1 - mhat x + (εm : ℝ) * Δ x))

/-- For [the fixed covariate probability law `PX`](hyp:PX), [the candidate pair of arm regressions `g`](hyp:g), define [the PX integral of the treated-arm regression minus the control-arm regression](goal).

Each candidate target is its own arm contrast under the common X law. -/
noncomputable def AteAlternativeTarget {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (g : Bool → X → ℝ) : ℝ :=
  ∫ x, g true x - g false x ∂(PX : Measure X)

-- @node: def:ate-mixing-measure
/-- For [the partition depth `r`](hyp:r), [strict positivity of the partition depth `_hr`](hyp:_hr), define [the probability measure of the uniform distribution over Boolean vectors of length 2^(r−1), using one vector for the entire sample](goal).

The uniform prior draws one Boolean sign vector for the entire sample. -/
noncomputable def AteMixingMeasure (r : ℕ) (_hr : 0 < r) :
    Measure (Fin (2 ^ (r - 1)) → Bool) :=
  (PMF.uniformOfFintype (Fin (2 ^ (r - 1)) → Bool)).toMeasure

/-- Assume [the natural-number parameters `K n`](hyp:K,n); [`n` is positive](hyp:_hn); [the probability law `PX`](hyp:PX); [`(PX : Measure (AteCube K))` equals `ateCubeReference K`](hyp:_hUniform); [the real parameter `ξ`](hyp:ξ); [`ξ` is positive and `ξ` is strictly less than `1`](hyp:_hξ); [the function `classOfPairs` of type `Set {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) // IsAteNuisancePair mg.1 mg.2}`](hyp:classOfPairs). Then [The single-sample minimax lower quantile uses the actual candidate Bernoulli law, candidate ATE, and every measurable full-sample estimator](goal). -/
-- @realizes n(positive IID evaluation sample count)
noncomputable def AteMinimaxRisk (K n : ℕ) (_hn : 0 < n)
    (PX : ProbabilityMeasure (AteCube K))
    (_hUniform : (PX : Measure (AteCube K)) = ateCubeReference K)
    (ξ : ℝ) (_hξ : 0 < ξ ∧ ξ < 1)
    (classOfPairs : Set {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) //
      IsAteNuisancePair mg.1 mg.2}) : ℝ≥0∞ :=
  ⨅ estimator : {f : (Fin n → ((AteCube K × Bool) × Bool)) → ℝ // Measurable f},
    ⨆ mg : classOfPairs, ENNReal.ofReal (absoluteErrorQuantile
      (Measure.pi (fun _ : Fin n =>
        (ateBinaryLaw PX mg.val.val.1 mg.val.val.2 mg.val.property :
          Measure ((AteCube K × Bool) × Bool))))
      estimator.val (AteAlternativeTarget PX mg.val.val.2) ξ)

end Definitions

/-- For [the fixed covariate probability law `PX`](hyp:PX), [the fitted propensity `mhat`](hyp:mhat), [the fitted arm regressions `ghat`](hyp:ghat), [the propensity L2 error radius `εm` and the arm-regression L2 error radius `εg`](hyp:εm,εg), define [the admissible measurable unit-range Bernoulli nuisance pairs whose propensity and both arm regressions lie within the two specified unsquared L2 radii of the fits under PX](goal).

The actual anchored single-sample nuisance class. -/
def ateUncertaintyClass {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (mhat : X → ℝ) (ghat : Bool → X → ℝ)
    (εm εg : ℝ≥0) : Set {mg : (X → ℝ) × (Bool → X → ℝ) //
      IsAteNuisancePair mg.1 mg.2} :=
  {mg | Assumptions.AteNuisanceEstimationError PX mg.val.1 mhat mg.val.2 ghat εm εg}


end Papers.GeneralFunctional
