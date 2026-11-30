module

public import Papers.GeneralFunctional.Helpers.Regression
public import Mathlib.Probability.Independence.Basic

/-!
# Assumptions for the first-order upper bounds

All errors and score moments use the actual training marginal. Independence
is expressed for random fits and evaluation samples before conditioning on
the fits. The conditional remainder concerns the conditional mean score,
so it permits discontinuous individual observation scores.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.GeneralFunctional.Assumptions

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

-- @node: ass:upper-uniform-bounds
/-- For [the moment map](hyp:m₁), [the fitted regression](hyp:γhat), [the fitted and chosen auxiliary functions](hyp:αhat,α), and [bound constants](hyp:A,Cm), [the uniform-bound condition](goal) requires nonnegative constants, absolute values of both auxiliary functions at most A at every covariate, and absolute fitted moment values at most Cm. The same chosen auxiliary function is used throughout the upper theorem. -/
def UpperUniformBounds (m₁ : Z → (Z → ℝ) → ℝ)
    -- @realizes A(common auxiliary-nuisance uniform bound)
    -- @realizes C_m(fitted linear-score uniform bound)
    (γhat αhat α : Z → ℝ) (A Cm : ℝ) : Prop :=
  -- @realizes A(nonnegative bound on both auxiliary versions)
  -- @realizes C_m(nonnegative fitted m1 bound)
  0 ≤ A ∧ 0 ≤ Cm ∧ ∀ z, |αhat z| ≤ A ∧ |α z| ≤ A ∧ |m₁ z γhat| ≤ Cm

-- @node: ass:upper-score-second-moment
/-- For [the training law](hyp:P), [the observation score](hyp:ρ), [the fitted regression](hyp:γhat), and [a norm bound](hyp:Cρ₀), [the fitted-score moment condition](goal) requires a nonnegative bound and an L2 norm of the fitted observation score at most that bound under P. The constant bounds the norm itself, rather than the squared second moment. -/
def UpperScoreSecondMoment (P : ProbabilityMeasure (Z × W))
    -- @realizes C_{\rho,0}(bound on the actual fitted-score L2 norm)
    (ρ : Z × W → ℝ → ℝ) (γhat : Z → ℝ) (Cρ₀ : ℝ) : Prop :=
  0 ≤ Cρ₀ ∧ eLpNorm (fun o => ρ o (γhat o.1)) 2 (P : Measure (Z × W)) ≤
    ENNReal.ofReal Cρ₀

/-- For [the training law](hyp:P), [the outcome reference](hyp:μW), [the joint density](hyp:p), [the score](hyp:ρ), [true and fitted regressions](hyp:γ,γhat), and [the Lipschitz constant](hyp:Cρ₁), [the conditional-mean Lipschitz condition](goal) requires a nonnegative constant and one full-measure set under the training marginal. On each retained fibre every weighted score section between the true and fitted values is integrable, and all pairs of arguments in that interval satisfy the same conditional-mean Lipschitz bound. -/
def UpperScoreMeanLipschitz (P : ProbabilityMeasure (Z × W)) (μW : Measure W)
    -- @realizes C_{\rho,1}(conditional mean Lipschitz constant)
    (p : Z × W → ℝ) (ρ : Z × W → ℝ → ℝ) (γ γhat : Z → ℝ) (Cρ₁ : ℝ) : Prop :=
  0 ≤ Cρ₁ ∧ ∀ᵐ z ∂(trainingMarginal P : Measure Z),
    (∀ a ∈ Set.uIcc (γ z) (γhat z),
      Integrable (fun w => ρ (z, w) a * p (z, w)) μW) ∧
    (∀ a ∈ Set.uIcc (γ z) (γhat z), ∀ b ∈ Set.uIcc (γ z) (γhat z),
      |conditionalScoreMean μW p ρ z a - conditionalScoreMean μW p ρ z b| ≤
        Cρ₁ * |a - b|)

/-- For [the training law](hyp:P), [outcome reference](hyp:μW), [joint density](hyp:p), [score](hyp:ρ), [true regression](hyp:γ), [comparison domain](hyp:domain), and [remainder coefficient and radius](hyp:Cρ₂,rρ₂), [the quadratic conditional-remainder condition](goal) requires a nonnegative coefficient and positive radius. Every L2 comparison function in the domain within that radius has an integrable score remainder. The expected absolute conditional mean of that remainder is at most the coefficient times the squared L2 regression error under the training marginal. -/
def UpperScoreSecondOrderRemainder (P : ProbabilityMeasure (Z × W))
    (μW : Measure W) (p : Z × W → ℝ) (ρ : Z × W → ℝ → ℝ)
    -- @realizes C_{\rho,2}(quadratic integrated conditional remainder coefficient)
    -- @realizes r_{\rho,2}(positive L2 comparison-ball radius)
    (γ : Z → ℝ) (domain : Set (Z → ℝ)) (Cρ₂ rρ₂ : ℝ) : Prop :=
  -- @realizes C_{\rho,2}(nonnegative remainder constant)
  -- @realizes r_{\rho,2}(strictly positive radius)
  -- @realizes \tilde\gamma(all admissible comparison nuisances g in the radius ball)
  0 ≤ Cρ₂ ∧ 0 < rρ₂ ∧ ∀ g ∈ domain,
    MemLp g 2 (trainingMarginal P : Measure Z) →
    l2Error (trainingMarginal P : Measure Z) g γ ≤ ENNReal.ofReal rρ₂ →
    Integrable (fun x => ρ x (g x.1) - ρ x (γ x.1) -
      conditionalScoreDerivative μW p ρ γ x.1 * (g x.1 - γ x.1))
      (P : Measure (Z × W)) ∧
    (∫ o, |((P : Measure (Z × W))[fun x =>
      ρ x (g x.1) - ρ x (γ x.1) -
        conditionalScoreDerivative μW p ρ γ x.1 * (g x.1 - γ x.1) |
          MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)]) o|
      ∂(P : Measure (Z × W))) ≤
        Cρ₂ * (l2Error (trainingMarginal P : Measure Z) g γ).toReal ^ 2

-- @node: ass:upper-error-radius
/-- For [a nonnegative regression error radius](hyp:εγ) and [the comparison-ball radius](hyp:rρ₂), [radius compatibility](goal) means that the first radius is no larger than the second. Positivity of the comparison-ball radius belongs to the separate remainder condition. -/
def UpperErrorRadius (εγ : ℝ≥0) (rρ₂ : ℝ) : Prop := (εγ : ℝ) ≤ rρ₂

-- @node: ass:upper-nuisance-accuracy
/-- For [the training law](hyp:P), [true regression and auxiliary functions](hyp:γ,α), [their fitted versions](hyp:γhat,αhat), and [nonnegative error radii](hyp:εγ,εα), [the two accuracy inequalities](goal) bound the unsquared L2 errors of each fit against its true function under the actual training marginal. To apply the upper theorem, this auxiliary argument is the same chosen version as in its uniform bound. -/
def UpperNuisanceAccuracy (P : ProbabilityMeasure (Z × W))
    (γ α γhat αhat : Z → ℝ) (εγ εα : ℝ≥0) : Prop :=
  l2Error (trainingMarginal P : Measure Z) γhat γ ≤ (εγ : ℝ≥0∞) ∧
    l2Error (trainingMarginal P : Measure Z) αhat α ≤ (εα : ℝ≥0∞)

-- @node: ass:upper-sample-splitting
/-- Under [the underlying measure](hyp:μ), [the evaluation observations](hyp:evaluation) and [the random fitted functions](hyp:fits) satisfy [the independence condition](goal). This is a condition on the random evaluation and training variables before any conditioning on fixed fitted functions. -/
def UpperSampleSplitting {Ω Eval Fit : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Eval] [MeasurableSpace Fit]
    (μ : Measure Ω) (evaluation : Ω → Eval) (fits : Ω → Fit) : Prop :=
  IndepFun evaluation fits μ

-- @node: ass:upper-affine-subcase
/-- For [the observation score](hyp:ρ), [the affine-score condition](goal) means that every observation has real slope and intercept coefficients giving the score for every real regression argument. The coefficients may depend on the observation. This condition activates the separate affine improvement in the upper theorem. -/
def UpperAffineSubcase (ρ : Z × W → ℝ → ℝ) : Prop :=
  ∀ o, ∃ a b : ℝ, ∀ t : ℝ, ρ o t = a * t + b

-- keep: Currently unused saved-checkpoint/API compatibility endpoint AteUpperIndependentTraining in UpperModel; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Under [the underlying measure](hyp:μ), [the ATE evaluation observations](hyp:evaluation) and [the random fitted functions](hyp:fits) satisfy [the independence condition](goal). The condition applies to those random variables before the evaluation bound is applied to fixed fitted functions. -/
def AteUpperIndependentTraining {Ω Eval Fit : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Eval] [MeasurableSpace Fit]
    (μ : Measure Ω) (evaluation : Ω → Eval) (fits : Ω → Fit) : Prop :=
  IndepFun evaluation fits μ

/-- For [the original and fitted armwise regressions](hyp:original,fitted) and [the clipping threshold](hyp:G), [the clipping identity](goal) sets each fitted value to min G of max minus G and the original value, for both Boolean treatment arms and every covariate. This predicate alone imposes no sign condition on G. -/
def AteUpperClippedRegression {X : Type*}
    (original fitted : Bool → X → ℝ) (G : ℝ) : Prop :=
  ∀ d x, fitted d x = min G (max (-G) (original d x))

/-- For [the fitted propensity](hyp:mhat) and [an overlap margin](hyp:c), [fitted overlap](goal) requires that c is positive, less than one half, and bounds the propensity between c and one minus c at every covariate. -/
def AteUpperFittedOverlap {X : Type*} (mhat : X → ℝ) (c : ℝ) : Prop :=
  0 < c ∧ c < 1 / 2 ∧ ∀ x, c ≤ mhat x ∧ mhat x ≤ 1 - c

-- @node: ass:ate-upper-response-bounded
/-- For [the observation measure](hyp:μ), [the response map](hyp:Y), and [a bound parameter](hyp:G), [the response-bound condition](goal) requires the absolute response to be at most G almost everywhere under that measure. It does not impose a pointwise bound on exceptional observations. -/
def AteUpperResponseBounded {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : Ω → ℝ) (G : ℝ) : Prop :=
  ∀ᵐ o ∂μ, |Y o| ≤ G

end Papers.GeneralFunctional.Assumptions
