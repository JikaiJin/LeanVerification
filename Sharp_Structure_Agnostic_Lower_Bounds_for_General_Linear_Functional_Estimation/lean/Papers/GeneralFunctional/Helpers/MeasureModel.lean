module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.NNReal.Defs

/-!+# Measures, density sections, functionals, and nuisance neighborhoods

All probability laws below are Mathlib probability measures. A density is a
specified measurable representative of its law, and a nuisance is indexed by
the law itself. The slice class constrains the unnormalized density sections.
Source: `sections/main/structure-agnostic-general.tex:68–116,202–257,455–466`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace Papers.GeneralFunctional

-- @env: S1
-- @realizes Z(covariate coordinate carrier Z)
-- @realizes W(observation component carrier W)
-- @realizes \gZ(fixed measurable covariate type Z)
-- @realizes \gW(fixed measurable outcome component type W)
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- For a [reference measure](hyp:μ), a [probability law](hyp:P), and a [real function](hyp:p), [density representation](goal) requires the function to be measurable and nonnegative almost everywhere under the reference. Weighting that reference by the function must give exactly the probability law. -/
def RepresentsDensity {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : ProbabilityMeasure Ω) (p : Ω → ℝ) : Prop :=
  Measurable p ∧ (∀ᵐ x ∂μ, 0 ≤ p x) ∧
    μ.withDensity (fun x => ENNReal.ofReal (p x)) = (P : Measure Ω)

/-- [The covariate marginal](goal) of the [training probability law](hyp:P) is its pushforward along the projection from observations to covariates.

@realizes P_Z(the pushforward along the covariate projection)
@realizes P_{0,Z}(the same marginal construction at the true training law)
@realizes \hat P_Z(the same marginal construction at the fixed anchor) -/
noncomputable def trainingMarginal (P : ProbabilityMeasure (Z × W)) :
    ProbabilityMeasure Z := P.map measurable_fst.aemeasurable

/-- For an [outcome reference measure](hyp:μW), a [joint real density version](hyp:p), and a [covariate point](hyp:z), [the marginal integral](goal) integrates that same density section over the outcome coordinate.

@realizes p_Z(the integral of the joint density over W) -/
noncomputable def marginalDensity (μW : Measure W) (p : Z × W → ℝ) (z : Z) : ℝ :=
  ∫ w, p (z, w) ∂μW

/-- For a [reference measure](hyp:μ) and [two real functions](hyp:f,g), [the extended L2 error](goal) is the L2 seminorm of their difference. It is an unsquared norm and retains the value infinity when the error is not finite. -/
noncomputable def l2Error (μ : Measure Z) (f g : Z → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun z => f z - g z) 2 μ

namespace Definitions

-- @node: def:target-functional
/-- For a [map acting on an entire nuisance function](hyp:m₁), a [training-law nuisance family](hyp:γ), a [true training law](hyp:P₀), and a [true target law](hyp:Q₀), [the target functional](goal) integrates the map applied to the training nuisance under the target law. The map receives the whole nuisance function at each covariate evaluation point.

@realizes \theta(the true value of the functional)
@realizes \chi(the target expectation under Q0) -/
noncomputable def TargetFunctional
    (m₁ : Z → (Z → ℝ) → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    -- @realizes P_0(true training probability law)
    -- @realizes Q_0(true target probability law)
    (P₀ : ProbabilityMeasure (Z × W)) (Q₀ : ProbabilityMeasure Z) : ℝ :=
  ∫ z, m₁ z (γ P₀) ∂(Q₀ : Measure Z)

/-- For a [map acting on an entire nuisance function](hyp:m₁), a [training-law nuisance family](hyp:γ), a [candidate training law](hyp:P), and a [candidate target law](hyp:Q), [the covariate-shift target](goal) integrates the map evaluated with the training nuisance under the target law. The map may depend on the entire nuisance function.

@realizes m_1(the known map of a covariate and an entire nuisance function)
@realizes \gamma(the population nuisance indexed by the training law) -/
noncomputable def CsTargetFunctional
    (m₁ : Z → (Z → ℝ) → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    -- @realizes P(candidate training probability law)
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z) : ℝ :=
  ∫ z, m₁ z (γ P) ∂(Q : Measure Z)

/-- For a [covariate reference measure](hyp:μZ), a [training law](hyp:P), and a [loss on observations and L2 classes](hyp:loss), assume [measurable candidate losses](hyp:_hMeasurable) that [are nonnegative almost everywhere](hyp:_hNonnegative). [The generalized regression](goal) returns the [L2 function with finite extended risk no greater than any competing risk](hyp:selected). Competing risks may be infinite. Existence and uniqueness of a minimizer are not asserted.

Source: `sections/main/introduction.tex:11–14`; author convention permits infinite competing risks.
@realizes \ell(the nonnegative observation loss evaluated on a whole function)
@realizes \gamma(the selected population minimizer with finite expected loss) -/
def GeneralizedRegression (μZ : Measure Z) (P : ProbabilityMeasure (Z × W))
    (loss : (Z × W) → Lp ℝ 2 μZ → ℝ)
    (_hMeasurable : ∀ h : Lp ℝ 2 μZ,
      AEStronglyMeasurable (fun o => loss o h) (P : Measure (Z × W)))
    (_hNonnegative : ∀ h : Lp ℝ 2 μZ,
      ∀ᵐ o ∂(P : Measure (Z × W)), 0 ≤ loss o h)
    (selected : {h : Lp ℝ 2 μZ //
      (∫⁻ o, ENNReal.ofReal (loss o h) ∂(P : Measure (Z × W))) ≠ ⊤ ∧
      ∀ h' : Lp ℝ 2 μZ,
        (∫⁻ o, ENNReal.ofReal (loss o h) ∂(P : Measure (Z × W))) ≤
          ∫⁻ o, ENNReal.ofReal (loss o h') ∂(P : Measure (Z × W))}) : Lp ℝ 2 μZ :=
  selected.val

-- keep: Currently unused saved-checkpoint/API compatibility endpoint GeneralizedRegressionBochner in MeasureModel; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For a [covariate reference measure](hyp:μZ), a [training law](hyp:P), and a [loss on observations and L2 classes](hyp:loss), [the legacy real-integral selector](goal) returns the [L2 function whose real loss integral is no greater than every competing integral](hyp:selected). Nonintegrable losses have real Bochner integral zero, so this certificate alone does not establish optimality for nonnegative extended expected loss.
-/
def GeneralizedRegressionBochner (μZ : Measure Z) (P : ProbabilityMeasure (Z × W))
    (loss : (Z × W) → Lp ℝ 2 μZ → ℝ)
    (selected : {h : Lp ℝ 2 μZ // ∀ h' : Lp ℝ 2 μZ,
      (∫ o, loss o h ∂(P : Measure (Z × W))) ≤
        ∫ o, loss o h' ∂(P : Measure (Z × W))}) : Lp ℝ 2 μZ :=
  selected.val

-- @node: def:anchored-nuisance-convention
/-- The [regression and auxiliary nuisance families](hyp:γ,α), evaluated at [anchor training and target laws](hyp:P,Q), give [the anchor-induced nuisance pair](goal). These are the population nuisance values at the anchors; external fitted functions are separate inputs to the estimation problem.

@realizes \hat\gamma(the population nuisance of the fixed training anchor)
@realizes \hat\alpha(the population auxiliary nuisance of the fixed anchor pair) -/
def AnchoredNuisanceConvention
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z) :=
  (γ P, α P Q)

-- @node: def:dml-estimator
/-- For a [sample size](hyp:N) that [is positive](hyp:_hN), a [whole-function target map](hyp:m₁), a [scalar nuisance score](hyp:ρ), [fitted regression and auxiliary functions](hyp:γhat,αhat), and [training and target sample arrays](hyp:training,target), [the first-order debiased estimator](goal) adds two empirical averages. The target average applies the map to the fitted regression, and the training average multiplies the score by the fitted auxiliary value.

Source: `sections/main/first-order-debiasing-general.tex:54–61`.
@realizes \hat\chi(the displayed first-order debiased estimator) -/
noncomputable def DmlEstimator (N : ℕ) (_hN : 0 < N)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ)
    (γhat αhat : Z → ℝ) (training : Fin N → Z × W) (target : Fin N → Z) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i, m₁ (target i) γhat +
    (N : ℝ)⁻¹ * ∑ i, αhat (training i).1 * ρ (training i) (γhat (training i).1)

/-- For a [training law](hyp:P), a [training-law nuisance family](hyp:γ), and a [score](hyp:ρ), [the conditional score-moment condition](goal) sets the score's conditional expectation at the population nuisance equal to zero almost everywhere under the training law. Conditioning uses the sigma-algebra generated by the covariate projection; integrability is handled by a separate assumption.

Source: `sections/main/first-order-debiasing-general.tex:25–28`.
@realizes \rho(the score of an observation and a scalar nuisance value) -/
def ScoreMoment (P : ProbabilityMeasure (Z × W))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ) (ρ : Z × W → ℝ → ℝ) : Prop :=
  (P : Measure (Z × W))[fun o => ρ o (γ P o.1) | MeasurableSpace.comap Prod.fst
    (inferInstance : MeasurableSpace Z)] =ᵐ[(P : Measure (Z × W))] 0

end Definitions

-- @env: S3
variable {Z₁ Z₂ : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂]

namespace Definitions

-- @node: def:conditional-product-spaces
/-- The [reference measures for the first covariate, remaining covariate and outcome coordinates](hyp:μ₁,μ₂,μW) define [the covariate and observation product spaces with their product reference measures](goal). The observation space groups the two covariate coordinates before the outcome coordinate. -/
noncomputable def ConditionalProductSpaces (μ₁ : Measure Z₁) (μ₂ : Measure Z₂)
    (μW : Measure W) :=
  ((Z₁ × Z₂), ((Z₁ × Z₂) × W), -- @realizes \gO(the observation product)
    μ₁.prod μ₂, -- @realizes \mu_Z(the covariate product reference)
    (μ₁.prod μ₂).prod μW) -- @realizes \mu(the observation product reference)

-- @node: def:conditional-density-slices
/-- For [raw training and target density functions](hyp:p,q) and a [first-coordinate value](hyp:z₁), [the density slices](goal) are the two functions obtained by fixing that coordinate. They are unnormalized sections on the remaining coordinates; their integrability and slice-class membership are separate conditions.

@realizes p_{z_1}(the raw joint training density section)
@realizes q_{z_1}(the raw target density section) -/
-- @realizes p(raw training density input)
-- @realizes q(raw target density input)
def ConditionalDensitySlices (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (z₁ : Z₁) : (Z₂ × W → ℝ) × (Z₂ → ℝ) :=
  (fun zw => p ((z₁, zw.1), zw.2), fun z₂ => q (z₁, z₂))

/-- A [raw baseline function](hyp:p), a [raw direction function](hyp:g), and a [real time](hyp:t) define [the literal affine density function](goal), equal at each point to the baseline plus time times the direction. Probability-law realization is checked separately. -/
def affineDensity {Ω : Type*} (p g : Ω → ℝ) (t : ℝ) : Ω → ℝ :=
  fun x => p x + t * g x

/-- A [raw baseline function](hyp:p), [two raw direction functions](hyp:g₀,g₁), and [two real parameters](hyp:s,t) define [the literal density function with two perturbations](goal), obtained by adding each parameter times its direction to the baseline. -/
def twoParameterDensity {Ω : Type*} (p g₀ g₁ : Ω → ℝ) (s t : ℝ) : Ω → ℝ :=
  fun x => p x + s * g₀ x + t * g₁ x

/-- For a [fixed real-valued slice map](hyp:value), a [raw training density](hyp:p), and a [covariate point](hyp:z), [the selected regression value](goal) applies the map to the training section at the point's first coordinate and evaluates it at the second coordinate. Compatibility with a statistical L2 class is a separate condition. -/
def selectedGamma
    (value : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (p : (Z₁ × Z₂) × W → ℝ) (z : Z₁ × Z₂) : ℝ :=
  value z.1 (fun zw => p ((z.1, zw.1), zw.2)) z.2

/-- For a [fixed real-valued auxiliary slice map](hyp:value), [raw training and target densities](hyp:p,q), and a [covariate point](hyp:z), [the selected auxiliary value](goal) applies the map to both sections at the first coordinate and evaluates it at the second coordinate. -/
def selectedAlpha
    (value : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ) (z : Z₁ × Z₂) : ℝ :=
  value z.1 (fun zw => p ((z.1, zw.1), zw.2)) (fun z₂ => q (z.1, z₂)) z.2

end Definitions

namespace Assumptions

-- @node: ass:feasible-training-properties
/-- For [coordinate references](hyp:μ₁,μ₂,μW), a [slice class](hyp:M), a [training law](hyp:P), and a [raw density function](hyp:p), [the training feasibility properties](goal) require absolute continuity of the law relative to the observation product reference. Almost every first-coordinate section of the function must be integrable under the remaining product reference and belong to the slice class. -/
-- @realizes \mu_{Z_1}(reference on the first slice coordinate)
-- @realizes \mu_{Z_2}(reference on the remaining coordinate)
-- @realizes \mu_W(reference on the response component)
-- @realizes Z_1(first coordinate in the product)
-- @realizes Z_2(remaining coordinate in the product)
-- @realizes \gZ_1(first measurable coordinate type)
-- @realizes \gZ_2(remaining measurable coordinate type)
def FeasibleTrainingProperties (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ)) (P : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (p : (Z₁ × Z₂) × W → ℝ) : Prop :=
  (P : Measure ((Z₁ × Z₂) × W)) ≪ (μ₁.prod μ₂).prod μW ∧
    ∀ᵐ z₁ ∂μ₁,
      Integrable (fun zw : Z₂ × W => p ((z₁, zw.1), zw.2)) (μ₂.prod μW) ∧
      (fun zw : Z₂ × W => p ((z₁, zw.1), zw.2)) ∈ M

-- @node: ass:feasible-target-absolute-continuity
/-- For a [covariate reference measure](hyp:μZ) and a [target probability law](hyp:Q), [target feasibility by domination](goal) means that the target law is absolutely continuous with respect to that reference measure. -/
def FeasibleTargetAbsoluteContinuity (μZ : Measure Z) (Q : ProbabilityMeasure Z) : Prop :=
  (Q : Measure Z) ≪ μZ

end Assumptions

namespace Definitions

/-- For [coordinate references](hyp:μ₁,μ₂,μW), a [slice class](hyp:M), [training and target laws](hyp:P,Q), and [raw density versions](hyp:p,q) with valid [training](hyp:_hp) and [target representations](hyp:_hq), [feasibility of the pair](goal) combines training domination and almost-everywhere integrable slice membership with target absolute continuity. Application-specific coupling is imposed separately.

@realizes \gP_0(the feasible pairs before application-specific coupling) -/
-- Saved legacy API; its statement and proof remain available for interface comparison.
structure FeasiblePair (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (_hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (_hq : RepresentsDensity (μ₁.prod μ₂) Q q) : Prop where
  training : Assumptions.FeasibleTrainingProperties μ₁ μ₂ μW M P p
  target : Assumptions.FeasibleTargetAbsoluteContinuity (μ₁.prod μ₂) Q

end Definitions

/- The class indices below contain the candidate laws themselves. They do not
contain target separations, testing bounds, or asserted rate conclusions. -/

/-- For [coordinate references](hyp:μ₁,μ₂,μW), a [slice class](hyp:M), fixed [training and target density selections](hyp:p,q), and a [coupling condition](hyp:coupling), [the feasible model](goal) consists of law pairs whose selected functions represent their laws, satisfy pair feasibility, and obey the coupling condition. The selected versions are fixed before forming this set. -/
def feasibleModel (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      ProbabilityMeasure (Z₁ × Z₂) → Prop) :
    Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)) :=
  {PQ | ∃ hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) PQ.1 (p PQ.1),
    ∃ hq : RepresentsDensity (μ₁.prod μ₂) PQ.2 (q PQ.2),
      Definitions.FeasiblePair μ₁ μ₂ μW M PQ.1 PQ.2 (p PQ.1) (q PQ.2) hp hq ∧
      coupling PQ.1 PQ.2}

/-- A [model of law pairs](hyp:model), [population nuisance families](hyp:γ,α), [fixed fitted functions](hyp:γhat,αhat), and [nonnegative norm radii](hyp:εγ,εα) define [the fitted uncertainty class](goal). Membership requires the law pair to belong to the model, both fitted and population functions to be measurable, and both unsquared L2 errors to lie within their radii. Both errors use the actual candidate training-covariate marginal. -/
def fittedUncertaintyClass
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (γhat αhat : Z → ℝ) (εγ εα : ℝ≥0) :
    Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z) :=
  {PQ | PQ ∈ model ∧
    Measurable γhat ∧ Measurable αhat ∧
    Measurable (γ PQ.1) ∧ Measurable (α PQ.1 PQ.2) ∧
    l2Error (trainingMarginal PQ.1 : Measure Z) γhat (γ PQ.1) ≤ (εγ : ℝ≥0∞) ∧
    l2Error (trainingMarginal PQ.1 : Measure Z) αhat (α PQ.1 PQ.2) ≤ (εα : ℝ≥0∞)}

/-- For [a model of law pairs](hyp:model), [population regression](hyp:γ), [population auxiliary functions](hyp:α), [fixed fitted regression and auxiliary functions](hyp:γhat,αhat), and [nonnegative L2 error radii](hyp:εγ,εα), [the fitted uncertainty class up to null sets](goal) contains law pairs for which [model membership holds](step:1), [the fitted regression](step:2), [the fitted auxiliary](step:3), [the population regression](step:4), and [the population auxiliary](step:5) are measurable up to null sets under the candidate training marginal, and [the regression error](step:6) and [the auxiliary error](step:7) in unsquared L2 norm are bounded by their respective radii. -/
def fittedUncertaintyClassAE
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (γhat αhat : Z → ℝ) (εγ εα : ℝ≥0) :
    Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z) :=
  {PQ | PQ ∈ model ∧
    AEStronglyMeasurable γhat (trainingMarginal PQ.1 : Measure Z) ∧
    AEStronglyMeasurable αhat (trainingMarginal PQ.1 : Measure Z) ∧
    AEStronglyMeasurable (γ PQ.1) (trainingMarginal PQ.1 : Measure Z) ∧
    AEStronglyMeasurable (α PQ.1 PQ.2) (trainingMarginal PQ.1 : Measure Z) ∧
    l2Error (trainingMarginal PQ.1 : Measure Z) γhat (γ PQ.1) ≤ (εγ : ℝ≥0∞) ∧
    l2Error (trainingMarginal PQ.1 : Measure Z) αhat (α PQ.1 PQ.2) ≤ (εα : ℝ≥0∞)}

namespace Definitions

-- @node: def:fitted-uncertainty-set
/-- For a [law-pair model](hyp:model), [population nuisance families](hyp:γ,α), [fixed fitted functions](hyp:γhat,αhat), [nonnegative norm radii](hyp:εγ,εα), and a [law pair indexed by the fitted uncertainty class](hyp:PQ), [the fitted uncertainty carrier](goal) adds no further conditions. Model membership, candidate-marginal a.e. measurability and both candidate-marginal L2 error bounds are already enforced by its index.

@realizes \gP(the class of feasible laws close to the supplied nuisance fits)
@realizes \eps_{N,\gamma}(the nonnegative regression L2 norm radius)
@realizes \eps_{N,\alpha}(the nonnegative auxiliary L2 norm radius) -/
structure FittedUncertaintySet
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (γhat αhat : Z → ℝ) (εγ εα : ℝ≥0)
    (PQ : fittedUncertaintyClassAE model γ α γhat αhat εγ εα) : Prop where

-- @node: def:candidate-distribution
/-- For a [law-pair model](hyp:model), [population nuisance families](hyp:γ,α), [anchor laws](hyp:Phat,Qhat), [nonnegative norm radii](hyp:εγ,εα), and a [candidate pair in the anchored fitted class](hyp:PQ), [the anchored candidate carrier](goal) adds no further conditions. Its index uses the anchor-induced nuisance functions as both centers, with the error bounds measured under the candidate training-covariate marginal.

@realizes \gM(the anchored uncertainty class in its parameterized usage) -/
structure CandidateDistribution
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (Phat : ProbabilityMeasure (Z × W)) (Qhat : ProbabilityMeasure Z) (εγ εα : ℝ≥0)
    (PQ : fittedUncertaintyClassAE model γ α (γ Phat) (α Phat Qhat) εγ εα) : Prop where

end Definitions

namespace Assumptions

-- @node: ass:outcome-binary
/-- For a [sampling measure](hyp:P) and a [real response](hyp:Y), [binary response support](goal) means that the response equals zero or one almost everywhere under that measure. -/
def OutcomeBinary {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ) : Prop :=
  ∀ᵐ o ∂P, Y o = 0 ∨ Y o = 1

/-- For [training and covariate references](hyp:μ,μZ), [anchor laws](hyp:Phat,Qhat), [anchor density versions](hyp:phat,qhat), and [common real bounds](hyp:b₀,b₁), [the fixed anchor density condition](goal) requires valid density representations and the same lower and upper bounds almost everywhere for both versions. The lower bound is positive and does not exceed the upper bound. -/
def AnchorDensityBounds (μ : Measure (Z × W)) (μZ : Measure Z)
    (Phat : ProbabilityMeasure (Z × W)) (Qhat : ProbabilityMeasure Z)
    -- @realizes \hat p(training anchor presentation)
    -- @realizes \hat q(target anchor presentation)
    -- @realizes b_0(fixed common positive anchor lower bound)
    -- @realizes b_1(fixed common finite anchor upper bound)
    (phat : Z × W → ℝ) (qhat : Z → ℝ) (b₀ b₁ : ℝ) : Prop :=
  RepresentsDensity μ Phat phat ∧ RepresentsDensity μZ Qhat qhat ∧
    0 < b₀ ∧ b₀ ≤ b₁ ∧
    (∀ᵐ o ∂μ, b₀ ≤ phat o ∧ phat o ≤ b₁) ∧
    (∀ᵐ z ∂μZ, b₀ ≤ qhat z ∧ qhat z ≤ b₁)

-- @node: ass:density-bounded
/-- For [training and covariate references](hyp:μ,μZ), [anchor laws](hyp:Phat,Qhat), and [anchor density versions](hyp:phat,qhat), [bounded anchor densities](goal) means that a common positive lower bound and finite real upper bound exist for valid representations of both laws, with the bounds holding almost everywhere under their respective references. -/
def DensityBounded (μ : Measure (Z × W)) (μZ : Measure Z)
    (Phat : ProbabilityMeasure (Z × W)) (Qhat : ProbabilityMeasure Z)
    (phat : Z × W → ℝ) (qhat : Z → ℝ) : Prop :=
  ∃ b₀ b₁ : ℝ, AnchorDensityBounds μ μZ Phat Qhat phat qhat b₀ b₁

-- @node: ass:mixed-bias-affine-score
/-- For a [scalar nuisance score](hyp:ρ), [affineness of the score](goal) requires that, at every observation, the score is an affine function of the real nuisance value. Its slope and intercept may depend on the observation. -/
def MixedBiasAffineScore (ρ : Z × W → ℝ → ℝ) : Prop :=
  ∀ o, ∃ a b : ℝ, ∀ t : ℝ, ρ o t = a * t + b

end Assumptions

end Papers.GeneralFunctional
