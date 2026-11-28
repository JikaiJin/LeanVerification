module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Prior.Helpers.Observation
public import Papers.CateLrNov22.Prior.Helpers.ObservationBias
public import Papers.CateLrNov22.Helpers.ObservationIdentification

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

-- @env: S1
variable {P : Causalean.PO.POSystem} {X : Type*} [MeasurableSpace X]

-- PRIOR: Papers.CateLrNov22.Prior.assumption_unconfoundedness_consistency
-- @node: ass:unconfoundedness-consistency
/-- For [an observation system](hyp:S), [consistency](goal) requires the observed
outcome to equal the potential outcome for the observed treatment almost surely. -/
def Assumptions.unconfoundednessConsistency := @Papers.CateLrNov22.Prior.assumption_unconfoundedness_consistency

-- PRIOR: Papers.CateLrNov22.Prior.assumption_unconfoundedness_independence
-- @node: ass:unconfoundedness-independence
/-- For [an observation system](hyp:S), [unconfoundedness](goal) requires the
conditional probability of any joint event concerning the two potential outcomes
and treatment, given covariates, to factor into the corresponding conditional
probabilities for the potential outcomes and for treatment, almost surely. -/
def Assumptions.unconfoundednessIndependence := @Papers.CateLrNov22.Prior.assumption_unconfoundedness_independence

-- PRIOR: Papers.CateLrNov22.Prior.assumption_mixed_bias_fixed
-- @node: ass:mixed-bias-fixed
/-- Given [fixed outcome regression estimates for both arms](hyp:hatG),
[a fixed propensity estimate](hyp:hatM), [an overlap bound](hyp:co), and
[lower](hyp:Ymin) and [upper outcome endpoints](hyp:Ymax), the
[fixed-nuisance mixed-bias condition](goal) requires [measurability of both
regression estimates](step:1), [measurability of the propensity estimate](step:2),
[propensity estimates everywhere between the overlap bound and one minus that
bound](step:3), and [regression estimates everywhere between the outcome
endpoints in both arms](step:4). -/
def Assumptions.mixedBiasFixed := @Papers.CateLrNov22.Prior.assumption_mixed_bias_fixed -- @realizes \hat g(fixed measurable nuisance predictions with the Setup pointwise clipping ranges) ; @realizes \hat m(fixed measurable nuisance predictions with the Setup pointwise clipping ranges)

-- PRIOR: Papers.CateLrNov22.Prior.assumption_pin_7
-- @node: ass:pin-11
/-- For [an observation system](hyp:S), [this consistency condition](goal) says
that the observed outcome almost surely equals the potential outcome under the
observed treatment. -/
def Assumptions.pin11 := @Papers.CateLrNov22.Prior.assumption_pin_7

-- PRIOR: Papers.CateLrNov22.Prior.ObservationSystem
-- @node: def:observation-model
/-- Given [a covariate dimension](hyp:d) that [is at least one](hyp:hd),
[a subset of that Euclidean space](hyp:domain), [an observation system on that
subset](hyp:S), and [a sample size](hyp:n), the [observation model](goal)
collects the system, its joint observation law, its covariate marginal law,
its joint treatment and covariate law, and the law of an independent sample
of that size from the observation law. -/
def observationModel {P : Causalean.PO.POSystem} (d : ℕ) (hd : 1 ≤ d)
    (domain : Set (Euclid d)) -- @realizes \gX(supplied subset of the positive-dimensional Euclidean covariate space)
    (S : Prior.ObservationSystem (P := P) (X := domain)) (n : ℕ) :=
  (S, S.P_Z, Prior.designLaw S, Prior.treatmentDesignLaw S, sampleLaw S.P_Z n)

-- PRIOR: Papers.CateLrNov22.Prior.cate
/-- For [an observation system](hyp:S), the [CATE function](goal) is the treated
outcome regression minus the control outcome regression at each covariate value. -/
def cateIdentification {P : Causalean.PO.POSystem} {X : Type*} [MeasurableSpace X]
    (S : Prior.ObservationSystem (P := P) (X := X)) : X → ℝ := Prior.cate S -- @realizes \theta_0(the measurable treated-minus-control population regression)

-- PRIOR: Papers.CateLrNov22.Prior.overlapAt
-- @node: ass:constant-overlap
/-- For [an observation system](hyp:S), [constant overlap](goal) means that
there is a positive constant below one half such that the propensity lies
between that constant and one minus it almost everywhere under the covariate law. -/
def Assumptions.constantOverlap {P : Causalean.PO.POSystem} {X : Type*} [MeasurableSpace X] -- @realizes c_o(supplied overlap constant in the open interval zero to one half)
    (S : Prior.ObservationSystem (P := P) (X := X)) : Prop :=
  ∃ co : ℝ, Prior.overlapAt S co -- @realizes c_o(existential overlap witness in the open interval zero to one half)

-- PRIOR: Papers.CateLrNov22.Prior.assumption_pin_25
-- @node: ass:pin-1
/-- For [an observation system](hyp:S), [estimated outcome regressions](hyp:hatG),
and [an estimated propensity](hyp:hatM), the [conditional mixed-bias
representation](goal) asserts the existence of two covariate functions such that
[the first is measurable](step:1), [the second is measurable](step:2),
[the first represents the conditional mean of the doubly robust pseudo-outcome
given covariates](step:3), [the second represents the conditional mean of the
product of the induced-weight error and the observed-arm regression error given
covariates](step:4), and [almost everywhere under the covariate law, the first
minus the CATE equals both the negative of the second and the propensity error
times the sum of the treated regression error divided by the estimated propensity
and the control regression error divided by one minus that propensity](step:5). -/
def Assumptions.pin1 {P : Causalean.PO.POSystem} {X : Type*} [MeasurableSpace X]
    (S : Prior.ObservationSystem (P := P) (X := X))
    (hatG : Bool → X → ℝ) (hatM : X → ℝ) : Prop :=
  ∃ meanDR meanProduct : X → ℝ,
    Measurable meanDR ∧ Measurable meanProduct ∧
    (meanDR ∘ Prior.observedX S =ᵐ[P.μ]
      P.μ[fun w => Prior.dr_pseudo_outcome (Prior.observation S w) hatG
        (Prior.inducedWeight hatM) | S.toPOBackdoorSystem.sigmaX]) ∧
    (meanProduct ∘ Prior.observedX S =ᵐ[P.μ]
      P.μ[fun w =>
        (Prior.inducedWeight hatM (Prior.observedD S w) (Prior.observedX S w) -
          Prior.trueWeight S (Prior.observedD S w) (Prior.observedX S w)) *
        (hatG (Prior.observedD S w) (Prior.observedX S w) -
          Prior.outcomeRegression S (Prior.observedD S w) (Prior.observedX S w)) |
        S.toPOBackdoorSystem.sigmaX]) ∧
    ∀ᵐ x ∂Prior.designLaw S,
      meanDR x - cateIdentification S x = -meanProduct x ∧ -- @realizes b(the same conditional pseudo-outcome bias in both identities)
      meanDR x - cateIdentification S x =
        (hatM x - Prior.propensity S x) *
        ((hatG true x - Prior.outcomeRegression S true x) / hatM x +
         (hatG false x - Prior.outcomeRegression S false x) / (1-hatM x))

/-- For [an observation system](hyp:S), the [observed covariate random
variable](goal) returns its factual covariates at each population realization. -/
abbrev observedX := @Papers.CateLrNov22.Prior.observedX -- @realizes X(observed covariate random variable in the potential-outcome model)

/-- For [an observation system](hyp:S), the [observed treatment random
variable](goal) records whether each population realization receives treatment. -/
abbrev observedD := @Papers.CateLrNov22.Prior.observedD -- @realizes D(binary treatment random variable)

/-- For [an observation system](hyp:S), the [observed outcome random
variable](goal) returns its factual real-valued outcome at each population realization. -/
abbrev observedY := @Papers.CateLrNov22.Prior.observedY -- @realizes Y(real observed outcome random variable)

/-- For [an observation system](hyp:S), the [observed random triple](goal)
records covariates, treatment, and outcome at each population realization. -/
abbrev observation := @Papers.CateLrNov22.Prior.observation -- @realizes Z(actual observed covariate treatment outcome triple)

/-- For [an observation system](hyp:S) and [a treatment arm](hyp:a), the
[potential outcome random variable](goal) returns the outcome under that arm
at each population realization. -/
abbrev potentialY := @Papers.CateLrNov22.Prior.potentialY -- @realizes Y(0)(one potential outcome for each Bool arm false or true) ; @realizes Y(1)(one potential outcome for each Bool arm false or true)

/-- For [an observation system](hyp:S), the [design law](goal) is the population
marginal probability distribution of the observed covariates. -/
abbrev designLaw := @Papers.CateLrNov22.Prior.designLaw -- @realizes P_X(population covariate marginal law)

/-- For [an observation system](hyp:S), the [treatment and covariate law](goal)
is the joint population probability distribution of observed treatment and covariates. -/
abbrev treatmentDesignLaw := @Papers.CateLrNov22.Prior.treatmentDesignLaw -- @realizes P_{DX}(joint population law of treatment and covariates)

/-- For [an observation system](hyp:S), the [outcome regressions](goal) are its
chosen measurable representatives of the conditional observed-outcome mean
given treatment and covariates, one for each arm. -/
abbrev outcomeRegression := @Papers.CateLrNov22.Prior.outcomeRegression -- @realizes g_0(one measurable conditional outcome regression per arm)

/-- For [an observation system](hyp:S), the [propensity](goal) is its chosen
measurable representative of the conditional treatment probability given covariates. -/
abbrev propensity := @Papers.CateLrNov22.Prior.propensity -- @realizes m_0(measurable population treatment propensity)

/-- For [an observation system](hyp:S), the [pair of regression residuals](goal)
consists of the observed outcome minus its regression at the observed treatment
and covariates, and the treatment indicator minus its propensity at the observed covariates. -/
abbrev residuals := @Papers.CateLrNov22.Prior.observation_regressions -- @realizes U(outcome and treatment residuals of the actual population regressions) ; @realizes V(outcome and treatment residuals of the actual population regressions)

/-- For [an observation system](hyp:S), the [true inverse propensity weight](goal)
is the reciprocal propensity in the treated arm and the negative reciprocal of
one minus the propensity in the control arm. -/
abbrev trueWeight := @Papers.CateLrNov22.Prior.trueWeight -- @realizes a_0(true inverse propensity weight for the two arms)

/-- Given [a propensity function](hyp:m), [a treatment arm](hyp:a), and
[a covariate value](hyp:x), the [induced inverse propensity weight](goal) is
the reciprocal propensity for treatment and the negative reciprocal of one
minus the propensity for control, evaluated at those covariates. -/
abbrev inducedWeight := @Papers.CateLrNov22.Prior.inducedWeight

-- PRIOR: Papers.CateLrNov22.Prior.cate
-- @node: cateIdentification_regression
/-- In an observation system, [the CATE equals the treated outcome regression
minus the control outcome regression almost everywhere under the covariate law](goal). -/
lemma cateIdentification_regression {P : Causalean.PO.POSystem} {X : Type*} [MeasurableSpace X]
    (S : Prior.ObservationSystem (P := P) (X := X)) :
    ∀ᵐ x ∂Prior.designLaw S,
      cateIdentification S x = Prior.outcomeRegression S true x -
        Prior.outcomeRegression S false x := by
  exact Filter.Eventually.of_forall (fun _ => rfl)

-- @node: cateIdentification_spec
/-- If [the control potential outcome is integrable](hyp:hY0), [the treated
potential outcome is integrable](hyp:hY1), [the observed outcome agrees with the
potential outcome under the observed treatment almost surely](hyp:hcons),
[the potential outcomes and treatment are conditionally independent given
covariates](hyp:hind), and [the propensity is bounded away from zero and one
almost everywhere](hyp:hov), then [the conditional mean of the treated-minus-control
potential outcome given covariates equals the CATE evaluated at the observed
covariates, almost surely](goal). -/
lemma cateIdentification_spec {P : Causalean.PO.POSystem} {X : Type*} [MeasurableSpace X]
    (S : Prior.ObservationSystem (P := P) (X := X))
    (hY0 : Integrable (Prior.potentialY S false) P.μ)
    (hY1 : Integrable (Prior.potentialY S true) P.μ)
    (hcons : Assumptions.unconfoundednessConsistency S)
    (hind : Assumptions.unconfoundednessIndependence S) (hov : Assumptions.constantOverlap S) :
    P.μ[fun w => Prior.potentialY S true w-Prior.potentialY S false w |
      S.toPOBackdoorSystem.sigmaX] =ᵐ[P.μ]
      fun w => cateIdentification S (Prior.observedX S w) := by
  obtain ⟨co, hco⟩ := hov
  have htrue := potentialOutcome_condExp_arm S true hY1 hcons hind co hco
  have hfalse := potentialOutcome_condExp_arm S false hY0 hcons hind co hco
  filter_upwards [condExp_sub hY1 hY0 S.toPOBackdoorSystem.sigmaX,
    htrue, hfalse] with w hsub ht hf
  change P.μ[Prior.potentialY S true - Prior.potentialY S false |
    S.toPOBackdoorSystem.sigmaX] w = _
  simpa only [Pi.sub_apply, ht, hf, cateIdentification, Prior.cate] using hsub

-- PRIOR: Papers.CateLrNov22.Prior.cate
-- @node: def:cate-identification
/-- For [an observation system](hyp:S), the [CATE identification bundle](goal)
collects the treated-minus-control regression function, its almost-everywhere
regression identity, and the assertion that, under integrability of both potential
outcomes, consistency, unconfoundedness, and constant overlap, it represents the
conditional mean of the individual treatment effect given covariates. -/
def cateIdentificationBundle {P : Causalean.PO.POSystem} {X : Type*} [MeasurableSpace X]
    (S : Prior.ObservationSystem (P := P) (X := X)) :=
  PProd.mk (cateIdentification S)
    (And.intro (cateIdentification_regression S) (@cateIdentification_spec P X _ S))
-- clause: theta_0 is the conditional mean of Y(1)-Y(0) given X — realized by cateIdentification_spec
-- clause: theta_0 equals g_0(1,x)-g_0(0,x) for P_X-almost every x — realized by cateIdentification_regression

end
end Papers.CateLrNov22
