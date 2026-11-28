module
public import Papers.CateLrNov22.Prior.Helpers.Common
public import Causalean.PO.ID.Exact.ATE
public import Causalean.Mathlib.Analysis.ClipInterval
public import Mathlib.Probability.Independence.Conditional

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

@[expose] public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
noncomputable section
variable {P : Causalean.PO.POSystem} {X : Type*} [MeasurableSpace X]
/-- An [observation system](goal) consists of potential-outcome data with covariates,
two outcome regressions and a propensity function, such that [both arm regressions
are measurable](step:1), [the propensity is measurable](step:2), [its values lie
between zero and one](step:3), [the regressions represent the conditional mean of
the observed outcome given treatment and covariates](step:4), [the propensity
represents the conditional mean of the treatment indicator given covariates](step:5),
and [the observed outcome is integrable](step:6). -/
abbrev ObservationSystem :=
  {data : Causalean.PO.POBackdoorSystem P X × (Bool → X → ℝ) × (X → ℝ) //
    (∀ a, Measurable (data.2.1 a)) ∧
    Measurable data.2.2 ∧
    (∀ x, 0 ≤ data.2.2 x ∧ data.2.2 x ≤ 1) ∧
    (P.μ[data.1.factualY |
      MeasurableSpace.comap (fun w => (data.1.factualD w, data.1.factualX w)) inferInstance]
      =ᵐ[P.μ] fun w => data.2.1 (data.1.factualD w) (data.1.factualX w)) ∧
    (P.μ[fun w => if data.1.factualD w then (1 : ℝ) else 0 | data.1.sigmaX]
      =ᵐ[P.μ] fun w => data.2.2 (data.1.factualX w)) ∧
    Integrable data.1.factualY P.μ}

namespace ObservationSystem
/-- For [an observation system](hyp:S), the [underlying potential-outcome system
with covariates](goal) retains its treatment and outcome random variables. -/
def toPOBackdoorSystem (S : ObservationSystem (P := P) (X := X)) :
    Causalean.PO.POBackdoorSystem P X := S.1.1
/-- For [an observation system](hyp:S), the [pair of outcome regression
functions](goal) is its chosen conditional-mean representative for each treatment arm. -/
def μ_val (S : ObservationSystem (P := P) (X := X)) : Bool → X → ℝ := S.1.2.1
/-- For [an observation system](hyp:S), the [propensity function](goal) is its
chosen representative of the conditional probability of treatment given covariates. -/
def e_val (S : ObservationSystem (P := P) (X := X)) : X → ℝ := S.1.2.2
/-- For [an observation system](hyp:S), the [observed random triple](goal)
records covariates, treatment and the observed outcome at each population realization. -/
def factualZ (S : ObservationSystem (P := P) (X := X)) : P.Ω → Observation X :=
  fun w => (S.toPOBackdoorSystem.factualX w, S.toPOBackdoorSystem.factualD w,
    S.toPOBackdoorSystem.factualY w)
/-- For [an observation system](hyp:S), the [covariate distribution](goal) is
the population probability law transported through the observed covariates. -/
def P_X (S : ObservationSystem (P := P) (X := X)) : Measure X :=
  P.μ.map S.toPOBackdoorSystem.factualX
/-- For [an observation system](hyp:S), the [joint observation distribution](goal)
is the population probability law of covariates, treatment and the observed outcome. -/
def P_Z (S : ObservationSystem (P := P) (X := X)) : Measure (Observation X) :=
  P.μ.map S.factualZ
/-- In [an observation system](hyp:S), [the observed outcome is integrable under the
population probability law](goal). -/
lemma factualY_integrable (S : ObservationSystem (P := P) (X := X)) :
    Integrable S.toPOBackdoorSystem.factualY P.μ := S.2.2.2.2.2.2
end ObservationSystem

/-- Under [a population measure](hyp:mu), [conditional indicator factorization](goal)
requires that, given [covariates](hyp:Xv), the conditional expectation of the product
of indicators for any measurable event of [the control and treated potential
outcomes](hyp:Y0,Y1) and any measurable event of [treatment](hyp:D) equals the
product of their conditional expectations, almost surely. -/
def conditionalIndicatorFactorization {Omega X : Type*} [MeasurableSpace Omega] [MeasurableSpace X]
    (mu : Measure Omega) (Xv : Omega → X) (D : Omega → Bool) (Y0 Y1 : Omega → ℝ) : Prop :=
  ∀ A : Set (ℝ × ℝ), MeasurableSet A → ∀ B : Set Bool, MeasurableSet B →
    mu[fun w => A.indicator (fun _ => (1 : ℝ)) (Y1 w,Y0 w) *
        B.indicator (fun _ => (1 : ℝ)) (D w) | MeasurableSpace.comap Xv inferInstance] =ᵐ[mu]
    fun w => mu[fun z => A.indicator (fun _ => (1 : ℝ)) (Y1 z,Y0 z) |
        MeasurableSpace.comap Xv inferInstance] w *
      mu[fun z => B.indicator (fun _ => (1 : ℝ)) (D z) |
        MeasurableSpace.comap Xv inferInstance] w
variable (S : ObservationSystem (P := P) (X := X))
/-- For [an observation system](hyp:S), the [observed covariate random
variable](goal) returns its factual covariates at each population realization. -/
def observedX : P.Ω → X := S.toPOBackdoorSystem.factualX
/-- For [an observation system](hyp:S), the [observed treatment random
variable](goal) returns its factual binary treatment at each population realization. -/
def observedD : P.Ω → Bool := S.toPOBackdoorSystem.factualD
/-- For [an observation system](hyp:S), the [observed outcome random
variable](goal) returns its factual real outcome at each population realization. -/
def observedY : P.Ω → ℝ := S.toPOBackdoorSystem.factualY
/-- For [an observation system](hyp:S) and [a treatment arm](hyp:a), the
[potential outcome random variable](goal) is the outcome under that arm. -/
def potentialY (a : Bool) : P.Ω → ℝ := S.toPOBackdoorSystem.YofD a
/-- For [an observation system](hyp:S), the [observation random variable](goal)
records its factual covariates, binary treatment and real outcome together. -/
def observation : P.Ω → Observation X := S.factualZ
/-- For [an observation system](hyp:S), the [design distribution](goal) is
the marginal population law of its observed covariates. -/
def designLaw : Measure X := S.P_X
/-- For [an observation system](hyp:S), the [treatment and covariate
distribution](goal) is the population law of the ordered pair of observed treatment
and observed covariates. -/
def treatmentDesignLaw : Measure (Bool × X) :=
  P.μ.map (fun omega => (observedD S omega, observedX S omega))
/-- For [an observation system](hyp:S), the [outcome regression](goal) assigns
to each treatment arm and covariate value its chosen conditional-mean representative. -/
def outcomeRegression : Bool → X → ℝ := S.μ_val
/-- For [an observation system](hyp:S), the [propensity](goal) assigns to
each covariate value its chosen conditional treatment-probability representative. -/
def propensity : X → ℝ := S.e_val
/-- For [an observation system](hyp:S), the [CATE function](goal) is the
treated outcome regression minus the control outcome regression at each covariate value. -/
def cate : X → ℝ := fun x => outcomeRegression S true x - outcomeRegression S false x
/-- For [an observation system](hyp:S), the [pair of regression residuals](goal)
consists of the observed outcome minus its regression at the observed treatment and
covariates, and the real-valued treatment indicator minus its propensity. -/
def observation_regressions : (P.Ω → ℝ) × (P.Ω → ℝ) :=
  (fun omega => observedY S omega - outcomeRegression S (observedD S omega) (observedX S omega),
   fun omega => (if observedD S omega then 1 else 0) - propensity S (observedX S omega))
/-- For [an observation system](hyp:S), [consistency](goal) means that the
observed outcome almost surely equals the treated potential outcome when treated
and the control potential outcome otherwise. -/
def assumption_unconfoundedness_consistency : Prop :=
  observedY S =ᵐ[P.μ] fun omega =>
    if observedD S omega then potentialY S true omega else potentialY S false omega
/-- For [an observation system](hyp:S), [unconfoundedness](goal) requires
conditional indicator factorization between the pair of potential outcomes and
treatment given the observed covariates. -/
def assumption_unconfoundedness_independence : Prop :=
  conditionalIndicatorFactorization P.μ (observedX S) (observedD S)
    (potentialY S false) (potentialY S true)
/-- For [an observation system](hyp:S) and [an overlap bound](hyp:co),
[overlap at that bound](goal) requires that [the bound is positive](step:1),
[it is below one half](step:2), and [the propensity lies between the bound and
one minus the bound almost surely under the covariate distribution](step:3). -/
def overlapAt (co : ℝ) : Prop :=
  0 < co ∧ co < 1 / 2 ∧
  ∀ᵐ x ∂designLaw S, co ≤ propensity S x ∧ propensity S x ≤ 1 - co
/-- For [an observation system](hyp:S), [constant overlap](goal) means there
exists a positive bound below one half such that the propensity lies between that
bound and one minus it almost surely under the covariate distribution. -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
def assumption_constant_overlap : Prop := ∃ co : ℝ, overlapAt S co
/-- For [an observation system](hyp:S), [assumption pin-7](goal) is
consistency: the observed outcome almost surely equals the potential outcome
corresponding to the observed treatment. -/
def assumption_pin_7 : Prop := assumption_unconfoundedness_consistency S
/-- Given [a propensity function](hyp:m), [a treatment arm](hyp:a) and
[a covariate value](hyp:x), the [induced inverse propensity weight](goal) is
the reciprocal propensity for treatment and minus the reciprocal of one minus
the propensity for control. -/
def inducedWeight (m : X → ℝ) (a : Bool) (x : X) : ℝ :=
  (if a then 1 else 0) / m x - (if a then 0 else 1) / (1 - m x)
/-- For [an observation system](hyp:S), the [true inverse propensity
weight](goal) is the reciprocal propensity for treatment and minus the reciprocal
control probability for control. -/
def trueWeight : Bool → X → ℝ := inducedWeight (propensity S)
/-- Given [an observed covariate, treatment and outcome triple](hyp:z),
[arm-specific outcome regressions](hyp:g) and [arm-specific weights](hyp:a),
the [doubly robust pseudo-outcome](goal) is the treated-minus-control regression
contrast plus the observed-arm weight times the observed outcome residual. -/
def dr_pseudo_outcome (z : Observation X) (g a : Bool → X → ℝ) : ℝ :=
  g true z.1 - g false z.1 + a z.2.1 z.1 * (z.2.2 - g z.2.1 z.1)
/-- Given [estimated outcome regressions](hyp:hatG), [estimated arm-specific
weights](hyp:hatA), [reference outcome regressions](hyp:g0) and [reference
arm-specific weights](hyp:a0), the [mixed-bias error pair](goal) consists of
the pointwise estimated-minus-reference regression and weight differences. -/
def mixed_bias_errors (hatG hatA g0 a0 : Bool → X → ℝ) :
    (Bool → X → ℝ) × (Bool → X → ℝ) :=
  (fun a x => hatG a x - g0 a x, fun a x => hatA a x - a0 a x)
/-- For [an observation system](hyp:S), [a lower outcome endpoint](hyp:Ymin),
[an upper endpoint](hyp:Ymax) and [an interval length](hyp:MY), the
[bounded-outcome condition](goal) requires that [the lower endpoint does not
exceed the upper endpoint](step:1), [the length equals their difference](step:2),
and [the observed outcome lies between them almost surely](step:3). -/
def intervalOutcome (Ymin Ymax MY : ℝ) : Prop :=
  Ymin ≤ Ymax ∧ MY = Ymax - Ymin ∧
  ∀ᵐ omega ∂P.μ, Ymin ≤ observedY S omega ∧ observedY S omega ≤ Ymax
/-- For [an observation system](hyp:S), [a lower outcome endpoint](hyp:Ymin),
[an upper endpoint](hyp:Ymax) and [an interval length](hyp:MY), the
[outcome assumption for the RKHS upper bound](goal) requires ordered endpoints,
length equal to their difference and an observed outcome almost surely in that interval. -/
def assumption_lr_rkhs_upper_outcome (Ymin Ymax MY : ℝ) : Prop :=
  intervalOutcome S Ymin Ymax MY
/-- For [an observation system](hyp:S), [a lower outcome endpoint](hyp:Ymin),
[an upper endpoint](hyp:Ymax) and [an interval length](hyp:MY), the
[outcome assumption for the best linear predictor upper bound](goal) requires
ordered endpoints, length equal to their difference and an observed outcome
almost surely in that interval. -/
def assumption_lr_blp_outcome (Ymin Ymax MY : ℝ) : Prop :=
  intervalOutcome S Ymin Ymax MY
/-- For [an outcome interval length](hyp:MY), [assumption bk-1](goal)
requires that this length be strictly positive. -/
def assumption_bk_1 (MY : ℝ) : Prop := 0 < MY
/-- Given [fixed estimated outcome regressions](hyp:hatG), [a fixed estimated
propensity](hyp:hatM), [an overlap bound](hyp:co), [a lower outcome
endpoint](hyp:Ymin) and [an upper outcome endpoint](hyp:Ymax), the
[fixed-nuisance mixed-bias assumption](goal) requires [measurable regressions
in both arms](step:1), [a measurable propensity](step:2), [propensity values
between the overlap bound and one minus it everywhere](step:3), and [regression
values between the outcome endpoints in both arms everywhere](step:4). -/
def assumption_mixed_bias_fixed (hatG : Bool → X → ℝ) (hatM : X → ℝ)
    (co Ymin Ymax : ℝ) : Prop :=
  (∀ a, Measurable (hatG a)) ∧ Measurable hatM ∧
  (∀ x, co ≤ hatM x ∧ hatM x ≤ 1 - co) ∧
  (∀ a x, Ymin ≤ hatG a x ∧ hatG a x ≤ Ymax)
/-- For [a nuisance-error exponent, possibly infinity](hyp:r), the
[first nuisance-error assumption](goal) requires that the exponent be at least one. -/
def assumption_nuisance_error_1 (r : ℝ≥0∞) : Prop := 1 ≤ r
/-- Given [a regression error radius](hyp:epsilonG) and [a propensity error
radius](hyp:epsilonM), the [third nuisance-error assumption](goal) requires
[a nonnegative regression radius](step:1) and [a nonnegative propensity radius](step:2). -/
def assumption_nuisance_error_3 (epsilonG epsilonM : ℝ) : Prop :=
  0 ≤ epsilonG ∧
  0 ≤ epsilonM
/-- For [a collection of evaluation folds](hyp:fold), the [balanced-fold
condition](goal) requires [at least one fold](step:1), [no more folds than
observations](step:2), [each observation to belong to exactly one fold](step:3),
and [any fold to have at most one more observation than any other fold](step:4). -/
def balancedFolds {n L : ℕ} (fold : Fin L → Finset (Fin n)) : Prop :=
  1 ≤ L ∧ L ≤ n ∧
  (∀ i : Fin n, ∃! k : Fin L, i ∈ fold k) ∧
  (∀ j k : Fin L, (fold j).card ≤ (fold k).card + 1)
/-- For [a collection of evaluation folds](hyp:fold), the [type of fold-specific
outcome regression procedures](goal) consists of real-valued functions that, for
each fold, take observations outside that fold together with a treatment arm and
covariate value as inputs. -/
abbrev FoldRegression {n L : ℕ} (fold : Fin L → Finset (Fin n)) :=
  ∀ k : Fin L, (({i : Fin n // i ∉ fold k} → Observation X) × (Bool × X)) → ℝ
/-- For [a collection of evaluation folds](hyp:fold), the [type of fold-specific
propensity procedures](goal) consists of real-valued functions that, for each
fold, take observations outside that fold and a covariate value as inputs. -/
abbrev FoldPropensity {n L : ℕ} (fold : Fin L → Finset (Fin n)) :=
  ∀ k : Fin L, (({i : Fin n // i ∉ fold k} → Observation X) × X) → ℝ
/-- For [a collection of evaluation folds](hyp:fold), the [type of nuisance
inputs](goal) allows either a supplied pair of outcome regression and propensity
functions, or a pair of fold-specific regression and propensity procedures using
only observations outside each evaluation fold. -/
abbrev NuisanceInput {n L : ℕ} (fold : Fin L → Finset (Fin n)) :=
  ((Bool → X → ℝ) × (X → ℝ)) ⊕
    (FoldRegression (X := X) fold × FoldPropensity (X := X) fold)
/-- For [evaluation folds](hyp:fold) and [either fixed arm-specific outcome regressions
and a fixed propensity function, or regression and propensity fitting procedures
that use observations outside each evaluation fold](hyp:input), the [fold-specific regression procedure](goal)
[uses the supplied regressions without using training observations](step:1) in
the supplied-pair case, and [uses the regression fitting procedure](step:2) otherwise. -/
def nuisanceRegression {n L : ℕ} (fold : Fin L → Finset (Fin n))
    (input : NuisanceInput (X := X) fold) : FoldRegression (X := X) fold :=
  match input with
  | .inl supplied => fun _ p => supplied.1 p.2.1 p.2.2
  | .inr fitted => fitted.1
/-- For [evaluation folds](hyp:fold) and [either fixed arm-specific outcome regressions
and a fixed propensity function, or regression and propensity fitting procedures
that use observations outside each evaluation fold](hyp:input), the [fold-specific propensity procedure](goal)
[uses the supplied propensity without using training observations](step:1) in
the supplied-pair case, and [uses the propensity fitting procedure](step:2) otherwise. -/
def nuisancePropensity {n L : ℕ} (fold : Fin L → Finset (Fin n))
    (input : NuisanceInput (X := X) fold) : FoldPropensity (X := X) fold :=
  match input with
  | .inl supplied => fun _ p => supplied.2 p.2
  | .inr fitted => fitted.2
/-- For [evaluation folds](hyp:fold), [either fixed arm-specific outcome regressions
and a fixed propensity function, or regression and propensity fitting procedures
that use observations outside each evaluation fold](hyp:input), and [a nuisance failure bound](hyp:deltaNuis), the
[fourth nuisance-error assumption](goal) requires [a zero failure bound whenever
there is only one fold](step:1) and [exactly one fold and a zero failure bound for
a supplied pair, with no additional restriction for fitting procedures](step:2). -/
def assumption_nuisance_error_4 {n L : ℕ} (fold : Fin L → Finset (Fin n))
    (input : NuisanceInput (X := X) fold) (deltaNuis : ℝ) : Prop :=
  (L = 1 → deltaNuis = 0) ∧
  match input with
  | .inl _ => L = 1 ∧ deltaNuis = 0
  | .inr _ => True
/-- Given [evaluation folds](hyp:fold), [a regression fitting procedure](hyp:rawG),
[a lower outcome endpoint](hyp:Ymin), [an upper outcome endpoint](hyp:Ymax),
[an observed sample](hyp:s), [an evaluation fold](hyp:k), [a treatment arm](hyp:a),
and [a covariate value](hyp:x), the [clipped regression prediction](goal) applies
the procedure to observations outside that fold, raises its prediction to at
least the lower endpoint, and then lowers it to at most the upper endpoint. -/
def clippedRegression {n L : ℕ} (fold : Fin L → Finset (Fin n))
    (rawG : FoldRegression (X := X) fold) (Ymin Ymax : ℝ)
    (s : Sample X n) (k : Fin L) (a : Bool) (x : X) : ℝ :=
  min (max (rawG k ((fun i => s i.1), (a, x))) Ymin) Ymax
/-- Given [evaluation folds](hyp:fold), [a propensity fitting procedure](hyp:rawM),
[an overlap bound](hyp:co), [an observed sample](hyp:s), [an evaluation fold](hyp:k),
and [a covariate value](hyp:x), the [clipped propensity prediction](goal) applies
the procedure to observations outside that fold, raises its prediction to at
least the overlap bound, and then lowers it to at most one minus that bound. -/
def clippedPropensity {n L : ℕ} (fold : Fin L → Finset (Fin n))
    (rawM : FoldPropensity (X := X) fold) (co : ℝ)
    (s : Sample X n) (k : Fin L) (x : X) : ℝ :=
  min (max (rawM k ((fun i => s i.1), x)) co) (1 - co)
/-- Given [evaluation folds](hyp:fold), [regression fitting procedures](hyp:rawG),
[propensity fitting procedures](hyp:rawM), [an overlap bound](hyp:co),
[a lower outcome endpoint](hyp:Ymin), [an upper outcome endpoint](hyp:Ymax),
[an observed sample](hyp:s), and [a candidate treatment-effect function](hyp:theta),
the [cross-fitted squared loss](goal) sums squared differences between the candidate
and the doubly robust pseudo-outcomes over each evaluation fold and divides by
the sample size, using clipped nuisance predictions trained outside each fold. -/
def crossFitLoss {n L : ℕ} (fold : Fin L → Finset (Fin n))
    (rawG : FoldRegression (X := X) fold) (rawM : FoldPropensity (X := X) fold)
    (co Ymin Ymax : ℝ) (s : Sample X n) (theta : X → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k : Fin L, ∑ i ∈ fold k,
    (dr_pseudo_outcome (s i) (clippedRegression fold rawG Ymin Ymax s k)
      (inducedWeight (clippedPropensity fold rawM co s k)) - theta (s i).1) ^ 2
/-- Given [evaluation folds](hyp:fold) that [are balanced](hyp:hfold),
[regression procedures](hyp:rawG) that [are jointly measurable for each fold](hyp:hreg),
[propensity procedures](hyp:rawM) that [are jointly measurable for each fold](hyp:hprop),
[an overlap bound](hyp:co) that [is positive and below one half](hyp:hoverlap),
[a lower outcome endpoint](hyp:Ymin) and [an upper outcome endpoint](hyp:Ymax)
that [are ordered](hyp:hinterval), and [a candidate function class](hyp:C), the
[general doubly robust estimator](goal) returns [a chosen function of the sample
and covariates that is jointly measurable, belongs to the candidate class for
every sample, and minimizes the clipped cross-fitted squared loss over that
class](hyp:choice). -/
def general_dr {n L : ℕ} (fold : Fin L → Finset (Fin n))
    (hfold : balancedFolds fold)
    (rawG : FoldRegression (X := X) fold) (rawM : FoldPropensity (X := X) fold)
    (hreg : ∀ k, Measurable (rawG k)) (hprop : ∀ k, Measurable (rawM k))
    (co Ymin Ymax : ℝ) (hoverlap : 0 < co ∧ co < 1/2) (hinterval : Ymin ≤ Ymax)
    (C : Set (X → ℝ))
    (choice : {theta : Sample X n → X → ℝ //
      Measurable (fun p : Sample X n × X => theta p.1 p.2) ∧
      ∀ s, theta s ∈ C ∧ ∀ f ∈ C,
        crossFitLoss fold rawG rawM co Ymin Ymax s (theta s) ≤
          crossFitLoss fold rawG rawM co Ymin Ymax s f}) : Sample X n → X → ℝ := choice.1
/-- For [an observation system](hyp:S), [evaluation folds](hyp:fold),
[regression procedures](hyp:rawG), [propensity procedures](hyp:rawM),
[an overlap bound](hyp:co), [a lower outcome endpoint](hyp:Ymin),
[an upper outcome endpoint](hyp:Ymax), and [an observed sample](hyp:s), the
[cross-fitting error values](goal) comprise each fold's share of the sample,
its clipped regression minus the true regression in each arm, and its induced
inverse propensity weight minus the true weight in each arm. -/
def crossFittingErrorValues {n L : ℕ} (fold : Fin L → Finset (Fin n))
    (rawG : FoldRegression (X := X) fold) (rawM : FoldPropensity (X := X) fold)
    (co Ymin Ymax : ℝ) (s : Sample X n) :
    (Fin L → ℝ) × (Fin L → Bool → X → ℝ) × (Fin L → Bool → X → ℝ) :=
  (fun k => ((fold k).card : ℝ) / n,
   fun k a x => clippedRegression fold rawG Ymin Ymax s k a x - outcomeRegression S a x,
   fun k a x => inducedWeight (clippedPropensity fold rawM co s k) a x - trueWeight S a x)
/-- For [an observation system](hyp:S), [evaluation folds](hyp:fold) that
[are balanced](hyp:hfold), [regression procedures](hyp:rawG) that [are jointly
measurable for each fold](hyp:hreg), [propensity procedures](hyp:rawM) that
[are jointly measurable for each fold](hyp:hprop), [an overlap bound](hyp:co)
that [is positive and below one half](hyp:hoverlap), [a lower outcome endpoint](hyp:Ymin)
and [an upper outcome endpoint](hyp:Ymax) that [are ordered](hyp:hinterval),
[a fixed training sample](hyp:sample), and [an evaluation fold](hyp:k), the
[conditional fold bias](goal) is the conditional expectation of the doubly robust
pseudo-outcome given fresh covariates, using clipped nuisances trained outside
that fold, minus the CATE at those covariates. -/
def cross_fitting_bias {n L : ℕ} (fold : Fin L → Finset (Fin n))
    (hfold : balancedFolds fold)
    (rawG : FoldRegression (X := X) fold) (rawM : FoldPropensity (X := X) fold)
    (hreg : ∀ k, Measurable (rawG k)) (hprop : ∀ k, Measurable (rawM k))
    (co Ymin Ymax : ℝ) (hoverlap : 0 < co ∧ co < 1/2) (hinterval : Ymin ≤ Ymax)
    (sample : Sample X n) (k : Fin L) : P.Ω → ℝ :=
  fun omega => P.μ[fun w => dr_pseudo_outcome (observation S w)
      (clippedRegression fold rawG Ymin Ymax sample k)
      (inducedWeight (clippedPropensity fold rawM co sample k)) |
      S.toPOBackdoorSystem.sigmaX] omega - cate S (observedX S omega)

/-- For [an observation system](hyp:S), [a population norm exponent, possibly
infinity](hyp:r), [sample- and fold-dependent regression estimates](hyp:hatG),
[sample- and fold-dependent propensity estimates](hyp:hatM), [a regression error
radius](hyp:epsilonG), [a propensity error radius](hyp:epsilonM), [a nuisance
failure bound](hyp:deltaNuis), and [an event of samples](hyp:E), the
[second nuisance-error assumption](goal) requires [the event to be measurable](step:1),
[the failure bound to be nonnegative](step:2), [the failure bound to be at most
one](step:3), [the event to have probability at least one minus the failure
bound under independent sampling from the observation distribution](step:4),
and [every sample in the event to satisfy the regression population norm bound
in every fold and arm and the propensity population norm bound in every fold](step:5). -/
def assumption_nuisance_error_2 {n L : ℕ} (r : ℝ≥0∞)
    (hatG : Sample X n → Fin L → Bool → X → ℝ)
    (hatM : Sample X n → Fin L → X → ℝ)
    (epsilonG epsilonM deltaNuis : ℝ) (E : Set (Sample X n)) : Prop :=
  MeasurableSet E ∧ 0 ≤ deltaNuis ∧ deltaNuis ≤ 1 ∧
  ENNReal.ofReal (1 - deltaNuis) ≤ sampleLaw S.P_Z n E ∧
  ∀ s ∈ E, (∀ k a, eLpNorm (fun x => hatG s k a x - outcomeRegression S a x)
      r (designLaw S) ≤ ENNReal.ofReal epsilonG) ∧
    (∀ k, eLpNorm (fun x => hatM s k x - propensity S x)
      r (designLaw S) ≤ ENNReal.ofReal epsilonM)
/-- For [an observation system](hyp:S), [a nuisance norm exponent](hyp:r),
[evaluation folds](hyp:fold), [either fixed arm-specific outcome regressions and a
fixed propensity function, or regression and propensity fitting procedures that
use observations outside each evaluation fold](hyp:input), [an overlap bound](hyp:co), [a lower outcome endpoint](hyp:Ymin),
[an upper outcome endpoint](hyp:Ymax), [the outcome interval length](hyp:MY),
[a regression error radius](hyp:eg), [a propensity error radius](hyp:em),
[a confidence failure probability](hyp:delta), [a nuisance failure bound](hyp:deltaNuis),
and [an event of samples with controlled nuisance errors](hyp:E), the
[common observation conditions for the upper bounds](goal) first [select the
regression procedures from the nuisance input](step:1), then [select the propensity
procedures from that input](step:2), and require [an exponent at least two,
balanced folds, measurable regression and propensity procedures, consistency,
unconfoundedness, overlap at the given bound, all four nuisance-error assumptions
for the clipped estimates and the given event and error bounds, outcomes in the
given interval with the given length, assumption pin-7, and a confidence failure
probability strictly between zero and one](step:3). -/
def upperObservationConditions {n L : ℕ} (r : ℝ≥0∞)
    (fold : Fin L → Finset (Fin n)) (input : NuisanceInput (X := X) fold)
    (co Ymin Ymax MY eg em delta deltaNuis : ℝ) (E : Set (Sample X n)) : Prop :=
  let rawG := nuisanceRegression fold input
  let rawM := nuisancePropensity fold input
  2 ≤ r ∧ balancedFolds fold ∧
  (∀ k, Measurable (rawG k)) ∧ (∀ k, Measurable (rawM k)) ∧
  assumption_unconfoundedness_consistency S ∧ assumption_unconfoundedness_independence S ∧
  overlapAt S co ∧ assumption_nuisance_error_1 r ∧
  assumption_nuisance_error_2 S r (clippedRegression fold rawG Ymin Ymax)
    (clippedPropensity fold rawM co) eg em deltaNuis E ∧
  assumption_nuisance_error_3 eg em ∧ assumption_nuisance_error_4 fold input deltaNuis ∧
  intervalOutcome S Ymin Ymax MY ∧ assumption_pin_7 S ∧ 0 < delta ∧ delta < 1
end
end Papers.CateLrNov22.Prior
