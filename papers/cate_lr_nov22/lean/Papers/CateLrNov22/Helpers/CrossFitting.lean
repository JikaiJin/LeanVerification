module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Kernel
public import Papers.CateLrNov22.Prior.Helpers.Kernel
public import Papers.CateLrNov22.Prior.Helpers.Observation
public import Papers.CateLrNov22.Prior.Helpers.Projection
public import Papers.CateLrNov22.Prior.Helpers.FoldWeights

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

-- PRIOR: Papers.CateLrNov22.Prior.dr_pseudo_outcome
-- @node: def:dr-pseudo-outcome
/-- The [doubly robust pseudo-outcome](goal) is the treated-minus-control regression contrast plus the observed-arm weight times the observed outcome residual. -/
def drPseudoOutcome := @Papers.CateLrNov22.Prior.dr_pseudo_outcome -- @realizes Y_{\mathrm{DR}}(exact regression contrast plus arbitrary arm weight times observed-arm residual) ; @realizes Y_{\rm DR}(exact regression contrast plus arbitrary arm weight times observed-arm residual) ; @realizes Y_{\dr}(exact regression contrast plus arbitrary arm weight times observed-arm residual) ; @realizes a(exact regression contrast plus arbitrary arm weight times observed-arm residual)

-- PRIOR: Papers.CateLrNov22.Prior.general_dr
-- @node: def:general-dr
/-- The [general doubly robust estimator](goal) returns the chosen jointly measurable member of the candidate class that minimizes cross-fitted squared loss, using balanced folds and nuisance predictions fitted outside each fold and clipped to the known outcome and overlap intervals. -/
def generalDr := @Papers.CateLrNov22.Prior.general_dr -- @realizes \hat\theta(actual balanced-fold clipped empirical squared-loss minimizer) ; @realizes L(actual balanced-fold clipped empirical squared-loss minimizer) ; @realizes I_k(actual balanced-fold clipped empirical squared-loss minimizer)

-- PRIOR: Papers.CateLrNov22.Prior.mixed_bias_errors
-- @node: def:mixed-bias-errors
/-- The [mixed-bias errors](goal) are the pointwise differences between fitted and reference outcome regressions and between fitted and reference arm-specific weights. -/
def mixedBiasErrors := @Papers.CateLrNov22.Prior.mixed_bias_errors -- @realizes \nu_g(pointwise fitted-minus-population regression and inverse-weight errors) ; @realizes \nu_a(pointwise fitted-minus-population regression and inverse-weight errors)

-- PRIOR: Papers.CateLrNov22.Prior.intervalOutcome
-- @node: ass:outcome-bounded
/-- The [bounded-outcome assumption](goal) requires ordered outcome endpoints, an interval length equal to their difference, and an observed outcome lying in that interval almost surely. -/
def Assumptions.outcomeBounded := @Papers.CateLrNov22.Prior.intervalOutcome -- @realizes M_Y(known outcome interval length equal to the endpoint difference) ; @realizes Y_{\min}(known lower endpoint of the observed outcome interval) ; @realizes Y_{\max}(known upper endpoint of the observed outcome interval)

-- PRIOR: Papers.CateLrNov22.Prior.assumption_lr_rkhs_upper_outcome
-- @node: ass:lr-rkhs-upper-outcomes
/-- The [outcome assumption for the RKHS upper bound](goal) requires ordered outcome endpoints, an interval length equal to their difference, and an observed outcome lying in that interval almost surely. -/
def Assumptions.lrRkhsUpperOutcomes := @Papers.CateLrNov22.Prior.assumption_lr_rkhs_upper_outcome

-- PRIOR: Papers.CateLrNov22.Prior.assumption_lr_blp_outcome
-- @node: ass:lr-blp-upper-outcomes
/-- The [outcome assumption for the best linear predictor upper bound](goal) requires ordered outcome endpoints, an interval length equal to their difference, and an observed outcome lying in that interval almost surely. -/
def Assumptions.lrBlpUpperOutcomes := @Papers.CateLrNov22.Prior.assumption_lr_blp_outcome

-- PRIOR: Papers.CateLrNov22.Prior.assumption_nuisance_error_2
-- @node: ass:nuisance-error-event
/-- For [an observation system](hyp:S), [a population norm exponent](hyp:r), [sample- and fold-dependent regression estimates](hyp:hatG), [sample- and fold-dependent propensity estimates](hyp:hatM), [a regression error bound](hyp:eg), [a propensity error bound](hyp:em), and [a failure probability bound](hyp:dn), the [nuisance-error event assumption](goal) asserts that there exists a measurable sample event with probability at least one minus the failure bound, which lies between zero and one, on which every fold's regression errors in both arms and propensity error satisfy the respective population norm bounds. -/
def Assumptions.nuisanceErrorEvent {P : Causalean.PO.POSystem} {X : Type*} [MeasurableSpace X]
    (S : Prior.ObservationSystem (P := P) (X := X)) {n L : ℕ} (r : ℝ≥0∞)
    (hatG : Sample X n → Fin L → Bool → X → ℝ)
    (hatM : Sample X n → Fin L → X → ℝ) (eg em dn : ℝ) : Prop :=
  ∃ E : Set (Sample X n), Prior.assumption_nuisance_error_2 S r hatG hatM eg em dn E -- @realizes \mathcal E_{\rm nuis}(one existential measurable event controlling all folds and both arms) ; @realizes \delta_{\rm nuis}(nonrandom failure bound on that same event)

-- @node: ass:predictions-measurable
/-- For [evaluation folds](hyp:fold), [regression fitting procedures](hyp:rawG), and [propensity fitting procedures](hyp:rawM), [prediction measurability](goal) requires [each fold's regression procedure to be jointly measurable](step:1) and [each fold's propensity procedure to be jointly measurable](step:2). -/
def Assumptions.predictionsMeasurable {X : Type*} [MeasurableSpace X] {n L : ℕ}
    (fold : Fin L → Finset (Fin n))
    (rawG : Prior.FoldRegression (X := X) fold) (rawM : Prior.FoldPropensity (X := X) fold) : Prop :=
  (∀ k, Measurable (rawG k)) ∧ (∀ k, Measurable (rawM k))

-- @node: ass:learner-measurable
/-- For [a covariate measure](hyp:PX) and [an estimator mapping samples to square-integrable functions under that measure](hyp:theta), [learner measurability](goal) means that this map is measurable. -/
def Assumptions.learnerMeasurable {X : Type*} [MeasurableSpace X] {n : ℕ}
    (PX : Measure X) (theta : Sample X n → L2 PX) : Prop :=
  Measurable theta

-- @node: ass:overlap-known
/-- For [a proposed overlap bound](hyp:co), the [known-overlap condition](goal) requires [a strictly positive bound](step:1) that [is strictly below one half](step:2). -/
def Assumptions.overlapKnown (co : ℝ) : Prop := 0 < co ∧ co < 1/2

-- PRIOR: Papers.CateLrNov22.Prior.crossFittingErrorValues
/-- The [cross-fitting error values](goal) comprise each fold's share of the sample, its clipped regression minus the true regression in each arm, and its induced inverse propensity weight minus the true weight in each arm. -/
abbrev crossFittingErrorValues := @Prior.crossFittingErrorValues -- @realizes w_k(fold cardinality divided by n and actual fold nuisance errors) ; @realizes \nu_{g,k}(fold cardinality divided by n and actual fold nuisance errors) ; @realizes \nu_{a,k}(fold cardinality divided by n and actual fold nuisance errors)

-- @node: def:fold-nuisance-norms
/-- For [an observation system](hyp:S), [a maximum norm exponent](hyp:r), [an overlap bound](hyp:co), [an outcome interval length](hyp:MY), [regression](hyp:eg) and [propensity](hyp:em) error bounds, [a sample event](hyp:E), and [fold-specific regression](hyp:nuG) and [inverse-weight](hyp:nuA) errors, the [fold nuisance norm condition](goal) requires, on every sample in the event and in every fold, for each exponent between one and the maximum, [an inverse-weight norm at most the propensity error bound divided by the squared overlap bound](step:1), [a regression norm at most the regression error bound times two to the reciprocal exponent, with factor one at infinity](step:2), [an essential supremum of the inverse-weight error at most the reciprocal overlap bound](step:3), and [an essential supremum of the regression error at most the outcome interval length](step:4), all under the joint treatment and covariate law. -/
def foldNuisanceNorms {P : Causalean.PO.POSystem} {X : Type*} [MeasurableSpace X]
    (S : Prior.ObservationSystem (P := P) (X := X)) {n L : ℕ}
    (r : ℝ≥0∞) (co MY eg em : ℝ) (E : Set (Sample X n))
    (nuG nuA : Sample X n → Fin L → Bool → X → ℝ) : Prop :=
  ∀ z ∈ E, ∀ k, ∀ s : ℝ≥0∞, 1 ≤ s → s ≤ r →
    Prior.normBound (Prior.treatmentDesignLaw S) s (fun dx => nuA z k dx.1 dx.2) (co^(-2 : ℤ)*em) ∧
    Prior.normBound (Prior.treatmentDesignLaw S) s (fun dx => nuG z k dx.1 dx.2)
      ((if s = ⊤ then 1 else (2:ℝ)^(1/s.toReal))*eg) ∧
    Prior.normBound (Prior.treatmentDesignLaw S) ⊤ (fun dx => nuA z k dx.1 dx.2) (1/co) ∧
    Prior.normBound (Prior.treatmentDesignLaw S) ⊤ (fun dx => nuG z k dx.1 dx.2) MY

-- @node: ass:pin-13
/-- [Assumption pin-13](goal) requires, on the nuisance-error event in every fold, the specified population norm bounds on regression and inverse-weight errors, including their essential supremum bounds. -/
def Assumptions.pin13 := @foldNuisanceNorms

-- @node: def:pseudo-outcome-bound
/-- For [an observation system](hyp:S), [evaluation folds](hyp:fold), [fold-complement regression procedures](hyp:g), [fold-complement arm-weight procedures](hyp:a), [an overlap bound](hyp:co), and [an outcome interval length](hyp:MY), the [pseudo-outcome bound](goal) requires that, in every fold, for almost every independent training sample outside that fold and almost every fresh observation, the absolute doubly robust pseudo-outcome is at most the outcome interval length times one plus the reciprocal overlap bound. -/
def pseudoOutcomeBound {P : Causalean.PO.POSystem} {X : Type*} [MeasurableSpace X]
    (S : Prior.ObservationSystem (P := P) (X := X)) {n L : ℕ}
    (fold : Fin L → Finset (Fin n))
    (g a : Prior.FoldRegression (X := X) fold) (co MY : ℝ) : Prop :=
  ∀ k, ∀ᵐ train ∂Measure.pi (fun _ : {i : Fin n // i ∉ fold k} => S.P_Z),
    ∀ᵐ z ∂S.P_Z,
      |drPseudoOutcome z (fun b x => g k (train, (b,x)))
        (fun b x => a k (train, (b,x)))| ≤ MY*(1+1/co)

-- @node: ass:pin-14
/-- [Assumption pin-14](goal) requires that every fold's doubly robust pseudo-outcome is bounded in absolute value by the outcome interval length times one plus the reciprocal overlap bound, for almost every training sample and fresh observation. -/
def Assumptions.pin14 := @pseudoOutcomeBound

-- @node: ass:lr-rkhs-upper-design
/-- For [a covariate measure on the cube](hyp:PX), [a class of square-integrable functions](hyp:C), and [a radius](hyp:R), the [RKHS upper-bound design assumption](goal) requires [the covariate measure to be uniform on the cube](step:1) and [the class to be exactly the image in population L2 of the closed RKHS ball of that radius](step:2). -/
def Assumptions.lrRkhsUpperDesign {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
    (PX : Measure (Cube d)) (C : Set (L2 PX)) (R : ℝ) : Prop :=
  PX = cubeMeasure d ∧ C = Prior.kernelL2 PX '' {f : H | ‖f‖ ≤ R}

-- PRIOR: Papers.CateLrNov22.Prior.ballProjection
-- @node: def:rkhs-upper-target
/-- For [an RKHS on the cube](hyp:H) [that is separable and has a continuous, nonzero reproducing kernel](hyp:hk), [a radius](hyp:R) that [is strictly positive](hyp:hR), and [a square-integrable population target](hyp:theta0), the [RKHS upper-bound target](goal) is the population L2 projection of that target onto the closed RKHS ball of the given radius. -/
def rkhsUpperTarget {d : ℕ} (H : Type*) [NormedAddCommGroup H] -- @realizes \theta_*(actual projection of the population CATE onto the RKHS ball)
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
    (hk : Assumptions.rkhsSetup H) (R : ℝ) (hR : 0 < R) (theta0 : L2 (cubeMeasure d)) :=
  Prior.ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR theta0

/-- The [clipped regression prediction](goal) fits the regression using observations outside the evaluation fold and clips its prediction to the supplied outcome interval. -/
abbrev clippedRegression := @Papers.CateLrNov22.Prior.clippedRegression -- @realizes \hat g_c(fold-complement regression prediction clipped to the known outcome interval) ; @realizes \hat g^{(-k)}(fold-complement regression prediction clipped to the known outcome interval)

/-- The [clipped propensity prediction](goal) fits the propensity using observations outside the evaluation fold and clips its prediction between the overlap bound and one minus that bound. -/
abbrev clippedPropensity := @Papers.CateLrNov22.Prior.clippedPropensity -- @realizes \hat m_c(fold-complement propensity prediction clipped to the supplied overlap interval) ; @realizes \hat m^{(-k)}(fold-complement propensity prediction clipped to the supplied overlap interval)

/-- The [cross-fitting bias](goal) is the conditional expectation of a fresh doubly robust pseudo-outcome given covariates, minus the CATE, with clipped nuisance functions trained outside the evaluation fold held fixed. -/
abbrev crossFittingBias := @Papers.CateLrNov22.Prior.cross_fitting_bias -- @realizes b_k(fresh-population conditional bias with the same fold nuisance functions held fixed)

-- PRIOR: Papers.CateLrNov22.Prior.crossFittingErrorValues, Papers.CateLrNov22.Prior.cross_fitting_bias, Papers.CateLrNov22.Prior.balancedFolds_card_lower
-- @node: def:cross-fitting-notation
/-- For [an observation system](hyp:S), [evaluation folds](hyp:fold) that [are balanced](hyp:hfold), [regression fitting procedures](hyp:rawG) that [are jointly measurable in each fold](hyp:hreg), [propensity fitting procedures](hyp:rawM) that [are jointly measurable in each fold](hyp:hprop), [an overlap bound](hyp:co) that [is positive and below one half](hyp:hoverlap), [lower](hyp:Ymin) and [upper](hyp:Ymax) outcome endpoints that [are ordered](hyp:hinterval), and [an observed sample](hyp:sample), the [cross-fitting quantities](goal) collect the fold sample shares, clipped regression and inverse-weight errors, conditional pseudo-outcome biases, and the lower bound on balanced-fold sizes. -/
def crossFittingNotation {P : Causalean.PO.POSystem} {X : Type*} [MeasurableSpace X]
    (S : Prior.ObservationSystem (P := P) (X := X)) {n L : ℕ}
    (fold : Fin L → Finset (Fin n)) (hfold : Prior.balancedFolds fold)
    (rawG : Prior.FoldRegression (X := X) fold) (rawM : Prior.FoldPropensity (X := X) fold)
    (hreg : ∀ k, Measurable (rawG k)) (hprop : ∀ k, Measurable (rawM k))
    (co Ymin Ymax : ℝ) (hoverlap : 0 < co ∧ co < 1/2) (hinterval : Ymin ≤ Ymax)
    (sample : Sample X n) :=
  PProd.mk (crossFittingErrorValues S fold rawG rawM co Ymin Ymax sample)
    (PProd.mk (crossFittingBias S fold hfold rawG rawM hreg hprop co Ymin Ymax
      hoverlap hinterval sample)
      (Prior.balancedFolds_card_lower fold hfold))

/-- For [evaluation folds](hyp:fold), [propensity fitting procedures](hyp:rawM), [an overlap bound](hyp:co), [an observed sample](hyp:s), and [an evaluation fold](hyp:k), the [clipped arm-weight function](goal) is the reciprocal clipped propensity in the treated arm and minus the reciprocal clipped control probability in the control arm, using predictions fitted outside that fold. -/
def clippedWeight {X : Type*} [MeasurableSpace X] {n L : ℕ} -- @realizes \hat a(inverse-propensity weights formed from those same clipped propensity predictions) ; @realizes \hat a^{(-k)}(inverse-propensity weights formed from those same clipped propensity predictions)
    (fold : Fin L → Finset (Fin n)) (rawM : Prior.FoldPropensity (X := X) fold)
    (co : ℝ) (s : Sample X n) (k : Fin L) : Bool → X → ℝ :=
  Prior.inducedWeight (Prior.clippedPropensity fold rawM co s k)

end
end Papers.CateLrNov22
