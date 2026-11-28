module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Testing
public import Papers.CateLrNov22.Prior.Helpers.BLPLearners
public import Papers.CateLrNov22.Prior.Helpers.Features
public import Papers.CateLrNov22.Prior.Helpers.FeatureGeometry
public import Papers.CateLrNov22.Prior.Helpers.LearnerLoss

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

open scoped MatrixOrder Matrix

-- @env: S3
variable {X : Type*} [MeasurableSpace X] {dEta : ℕ}

-- PRIOR: Papers.CateLrNov22.Prior.assumption_eta_tails_subgaussian
-- @node: ass:eta-tails
/-- For [a population measure](hyp:PX), [a feature map](hyp:eta), and [a sub-Gaussian bound](hyp:K2), the [feature-tail assumption](goal) requires the bound to be at least one and to bound the uncentered sub-Gaussian norm of every unit-direction projection of the whitened features. -/
def Assumptions.etaTails := @Papers.CateLrNov22.Prior.assumption_eta_tails_subgaussian -- @realizes K_2(bound at least one on uncentered sub-Gaussian norms of all unit feature projections)

-- PRIOR: Papers.CateLrNov22.Prior.assumption_lr_blp_minimax_infty
-- @node: ass:blp-infinity-feature
/-- For [a population measure](hyp:PX), [a feature map](hyp:eta), [a norm exponent](hyp:r), and [a signed-feature bound](hyp:Kbar), the [infinity-feature assumption](goal) requires a positive bound and, at exponent infinity, bounds the essential supremum norm of every signed sum of whitened coordinates by that bound times the square root of the dimension. -/
def Assumptions.blpInfinityFeature := @Papers.CateLrNov22.Prior.assumption_lr_blp_minimax_infty

-- PRIOR: Papers.CateLrNov22.Prior.assumption_lr_blp_second_moments
-- @node: ass:lr-blp-lower-design
/-- For [a measure on the covariate cube](hyp:PX) and [a feature map](hyp:eta), the [lower-bound design assumption](goal) requires square-integrable feature coordinates and the uniform cube distribution. -/
def Assumptions.lrBlpLowerDesign := @Papers.CateLrNov22.Prior.assumption_lr_blp_second_moments

-- PRIOR: Papers.CateLrNov22.Prior.whitenedFeature
-- @node: def:whitened-feature
/-- For [a population measure](hyp:PX), [a feature map](hyp:eta), and [a covariate value](hyp:x), the [whitened feature vector](goal) is the feature vector multiplied by the chosen inverse square root of its population second-moment matrix. -/
def whitenedFeature := @Papers.CateLrNov22.Prior.whitenedFeature -- @realizes Z_\eta(population feature transformed by the inverse symmetric positive-definite square root)

-- PRIOR: Papers.CateLrNov22.Prior.featureProductNorm
-- @node: def:blp-projection-norm
/-- For [a population measure](hyp:PX), [a feature map](hyp:eta), and [a scalar function](hyp:f), the [BLP projection norm](goal) is the Euclidean norm of the population integral of the function times the whitened feature vector. -/
def blpProjectionNorm := @Papers.CateLrNov22.Prior.featureProductNorm -- @realizes T_\eta(Euclidean norm of the actual population integral of whitened features times the scalar function)

-- PRIOR: Papers.CateLrNov22.Prior.blp_product
-- @node: def:blp-product
/-- For [a population measure](hyp:PX), [a feature map](hyp:eta), [a norm exponent](hyp:r), [two factor norm radii](hyp:em,eg), and [their respective essential supremum caps](hyp:Mm,Mg), the [BLP product functional](goal) is the supremum of the norm of the population integral of the whitened features times two measurable scalar factors satisfying these four bounds. -/
def blpProduct := @Papers.CateLrNov22.Prior.blp_product -- @realizes \mathfrak P_{\eta,r}(extended supremum over the two measurable scalar factors with all four population norm constraints) ; @realizes \mathfrak P_\eta(extended supremum over the two measurable scalar factors with all four population norm constraints)

-- PRIOR: Papers.CateLrNov22.Prior.blp_global_risk
-- @node: def:blp-global-risk
/-- For [a feature map on the covariate cube](hyp:eta), [a reference family](hyp:C), [a sample size](hyp:n), [a tail probability](hyp:gamma), [a norm exponent](hyp:r), [an overlap margin](hyp:c), and [regression and propensity error radii](hyp:eg,em), the [global BLP minimax risk](goal) is the infimum over reference-aware procedures of their worst-case quantile risk after projection onto the feature span under the uniform cube distribution. -/
def blpGlobalRisk := @Papers.CateLrNov22.Prior.blp_global_risk -- @realizes \mathfrak M^{{\rm sa,BLP},(r)}_{n,\gamma}(the same reference-dependent minimax quantile risk for the actual feature span)

-- @node: ass:bk-owner-1
/-- For [a feature dimension](hyp:k), the [positive-dimension assumption](goal) requires at least one feature. -/
def Assumptions.bkOwner1 (k : ℕ) : Prop := 1 ≤ k

-- @node: ass:linear-moment-matrix
/-- For [a population measure](hyp:PX) and [a feature map](hyp:eta), the [linear moment-matrix assumption](goal) requires [every coordinate to be square-integrable](step:1) and [the population second-moment matrix to be positive definite](step:2). -/
def Assumptions.linearMomentMatrix {X : Type*} [MeasurableSpace X] (PX : Measure X) {k : ℕ}
    (eta : X → Euclid k) : Prop :=
  (∀ j, MemLp (fun x => eta x j) 2 PX) ∧
  Prior.assumption_lr_blp_feature_covariance PX eta

-- @node: def:linear-class
/-- For [a population measure](hyp:PX) and [a feature map](hyp:eta), a [linear class](goal) records [square-integrability of the coordinates and positive definiteness of the population second-moment matrix](hyp:moments). -/
structure linearClass {X : Type*} [MeasurableSpace X] (PX : Measure X) {k : ℕ} -- @realizes \eta(analyst-supplied Euclidean feature map with its named finite positive-definite second moments) ; @realizes d_\eta(analyst-supplied Euclidean feature map with its named finite positive-definite second moments)
    (eta : X → Euclid k) : Prop where
  moments : Assumptions.linearMomentMatrix PX eta -- @realizes \eta(finite second moments and positive definite actual moment matrix) ; @realizes \Sigma_\eta(actual finite positive definite second-moment matrix)

-- @node: def:blp-product-interior
/-- For [a population distribution](hyp:PX), [a feature map](hyp:eta), [a norm exponent](hyp:r), [regression and propensity radii](hyp:eg,em), and [an overlap margin](hyp:c), assuming [finite coordinate second moments and a positive definite second-moment matrix](hyp:hlinear), the [interior BLP product functional](goal) uses half the propensity and regression radii, with respective essential supremum caps of one quarter and one eighth of the margin. -/
def blpProductInterior {X : Type*} [MeasurableSpace X] (PX : Measure X) {k : ℕ} -- @realizes \mathfrak P^\circ_{\eta,r}(the same product functional at the displayed half radii and interior caps)
    (eta : X → Euclid k) (r : ℝ≥0∞) (eg em c : ℝ)
    [IsProbabilityMeasure PX] (hlinear : linearClass PX eta) : ℝ≥0∞ :=
  blpProduct PX eta r (em/2) (eg/2) (c/4) (c/8)

-- @node: ass:blp-product-regimes
/-- For [a population measure](hyp:PX), [a feature map](hyp:eta), and [a norm exponent](hyp:r), the [product-regime assumption](goal) requires either an exponent strictly greater than two, or exponent two with essentially bounded whitened features. -/
def Assumptions.blpProductRegimes {X : Type*} [MeasurableSpace X] (PX : Measure X) {k : ℕ}
    (eta : X → Euclid k) (r : ℝ≥0∞) : Prop :=
  2 < r ∨ (r = 2 ∧ eLpNorm (Prior.whitenedFeature PX eta) ⊤ PX < ⊤)

-- @node: ass:pin-12
/-- For [a population measure](hyp:PX) and [a feature map](hyp:eta), the [whitening identity assumption](goal) states that the chosen inverse square root of the feature second-moment matrix equals the inverse of its principal square root. -/
def Assumptions.pin12 {X : Type*} [MeasurableSpace X] (PX : Measure X) {k : ℕ}
    (eta : X → Euclid k) : Prop :=
  Prior.inverseSqrt (Prior.featureCovariance PX eta) =
    (CFC.sqrt (Prior.featureCovariance PX eta))⁻¹

/-- For [a population measure](hyp:PX) and [a feature map](hyp:eta), the [directional fourth-moment supremum](goal) is the supremum of the population fourth moment of the whitened feature projection over all unit directions. -/
def featureFourthMomentSup {X : Type*} [MeasurableSpace X] (PX : Measure X) {k : ℕ}
    (eta : X → Euclid k) : ℝ≥0∞ :=
  ⨆ u : {u : Euclid k // ‖u‖ = 1}, ∫⁻ x,
    ENNReal.ofReal ((inner ℝ u.1 (Prior.whitenedFeature PX eta x))^4) ∂PX

/-- For [a population measure](hyp:PX) and [a feature map](hyp:eta), assuming [the supremum of the fourth moments of unit-direction whitened projections is finite](hyp:hfinite), the [feature fourth moment](goal) is that supremum. -/
def featureFourthMoment {X : Type*} [MeasurableSpace X] (PX : Measure X) {k : ℕ}
    (eta : X → Euclid k) (hfinite : featureFourthMomentSup PX eta < ⊤) : ℝ≥0∞ :=
  featureFourthMomentSup PX eta -- @realizes K_4(exact unit-direction fourth-moment supremum, with finiteness required)

/-- For [a population distribution](hyp:PX), [a feature map](hyp:eta), and [a norm exponent](hyp:r), assuming [finite coordinate second moments and a positive definite second-moment matrix](hyp:hlinear) and [an exponent at least two](hyp:hr), the [signed-feature norm](goal) is [one in dimension zero](step:1), and otherwise [the largest population norm of a signed sum of whitened coordinates divided by the square root of the dimension](step:2). -/
def signedFeatureNorm {X : Type*} [MeasurableSpace X] (PX : Measure X)
    [IsProbabilityMeasure PX] {k : ℕ} (eta : X → Euclid k)
    (r : ℝ≥0∞) (hlinear : linearClass PX eta) (hr : 2 ≤ r) : ℝ≥0∞ :=
  if k = 0 then 1 else -- @realizes \bar K_r(population probability, nondegenerate features and r at least two; value one in dimension zero)
    (ENNReal.ofReal (Real.sqrt k))⁻¹ * ⨆ w : Fin k → Bool,
      eLpNorm (fun x => ∑ j, Prior.sign (w j)*Prior.whitenedFeature PX eta x j) r PX

-- @node: signedFeatureNorm_one_le
/-- For [a population norm exponent](hyp:r), if [the feature coordinates have finite second moments and a positive definite second-moment matrix](hyp:hlinear) and [the norm exponent is at least two](hyp:hr), then [the signed-feature norm under the population distribution is at least one](goal). -/
lemma signedFeatureNorm_one_le {X : Type*} [MeasurableSpace X] (PX : Measure X)
    [IsProbabilityMeasure PX] {k : ℕ} (eta : X → Euclid k)
    (r : ℝ≥0∞) (hlinear : linearClass PX eta) (hr : 2 ≤ r) :
    1 ≤ signedFeatureNorm PX eta r hlinear hr := by
  classical
  by_cases hk : k = 0
  · simp [signedFeatureNorm, hk]
  have hae : AEStronglyMeasurable eta PX := by
    have hpi := aemeasurable_pi_lambda (fun x j => eta x j)
      (fun j => (hlinear.moments.1 j).aestronglyMeasurable.aemeasurable)
    exact ((PiLp.continuous_toLp (p := 2) (β := fun _ : Fin k => ℝ)).measurable.comp_aemeasurable hpi).aestronglyMeasurable
  let eta' := hae.mk eta
  have heta' : Measurable eta' := hae.stronglyMeasurable_mk.measurable
  have heq : eta =ᵐ[PX] eta' := hae.ae_eq_mk
  have hcov : featureCovariance PX eta = featureCovariance PX eta' := by
    ext i j
    exact integral_congr_ae (heq.mono (fun x hx => by simp only [hx]))
  have hpos : assumption_lr_blp_feature_covariance PX eta' := by
    change (featureCovariance PX eta').PosDef
    rw [← hcov]
    exact hlinear.moments.2
  let A := featureCovariance PX eta'
  let B := Prior.inverseSqrt A
  have hB : B.PosDef ∧ B * A * B = 1 := by
    dsimp [B, Prior.inverseSqrt]
    rw [dif_pos (show A.PosDef from hpos)]
    exact Classical.choose_spec (Prior.inverseSqrt_exists A hpos)
  have hsym : Bᵀ = B := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.1.isHermitian.eq
  let v : Euclid k := WithLp.toLp 2 (B.mulVec (fun _ => 1))
  have hfun : (fun x => ∑ j, Prior.whitenedFeature PX eta' x j) =
      (fun x => inner ℝ v (eta' x)) := by
    funext x
    have h := Matrix.dotProduct_transpose_mulVec B (fun _ => 1) (fun j => eta' x j)
    rw [hsym] at h
    simpa [Prior.whitenedFeature, v, B, A, PiLp.inner_apply,
      RCLike.inner_apply, dotProduct, mul_comm] using h
  have hquad : (∑ i, ∑ j, v i * A i j * v j) = (k : ℝ) := by
    rw [Finset.sum_comm, ← Matrix.dot_mulVec_eq_sum_sum v.ofLp A v.ofLp]
    change dotProduct (B.mulVec (fun _ => 1)) (A.mulVec (B.mulVec (fun _ => 1))) = _
    rw [dotProduct_comm (B.mulVec (fun _ => 1)),
      ← Matrix.dotProduct_transpose_mulVec B (fun _ => 1), hsym,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hB.2]
    simp [dotProduct]
  have hn := Prior.feature_prediction_norm PX eta' heta' hpos v
  have hnorm : eLpNorm (fun x => ∑ j, Prior.whitenedFeature PX eta' x j) 2 PX =
      ENNReal.ofReal (Real.sqrt k) := by
    have hc : Prior.coefficientNorm PX eta' v = Real.sqrt k :=
      congrArg Real.sqrt hquad
    rw [hfun, ← hc, ← hn.2, Prior.populationNorm, ENNReal.ofReal_toReal hn.1.ne]
  have hm := Prior.feature_prediction_memLp PX eta' heta' hpos v
  have hle : ENNReal.ofReal (Real.sqrt k) ≤
      eLpNorm (fun x => ∑ j, Prior.whitenedFeature PX eta x j) r PX := by
    rw [← hnorm]
    have heq' : (fun x => ∑ j, Prior.whitenedFeature PX eta x j) =ᵐ[PX]
        (fun x => ∑ j, Prior.whitenedFeature PX eta' x j) := by
      filter_upwards [heq] with x hx
      simp only [Prior.whitenedFeature, hcov, hx]
    rw [eLpNorm_congr_ae heq']
    exact eLpNorm_le_eLpNorm_of_exponent_le hr (hfun ▸ hm.aestronglyMeasurable)
  have hsup : eLpNorm (fun x => ∑ j, Prior.whitenedFeature PX eta x j) r PX ≤
      ⨆ w : Fin k → Bool,
        eLpNorm (fun x => ∑ j, Prior.sign (w j) * Prior.whitenedFeature PX eta x j) r PX := by
    simpa [Prior.sign] using
      (le_iSup (fun w : Fin k → Bool =>
        eLpNorm (fun x => ∑ j, Prior.sign (w j) * Prior.whitenedFeature PX eta x j) r PX)
        (fun _ => true))
  have hs : ENNReal.ofReal (Real.sqrt k) ≠ 0 := by
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hk)))
  unfold signedFeatureNorm
  rw [if_neg hk]
  calc
    1 = (ENNReal.ofReal (Real.sqrt k))⁻¹ * ENNReal.ofReal (Real.sqrt k) :=
      (ENNReal.inv_mul_cancel hs ENNReal.ofReal_ne_top).symm
    _ ≤ _ := by gcongr; exact hle.trans hsup

/-- For [a population distribution](hyp:PX) and [a feature map](hyp:eta), assuming [at least one feature](hyp:hk), [finite coordinate second moments and a positive definite second-moment matrix](hyp:hlinear), and [essentially bounded whitened features](hyp:hbounded), the [signed-feature infinity norm](goal) is the largest essential supremum norm of a signed sum of whitened coordinates divided by the square root of the dimension. -/
def signedFeatureInfinityNorm {X : Type*} [MeasurableSpace X] (PX : Measure X)
    [IsProbabilityMeasure PX] {k : ℕ} (eta : X → Euclid k)
    (hk : 1 ≤ k) (hlinear : linearClass PX eta)
    (hbounded : eLpNorm (Prior.whitenedFeature PX eta) ⊤ PX < ⊤) : ℝ≥0∞ :=
  signedFeatureNorm PX eta ⊤ hlinear le_top -- @realizes \bar K_\infty(the infinity sign maximum on the positive-dimensional nondegenerate essentially bounded population domain)

-- @node: def:linear-sampling-constants
/-- For [a population distribution](hyp:PX), [a feature map](hyp:eta), and [a norm exponent](hyp:r), assuming [finite coordinate second moments and a positive definite second-moment matrix](hyp:hlinear), [an exponent at least two](hyp:hr), and [a finite directional fourth-moment supremum](hyp:hfinite), the [linear sampling constants](goal) are [both one in dimension zero](step:1), and otherwise [the directional fourth-moment supremum and the signed-feature norm](step:2). -/
def linearSamplingConstants {X : Type*} [MeasurableSpace X] (PX : Measure X) {k : ℕ}
    [IsProbabilityMeasure PX] (eta : X → Euclid k) (r : ℝ≥0∞)
    (hlinear : linearClass PX eta) (hr : 2 ≤ r)
    (hfinite : featureFourthMomentSup PX eta < ⊤) : ℝ≥0∞ × ℝ≥0∞ :=
  if k = 0 then (1,1) else (featureFourthMoment PX eta hfinite, signedFeatureNorm PX eta r hlinear hr)

-- @node: ass:bk-owner-2
/-- For [a population distribution](hyp:PX), [a feature map](hyp:eta), [a norm exponent](hyp:r), [finite coordinate second moments and a positive definite second-moment matrix](hyp:hlinear), [an exponent at least two](hyp:hr), and [candidate fourth-moment and signed-feature constants](hyp:K4,Kbar), the [sampling-constant assumption](goal) requires [a finite fourth-moment constant](step:1) and [both constants to be one in dimension zero, or otherwise to equal the directional fourth-moment supremum and signed-feature norm, respectively](step:2). -/
def Assumptions.bkOwner2 {X : Type*} [MeasurableSpace X] (PX : Measure X) {k : ℕ}
    [IsProbabilityMeasure PX] (eta : X → Euclid k) (r : ℝ≥0∞)
    (hlinear : linearClass PX eta) (hr : 2 ≤ r) (K4 Kbar : ℝ≥0∞) : Prop :=
  K4 < ⊤ ∧ -- @realizes K_4(finite nonnegative fourth-moment constant)
  if k = 0 then K4 = 1 ∧ Kbar = 1
  else K4 = featureFourthMomentSup PX eta ∧ Kbar = signedFeatureNorm PX eta r hlinear hr -- @realizes K_4(displayed fourth-moment formula in positive dimension)

-- @node: def:blp-leverage
/-- For [a population measure](hyp:PX), [a feature map](hyp:eta), and [an essential supremum cap](hyp:t), the [BLP leverage pair](goal) consists of the suprema of the BLP projection norm over measurable scalar functions with population absolute first moment at most one, first without a further restriction and then with essential supremum norm at most the cap. -/
def blpLeverage {X : Type*} [MeasurableSpace X] (PX : Measure X) {k : ℕ} -- @realizes \Lambda_{\rm BLP}(unconstrained and essential-supremum-constrained L1 projection operator suprema) ; @realizes \Lambda_{\mathrm{BLP}}(unconstrained and essential-supremum-constrained L1 projection operator suprema) ; @realizes \Lambda_{\mathrm{BLP}}^{+}(unconstrained and essential-supremum-constrained L1 projection operator suprema)
    (eta : X → Euclid k) (t : ℝ) : ℝ≥0∞ × ℝ≥0∞ :=
  (⨆ f : {f : X → ℝ // Measurable f ∧ Prior.normBound PX 1 f 1},
      ENNReal.ofReal (blpProjectionNorm PX eta f.1),
   ⨆ f : {f : X → ℝ // Measurable f ∧ Prior.normBound PX 1 f 1 ∧ Prior.normBound PX ⊤ f t},
      ENNReal.ofReal (blpProjectionNorm PX eta f.1))

-- @node: def:blp-leverage-comparison
/-- For [a population measure](hyp:PX), [a feature map](hyp:eta), [two factor norm radii](hyp:em,eg), and [their essential supremum caps](hyp:Mm,Mg), assuming [positive radii](hyp:hem,heg) and [positive caps](hyp:hMm,hMg), the [BLP leverage comparison](goal) asserts that [the product of the radii times capped leverage at the smaller squared cap-to-radius ratio bounds the exponent-two product functional from below](step:1), [the functional is bounded above by the product of the radii times capped leverage at the product of the cap-to-radius ratios](step:2), and [this last bound is at most the product of the radii times uncapped leverage](step:3). -/
def blpLeverageComparison {X : Type*} [MeasurableSpace X] (PX : Measure X) {k : ℕ}
    (eta : X → Euclid k) (em eg Mm Mg : ℝ) -- @realizes M_m(positive population essential-supremum cap of the first factor) ; @realizes M_g(positive population essential-supremum cap of the second factor)
    (hem : 0 < em) (heg : 0 < eg) (hMm : 0 < Mm) (hMg : 0 < Mg) : Prop :=
  ENNReal.ofReal (em*eg) * (blpLeverage PX eta (min (Mm^2/em^2) (Mg^2/eg^2))).2 ≤
    blpProduct PX eta 2 em eg Mm Mg ∧
  blpProduct PX eta 2 em eg Mm Mg ≤
    ENNReal.ofReal (em*eg) * (blpLeverage PX eta (Mm*Mg/(em*eg))).2 ∧
  ENNReal.ofReal (em*eg) * (blpLeverage PX eta (Mm*Mg/(em*eg))).2 ≤
    ENNReal.ofReal (em*eg) * (blpLeverage PX eta 0).1

/-- For [sample folds](hyp:fold), [fold-specific outcome regressions](hyp:rawG), [fold-specific propensity estimates](hyp:rawM), [a propensity clipping level](hyp:co), [lower and upper outcome clipping bounds](hyp:Ymin,Ymax), and [a feature map](hyp:eta), the [BLP least-squares choices](goal) are measurable coefficient rules minimizing the squared loss against the fold pseudo-outcomes for every sample. -/
abbrev blpLeastSquaresChoice {X : Type*} [MeasurableSpace X] {n L k : ℕ}
    (fold : Fin L → Finset (Fin n)) (rawG : Prior.FoldRegression (X := X) fold)
    (rawM : Prior.FoldPropensity (X := X) fold) (co Ymin Ymax : ℝ) (eta : X → Euclid k) :=
  {v : Sample X n → Euclid k // Measurable v ∧ ∀ s beta,
    Prior.leastSquaresLoss eta (Prior.foldPseudoOutcomes fold rawG rawM co Ymin Ymax) s (v s) ≤
    Prior.leastSquaresLoss eta (Prior.foldPseudoOutcomes fold rawG rawM co Ymin Ymax) s beta}

-- PRIOR: Papers.CateLrNov22.Prior.leastSquaresChoice
-- @node: def:blp-estimator
/-- For [sample folds](hyp:fold) satisfying [the balanced-fold conditions](hyp:hfold), [fold-specific outcome regressions](hyp:rawG) and [propensity estimates](hyp:rawM) that are [measurable in each fold](hyp:hreg,hprop), [a propensity clipping level](hyp:co) [strictly between zero and one half](hyp:hco), [lower and upper outcome clipping bounds](hyp:Ymin,Ymax) that are [ordered](hyp:hy), and [a feature map](hyp:eta) that is [measurable](hyp:heta), the [BLP estimator](goal) returns the coefficient rule from [a measurable least-squares minimizer for the fold pseudo-outcomes](hyp:choice). -/
def blpEstimator {X : Type*} [MeasurableSpace X] {n L k : ℕ} -- @realizes \hat v(selected least-squares coefficient for the actual supplied pseudo-outcomes)
    (fold : Fin L → Finset (Fin n)) (hfold : Prior.balancedFolds fold)
    (rawG : Prior.FoldRegression (X := X) fold) (rawM : Prior.FoldPropensity (X := X) fold)
    (hreg : ∀ j, Measurable (rawG j)) (hprop : ∀ j, Measurable (rawM j))
    (co Ymin Ymax : ℝ) (hco : 0 < co ∧ co < 1/2) (hy : Ymin ≤ Ymax)
    (eta : X → Euclid k) (heta : Measurable eta)
    (choice : blpLeastSquaresChoice fold rawG rawM co Ymin Ymax eta) : Sample X n → Euclid k :=
  Prior.leastSquaresChoice eta (Prior.foldPseudoOutcomes fold rawG rawM co Ymin Ymax) choice

/-- For [a population measure](hyp:PX) and [a feature map](hyp:eta), the [feature second-moment matrix](goal) has entries equal to the population integrals of products of the corresponding feature coordinates. -/
abbrev featureCovariance := @Papers.CateLrNov22.Prior.featureCovariance -- @realizes \Sigma_\eta(actual integral of each product of feature coordinates)

/-- For [a population measure](hyp:PX), [a feature map](hyp:eta), and [a square-integrable target](hyp:theta0), the [population BLP construction](goal) returns coefficients obtained by multiplying the inverse feature second-moment matrix by the feature-target moment vector, together with the predictor given by their inner product with the feature vector. -/
abbrev populationBLP := @Papers.CateLrNov22.Prior.blp -- @realizes v^\star(actual inverse-moment coefficients and their linear predictor) ; @realizes \theta_{\rm BLP}(actual inverse-moment coefficients and their linear predictor)

/-- For [a population measure](hyp:PX) and [a feature map](hyp:eta), the [feature span](goal) is the linear span in the population square-integrable function space of the feature coordinates, representing any coordinate that is not square-integrable by zero. -/
abbrev featureSpan := @Papers.CateLrNov22.Prior.featureSpan -- @realizes \gH(actual span of the population L2 feature coordinates)

/-- For [sample folds](hyp:fold), [fold-specific outcome regressions](hyp:rawG), [fold-specific propensity estimates](hyp:rawM), [a propensity clipping level](hyp:co), [lower and upper outcome clipping bounds](hyp:Ymin,Ymax), [a sample](hyp:s), and [an observation index](hyp:i), the [fold pseudo-outcome](goal) sums the doubly robust pseudo-outcome over all folds containing that observation, using each fold's clipped regressions and inverse weights from its clipped propensity. -/
abbrev foldPseudoOutcomes := @Papers.CateLrNov22.Prior.foldPseudoOutcomes -- @realizes \tilde Y_i(cross-fitted pseudo-outcome using the unique evaluation fold of observation i)

/-- For [a feature map](hyp:eta) and [a sample](hyp:s), the [empirical feature second-moment matrix](goal) averages the outer products of feature vectors evaluated at the observed covariates. -/
def empiricalFeatureMatrix {X : Type*} {k n : ℕ} (eta : X → Euclid k) -- @realizes \hat\Sigma_\eta(empirical second-moment matrix of feature evaluations at the sampled covariates) ; @realizes \eta_i(empirical second-moment matrix of feature evaluations at the sampled covariates)
    (s : Sample X n) : Matrix (Fin k) (Fin k) ℝ :=
  fun a b => (n : ℝ)⁻¹ * ∑ i, eta (s i).1 a * eta (s i).1 b

/-- For [a population measure](hyp:PX), [a feature map](hyp:eta), and [a sample](hyp:s), the [empirical whitened second-moment matrix](goal) averages the outer products of the population-whitened features at the observed covariates. -/
def empiricalWhitenedMatrix {X : Type*} [MeasurableSpace X] (PX : Measure X) {k n : ℕ} -- @realizes \hat B(empirical second moment of the actual whitened feature sample)
    (eta : X → Euclid k) (s : Sample X n) : Matrix (Fin k) (Fin k) ℝ :=
  empiricalFeatureMatrix (Prior.whitenedFeature PX eta) s

/-- For [a population measure](hyp:PX), [a feature map](hyp:eta), and [a sample](hyp:s), the [whitened matrix deviation](goal) is the empirical second-moment matrix of the population-whitened features minus the identity matrix. -/
def whitenedMatrixDeviation {X : Type*} [MeasurableSpace X] (PX : Measure X) {k n : ℕ} -- @realizes \Delta(actual whitened empirical matrix minus the identity)
    (eta : X → Euclid k) (s : Sample X n) : Matrix (Fin k) (Fin k) ℝ :=
  empiricalWhitenedMatrix PX eta s - 1

/-- For [a population measure](hyp:PX), [a feature map](hyp:eta), [a sample](hyp:s), and [an observation index](hyp:i), the [sample whitened feature vector](goal) is the population-whitened feature evaluated at that observation's covariate. -/
def sampleWhitenedFeature {X : Type*} [MeasurableSpace X] (PX : Measure X) {k n : ℕ} -- @realizes Z_{\eta,i}(the same deterministic population whitening function evaluated at the i-th covariate)
    (eta : X → Euclid k) (s : Sample X n) (i : Fin n) : Euclid k :=
  Prior.whitenedFeature PX eta (s i).1

-- PRIOR: Papers.CateLrNov22.Prior.leastSquares_inverse_formula
-- @node: blpEstimator_gram_inverse
/-- If [the sample folds satisfy the balanced-fold conditions](hyp:hfold),
[the fold outcome regressions are measurable](hyp:hreg), [the fold propensity
estimates are measurable](hyp:hprop), [the propensity clipping level lies strictly between zero and one half](hyp:hco),
[the outcome clipping bounds are ordered](hyp:hy), [the feature map is measurable](hyp:heta),
and [the empirical feature second-moment matrix is invertible](hyp:hinv), then
[the BLP estimator selected by the measurable least-squares choice equals the
inverse empirical second-moment matrix multiplied by the sample average of
features times fold pseudo-outcomes](goal). -/
lemma blpEstimator_gram_inverse {X : Type*} [MeasurableSpace X] {n L k : ℕ}
    (fold : Fin L → Finset (Fin n)) (hfold : Prior.balancedFolds fold)
    (rawG : Prior.FoldRegression (X := X) fold) (rawM : Prior.FoldPropensity (X := X) fold)
    (hreg : ∀ j, Measurable (rawG j)) (hprop : ∀ j, Measurable (rawM j))
    (co Ymin Ymax : ℝ) (hco : 0 < co ∧ co < 1/2) (hy : Ymin ≤ Ymax)
    (eta : X → Euclid k) (heta : Measurable eta)
    (choice : blpLeastSquaresChoice fold rawG rawM co Ymin Ymax eta)
    (s : Sample X n) (hinv : IsUnit (empiricalFeatureMatrix eta s)) :
    blpEstimator fold hfold rawG rawM hreg hprop co Ymin Ymax hco hy eta heta choice s =
      WithLp.toLp 2 ((empiricalFeatureMatrix eta s)⁻¹.mulVec (fun j =>
        (n : ℝ)⁻¹ * ∑ i, Prior.foldPseudoOutcomes fold rawG rawM co Ymin Ymax s i * eta (s i).1 j)) := by
  exact Prior.leastSquares_inverse_formula (hfold.1.trans hfold.2.1) eta
    (Prior.foldPseudoOutcomes fold rawG rawM co Ymin Ymax) s (choice.1 s)
    (choice.2.2 s) ((Matrix.isUnit_iff_isUnit_det _).mp hinv).ne_zero

end
end Papers.CateLrNov22
