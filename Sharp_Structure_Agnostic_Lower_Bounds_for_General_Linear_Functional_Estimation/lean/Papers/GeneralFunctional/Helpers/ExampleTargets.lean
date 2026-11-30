module

public import Papers.GeneralFunctional.Helpers.ATEModel
public import Papers.GeneralFunctional.Helpers.NoShiftCoupling
public import Papers.GeneralFunctional.Helpers.Univariate
public import Mathlib.MeasureTheory.Function.EssSup

/-!
# Concrete application coordinates, versions, and targets
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional


-- @env: S8
variable {X : Type*} [MeasurableSpace X]

open Classical in
/-- For a [reference measure](hyp:μ), a [predicate on density presentations](hyp:regular), and a [probability law](hyp:P), [the selected density](goal) is one certified density satisfying regular when such a presentation exists. Otherwise it is the real-valued Radon–Nikodym expression for P with respect to μ. The fallback does not by itself certify domination or the regularity predicate. -/
noncomputable def applicationDensity {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (regular : (E → ℝ) → Prop) (P : ProbabilityMeasure E) : E → ℝ :=
  if h : ∃ p : E → ℝ, RepresentsDensity μ P p ∧ regular p then Classical.choose h
  else fun x => ((P : Measure E).rnDeriv μ x).toReal

/-- [The interval reference measure](goal) is Lebesgue measure restricted to the closed unit interval. It is used for the continuous treatment and response coordinates. -/
noncomputable def intervalReference : Measure ℝ := volume.restrict (Set.Icc 0 1)

/-- For a [raw binary-response density](hyp:p) and a [covariate](hyp:x), [the binary mean expression](goal) is p at response true divided by the sum at false and true. The denominator uses total real division, so the expression is zero when the denominator is zero. -/
noncomputable def binaryMean (p : X × Bool → ℝ) (x : X) : ℝ := p (x, true) / (p (x, false)
  + p (x, true))
-- @realizes g(natural binary arm mean from a raw density)
/-- For a [raw density of covariates, binary treatment and binary response](hyp:p), a [treatment arm](hyp:d), and a [covariate](hyp:x), [the arm-mean expression](goal) is the true-response density divided by the sum of both response densities within that same arm. A conditional-expectation interpretation needs the corresponding density facts. -/
noncomputable def binaryArmMean (p : (X × Bool) × Bool → ℝ) (d : Bool) (x : X) : ℝ :=
  p ((x, d), true) / (p ((x, d), false) + p ((x, d), true))
/-- For a [raw density of covariates, treatment and response](hyp:p), a [covariate](hyp:x), and a [treatment arm](hyp:d), [the arm mass](goal) sums the raw densities over both binary response values in that arm. The definition imposes no positivity or normalization requirement on p. -/
def binaryTreatmentMass (p : (X × Bool) × Bool → ℝ) (x : X) (d : Bool) : ℝ :=
  p ((x, d), false) + p ((x, d), true)
/-- For a [raw binary treatment-response density](hyp:p) and a [covariate](hyp:x), [the covariate mass](goal) is the sum of the two treatment-arm masses. Each arm mass already sums over both response values. -/
def binaryCovariateMass (p : (X × Bool) × Bool → ℝ) (x : X) : ℝ :=
  binaryTreatmentMass p x false + binaryTreatmentMass p x true
/-- For a [raw binary treatment-response density](hyp:p) and a [covariate](hyp:x), [the propensity expression](goal) divides the true-treatment arm mass by the covariate mass. Division at zero is defined to be zero; overlap is a separate condition. -/
noncomputable def binaryPropensity (p : (X × Bool) × Bool → ℝ) (x : X) : ℝ :=
  binaryTreatmentMass p x true / binaryCovariateMass p x

/-- For a [covariate probability reference](hyp:μX), [the pair of example references](goal) consists of the covariate measure times interval Lebesgue measure times binary counting measure, and the covariate measure times two binary counting measures. These references support the continuous-treatment and binary-treatment examples respectively.

coordinates use counting measure. @realizes \mu(the example product reference) -/
noncomputable def Definitions.ExamplesReferenceMeasures (μX : ProbabilityMeasure X) :=
  (((μX : Measure X).prod intervalReference).prod (Measure.count : Measure Bool),
    ((μX : Measure X).prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))

/-- For a [covariate dimension](hyp:K), [the log-odds reference](goal) is cube Lebesgue reference times counting measure on treatment and counting measure on response. This fixed reference does not force all candidate laws to have the same covariate marginal. -/
noncomputable def Definitions.LodReferenceMeasure (K : ℕ) : Measure ((AteCube K × Bool) × Bool) :=
  ((ateCubeReference K).prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)

/-- For a [training probability law](hyp:P) and a [signed training direction](hyp:G), [the no-shift pair](goal) consists of the training covariate marginal and the pushforward of G under the covariate projection. The target law and its signed direction use the same projection. -/
noncomputable def Definitions.ExamplesNoShiftConvention {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (G : SignedMeasure (Z × W)) :=
  (trainingMarginal P, G.map Prod.fst)

/-- For a [binary treatment-response law](hyp:P), [the treated observation measure](goal) is its restriction to treatment true scaled by the inverse of that event mass. It is a probability measure when that mass is positive; at zero mass the total measure operations return the zero measure. -/
noncomputable def treatedMeasure (P : ProbabilityMeasure ((X × Bool) × Bool))
  : Measure ((X × Bool) × Bool) :=
  let μ := (P : Measure ((X × Bool) × Bool))
  (μ {o | o.1.2 = true})⁻¹ • μ.restrict {o | o.1.2 = true}

/-- For a [training law](hyp:P), [positive probability of treatment true](hyp:h) implies [that the fixed treated observation measure is a probability measure](goal). Restriction and normalization use the same event in P. -/
lemma treatedMeasure_isProbability (P : ProbabilityMeasure ((X × Bool) × Bool))
    (h : 0 < (P : Measure ((X × Bool) × Bool)) {o | o.1.2 = true}) :
    IsProbabilityMeasure (treatedMeasure P) := by
  constructor
  rw [treatedMeasure,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
  exact ENNReal.inv_mul_cancel h.ne' (measure_ne_top _ _)

-- @node: def:att-coupled-model
/-- For a [binary treatment-response law](hyp:P) and [positive mass of treatment true](hyp:h), [the coupled target law](goal) is the covariate pushforward of the normalized treated observation measure. It is a probability law on the original covariate space.

@realizes Q(the treated covariate law, on X)
@realizes \hat Q(the same construction at the anchor) -/
noncomputable def Definitions.AttCoupledModel (P : ProbabilityMeasure ((X × Bool) × Bool))
    (h : 0 < (P : Measure ((X × Bool) × Bool)) {o | o.1.2 = true}) : ProbabilityMeasure X :=
  letI := treatedMeasure_isProbability P h
  ProbabilityMeasure.map (⟨treatedMeasure P, inferInstance⟩ : ProbabilityMeasure ((X × Bool)
    × Bool))
    (measurable_fst.comp measurable_fst).aemeasurable

/-- For a [covariate reference](hyp:μX), a [binary treatment-response law](hyp:P), and a [target covariate law](hyp:Q), [the ATT control functional](goal) is the Q-integral of the control-arm regression computed from the selected density of P. This definition fixes its density selection and uses the total real integral; integrability requires separate verification. -/
-- @realizes \chi_{\att}(actual Q-mean of the control regression)
noncomputable def Definitions.AttFunctional (μX : Measure X)
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure X) : ℝ :=
  let p := applicationDensity ((μX.prod (Measure.count : Measure Bool)).prod
    (Measure.count : Measure Bool)) (fun _ => True) P
  ∫ x, binaryArmMean p false x ∂(Q : Measure X)

/-- For a [covariate reference](hyp:μX), a [binary treatment-response law](hyp:P), and [positive treatment mass](hyp:h), [the ATT target](goal) subtracts the control functional under the coupled treated covariate law from the treated-law mean of the binary response. Both terms use the same training law P. -/
-- @realizes \theta_{\att}(treated observed mean minus treated control mean)
noncomputable def Definitions.AttTarget (μX : Measure X)
    (P : ProbabilityMeasure ((X × Bool) × Bool))
    (h : 0 < (P : Measure ((X × Bool) × Bool)) {o | o.1.2 = true}) : ℝ :=
  (∫ o, (if o.2 then (1 : ℝ) else 0) ∂treatedMeasure P) -
    Definitions.AttFunctional μX P (Definitions.AttCoupledModel P h)

/-- At a [real argument](hyp:a), [the logistic link](goal) is the reciprocal of one plus exp of negative a. It is the fixed link used in the log-odds score. -/
noncomputable def logistic (a : ℝ) : ℝ := (1 + Real.exp (-a))⁻¹
/-- For a [real input](hyp:g), [the log-odds expression](goal) is the real logarithm of the quotient g / (1 - g). The expression is defined for every real g; its usual inverse-logistic interpretation requires g strictly between zero and one. -/
noncomputable def logOdds (g : ℝ) : ℝ := Real.log (g / (1 - g))
/-- For a [observation of covariates, treatment and response](hyp:o) and a [scalar nuisance argument](hyp:a), [the log-odds score](goal) is the binary response minus the logistic mean, divided by that mean times one minus the mean. Treatment and covariates are not used in this scalar formula. -/
noncomputable def lodScore (o : (X × Bool) × Bool) (a : ℝ) : ℝ :=
  ((if o.2 then (1 : ℝ) else 0) - logistic a) / (logistic a * (1 - logistic a))

-- @node: def:lod-target
/-- For a [covariate reference](hyp:μX) and a [binary treatment-response law](hyp:P), [the log-odds target](goal) is the P-expectation of the true-arm log odds minus the false-arm log odds, computed from the same selected density. The candidate law supplies the expectation as well as the density used in both regressions.

@realizes \chi_{\mathrm{LOD}}(candidate-law expectation of the arm log-odds contrast)
@realizes \Lambda(the fixed logistic link) -/
noncomputable def Definitions.LodTarget (μX : Measure X)
    (P : ProbabilityMeasure ((X × Bool) × Bool)) : ℝ :=
  let p := applicationDensity ((μX.prod (Measure.count : Measure Bool)).prod
    (Measure.count : Measure Bool)) (fun _ => True) P
  ∫ o, logOdds (binaryArmMean p true o.1.1) - logOdds (binaryArmMean p false o.1.1)
    ∂(P : Measure ((X × Bool) × Bool))

-- @env: S12
/-- For a [covariate reference](hyp:μX), a [binary-response training law](hyp:P), and two [first](hyp:F₁) and [second](hyp:F₂) target covariate laws, [the distribution-shift target](goal) is the second-law mean of the selected binary regression minus its first-law mean. The two means use the same training-law regression.

argument. @realizes \chi_{\dis}(the difference of the two actual law integrals) -/
noncomputable def Definitions.DsTarget (μX : Measure X)
    (P : ProbabilityMeasure (X × Bool)) (F₁ F₂ : ProbabilityMeasure X) : ℝ :=
  let p := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) P
  (∫ x, binaryMean p x ∂(F₂ : Measure X)) - ∫ x, binaryMean p x ∂(F₁ : Measure X)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint dsLinearMap in ExampleTargets; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For a [covariate reference](hyp:μX), two [first](hyp:f₁) and [second](hyp:f₂) weight functions, an [evaluation argument](hyp:_x), and a [whole nuisance function](hyp:h), [the distribution-shift moment expression](goal) integrates h multiplied by the difference f₂ - f₁ under μX. Its value is constant in the evaluation argument; the definition does not assert boundedness or absolute integrability for arbitrary inputs. -/
noncomputable def dsLinearMap (μX : Measure X) (f₁ f₂ : X → ℝ) (_x : X) (h : X → ℝ) : ℝ :=
  ∫ u, h u * (f₂ u - f₁ u) ∂μX

-- @env: S10
/-- For a [raw continuous-treatment and binary-response density](hyp:p), a [covariate](hyp:x), and a [treatment value](hyp:d), [the regression expression](goal) is the true-response density divided by the sum over both response values at that treatment. Zero denominators use total real division. -/
noncomputable def continuousRegression (p : (X × ℝ) × Bool → ℝ) (x : X) (d : ℝ) : ℝ :=
  p ((x, d), true) / (p ((x, d), false) + p ((x, d), true))
/-- For a [raw continuous-treatment and binary-response density](hyp:p), a [covariate](hyp:x), and a [treatment value](hyp:d), [the treatment mass expression](goal) sums the densities at both binary response values. Density and measurability properties are not imposed by this definition. -/
def continuousMass (p : (X × ℝ) × Bool → ℝ) (x : X) (d : ℝ) : ℝ :=
  p ((x, d), false) + p ((x, d), true)

/-- For a [real function](hyp:f) and a [proposed derivative](hyp:df), [the weak interval derivative property](goal) requires both functions to be integrable on the closed unit interval. Their integration by parts identity must hold against every compactly supported C-infinity test function whose support lies in the open unit interval. This imposes no endpoint value or boundary condition on f. -/
def HasWeakIntervalDerivative (f df : ℝ → ℝ) : Prop :=
  IntegrableOn f (Set.Icc 0 1) volume ∧ IntegrableOn df (Set.Icc 0 1) volume ∧
  ∀ φ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
    Function.support φ ⊆ Set.Ioo 0 1 →
    (∫ t in (0 : ℝ)..1, f t * deriv φ t) = -(∫ t in (0 : ℝ)..1, df t * φ t)

/-- For a [function](hyp:f), an [integer scale index](hyp:n), and an [evaluation argument](hyp:t), [the derivative approximation](goal) is the difference of the forward and backward integrals of the unit-interval indicator times f, multiplied by (n + 1)². Both intervals have length the reciprocal of (n + 1). The positive scale is defined for every natural n. -/
noncomputable def weakIntervalDerivativeApprox (f : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) ^ 2 *
    ((∫ v in t..t + (((n + 1 : ℕ) : ℝ))⁻¹,
        (Set.Icc (0 : ℝ) 1).indicator f v) -
     (∫ v in t - (((n + 1 : ℕ) : ℝ))⁻¹..t,
        (Set.Icc (0 : ℝ) 1).indicator f v))

/-- For a [function](hyp:f) and an [evaluation argument](hyp:t), [the fixed weak-derivative version](goal) is the real conversion of the extended-real liminf of its countable integral-average approximations. Infinite liminf values convert to zero. Agreement almost everywhere with a genuine weak derivative is a proved property on the weak domain, not a conclusion for arbitrary f. -/
noncomputable def weakIntervalDerivative (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Filter.liminf (fun n : ℕ => (weakIntervalDerivativeApprox f n t : EReal)) atTop).toReal

-- @node: def:wad-target
/-- For a [covariate reference](hyp:μX), a [continuous-treatment and binary-response law](hyp:P), and an [interval weight](hyp:ω), [the weighted average derivative target](goal) first selects a density admitting a weak derivative of the regression on almost every covariate section when such a presentation exists. It then takes the P-integral of the interval integral of ω times the fixed weak-derivative version. The interval uses Lebesgue integration; the outer expectation uses the candidate law.

@realizes \chi_{\wad}(weighted weak derivative integrated in d and candidate X) -/
noncomputable def Definitions.WadTarget (μX : Measure X)
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (ω : ℝ → ℝ) : ℝ :=
  let p := applicationDensity ((μX.prod intervalReference).prod (Measure.count : Measure Bool))
    (fun p => ∀ᵐ x ∂μX, ∃ dg, HasWeakIntervalDerivative (continuousRegression p x) dg) P
  ∫ o, (∫ u in (0 : ℝ)..1, ω u * weakIntervalDerivative (continuousRegression p o.1.1) u)
    ∂(P : Measure ((X × ℝ) × Bool))

-- @node: def:ape-target
/-- For a [covariate reference](hyp:μX), a [continuous-treatment and binary-response law](hyp:P), and a [fixed policy](hyp:τ), [the average-policy target](goal) is the P-integral of the selected regression at the transformed treatment minus its value at the original treatment. The same policy and selected density are used for both terms.

@realizes \chi_{\ape}(the candidate-law expectation with the same fixed policy)
@realizes \tau(the known transformation of the treatment interval) -/
noncomputable def Definitions.ApeTarget (μX : Measure X)
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (τ : ℝ → ℝ) : ℝ :=
  let p := applicationDensity ((μX.prod intervalReference).prod (Measure.count : Measure Bool))
    (fun _ => True) P
  ∫ o, continuousRegression p o.1.1 (τ o.1.2) - continuousRegression p o.1.1 o.1.2
    ∂(P : Measure ((X × ℝ) × Bool))

/-- For a [raw density](hyp:p), a [policy](hyp:τ), an [inverse map](hyp:τinv), a [covariate](hyp:x), and a [treatment argument](hyp:d), [the transported-density expression](goal) divides the raw mass at the inverse argument by the product of the absolute derivative of τ there and the original integrated treatment mass. The derivative is taken within the closed unit interval. An inverse identity, a nonzero Jacobian and the transport interpretation require their own hypotheses. -/
-- @realizes p_\tau(transported conditional density with the absolute Jacobian)
noncomputable def transportedConditionalDensity (p : (X × ℝ) × Bool → ℝ)
    (τ τinv : ℝ → ℝ) (x : X) (d : ℝ) : ℝ :=
  continuousMass p x (τinv d) /
    (|derivWithin τ (Set.Icc 0 1) (τinv d)| * ∫ u in (0 : ℝ)..1, continuousMass p x u)
/-- For a [raw density](hyp:p), a [policy](hyp:τ), an [inverse map](hyp:τinv), and a [covariate-treatment argument](hyp:z), [the raw policy auxiliary expression](goal) is the inverse-argument treatment mass divided by the product of the absolute within-interval policy derivative there and the original local treatment mass, minus one. This formula is defined even when the denominator vanishes. -/
noncomputable def apeAlphaRaw (p : (X × ℝ) × Bool → ℝ)
    (τ τinv : ℝ → ℝ) (z : X × ℝ) : ℝ :=
  continuousMass p z.1 (τinv z.2) /
    (|derivWithin τ (Set.Icc 0 1) (τinv z.2)| * continuousMass p z.1 z.2) - 1
-- keep: Currently unused saved-checkpoint/API compatibility endpoint wadAlphaRaw in ExampleTargets; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For a [raw density](hyp:p), an [interval weight](hyp:ω), and a [covariate-treatment argument](hyp:z), [the raw weighted-derivative auxiliary expression](goal) is minus the within-interval derivative of ω times the integrated treatment mass, divided by the local treatment mass. Total real division fixes its value at a zero denominator. -/
noncomputable def wadAlphaRaw (p : (X × ℝ) × Bool → ℝ) (ω : ℝ → ℝ) (z : X × ℝ) : ℝ :=
  -derivWithin ω (Set.Icc 0 1) z.2 *
    (∫ u in (0 : ℝ)..1, continuousMass p z.1 u) / continuousMass p z.1 z.2

end Papers.GeneralFunctional
