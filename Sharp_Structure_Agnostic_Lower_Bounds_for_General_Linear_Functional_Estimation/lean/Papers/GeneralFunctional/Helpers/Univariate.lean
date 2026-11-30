module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import StatLean.HypothesisTesting.ForMathlib.QuantileFunction
public import Papers.GeneralFunctional.UnivariateInvariantComponents
public import Papers.GeneralFunctional.UnivariateAverageComponents

/-!
# Density perturbations preserving density at a moving quantile

Source: `sections/appendix/examples/sec_eqd_proof.tex:423–443`.
The density and its perturbed density are functions on the unit interval. Their
CDFs are extended by zero and one outside that interval before taking the lower
generalized inverse. No perturbed-density validity is silently inferred from
the zero-mass extension condition.
-/

@[expose] public section

open MeasureTheory

namespace Papers.GeneralFunctional

/-- The [real function](hyp:p) satisfies [the unit-interval density condition](goal) when it is integrable and pointwise nonnegative on the closed unit interval and its integral over that interval equals one. -/
def unitIntervalDensity (p : ℝ → ℝ) : Prop :=
  IntegrableOn p (Set.Icc 0 1) volume ∧
  (∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p y) ∧
  (∫ y in (0 : ℝ)..1, p y) = 1

/-- For a [real integrand](hyp:p), [the extended interval cumulative-integral function](goal) is zero below zero, one above one, and the integral from zero to the [evaluation point](hyp:y) inside the unit interval. Its interpretation as a distribution function uses the separate density conditions. -/
noncomputable def unitIntervalCDF (p : ℝ → ℝ) (y : ℝ) : ℝ :=
  if y < 0 then 0 else if 1 < y then 1 else ∫ u in (0 : ℝ)..y, p u

namespace Definitions

/-- For a [baseline function](hyp:p) satisfying the [unit-interval density conditions](hyp:_hp), and a [quantile level](hyp:q) lying [strictly between zero and one](hyp:_hq), [the baseline quantile](goal) is the lower generalized inverse of its extended interval distribution function.

@realizes y_q(the lower q-quantile of the baseline density) -/
noncomputable def UnivariateQuantile (p : ℝ → ℝ) (q : ℝ)
    (_hp : unitIntervalDensity p) (_hq : q ∈ Set.Ioo (0 : ℝ) 1) : ℝ :=
  StatLean.HypothesisTesting.quantile (unitIntervalCDF p) q

-- @node: def:alpha-invariant-lambda
/-- The [baseline function](hyp:p), a [chosen center](hyp:yq), and an [evaluation point](hyp:y) determine [the prescribed density-ratio function](goal). At the center it uses the derivative divided by the density; elsewhere it divides the density difference from the center by the integral between the center and the evaluation point. Its continuity is proved separately under the density assumptions.

@realizes \lambda(the quotient off y_q and derivative ratio at y_q) -/
noncomputable def AlphaInvariantLambda (p : ℝ → ℝ) (yq y : ℝ) : ℝ :=
  if y = yq then deriv p yq / p yq
  else (p y - p yq) / ∫ z in yq..y, p z

-- @node: def:alpha-invariant-delta
/-- For a [baseline function](hyp:p) and a [chosen center](hyp:yq), [the perturbation pair](goal) consists of the exponential of the integral of the prescribed ratio and the product of that ratio with the exponential. Under the later density and interval assumptions, the second component is proved to be the derivative of the first.

@realizes D(the exponential of the integral of lambda)
@realizes \delta(the product lambda D) -/
noncomputable def AlphaInvariantDelta (p : ℝ → ℝ) (yq : ℝ) :
    (ℝ → ℝ) × (ℝ → ℝ) :=
  let D := fun y => Real.exp (∫ s in yq..y, AlphaInvariantLambda p yq s)
  (D, fun y => AlphaInvariantLambda p yq y * D y)

/-- The [baseline and perturbation functions](hyp:p,deltaBar), [perturbation amplitude](hyp:eta), and [quantile level](hyp:q) define [the perturbed lower quantile](goal), assuming the [perturbed function is a unit-interval density](hyp:hp) and the [level lies strictly between zero and one](hyp:hq).

@realizes y_{\eta,q}(the q-quantile of the actual perturbed density) -/
noncomputable def AlphaInvariantPerturbedQuantile
    (p deltaBar : ℝ → ℝ) (eta q : ℝ)
    (hp : unitIntervalDensity (fun y => p y + eta * deltaBar y))
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : ℝ :=
  UnivariateQuantile (fun y => p y + eta * deltaBar y) q hp hq

end Definitions

namespace Assumptions

-- @node: ass:alpha-invariant-density
/-- For a [baseline function](hyp:p) and a [density lower bound](hyp:lp), [the regular baseline condition](goal) requires a unit-interval density that is three times continuously differentiable on the closed interval and bounded below there by the same positive constant. -/
def AlphaInvariantDensity (p : ℝ → ℝ) (lp : ℝ) : Prop :=
  unitIntervalDensity p ∧ ContDiffOn ℝ 3 p (Set.Icc (0 : ℝ) 1) ∧
  0 < lp ∧ ∀ y ∈ Set.Icc (0 : ℝ) 1, lp ≤ p y

-- @node: ass:alpha-invariant-interval
/-- For a [lower endpoint](hyp:rl), a [baseline quantile value](hyp:yq), and an [upper endpoint](hyp:ru), [the local interval condition](goal) requires the lower endpoint to be positive, the quantile to lie strictly between the endpoints, and the upper endpoint to be below one.

@realizes r_\ell(the lower endpoint strictly between zero and y_q)
@realizes r_u(the upper endpoint strictly between y_q and one) -/
def AlphaInvariantInterval (rl yq ru : ℝ) : Prop :=
  0 < rl ∧ rl < yq ∧ yq < ru ∧ ru < 1

-- @node: ass:alpha-invariant-extension
/-- For a [baseline function](hyp:p), an [extended perturbation](hyp:deltaBar), a [baseline quantile value](hyp:yq), and [matching-interval endpoints](hyp:rl,ru), [the extension condition](goal) requires two continuous derivatives on the unit interval and agreement with the product of the ratio function and exponential primitive on the matching interval. Its integral from zero to the lower endpoint equals the exponential primitive at that endpoint, and its total integral over the unit interval is zero.

@realizes \bar\delta(the same extension in the matching and both mass conditions) -/
def AlphaInvariantExtension (p deltaBar : ℝ → ℝ) (yq rl ru : ℝ) : Prop :=
  ContDiffOn ℝ 2 deltaBar (Set.Icc (0 : ℝ) 1) ∧
  (∀ y ∈ Set.Icc rl ru, deltaBar y = (Definitions.AlphaInvariantDelta p yq).2 y) ∧
  (∫ u in (0 : ℝ)..rl, deltaBar u) = (Definitions.AlphaInvariantDelta p yq).1 rl ∧
  (∫ u in (0 : ℝ)..1, deltaBar u) = 0

-- @node: ass:alpha-invariant-quantile-location
/-- The [perturbed quantile value](hyp:yEta) satisfies [the local quantile condition](goal) when it belongs to the closed interval with [lower and upper endpoints](hyp:rl,ru). -/
def AlphaInvariantQuantileLocation (yEta rl ru : ℝ) : Prop := yEta ∈ Set.Icc rl ru

end Assumptions

-- @env: S14
variable (p deltaBar : ℝ → ℝ) (q lp eta rl ru : ℝ)

/-- A [three-times continuously differentiable density with a positive lower bound](hyp:hdensity), an [interior quantile level](hyp:hq), and a [compact interval containing the baseline quantile in its interior](hyp:hinterval) give [two continuous derivatives for the prescribed ratio throughout that interval](goal), including its assigned center value. -/
lemma alphaInvariantLambda_contDiffOn
    (hdensity : Assumptions.AlphaInvariantDensity p lp)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hinterval : Assumptions.AlphaInvariantInterval rl
      (Definitions.UnivariateQuantile p q hdensity.1 hq) ru) :
    ContDiffOn ℝ 2
      (Definitions.AlphaInvariantLambda p (Definitions.UnivariateQuantile p q hdensity.1 hq))
      (Set.Icc rl ru) := by
  exact UnivariateAverageComponents.removable_ratio_C2 p (Definitions.UnivariateQuantile p q hdensity.1 hq) rl ru lp
    hdensity.2.1 hdensity.2.2.1 hdensity.2.2.2 hinterval.1 hinterval.2.1 hinterval.2.2.1 hinterval.2.2.2

/-- Under the [regular positive density condition](hyp:hdensity), an [interior quantile level](hyp:hq), and the [strict local interval condition](hyp:hinterval), [the prescribed ratio is continuous on the compact local interval](goal), including the baseline quantile where its derivative-ratio value is assigned. -/
lemma alphaInvariantLambda_continuous
    (hdensity : Assumptions.AlphaInvariantDensity p lp)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hinterval : Assumptions.AlphaInvariantInterval rl
      (Definitions.UnivariateQuantile p q hdensity.1 hq) ru) :
    ContinuousOn
      (Definitions.AlphaInvariantLambda p (Definitions.UnivariateQuantile p q hdensity.1 hq))
      (Set.Icc rl ru)  := by
  let a := Definitions.UnivariateQuantile p q hdensity.1 hq
  have hsub : Set.Icc rl ru ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc hinterval.1.le hinterval.2.2.2.le
  have hpC : ContinuousOn p (Set.Icc rl ru) := hdensity.2.1.continuousOn.mono hsub
  have ha01 : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨hinterval.1.trans hinterval.2.1,hinterval.2.2.1.trans hinterval.2.2.2⟩
  have hpd : DifferentiableAt ℝ p a :=
    ((hdensity.2.1.differentiableOn (by norm_num)) a (Set.Ioo_subset_Icc_self ha01)).differentiableAt
      (Icc_mem_nhds ha01.1 ha01.2)
  have hpos : ∀ y ∈ Set.Icc rl ru, 0 < p y :=
    fun y hy => hdensity.2.2.1.trans_le (hdensity.2.2.2 y (hsub hy))
  exact UnivariateInvariantComponents.removable_ratio_continuous p a rl ru hinterval.2.1 hinterval.2.2.1 hpC hpd hpos

/-- The [regular positive density condition](hyp:hdensity), an [interior quantile level](hyp:hq), and the [strict local interval condition](hyp:hinterval) imply that [the product component is the derivative within the closed local interval of the exponential-integral component](goal) at every point of that interval, including its endpoints. -/
lemma alphaInvariantDelta_hasDerivWithinAt
    (hdensity : Assumptions.AlphaInvariantDensity p lp)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hinterval : Assumptions.AlphaInvariantInterval rl
      (Definitions.UnivariateQuantile p q hdensity.1 hq) ru) :
    ∀ y ∈ Set.Icc rl ru,
      HasDerivWithinAt
        (Definitions.AlphaInvariantDelta p (Definitions.UnivariateQuantile p q hdensity.1 hq)).1
        ((Definitions.AlphaInvariantDelta p (Definitions.UnivariateQuantile p q hdensity.1 hq)).2 y)
        (Set.Icc rl ru) y := by
  let a := Definitions.UnivariateQuantile p q hdensity.1 hq
  have hc := alphaInvariantLambda_continuous p q lp rl ru hdensity hq hinterval
  have hD := UnivariateInvariantComponents.exp_primitive_within (Definitions.AlphaInvariantLambda p a) a rl ru
    (hinterval.2.1.trans hinterval.2.2.1) ⟨hinterval.2.1.le,hinterval.2.2.1.le⟩ hc
  intro y hy
  simpa only [Definitions.AlphaInvariantDelta] using hD y hy

/-- Assume a [regular positive baseline density](hyp:hdensity), an [interior quantile level](hyp:hq), a [strict local interval around its quantile](hyp:hinterval), and a [twice continuously differentiable matching extension with the prescribed integral moments](hyp:hextension). If the [perturbed function is a normalized interval density](hyp:hperturbed) and its [quantile remains in the local interval](hyp:hlocation), then [the perturbed density at its own quantile equals the baseline density at the baseline quantile](goal). -/
lemma AlphaInvariantPerturbation
    (hdensity : Assumptions.AlphaInvariantDensity p lp)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hinterval : Assumptions.AlphaInvariantInterval rl
      (Definitions.UnivariateQuantile p q hdensity.1 hq) ru)
    (hextension : Assumptions.AlphaInvariantExtension p deltaBar
      (Definitions.UnivariateQuantile p q hdensity.1 hq) rl ru)
    (hperturbed : unitIntervalDensity (fun y => p y + eta * deltaBar y))
    (hlocation : Assumptions.AlphaInvariantQuantileLocation
      (Definitions.AlphaInvariantPerturbedQuantile p deltaBar eta q hperturbed hq) rl ru) :
    p (Definitions.AlphaInvariantPerturbedQuantile p deltaBar eta q hperturbed hq) +
      eta * deltaBar (Definitions.AlphaInvariantPerturbedQuantile p deltaBar eta q hperturbed hq) =
      p (Definitions.UnivariateQuantile p q hdensity.1 hq) := by
  let a := Definitions.UnivariateQuantile p q hdensity.1 hq
  let z := Definitions.AlphaInvariantPerturbedQuantile p deltaBar eta q hperturbed hq
  let D := (Definitions.AlphaInvariantDelta p a).1
  let d := (Definitions.AlphaInvariantDelta p a).2
  have hz : z ∈ Set.Icc rl ru := hlocation
  have hsub : Set.Icc rl ru ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc hinterval.1.le hinterval.2.2.2.le
  have ha : a ∈ Set.Icc rl ru := ⟨hinterval.2.1.le,hinterval.2.2.1.le⟩
  have hD : ∀ y ∈ Set.Icc rl ru, HasDerivWithinAt D (d y) (Set.Icc rl ru) y :=
    alphaInvariantDelta_hasDerivWithinAt p q lp rl ru hdensity hq hinterval
  have hBar := UnivariateInvariantComponents.matching_extension_integral D d deltaBar rl ru hinterval.1.le hinterval.2.2.2.le
    (hinterval.2.1.trans hinterval.2.2.1) hD hextension.1.continuousOn hextension.2.1 hextension.2.2.1 z hz
  have hBase := UnivariateInvariantComponents.density_quantile_level p hdensity.2.1.continuousOn hdensity.1.2.2 q hq
  have hBaseRoot : (∫ y in (0 : ℝ)..a, p y) = q := hBase.2
  have hPertC : ContinuousOn (fun y => p y + eta * deltaBar y) (Set.Icc (0 : ℝ) 1) := by
    apply (hdensity.2.1.continuousOn.add
      ((continuousOn_const : ContinuousOn (fun _ : ℝ => eta) (Set.Icc 0 1)).mul hextension.1.continuousOn)).congr
    intro y _hy
    rfl
  have hPert := UnivariateInvariantComponents.density_quantile_level (fun y => p y + eta * deltaBar y) hPertC hperturbed.2.2 q hq
  have hPertRoot : (∫ y in (0 : ℝ)..z, p y + eta * deltaBar y) = q := hPert.2
  have hz01 := hsub hz
  have ha01 := hsub ha
  have hiP : IntervalIntegrable p volume (0 : ℝ) z :=
    (hdensity.2.1.continuousOn.mono (Set.Icc_subset_Icc le_rfl hz01.2)).intervalIntegrable_of_Icc hz01.1
  have hiA : IntervalIntegrable p volume (0 : ℝ) a :=
    (hdensity.2.1.continuousOn.mono (Set.Icc_subset_Icc le_rfl ha01.2)).intervalIntegrable_of_Icc ha01.1
  have hiBar : IntervalIntegrable deltaBar volume (0 : ℝ) z :=
    (hextension.1.continuousOn.mono (Set.Icc_subset_Icc le_rfl hz01.2)).intervalIntegrable_of_Icc hz01.1
  rw [intervalIntegral.integral_add hiP (hiBar.const_mul eta),intervalIntegral.integral_const_mul,hBar] at hPertRoot
  have hDiff := intervalIntegral.integral_interval_sub_left hiP hiA
  rw [hBaseRoot] at hDiff
  have hEta : eta * D z = -(∫ y in a..z, p y) := by linarith
  have hIdentity := UnivariateInvariantComponents.removable_ratio_identity p a rl ru (hdensity.2.1.continuousOn.mono hsub)
    (fun y hy => hdensity.2.2.1.trans_le (hdensity.2.2.2 y (hsub hy))) ha z hz
  change Definitions.AlphaInvariantLambda p a z * (∫ y in a..z, p y) = p z - p a at hIdentity
  have hMatch := hextension.2.1 z hz
  change deltaBar z = Definitions.AlphaInvariantLambda p a z * D z at hMatch
  change p z + eta * deltaBar z = p a
  rw [hMatch]
  calc
    p z + eta * (Definitions.AlphaInvariantLambda p a z * D z) =
      p z + Definitions.AlphaInvariantLambda p a z * (eta * D z) := by ring
    _ = p z + Definitions.AlphaInvariantLambda p a z * (-(∫ y in a..z, p y)) := by rw [hEta]
    _ = p a := by nlinarith [hIdentity]

end Papers.GeneralFunctional
