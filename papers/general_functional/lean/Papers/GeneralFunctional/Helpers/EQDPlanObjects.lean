module

public import Papers.GeneralFunctional.EqdVerificationComponents
public import Papers.GeneralFunctional.Helpers.ExampleReadings
public import Mathlib.MeasureTheory.Function.EssSup

/-!
# Registered EQD constructions

These names package the existing physical quantile formulas, the full weak
candidate law class, and the two extended weak direction gauges. Slice density
bounds use the product interval reference almost everywhere. No rate or
derivative-existence conclusion is an input to these constructions.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.GeneralFunctional

-- @env: S13
variable {X : Type*} [MeasurableSpace X]

/-- For [density and three derivative budgets](hyp:l,u,CX,CY₁,CY₂) and [a real treatment-outcome slice](hyp:h), [the slice domain requires integrability under the product interval reference, strict positivity at every physical point, the almost-everywhere density box l/2≤h≤2u, C1 treatment and C2 outcome sections, and pointwise bounds by twice the respective budgets on the treatment and first two outcome within-derivatives](goal).

@realizes \gM(positive integrable smooth EQD slice domain)
-/
def eqdPlanSliceDomain (l u CX CY₁ CY₂ : ℝ) (h : ℝ × ℝ → ℝ) : Prop :=
  Integrable h (intervalReference.prod intervalReference) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, 0 < h (t, y)) ∧
  Assumptions.Pin87 h l u ∧
  (∀ y ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ 1 (fun t => h (t, y)) (Icc 0 1)) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ 2 (fun y => h (t, y)) (Icc 0 1)) ∧
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
    |derivWithin (fun v => h (v, y)) (Icc 0 1) t| ≤ 2 * CX ∧
    |derivWithin (fun v => h (t, v)) (Icc 0 1) y| ≤ 2 * CY₁ ∧
    |derivWithin (fun v => derivWithin (fun z => h (t, z)) (Icc 0 1) v)
      (Icc 0 1) y| ≤ 2 * CY₂

namespace Definitions

/-- For [density and derivative parameters](hyp:l,u,CX,CY₁,CY₂) and [a slice already carrying integrability, positivity, the almost-everywhere box and physical smoothness and derivative bounds](hyp:h), [this proposition packages that constrained slice without adding any fields or further member conditions](goal). The constraint is in the subtype parameter; the structure itself is fieldless. -/
structure EqdSliceClass (l u CX CY₁ CY₂ : ℝ)
    (h : {h : ℝ × ℝ → ℝ // eqdPlanSliceDomain l u CX CY₁ CY₂ h}) : Prop where

/-- For [a covariate reference](hyp:μX), [density and derivative parameters](hyp:l,u,CX,CY₁,CY₂), [positivity of l](hyp:_hl), [a law admitting a represented density in the full weak EQD domain](hyp:P), [a conditional quantile level](hyp:q) with [0<q<1](hyp:_hq), and [a weight](hyp:w), [return seven raw objects computed from the same continuous-outcome application-density selection: the lower conditional quantile, weak auxiliary, weighted dose-derivative map, strict quantile score, negative weighted-marginal weak derivative divided by the marginal, conditional density at the quantile, and weak outcome derivative of the density at the quantile divided by the marginal](goal). The auxiliary divides the weighted-marginal weak derivative by the joint density at the quantile. The score is the strict outcome-below-threshold indicator minus q. This tuple does not assert derivative existence, moment identities or rates. -/
noncomputable def EqdScoreObjects (μX : Measure X)
    (l u CX CY₁ CY₂ : ℝ) (_hl : 0 < l)
    (P : {P : ProbabilityMeasure ((X × ℝ) × ℝ) //
      ∃ p, RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p ∧
        EqdWeakDomain μX l u CX CY₁ CY₂ p})
    (q : ℝ) (_hq : 0 < q ∧ q < 1) (w : X × ℝ → ℝ) :=
  let p := applicationDensity ((μX.prod intervalReference).prod intervalReference)
    EqdContinuousSections P.val
  let numerator := fun z : X × ℝ =>
    weakIntervalDerivative (fun t => w (z.1, t) * eqdMarginal p (z.1, t)) z.2
  (eqdQuantileRaw p q, -- @realizes \gamma(conditional lower quantile at q)
    eqdWeakAlphaRaw p q w, -- @realizes \alpha(weighted marginal derivative divided by quantile density)
    eqdLinearMap w, -- @realizes m_1(weight times the nuisance x1 derivative)
    (fun (o : (X × ℝ) × ℝ) (a : ℝ) => (if o.2 < a then (1 : ℝ) else 0) - q), -- @realizes \rho(strict conditional quantile score)
    (fun z : X × ℝ => -numerator z / eqdMarginal p z), -- @realizes \nu_m(negative weighted marginal derivative divided by marginal)
    (fun z : X × ℝ => p (z, eqdQuantileRaw p q z) / eqdMarginal p z), -- @realizes \nu_\rho(conditional density at the quantile)
    (fun z : X × ℝ =>
      weakIntervalDerivative (fun y => p (z, y)) (eqdQuantileRaw p q z) /
        eqdMarginal p z)) -- @realizes \upsilon_\rho(conditional y derivative at the quantile)

-- @node: def:eqd-candidate-class
/-- For [a covariate reference](hyp:μX), [anchor law and raw anchor density](hyp:Phat,phat), [quantile level and weight](hyp:q,w), [local radius, density and derivative budgets](hyp:r,l,u,CX,CY₁,CY₂), [two nonnegative nuisance tolerances](hyp:εγ,εα), and [a candidate law already in the full weak EQD uncertainty class at those parameters](hyp:P), [this fieldless proposition packages that candidate without additional member conditions](goal). Its carrier retains the full weak class, rather than requiring every candidate to have smooth sections. -/
structure EqdCandidateClass (μX : Measure X)
    (Phat : ProbabilityMeasure ((X × ℝ) × ℝ))
    (phat : (X × ℝ) × ℝ → ℝ) (q : ℝ) (w : X × ℝ → ℝ)
    (r l u CX CY₁ CY₂ : ℝ) (εγ εα : ℝ≥0)
    (P : {P : ProbabilityMeasure ((X × ℝ) × ℝ) //
      P ∈ eqdUncertaintyClass μX Phat phat q w r l u CX CY₁ CY₂ εγ εα}) : Prop where

-- @node: def:eqd-weak-derivative-convention
/-- For [a covariate reference](hyp:μX), [return the genuine weak training derivative relation, the extended essential-supremum norm for real functions, and the extended-real essential infimum, all under the same covariate-times-treatment-times-outcome reference](goal). No finiteness or derivative-existence certificate is asserted by this tuple. -/
noncomputable def EqdWeakDerivativeConvention (μX : Measure X) :=
  (EqdWeakDerivatives μX,
    (fun f : (X × ℝ) × ℝ → ℝ =>
      eLpNorm f ⊤ ((μX.prod intervalReference).prod intervalReference)),
    (fun f : (X × ℝ) × ℝ → EReal =>
      essInf f ((μX.prod intervalReference).prod intervalReference)))

-- @node: def:eqd-direction-norms
/-- For [a covariate reference](hyp:μX), [return the training weak-Sobolev signed-measure gauge on the triple reference and the target weak-dose gauge on the covariate-dose reference](goal). These are the actual extended gauges; they retain infinity outside their absolute-continuity and weak-jet domains. -/
noncomputable def EqdDirectionNorms (μX : Measure X) :=
  (WeakTrainingNormDraft.weakTrainingGauge μX, WeakDoseNormDraft.weakDoseGauge μX)

end Definitions

namespace Assumptions

-- keep: Currently unused saved-checkpoint/API compatibility endpoint Pin89 in EQDPlanObjects; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [a covariate reference](hyp:μX), [a training signed-measure size function](hyp:normG), and [a target signed-measure size function](hyp:normK), [the training function equals the weak training gauge and the target function equals the weak dose gauge for that reference](goal). The gauges use their distinct triple and covariate-dose references. -/
def Pin89 (μX : Measure X)
    (normG : SignedMeasure ((X × ℝ) × ℝ) → ℝ≥0∞)
    (normK : SignedMeasure (X × ℝ) → ℝ≥0∞) : Prop :=
  normG = WeakTrainingNormDraft.weakTrainingGauge μX ∧
    normK = WeakDoseNormDraft.weakDoseGauge μX

end Assumptions

end Papers.GeneralFunctional
