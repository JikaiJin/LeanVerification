module

public import Papers.GeneralFunctional.Helpers.ExampleTargets
public import Papers.GeneralFunctional.Helpers.PartitionModel
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Conditional quantile targets on smooth and weak density domains
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional


-- @env: S13
variable {X : Type*} [MeasurableSpace X]

/-- Assume [the reference measure `μX`](hyp:μX); [the functions `p dx dy dyy` of type `(X × ℝ) × ℝ → ℝ`](hyp:p,dx,dy,dyy). Then [Weak derivatives in the two real coordinates, on each remaining-covariate slice. The y second derivative is the weak derivative of the same first one](goal). -/
def EqdWeakDerivatives (μX : Measure X) (p dx dy dyy : (X × ℝ) × ℝ → ℝ) : Prop :=
  Measurable dx ∧ Measurable dy ∧ Measurable dyy ∧
  (∀ᵐ x ∂μX, ∀ᵐ y ∂intervalReference,
    HasWeakIntervalDerivative (fun t => p ((x, t), y)) (fun t => dx ((x, t), y))) ∧
  (∀ᵐ z ∂μX.prod intervalReference,
    HasWeakIntervalDerivative (fun y => p (z, y)) (fun y => dy (z, y)) ∧
    HasWeakIntervalDerivative (fun y => dy (z, y)) (fun y => dyy (z, y)))

/-- For [the covariate reference measure `μX`](hyp:μX), [the density lower bound `l` and the density upper bound `u` and the dose-derivative budget `CX` and the first outcome-derivative budget `CY₁` and the second outcome-derivative budget `CY₂`](hyp:l,u,CX,CY₁,CY₂), [the raw training density `p`](hyp:p), define [existence of genuine weak dose, outcome, and second outcome derivatives with the density bounds l/2 ≤ p ≤ 2u and all three doubled derivative budgets almost everywhere under the product reference](goal).

Full weak density domain, with all five original essential constraints. -/
def EqdWeakDomain (μX : Measure X) (l u CX CY₁ CY₂ : ℝ)
    (p : (X × ℝ) × ℝ → ℝ) : Prop :=
  ∃ dx dy dyy : (X × ℝ) × ℝ → ℝ,
    EqdWeakDerivatives μX p dx dy dyy ∧
    ∀ᵐ o ∂(μX.prod intervalReference).prod intervalReference,
      l / 2 ≤ p o ∧ p o ≤ 2 * u ∧ |dx o| ≤ 2 * CX ∧ |dy o| ≤ 2 * CY₁ ∧ |dyy o| ≤ 2 * CY₂

/-- For [the density lower bound `l` and the density upper bound `u` and the dose-derivative budget `CX` and the first outcome-derivative budget `CY₁` and the second outcome-derivative budget `CY₂`](hyp:l,u,CX,CY₁,CY₂), [the raw training density `p`](hyp:p), define [the smooth physical density domain requiring C1 dose sections, C2 outcome sections, density bounds l/2 ≤ p ≤ 2u, and within-derivative bounds 2CX, 2CY₁, and 2CY₂ at every covariate and physical point](goal).

Smooth sections used for classical path calculus, with no assertion that
every law in EqdWeakDomain has this regularity. -/
def EqdSmoothDomain (l u CX CY₁ CY₂ : ℝ) (p : (X × ℝ) × ℝ → ℝ) : Prop :=
  ∀ x, (∀ y ∈ Set.Icc (0 : ℝ) 1,
    ContDiffOn ℝ 1 (fun t => p ((x, t), y)) (Set.Icc 0 1)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffOn ℝ 2 (fun y => p ((x, t), y)) (Set.Icc 0 1)) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      l / 2 ≤ p ((x, t), y) ∧ p ((x, t), y) ≤ 2 * u ∧
      |derivWithin (fun v => p ((x, v), y)) (Set.Icc 0 1) t| ≤ 2 * CX ∧
      |derivWithin (fun v => p ((x, t), v)) (Set.Icc 0 1) y| ≤ 2 * CY₁ ∧
      |derivWithin (fun v => derivWithin (fun w => p ((x, t), w)) (Set.Icc 0 1) v)
        (Set.Icc 0 1) y| ≤ 2 * CY₂

/-- For [the function `p` with type `(X × ℝ) × ℝ → ℝ`](hyp:p), [Require every outcome section of the raw density to be continuous on the closed unit interval](goal).

Continuous outcome sections are a natural version domain for evaluating
density at the conditional quantile. -/
def EqdContinuousSections (p : (X × ℝ) × ℝ → ℝ) : Prop :=
  ∀ z, ContinuousOn (fun y => p (z, y)) (Set.Icc 0 1)

/-- Assume [the function `p` of type `(X × ℝ) × ℝ → ℝ`](hyp:p); [the evaluation point `z`](hyp:z). Then [The EQD marginal is the outcome integral of the raw density from zero to one](goal). -/
noncomputable def eqdMarginal (p : (X × ℝ) × ℝ → ℝ) (z : X × ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, p (z, y)
/-- For [the function `p` with input and output type `(X × ℝ) × ℝ → ℝ`](hyp:p); [the real parameter `q`](hyp:q); [the parameter `z` in `X × ℝ`](hyp:z), [The CDF is extended by 0 and 1 off the support before its lower inverse](goal). -/
noncomputable def eqdQuantileRaw (p : (X × ℝ) × ℝ → ℝ) (q : ℝ) (z : X × ℝ) : ℝ :=
  StatLean.HypothesisTesting.quantile
    (fun y => if y < 0 then 0 else if 1 < y then 1 else
      (∫ v in (0 : ℝ)..y, p (z, v)) / eqdMarginal p z) q
/-- For [the raw training density `p`](hyp:p), [the covariate-and-dose weight function `w`](hyp:w), [the covariate-and-dose evaluation point `z`](hyp:z), define [the within-unit-interval dose derivative of the weight times the outcome-integrated marginal density at z](goal). -/
noncomputable def eqdNumerator (p : (X × ℝ) × ℝ → ℝ) (w : X × ℝ → ℝ) (z : X × ℝ) : ℝ :=
  derivWithin (fun t => w (z.1, t) * eqdMarginal p (z.1, t)) (Set.Icc 0 1) z.2
/-- For [the function `p` with type `(X × ℝ) × ℝ → ℝ`](hyp:p), and [the quantile level `q`](hyp:q), and [the function `w` with type `X × ℝ → ℝ`](hyp:w), and [the object of type `X × ℝ` `z`](hyp:z), [Divide the EQD numerator by the joint density evaluated at the raw conditional quantile](goal). -/
noncomputable def eqdAlphaRaw (p : (X × ℝ) × ℝ → ℝ) (q : ℝ) (w : X × ℝ → ℝ) (z : X × ℝ) : ℝ :=
  eqdNumerator p w z / p (z, eqdQuantileRaw p q z)

/-- For [the function `p` with type `(X × ℝ) × ℝ → ℝ`](hyp:p), and [the quantile level `q`](hyp:q), and [the function `w` with type `X × ℝ → ℝ`](hyp:w), and [the object of type `X × ℝ` `z`](hyp:z), [Divide the selected weak treatment derivative of the weighted outcome marginal by the joint density evaluated at the actual raw conditional quantile](goal).

The full weak class uses the weak derivative of the actual weighted
marginal. Classical raw derivatives remain the smooth path-calculus objects;
their a.e. agreement with this statistical nuisance is proved separately. -/
noncomputable def eqdWeakAlphaRaw (p : (X × ℝ) × ℝ → ℝ) (q : ℝ)
    (w : X × ℝ → ℝ) (z : X × ℝ) : ℝ :=
  weakIntervalDerivative (fun t => w (z.1, t) * eqdMarginal p (z.1, t)) z.2 /
    p (z, eqdQuantileRaw p q z)

-- @node: def:eqd-target
/-- For [the covariate reference measure `μX`](hyp:μX), [the training law `P`](hyp:P), [the conditional quantile level `q`](hyp:q), [the covariate-and-dose weight function `w`](hyp:w), define [the candidate-law integral of w times the weak dose derivative of its conditional quantile, using the selected density version with continuous outcome sections](goal).

The target uses the conditional lower quantile and its weak x1 derivative,
integrated under each candidate covariate law. -/
-- @realizes \chi_{\eqd}(actual candidate-law weighted weak quantile derivative)
noncomputable def Definitions.EqdTarget (μX : Measure X)
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (q : ℝ) (w : X × ℝ → ℝ) : ℝ :=
  let p := applicationDensity ((μX.prod intervalReference).prod intervalReference)
    EqdContinuousSections P
  ∫ o, w o.1 * weakIntervalDerivative (fun t => eqdQuantileRaw p q (o.1.1, t)) o.1.2
    ∂(P : Measure ((X × ℝ) × ℝ))

namespace Assumptions
-- @node: ass:eqd-weight-smooth-bounded
-- @realizes C_{W,1}(positive bound on the known weight first derivative)
-- @realizes w(one known weight in the distinguished coordinate)
-- @realizes W(numerical nonnegative weight bound)
/-- Assume [the function `w` of type `X × ℝ → ℝ`](hyp:w); [the real parameters `W CW`](hyp:W,CW). Then [The weight condition requires C1 treatment sections, nonnegative `W`, positive `CW`, and pointwise bounds `|w| ≤ W` and `|∂t w| ≤ CW` on the closed unit interval](goal). -/
def EqdWeightSmoothBounded (w : X × ℝ → ℝ) (W CW : ℝ) : Prop :=
  0 ≤ W ∧ 0 < CW ∧ ∀ x, ContDiffOn ℝ 1 (fun t => w (x, t)) (Set.Icc 0 1) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, |w (x, t)| ≤ W ∧
      |derivWithin (fun s => w (x, s)) (Set.Icc 0 1) t| ≤ CW
-- @node: ass:bk-fix-4982a27a
/-- For [the function `w` with input and output type `X × ℝ → ℝ`](hyp:w), [The weight restricted to covariates times the closed unit interval is jointly measurable](goal). -/
def EqdWeightJointMeasurable (w : X × ℝ → ℝ) : Prop :=
  Measurable (fun z : X × Set.Icc (0 : ℝ) 1 => w (z.1, z.2))

-- @node: ass:eqd-weight-boundary
/-- For [the function `w` with type `X × ℝ → ℝ`](hyp:w), [Require the weight to vanish at both endpoints of the dose interval for every covariate](goal). -/
def EqdWeightBoundary (w : X × ℝ → ℝ) : Prop := ∀ x, w (x, 0) = 0 ∧ w (x, 1) = 0
-- @node: ass:eqd-density-differentiability
/-- For [the function `p` with input and output type `(X × ℝ) × ℝ → ℝ`](hyp:p), [Every physical treatment section has first and second within-derivatives, and every physical outcome section has its first within-derivative](goal). -/
def EqdDensityDifferentiability (p : (X × ℝ) × ℝ → ℝ) : Prop :=
  (∀ x y, y ∈ Set.Icc (0 : ℝ) 1 → ∀ t ∈ Set.Icc (0 : ℝ) 1,
    DifferentiableWithinAt ℝ (fun v => p ((x, v), y)) (Set.Icc 0 1) t ∧
    DifferentiableWithinAt ℝ
      (fun v => derivWithin (fun s => p ((x, s), y)) (Set.Icc 0 1) v)
      (Set.Icc 0 1) t) ∧
  ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ y ∈ Set.Icc (0 : ℝ) 1,
    DifferentiableWithinAt ℝ (fun v => p ((x, t), v)) (Set.Icc 0 1) y
-- @node: ass:eqd-density-bounds
/-- For [the covariate reference measure `μX`](hyp:μX), [the raw training density `p`](hyp:p), [the density lower bound `l` and the density upper bound `u`](hyp:l,u), define [strict positivity of l and u and the density bounds l ≤ p ≤ u almost everywhere under the physical product reference](goal). -/
def EqdDensityBounds (μX : Measure X) (p : (X × ℝ) × ℝ → ℝ) (l u : ℝ) : Prop :=
  0 < l ∧ 0 < u ∧ ∀ᵐ o ∂(μX.prod intervalReference).prod intervalReference, l ≤ p o ∧ p o ≤ u -- @realizes l_{\hat P}(positive actual anchor joint-density floor); @realizes u_{\hat P}(positive finite actual anchor joint-density ceiling)
-- @node: ass:eqd-density-derivative-budgets
-- @realizes C_{X,1}(fixed positive first x1 density derivative budget)
-- @realizes C_{Y,1}(fixed positive first y density derivative budget)
-- @realizes C_{Y,2}(fixed positive second y density derivative budget)
/-- For [the reference measure `μX`](hyp:μX), and [the function `p` with type `(X × ℝ) × ℝ → ℝ`](hyp:p), and [the scalar inputs `CX, CY₁, CY₂`](hyp:CX,CY₁,CY₂), [Require all three derivative budgets to be positive and to bound, almost everywhere, the treatment derivative and the first and second outcome within-derivatives of the density](goal). -/
def EqdDensityDerivativeBudgets (μX : Measure X) (p : (X × ℝ) × ℝ → ℝ) (CX CY₁ CY₂ : ℝ) : Prop :=
  0 < CX ∧ 0 < CY₁ ∧ 0 < CY₂ ∧
  ∀ᵐ o ∂(μX.prod intervalReference).prod intervalReference,
    |derivWithin (fun t => p ((o.1.1, t), o.2)) (Set.Icc 0 1) o.1.2| ≤ CX ∧
    |derivWithin (fun y => p (o.1, y)) (Set.Icc 0 1) o.2| ≤ CY₁ ∧
    |derivWithin (fun y => derivWithin (fun v => p (o.1, v)) (Set.Icc 0 1) y)
      (Set.Icc 0 1) o.2| ≤ CY₂
-- @node: ass:eqd-density-mixed-derivatives
/-- Assume [the function `p` of type `(X × ℝ) × ℝ → ℝ`](hyp:p). Then [The mixed-derivative condition requires the genuine within derivatives, continuity on the physical rectangle, and uniform bounds for treatment orders zero and one and outcome orders zero through three](goal). -/
def EqdDensityMixedDerivatives (p : (X × ℝ) × ℝ → ℝ) : Prop :=
  ∀ a : Fin 2, ∀ b : Fin 4, ∃ C : ℝ, ∀ x,
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      (b.val < 3 → HasDerivWithinAt
        (fun v => iteratedDerivWithin b.val (fun z => p ((x, t), z)) (Set.Icc 0 1) v)
        (iteratedDerivWithin (b.val + 1) (fun z => p ((x, t), z)) (Set.Icc 0 1) y)
        (Set.Icc 0 1) y) ∧
      (a.val = 0 → HasDerivWithinAt
        (fun v => iteratedDerivWithin b.val (fun z => p ((x, v), z)) (Set.Icc 0 1) y)
        (derivWithin (fun v => iteratedDerivWithin b.val
          (fun z => p ((x, v), z)) (Set.Icc 0 1) y) (Set.Icc 0 1) t)
        (Set.Icc 0 1) t)) ∧
    ContinuousOn (fun ty : ℝ × ℝ =>
      iteratedDerivWithin a.val (fun t => iteratedDerivWithin b.val
        (fun y => p ((x, t), y)) (Set.Icc 0 1) ty.2) (Set.Icc 0 1) ty.1)
      ((Set.Icc 0 1) ×ˢ (Set.Icc 0 1)) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin a.val (fun s => iteratedDerivWithin b.val
        (fun v => p ((x, s), v)) (Set.Icc 0 1) y) (Set.Icc 0 1) t| ≤ C
-- @node: ass:pin-fix-f1e7e235
/-- Assume [the function `p` of type `(X × ℝ) × ℝ → ℝ`](hyp:p). Then [Continuity in (x1,y) on each fixed outer section; no topology on X](goal). -/
def EqdMixedSectionContinuity (p : (X × ℝ) × ℝ → ℝ) : Prop :=
  ∀ x, ∀ a : Fin 2, ∀ b : Fin 4,
    ContinuousOn (fun ty : ℝ × ℝ =>
      iteratedDerivWithin a.val (fun t => iteratedDerivWithin b.val
        (fun y => p ((x, t), y)) (Set.Icc 0 1) ty.2) (Set.Icc 0 1) ty.1)
      ((Set.Icc 0 1) ×ˢ (Set.Icc 0 1))

/-- For [the covariate dimension `K`](hyp:K), define [the covariate dimension being at least two](goal). -/
-- @node: ass:eqd-dimension-slicing
def EqdDimensionSlicing (K : ℕ) : Prop := 2 ≤ K
/-- For [the reference measure `μX`](hyp:μX), and [the function `p` with type `(X × ℝ) × ℝ → ℝ`](hyp:p), and [the quantile level `q`](hyp:q), and [the function `w` with type `X × ℝ → ℝ`](hyp:w), [Require the raw EQD auxiliary to be nonzero on a set of positive covariate-dose reference measure](goal). -/
def EqdAlphaNonzero (μX : Measure X) (p : (X × ℝ) × ℝ → ℝ) (q : ℝ) (w : X × ℝ → ℝ) : Prop :=
  0 < (μX.prod intervalReference) {z | eqdAlphaRaw p q w z ≠ 0}
-- @node: ass:eqd-curvature-mass
/-- Assume [the reference measure `μX`](hyp:μX); [the function `p` of type `(X × ℝ) × ℝ → ℝ`](hyp:p); [the real parameter `q`](hyp:q); [the function `w` of type `X × ℝ → ℝ`](hyp:w). Then [The curvature-mass condition requires a positive-reference-measure set where the raw auxiliary times the density outcome derivative at its quantile divided by the marginal is nonzero](goal). -/
def EqdCurvatureMass (μX : Measure X) (p : (X × ℝ) × ℝ → ℝ) (q : ℝ) (w : X × ℝ → ℝ) : Prop :=
  0 < (μX.prod intervalReference) {z | eqdAlphaRaw p q w z *
    (derivWithin (fun y => p (z, y)) (Set.Icc 0 1) (eqdQuantileRaw p q z) / eqdMarginal p z) ≠ 0}
/-- For [the covariate reference measure `μX`](hyp:μX), define [the covariate reference being a probability measure and admitting a nondegenerate function family of order ten](goal). -/
def EqdSlicingNondegeneracy (μX : Measure X) : Prop :=
  IsProbabilityMeasure μX ∧ Nonempty (Definitions.Nondegenerate μX 10)

/-- For [the measure `μX` on `X`](hyp:μX); [the function `p, dx, dy, dyy` with input and output type `(X × ℝ) × ℝ → ℝ`](hyp:p,dx,dy,dyy); [the real parameter `l, u, CX, CY₁, CY₂, Δ`](hyp:l,u,CX,CY₁,CY₂,Δ), [The density and three supplied derivatives satisfy the genuine weak derivative identities; Δ equals the essential infimum of the two density slacks and three derivative-budget slacks and is strictly positive](goal). -/
-- @node: ass:eqd-feasibility-slack
def EqdFeasibilitySlack (μX : Measure X) (p dx dy dyy : (X × ℝ) × ℝ → ℝ)
    -- @realizes l_{\hat P}(positive anchor joint-density lower bound)
    -- @realizes u_{\hat P}(finite anchor joint-density upper bound)
    (l u CX CY₁ CY₂ Δ : ℝ) : Prop :=
  EqdWeakDerivatives μX p dx dy dyy ∧
  -- @realizes \Delta_P(actual essential infimum of the five slacks)
  (Δ : EReal) = essInf (fun o => (min (p o - l / 2) (min (2 * u - p o)
    (min (2 * CX-|dx o|) (min (2 * CY₁-|dy o|) (2 * CY₂-|dyy o|)))) : EReal))
      ((μX.prod intervalReference).prod intervalReference) ∧ 0 < Δ
-- @node: ass:eqd-direction-density
/-- For [the reference measure `μX`](hyp:μX), and [the signed measure `H`](hyp:H), and [the function `h, dx, dy, dyy` with type `(X × ℝ) × ℝ → ℝ`](hyp:h,dx,dy,dyy), and [the scalar `LH`](hyp:LH), [Require a measurable integrable zero-mass density representing the signed direction, finite essential supremum, the specified three weak derivatives, and a nonnegative derivative budget whose extended-real value is the maximum of their three essential norms](goal). -/
def EqdDirectionDensity (μX : Measure X) (H : SignedMeasure ((X × ℝ) × ℝ))
    -- @realizes h(specified signed direction density)
    -- @realizes L_H(maximum of the three genuine weak-derivative essential norms)
    (h dx dy dyy : (X × ℝ) × ℝ → ℝ) (LH : ℝ) : Prop :=
  Measurable h ∧ Integrable h ((μX.prod intervalReference).prod intervalReference) ∧
  ((μX.prod intervalReference).prod intervalReference).withDensityᵥ h = H ∧
  (∫ o, h o ∂(μX.prod intervalReference).prod intervalReference) = 0 ∧
  eLpNorm h ⊤ ((μX.prod intervalReference).prod intervalReference) < ⊤ ∧
  EqdWeakDerivatives μX h dx dy dyy ∧
  ENNReal.ofReal LH = max (eLpNorm dx ⊤ ((μX.prod intervalReference).prod intervalReference))
    (max (eLpNorm dy ⊤ ((μX.prod intervalReference).prod intervalReference))
      (eLpNorm dyy ⊤ ((μX.prod intervalReference).prod intervalReference))) ∧ 0 ≤ LH
/-- For [a treatment-outcome slice](hyp:h) and [lower and upper density parameters](hyp:l,u), [the density box requires h to lie between l/2 and 2u almost everywhere under the product of the two unit-interval reference measures](goal). It imposes an almost-everywhere box, not a pointwise bound on every raw version. -/
def Pin87 (h : ℝ × ℝ → ℝ) (l u : ℝ) : Prop :=
  ∀ᵐ z ∂intervalReference.prod intervalReference, l / 2 ≤ h z ∧ h z ≤ 2 * u

end Assumptions

end Papers.GeneralFunctional
