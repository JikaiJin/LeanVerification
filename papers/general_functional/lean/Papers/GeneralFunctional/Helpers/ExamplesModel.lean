module

public import Papers.GeneralFunctional.Helpers.ExampleTargets
public import Papers.GeneralFunctional.Helpers.PartitionModel
public import Papers.GeneralFunctional.Helpers.GeneralReadings

/-!
# Concrete example assumptions and their original regimes
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional

variable {X : Type*} [MeasurableSpace X]

namespace Assumptions

/-- For [the covariate reference measure `μX`](hyp:μX), define [the covariate reference being a probability measure and admitting a nondegenerate function family of order ten](goal). -/
def AteSlicingNondegeneracy (μX : Measure X) : Prop :=
  IsProbabilityMeasure μX ∧ Nonempty (Definitions.Nondegenerate μX 10)

-- @node: ass:att-constant
/-- For [the overlap constant `c`](hyp:c), define [the overlap constant lying strictly between zero and one half](goal). -/
def AttConstant (c : ℝ) : Prop :=
  0 < c ∧ c < 1 / 2

/-- Assume [the function `p` of type `(X × Bool) × Bool → ℝ`](hyp:p); [the real parameter `c`](hyp:c). Then [The ATT overlap condition bounds the propensity and every arm mean between `c` and `1 - c` at every covariate](goal). -/
def AttAnchorOverlap (p : (X × Bool) × Bool → ℝ) (c : ℝ) : Prop :=
  (∀ x, c ≤ binaryPropensity p x ∧ binaryPropensity p x ≤ 1 - c) ∧
  ∀ d x, c ≤ binaryArmMean p d x ∧ binaryArmMean p d x ≤ 1 - c

-- @node: ass:att-anchor-marginal-bounds
/-- For [the function `p` with input and output type `(X × Bool) × Bool → ℝ`](hyp:p); [the function `q` with input and output type `X → ℝ`](hyp:q); [the real parameter `l, u`](hyp:l,u), [The constants l and u are positive, and both the binary covariate mass of p and the target density q lie between l and u at every covariate](goal). -/
def AttAnchorMarginalBounds (p : (X × Bool) × Bool → ℝ) (q : X → ℝ) (l u : ℝ) : Prop :=
  0 < l ∧ 0 < u ∧ ∀ x, l ≤ binaryCovariateMass p x ∧ binaryCovariateMass p x ≤ u ∧ l ≤ q x ∧ q x ≤ u

/-- For [the reference measure `μX`](hyp:μX), [Require the covariate reference to be a probability measure admitting the specified nondegeneracy structure with parameter 10](goal). -/
def AttSlicingNondegeneracy (μX : Measure X) : Prop :=
  IsProbabilityMeasure μX ∧ Nonempty (Definitions.Nondegenerate μX 10)

-- @node: ass:wad-anchor-density-derivative
/-- For [the function `p` with type `(X × ℝ) × Bool → ℝ`](hyp:p), and [the dose derivative bound `Cd`](hyp:Cd), [Require a positive derivative budget and C1 dose sections whose absolute within-derivatives are bounded by that budget on the closed unit interval](goal). -/
-- @realizes C_d(fixed positive d-derivative budget)
def WadAnchorDensityDerivative (p : (X × ℝ) × Bool → ℝ) (Cd : ℝ) : Prop :=
  0 < Cd ∧ ∀ x y, ContDiffOn ℝ 1 (fun d => p ((x, d), y)) (Set.Icc 0 1) ∧
  ∀ d ∈ Set.Icc (0 : ℝ) 1, |derivWithin (fun t => p ((x, t), y)) (Set.Icc 0 1) d| ≤ Cd

-- @node: ass:wad-anchor-density-bounds
/-- For [the covariate reference measure `μX`](hyp:μX), [the raw training density `p`](hyp:p), [the density lower bound `l` and the density upper bound `u`](hyp:l,u), define [strict positivity of l and u and the bounds l ≤ p ≤ u almost everywhere under the continuous-dose binary product reference](goal). -/
def WadAnchorDensityBounds (μX : Measure X) (p : (X × ℝ) × Bool → ℝ) (l u : ℝ) : Prop :=
  0 < l ∧ 0 < u ∧ ∀ᵐ o ∂(μX.prod intervalReference).prod (Measure.count : Measure Bool), l ≤ p
    o ∧ p o ≤ u

-- @node: ass:wad-slicing-nondegeneracy
/-- For [the measure `μX` on `X`](hyp:μX), [The covariate measure admits an order-ten nondegenerate family](goal). -/
def WadSlicingNondegeneracy (μX : Measure X) : Prop :=
  Nonempty (Definitions.Nondegenerate μX 10)

-- @node: ass:ape-anchor-bounded
/-- Assume [the reference measure `μX`](hyp:μX); [the function `p` of type `(X × ℝ) × Bool → ℝ`](hyp:p); [the real parameters `l u`](hyp:l,u). Then [The APE anchor-density condition requires a positive lower bound `l ≤ u` and almost-everywhere bounds `l ≤ p ≤ u` under the continuous reference](goal). -/
def ApeAnchorBounded (μX : Measure X) (p : (X × ℝ) × Bool → ℝ) (l u : ℝ) : Prop :=
  0 < l ∧ l ≤ u ∧ ∀ᵐ o ∂(μX.prod intervalReference).prod (Measure.count : Measure Bool), l ≤ p
    o ∧ p o ≤ u

-- @node: ass:ape-slicing-nondegeneracy
/-- For [the measure `μX` on `X`](hyp:μX), [The covariate measure admits an order-ten nondegenerate family](goal). -/
def ApeSlicingNondegeneracy (μX : Measure X) : Prop :=
  Nonempty (Definitions.Nondegenerate μX 10)

-- @node: ass:ape-policy-nonidentity
/-- For [the dose policy `τ`](hyp:τ), define [existence of a dose in the closed unit interval at which the policy differs from that dose](goal). -/
def ApePolicyNonidentity (τ : ℝ → ℝ) : Prop :=
  ∃ d ∈ Set.Icc (0 : ℝ) 1, τ d ≠ d

-- @node: ass:ape-alpha-nonzero
/-- For [the probability law `P` on `((X × ℝ) × Bool)`](hyp:P); [the function `p` with input and output type `(X × ℝ) × Bool → ℝ`](hyp:p); [the function `τ, τinv` with input and output type `ℝ → ℝ`](hyp:τ,τinv), [The actual policy auxiliary apeAlphaRaw p τ τinv has strictly positive L2 norm under the covariate marginal of P](goal). -/
def ApeAlphaNonzero (P : ProbabilityMeasure ((X × ℝ) × Bool)) (p : (X × ℝ) × Bool → ℝ)
  (τ τinv : ℝ → ℝ) : Prop :=
  0 < eLpNorm (apeAlphaRaw p τ τinv) 2 (trainingMarginal P : Measure (X × ℝ))

-- @node: ass:ape-policy-regularity
/-- For [the function `τ` with type `ℝ → ℝ`](hyp:τ), and [the scalar inputs `lower, upper`](hyp:lower,upper), [Require a C1 bijection of the closed unit interval onto itself, with positive lower derivative bound, ordered derivative bounds, and absolute within-derivative between those bounds throughout the interval](goal). -/
-- @realizes \underline\tau(fixed positive policy derivative lower bound)
-- @realizes \overline\tau(fixed finite policy derivative upper bound)
def ApePolicyRegularity (τ : ℝ → ℝ) (lower upper : ℝ) : Prop :=
  ContDiffOn ℝ 1 τ (Set.Icc 0 1) ∧ Set.BijOn τ (Set.Icc 0 1) (Set.Icc 0 1) ∧ -- @realizes \tau(the original C1 interval bijection and its interval-valued range)
  -- @realizes \underline\tau(positive lower bound for the absolute policy derivative)
  -- @realizes \overline\tau(uniform absolute derivative upper bound)
  0 < lower ∧ lower ≤ upper ∧ ∀ d ∈ Set.Icc (0 : ℝ) 1,
  lower ≤ |derivWithin τ (Set.Icc 0 1) d| ∧ |derivWithin τ (Set.Icc 0 1) d| ≤ upper

-- @node: ass:ds-known-densities-bounded
/-- Assume [the functions `f₁ f₂` of type `X → ℝ`](hyp:f₁,f₂); [the real parameter `CF`](hyp:CF). Then [The known-density boundedness condition requires positive `CF` bounding both absolute density values at every covariate](goal). -/
-- @realizes C_F(positive fixed bound on both known densities)
def DsKnownDensitiesBounded (f₁ f₂ : X → ℝ) (CF : ℝ) : Prop :=
  0 < CF ∧ ∀ x, |f₁ x| ≤ CF ∧ |f₂ x| ≤ CF

-- @node: ass:ds-distributions-distinct
/-- For [the probability law `F₁, F₂` on `X`](hyp:F₁,F₂), [The two probability laws F₁ and F₂ are distinct](goal). -/
def DsDistributionsDistinct (F₁ F₂ : ProbabilityMeasure X) : Prop :=
  F₁ ≠ F₂

-- @node: ass:ds-slicing-nondegeneracy
/-- For [the covariate reference measure `μX`](hyp:μX), define [existence of a nondegenerate covariate function family of order ten](goal). -/
def DsSlicingNondegeneracy (μX : Measure X) : Prop :=
  Nonempty (Definitions.Nondegenerate μX 10)

-- @node: ass:lod-anchor-density
/-- Assume [the reference measure `μX`](hyp:μX); [the probability law `P`](hyp:P); [the function `p` of type `(X × Bool) × Bool → ℝ`](hyp:p); [the real parameters `l u`](hyp:l,u). Then [The LOD anchor condition requires `p` to represent `P`, a positive `l ≤ u`, and pointwise bounds `l ≤ p ≤ u`](goal). -/
-- @realizes p_{\mathrm{lb}}(positive joint anchor lower density bound)
-- @realizes p_{\mathrm{ub}}(finite joint anchor upper density bound)
def LodAnchorDensity (μX : Measure X) (P : ProbabilityMeasure ((X × Bool) × Bool))
  (p : (X × Bool) × Bool → ℝ) (l u : ℝ) : Prop :=
  RepresentsDensity ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure
    Bool)) P p ∧
  0 < l ∧ l ≤ u ∧ ∀ o, l ≤ p o ∧ p o ≤ u

/-- For [the probability law `P` on `((X × Bool) × Bool)`](hyp:P); [the function `p` with input and output type `(X × Bool) × Bool → ℝ`](hyp:p); [the real parameter `η`](hyp:η), [The margin η lies strictly between zero and one half, and propensity and both arm means lie between η and 1-η almost everywhere under the actual covariate marginal](goal). -/
-- @realizes \eta(strictly positive overlap margin less than one half)
def LodOverlap (P : ProbabilityMeasure ((X × Bool) × Bool)) (p : (X × Bool) × Bool → ℝ) (η : ℝ)
  : Prop :=
  0 < η ∧ η < 1 / 2 ∧ ∀ᵐ x ∂(P.map (measurable_fst.comp measurable_fst).aemeasurable : Measure X),
  η ≤ binaryPropensity p x ∧ binaryPropensity p x ≤ 1 - η ∧
  ∀ d, η ≤ binaryArmMean p d x ∧ binaryArmMean p d x ≤ 1 - η

-- @node: ass:lod-nondegeneracy
/-- For [the probability law `P`](hyp:P), and [the function `p` with type `(X × Bool) × Bool → ℝ`](hyp:p), [Require the treated-arm binary mean to differ from one half on a set of positive covariate-marginal probability](goal). -/
def LodNondegeneracy (P : ProbabilityMeasure ((X × Bool) × Bool)) (p : (X × Bool) × Bool → ℝ)
  : Prop :=
  0 < (P.map (measurable_fst.comp measurable_fst).aemeasurable : Measure X)
    {x | binaryArmMean p true x ≠ 1 / 2}

-- @node: ass:lod-covariate-nondegeneracy
/-- For [the covariate dimension `K`](hyp:K), define [existence of a nondegenerate function family of order K + 1 under the K-dimensional cube reference](goal). -/
def LodCovariateNondegeneracy (K : ℕ) : Prop :=
  Nonempty (Definitions.Nondegenerate (ateCubeReference K) (K + 1))

-- @node: ass:examples-quantile-level
/-- For [the confidence level `ξ`](hyp:ξ), [Require the confidence level to lie strictly between one half and one](goal). -/
def ExamplesQuantileLevel (ξ : ℝ) : Prop :=
  1 / 2 < ξ ∧ ξ < 1

-- @node: ass:examples-radii-regime
/-- For [the real parameter `cmin`](hyp:cmin); [the function `εγ, εα` with input and output type `ℕ → NNReal`](hyp:εγ,εα), [The radii satisfy ExampleRadiusRegime: positive cmin, both sequences converging to zero, and eventual lower bounds cmin divided by the square root of the sample count](goal). -/
def ExamplesRadiiRegime (cmin : ℝ) (εγ εα : ℕ → ℝ≥0) : Prop :=
  ExampleRadiusRegime cmin εγ εα

/-- For [the observation reference measure `μ`](hyp:μ), [the raw anchor density `phat`](hyp:phat), [the class of observation laws `classOfLaws`](hyp:classOfLaws), [the density-neighborhood radius `r` and the density lower bound `l` and the density upper bound `u`](hyp:r,l,u), define [a positive neighborhood radius and positive ordered density bounds such that every law in the class has a represented density within that radius of phat and between l and u almost everywhere](goal). -/
def ExamplesLocalModel {E : Type*} [MeasurableSpace E] (μ : Measure E) (phat : E → ℝ)
  (classOfLaws : Set (ProbabilityMeasure E)) (r l u : ℝ) : Prop :=
  0 < r ∧ 0 < l ∧ l ≤ u ∧ ∀ P ∈ classOfLaws, ∃ p, RepresentsDensity μ P p ∧
  densityDistance μ p phat ≤ ENNReal.ofReal r ∧ (∀ᵐ o ∂μ, l ≤ p o ∧ p o ≤ u)

/-- Assume [the reference measure `μ`](hyp:μ); [the function `f` of type `Fin k → E → ℝ`](hyp:f); [the function `C` of type `Fin k → ℝ`](hyp:C); [the Boolean selector `pointwise`](hyp:pointwise). Then [The derivative-slack condition requires every `C i` positive and strictly larger than the corresponding pointwise absolute supremum when `pointwise` is true, or the essential supremum otherwise](goal). -/
def ExamplesDerivativeSlack {E : Type*} [MeasurableSpace E] {k : ℕ} (μ : Measure E) (f : Fin k →
  E → ℝ) (C : Fin k → ℝ) (pointwise : Bool) : Prop :=
  (∀ i, 0 < C i) ∧ ∀ i, (if pointwise then (⨆ x, ENNReal.ofReal |f i x|) else eLpNorm (f i)
    ⊤ μ) < ENNReal.ofReal (C i)

/-- For [the measure `μX` on `X`](hyp:μX); [the function `p` with input and output type `ProbabilityMeasure ((X × Bool) × Bool) → (X × Bool) × Bool → ℝ`](hyp:p); [the probability law `Phat` on `((X × Bool) × Bool)`](hyp:Phat); [the real parameter `r, c`](hyp:r,c), [For every law whose selected joint density is within radius r of the anchor density, its propensity lies between c/2 and 1-c/2 almost everywhere under μX](goal). -/
def Bk1 (μX : Measure X) (p : ProbabilityMeasure ((X × Bool) × Bool) → (X × Bool) × Bool → ℝ)
  (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (r c : ℝ) : Prop :=
  ∀ P, densityDistance ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure
    Bool)) (p P) (p Phat) ≤ ENNReal.ofReal r →
  ∀ᵐ x ∂μX, c / 2 ≤ binaryPropensity (p P) x ∧ binaryPropensity (p P) x ≤ 1 - c / 2

/-- For [the measure `μX` on `X`](hyp:μX); [the function `p` with input and output type `ProbabilityMeasure ((X × ℝ) × Bool) → (X × ℝ) × Bool → ℝ`](hyp:p); [the probability law `Phat` on `((X × ℝ) × Bool)`](hyp:Phat); [the real parameter `r, l, u`](hyp:r,l,u), [The radius equals l/2, and every law whose selected joint density is within radius r of the anchor has treatment mass between l and 2*(u+r) almost everywhere under the covariate-dose reference](goal). -/
def Bk7 (μX : Measure X) (p : ProbabilityMeasure ((X × ℝ) × Bool) → (X × ℝ) × Bool → ℝ)
  (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (r l u : ℝ) : Prop :=
  r = l / 2 ∧ ∀ P, densityDistance ((μX.prod intervalReference).prod (Measure.count : Measure
    Bool)) (p P) (p Phat) ≤ ENNReal.ofReal r →
  ∀ᵐ z ∂μX.prod intervalReference, l ≤ continuousMass (p P) z.1 z.2 ∧ continuousMass (p P)
    z.1 z.2 ≤ 2 * (u + r)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint Bk2 in ExamplesModel; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [the reference measure `μX`](hyp:μX); [the probability law `p`](hyp:p); [the probability law `Phat`](hyp:Phat); [the real parameters `r l u`](hyp:r,l,u). Then [The candidate-marginal condition fixes `r = l/2` and requires every selected density within reference essential-supremum distance `r` of the anchor to have marginal between `l` and `2 * (u + r)` almost everywhere](goal).

Compatibility name for the unchanged two-sided candidate marginal bounds. -/
def Bk2 (μX : Measure X) (p : ProbabilityMeasure ((X × ℝ) × Bool) → (X × ℝ) × Bool → ℝ)
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (r l u : ℝ) : Prop :=
  Bk7 μX p Phat r l u

-- keep: Currently unused saved-checkpoint/API compatibility endpoint Bk3 in ExamplesModel; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the positive denominator margin `l` and the known density bound `CF` and the first derivative constant `L₁` and the second derivative constant `L₂`](hyp:l,CF,L₁,L₂), define [the scalar coefficient bound l⁻¹ + 4 l⁻² + 2 CF l⁻² + 8 CF l⁻³ ≤ min L₁ L₂](goal).

Given by: `l⁻¹ + 4 * l⁻¹ ^ 2 + 2 * CF * l⁻¹ ^ 2 + 8 * CF * l⁻¹ ^ 3 ≤ min L₁ L₂`. -/
def Bk3 (l CF L₁ L₂ : ℝ) : Prop :=
  l⁻¹ + 4 * l⁻¹ ^ 2 + 2 * CF * l⁻¹ ^ 2 + 8 * CF * l⁻¹ ^ 3 ≤ min L₁ L₂

/-- For [a reference measure](hyp:μ), [law-indexed selected densities](hyp:p), [an anchor density](hyp:phat), [a feasible law class](hyp:feasible), and [radius and density parameters](hyp:r,l,u), [the radius equals l/2 and every feasible law whose selected density has essential distance at most ofReal(r) from the anchor satisfies 0<l/2 and the bounds l/2≤p(P)≤u+r almost everywhere](goal). The positivity is part of that conditional almost-everywhere conclusion. -/
-- @node: ass:bk-15
def Bk11 {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (p : ProbabilityMeasure E → E → ℝ) (phat : E → ℝ)
    (feasible : Set (ProbabilityMeasure E)) (r l u : ℝ) : Prop :=
  r = l / 2 ∧ ∀ P ∈ feasible, densityDistance μ (p P) phat ≤ ENNReal.ofReal r →
    ∀ᵐ o ∂μ, 0 < l / 2 ∧ l / 2 ≤ p P o ∧ p P o ≤ u + r

-- @node: ass:bk-12
/-- For [a dose weight](hyp:ω) and [radius, lower and upper density parameters and first-derivative coefficient](hyp:r,l,u,L₁), [the radius equals l/2 and L₁ is at least l⁻¹ plus the supremum of the absolute within-derivative of ω on the closed unit interval times 2l⁻¹+4(u+r)l⁻²](goal). This names the displayed inequality; finiteness or positivity of these expressions is not added here. -/
def Bk12 (ω : ℝ → ℝ) (r l u L₁ : ℝ) : Prop :=
  r = l / 2 ∧ l⁻¹ +
    sSup (Set.range (fun d : Set.Icc (0 : ℝ) 1 =>
      |derivWithin ω (Set.Icc 0 1) d|)) *
        (2 * l⁻¹ + 4 * (u + r) * l⁻¹ ^ 2) ≤ L₁

-- keep: Currently unused saved-checkpoint/API compatibility endpoint Bk13 in ExamplesModel; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [a reference measure](hyp:μ), [selected densities](hyp:p), [anchor density](hyp:phat), [feasible laws](hyp:feasible), and [radius and density parameters](hyp:r,l,u), [require r=l/2 and, for each feasible law within the selected-density essential-distance radius, the almost-everywhere positive lower bound l/2 and upper bound u+r on that same selected density](goal). This is the Bk11 condition for the APE neighborhood. -/
-- @node: ass:bk-13
def Bk13 {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (p : ProbabilityMeasure E → E → ℝ) (phat : E → ℝ)
    (feasible : Set (ProbabilityMeasure E)) (r l u : ℝ) : Prop :=
  Bk11 μ p phat feasible r l u

end Assumptions

end Papers.GeneralFunctional
