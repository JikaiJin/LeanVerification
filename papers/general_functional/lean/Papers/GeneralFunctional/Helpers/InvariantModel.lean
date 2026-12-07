module

public import Papers.GeneralFunctional.Helpers.ExampleTargets
public import Papers.GeneralFunctional.Helpers.MainDirections
public import Papers.GeneralFunctional.Helpers.PartitionModel
public import Papers.GeneralFunctional.InvariantMomentComponents

/-!
# Ratio invariance and conditional-density interior
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional


-- @env: S3
variable {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- Given an [outcome reference measure](hyp:μW), a [raw density input](hyp:p), an [integrand](hyp:F), and a [covariate](hyp:z), [the normalized raw moment](goal) is the reference integral of F times p divided by the marginal integral of p. The real integral and division are total; density and integrability conditions are needed to interpret it as a conditional expectation. -/
noncomputable def conditionalRawMoment {Z : Type*} (μW : Measure W)
    (p F : Z × W → ℝ) (z : Z) : ℝ :=
  (∫ w, F (z, w) * p (z, w) ∂μW) / marginalDensity μW p z

namespace Assumptions
/-- Fix [first-coordinate](hyp:μ₁), [second-coordinate](hyp:μ₂), and [outcome](hyp:μW) references, a [slice class](hyp:M), [training](hyp:p) and [target](hyp:q) density selectors, a [law-pair model](hyp:model), and an [auxiliary nuisance](hyp:α). For two [fixed numerator](hyp:F₀) and [denominator](hyp:F₁) integrands, [the ratio-representation premise](goal) requires the model to be exactly the feasible no-shift class and both integrands to be measurable and square-integrable under the product reference, with one common finite bound for their absolute values. It requires a positive denominator margin and an auxiliary bound common to all model pairs and every certified density presentation. The ratio identity and bounds hold almost everywhere under each training covariate marginal, using the same F₀ and F₁ across laws. -/
def InvariantRatioRepresentation
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (α : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    -- @realizes F_0(fixed numerator moment function)
    -- @realizes F_1(fixed denominator moment function)
    (F₀ F₁ : (Z₁ × Z₂) × W → ℝ) : Prop :=
  model = feasibleModel μ₁ μ₂ μW M p q (fun P Q => Q = trainingMarginal P) ∧
  -- @realizes F_0(same bounded measurable numerator across laws)
  -- @realizes F_1(same bounded measurable denominator across laws)
  Measurable F₀ ∧ Measurable F₁ ∧
  MemLp F₀ 2 ((μ₁.prod μ₂).prod μW) ∧ MemLp F₁ 2 ((μ₁.prod μ₂).prod μW) ∧
  (∃ C : ℝ, ∀ o, |F₀ o| ≤ C ∧ |F₁ o| ≤ C) ∧
  ∃ A δ : ℝ, 0 < δ ∧ ∀ PQ ∈ model,
    ∀ p' : (Z₁ × Z₂) × W → ℝ,
    RepresentsDensity ((μ₁.prod μ₂).prod μW) PQ.1 p' →
    ∀ᵐ z ∂(trainingMarginal PQ.1 : Measure (Z₁ × Z₂)),
      δ ≤ |conditionalRawMoment μW p' F₁ z| ∧ |α PQ.1 PQ.2 z| ≤ A ∧
      α PQ.1 PQ.2 z = conditionalRawMoment μW p' F₀ z / conditionalRawMoment μW p' F₁ z

/-- For an [outcome reference](hyp:μW) and a [raw anchor density](hyp:p), [the anchor-marginal premise](goal) requires the outcome reference to be a probability measure and the absolute marginal-density expression to have one finite bound at every covariate. The density-representation property is separate. -/
def InvariantAnchorMarginal {Z : Type*} (μW : Measure W) (p : Z × W → ℝ) : Prop :=
  IsProbabilityMeasure μW ∧ ∃ C : ℝ, ∀ z, |marginalDensity μW p z| ≤ C

/-- For an [outcome reference](hyp:μW), [numerator](hyp:F₀) and [denominator](hyp:F₁) functions, and a [margin](hyp:c), [the nonaffinity premise](goal) requires c to be positive and, at every covariate, strictly below the infimum of the integrated squared residual over both real affine coefficients. The infimum and integrals use their real total definitions; this predicate alone does not add integrability hypotheses. -/
def InvariantNonAffineRatio {Z : Type*} (μW : Measure W) (F₀ F₁ : Z × W → ℝ) (c : ℝ) : Prop :=
  0 < c ∧ ∀ z, c < sInf {v : ℝ | ∃ a b : ℝ,
    v = ∫ w, (F₀ (z, w) - a * F₁ (z, w) - b) ^ 2 ∂μW}

/-- For a [covariate reference](hyp:μZ), an [outcome reference](hyp:μW), a [law-pair model](hyp:model), an [anchor training law](hyp:Phat), an [anchor raw density](hyp:phat), and a [time radius](hyp:ct), [interior nondegeneracy](goal) requires a nondegeneracy witness of index three for μW and positive ct. Every jointly measurable conditional direction with zero reference integral at each covariate and absolute bound one must yield a represented probability law at every time in the full closed interval. The represented density is phat plus time times its marginal times the direction, and the covariate marginal must equal the anchor marginal exactly. -/
def InvariantInteriorNondegeneracy
    (μZ : Measure (Z₁ × Z₂)) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (phat : (Z₁ × Z₂) × W → ℝ)
    (ct : ℝ) : Prop :=
  Nonempty (Definitions.Nondegenerate μW 3) ∧ 0 < ct ∧
  ∀ h : (Z₁ × Z₂) × W → ℝ, Measurable h →
    (∀ z, (∫ w, h (z, w) ∂μW) = 0) → (∀ o, |h o| ≤ 1) →
    ∀ t : ℝ, |t| ≤ ct → ∃ P : ProbabilityMeasure ((Z₁ × Z₂) × W),
      (P, trainingMarginal P) ∈ model ∧ trainingMarginal P = trainingMarginal Phat ∧
      RepresentsDensity (μZ.prod μW) P (fun o => phat o + t * marginalDensity μW phat o.1 * h o)

/-- Fix a [covariate reference](hyp:μZ), an [outcome reference](hyp:μW), a [law-pair model](hyp:model), an [anchor law](hyp:Phat), an [anchor raw density](hyp:phat), and a [time radius](hyp:ct). [The conditional-direction interior clause](goal) requires positive ct and the represented marginal-preserving model law for every measurable, conditionally centered direction bounded by one and every time of absolute value at most ct. This clause contains no separate index-three nondegeneracy witness. -/
def Pin24 (μZ : Measure (Z₁ × Z₂)) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (phat : (Z₁ × Z₂) × W → ℝ) (ct : ℝ) : Prop :=
  0 < ct ∧ ∀ h : (Z₁ × Z₂) × W → ℝ, Measurable h →
    (∀ z, (∫ w, h (z, w) ∂μW) = 0) → (∀ o, |h o| ≤ 1) →
    ∀ t : ℝ, |t| ≤ ct → ∃ P : ProbabilityMeasure ((Z₁ × Z₂) × W),
      (P, trainingMarginal P) ∈ model ∧ trainingMarginal P = trainingMarginal Phat ∧
      RepresentsDensity (μZ.prod μW) P (fun o => phat o + t * marginalDensity μW phat o.1 * h o)
end Assumptions

end Papers.GeneralFunctional
