module

public import Papers.GeneralFunctional.Helpers.Regularity
public import Papers.GeneralFunctional.Helpers.Slices

/-!
# Regularity on presented affine paths

The derivatives here act on the selected raw-section versions. Their domains
contain actual laws realizing the signed affine paths, finite direction norms,
and the specified density neighborhood. No derivative formula or rate is a
premise. Source: `structure-agnostic-general.tex`, Assumption regularity.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Papers.GeneralFunctional

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- For [the covariate carrier `Z` and the outcome carrier `W`](hyp:Z,W), define [the product of a real training-density function on Z × W and a real target-density function on Z](goal). -/
abbrev RawDirection (Z W : Type*) := (Z × W → ℝ) × (Z → ℝ)

/-- For [training and target reference measures](hyp:μ,μZ) and [a pair of raw direction densities](hyp:d), [the direction-measure construction](goal) forms their vector-density signed measures under the respective references. Measurability, integrability and finite norm are certified separately. -/
noncomputable def directionMeasures {Z : Type*} [MeasurableSpace Z]
    (μ : Measure (Z × W)) (μZ : Measure Z) (d : RawDirection Z W) :=
  (μ.withDensityᵥ d.1, μZ.withDensityᵥ d.2)

/-- For [training and target references](hyp:μ,μZ), [the two direction-size functions](hyp:normG,normK), and [raw direction densities](hyp:d), [finite raw-direction membership](goal) requires both densities to be measurable and integrable, and the sum of their signed-measure sizes to be finite. It is a domain certificate for the signed paths. -/
def FiniteRawDirection {Z : Type*} [MeasurableSpace Z]
    (μ : Measure (Z × W)) (μZ : Measure Z)
    (normG : SignedMeasure (Z × W) → ℝ≥0∞)
    (normK : SignedMeasure Z → ℝ≥0∞) (d : RawDirection Z W) : Prop :=
  Measurable d.1 ∧ Integrable d.1 μ ∧ Measurable d.2 ∧ Integrable d.2 μZ ∧
    normG (μ.withDensityᵥ d.1) + normK (μZ.withDensityᵥ d.2) < ⊤

/-- For [an allowed domain](hyp:S) and [a function between real modules](hyp:f), [linearity on the domain](goal) asserts addition and scalar-multiplication identities whenever the arguments and the resulting argument remain in S. Closure of S under those operations is not part of this predicate. -/
def LinearOnDomain {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (S : Set E) (f : E → F) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S → f (x + y) = f x + f y) ∧
    (∀ a : ℝ, ∀ x ∈ S, a • x ∈ S → f (a • x) = a • f x)

/-- For [the reference measures](hyp:μ₁,μ₂,μW), [raw slice class and model](hyp:M,model), [base laws and raw densities](hyp:P,Q,p,q), [two raw directions](hyp:d₀,d₁), and [parameter caps](hyp:r₀,r₁), [a presented rectangle](goal) supplies probability-law pairs at every allowed pair of signed parameters. They realize the exact signed affine sums and admit the literal two-direction raw density presentations in the model. Positivity of the caps is a separate assumption. -/
def PresentedRectangle
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W) (r₀ r₁ : ℝ) : Prop :=
  ∀ s t : ℝ, |s| ≤ r₀ → |t| ≤ r₁ →
    ∃ R : ProbabilityMeasure ((Z₁ × Z₂) × W),
    ∃ S : ProbabilityMeasure (Z₁ × Z₂),
      (R : Measure ((Z₁ × Z₂) × W)).toSignedMeasure =
        (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure +
          s • ((μ₁.prod μ₂).prod μW).withDensityᵥ d₀.1 +
          t • ((μ₁.prod μ₂).prod μW).withDensityᵥ d₁.1 ∧
      (S : Measure (Z₁ × Z₂)).toSignedMeasure =
        (Q : Measure (Z₁ × Z₂)).toSignedMeasure +
          s • (μ₁.prod μ₂).withDensityᵥ d₀.2 +
          t • (μ₁.prod μ₂).withDensityᵥ d₁.2 ∧
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model R S
        (Definitions.twoParameterDensity p d₀.1 d₁.1 s t)
        (Definitions.twoParameterDensity q d₀.2 d₁.2 s t)

/-- For [a raw nuisance map](hyp:η), [base training and target densities](hyp:p,q), [a raw direction](hyp:d), and [a covariate point](hyp:z), [the pointwise first derivative construction](goal) applies the scalar derivative at zero to that same value function along the literal affine density path. Derivative existence is asserted separately. -/
-- @realizes \eta_{(P,Q)}'(actual scalar derivative at zero along the raw joint path)
noncomputable def rawFirst {Z : Type*}
    (η : (Z × W → ℝ) → (Z → ℝ) → Z → ℝ)
    (p : Z × W → ℝ) (q : Z → ℝ) (d : RawDirection Z W) (z : Z) : ℝ :=
  deriv (fun t => η (Definitions.affineDensity p d.1 t)
    (Definitions.affineDensity q d.2 t) z) 0

/-- For [a raw nuisance map](hyp:η), [base raw densities](hyp:p,q), [outer and inner directions](hyp:d₀,d₁), and [a covariate point](hyp:z), [the pointwise mixed derivative construction](goal) differentiates rawFirst along the outer direction at zero, with the inner direction held fixed. It uses the same literal presentation at the bumped base and asserts no interchange of derivative order. -/
noncomputable def rawSecond {Z : Type*}
    (η : (Z × W → ℝ) → (Z → ℝ) → Z → ℝ)
    (p : Z × W → ℝ) (q : Z → ℝ) (d₀ d₁ : RawDirection Z W) (z : Z) : ℝ :=
  deriv (fun s => rawFirst η (Definitions.affineDensity p d₀.1 s)
    (Definitions.affineDensity q d₀.2 s) d₁ z) 0

namespace Assumptions

-- @node: ass:regularity-neighborhood
/-- For [the density radius, common path radius and four derivative-control constants](hyp:r,ct,L₁,L₂,Lχ₂,Lχ₃), [the regularity-neighborhood condition](goal) requires all six real numbers to be strictly positive. Their finiteness is already part of their real-valued types. -/
-- @realizes c_t(common local path radius)
-- @realizes L_1(first derivative bound)
-- @realizes L_2(second derivative and Taylor bound)
-- @realizes L_{\chi,2}(target Hessian bound)
-- @realizes L_{\chi,3}(target Hessian-change bound)
def RegularityNeighborhood (r ct L₁ L₂ Lχ₂ Lχ₃ : ℝ) : Prop :=
  -- @realizes c_t(strictly positive path radius)
  -- @realizes L_1(positive finite first-derivative bound)
  -- @realizes L_2(positive finite second-derivative bound)
  -- @realizes L_{\chi,2}(positive target curvature bound)
  -- @realizes L_{\chi,3}(positive target curvature-change bound)
  0 < r ∧ 0 < ct ∧ 0 < L₁ ∧ 0 < L₂ ∧ 0 < Lχ₂ ∧ 0 < Lχ₃

-- @node: ass:regularity-finite-norm-directions
/-- For [training and target references](hyp:μ,μZ), [the direction-size functions](hyp:normG,normK), and [a direction domain](hyp:domain), [the finite-domain convention](goal) identifies that domain exactly with the measurable integrable raw directions whose summed signed-measure size is finite. -/
def RegularityFiniteNormDirections
    (μ : Measure ((Z₁ × Z₂) × W)) (μZ : Measure (Z₁ × Z₂))
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (domain : Set (RawDirection (Z₁ × Z₂) W)) : Prop :=
  domain = {d | FiniteRawDirection μ μZ normG normK d}

end Assumptions

section Local

variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (r ct : ℝ)

/-- For [the reference measures](hyp:μ₁,μ₂,μW), [raw slice class and model](hyp:M,model), [anchor density functions](hyp:phat,qhat), and [the density-distance cap](hyp:r), [regular-base membership of the candidate laws and raw densities](hyp:P,Q,p,q) means [admissibility together with both essential density distances from the anchor functions bounded by the cap](goal). It concerns this particular raw density presentation. -/
def RegularBase (P : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ) : Prop :=
  Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q p q ∧
    densityDistance ((μ₁.prod μ₂).prod μW) p phat ≤ ENNReal.ofReal r ∧
    densityDistance (μ₁.prod μ₂) q qhat ≤ ENNReal.ofReal r

/-- For [the reference measures](hyp:μ₁,μ₂,μW), [raw slice class and model](hyp:M,model), [anchor density functions](hyp:phat,qhat), and [the density-distance cap](hyp:r), use [base laws and their raw densities](hyp:P,Q,p,q), [a raw direction](hyp:d), and [a parameter cap](hyp:a). Then [the regular-segment condition](goal) supplies actual probability laws for every signed time within the cap, with the exact signed-path identities and literal affine densities remaining in the same regular-base neighborhood. -/
def RegularSegment (P : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (a : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ a →
    ∃ R : ProbabilityMeasure ((Z₁ × Z₂) × W), ∃ S : ProbabilityMeasure (Z₁ × Z₂),
      (R : Measure ((Z₁ × Z₂) × W)).toSignedMeasure =
        (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure +
          t • ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1 ∧
      (S : Measure (Z₁ × Z₂)).toSignedMeasure =
        (Q : Measure (Z₁ × Z₂)).toSignedMeasure +
          t • (μ₁.prod μ₂).withDensityᵥ d.2 ∧
      RegularBase μ₁ μ₂ μW M model phat qhat r R S
        (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)

/-- For [the reference measures](hyp:μ₁,μ₂,μW), [training and target direction-size functions](hyp:normG,normK), and [a raw direction](hyp:d), [the real direction-size construction](goal) takes toReal of the sum of the two extended signed-measure sizes. Infinite extended size has the zero toReal convention; finite-direction membership is a separate requirement in the regularity interfaces. -/
noncomputable def rawDirectionNorm (d : RawDirection (Z₁ × Z₂) W) : ℝ :=
  (normG (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) +
    normK ((μ₁.prod μ₂).withDensityᵥ d.2)).toReal

/-- For [the reference measures](hyp:μ₁,μ₂,μW), [raw slice class and model](hyp:M,model), [anchor density functions](hyp:phat,qhat), and [the density-distance cap](hyp:r), with [the two direction-size functions](hyp:normG,normK), [locality of a direction at the base laws and densities](hyp:P,Q,p,q,d) means [finite raw-direction membership and existence of a positive regular segment along that direction](goal). The locality condition supplies a positive feasible segment radius. -/
def LocalDirection (P : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) : Prop :=
  FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d ∧
    ∃ a : ℝ, 0 < a ∧ RegularSegment μ₁ μ₂ μW M model phat qhat r P Q p q d a

namespace Assumptions

-- @node: ass:regularity-feasible-path-domain
/-- For [the reference measures](hyp:μ₁,μ₂,μW), [raw slice class and model](hyp:M,model), [anchor density functions](hyp:phat,qhat), and [the density-distance cap](hyp:r), with [the two direction-size functions](hyp:normG,normK) and [the common path cap](hyp:ct), consider [base laws and raw densities](hyp:P,Q,p,q), [a direction](hyp:d), [a segment cap](hyp:a), and [a time](hyp:t). Then [the feasible path-domain condition](goal) requires a local direction, a regular segment with that cap, time inside the segment, and absolute time times the real direction size at most ct. -/
def RegularityFeasiblePathDomain
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (a t : ℝ) : Prop :=
  LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d ∧
    RegularSegment μ₁ μ₂ μW M model phat qhat r P Q p q d a ∧ |t| ≤ a ∧
    |t| * rawDirectionNorm μ₁ μ₂ μW normG normK d ≤ ct

end Assumptions

end Local

end Papers.GeneralFunctional
