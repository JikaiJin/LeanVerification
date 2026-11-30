module

public import Papers.GeneralFunctional.Helpers.Regression
public import Papers.GeneralFunctional.Helpers.TargetRegularity
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Integrated representation and dominated slice calculus

The pointwise map acts on its function domain. Its integrated extension is
bounded on the actual population L2 space, and the fixed statistical weight
agrees with the negative Riesz quotient. The slice hypothesis supplies
integrable domination, leaving differentiation identities as proof goals.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Papers.GeneralFunctional.Assumptions

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- For [a training law](hyp:P) and [a domain of raw real functions](hyp:H), [the dense-domain condition](goal) requires the zero function and closure under addition and real scalar multiplication. Every member is measurable and belongs to L2 under the actual training marginal, and the resulting function classes are dense in that population L2 space. Membership refers to the raw functions in H. -/
def IsDenseFunctionDomain (P : ProbabilityMeasure (Z × W))
    (H : Set (Z → ℝ)) : Prop :=
  (0 : Z → ℝ) ∈ H ∧
    (∀ f ∈ H, ∀ g ∈ H, f + g ∈ H) ∧
    (∀ a : ℝ, ∀ f ∈ H, a • f ∈ H) ∧
    (∀ f ∈ H, Measurable f ∧ MemLp f 2 (trainingMarginal P : Measure Z)) ∧
    Dense {v : PopulationL2 P | ∃ f ∈ H,
      ∃ hf : MemLp f 2 (trainingMarginal P : Measure Z), hf.toLp f = v}

/-- For [the outcome reference](hyp:μW), [law-pair model](hyp:model), [training density selector](hyp:p), [statistical regression](hyp:γ), [auxiliary and representation maps](hyp:α,νm,νρ), [moment and observation score maps](hyp:m₁,ρ), and [a raw function domain](hyp:domain), [the linear Riesz condition](goal) specifies the objects on every model pair. The domain is dense in the actual training-marginal L2 space, contains the true regression and supports moment linearity. The score-derivative version is measurable, nonzero almost everywhere and agrees with the density-defined derivative. The auxiliary equals the negative quotient almost everywhere. The Riesz function nu-m belongs to the population L2 space. It represents a continuous L2 functional that agrees with target moment integrals on the domain. Absolute integrability is recorded separately. -/
def LinearRieszObjects
    (μW : Measure W)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (νρ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ)
    (domain : Set (Z → ℝ)) : Prop :=
  ∀ PQ ∈ model,
    IsDenseFunctionDomain PQ.1 domain ∧ γ PQ.1 ∈ domain ∧
    (∀ z, LinearOnDomain domain (m₁ z)) ∧
    Measurable (νρ PQ.1) ∧
    (∀ᵐ z ∂(trainingMarginal PQ.1 : Measure Z), νρ PQ.1 z ≠ 0) ∧
    (νρ PQ.1 =ᵐ[(trainingMarginal PQ.1 : Measure Z)]
      conditionalScoreDerivative μW (p PQ.1) ρ (γ PQ.1)) ∧
    (∀ᵐ z ∂(trainingMarginal PQ.1 : Measure Z),
      α PQ.1 PQ.2 z = -νm PQ.1 PQ.2 z / νρ PQ.1 z) ∧
    ∃ _hm : MemLp (νm PQ.1 PQ.2) 2 (trainingMarginal PQ.1 : Measure Z),
    ∃ extension : StrongDual ℝ (PopulationL2 PQ.1),
      (∀ h : PopulationL2 PQ.1,
        extension h = ∫ z, (h : Z → ℝ) z * νm PQ.1 PQ.2 z
          ∂(trainingMarginal PQ.1 : Measure Z)) ∧
      (∀ h ∈ domain,
        ∃ hh : MemLp h 2 (trainingMarginal PQ.1 : Measure Z),
          extension (hh.toLp h) = ∫ z, m₁ z h ∂(PQ.2 : Measure Z))

/-- For [the law-pair model](hyp:model), [statistical regression](hyp:γ), [auxiliary and Riesz maps](hyp:α,νm), [moment and score maps](hyp:m₁,ρ), and [the function domain](hyp:domain), [the expectation-integrability condition](goal) requires the relevant absolute integrals. At each model pair, domain-member moments are integrable under the target law and their Riesz products under the training marginal. The true score is integrable under the training law. For every second model pair, its auxiliary times the difference of its score and the first pair score is integrable under the first training law. -/
def ExpectationsIntegrable
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ)
    (domain : Set (Z → ℝ)) : Prop :=
  ∀ PQ ∈ model,
    (∀ h ∈ domain,
      Integrable (fun z => m₁ z h) (PQ.2 : Measure Z) ∧
      Integrable (fun z => h z * νm PQ.1 PQ.2 z) (trainingMarginal PQ.1 : Measure Z)) ∧
    Integrable (fun o => ρ o (γ PQ.1 o.1)) (PQ.1 : Measure (Z × W)) ∧
    ∀ RS ∈ model,
      Integrable (fun o => α RS.1 RS.2 o.1 *
        (ρ o (γ RS.1 o.1) - ρ o (γ PQ.1 o.1))) (PQ.1 : Measure (Z × W))

variable {Z₁ Z₂ : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂]

-- @node: ass:slice-differentiation-under-integral
/-- Assume [the reference measure `μ₁`](hyp:μ₁); [the reference measure `μ₂`](hyp:μ₂); [the reference measure `μW`](hyp:μW); [the function `M` of type `Set (Z₂ × W → ℝ)`](hyp:M); [the set `model` in `(ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂))`](hyp:model); [the function `phat` of type `(Z₁ × Z₂) × W → ℝ`](hyp:phat); [the function `qhat` of type `Z₁ × Z₂ → ℝ`](hyp:qhat); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [the real parameter `r`](hyp:r); [the function `Φ` of type `Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ`](hyp:Φ). Then [Locally integrable envelopes for the slice integrand, its first partial, and its mixed second partial on each admitted finite-norm rectangle](goal). -/
def SliceDifferentiationUnderIntegral
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞) (r : ℝ)
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ) : Prop :=
  ∀ P Q p q, RegularBase μ₁ μ₂ μW M model phat qhat r P Q p q →
    ∀ d₀ d₁,
      LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d₀ →
      LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d₁ →
      RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q d₀ d₁ →
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      PresentedRectangle μ₁ μ₂ μW M model P Q p q d₀ d₁ a b ∧
      ∃ B₀ B₁ B₂ : Z₁ → ℝ, Integrable B₀ μ₁ ∧ Integrable B₁ μ₁ ∧ Integrable B₂ μ₁ ∧
      let f := fun s t z₁ => Φ z₁
        (Definitions.ConditionalDensitySlices
          (Definitions.twoParameterDensity p d₀.1 d₁.1 s t)
          (Definitions.twoParameterDensity q d₀.2 d₁.2 s t) z₁).1
        (Definitions.ConditionalDensitySlices
          (Definitions.twoParameterDensity p d₀.1 d₁.1 s t)
          (Definitions.twoParameterDensity q d₀.2 d₁.2 s t) z₁).2
      (∀ s t : ℝ, |s| ≤ a → |t| ≤ b →
        AEStronglyMeasurable (f s t) μ₁ ∧
        AEStronglyMeasurable (fun z₁ => deriv (fun v => f s v z₁) t) μ₁ ∧
        AEStronglyMeasurable (fun z₁ =>
          deriv (fun u => deriv (fun v => f u v z₁) t) s) μ₁) ∧
      (∀ᵐ z₁ ∂μ₁, ∀ s t : ℝ, |s| ≤ a → |t| ≤ b →
        HasDerivAt (fun v => f s v z₁) (deriv (fun v => f s v z₁) t) t ∧
        HasDerivAt (fun u => deriv (fun v => f u v z₁) t)
          (deriv (fun u => deriv (fun v => f u v z₁) t) s) s ∧
        |f s t z₁| ≤ B₀ z₁ ∧ |deriv (fun v => f s v z₁) t| ≤ B₁ z₁ ∧
        |deriv (fun u => deriv (fun v => f u v z₁) t) s| ≤ B₂ z₁)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint NewPin65 in Representation; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the first-coordinate reference measure `μ₁`](hyp:μ₁), [the second-coordinate reference measure `μ₂`](hyp:μ₂), [the outcome reference measure `μW`](hyp:μW), [the raw conditional density slice class `M`](hyp:M), [the set of training-and-target law pairs `model`](hyp:model), [the raw anchor density `phat`](hyp:phat), [the raw anchor target density `qhat`](hyp:qhat), [the training signed-measure size function `normG`](hyp:normG), [the target signed-measure size function `normK`](hyp:normK), [the density-neighborhood radius `r`](hyp:r), [the target slice functional `Φ`](hyp:Φ), define [the dominated slice-differentiation condition: each fixed admissible path has one common full-measure set, a common parameter neighborhood, and integrable envelopes independent of the path coordinates](goal).

Each fixed path has its own common full-measure set, parameter neighborhood
and integrable envelopes independent of the path coordinates. -/
def NewPin65
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞) (r : ℝ)
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ) : Prop :=
  SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model phat qhat normG normK r Φ

end Papers.GeneralFunctional.Assumptions

namespace Papers.GeneralFunctional
open MeasureTheory
open scoped Topology

/-- For [the training law `P`](hyp:P), [the raw function domain `domain`](hyp:domain), [the integrated function-domain map `I`](hyp:I), [the continuous linear functional `L`](hyp:L), define [agreement of the continuous linear functional L with I on every function in the raw domain that belongs to population L2 under the training marginal](goal).

A bounded linear extension of the specified integrated map on the dense
function domain. Its existence is derived from the Riesz assumptions. -/
def ExtendsDomainIntegral {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (domain : Set (Z → ℝ))
    (I : (Z → ℝ) → ℝ) (L : StrongDual ℝ (PopulationL2 P)) : Prop :=
  ∀ f ∈ domain, ∀ hf : MemLp f 2 (trainingMarginal P : Measure Z),
    L (hf.toLp f) = I f

open Classical in
/-- Assume [the probability law `P`](hyp:P); [the function `domain` of type `Set (Z → ℝ)`](hyp:domain); [the function `I` of type `(Z → ℝ) → ℝ`](hyp:I); [the function `f` of type `Z → ℝ`](hyp:f). Then [The extended domain integral applies a chosen continuous population-L2 extension of `I` to the presentation class of `f` when such an extension exists; if none exists, it applies the zero functional](goal).

Use the continuous extension, never point evaluation on all L2 classes.
Callers establish extension existence on the stated feasible path domain. -/
noncomputable def extendedDomainIntegral {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (domain : Set (Z → ℝ))
    (I : (Z → ℝ) → ℝ) (f : Z → ℝ) : ℝ :=
  let L : StrongDual ℝ (PopulationL2 P) :=
    if h : ∃ L, ExtendsDomainIntegral P domain I L then Classical.choose h else 0
  L (presentationL2 (trainingMarginal P : Measure Z) f)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint hasDerivAt_slice_integral in Representation; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [positivity of `a`](hyp:ha); [the quantified measurability, bound requirements `∀ (t : ℝ), |t - t₀| < a → AEStronglyMeasurable (f t) μ`](hyp:hf); [absolute integrability (`Integrable (f t₀) μ`)](hyp:hf₀); [almost-everywhere strong measurability (`AEStronglyMeasurable (df t₀) μ`)](hyp:hdf); [absolute integrability (`Integrable B μ`)](hyp:hB); [existence of the indicated parameter derivative almost everywhere (`∀ᵐ (x : X) ∂μ, ∀ (t : ℝ), |t - t₀| < a → HasDerivAt (fun t => f t x) (df t x) t ∧ |df t x| ≤ B x`)](hyp:hd). Then [The parameter integral has derivative at t₀ equal to the integral of df at t₀](goal).

The source's fixed-path AE scope is precisely the one required by the
standard dominated differentiation theorem.

In notation: `HasDerivAt (fun t => ∫ (x : X), f t x ∂μ) (∫ (x : X), df t₀ x ∂μ) t₀`. -/
lemma hasDerivAt_slice_integral
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f df : ℝ → X → ℝ) (B : X → ℝ) (a t₀ : ℝ) (ha : 0 < a)
    (hf : ∀ t : ℝ, |t - t₀| < a → AEStronglyMeasurable (f t) μ)
    (hf₀ : Integrable (f t₀) μ)
    (hdf : AEStronglyMeasurable (df t₀) μ) (hB : Integrable B μ)
    (hd : ∀ᵐ x ∂μ, ∀ t : ℝ, |t - t₀| < a →
      HasDerivAt (fun t => f t x) (df t x) t ∧ |df t x| ≤ B x) :
    HasDerivAt (fun t => ∫ x, f t x ∂μ) (∫ x, df t₀ x ∂μ) t₀ := by
  have hball (t : ℝ) (ht : t ∈ Metric.ball t₀ a) : |t - t₀| < a := by
    simpa only [Metric.mem_ball, Real.dist_eq] using ht
  have hmeas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (f t) μ :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ ha) fun t ht => hf t (hball t ht)
  have hbound : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball t₀ a, ‖df t x‖ ≤ B x := by
    filter_upwards [hd] with x hx
    intro t ht
    simpa only [Real.norm_eq_abs] using (hx t (hball t ht)).2
  have hdiff : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball t₀ a, HasDerivAt (fun t => f t x) (df t x) t := by
    filter_upwards [hd] with x hx
    exact fun t ht => (hx t (hball t ht)).1
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ ha)
    hmeas hf₀ hdf hbound hB hdiff).2

end Papers.GeneralFunctional
