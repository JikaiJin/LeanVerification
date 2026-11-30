module

public import Papers.GeneralFunctional.Helpers.EQDModel
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Papers.GeneralFunctional.Helpers.GeneralReadings
public import Papers.GeneralFunctional.Helpers.BumpedSlices

/-!
# Accepted source readings

Named carriers for the eighteen new readings in accepted core d28ecaa5.
The reading of a conclusion belongs to its conclusion quantifiers, and the
reading of an existing hypothesis belongs to that same hypothesis slot.
These definitions add no independent premise to any rate theorem.

Legacy source-registration files cannot be imported from a module. The slice
and quantile carriers below therefore use their exact module-compatible parent
formulas; separate scratch checks compare them with the checked source carriers.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.SourceAcceptedReadings

/-- For [a sample-indexed assertion](hyp:A), [the assertion holds beyond one
threshold at every positive sample count](goal). In a PLM application A includes
all radii under the fixed ceiling before this predicate is applied. -/
def EventuallyPositive (A : ℕ → Prop) : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n → A n

/-- For [the fixed floor constant](hyp:cmin), [the two radius sequences](hyp:εγ,εα),
and [the actual example assertion](hyp:A), [both radii vanish, both floors hold
eventually, and the assertion has an eventual positive-sample guarantee](goal).
This is the conclusion convention of the seven non-PLM examples. -/
-- @node: ass:pin-owner-1
def SourcePinOwner1 (cmin : ℝ) (εγ εα : ℕ → ℝ≥0) (A : ℕ → Prop) : Prop :=
  Assumptions.ExampleRadiusRegime cmin εγ εα ∧ EventuallyPositive A

/-- For [the actual assertion at each sample count](hyp:A), [the source guarantee
is eventual at positive sample counts](goal). For PLM, A quantifies over every
pair of positive radii below its fixed ceiling; no radius floor is imposed. -/
-- @node: ass:pin-owner-2
def SourcePinOwner2 (A : ℕ → Prop) : Prop :=
  EventuallyPositive A

/-- For [the source density and derivative parameters](hyp:l,u,CX,CY₁,CY₂) and
[the physical slice](hyp:h), [the slice has the exact integrability, positivity,
density-box, section smoothness and doubled derivative-budget conditions](goal).
This is the literal eqdPlanSliceDomain formula on its foundational primitives. -/
def SliceDomainReading (l u CX CY₁ CY₂ : ℝ) (h : ℝ × ℝ → ℝ) : Prop :=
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

/-- For [the density bounds and derivative budgets](hyp:l,u,CX,CY₁,CY₂) and
[one raw physical slice](hyp:f), [the complete positive integrable slice domain
has its density box, C1 dose and C2 outcome sections, doubled budgets, and
jointly continuous dose, first-outcome and second-outcome derivatives](goal).
The two coordinates are X₁ and Y in the physical unit square. -/
def JointSliceReading (l u CX CY₁ CY₂ : ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  SliceDomainReading l u CX CY₁ CY₂ f ∧
  ContinuousOn
    (fun ty : ℝ × ℝ =>
      derivWithin (fun v => f (v, ty.2)) (Icc (0 : ℝ) 1) ty.1)
    ((Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1)) ∧
  ContinuousOn
    (fun ty : ℝ × ℝ =>
      derivWithin (fun v => f (ty.1, v)) (Icc (0 : ℝ) 1) ty.2)
    ((Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1)) ∧
  ContinuousOn
    (fun ty : ℝ × ℝ =>
      derivWithin
        (fun v => derivWithin (fun z => f (ty.1, z)) (Icc (0 : ℝ) 1) v)
        (Icc (0 : ℝ) 1) ty.2)
    ((Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1))

/-- For [the density bounds and derivative budgets](hyp:l,u,CX,CY₁,CY₂) and
[the raw slice](hyp:f), [the EQD theorem uses the complete joint slice
reading](goal). The full weak uncertainty class remains the theorem's target. -/
-- @node: ass:pin-owner-3
def SourcePinOwner3 (l u CX CY₁ CY₂ : ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  JointSliceReading l u CX CY₁ CY₂ f

/-- For [the density bounds and derivative budgets](hyp:l,u,CX,CY₁,CY₂) and
[the raw slice](hyp:f), [the feasibility proposition's class is the complete
joint slice domain](goal). Regular versions of the signed direction belong
only to the forward clause; this reading adds no density box for that direction. -/
-- @node: ass:pin-owner-4
def SourcePinOwner4 (l u CX CY₁ CY₂ : ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  JointSliceReading l u CX CY₁ CY₂ f

/-- For [the density bounds and derivative budgets](hyp:l,u,CX,CY₁,CY₂) and
[the raw slice](hyp:f), [the physical affine perturbation corollary uses the
complete joint slice domain with the same doubled budgets](goal). -/
-- @node: ass:pin-owner-5
def SourcePinOwner5 (l u CX CY₁ CY₂ : ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  JointSliceReading l u CX CY₁ CY₂ f

section KernelFamily

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- For [the actual law](hyp:P) and [one fixed kernel](hyp:κ), [the kernel is
Markov and its composition with the actual marginal recovers that law](goal). -/
def ConditionalKernelReading (P : ProbabilityMeasure (Z × W))
    (κ : Kernel Z W) : Prop :=
  IsMarkovKernel κ ∧
    (trainingMarginal P : Measure Z).compProd κ = (P : Measure (Z × W))

/-- For [the fixed kernel](hyp:κ), [the score](hyp:ρ), [the covariate](hyp:z)
and [the scalar argument](hyp:a), [evaluate the conditional score integral](goal). -/
noncomputable def ConditionalScoreMean (κ : Kernel Z W)
    (ρ : Z × W → ℝ → ℝ) (z : Z) (a : ℝ) : ℝ :=
  ∫ w, ρ (z,w) a ∂κ z

/-- For [the actual law](hyp:P), [one fixed kernel](hyp:κ), [the score](hyp:ρ),
[the scalar values allowed at each covariate](hyp:A), and [the mean family](hyp:mean), [one
marginal
full-measure set has finite sections equal to that same kernel integral](goal). -/
def FiniteKernelSections (P : ProbabilityMeasure (Z × W))
    (κ : Kernel Z W) (ρ : Z × W → ℝ → ℝ)
    (A : Z → Set ℝ) (mean : Z → ℝ → ℝ) : Prop :=
  ConditionalKernelReading P κ ∧
  ∀ᵐ z ∂(trainingMarginal P : Measure Z), ∀ a ∈ A z,
    Integrable (fun w => ρ (z,w) a) (κ z) ∧
      mean z a = ConditionalScoreMean κ ρ z a

/-- For [the source training-law domain](hyp:laws), fix [one kernel family](hyp:κ)
before [the score](hyp:ρ), [its stated scalar domains](hyp:domain), and
[its conditional mean family](hyp:mean). [Every admitted training law has one
conditional kernel, simultaneous finite sections on one marginal full-measure
set, and the same integral after every admissible measurable substitution](goal).
There is no unconditional score-integrability requirement. -/
def KernelFamilyReading
    (laws : Set (ProbabilityMeasure (Z × W)))
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (ρ : Z × W → ℝ → ℝ)
    (domain : ProbabilityMeasure (Z × W) → Z → Set ℝ)
    (mean : ProbabilityMeasure (Z × W) → Z → ℝ → ℝ) : Prop :=
  ∀ P ∈ laws,
    FiniteKernelSections P (κ P) ρ (domain P) (mean P) ∧
    ∀ h : Z → ℝ, Measurable h →
      (∀ᵐ z ∂(trainingMarginal P : Measure Z), h z ∈ domain P z) →
      ∀ᵐ z ∂(trainingMarginal P : Measure Z),
        Integrable (fun w => ρ (z, w) (h z)) (κ P z) ∧
        mean P z (h z) = ConditionalScoreMean (κ P) ρ z (h z)

/-- For [the actual training laws](hyp:laws), [one fixed conditional kernel family](hyp:κ),
[the score](hyp:ρ), [the scalar values allowed for each law and covariate](hyp:domain), and [the
conditional
means](hyp:mean), [the score moment uses the complete shared-kernel
reading, including finite sections and measurable substitutions](goal).
This names the existing host interpretation and adds no independent premise. -/
-- @node: ass:pin-owner-6
def SourcePinOwner6
    (laws : Set (ProbabilityMeasure (Z × W)))
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (ρ : Z × W → ℝ → ℝ)
    (domain : ProbabilityMeasure (Z × W) → Z → Set ℝ)
    (mean : ProbabilityMeasure (Z × W) → Z → ℝ → ℝ) : Prop :=
  KernelFamilyReading laws κ ρ domain mean

/-- For [the actual training laws](hyp:laws), [one fixed conditional kernel family](hyp:κ),
[the score](hyp:ρ), [the scalar values allowed for each law and covariate](hyp:domain), and [the
conditional
means](hyp:mean), [the lower and differential Riesz objects uses the complete shared-kernel
reading, including finite sections and measurable substitutions](goal).
This names the existing host interpretation and adds no independent premise. -/
-- @node: ass:pin-owner-7
def SourcePinOwner7
    (laws : Set (ProbabilityMeasure (Z × W)))
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (ρ : Z × W → ℝ → ℝ)
    (domain : ProbabilityMeasure (Z × W) → Z → Set ℝ)
    (mean : ProbabilityMeasure (Z × W) → Z → ℝ → ℝ) : Prop :=
  KernelFamilyReading laws κ ρ domain mean

/-- For [the actual training laws](hyp:laws), [one fixed conditional kernel family](hyp:κ),
[the score](hyp:ρ), [the scalar values allowed for each law and covariate](hyp:domain), and [the
conditional
means](hyp:mean), [the nonzero score derivative uses the complete shared-kernel
reading, including finite sections and measurable substitutions](goal).
This names the existing host interpretation and adds no independent premise. -/
-- @node: ass:pin-owner-8
def SourcePinOwner8
    (laws : Set (ProbabilityMeasure (Z × W)))
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (ρ : Z × W → ℝ → ℝ)
    (domain : ProbabilityMeasure (Z × W) → Z → Set ℝ)
    (mean : ProbabilityMeasure (Z × W) → Z → ℝ → ℝ) : Prop :=
  KernelFamilyReading laws κ ρ domain mean

/-- For [the actual training laws](hyp:laws), [one fixed conditional kernel family](hyp:κ),
[the score](hyp:ρ), [the scalar values allowed for each law and covariate](hyp:domain), and [the
conditional
means](hyp:mean), [the conditional-mean Lipschitz condition uses the complete shared-kernel
reading, including finite sections and measurable substitutions](goal).
This names the existing host interpretation and adds no independent premise. -/
-- @node: ass:pin-owner-9
def SourcePinOwner9
    (laws : Set (ProbabilityMeasure (Z × W)))
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (ρ : Z × W → ℝ → ℝ)
    (domain : ProbabilityMeasure (Z × W) → Z → Set ℝ)
    (mean : ProbabilityMeasure (Z × W) → Z → ℝ → ℝ) : Prop :=
  KernelFamilyReading laws κ ρ domain mean

/-- For [the actual training laws](hyp:laws), [one fixed conditional kernel family](hyp:κ),
[the score](hyp:ρ), [the scalar values allowed for each law and covariate](hyp:domain), and [the
conditional
means](hyp:mean), [the quadratic conditional remainder uses the complete shared-kernel
reading, including finite sections and measurable substitutions](goal).
This names the existing host interpretation and adds no independent premise. -/
-- @node: ass:pin-owner-10
def SourcePinOwner10
    (laws : Set (ProbabilityMeasure (Z × W)))
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (ρ : Z × W → ℝ → ℝ)
    (domain : ProbabilityMeasure (Z × W) → Z → Set ℝ)
    (mean : ProbabilityMeasure (Z × W) → Z → ℝ → ℝ) : Prop :=
  KernelFamilyReading laws κ ρ domain mean

end KernelFamily

/-- For [the reference measure](hyp:μ) and [the two actual statistical L2
classes](hyp:u,v), [the equality in the selected-radius invariance corollary
is equality of those classes](goal). Their function representatives agree
almost everywhere; this carrier asserts no invariant-path conclusion. -/
-- @node: ass:pin-fix-e6546983
def SourcePinFixE6546983 {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (u v : Lp ℝ 2 μ) : Prop :=
  u = v

/-- For [the source anchor lower bound](hyp:l) and [the internally chosen
verification radius](hyp:r), [the radius is positive and no greater than a
quarter of that lower bound](goal). This is an existential choice in the DS
regularity verification. -/
-- @node: ass:bk-16
def SourceBk16 (l r : ℝ) : Prop :=
  0 < r ∧ r ≤ l / 4

/-- For [a probability law](hyp:R), [a measurable signed real variable](hyp:U,_hU),
and [an interior quantile level](hyp:ξ,_hξ), [the lower quantile is the infimum
of the real thresholds at which the weak distribution function reaches ξ](goal).
The random variable may take negative values. -/
def SignedQuantileReading {Ω : Type*} [MeasurableSpace Ω]
    (R : ProbabilityMeasure Ω) (U : Ω → ℝ) (_hU : Measurable U)
    (ξ : ℝ) (_hξ : 0 < ξ ∧ ξ < 1) : Prop :=
  StatLean.HypothesisTesting.quantile
    (fun t => (R : Measure Ω).real {o | U o ≤ t}) ξ =
      sInf {t : ℝ | ξ ≤ (R : Measure Ω).real {o | U o ≤ t}}

-- keep: Currently unused saved-checkpoint/API compatibility endpoint SourcePin91 in
-- AcceptedSourceReadings; retain the existing proof/interface under the explicit old-
-- proof preservation instruction, without asserting current reachability.
/-- For [the probability law](hyp:R), [the measurable real variable](hyp:U,hU),
and [the interior level](hyp:ξ,hξ), [pin91 specifies the full signed-variable
lower quantile used by the minimax-risk definition](goal). -/
def SourcePin91 {Ω : Type*} [MeasurableSpace Ω]
    (R : ProbabilityMeasure Ω) (U : Ω → ℝ) (hU : Measurable U)
    (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1) : Prop :=
  SignedQuantileReading R U hU ξ hξ

/-- For [the probability law](hyp:R), [the measurable signed real variable](hyp:U,hU)
and [the interior level](hyp:ξ,hξ), [pin 108 names the same weak-CDF lower-quantile
convention, including negative variable values](goal). -/
-- keep: Legacy weak-CDF quantile-reading API retained for saved-checkpoint
-- compatibility; it is not the current overview assumption endpoint.
def SourcePin108 {Ω : Type*} [MeasurableSpace Ω]
    (R : ProbabilityMeasure Ω) (U : Ω → ℝ) (hU : Measurable U)
    (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1) : Prop :=
  SignedQuantileReading R U hU ξ hξ

section InvariantDirections

-- @env: S3
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- For [the product references](hyp:μ₁,μ₂,μW), [the anchor laws](hyp:Phat,Qhat),
[the actual law-indexed nuisance classes](hyp:γClass,αClass), [the original
invariant pairs](hyp:d₀,e₀), and [their radius](hyp:ct), [both original
invariances hold as L2 class equalities for each absolute time at most ct](goal).
The condition is the existing invariant-direction slot. -/
-- keep: Legacy original-axis L2-invariance predicate retained for earlier interface
-- compatibility; current source registration is selected separately.
def SourcePin96
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂))
    (d₀ e₀ : RawDirection (Z₁ × Z₂) W) (ct : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ ct →
    γClass (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ d₀.1) t) = γClass Phat ∧
    αClass (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ e₀.1) t)
      (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ e₀.2) t) = αClass Phat Qhat

/-- For [the product references](hyp:μ₁,μ₂,μW), [the slice class and law model](hyp:M,model),
[the common compatible anchor densities](hyp:phat,qhat), [the direction norms](hyp:normG,normK),
[the neighborhood radius](hyp:r), [the actual base laws and their common
presentations](hyp:P,Q,p,q), and [the fixed slice-value map](hyp:Γ),
[every fixed covariate has the scalar second-order expansion on the actual
finite feasible direction domain, with linear first and symmetric bilinear
second derivatives on the admitted rectangles](goal). The common versions are
those fixed by the owner convention; this reading is used only by the scalar
derivative clause, and never by the value-only clause. -/
def SourcePin101
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞) (r : ℝ)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) : Prop :=
  let S := {d | LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d}
  let R := RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q
  let η := rawEta Γ
  ∀ z : Z₁ × Z₂,
    LinearOnDomain S (fun d => rawFirst η p q d z) ∧
    (∀ d₀ ∈ S, LinearOnDomain {d₁ | d₁ ∈ S ∧ R d₀ d₁}
      (fun d₁ => rawSecond η p q d₀ d₁ z)) ∧
    (∀ d₁ ∈ S, LinearOnDomain {d₀ | d₀ ∈ S ∧ R d₀ d₁}
      (fun d₀ => rawSecond η p q d₀ d₁ z)) ∧
    (∀ d₀ ∈ S, ∀ d₁ ∈ S, R d₀ d₁ →
      rawSecond η p q d₀ d₁ z = rawSecond η p q d₁ d₀ z) ∧
    ∀ d ∈ S, Asymptotics.IsLittleO (𝓝 (0 : ℝ))
      (fun t : ℝ => η (Definitions.affineDensity p d.1 t)
        (Definitions.affineDensity q d.2 t) z - η p q z -
        t * rawFirst η p q d z - (t ^ 2 / 2) * rawSecond η p q d d z)
      (fun t : ℝ => t ^ 2)

end InvariantDirections

/-- For [the fixed floor constant](hyp:cmin), [both radius sequences](hyp:εγ,εα),
and [the actual example assertion](hyp:A), [pin102 separately names the
vanishing-radius regime, its eventual floors and the eventual guarantee](goal).
The PLM radius regime is exempt from the floors. -/
-- @node: ass:pin-102
def SourcePin102 (cmin : ℝ) (εγ εα : ℕ → ℝ≥0) (A : ℕ → Prop) : Prop :=
  Assumptions.ExampleRadiusRegime cmin εγ εα ∧ EventuallyPositive A

/-- For [the source density bounds and derivative budgets](hyp:l,u,CX,CY₁,CY₂)
and [an admitted physical slice](hyp:f), [pin106 names the complete joint slice
domain, including its l/2 and 2u density box](goal). This governs the source
slice class and does not narrow the final weak uncertainty class. -/
def SourcePin106 (l u CX CY₁ CY₂ : ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  JointSliceReading l u CX CY₁ CY₂ f

end Papers.GeneralFunctional.SourceAcceptedReadings
