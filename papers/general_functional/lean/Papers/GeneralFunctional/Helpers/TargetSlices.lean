module

public import Papers.GeneralFunctional.Helpers.ModulationAssumptions

/-!
# The slice derivatives in the target modulation formulas

These quantities are scalar derivatives of the actual raw Phi sections.
The named modulation predicate is an output specification only; deriving
its integral identities remains an explicit proof obligation.
-/

@[expose] public section

open MeasureTheory

namespace Papers.GeneralFunctional

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- For [a target-slice map](hyp:Φ), [raw training and target densities](hyp:p,q), [a direction](hyp:d), and [a first-coordinate point](hyp:z₁), [the slice first derivative construction](goal) differentiates the same Phi value at zero along the literal affine density sections. Existence is a separate regularity requirement. -/
noncomputable def sliceTargetFirst
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (z₁ : Z₁) : ℝ :=
  deriv (fun t => Φ z₁
    (Definitions.ConditionalDensitySlices (Definitions.affineDensity p d.1 t)
      (Definitions.affineDensity q d.2 t) z₁).1
    (Definitions.ConditionalDensitySlices (Definitions.affineDensity p d.1 t)
      (Definitions.affineDensity q d.2 t) z₁).2) 0

/-- For [a target-slice map](hyp:Φ), [raw training and target densities](hyp:p,q), [outer and inner directions](hyp:d₀,d₁), and [a first-coordinate point](hyp:z₁), [the slice mixed derivative construction](goal) differentiates sliceTargetFirst along the outer affine perturbation at zero. The inner direction and original section map remain fixed. -/
noncomputable def sliceTargetSecond
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W) (z₁ : Z₁) : ℝ :=
  deriv (fun s => sliceTargetFirst Φ (Definitions.affineDensity p d₀.1 s)
    (Definitions.affineDensity q d₀.2 s) d₁ z₁) 0

namespace Definitions

-- @node: def:slice-chi-modulation
/-- For [the reference measures](hyp:μ₁,μ₂,μW), [target functional](hyp:χ), [anchor laws](hyp:Phat,Qhat), [anchor raw densities](hyp:phat,qhat), [target-slice map](hyp:Φ), [two directions](hyp:d₀,d₁), and [a first-coordinate modulation](hyp:ψ), [the modulation assertion](goal) records two identities. The modulated first target derivative is the integral of psi times sliceTargetFirst, and the mixed second derivative is the integral of psi squared times sliceTargetSecond. The predicate records those identities; it supplies no proof of them. -/
def SliceChiModulation
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W) (ψ : Z₁ → ℝ) : Prop :=
  targetFirstRaw μ₁ μ₂ μW Phat Qhat χ (modulateRaw ψ d₀) =
    ∫ z₁, ψ z₁ * sliceTargetFirst Φ phat qhat d₀ z₁ ∂μ₁ ∧
  targetSecondRaw μ₁ μ₂ μW Phat Qhat χ (modulateRaw ψ d₀) (modulateRaw ψ d₁) =
    ∫ z₁, ψ z₁ ^ 2 * sliceTargetSecond Φ phat qhat d₀ d₁ z₁ ∂μ₁

end Definitions

namespace Assumptions

-- keep: Currently unused saved-checkpoint/API compatibility endpoint NewPin69 in TargetSlices; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the target-slice map](hyp:Φ), [anchor raw densities](hyp:phat,qhat), [two directions](hyp:d₀,d₁), and [candidate first and mixed-second integrands](hyp:v,h), [the integrand-notation reading](goal) identifies v and h with the literal anchor slice derivative functions. Target-derivative integral identities are separate assertions. -/
def NewPin69
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W) (v h : Z₁ → ℝ) : Prop :=
  v = sliceTargetFirst Φ phat qhat d₀ ∧ h = sliceTargetSecond Φ phat qhat d₀ d₁

-- keep: Currently unused saved-checkpoint/API compatibility endpoint Pin56 in TargetSlices; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the reference measures](hyp:μ₁,μ₂,μW), [slice class and model](hyp:M,model), [anchor laws and raw densities](hyp:Phat,Qhat,phat,qhat), [direction-size functions](hyp:normG,normK), [a neighborhood radius](hyp:r), [a direction set](hyp:directions), and [a mixed-pair set](hyp:mixedPairs), [the admitted-direction reading](goal) requires every designated direction to be finite and locally feasible at the anchor. Every designated mixed pair belongs to that direction set and admits a positive regular rectangle. -/
def Pin56 (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ENNReal)
    (normK : SignedMeasure (Z₁ × Z₂) → ENNReal) (r : ℝ)
    (directions : Set (RawDirection (Z₁ × Z₂) W))
    (mixedPairs : Set (RawDirection (Z₁ × Z₂) W × RawDirection (Z₁ × Z₂) W)) : Prop :=
  (∀ d ∈ directions,
    LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r Phat Qhat phat qhat d) ∧
    ∀ de ∈ mixedPairs, de.1 ∈ directions ∧ de.2 ∈ directions ∧
      RegularRectangle μ₁ μ₂ μW M model phat qhat r Phat Qhat phat qhat de.1 de.2

end Assumptions
end Papers.GeneralFunctional
