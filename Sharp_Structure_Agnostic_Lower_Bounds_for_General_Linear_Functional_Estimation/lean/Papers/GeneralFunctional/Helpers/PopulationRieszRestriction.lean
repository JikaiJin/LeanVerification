module
public import Papers.GeneralFunctional.AlignmentV2NaturalOverviewComponents
public import Papers.GeneralFunctional.Helpers.PopulationRegularityRestriction

/-! The original kernel and target-value contracts restrict by law-model inclusion. -/
@[expose] public section
set_option autoImplicit false
open MeasureTheory
namespace Papers.GeneralFunctional.PopulationModelRestriction
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (small full : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (κ : ProbabilityMeasure (Z × W) → ProbabilityTheory.Kernel Z W)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (νρ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (H : Set (Z → ℝ))

/-- If [the smaller model is contained in the full model](hyp:hSubset) and
[the weak kernel and Riesz conditions hold throughout the full model](hyp:h),
[those conditions hold throughout the smaller model with the same functions and moment domain](goal). -/
lemma weakRiesz_restrict (hSubset : small ⊆ full)
    (h : RieszExtensionCalculusRepair.WeakFixedKernelRieszObjects full κ γ α νm νρ m₁ ρ H) :
    RieszExtensionCalculusRepair.WeakFixedKernelRieszObjects small κ γ α νm νρ m₁ ρ H := by
  intro PQ hPQ
  exact h PQ (hSubset hPQ)

/-- If [the smaller model is contained in the full model](hyp:hSubset) and
[every domain moment is integrable under every target law in the full model](hyp:h),
[every such moment is integrable under every target law in the smaller model](goal). -/
lemma moments_restrict (hSubset : small ⊆ full)
    (h : ∀ PQ ∈ full, ∀ f ∈ H, Integrable (fun z => m₁ z f) (PQ.2 : Measure Z)) :
    ∀ PQ ∈ small, ∀ f ∈ H, Integrable (fun z => m₁ z f) (PQ.2 : Measure Z) := by
  intro PQ hPQ
  exact h PQ (hSubset hPQ)

/-- Suppose [the smaller model is contained in the full model](hyp:hSubset),
[the full model satisfies the weak kernel and Riesz conditions](hyp:hWeak), and
[its domain moments are integrable](hyp:hMom). If [the target functional](hyp:χ)
[equals its continuous extension on available nuisance classes throughout the full model](hyp:hValues),
[the same equality holds throughout the smaller model using the restricted Riesz and moment conditions](goal). -/
lemma availableValues_restrict (hSubset : small ⊆ full)
    (hWeak : RieszExtensionCalculusRepair.WeakFixedKernelRieszObjects full κ γ α νm νρ m₁ ρ H)
    (hMom : ∀ PQ ∈ full, ∀ f ∈ H, Integrable (fun z => m₁ z f) (PQ.2 : Measure Z))
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (hValues : RieszExtensionTargetBackend.EvaluatesExtensionOnAvailableClasses
      full κ γ α νm νρ m₁ ρ H hWeak hMom χ) :
    RieszExtensionTargetBackend.EvaluatesExtensionOnAvailableClasses
      small κ γ α νm νρ m₁ ρ H
      (weakRiesz_restrict small full κ γ α νm νρ m₁ ρ H hSubset hWeak)
      (moments_restrict small full m₁ H hSubset hMom) χ := by
  intro P Q hPQ hγ
  exact hValues P Q (hSubset hPQ) hγ
end Papers.GeneralFunctional.PopulationModelRestriction
