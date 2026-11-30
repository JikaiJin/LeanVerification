module
public import Papers.GeneralFunctional.RieszMomentComponents

@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal

namespace Papers.GeneralFunctional.IntegratedMomentContinuityComponents

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- For [training](hyp:P) and [target](hyp:Q) laws, a [moment map](hyp:m), and a [raw function domain](hyp:H), [the integrated-moment continuity condition](goal) requires one continuous linear functional on the full training-marginal L2 space to agree with every target moment integral on H. The domain, integrability and nuisance-membership conditions remain separate standing assumptions. Agreement is required for every L2 membership certificate of a domain function. -/
-- @node: ass:linear-functional-continuity
def TargetMomentContinuity (P : ProbabilityMeasure (Z × W))
    (Q : ProbabilityMeasure Z) (m : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ)) : Prop :=
  ∃ F : PopulationL2 P →ₗ[ℝ] ℝ, Continuous F ∧
    ∀ f ∈ H, ∀ hf : MemLp f 2 (trainingMarginal P : Measure Z),
      F (hf.toLp f) = ∫ z, m z f ∂(Q : Measure Z)

/-- For [training](hyp:P) and [target](hyp:Q) laws, a [moment map](hyp:m), and a [raw domain](hyp:H), assume [the measurable dense linear domain condition](hyp:hDomain) and [absolute target integrability on that domain](hyp:hInt). [Existence of a certified target-moment extension is equivalent to integrated-moment continuity](goal). Both sides identify the same target integrals on the same L2 classes; the statement adds no continuity assumption about an unrelated linear map. -/
lemma certified_extension_iff (P : ProbabilityMeasure (Z × W))
    (Q : ProbabilityMeasure Z) (m : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ))
    (hDomain : Assumptions.IsDenseFunctionDomain P H)
    (hInt : ∀ f ∈ H, Integrable (fun z => m z f) (Q : Measure Z)) :
    (∃ L : StrongDual ℝ (PopulationL2 P),
      RieszMomentComponents.IsTargetMomentExtension P Q m H L) ↔
    TargetMomentContinuity P Q m H := by
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨L.toLinearMap, L.continuous, hL.2.2⟩
  · rintro ⟨F, hF, hAgree⟩
    exact ⟨⟨F, hF⟩, hDomain, hInt, hAgree⟩

/-- For [training](hyp:P) and [target](hyp:Q) laws, a [moment map](hyp:m), and a [raw domain](hyp:H), assume [domain density and linearity](hyp:hDomain) and [absolute target integrability](hyp:hInt). If [two full-space linear maps](hyp:F,G) have [continuous first](hyp:hF) and [second](hyp:hG) maps, and [the first](hyp:hAgreeF) and [second](hyp:hAgreeG) agree with every domain moment, [the two maps are equal](goal). Density determines the extension even when the moment functional is zero. -/
lemma continuous_extension_unique (P : ProbabilityMeasure (Z × W))
    (Q : ProbabilityMeasure Z) (m : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ))
    (hDomain : Assumptions.IsDenseFunctionDomain P H)
    (hInt : ∀ f ∈ H, Integrable (fun z => m z f) (Q : Measure Z))
    (F G : PopulationL2 P →ₗ[ℝ] ℝ) (hF : Continuous F) (hG : Continuous G)
    (hAgreeF : ∀ f ∈ H, ∀ hf : MemLp f 2 (trainingMarginal P : Measure Z),
      F (hf.toLp f) = ∫ z, m z f ∂(Q : Measure Z))
    (hAgreeG : ∀ f ∈ H, ∀ hf : MemLp f 2 (trainingMarginal P : Measure Z),
      G (hf.toLp f) = ∫ z, m z f ∂(Q : Measure Z)) : F = G := by
  have hEq := RieszMomentComponents.extension_unique P Q m H
    (⟨F, hF⟩ : StrongDual ℝ (PopulationL2 P)) ⟨G, hG⟩
    ⟨hDomain, hInt, hAgreeF⟩ ⟨hDomain, hInt, hAgreeG⟩
  exact congrArg ContinuousLinearMap.toLinearMap hEq

end Papers.GeneralFunctional.IntegratedMomentContinuityComponents

#print axioms Papers.GeneralFunctional.IntegratedMomentContinuityComponents.TargetMomentContinuity
#print axioms Papers.GeneralFunctional.IntegratedMomentContinuityComponents.certified_extension_iff
#print axioms Papers.GeneralFunctional.IntegratedMomentContinuityComponents.continuous_extension_unique
