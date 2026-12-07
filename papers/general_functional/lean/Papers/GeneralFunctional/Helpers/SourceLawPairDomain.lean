module

public import Papers.GeneralFunctional.Helpers.SourceWitnessContracts

/-! Law feasibility carries admissible density witnesses as fields, never as selected input parameters. -/

@[expose] public section
set_option autoImplicit false
open MeasureTheory
namespace Papers.GeneralFunctional.Definitions
-- @env: S3
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- For [reference measures and a raw slice class](hyp:μ₁,μ₂,μW,M) and
[the two actual laws](hyp:P,Q), [a feasible law pair carries valid density witnesses
and their training and target feasibility certificate](goal).
The witnesses are fields; no preselected raw version restricts the law domain. -/
-- @node: def:feasible-pair
structure SourceFeasibleLawPair (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂)) where
  pRaw : (Z₁ × Z₂) × W → ℝ -- @realizes p(density carrier)
  qRaw : Z₁ × Z₂ → ℝ -- @realizes q(density carrier)
  trainingRep : -- @realizes p(density of P)
    RepresentsDensity ((μ₁.prod μ₂).prod μW) P pRaw
  targetRep : -- @realizes q(density of Q)
    RepresentsDensity (μ₁.prod μ₂) Q qRaw
  feasible : -- @realizes p_{z_1}(a.e. slice membership)
    FeasiblePair μ₁ μ₂ μW M P Q pRaw qRaw trainingRep targetRep

/-- For [the same references, slice class and laws](hyp:μ₁,μ₂,μW,M,P,Q),
[inhabiting the source structure is exactly existential raw law feasibility](goal).
Application-specific coupling is kept separate, with no saturation premise. -/
-- keep: Public structure-to-existential raw law-feasibility equivalence retained as
-- an explicit adapter API.
lemma sourceFeasibleLawPair_iff {μ₁ : Measure Z₁} {μ₂ : Measure Z₂} {μW : Measure W}
    {M : Set (Z₂ × W → ℝ)}
    {P : ProbabilityMeasure ((Z₁ × Z₂) × W)} {Q : ProbabilityMeasure (Z₁ × Z₂)} :
    Nonempty (SourceFeasibleLawPair μ₁ μ₂ μW M P Q) ↔
      FullLawInvariantComponents.FeasibleLawPairRaw μ₁ μ₂ μW M P Q := by
  constructor
  · rintro ⟨F⟩
    exact ⟨F.pRaw,F.qRaw,F.trainingRep,F.targetRep,F.feasible,trivial⟩
  · rintro ⟨p,q,hp,hq,hF,_⟩
    exact ⟨⟨p,q,hp,hq,hF⟩⟩

end Papers.GeneralFunctional.Definitions
