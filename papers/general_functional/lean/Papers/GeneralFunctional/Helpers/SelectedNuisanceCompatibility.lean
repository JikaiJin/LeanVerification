module

public import Papers.GeneralFunctional.Helpers.AdmissibleDensityChoices
public import Papers.GeneralFunctional.Helpers.SourceOwnerPaths

/-!
# Statistical versions at operational density choices

One fixed pair of slice maps and value maps determines the score, target and
fitted-class nuisance functions. Admissibility is proved from law-model membership
before invoking the owner's version and operational measurability certificates.
The raw owner clause alone does not claim exact measurability of arbitrary outputs.
-/

@[expose] public section

open MeasureTheory

namespace Papers.GeneralFunctional.Assumptions

-- @env: S3
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂]
  (M : Set (Z₂ × W → ℝ))
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
    Lp ℝ 2 (μ₁.prod μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)

local notation "pChosen" => AdmissibleDensityChoices.training μ₁ μ₂ μW M
local notation "qChosen" => AdmissibleDensityChoices.target μ₁ μ₂
local notation "model" => FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling

/-- [The fixed statistical owner at operational selectors](hyp:hOwner) gives [measurable versions of
the same regression and auxiliary classes at every actual feasible law pair](goal). Membership
first supplies an admissible presentation through the proved selector-model equality. Exact
measurability is scoped to these chosen statistical outputs, as in
`sections/main/first-order-debiasing-general.tex:221` and the selected measurable-version
convention of `ass:bk-owner-2`; arbitrary raw presentations retain only their L2 agreement. -/
lemma selected_nuisance_classes_on_law_model
    (hOwner : BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα pChosen qChosen) :
    ∀ P Q, (P,Q) ∈ model →
      IsSelectedL2Version (μ₁.prod μ₂) (γClass P)
        (Definitions.selectedGamma valueγ (pChosen P)) ∧
      IsSelectedL2Version (μ₁.prod μ₂) (αClass P Q)
        (Definitions.selectedAlpha valueα (pChosen P) (qChosen Q)) ∧
      Measurable (Definitions.selectedGamma valueγ (pChosen P)) ∧
      Measurable (Definitions.selectedAlpha valueα (pChosen P) (qChosen Q)) := by
  intro P Q hPQ
  have hModel := AdmissibleDensityChoices.selected_model_eq_law_model μ₁ μ₂ μW M coupling
  have hSelected : (P,Q) ∈ feasibleModel μ₁ μ₂ μW M pChosen qChosen coupling := by
    simpa only [hModel] using hPQ
  have hPresentation : AdmissiblePresentation μ₁ μ₂ μW M model P Q
      (pChosen P) (qChosen Q) := by
    have h := Case1FeasibilityComponents.feasibleModel_selected_admissible
      μ₁ μ₂ μW M pChosen qChosen coupling P Q hSelected
    simpa only [hModel] using h
  have hRaw := hOwner.raw P Q _ _ hPresentation
  exact ⟨hRaw.1, hRaw.2.1, hOwner.selected_measurable P Q hPresentation⟩

end Papers.GeneralFunctional.Assumptions
