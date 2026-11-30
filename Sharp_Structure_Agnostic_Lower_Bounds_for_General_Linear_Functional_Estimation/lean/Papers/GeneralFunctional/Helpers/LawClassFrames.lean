module

public import Papers.GeneralFunctional.Helpers.AdmissibleDensityChoices
public import Papers.GeneralFunctional.AlignmentV2CommonMainComponents

/-! Common finite presentations for every feasible law, using canonical admissible density choices. -/

@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.LawClassFrames
open RawCommonVersionsProposal
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (d₀ d₁ e₀ e₁ : RawDirection (Z₁ × Z₂) W) (ct : ℝ)
local notation "pChosen" => AdmissibleDensityChoices.training μ₁ μ₂ μW M
local notation "qChosen" => AdmissibleDensityChoices.target μ₁ μ₂
local notation "model" => FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling

/-- From [convex slices](hyp:hM), [a feasible anchor](hyp:hMember),
[the finite feasible directions](hyp:hDirs), and [the full two-step law paths](hyp:hLaw),
[choose one common presentation of the original four directions before varying time or modulation](goal).
Canonical admissible selectors represent exactly the entire feasible-law model. -/
noncomputable def lawCommonMainLawPresentation
    (hM : Convex ℝ M) (hMember : (Phat,Qhat) ∈ model)
    (hDirs : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat pChosen qChosen
      normG normK d₀ d₁ e₀ e₁ ct)
    (hLaw : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct) :
    CommonFiniteLawPresentation μ₁ μ₂ μW M pChosen qChosen coupling Phat Qhat 4
      (mainFourDirections d₀ d₁ e₀ e₁) ct := by
  have hModel := AdmissibleDensityChoices.selected_model_eq_law_model μ₁ μ₂ μW M coupling
  apply commonMainLawPresentation μ₁ μ₂ μW M pChosen qChosen coupling Phat Qhat
    normG normK d₀ d₁ e₀ e₁ ct hM
  · simpa only [hModel] using hMember
  · simpa only [hModel] using hDirs
  · simpa only [hModel] using hLaw

end Papers.GeneralFunctional.LawClassFrames
