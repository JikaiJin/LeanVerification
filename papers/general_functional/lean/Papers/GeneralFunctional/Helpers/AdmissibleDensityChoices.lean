module

public import Papers.GeneralFunctional.FullLawInvariantComponents

/-!
# Admissible density choices for the fixed feasible-law model

Choose density witnesses only after law feasibility has been defined. These
choices do not test arbitrary density versions for slice-class membership.
-/

@[expose] public section

open MeasureTheory

namespace Papers.GeneralFunctional.AdmissibleDensityChoices

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))

/-- For [the product reference measures](hyp:μ₁,μ₂,μW), [the slice class](hyp:M), and [the training law](hyp:P), [choose a density satisfying the feasible training conditions whenever one exists](goal), using the existing density selector's default otherwise. -/
noncomputable abbrev training (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) :
    (Z₁ × Z₂) × W → ℝ :=
  applicationDensity ((μ₁.prod μ₂).prod μW)
    (Assumptions.FeasibleTrainingProperties μ₁ μ₂ μW M P) P

/-- For [the two covariate reference measures](hyp:μ₁,μ₂) and [the target law](hyp:Q), [choose a density representing that law whenever one exists](goal), using the existing density selector's default otherwise. -/
noncomputable abbrev target (Q : ProbabilityMeasure (Z₁ × Z₂)) : Z₁ × Z₂ → ℝ :=
  applicationDensity (μ₁.prod μ₂) (fun _ => True) Q

/-- [Choosing admissible training and target density witnesses gives exactly the feasible probability-law model with the same coupling condition](goal). -/
lemma selected_model_eq_law_model
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop) :
    feasibleModel μ₁ μ₂ μW M (training μ₁ μ₂ μW M) (target μ₁ μ₂) coupling =
      FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling := by
  classical
  ext PQ
  constructor
  · rintro ⟨hp,hq,hFeasible,hCoupling⟩
    exact ⟨_,_,hp,hq,hFeasible,hCoupling⟩
  · rintro ⟨p,q,hp,hq,hFeasible,hCoupling⟩
    have hP : ∃ f, RepresentsDensity ((μ₁.prod μ₂).prod μW) PQ.1 f ∧
        Assumptions.FeasibleTrainingProperties μ₁ μ₂ μW M PQ.1 f :=
      ⟨p,hp,hFeasible.training⟩
    have hQ : ∃ f, RepresentsDensity (μ₁.prod μ₂) PQ.2 f ∧ True := ⟨q,hq,True.intro⟩
    have hpChosen : RepresentsDensity ((μ₁.prod μ₂).prod μW) PQ.1
        (training μ₁ μ₂ μW M PQ.1) ∧
        Assumptions.FeasibleTrainingProperties μ₁ μ₂ μW M PQ.1
          (training μ₁ μ₂ μW M PQ.1) := by
      simpa only [training, applicationDensity, dif_pos hP] using Classical.choose_spec hP
    have hqChosen : RepresentsDensity (μ₁.prod μ₂) PQ.2 (target μ₁ μ₂ PQ.2) := by
      simpa only [target, applicationDensity, dif_pos hQ] using (Classical.choose_spec hQ).1
    exact ⟨hpChosen.1,hqChosen,⟨hpChosen.2,hFeasible.target⟩,hCoupling⟩

end Papers.GeneralFunctional.AdmissibleDensityChoices
