module
public import Papers.GeneralFunctional.Helpers.AENuisanceVersions
public import Papers.GeneralFunctional.Helpers.Regression

/-! Population-domain auxiliary classes and the original candidate-marginal errors. -/

@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.PopulationAlphaClasses
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- For [the regression reference](hyp:μ), [the full law model](hyp:model),
[reference regression and population auxiliary families](hyp:γClass,αClass),
[the anchor and fitted classes](hyp:Phat,γfit,αfit), and [radii](hyp:εγ,εα),
[the fitted class](goal) consists exactly of pairs PQ in model satisfying
`eLpNorm (fun z => γfit z - γClass PQ.1 z) 2 (trainingMarginal PQ.1) ≤ εγ`
and
`eLpNorm (fun z => αfit z - αClass PQ.1 PQ.2 z) 2 (trainingMarginal PQ.1) ≤ εα`,
with the displayed Lp values coerced to their scalar representatives. Thus the raw
upper norm class on these same representatives is definitionally this set.
For other physical versions, fittedClass_eq_norm proves equality by almost-everywhere
agreement under the existing candidate/reference/anchor absolute continuities. -/
def FittedClass (μ : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γClass : ProbabilityMeasure (Z × W) → Lp ℝ 2 μ)
    (αClass : (P : ProbabilityMeasure (Z × W)) → ProbabilityMeasure Z → PopulationL2 P)
    (Phat : ProbabilityMeasure (Z × W))
    (γfit : Lp ℝ 2 μ) (αfit : PopulationL2 Phat) (εγ εα : ℝ≥0) :
    Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z) :=
  LateOwnerSpaceCandidate.normFittedClass model
    (fun P => γClass P) (fun P Q => αClass P Q) γfit αfit εγ εα

/-- For [the reference, full model and nuisance classes](hyp:μ,model,γC,αC),
[the anchor and fitted classes](hyp:Phat,γfit,αfit), [physical nuisance versions and fits](hyp:γ,α,γhat,αhat),
and [error radii](hyp:εγ,εα), suppose [candidate marginals are reference-dominated](hyp:hAC),
[the reference is anchor-dominated](hyp:hAnchorReverse), and [all supplied versions represent their stated classes](hyp:hγfit,hαfit,hγ,hα).
Then [the class equals the original full candidate-marginal norm class](goal).
Absolute continuity transfers only almost-everywhere identities here, not integrability. -/
lemma fittedClass_eq_norm (μ : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γC : ProbabilityMeasure (Z × W) → Lp ℝ 2 μ)
    (αC : (P : ProbabilityMeasure (Z × W)) → ProbabilityMeasure Z → PopulationL2 P)
    (Phat : ProbabilityMeasure (Z × W))
    (γfit : Lp ℝ 2 μ) (αfit : PopulationL2 Phat)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (γhat αhat : Z → ℝ) (εγ εα : ℝ≥0)
    (hAC : ∀ P Q, (P,Q) ∈ model → (trainingMarginal P : Measure Z) ≪ μ)
    (hAnchorReverse : μ ≪ (trainingMarginal Phat : Measure Z))
    (hγfit : Assumptions.IsSelectedL2Version μ γfit γhat)
    (hαfit : Assumptions.IsSelectedL2Version (trainingMarginal Phat : Measure Z) αfit αhat)
    (hγ : ∀ P Q, (P,Q) ∈ model → Assumptions.IsSelectedL2Version μ (γC P) (γ P))
    (hα : ∀ P Q, (P,Q) ∈ model →
      Assumptions.IsSelectedL2Version (trainingMarginal P : Measure Z) (αC P Q) (α P Q)) :
    FittedClass μ model γC αC Phat γfit αfit εγ εα =
      LateOwnerSpaceCandidate.normFittedClass model γ α γhat αhat εγ εα := by
  ext PQ
  by_cases hPQ : PQ ∈ model
  · have hgfit := (selectedVersion_ae_eq γfit γhat hγfit).symm.filter_mono
      (hAC PQ.1 PQ.2 hPQ).ae_le
    have hafit := (selectedVersion_ae_eq αfit αhat hαfit).symm.filter_mono
      ((hAC PQ.1 PQ.2 hPQ).trans hAnchorReverse).ae_le
    have hg := (selectedVersion_ae_eq (γC PQ.1) (γ PQ.1) (hγ PQ.1 PQ.2 hPQ)).symm.filter_mono
      (hAC PQ.1 PQ.2 hPQ).ae_le
    have ha := (selectedVersion_ae_eq (αC PQ.1 PQ.2) (α PQ.1 PQ.2) (hα PQ.1 PQ.2 hPQ)).symm
    have hgd : (fun z => (γfit : Z → ℝ) z - (γC PQ.1 : Z → ℝ) z) =ᵐ[
        (trainingMarginal PQ.1 : Measure Z)] (fun z => γhat z - γ PQ.1 z) := by
      filter_upwards [hgfit, hg] with z hf hz
      rw [hf, hz]
    have had : (fun z => (αfit : Z → ℝ) z - (αC PQ.1 PQ.2 : Z → ℝ) z) =ᵐ[
        (trainingMarginal PQ.1 : Measure Z)] (fun z => αhat z - α PQ.1 PQ.2 z) := by
      filter_upwards [hafit, ha] with z hf hz
      rw [hf, hz]
    constructor
    · intro h
      refine ⟨h.1, ?_, ?_⟩
      · change eLpNorm _ 2 _ ≤ _
        rw [← eLpNorm_congr_ae hgd]
        exact h.2.1
      · change eLpNorm _ 2 _ ≤ _
        rw [← eLpNorm_congr_ae had]
        exact h.2.2
    · intro h
      refine ⟨h.1, ?_, ?_⟩
      · change eLpNorm _ 2 _ ≤ _
        rw [eLpNorm_congr_ae hgd]
        exact h.2.1
      · change eLpNorm _ 2 _ ≤ _
        rw [eLpNorm_congr_ae had]
        exact h.2.2
  · simp [FittedClass, LateOwnerSpaceCandidate.normFittedClass, hPQ]

end Papers.GeneralFunctional.PopulationAlphaClasses
