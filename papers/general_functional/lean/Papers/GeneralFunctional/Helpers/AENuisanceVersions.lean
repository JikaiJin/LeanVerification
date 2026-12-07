module

public import Papers.GeneralFunctional.Case1FeasibilityComponents
public import Papers.GeneralFunctional.Helpers.SourceOwnerPaths
public import Papers.GeneralFunctional.AlignmentV2NaturalMainComponents

/-!
# Almost-everywhere nuisance versions and candidate errors

These local lemmas keep the source nuisance classes and actual candidate-marginal
error bounds. Exact measurability of a particular raw output is not an input.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal NNReal

namespace Papers.GeneralFunctional.AENuisanceVersions

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
    Lp ℝ 2 (μ₁.prod μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)

/-- For [the references and raw model](hyp:μ₁,μ₂,μW,M,model),
[statistical classes and slice maps](hyp:γClass,αClass,Γγ,Γα), and
[raw output maps](hyp:valueγ,valueα), [the raw owner condition](goal) identifies
every admissible presentation with the same global and fibre L2 classes.
Its selected-version certificates include almost-everywhere strong measurability.
-/
def RawOwner : Prop :=
  ∀ P Q p q, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q p q →
    Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (γClass P)
      (Definitions.selectedGamma valueγ p) ∧
    Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (αClass P Q)
      (Definitions.selectedAlpha valueα p q) ∧
    ∀ᵐ z₁ ∂μ₁,
      let slices := Definitions.ConditionalDensitySlices p q z₁
      Assumptions.IsSelectedL2Version μ₂ (Γγ z₁ slices.1) (valueγ z₁ slices.1) ∧
      Assumptions.IsSelectedL2Version μ₂ (Γα z₁ slices.1 slices.2)
        (valueα z₁ slices.1 slices.2)

variable
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)

-- keep: Backward-compatible owner adapter retained to compare the stronger saved interface with the source version condition.
/-- [The saved stronger owner](hyp:h) supplies [its raw L2-version clause](goal).
The operational measurability field is not used. -/
lemma rawOwner_of_strong
    (h : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q) :
    RawOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα :=
  h.raw

-- keep: Source-owner projection retained as an explicit interface audit endpoint when callers use the first clause directly.
/-- [The source a.e. owner at the specified anchor](hyp:h) supplies
[the same raw L2-version clause](goal). Its common path witnesses remain intact. -/
lemma rawOwner_of_source_ae
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (h : Assumptions.SourceBkOwner1AtAnchorAE μ₁ μ₂ μW M model
      γClass αClass Γγ Γα valueγ valueα p q Phat Qhat) :
    RawOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα :=
  h.1

section SelectedModel

variable [SigmaFinite μ₁] [SigmaFinite μ₂]
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)

local notation "chosenModel" => feasibleModel μ₁ μ₂ μW M p q coupling

/-- [The raw owner](hyp:hOwner) and [an admissible presentation](hyp:hRaw)
give [a.e. strongly measurable statistical and raw nuisance versions and their
two a.e. agreements](goal), for [the candidate laws and raw densities](hyp:P,Q,pRaw,qRaw).
This is the a.e. counterpart of the saved six-part version certificate. -/
lemma actual_nuisance_versions_raw
    (hOwner : RawOwner μ₁ μ₂ μW M chosenModel γClass αClass Γγ Γα valueγ valueα)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (pRaw : (Z₁ × Z₂) × W → ℝ) (qRaw : Z₁ × Z₂ → ℝ)
    (hRaw : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M chosenModel P Q pRaw qRaw) :
    AEStronglyMeasurable (Definitions.selectedGamma valueγ (p P)) (μ₁.prod μ₂) ∧
    AEStronglyMeasurable (Definitions.selectedAlpha valueα (p P) (q Q)) (μ₁.prod μ₂) ∧
    AEStronglyMeasurable (Definitions.selectedGamma valueγ pRaw) (μ₁.prod μ₂) ∧
    AEStronglyMeasurable (Definitions.selectedAlpha valueα pRaw qRaw) (μ₁.prod μ₂) ∧
    Definitions.selectedGamma valueγ pRaw =ᵐ[μ₁.prod μ₂]
      Definitions.selectedGamma valueγ (p P) ∧
    Definitions.selectedAlpha valueα pRaw qRaw =ᵐ[μ₁.prod μ₂]
      Definitions.selectedAlpha valueα (p P) (q Q) := by
  have hSel := Case1FeasibilityComponents.feasibleModel_selected_admissible
    μ₁ μ₂ μW M p q coupling P Q hRaw.1
  obtain ⟨hgR, haR, _⟩ := hOwner P Q pRaw qRaw hRaw
  obtain ⟨hgS, haS, _⟩ := hOwner P Q (p P) (q Q) hSel
  exact ⟨hgS.1, haS.1, hgR.1, haR.1,
    selectedVersions_ae_eq (γClass P) _ _ hgR hgS,
    selectedVersions_ae_eq (αClass P Q) _ _ haR haS⟩

/-- Under [candidate-marginal absolute continuity](hyp:hAC),
[the raw version condition and admissible candidate](hyp:hOwner,hRaw)
transfer [both supplied raw nuisance-error bounds](hyp:hγ,hα) to
[the statistically selected versions with the same radii](goal).
[The candidate, densities, fitted functions and radii](hyp:P,Q,pRaw,qRaw,γhat,αhat,εγ,εα)
are unchanged. No exact measurability filter is imposed. -/
lemma norm_membership_of_raw_errors
    (hOwner : RawOwner μ₁ μ₂ μW M chosenModel γClass αClass Γγ Γα valueγ valueα)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (pRaw : (Z₁ × Z₂) × W → ℝ) (qRaw : Z₁ × Z₂ → ℝ)
    (hRaw : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M chosenModel P Q pRaw qRaw)
    (γhat αhat : Z₁ × Z₂ → ℝ) (εγ εα : ℝ≥0)
    (hAC : (trainingMarginal P : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂)
    (hγ : eLpNorm (fun z => γhat z - Definitions.selectedGamma valueγ pRaw z) 2
      (trainingMarginal P : Measure (Z₁ × Z₂)) ≤ (εγ : ℝ≥0∞))
    (hα : eLpNorm (fun z => αhat z - Definitions.selectedAlpha valueα pRaw qRaw z) 2
      (trainingMarginal P : Measure (Z₁ × Z₂)) ≤ (εα : ℝ≥0∞)) :
    (P, Q) ∈ chosenModel ∧
      l2Error (trainingMarginal P : Measure (Z₁ × Z₂)) γhat
        (Definitions.selectedGamma valueγ (p P)) ≤ (εγ : ℝ≥0∞) ∧
      l2Error (trainingMarginal P : Measure (Z₁ × Z₂)) αhat
        (Definitions.selectedAlpha valueα (p P) (q Q)) ≤ (εα : ℝ≥0∞) := by
  have hv := actual_nuisance_versions_raw μ₁ μ₂ μW M γClass αClass Γγ Γα
    valueγ valueα p q coupling hOwner P Q pRaw qRaw hRaw
  refine ⟨hRaw.1, ?_, ?_⟩
  · change eLpNorm (fun z => γhat z - Definitions.selectedGamma valueγ (p P) z) 2
      (trainingMarginal P : Measure (Z₁ × Z₂)) ≤ (εγ : ℝ≥0∞)
    have heq : (fun z => γhat z - Definitions.selectedGamma valueγ (p P) z) =ᵐ[
        (trainingMarginal P : Measure (Z₁ × Z₂))]
        (fun z => γhat z - Definitions.selectedGamma valueγ pRaw z) := by
      filter_upwards [hv.2.2.2.2.1.filter_mono hAC.ae_le] with z hz
      rw [hz]
    rw [eLpNorm_congr_ae heq]
    exact hγ
  · change eLpNorm (fun z => αhat z - Definitions.selectedAlpha valueα (p P) (q Q) z) 2
      (trainingMarginal P : Measure (Z₁ × Z₂)) ≤ (εα : ℝ≥0∞)
    have heq : (fun z => αhat z - Definitions.selectedAlpha valueα (p P) (q Q) z) =ᵐ[
        (trainingMarginal P : Measure (Z₁ × Z₂))]
        (fun z => αhat z - Definitions.selectedAlpha valueα pRaw qRaw z) := by
      filter_upwards [hv.2.2.2.2.2.filter_mono hAC.ae_le] with z hz
      rw [hz]
    rw [eLpNorm_congr_ae heq]
    exact hα

end SelectedModel

/-- [Admissible selected presentations](hyp:hSelected,hAnchor),
[the raw owner](hyp:hOwner), and [candidate-marginal absolute continuity](hyp:hAC)
give [exact equality of the intrinsic and raw norm-error fitted classes](goal),
for [the same anchor and radii](hyp:Phat,Qhat,εγ,εα).
The equality uses a.e. identities and imposes no exact raw-output measurability.
-/
lemma intrinsic_eq_norm_of_raw_owner
    (hOwner : RawOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα)
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (hAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat
      (p Phat) (q Qhat))
    (hSelected : ∀ P Q, (P, Q) ∈ model →
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q (p P) (q Q))
    (hAC : ∀ P Q, (P, Q) ∈ model →
      (trainingMarginal P : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂)
    (εγ εα : ℝ≥0) :
    LateOwnerSpaceCandidate.classFittedClass (μ₁.prod μ₂) model γClass αClass
      (γClass Phat) (αClass Phat Qhat) εγ εα =
    LateOwnerSpaceCandidate.normFittedClass model
      (fun P => Definitions.selectedGamma valueγ (p P))
      (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
      (Definitions.selectedGamma valueγ (p Phat))
      (Definitions.selectedAlpha valueα (p Phat) (q Qhat)) εγ εα := by
  apply LateOwnerSpaceCandidate.classFittedClass_eq_raw (μ₁.prod μ₂)
  · exact hAC
  · exact (hOwner Phat Qhat (p Phat) (q Qhat) hAnchor).1
  · exact (hOwner Phat Qhat (p Phat) (q Qhat) hAnchor).2.1
  · intro P Q hPQ
    exact (hOwner P Q (p P) (q Q) (hSelected P Q hPQ)).1
  · intro P Q hPQ
    exact (hOwner P Q (p P) (q Q) (hSelected P Q hPQ)).2.1

section GenericNormClass

variable {Z V : Type*} [MeasurableSpace Z] [MeasurableSpace V]
  (models : Set (ProbabilityMeasure (Z × V) × ProbabilityMeasure Z))
  (γ : ProbabilityMeasure (Z × V) → Z → ℝ)
  (α : ProbabilityMeasure (Z × V) → ProbabilityMeasure Z → Z → ℝ)

/-- [An anchor in the model](hyp:hAnchor) belongs to [its own norm-error fitted class](goal)
for [any two nonnegative radii](hyp:εγ,εα). Both errors are zero; no measurability filter is used.
-/
lemma norm_anchor_mem
    (Phat : ProbabilityMeasure (Z × V)) (Qhat : ProbabilityMeasure Z)
    (hAnchor : (Phat, Qhat) ∈ models) (εγ εα : ℝ≥0) :
    (Phat, Qhat) ∈ LateOwnerSpaceCandidate.normFittedClass models γ α
      (γ Phat) (α Phat Qhat) εγ εα := by
  exact ⟨hAnchor, by simp [l2Error], by simp [l2Error]⟩

/-- Enlarging [both radii](hyp:hγ,hα) enlarges [the norm-error fitted class](goal)
for [the same fitted functions](hyp:γhat,αhat,εγ,εα,εγ',εα').
-/
lemma norm_fitted_class_mono
    (γhat αhat : Z → ℝ) (εγ εα εγ' εα' : ℝ≥0)
    (hγ : εγ ≤ εγ') (hα : εα ≤ εα') :
    LateOwnerSpaceCandidate.normFittedClass models γ α γhat αhat εγ εα ⊆
      LateOwnerSpaceCandidate.normFittedClass models γ α γhat αhat εγ' εα' := by
  intro PQ hPQ
  refine ⟨hPQ.1, hPQ.2.1.trans ?_, hPQ.2.2.trans ?_⟩
  · exact_mod_cast hγ
  · exact_mod_cast hα

-- keep: Boundary diagnostic retained to show why exact measurability filters cannot be imposed on arbitrary raw L2 versions.
/-- If [a fitted function is not exactly measurable](hyp:hNot),
[the strict fitted class is empty](goal), for [the same functions and radii](hyp:γhat,αhat,εγ,εα).
This identifies the boundary that prevents treating strict membership as version invariant.
-/
lemma strict_class_empty_of_nonmeasurable_fit
    (γhat αhat : Z → ℝ) (εγ εα : ℝ≥0) (hNot : ¬ Measurable γhat) :
    fittedUncertaintyClass models γ α γhat αhat εγ εα = ∅ := by
  ext PQ
  constructor
  · intro hPQ
    exact hNot hPQ.2.1
  · intro hPQ
    exact False.elim hPQ

end GenericNormClass

end Papers.GeneralFunctional.AENuisanceVersions

