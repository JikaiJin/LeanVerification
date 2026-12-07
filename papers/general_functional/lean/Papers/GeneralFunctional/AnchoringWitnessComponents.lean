module
public import Papers.GeneralFunctional.Helpers.Anchoring
public import Papers.GeneralFunctional.AllSampleRiskComponents
@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.AnchoringWitnessComponents


/-- For [a law-pair model](hyp:model), [regression and auxiliary families](hyp:γ,α), [their fitted functions](hyp:γhat,αhat), [nonnegative radii](hyp:εγ,εα), and [a ratio parameter](hyp:B), [source anchor accuracy](goal) requires existence of one feasible anchor pair. Both fitted errors are bounded by the respective radius divided by 2*sqrt(B), under that same anchor training marginal. The density-ratio condition remains a separate condition on the selected anchor. -/
-- @node: ass:anchoring-accuracy
def AccurateAnchorExists {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (γhat αhat : Z → ℝ) (εγ εα : ℝ≥0) (B : ℝ) : Prop :=
  ∃ Phat : ProbabilityMeasure (Z × W), ∃ Qhat : ProbabilityMeasure Z,
    Assumptions.AnchoringAccuracy model γ α Phat Qhat γhat αhat εγ εα B


/-- For [a full model and candidate subclass](hyp:model,subclass), [nuisance families](hyp:γ,α), [fits](hyp:γhat,αhat), [radii](hyp:εγ,εα), and [a bound](hyp:B), [a compatible accurate anchor exists](goal) when one law pair satisfies both complete source conditions. Its accuracy bounds and every candidate marginal density ratio use the same training anchor. The density-ratio clause also preserves subclass inclusion and B at least one. -/
def RatioAccurateAnchorExists {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (model subclass : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (γhat αhat : Z → ℝ) (εγ εα : ℝ≥0) (B : ℝ) : Prop :=
  ∃ Phat : ProbabilityMeasure (Z × W), ∃ Qhat : ProbabilityMeasure Z,
    Assumptions.AnchoringAccuracy model γ α Phat Qhat γhat αhat εγ εα B ∧ Assumptions.AnchoringDensityRatio model subclass Phat B

/-- For [a model and subclass](hyp:model,subclass), [nuisance families](hyp:γ,α), [fits](hyp:γhat,αhat), [radii](hyp:εγ,εα), and [a ratio bound](hyp:B), [existence of a jointly compatible accurate anchor](hyp:h) implies [the standalone source accuracy condition](goal). The proof retains the same selected law pair; it does not assert accuracy of arbitrary externally supplied anchors. -/
lemma joint_witness_has_accuracy {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (model subclass : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (γhat αhat : Z → ℝ) (εγ εα : ℝ≥0) (B : ℝ)
    (h : RatioAccurateAnchorExists model subclass γ α γhat αhat εγ εα B) :
    AccurateAnchorExists model γ α γhat αhat εγ εα B := by
  obtain ⟨Phat,Qhat,hAcc,_hRatio⟩ := h
  exact ⟨Phat,Qhat,hAcc⟩


/-- For [a model and subclass](hyp:model,subclass), [nuisance maps](hyp:γ,α), [anchor laws](hyp:Phat,Qhat), [fitted functions](hyp:γhat,αhat) with [their measurability](hyp:hγhat,hαhat), [radii](hyp:εγ,εα), and [a bound](hyp:B), assume [the anchor density-ratio condition](hyp:h_ratio) and [accuracy at that same anchor pair](hyp:h_accuracy). [The anchored half-radius class is contained in the fitted full-radius class on the subclass](goal). This reuses the complete original measure-transport and triangle argument, with both candidate errors measured under the actual candidate training marginal. -/
lemma anchor_half_class_subset {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (model subclass : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (Phat : ProbabilityMeasure (Z × W)) (Qhat : ProbabilityMeasure Z)
    (γhat αhat : Z → ℝ) (hγhat : Measurable γhat) (hαhat : Measurable αhat)
    (εγ εα : ℝ≥0) (B : ℝ)
    (h_ratio : Assumptions.AnchoringDensityRatio model subclass Phat B)
    (h_accuracy : Assumptions.AnchoringAccuracy model γ α Phat Qhat γhat αhat εγ εα B) :
    (subclass ∩ fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ / 2) (εα / 2)) ⊆ (subclass ∩ fittedUncertaintyClass model γ α γhat αhat εγ εα) := by
  intro PQ hPQ
  rcases hPQ.2 with ⟨hmodel,hγa,hαa,hγc,hαc,heγ,heα⟩
  obtain ⟨hAC,hRN⟩ := h_ratio.2.2 PQ hPQ.1
  have hμ := AnchoringComponents.rn_bound_measure (trainingMarginal PQ.1 : Measure Z)
    (trainingMarginal Phat : Measure Z) B hAC hRN
  have hγtrans := AnchoringComponents.transport_half (trainingMarginal PQ.1 : Measure Z)
    (trainingMarginal Phat : Measure Z) B h_ratio.2.1 hμ
    (fun z => γhat z-γ Phat z) εγ h_accuracy.2.1
  have hαtrans := AnchoringComponents.transport_half (trainingMarginal PQ.1 : Measure Z)
    (trainingMarginal Phat : Measure Z) B h_ratio.2.1 hμ
    (fun z => αhat z-α Phat Qhat z) εα h_accuracy.2.2
  have hγhalf : eLpNorm (fun z => γ Phat z-γ PQ.1 z) 2 (trainingMarginal PQ.1 : Measure Z) ≤ (εγ : ℝ≥0∞)/2 := by
    simpa [l2Error] using heγ
  have hαhalf : eLpNorm (fun z => α Phat Qhat z-α PQ.1 PQ.2 z) 2 (trainingMarginal PQ.1 : Measure Z) ≤ (εα : ℝ≥0∞)/2 := by
    simpa [l2Error] using heα
  refine ⟨hPQ.1,hmodel,hγhat,hαhat,hγc,hαc,?_,?_⟩
  · exact AnchoringComponents.triangle_half (trainingMarginal PQ.1 : Measure Z) γhat (γ Phat) (γ PQ.1)
      hγhat hγa hγc εγ hγtrans hγhalf
  · exact AnchoringComponents.triangle_half (trainingMarginal PQ.1 : Measure Z) αhat (α Phat Qhat) (α PQ.1 PQ.2)
      hαhat hαa hαc εα hαtrans hαhalf

/-- For [a two-law target](hyp:χ), [a natural sample count](hyp:N), [a quantile level](hyp:ξ) with [level strictly between zero and one](hyp:hξ), and [smaller and larger candidate classes](hyp:C,D) with [class inclusion](hyp:hCD), [the smaller-class minimax risk is at most the larger-class risk](goal). Both sides use the same measurable estimators, complete independent joint sample and extended-real minimax operations. Zero samples are included. -/
lemma all_sample_risk_mono {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (N : ℕ) (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1)
    (C D : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z)) (hCD : C ⊆ D) :
    AllSampleRiskComponents.CsMinimaxRiskAllSamples χ N ξ hξ C ≤
      AllSampleRiskComponents.CsMinimaxRiskAllSamples χ N ξ hξ D := by
  unfold AllSampleRiskComponents.CsMinimaxRiskAllSamples Causalean.Stat.minimaxValueENNRealOfReal
    Causalean.Stat.minimaxValueENNReal Causalean.Stat.worstCaseRiskENNReal
  apply iInf_mono
  intro f
  apply iSup_le
  intro PQ
  exact le_iSup_of_le (⟨PQ.val,hCD PQ.property⟩ : D) le_rfl

/-- For [a full model and subclass](hyp:model,subclass), [nuisance families](hyp:γ,α), [a moment map](hyp:m₁), [anchor laws](hyp:Phat,Qhat), [fits](hyp:γhat,αhat) with [measurability](hyp:hγhat,hαhat), [radii](hyp:εγ,εα), and [a ratio bound](hyp:B), assume [density-ratio control](hyp:h_ratio) and [accuracy at the same anchor](hyp:h_accuracy). For [any natural sample count](hyp:N) and [a quantile level](hyp:ξ) in [the original range](hyp:hξ), [the fitted-neighborhood minimax risk dominates the anchored half-radius risk](goal). The target, measurable estimator class and independent two-sample experiment are unchanged, including zero samples. -/
theorem AnchoringAllSamplesAtAnchor {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (model subclass : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ)
    (Phat : ProbabilityMeasure (Z × W)) (Qhat : ProbabilityMeasure Z)
    (γhat αhat : Z → ℝ) (hγhat : Measurable γhat) (hαhat : Measurable αhat)
    (εγ εα : ℝ≥0) (B : ℝ)
    (h_ratio : Assumptions.AnchoringDensityRatio model subclass Phat B)
    (h_accuracy : Assumptions.AnchoringAccuracy model γ α Phat Qhat γhat αhat εγ εα B)
    (N : ℕ) (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1) :
    AllSampleRiskComponents.CsMinimaxRiskAllSamples (Definitions.CsTargetFunctional m₁ γ)
      N ξ hξ (subclass ∩ fittedUncertaintyClass model γ α γhat αhat εγ εα) ≥
    AllSampleRiskComponents.CsMinimaxRiskAllSamples (Definitions.CsTargetFunctional m₁ γ)
      N ξ hξ (subclass ∩ fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ / 2) (εα / 2)) := by
  exact all_sample_risk_mono _ N ξ hξ _ _
    (anchor_half_class_subset model subclass γ α Phat Qhat γhat αhat hγhat hαhat εγ εα B
      h_ratio h_accuracy)

/-- For [a full model and subclass](hyp:model,subclass), [nuisance maps](hyp:γ,α), [a moment map](hyp:m₁), [fits](hyp:γhat,αhat) with [their measurability](hyp:hγhat,hαhat), [radii](hyp:εγ,εα), and [a bound](hyp:B), assume [existence of one pair satisfying accuracy and density-ratio control together](hyp:hExists). [One selected anchor pair supplies both source certificates, complete half-radius class inclusion, and the original minimax-risk comparison at every natural sample count and admissible quantile level](goal). This uniform statement is for the given fixed fits, radii and B; the anchor is selected once for those data. Zero samples use the same full experiment and quantile convention. -/
theorem AnchoringFromExistential {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (model subclass : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ)
    (γhat αhat : Z → ℝ) (hγhat : Measurable γhat) (hαhat : Measurable αhat)
    (εγ εα : ℝ≥0) (B : ℝ)
    (hExists : RatioAccurateAnchorExists model subclass γ α γhat αhat εγ εα B) :
    ∃ Phat : ProbabilityMeasure (Z × W), ∃ Qhat : ProbabilityMeasure Z,
      Assumptions.AnchoringAccuracy model γ α Phat Qhat γhat αhat εγ εα B ∧ Assumptions.AnchoringDensityRatio model subclass Phat B ∧
      (subclass ∩ fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ / 2) (εα / 2)) ⊆ (subclass ∩ fittedUncertaintyClass model γ α γhat αhat εγ εα) ∧
      ∀ (N : ℕ) (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1),
        AllSampleRiskComponents.CsMinimaxRiskAllSamples (Definitions.CsTargetFunctional m₁ γ)
          N ξ hξ (subclass ∩ fittedUncertaintyClass model γ α γhat αhat εγ εα) ≥
        AllSampleRiskComponents.CsMinimaxRiskAllSamples (Definitions.CsTargetFunctional m₁ γ)
          N ξ hξ (subclass ∩ fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ / 2) (εα / 2)) := by
  obtain ⟨Phat,Qhat,hAccuracy,hRatio⟩ := hExists
  refine ⟨Phat,Qhat,hAccuracy,hRatio,
    anchor_half_class_subset model subclass γ α Phat Qhat γhat αhat hγhat hαhat εγ εα B
      hRatio hAccuracy,?_⟩
  intro N ξ hξ
  exact AnchoringAllSamplesAtAnchor model subclass γ α m₁ Phat Qhat
    γhat αhat hγhat hαhat εγ εα B hRatio hAccuracy N ξ hξ

/-- For [a model and subclass](hyp:model,subclass), [nuisance families](hyp:γ,α), [a moment map](hyp:m₁), [fits](hyp:γhat,αhat) with [measurability](hyp:hγhat,hαhat), [radii](hyp:εγ,εα), and [a bound](hyp:B), assume [one jointly compatible accurate anchor exists](hyp:hExists). [One selected pair satisfies both source certificates and the complete original positive-sample minimax-risk inequality](goal). The proof specializes the all-sample theorem using the proved exact equality of the all-sample and existing positive-sample risk definitions. -/
theorem AnchoringFromExistentialPositive {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (model subclass : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ)
    (γhat αhat : Z → ℝ) (hγhat : Measurable γhat) (hαhat : Measurable αhat)
    (εγ εα : ℝ≥0) (B : ℝ)
    (hExists : RatioAccurateAnchorExists model subclass γ α γhat αhat εγ εα B) :
    ∃ Phat : ProbabilityMeasure (Z × W), ∃ Qhat : ProbabilityMeasure Z,
      Assumptions.AnchoringAccuracy model γ α Phat Qhat γhat αhat εγ εα B ∧ Assumptions.AnchoringDensityRatio model subclass Phat B ∧
      ∀ (N : ℕ) (hN : 0 < N) (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1),
        Definitions.CsMinimaxRisk (Definitions.CsTargetFunctional m₁ γ)
          N hN ξ hξ (subclass ∩ fittedUncertaintyClass model γ α γhat αhat εγ εα) ≥
        Definitions.CsMinimaxRisk (Definitions.CsTargetFunctional m₁ γ)
          N hN ξ hξ (subclass ∩ fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ / 2) (εα / 2)) := by
  obtain ⟨Phat,Qhat,hAccuracy,hRatio,_hSubset,hRisk⟩ :=
    AnchoringFromExistential model subclass γ α m₁ γhat αhat hγhat hαhat εγ εα B hExists
  refine ⟨Phat,Qhat,hAccuracy,hRatio,?_⟩
  intro N hN ξ hξ
  have h := hRisk N ξ hξ
  simpa only [AllSampleRiskComponents.positive_count_eq _ _ hN _ _ _] using h

end Papers.GeneralFunctional.AnchoringWitnessComponents

#print axioms Papers.GeneralFunctional.AnchoringWitnessComponents.AccurateAnchorExists
#print axioms Papers.GeneralFunctional.AnchoringWitnessComponents.RatioAccurateAnchorExists
#print axioms Papers.GeneralFunctional.AnchoringWitnessComponents.joint_witness_has_accuracy
#print axioms Papers.GeneralFunctional.AnchoringWitnessComponents.anchor_half_class_subset
#print axioms Papers.GeneralFunctional.AnchoringWitnessComponents.all_sample_risk_mono
#print axioms Papers.GeneralFunctional.AnchoringWitnessComponents.AnchoringAllSamplesAtAnchor
#print axioms Papers.GeneralFunctional.AnchoringWitnessComponents.AnchoringFromExistential
#print axioms Papers.GeneralFunctional.AnchoringWitnessComponents.AnchoringFromExistentialPositive
