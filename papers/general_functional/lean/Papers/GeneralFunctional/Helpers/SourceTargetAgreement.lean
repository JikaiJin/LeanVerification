module

public import Papers.GeneralFunctional.AlignmentV2NaturalOverviewComponents
public import Papers.GeneralFunctional.Helpers.SourceOwnerCompatible
public import Papers.GeneralFunctional.Helpers.AdmissibleDensityChoices
public import Papers.GeneralFunctional.Helpers.AENuisanceVersions

/-! Source target specialization and explicit operational/statistical nuisance bindings. -/

@[expose] public section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.SourceTargetAgreement

/-- On [the declared raw moment domain](hyp:hDomain),
[the certified continuous target at the true population-L2 regression](hyp:hExtension,hγ)
[equals the displayed raw target expectation](goal), for
[the same laws, moment map, domain and regression](hyp:P,Q,m₁,H,γ).
This is a specialization; no global lower-domain membership assumption is introduced. -/
-- keep: Conditional raw-domain target-extension agreement API retained without adding
-- global true-regression domain membership.
lemma sourceExtendedCsTarget_eq_raw_on_domain
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (m₁ : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (hExtension : ∃ L : StrongDual ℝ (PopulationL2 P),
      RieszMomentComponents.IsTargetMomentExtension P Q m₁ H L)
    (hγ : MemLp (γ P) 2 (trainingMarginal P : Measure Z))
    (hDomain : γ P ∈ H) :
    RieszExtensionSourceBindings.SourceExtendedCsTargetAtGamma P Q m₁ H γ hExtension hγ =
      Definitions.CsTargetFunctional m₁ γ P Q := by
  exact RieszTrueDomainExtensionRepair.extendedTarget_eq_raw_on_domain
    P Q m₁ H hExtension (γ P) hDomain hγ


/-- [A selected L2 version](hyp:h) [agrees almost everywhere with its indexed class](goal),
for [the reference measure, class and raw function](hyp:μ,C,f). -/
lemma selected_version_eq_class_ae {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (C : Lp ℝ 2 μ) (f : X → ℝ)
    (h : Assumptions.IsSelectedL2Version μ C f) : f =ᵐ[μ] (C : X → ℝ) := by
  obtain ⟨_hm,hLp,hEq⟩ := h
  have hAE := hLp.coeFn_toLp
  rw [hEq] at hAE
  exact hAE.symm

section ClassBindings
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
local notation "pChosen" => AdmissibleDensityChoices.training μ₁ μ₂ μW M
local notation "qChosen" => AdmissibleDensityChoices.target μ₁ μ₂
local notation "model" => FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling

/-- For [any feasible law pair](hyp:hPQ), [the raw version clause](hyp:hOwner)
[identifies the exact operational slice-selected regression and auxiliary with
those same law-indexed classes under both reference and training-marginal measures](goal).
All density admissibility and absolute continuity facts are derived internally. -/
-- keep: Earlier owner-based operational/law-indexed nuisance agreement theorem
-- retained with its original version hypotheses.
lemma operational_classes_agree_on_law_model
    (hOwner : AENuisanceVersions.RawOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (hPQ : (P,Q) ∈ model) :
    Definitions.selectedGamma valueγ (pChosen P) =ᵐ[μ₁.prod μ₂] (γClass P : Z₁ × Z₂ → ℝ) ∧
    Definitions.selectedAlpha valueα (pChosen P) (qChosen Q) =ᵐ[μ₁.prod μ₂]
      (αClass P Q : Z₁ × Z₂ → ℝ) ∧
    Definitions.selectedGamma valueγ (pChosen P) =ᵐ[(trainingMarginal P : Measure _)]
      (γClass P : Z₁ × Z₂ → ℝ) ∧
    Definitions.selectedAlpha valueα (pChosen P) (qChosen Q) =ᵐ[(trainingMarginal P : Measure _)]
      (αClass P Q : Z₁ × Z₂ → ℝ) := by
  have hModel := AdmissibleDensityChoices.selected_model_eq_law_model μ₁ μ₂ μW M coupling
  have hSel : (P,Q) ∈ feasibleModel μ₁ μ₂ μW M pChosen qChosen coupling := by
    simpa only [hModel] using hPQ
  have hAd := Case1FeasibilityComponents.feasibleModel_selected_admissible
    μ₁ μ₂ μW M pChosen qChosen coupling P Q hSel
  have hAdLaw : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q
      (pChosen P) (qChosen Q) := by simpa only [hModel] using hAd
  obtain ⟨hg,ha,_⟩ := hOwner P Q (pChosen P) (qChosen Q) hAdLaw
  have hgAE := selected_version_eq_class_ae (μ₁.prod μ₂) (γClass P) _ hg
  have haAE := selected_version_eq_class_ae (μ₁.prod μ₂) (αClass P Q) _ ha
  have hmarg := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW P (pChosen P) hAd.2.1
  have hAC : (trainingMarginal P : Measure _) ≪ μ₁.prod μ₂ := by
    rw [← hmarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  exact ⟨hgAE,haAE,hgAE.filter_mono hAC.ae_le,haAE.filter_mono hAC.ae_le⟩
end ClassBindings

end Papers.GeneralFunctional.SourceTargetAgreement
