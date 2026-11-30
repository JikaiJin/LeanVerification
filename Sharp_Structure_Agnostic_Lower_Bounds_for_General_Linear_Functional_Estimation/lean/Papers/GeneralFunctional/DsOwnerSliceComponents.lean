module
public import Papers.GeneralFunctional.DsRieszComponents
public import Papers.GeneralFunctional.AttOwnerSliceComponents
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
namespace Papers.GeneralFunctional.DsOwnerSliceComponents

/-- Assume [almost-everywhere equality `p =ᵐ[(μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure Bool)] p'`](hyp:hp). Then [Joint reference-almost-everywhere density equality preserves both original DS nuisance versions,including arbitrary target-density versions and zero raw marginal values](goal).

The conclusion in notation is `Definitions.selectedGamma dsGammaSlice p =ᵐ[μX.prod Measure.count] Definitions.selectedGamma dsGammaSlice p' ∧ Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) p q =ᵐ[μX.prod Measure.count] Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) p' q'`. -/
lemma nuisance_congr_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (f₁ f₂ : X → ℝ)
    (p p' : (X × PUnit) × Bool → ℝ) (q q' : X × PUnit → ℝ)
    (hp : p =ᵐ[(μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure Bool)] p') :
    Definitions.selectedGamma dsGammaSlice p =ᵐ[μX.prod (Measure.count : Measure PUnit)]
      Definitions.selectedGamma dsGammaSlice p' ∧
    Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) p q =ᵐ[μX.prod (Measure.count : Measure PUnit)]
      Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) p' q' := by
  have hz := (Measure.ae_ae_of_ae_prod hp).mono fun _ h => Measure.ae_count_iff.mp h
  constructor
  · filter_upwards [hz] with z heq
    rcases z with ⟨x,v⟩
    cases v
    change p ((x,PUnit.unit),true)/(p ((x,PUnit.unit),false)+p ((x,PUnit.unit),true)) = _
    change _ = p' ((x,PUnit.unit),true)/(p' ((x,PUnit.unit),false)+p' ((x,PUnit.unit),true))
    rw [heq false,heq true]
  · filter_upwards [hz] with z heq
    rcases z with ⟨x,v⟩
    cases v
    change (f₂ x-f₁ x)/(p ((x,PUnit.unit),false)+p ((x,PUnit.unit),true)) =
      (f₂ x-f₁ x)/(p' ((x,PUnit.unit),false)+p' ((x,PUnit.unit),true))
    rw [heq false,heq true]

/-- With [strict positivity of `l`](hyp:hl); [measurability of `f₁`](hyp:hf₁); [measurability of `f₂`](hyp:hf₂); [one positive constant bounding both known densities in absolute value for `f₁ f₂ CF`](hyp:hKnown); [for every `PQ ∈ model`, membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μX Measure.count Measure.count {h | ∀ (o : PUnit.{u_2 + 1} × Bool), l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (p PQ.1) (q PQ.2)`](hyp:hAdAll), [The complete original DS owner predicate holds for every admitted raw density presentation,with the original global and singleton local selected function classes](goal). -/
lemma owner {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u CF : ℝ) (hl : 0 < l)
    (f₁ f₂ : X → ℝ) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF)
    (model : Set (ProbabilityMeasure ((X × PUnit) × Bool) × ProbabilityMeasure (X × PUnit)))
    (p : ProbabilityMeasure ((X × PUnit) × Bool) → (X × PUnit) × Bool → ℝ)
    (q : ProbabilityMeasure (X × PUnit) → X × PUnit → ℝ)
    (hAdAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure Bool) {h | ∀ o,l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (p PQ.1) (q PQ.2)) :
    Assumptions.BkOwner1 μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model
      (fun P => selectedFunctionClass (μX.prod (Measure.count : Measure PUnit)) (Definitions.selectedGamma dsGammaSlice (p P)))
      (fun P Q => selectedFunctionClass (μX.prod (Measure.count : Measure PUnit)) (Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) (p P) (q Q)))
      (fun x h => selectedFunctionClass (Measure.count : Measure PUnit) (dsGammaSlice x h))
      (fun x h k => selectedFunctionClass (Measure.count : Measure PUnit) (dsAlphaSlice f₁ f₂ x h k))
      dsGammaSlice (dsAlphaSlice f₁ f₂) p q := by
  constructor
  · intro P Q praw qraw hRaw
    have hLaw := hAdAll (P,Q) hRaw.1
    have hpeq : praw =ᵐ[(μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure Bool)] p P :=
      (ApplicationDensityComponents.density_rn_toReal_ae _ P praw hRaw.2.1).symm.trans
        (ApplicationDensityComponents.density_rn_toReal_ae _ P (p P) hLaw.2.1)
    have hN := nuisance_congr_ae μX f₁ f₂ praw (p P) qraw (q Q) hpeq
    have hGR := DsRieszComponents.candidate_gamma_data μX l u hl model P Q praw qraw hRaw
    have hAR := DsRieszComponents.candidate_alpha_data μX l u CF hl f₁ f₂ hf₁ hf₂ hKnown model P Q praw qraw hRaw
    have hg := (DsRieszComponents.candidate_gamma_data μX l u hl model P Q (p P) (q Q) hLaw).2.1
    have hA := DsRieszComponents.candidate_alpha_data μX l u CF hl f₁ f₂ hf₁ hf₂ hKnown model P Q (p P) (q Q) hLaw
    have ha : MemLp (Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) (p P) (q Q)) 2 (μX.prod (Measure.count : Measure PUnit)) :=
      MemLp.of_bound hA.1.aestronglyMeasurable ((2*CF)/(2*l)) (by simpa only [Real.norm_eq_abs] using hA.2)
    refine ⟨AteOwnerSliceComponents.selected_class_version_of_ae _ _ _ hGR.1 hg hN.1,
      AteOwnerSliceComponents.selected_class_version_of_ae _ _ _ hAR.1 ha hN.2,?_⟩
    exact ae_of_all _ fun x => ⟨AteOwnerSliceComponents.selected_class_version _ _ (measurable_of_countable _) (AttOwnerSliceComponents.punit_memLp _),
      AteOwnerSliceComponents.selected_class_version _ _ (measurable_of_countable _) (AttOwnerSliceComponents.punit_memLp _)⟩
  · intro P Q hLaw
    exact ⟨(DsRieszComponents.candidate_gamma_data μX l u hl model P Q (p P) (q Q) hLaw).1, (DsRieszComponents.candidate_alpha_data μX l u CF hl f₁ f₂ hf₁ hf₂ hKnown model P Q (p P) (q Q) hLaw).1⟩

/-- Assume [every admissible presentation gives selected global and slice L2 versions of the fixed classes, and statistically selected admissible nuisance functions are measurable (`Assumptions.BkOwner1 μX (Measure.count : Measure PUnit) μW M model γC αC Γγ Γα valueγ valueα pStat qStat`)](hyp:hOwner). Then [A singleton-coordinate owner predicate implies the full original outer-almost-everywhere conditional slice dependence for arbitrary measurable outcome spaces](goal). -/
lemma slice_dependence_of_owner {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    (μX : Measure X) (μW : Measure W)
    (M : Set (PUnit × W → ℝ))
    (model : Set (ProbabilityMeasure ((X × PUnit) × W) × ProbabilityMeasure (X × PUnit)))
    (γC : ProbabilityMeasure ((X × PUnit) × W) → Lp ℝ 2 (μX.prod (Measure.count : Measure PUnit)))
    (αC : ProbabilityMeasure ((X × PUnit) × W) → ProbabilityMeasure (X × PUnit) → Lp ℝ 2 (μX.prod (Measure.count : Measure PUnit)))
    (Γγ : X → (PUnit × W → ℝ) → Lp ℝ 2 (Measure.count : Measure PUnit))
    (Γα : X → (PUnit × W → ℝ) → (PUnit → ℝ) → Lp ℝ 2 (Measure.count : Measure PUnit))
    (valueγ : X → (PUnit × W → ℝ) → PUnit → ℝ)
    (valueα : X → (PUnit × W → ℝ) → (PUnit → ℝ) → PUnit → ℝ)
    {pStat : ProbabilityMeasure ((X × PUnit) × W) → (X × PUnit) × W → ℝ}
    {qStat : ProbabilityMeasure (X × PUnit) → X × PUnit → ℝ}
    (hOwner : Assumptions.BkOwner1 μX (Measure.count : Measure PUnit) μW M model γC αC Γγ Γα valueγ valueα pStat qStat) :
    Assumptions.ConditionalSliceDependence μX (Measure.count : Measure PUnit) μW M model γC αC Γγ Γα valueγ valueα := by
  intro P Q p q hAd
  obtain ⟨hG,hA,hSlices⟩ := hOwner P Q p q hAd
  have hg := Measure.ae_ae_of_ae_prod (selectedVersion_ae_eq _ _ hG).symm
  have ha := Measure.ae_ae_of_ae_prod (selectedVersion_ae_eq _ _ hA).symm
  filter_upwards [hSlices,hg,ha] with x hx hgx hax
  refine ⟨hx.1,hx.2,?_,?_⟩
  · have hf := AttOwnerSliceComponents.punit_memLp (fun v => (γC P : X × PUnit → ℝ) (x,v))
    refine ⟨hf,?_⟩
    exact ((hf.toLp_eq_toLp_iff hx.1.2.choose).mpr hgx).trans hx.1.2.choose_spec
  · have hf := AttOwnerSliceComponents.punit_memLp (fun v => (αC P Q : X × PUnit → ℝ) (x,v))
    refine ⟨hf,?_⟩
    exact ((hf.toLp_eq_toLp_iff hx.2.2.choose).mpr hax).trans hx.2.2.choose_spec

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod Measure.count) Phat phat`)](hyp:hAnchor); [positivity of `l`](hyp:hl); [measurability (`Measurable f₁`)](hyp:hf₁); [measurability (`Measurable f₂`)](hyp:hf₂); [the known covariate-shift density bounds (`Assumptions.DsKnownDensitiesBounded f₁ f₂ CF`)](hyp:hKnown). Then [The original full lifted DS noShift model satisfies both complete owner and conditional-slice predicates using its actual selected presentations and free candidate marginals](goal). -/
lemma concrete_ds_owner_and_slice {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (Phat : ProbabilityMeasure (X × Bool)) (phat : X × Bool → ℝ)
    (hAnchor : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) Phat phat)
    (r l u CF : ℝ) (hl : 0 < l)
    (f₁ f₂ : X → ℝ) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF) :
    let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure Bool)) (fun _ => True) phat r l u) trainingMarginal
    let p := absentPresentation μX (Measure.count : Measure Bool) (fun _ => True) Phat phat
    let q := applicationDensity (μX.prod (Measure.count : Measure PUnit)) (fun _ => True)
    let γC := fun P => selectedFunctionClass (μX.prod (Measure.count : Measure PUnit)) (Definitions.selectedGamma dsGammaSlice (p P))
    let αC := fun P Q => selectedFunctionClass (μX.prod (Measure.count : Measure PUnit)) (Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) (p P) (q Q))
    let Γγ := fun x h => selectedFunctionClass (Measure.count : Measure PUnit) (dsGammaSlice x h)
    let Γα := fun x h k => selectedFunctionClass (Measure.count : Measure PUnit) (dsAlphaSlice f₁ f₂ x h k)
    Assumptions.BkOwner1 μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model γC αC Γγ Γα dsGammaSlice (dsAlphaSlice f₁ f₂) p q ∧
    Assumptions.ConditionalSliceDependence μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model γC αC Γγ Γα dsGammaSlice (dsAlphaSlice f₁ f₂) := by
  dsimp only
  let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure Bool)) (fun _ => True) phat r l u) trainingMarginal
  let p := absentPresentation μX (Measure.count : Measure Bool) (fun _ => True) Phat phat
  let q := applicationDensity (μX.prod (Measure.count : Measure PUnit)) (fun _ => True)
  have hAll : ∀ PQ ∈ model,Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (p PQ.1) (q PQ.2) := by
    intro PQ hPQ
    exact DsRieszComponents.lifted_no_shift_candidate_admissible μX Phat phat hAnchor r l u PQ.1 PQ.2 hPQ
  have hOwner := owner μX l u CF hl f₁ f₂ hf₁ hf₂ hKnown model p q hAll
  exact ⟨hOwner,slice_dependence_of_owner μX (Measure.count : Measure Bool) _ model _ _ _ _ _ _ hOwner⟩

end Papers.GeneralFunctional.DsOwnerSliceComponents
