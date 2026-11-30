module

public import Papers.GeneralFunctional.AttRieszComponents
public import Papers.GeneralFunctional.AteOwnerSliceComponents

@[expose] public section
open MeasureTheory Filter
namespace Papers.GeneralFunctional.AttOwnerSliceComponents

/-- [Every real function on the original singleton reference coordinate is measurable and belongs to its L2 space](goal). -/
lemma punit_memLp (f : PUnit → ℝ) : MemLp f 2 (Measure.count : Measure PUnit) := by
  exact ⟨(measurable_of_countable f).aestronglyMeasurable,eLpNorm_lt_top_of_finite⟩

/-- With [measurability of `p`](hyp:hp); [measurability of `q`](hyp:hq), [Both original ATT nuisances are measurable with the auxiliary retaining its dependence on the actual target density](goal). -/
lemma nuisance_measurable {X : Type*} [MeasurableSpace X]
    (p : (X × PUnit) × (Bool × Bool) → ℝ) (q : X × PUnit → ℝ)
    (hp : Measurable p) (hq : Measurable q) :
    Measurable (Definitions.selectedGamma attGammaSlice p) ∧
    Measurable (Definitions.selectedAlpha attAlphaSlice p q) := by
  refine ⟨AttScoreComponents.selected_gamma_measurable p hp,?_⟩
  have h : Definitions.selectedAlpha attAlphaSlice p q =
      (fun z => q z/(p (z,(false,false))+p (z,(false,true)))) := funext (AttScoreComponents.selected_alpha_formula p q)
  rw [h]
  exact hq.div ((hp.comp (measurable_id.prodMk measurable_const)).add
    (hp.comp (measurable_id.prodMk measurable_const)))

/-- Assume [almost-everywhere equality `p =ᵐ[(μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool))] p'`](hyp:hp), and [almost-everywhere equality `q =ᵐ[μX.prod (Measure.count : Measure PUnit)] q'`](hyp:hq). Then [Almost everywhere agreement of both joint and target raw densities gives agreement of both original selected ATT nuisance versions](goal).

The conclusion in notation is `Definitions.selectedGamma attGammaSlice p =ᵐ[μX.prod Measure.count] Definitions.selectedGamma attGammaSlice p' ∧ Definitions.selectedAlpha attAlphaSlice p q =ᵐ[μX.prod Measure.count] Definitions.selectedAlpha attAlphaSlice p' q'`. -/
lemma nuisance_congr_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (p p' : (X × PUnit) × (Bool × Bool) → ℝ) (q q' : X × PUnit → ℝ)
    (hp : p =ᵐ[(μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool))] p')
    (hq : q =ᵐ[μX.prod (Measure.count : Measure PUnit)] q') :
    Definitions.selectedGamma attGammaSlice p =ᵐ[μX.prod (Measure.count : Measure PUnit)]
      Definitions.selectedGamma attGammaSlice p' ∧
    Definitions.selectedAlpha attAlphaSlice p q =ᵐ[μX.prod (Measure.count : Measure PUnit)]
      Definitions.selectedAlpha attAlphaSlice p' q' := by
  have hz := (Measure.ae_ae_of_ae_prod hp).mono fun _ h => Measure.ae_count_iff.mp h
  constructor
  · filter_upwards [hz] with z heq
    rw [AttScoreComponents.selected_gamma_formula,AttScoreComponents.selected_gamma_formula,
      heq (false,false),heq (false,true)]
  · filter_upwards [hz,hq] with z heq hqz
    rw [AttScoreComponents.selected_alpha_formula,AttScoreComponents.selected_alpha_formula,
      heq (false,false),heq (false,true),hqz]

/-- With [strict positivity of `l`](hyp:hl); [membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μX Measure.count Measure.count {h | ∀ (o : PUnit.{u_2 + 1} × Bool × Bool), l ≤ h o ∧ h o ≤ u} model P Q p q`](hyp:hAd); [for almost every `z` under `μX.prod Measure.count`, the bound `|q z| ≤ B`](hyp:hqB), [Original candidate lower cell bounds and actual target-density bounds place the original auxiliary in the common reference L2 space](goal). -/
lemma candidate_alpha_memLp {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u B : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit)))
    (P : ProbabilityMeasure ((X × PUnit) × (Bool × Bool))) (Q : ProbabilityMeasure (X × PUnit))
    (p : (X × PUnit) × (Bool × Bool) → ℝ) (q : X × PUnit → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q)
    (hqB : ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit), |q z| ≤ B) :
    MemLp (Definitions.selectedAlpha attAlphaSlice p q) 2 (μX.prod (Measure.count : Measure PUnit)) := by
  have hm := (nuisance_measurable p q hAd.2.1.1 hAd.2.2.1.1).2
  apply MemLp.of_bound hm.aestronglyMeasurable (B/(2*l))
  simpa only [Real.norm_eq_abs] using AttRieszComponents.candidate_alpha_bound μX l u B hl model P Q p q hAd hqB

/-- Assume [`l` is positive](hyp:hl); [for every `PQ ∈ model`, the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (p PQ.1) (q PQ.2)`)](hyp:hAdAll); [for every `PQ ∈ model`, for almost every `z ∂μX.prod (Measure.count : Measure PUnit)`, `|q PQ.2 z|` is at most `B`](hyp:hqB). Then [Proves the complete original owner predicate for every admissible raw presentation and the original fixed global and local nuisance class selectors](goal). -/
lemma owner {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u B : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit)))
    (p : ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) → (X × PUnit) × (Bool × Bool) → ℝ)
    (q : ProbabilityMeasure (X × PUnit) → X × PUnit → ℝ)
    (hAdAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (p PQ.1) (q PQ.2))
    (hqB : ∀ PQ ∈ model, ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit), |q PQ.2 z| ≤ B) :
    Assumptions.BkOwner1 μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o, l ≤ h o ∧ h o ≤ u} model
      (fun P => selectedFunctionClass (μX.prod (Measure.count : Measure PUnit)) (Definitions.selectedGamma attGammaSlice (p P)))
      (fun P Q => selectedFunctionClass (μX.prod (Measure.count : Measure PUnit)) (Definitions.selectedAlpha attAlphaSlice (p P) (q Q)))
      (fun x h => selectedFunctionClass (Measure.count : Measure PUnit) (attGammaSlice x h))
      (fun x h k => selectedFunctionClass (Measure.count : Measure PUnit) (attAlphaSlice x h k))
      attGammaSlice attAlphaSlice p q := by
  constructor
  · intro P Q praw qraw hRaw
    have hLaw := hAdAll (P,Q) hRaw.1
    have hpeq : praw =ᵐ[(μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool))] p P :=
      (ApplicationDensityComponents.density_rn_toReal_ae _ P praw hRaw.2.1).symm.trans
        (ApplicationDensityComponents.density_rn_toReal_ae _ P (p P) hLaw.2.1)
    have hqeq : qraw =ᵐ[μX.prod (Measure.count : Measure PUnit)] q Q :=
      (ApplicationDensityComponents.density_rn_toReal_ae _ Q qraw hRaw.2.2.1).symm.trans
        (ApplicationDensityComponents.density_rn_toReal_ae _ Q (q Q) hLaw.2.2.1)
    have hN := nuisance_congr_ae μX praw (p P) qraw (q Q) hpeq hqeq
    have hMeas := nuisance_measurable praw qraw hRaw.2.1.1 hRaw.2.2.1.1
    have hg := AttScoreComponents.candidate_gamma_memLp μX l u hl model P Q (p P) (q Q) hLaw
    have ha := candidate_alpha_memLp μX l u B hl model P Q (p P) (q Q) hLaw (hqB (P,Q) hRaw.1)
    refine ⟨AteOwnerSliceComponents.selected_class_version_of_ae _ _ _ hMeas.1 hg hN.1,
      AteOwnerSliceComponents.selected_class_version_of_ae _ _ _ hMeas.2 ha hN.2,?_⟩
    exact ae_of_all _ fun x => ⟨AteOwnerSliceComponents.selected_class_version _ _ (measurable_of_countable _) (punit_memLp _),
      AteOwnerSliceComponents.selected_class_version _ _ (measurable_of_countable _) (punit_memLp _)⟩
  · intro P Q hLaw
    exact nuisance_measurable (p P) (q Q) hLaw.2.1.1 hLaw.2.2.1.1

/-- Assume [global and fibre selected-L2-version agreement on every admissible presentation, and measurability at the statistical density selectors (`Assumptions.BkOwner1 μX Measure.count Measure.count M model γC αC Γγ Γα valueγ valueα pStat qStat`)](hyp:hOwner). Then [The original owner predicate yields the complete original outer-almost-everywhere conditional slice dependence on the singleton coordinate](goal).

In notation: `Assumptions.ConditionalSliceDependence μX Measure.count Measure.count M model γC αC Γγ Γα valueγ valueα`. -/
lemma slice_dependence_of_owner {X : Type*} [MeasurableSpace X]
    (μX : Measure X)
    (M : Set (PUnit × (Bool × Bool) → ℝ))
    (model : Set (ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit)))
    (γC : ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) → Lp ℝ 2 (μX.prod (Measure.count : Measure PUnit)))
    (αC : ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) → ProbabilityMeasure (X × PUnit) → Lp ℝ 2 (μX.prod (Measure.count : Measure PUnit)))
    (Γγ : X → (PUnit × (Bool × Bool) → ℝ) → Lp ℝ 2 (Measure.count : Measure PUnit))
    (Γα : X → (PUnit × (Bool × Bool) → ℝ) → (PUnit → ℝ) → Lp ℝ 2 (Measure.count : Measure PUnit))
    (valueγ : X → (PUnit × (Bool × Bool) → ℝ) → PUnit → ℝ)
    (valueα : X → (PUnit × (Bool × Bool) → ℝ) → (PUnit → ℝ) → PUnit → ℝ)
    {pStat : ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) → (X × PUnit) × (Bool × Bool) → ℝ}
    {qStat : ProbabilityMeasure (X × PUnit) → X × PUnit → ℝ}
    (hOwner : Assumptions.BkOwner1 μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool))
      M model γC αC Γγ Γα valueγ valueα pStat qStat) :
    Assumptions.ConditionalSliceDependence μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool))
      M model γC αC Γγ Γα valueγ valueα := by
  intro P Q p q hAd
  obtain ⟨hG,hA,hSlices⟩ := hOwner P Q p q hAd
  have hg := Measure.ae_ae_of_ae_prod (selectedVersion_ae_eq _ _ hG).symm
  have ha := Measure.ae_ae_of_ae_prod (selectedVersion_ae_eq _ _ hA).symm
  filter_upwards [hSlices,hg,ha] with x hx hgx hax
  refine ⟨hx.1,hx.2,?_,?_⟩
  · have hf := punit_memLp (fun v => (γC P : X × PUnit → ℝ) (x,v))
    refine ⟨hf,?_⟩
    exact ((hf.toLp_eq_toLp_iff hx.1.2.choose).mpr hgx).trans hx.1.2.choose_spec
  · have hf := punit_memLp (fun v => (αC P Q : X × PUnit → ℝ) (x,v))
    refine ⟨hf,?_⟩
    exact ((hf.toLp_eq_toLp_iff hx.2.2.choose).mpr hax).trans hx.2.2.choose_spec

universe u

/-- For [the object of type `X` `x`](hyp:x), and [the function `h` with type `PUnit.{u+1} × (Bool × Bool) → ℝ`](hyp:h), and [the function `k` with type `PUnit.{u+1} → ℝ`](hyp:k), [Multiply the singleton target-section value by the control regression computed from the raw joint section](goal).

Names the original raw target-density section times the raw control regression without normalizing either section. -/
noncomputable def attTargetSlice {X : Type*} (x : X)
    (h : PUnit.{u+1} × (Bool × Bool) → ℝ) (k : PUnit.{u+1} → ℝ) : ℝ :=
  k PUnit.unit*attGammaSlice x h (PUnit.unit : PUnit.{u+1})

/-- Assume [`l` is positive](hyp:hl); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd). Then [The original raw selected ATT regression is absolutely integrable under each actual admissible target law](goal). -/
lemma candidate_gamma_target_integrable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit)))
    (P : ProbabilityMeasure ((X × PUnit) × (Bool × Bool))) (Q : ProbabilityMeasure (X × PUnit))
    (p : (X × PUnit) × (Bool × Bool) → ℝ) (q : X × PUnit → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q) :
    Integrable (Definitions.selectedGamma attGammaSlice p) (Q : Measure (X × PUnit)) := by
  have hm := AttScoreComponents.selected_gamma_measurable p hAd.2.1.1
  have hRange := AttScoreComponents.candidate_gamma_range μX l u hl model P Q p q hAd
  have hAC : (Q : Measure (X × PUnit)) ≪ μX.prod (Measure.count : Measure PUnit) := by
    rw [← hAd.2.2.1.2.2]
    exact withDensity_absolutelyContinuous _ _
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  filter_upwards [hRange.filter_mono hAC.ae_le] with z hz
  change |Definitions.selectedGamma attGammaSlice p z| ≤ 1
  rw [abs_of_nonneg hz.1]
  exact hz.2

/-- Assume [the density representation `RepresentsDensity (μX.prod (Measure.count : Measure PUnit)) Q q`](hyp:hRep), and [integrability expressed by `Integrable (Definitions.selectedGamma attGammaSlice p) (Q : Measure (X × PUnit))`](hyp:hInt). Then [Identifies the actual target integral with the integrable reference slice integral after proving absolute integrability](goal).

The conclusion in notation is `Integrable (fun x => AttOwnerSliceComponents.attTargetSlice x (Definitions.ConditionalDensitySlices p q x).1 (Definitions.ConditionalDensitySlices p q x).2) μX ∧ ∫ (z : X × PUnit.{u_2 + 1}), Definitions.selectedGamma attGammaSlice p z ∂↑Q = ∫ (x : X), AttOwnerSliceComponents.attTargetSlice x (Definitions.ConditionalDensitySlices p q x).1 (Definitions.ConditionalDensitySlices p q x).2 ∂μX`. -/
lemma target_slice_integral_formula {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (Q : ProbabilityMeasure (X × PUnit))
    (p : (X × PUnit) × (Bool × Bool) → ℝ) (q : X × PUnit → ℝ)
    (hRep : RepresentsDensity (μX.prod (Measure.count : Measure PUnit)) Q q)
    (hInt : Integrable (Definitions.selectedGamma attGammaSlice p) (Q : Measure (X × PUnit))) :
    Integrable (fun x => attTargetSlice x (Definitions.ConditionalDensitySlices p q x).1
      (Definitions.ConditionalDensitySlices p q x).2) μX ∧
    (∫ z, Definitions.selectedGamma attGammaSlice p z ∂(Q : Measure (X × PUnit))) =
      ∫ x, attTargetSlice x (Definitions.ConditionalDensitySlices p q x).1
        (Definitions.ConditionalDensitySlices p q x).2 ∂μX := by
  have hW := (GeneralUpperBiasComponents.represented_integrable_iff _ Q q _ hRep).mp hInt
  have hFormula (x : X) :
      (∫ v : PUnit, Definitions.selectedGamma attGammaSlice p (x,v)*q (x,v) ∂Measure.count) =
        attTargetSlice x (Definitions.ConditionalDensitySlices p q x).1
          (Definitions.ConditionalDensitySlices p q x).2 := by
    simp [integral_count,Definitions.selectedGamma,Definitions.ConditionalDensitySlices,attTargetSlice,mul_comm]
  constructor
  · exact hW.integral_prod_left.congr (ae_of_all _ hFormula)
  · rw [GeneralUpperBiasComponents.represented_integral _ Q q _ hRep,integral_prod _ hW]
    exact integral_congr_ae (ae_of_all _ hFormula)

/-- With [strict positivity of `l`](hyp:hl); [for every `PQ ∈ model`, membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μX Measure.count Measure.count {h | ∀ (o : PUnit.{u_2 + 1} × Bool × Bool), l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (p PQ.1) (q PQ.2)`](hyp:hAdAll), [Proves the complete original target slice representation while preserving arbitrary raw density null versions and the actual changing target law](goal). -/
lemma target_slice_representation {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit)))
    (p : ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) → (X × PUnit) × (Bool × Bool) → ℝ)
    (q : ProbabilityMeasure (X × PUnit) → X × PUnit → ℝ)
    (hAdAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (p PQ.1) (q PQ.2)) :
    Assumptions.TargetSliceIntegral μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o, l ≤ h o ∧ h o ≤ u} model (fun z h => h z)
      (fun P => Definitions.selectedGamma attGammaSlice (p P)) attTargetSlice := by
  intro P Q praw qraw hRaw
  have hLaw := hAdAll (P,Q) hRaw.1
  have hInt := candidate_gamma_target_integrable μX l u hl model P Q praw qraw hRaw
  obtain ⟨hI,hFormula⟩ := target_slice_integral_formula μX Q praw qraw hRaw.2.2.1 hInt
  refine ⟨hI,?_⟩
  change (∫ z, Definitions.selectedGamma attGammaSlice (p P) z ∂(Q : Measure (X × PUnit))) = _
  rw [← hFormula]
  have hpeq : praw =ᵐ[(μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool))] p P :=
    (ApplicationDensityComponents.density_rn_toReal_ae _ P praw hRaw.2.1).symm.trans
      (ApplicationDensityComponents.density_rn_toReal_ae _ P (p P) hLaw.2.1)
  have hqeq : qraw =ᵐ[μX.prod (Measure.count : Measure PUnit)] q Q :=
    (ApplicationDensityComponents.density_rn_toReal_ae _ Q qraw hRaw.2.2.1).symm.trans
      (ApplicationDensityComponents.density_rn_toReal_ae _ Q (q Q) hLaw.2.2.1)
  have hGamma := (nuisance_congr_ae μX praw (p P) qraw (q Q) hpeq hqeq).1
  have hAC : (Q : Measure (X × PUnit)) ≪ μX.prod (Measure.count : Measure PUnit) := by
    rw [← hRaw.2.2.1.2.2]
    exact withDensity_absolutelyContinuous _ _
  exact integral_congr_ae (hGamma.symm.filter_mono hAC.ae_le)

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod Measure.count) Phat phat`)](hyp:hAnchor); [positivity of `l`](hyp:hl). Then [Derives all three original owner,slice-dependence and target-representation predicates for the full original lifted ATT model and original selectors](goal). -/
lemma concrete_att_owner_slices_and_target {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hAnchor : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat phat)
    (r l u : ℝ) (hl : 0 < l) :
    let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) phat r l u) attTargetLaw
    let p := absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) Phat phat
    let q := applicationDensity (μX.prod absentReference) (fun _ => True)
    let γC := fun P => selectedFunctionClass (μX.prod absentReference) (Definitions.selectedGamma attGammaSlice (p P))
    let αC := fun P Q => selectedFunctionClass (μX.prod absentReference) (Definitions.selectedAlpha attAlphaSlice (p P) (q Q))
    let Γγ := fun (x : X) h => selectedFunctionClass absentReference (attGammaSlice x h)
    let Γα := fun (x : X) h k => selectedFunctionClass absentReference (attAlphaSlice x h k)
    let M : Set (PUnit × (Bool × Bool) → ℝ) := {h | ∀ o, l ≤ h o ∧ h o ≤ u}
    Assumptions.BkOwner1 μX absentReference (Measure.count : Measure (Bool × Bool))
      M model γC αC Γγ Γα attGammaSlice attAlphaSlice p q ∧
    Assumptions.ConditionalSliceDependence μX absentReference (Measure.count : Measure (Bool × Bool))
      M model γC αC Γγ Γα attGammaSlice attAlphaSlice ∧
    Assumptions.TargetSliceIntegral μX absentReference (Measure.count : Measure (Bool × Bool))
      M model (fun z h => h z) (fun P => Definitions.selectedGamma attGammaSlice (p P)) attTargetSlice := by
  dsimp only
  let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
    (fun _ => True) phat r l u) attTargetLaw
  let p := absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) Phat phat
  let q := applicationDensity (μX.prod absentReference) (fun _ => True)
  have hAdAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (p PQ.1) (q PQ.2) := by
    intro PQ hPQ
    exact AttPresentationComponents.att_lifted_candidate_admissible μX Phat phat hAnchor r l u hl PQ.1 PQ.2 hPQ
  have hqB : ∀ PQ ∈ model, ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit), |q PQ.2 z| ≤ u/l := by
    intro PQ hPQ
    filter_upwards [AttScoreComponents.full_model_target_bounds μX phat r l u hl PQ.1 PQ.2 hPQ] with z hz
    change |applicationDensity (μX.prod absentReference) (fun _ => True) PQ.2 z| ≤ u/l
    rw [abs_of_nonneg (by linarith [hz.1])]
    exact hz.2
  have hOwner := owner μX l u (u/l) hl model p q hAdAll hqB
  exact ⟨hOwner,slice_dependence_of_owner μX _ model _ _ _ _ _ _ hOwner,
    target_slice_representation μX l u hl model p q hAdAll⟩

end Papers.GeneralFunctional.AttOwnerSliceComponents
