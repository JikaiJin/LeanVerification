module
public import Papers.GeneralFunctional.LodRieszComponents
public import Papers.GeneralFunctional.AteOwnerSliceComponents
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
namespace Papers.GeneralFunctional.LodTargetSliceComponents
open AteOwnerSliceComponents

/-- With [almost-everywhere equality of `p` and `p'` under `(μX.prod Measure.count).prod Measure.count`](hyp:heq), [Equivalent raw joint-density versions give almost everywhere equal original log-odds and unchanged binary auxiliary nuisances](goal). -/
lemma nuisance_congr_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (p p' : (X × Bool) × Bool → ℝ) (q q' : X × Bool → ℝ)
    (heq : p =ᵐ[(μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)] p') :
    Definitions.selectedGamma lodGammaSlice p =ᵐ[μX.prod (Measure.count : Measure Bool)]
      Definitions.selectedGamma lodGammaSlice p' ∧
    Definitions.selectedAlpha binaryAlphaSlice p q =ᵐ[μX.prod (Measure.count : Measure Bool)]
      Definitions.selectedAlpha binaryAlphaSlice p' q' := by
  have h := binary_nuisance_congr_ae μX p p' q q' heq
  refine ⟨?_,h.2⟩
  filter_upwards [h.1] with z hz
  change logOdds (Definitions.selectedGamma binaryGammaSlice p z)=
    logOdds (Definitions.selectedGamma binaryGammaSlice p' z)
  rw [hz]

/-- Assume [positivity `0 < l`](hyp:hl), and [the quantified membership and closure requirements `∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model PQ.1 PQ.2 (p PQ.1) (q PQ.2)`](hyp:hAdAll), and [the quantified identities and implications `∀ PQ ∈ model, PQ.2=trainingMarginal PQ.1`](hyp:hNoShift). Then [Proves complete original ownership for the actual selected log-odds reference classes and both fixed binary slice maps on every admissible presentation](goal).

The conclusion in notation is `Assumptions.BkOwner1 μX Measure.count Measure.count (binarySliceClass l u) model (fun P => selectedFunctionClass (μX.prod Measure.count) (Definitions.selectedGamma lodGammaSlice (p P))) (fun P Q => selectedFunctionClass (μX.prod Measure.count) (Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q))) (fun x h => selectedFunctionClass Measure.count (lodGammaSlice x h)) (fun x h k => selectedFunctionClass Measure.count (binaryAlphaSlice x h k)) lodGammaSlice binaryAlphaSlice p q`. -/
lemma lod_owner {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (p : ProbabilityMeasure ((X × Bool) × Bool) → (X × Bool) × Bool → ℝ)
    (q : ProbabilityMeasure (X × Bool) → X × Bool → ℝ)
    (hAdAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model PQ.1 PQ.2 (p PQ.1) (q PQ.2))
    (hNoShift : ∀ PQ ∈ model, PQ.2=trainingMarginal PQ.1) :
    Assumptions.BkOwner1 μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model
      (fun P => selectedFunctionClass (μX.prod (Measure.count : Measure Bool)) (Definitions.selectedGamma lodGammaSlice (p P)))
      (fun P Q => selectedFunctionClass (μX.prod (Measure.count : Measure Bool)) (Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)))
      (fun x h => selectedFunctionClass (Measure.count : Measure Bool) (lodGammaSlice x h))
      (fun x h k => selectedFunctionClass (Measure.count : Measure Bool) (binaryAlphaSlice x h k))
      lodGammaSlice binaryAlphaSlice p q := by
  constructor
  · intro P Q praw qraw hRaw
    have hLaw := hAdAll (P,Q) hRaw.1
    have heq : praw =ᵐ[(μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)] p P :=
      (ApplicationDensityComponents.density_rn_toReal_ae _ P praw hRaw.2.1).symm.trans
        (ApplicationDensityComponents.density_rn_toReal_ae _ P (p P) hLaw.2.1)
    have hN := nuisance_congr_ae μX praw (p P) qraw (q Q) heq
    have hMeasG := LodRieszComponents.gamma_measurable praw hRaw.2.1.1
    have hMeasA := (binary_nuisance_measurable praw qraw hRaw.2.1.1).2
    have hg := (LodRieszComponents.candidate_domain μX l u hl model P Q (p P) (q Q) hLaw).2.2
    have ha := (AteRieszComponents.binary_candidate_riesz_data μX l u hl model P Q (p P) (q Q) hLaw (hNoShift (P,Q) hRaw.1)).2.1
    refine ⟨selected_class_version_of_ae _ _ _ hMeasG hg hN.1,
      selected_class_version_of_ae _ _ _ hMeasA ha hN.2,?_⟩
    exact ae_of_all _ fun x => ⟨selected_class_version _ _ (measurable_of_countable _) (bool_memLp _),
      selected_class_version _ _ (measurable_of_countable _) (bool_memLp _)⟩
  · intro P Q hLaw
    exact ⟨LodRieszComponents.gamma_measurable (p P) hLaw.2.1.1, (binary_nuisance_measurable (p P) (q Q) hLaw.2.1.1).2⟩


/-- Assume [the density representation `RepresentsDensity (binaryReference μX) Phat phat`](hyp:hp), and [positivity `0 < l`](hyp:hl). Then [Derives full original ownership and conditional slice dependence on the unchanged concrete LOD no-shift local model](goal).

The conclusion in notation is `have p := binaryPresentation μX Phat phat; have q := applicationDensity (μX.prod Measure.count) fun x => True; have model := noShiftLocalModel (binaryLocalLaws μX phat r l u); have γC := fun P => selectedFunctionClass (μX.prod Measure.count) (Definitions.selectedGamma lodGammaSlice (p P)); have αC := fun P Q => selectedFunctionClass (μX.prod Measure.count) (Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)); have Γγ := fun x h => selectedFunctionClass Measure.count (lodGammaSlice x h); have Γα := fun x h k => selectedFunctionClass Measure.count (binaryAlphaSlice x h k); Assumptions.BkOwner1 μX Measure.count Measure.count (binarySliceClass l u) model γC αC Γγ Γα lodGammaSlice binaryAlphaSlice p q ∧ Assumptions.ConditionalSliceDependence μX Measure.count Measure.count (binarySliceClass l u) model γC αC Γγ Γα lodGammaSlice binaryAlphaSlice`. -/
lemma concrete_lod_owner_and_slices {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat) (l u r : ℝ) (hl : 0 < l) :
    let p := binaryPresentation μX Phat phat
    let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
    let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)
    let γC := fun P => selectedFunctionClass (μX.prod (Measure.count : Measure Bool)) (Definitions.selectedGamma lodGammaSlice (p P))
    let αC := fun P Q => selectedFunctionClass (μX.prod (Measure.count : Measure Bool)) (Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q))
    let Γγ := fun x h => selectedFunctionClass (Measure.count : Measure Bool) (lodGammaSlice x h)
    let Γα := fun x h k => selectedFunctionClass (Measure.count : Measure Bool) (binaryAlphaSlice x h k)
    Assumptions.BkOwner1 μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model γC αC Γγ Γα lodGammaSlice binaryAlphaSlice p q ∧
    Assumptions.ConditionalSliceDependence μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model γC αC Γγ Γα lodGammaSlice binaryAlphaSlice := by
  dsimp only
  let p := binaryPresentation μX Phat phat
  let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
  let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)
  have hAdAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model PQ.1 PQ.2 (p PQ.1) (q PQ.2) := by
    intro PQ hPQ
    exact AteApplicationComponents.binary_candidate_admissible μX Phat phat hp r l u PQ.1 PQ.2 hPQ
  have hNoShift : ∀ PQ ∈ model, PQ.2=trainingMarginal PQ.1 := by
    intro PQ hPQ
    exact hPQ.2
  have hOwner := lod_owner μX l u hl model p q hAdAll hNoShift
  exact ⟨hOwner,binary_slice_dependence_of_owner μX _ model _ _ _ _ _ _ hOwner⟩


/-- For [the covariate evaluation point `x`](hyp:x), [the raw training slice `h`](hyp:h), [the raw target slice `k`](hyp:k), define [the sum of the two target-density sections times the difference between the treated and control log-odds regression slices](goal).

Weights the difference of the two arm log-odds by the sum of the candidate target-density sections. -/
noncomputable def lodTargetSlice {X : Type*} (x : X) (h : Bool × Bool → ℝ) (k : Bool → ℝ) : ℝ :=
  (k false+k true)*(lodGammaSlice x h true-lodGammaSlice x h false)

/-- Assume [`q` represents the density of `Q` relative to `(μX.prod (Measure.count : Measure Bool))`](hyp:hRep); [`(fun z => armContrastMap z (Definitions.selectedGamma lodGammaSlice p))` is integrable under `(Q : Measure (X × Bool))`](hyp:hInt). Then [Identifies the absolutely integrable target-law log-odds contrast integral with its reference slice integral](goal). -/
lemma target_slice_integral_formula {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hRep : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) Q q)
    (hInt : Integrable (fun z => armContrastMap z (Definitions.selectedGamma lodGammaSlice p)) (Q : Measure (X × Bool))) :
    Integrable (fun x => lodTargetSlice x (Definitions.ConditionalDensitySlices p q x).1
      (Definitions.ConditionalDensitySlices p q x).2) μX ∧
    (∫ z, armContrastMap z (Definitions.selectedGamma lodGammaSlice p) ∂(Q : Measure (X × Bool)))=
      ∫ x, lodTargetSlice x (Definitions.ConditionalDensitySlices p q x).1
        (Definitions.ConditionalDensitySlices p q x).2 ∂μX := by
  have hW := (GeneralUpperBiasComponents.represented_integrable_iff _ Q q _ hRep).mp hInt
  have hFormula (x : X) :
      (∫ d : Bool, armContrastMap (x,d) (Definitions.selectedGamma lodGammaSlice p)*q (x,d) ∂Measure.count)=
        lodTargetSlice x (Definitions.ConditionalDensitySlices p q x).1
          (Definitions.ConditionalDensitySlices p q x).2 := by
    simp only [integral_count]
    norm_num [Fintype.univ_bool,armContrastMap,Definitions.selectedGamma,Definitions.ConditionalDensitySlices,lodTargetSlice]
    ring
  constructor
  · exact hW.integral_prod_left.congr (ae_of_all _ hFormula)
  · rw [GeneralUpperBiasComponents.represented_integral _ Q q _ hRep,integral_prod _ hW]
    exact integral_congr_ae (ae_of_all _ hFormula)

/-- Assume [positivity of `l`](hyp:hl); [the quantified membership requirements `∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX Measure.count Measure.count (binarySliceClass l u) model PQ.1 PQ.2 (p PQ.1) (q PQ.2)`](hyp:hAdAll); [the pointwise identities or nonvanishing requirements `∀ PQ ∈ model, PQ.2 = trainingMarginal PQ.1`](hyp:hNoShift). Then [Proves complete original TargetSliceIntegral for every raw admissible version with canonical log-odds nuisances](goal).

In notation: `Assumptions.TargetSliceIntegral μX Measure.count Measure.count (binarySliceClass l u) model armContrastMap (fun P => Definitions.selectedGamma lodGammaSlice (p P)) LodTargetSliceComponents.lodTargetSlice`. -/
lemma target_slice_representation {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (p : ProbabilityMeasure ((X × Bool) × Bool) → (X × Bool) × Bool → ℝ)
    (q : ProbabilityMeasure (X × Bool) → X × Bool → ℝ)
    (hAdAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model PQ.1 PQ.2 (p PQ.1) (q PQ.2))
    (hNoShift : ∀ PQ ∈ model, PQ.2=trainingMarginal PQ.1) :
    Assumptions.TargetSliceIntegral μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model armContrastMap
      (fun P => Definitions.selectedGamma lodGammaSlice (p P)) lodTargetSlice := by
  intro P Q praw qraw hRaw
  have hLaw := hAdAll (P,Q) hRaw.1
  have hRawG := (LodRieszComponents.candidate_domain μX l u hl model P Q praw qraw hRaw).2
  have hRawI := (AteRieszComponents.binary_candidate_riesz_data μX l u hl model P Q praw qraw hRaw
    (hNoShift (P,Q) hRaw.1)).2.2.2.2 _ hRawG
  obtain ⟨hI,hFormula⟩ := target_slice_integral_formula μX Q praw qraw hRaw.2.2.1 hRawI.1
  refine ⟨hI,?_⟩
  change (∫ z, armContrastMap z (Definitions.selectedGamma lodGammaSlice (p P)) ∂(Q : Measure (X × Bool)))=_
  rw [← hFormula]
  have heq : praw =ᵐ[(μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)] p P :=
    (ApplicationDensityComponents.density_rn_toReal_ae _ P praw hRaw.2.1).symm.trans
      (ApplicationDensityComponents.density_rn_toReal_ae _ P (p P) hLaw.2.1)
  have hGamma := (nuisance_congr_ae μX praw (p P) qraw (q Q) heq).1
  have hx := (Measure.ae_ae_of_ae_prod hGamma).mono fun _ h => Measure.ae_count_iff.mp h
  have hz := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := (Measure.count : Measure Bool))).ae hx
  have hAC : (Q : Measure (X × Bool)) ≪ μX.prod (Measure.count : Measure Bool) := by
    rw [← hRaw.2.2.1.2.2]
    exact withDensity_absolutelyContinuous _ _
  apply integral_congr_ae
  filter_upwards [hAC.ae_le hz] with z hz
  change Definitions.selectedGamma lodGammaSlice (p P) (z.1,true)-
      Definitions.selectedGamma lodGammaSlice (p P) (z.1,false)=
    Definitions.selectedGamma lodGammaSlice praw (z.1,true)-
      Definitions.selectedGamma lodGammaSlice praw (z.1,false)
  rw [hz true,hz false]

/-- Assume [`phat` represents the density of `Phat` relative to `(binaryReference μX)`](hyp:hp); [`l` is positive](hyp:hl). Then [Derives the full original target slice integral predicate on the unchanged concrete LOD local model](goal). -/
lemma concrete_lod_target_slice_representation {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat) (l u r : ℝ) (hl : 0 < l) :
    let p := binaryPresentation μX Phat phat
    let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)
    Assumptions.TargetSliceIntegral μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model armContrastMap
      (fun P => Definitions.selectedGamma lodGammaSlice (p P)) lodTargetSlice := by
  dsimp only
  let p := binaryPresentation μX Phat phat
  let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
  let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)
  have hAdAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model PQ.1 PQ.2 (p PQ.1) (q PQ.2) := by
    intro PQ hPQ
    exact AteApplicationComponents.binary_candidate_admissible μX Phat phat hp r l u PQ.1 PQ.2 hPQ
  have hNoShift : ∀ PQ ∈ model, PQ.2=trainingMarginal PQ.1 := by
    intro PQ hPQ
    exact hPQ.2
  exact target_slice_representation μX l u hl model p q hAdAll hNoShift


/-- [For every probability law, the original formal LOD target equals the ordinary density-selector contrast integral under its actual training marginal](goal). -/
lemma ordinary_target_diagonal {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (P : ProbabilityMeasure ((X × Bool) × Bool)) :
    Definitions.LodTarget μX P=Definitions.CsTargetFunctional armContrastMap
      (fun R => Definitions.selectedGamma lodGammaSlice
        (applicationDensity (binaryReference μX) (fun _ => True) R)) P (trainingMarginal P) := by
  let p := applicationDensity (binaryReference μX) (fun _ => True) P
  let f := fun z : X × Bool => armContrastMap z (Definitions.selectedGamma lodGammaSlice p)
  have hγ := LodRieszComponents.gamma_measurable p
    (ApplicationDensityComponents.application_density_measurable (binaryReference μX) (fun _ => True) P)
  have hf : Measurable f :=
    (hγ.comp (measurable_fst.prodMk measurable_const)).sub
      (hγ.comp (measurable_fst.prodMk measurable_const))
  change (∫ o,f o.1 ∂(P : Measure ((X × Bool) × Bool)))=
    ∫ z,f z ∂Measure.map Prod.fst (P : Measure ((X × Bool) × Bool))
  exact (integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable).symm

/-- With [`phat` representing the density of `Phat` relative to `(binaryReference μX)`](hyp:hp), [For every probability law, the actual original LOD target equals the anchored-selector contrast integral on the training-marginal diagonal](goal). -/
lemma actual_target_diagonal {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat)
    (P : ProbabilityMeasure ((X × Bool) × Bool)) :
    Definitions.LodTarget μX P=Definitions.CsTargetFunctional armContrastMap
      (fun R => Definitions.selectedGamma lodGammaSlice (binaryPresentation μX Phat phat R)) P (trainingMarginal P) := by
  classical
  let : IsFiniteMeasure (binaryReference μX) := by unfold binaryReference;infer_instance
  by_cases hP : P=Phat
  · subst P
    have hOrd := ordinary_target_diagonal μX Phat
    apply hOrd.trans
    have hRaw := ApplicationDensityComponents.application_density_ae (binaryReference μX) (fun _ => True) Phat phat hp
    let qhat := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) (trainingMarginal Phat)
    have hGamma := (nuisance_congr_ae μX (applicationDensity (binaryReference μX) (fun _ => True) Phat) phat qhat qhat hRaw).1
    have hx := (Measure.ae_ae_of_ae_prod hGamma).mono fun x hx => Measure.ae_count_iff.mp hx
    have hz := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := (Measure.count : Measure Bool))).ae hx
    have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod (Measure.count : Measure Bool))
      (Measure.count : Measure Bool) Phat phat hp
    have hAC : (trainingMarginal Phat : Measure (X × Bool)) ≪ μX.prod (Measure.count : Measure Bool) := by
      rw [← hMarg.2.2]
      exact withDensity_absolutelyContinuous _ _
    have hSelf : binaryPresentation μX Phat phat Phat=phat := by simp [binaryPresentation,anchoredApplicationDensity]
    change (∫ z,armContrastMap z (Definitions.selectedGamma lodGammaSlice
        (applicationDensity (binaryReference μX) (fun _ => True) Phat)) ∂(trainingMarginal Phat : Measure _))=
      ∫ z,armContrastMap z (Definitions.selectedGamma lodGammaSlice (binaryPresentation μX Phat phat Phat))
        ∂(trainingMarginal Phat : Measure _)
    rw [hSelf]
    apply integral_congr_ae
    filter_upwards [hAC.ae_le hz] with z hz
    change Definitions.selectedGamma lodGammaSlice (applicationDensity (binaryReference μX) (fun _ => True) Phat) (z.1,true)-
        Definitions.selectedGamma lodGammaSlice (applicationDensity (binaryReference μX) (fun _ => True) Phat) (z.1,false)=
      Definitions.selectedGamma lodGammaSlice phat (z.1,true)-Definitions.selectedGamma lodGammaSlice phat (z.1,false)
    rw [hz true,hz false]
  · simpa only [Definitions.CsTargetFunctional,binaryPresentation,anchoredApplicationDensity,if_neg hP] using ordinary_target_diagonal μX P

/-- With [`phat` representing the density of `Phat` relative to `(binaryReference μX)`](hyp:hp), [Proves agreement of the actual original target and the general integral target on every pair in the original coupled local model](goal). -/
lemma concrete_lod_target_agreement {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat) (l u r : ℝ) :
    let p := binaryPresentation μX Phat phat
    let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)
    ∀ RS ∈ model,Definitions.LodTarget μX RS.1=Definitions.CsTargetFunctional armContrastMap
      (fun P => Definitions.selectedGamma lodGammaSlice (p P)) RS.1 RS.2 := by
  dsimp only
  intro RS hRS
  have hQ : RS.2=trainingMarginal RS.1 := hRS.2
  rw [hQ]
  exact actual_target_diagonal μX Phat phat hp RS.1

-- keep: Currently unused saved-checkpoint/API compatibility endpoint actual_target_raw_slice in LodTargetSliceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (binaryReference μX) Phat phat`)](hyp:hp); [positivity of `l`](hyp:hl); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX Measure.count Measure.count (binarySliceClass l u) (noShiftLocalModel (binaryLocalLaws μX phat r l u)) P Q p q`)](hyp:hAd). Then [Proves absolute slice integrability and the actual original target formula for every raw admissible presentation in the original model](goal).

In notation: `Integrable (fun x => LodTargetSliceComponents.lodTargetSlice x (Definitions.ConditionalDensitySlices p q x).1 (Definitions.ConditionalDensitySlices p q x).2) μX ∧ Definitions.LodTarget μX P = ∫ (x : X), LodTargetSliceComponents.lodTargetSlice x (Definitions.ConditionalDensitySlices p q x).1 (Definitions.ConditionalDensitySlices p q x).2 ∂μX`. -/
lemma actual_target_raw_slice {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat) (l u r : ℝ) (hl : 0 < l)
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) (noShiftLocalModel (binaryLocalLaws μX phat r l u)) P Q p q) :
    Integrable (fun x => lodTargetSlice x (Definitions.ConditionalDensitySlices p q x).1
      (Definitions.ConditionalDensitySlices p q x).2) μX ∧
    Definitions.LodTarget μX P=∫ x,lodTargetSlice x (Definitions.ConditionalDensitySlices p q x).1
      (Definitions.ConditionalDensitySlices p q x).2 ∂μX := by
  have hRep := concrete_lod_target_slice_representation μX Phat phat hp l u r hl P Q p q hAd
  refine ⟨hRep.1,?_⟩
  exact (concrete_lod_target_agreement μX Phat phat hp l u r (P,Q) hAd.1).trans hRep.2

-- keep: Currently unused saved-checkpoint/API compatibility endpoint actual_target_integrand_integrable in LodTargetSliceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [`l` is positive](hyp:hl); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) (noShiftLocalModel (binaryLocalLaws μX phat r l u)) P Q p q`)](hyp:hAd). Then [Proves absolute integrability of the original actual joint-law log-odds integrand for every raw admissible candidate](goal). -/
lemma actual_target_integrand_integrable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (_Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (l u r : ℝ) (hl : 0 < l)
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) (noShiftLocalModel (binaryLocalLaws μX phat r l u)) P Q p q) :
    let pActual := applicationDensity (binaryReference μX) (fun _ => True) P
    Integrable (fun o : (X × Bool) × Bool => logOdds (binaryArmMean pActual true o.1.1)-
      logOdds (binaryArmMean pActual false o.1.1)) (P : Measure ((X × Bool) × Bool)) := by
  dsimp only
  let : IsFiniteMeasure (binaryReference μX) := by unfold binaryReference;infer_instance
  let pActual := applicationDensity (binaryReference μX) (fun _ => True) P
  let γ := Definitions.selectedGamma lodGammaSlice pActual
  let f := fun z : X × Bool => armContrastMap z γ
  have hDensity := ApplicationDensityComponents.application_density_ae (binaryReference μX) (fun _ => True) P p hAd.2.1
  have hGamma := (nuisance_congr_ae μX p pActual q q hDensity.symm).1
  have hMemRaw := (LodRieszComponents.candidate_domain μX l u hl _ P Q p q hAd).2.2
  have hMem : MemLp γ 2 (μX.prod (Measure.count : Measure Bool)) := hMemRaw.ae_eq hGamma
  have hMeas := LodRieszComponents.gamma_measurable pActual
    (ApplicationDensityComponents.application_density_measurable (binaryReference μX) (fun _ => True) P)
  have hDomain : γ ∈ AteRieszComponents.referenceFunctionDomain (μX.prod (Measure.count : Measure Bool)) := ⟨hMeas,hMem⟩
  have hQ : Q=trainingMarginal P := hAd.1.2
  have hInt := ((AteRieszComponents.binary_candidate_riesz_data μX l u hl _ P Q p q hAd hQ).2.2.2.2 γ hDomain).1
  rw [hQ] at hInt
  have hf : Measurable f :=
    (hMeas.comp (measurable_fst.prodMk measurable_const)).sub
      (hMeas.comp (measurable_fst.prodMk measurable_const))
  change Integrable (fun o : (X × Bool) × Bool => f o.1) (P : Measure _)
  exact (integrable_map_measure hf.aestronglyMeasurable measurable_fst.aemeasurable).mp hInt

end Papers.GeneralFunctional.LodTargetSliceComponents
