module
public import Papers.GeneralFunctional.AteRieszComponents
@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.AteOwnerSliceComponents

/-- Assume [measurability (`Measurable f`)](hyp:hm); [finite Lp membership (`MemLp f 2 μ`)](hyp:hf). Then [A function is a selected L2 version of its own selected function class](goal).

In notation: `Assumptions.IsSelectedL2Version μ (selectedFunctionClass μ f) f`. -/
lemma selected_class_version {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (f : E → ℝ) (hm : Measurable f) (hf : MemLp f 2 μ) :
    Assumptions.IsSelectedL2Version μ (selectedFunctionClass μ f) f := by
  classical
  exact ⟨hm.aestronglyMeasurable,hf,by rw [selectedFunctionClass,dif_pos hf]⟩

/-- Assume [measurability of `f`](hyp:hm), and [finite Lp membership `MemLp g 2 μ`](hyp:hg), and [almost-everywhere equality `f =ᵐ[μ] g`](hyp:heq). Then [An almost-everywhere representative of the selected L2 class is a selected L2 version](goal).

The conclusion in notation is `Assumptions.IsSelectedL2Version μ (selectedFunctionClass μ g) f`. -/
lemma selected_class_version_of_ae {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (f g : E → ℝ) (hm : Measurable f) (hg : MemLp g 2 μ)
    (heq : f =ᵐ[μ] g) :
    Assumptions.IsSelectedL2Version μ (selectedFunctionClass μ g) f := by
  classical
  have hf : MemLp f 2 μ := hg.ae_eq heq.symm
  refine ⟨hm.aestronglyMeasurable,hf,?_⟩
  rw [selectedFunctionClass,dif_pos hg]
  exact (hf.toLp_eq_toLp_iff hg).mpr heq

/-- [The conclusion gives square integrability of `f` under `Measure.count`](goal). -/
lemma bool_memLp (f : Bool → ℝ) : MemLp f 2 (Measure.count : Measure Bool) := by
  exact ⟨(measurable_of_countable f).aestronglyMeasurable,eLpNorm_lt_top_of_finite⟩

/-- Assume [`p` is measurable](hyp:hp). Then [The selected binary regression and auxiliary nuisance functions are measurable](goal). -/
lemma binary_nuisance_measurable {X : Type*} [MeasurableSpace X]
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ) (hp : Measurable p) :
    Measurable (Definitions.selectedGamma binaryGammaSlice p) ∧
    Measurable (Definitions.selectedAlpha binaryAlphaSlice p q) := by
  have h0 := hp.comp (measurable_id.prodMk (measurable_const : Measurable (fun _ : X × Bool => false)))
  have h1 := hp.comp (measurable_id.prodMk (measurable_const : Measurable (fun _ : X × Bool => true)))
  have hff : Measurable (fun z : X × Bool => p ((z.1,false),false)) := hp.comp ((measurable_fst.prodMk measurable_const).prodMk (measurable_const : Measurable (fun _ : X × Bool => false)))
  have hft : Measurable (fun z : X × Bool => p ((z.1,false),true)) := hp.comp ((measurable_fst.prodMk measurable_const).prodMk (measurable_const : Measurable (fun _ : X × Bool => true)))
  have htf : Measurable (fun z : X × Bool => p ((z.1,true),false)) := hp.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_const)
  have htt : Measurable (fun z : X × Bool => p ((z.1,true),true)) := hp.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_const)
  have hs : Measurable (fun z : X × Bool => if z.2 then (1 : ℝ) else -1) :=
    (measurable_of_countable (fun d : Bool => if d then (1 : ℝ) else -1)).comp measurable_snd
  exact ⟨h1.div (h0.add h1),(hs.mul (((hff.add hft).add htf).add htt)).div (h0.add h1)⟩

/-- With [almost-everywhere equality of `p` and `p'` under `(μX.prod Measure.count).prod Measure.count`](hyp:heq), [The conclusion gives almost-everywhere equality of `Definitions.selectedGamma binaryGammaSlice p` and `Definitions.selectedGamma binaryGammaSlice p'` under `μX.prod Measure.count` and almost-everywhere equality of `Definitions.selectedAlpha binaryAlphaSlice p q` and `Definitions.selectedAlpha binaryAlphaSlice p' q'` under `μX.prod Measure.count`](goal). -/
lemma binary_nuisance_congr_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (p p' : (X × Bool) × Bool → ℝ) (q q' : X × Bool → ℝ)
    (heq : p =ᵐ[(μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)] p') :
    Definitions.selectedGamma binaryGammaSlice p =ᵐ[μX.prod (Measure.count : Measure Bool)]
      Definitions.selectedGamma binaryGammaSlice p' ∧
    Definitions.selectedAlpha binaryAlphaSlice p q =ᵐ[μX.prod (Measure.count : Measure Bool)]
      Definitions.selectedAlpha binaryAlphaSlice p' q' := by
  have hz := (Measure.ae_ae_of_ae_prod heq).mono fun _ h => Measure.ae_count_iff.mp h
  have hx := (Measure.ae_ae_of_ae_prod hz).mono fun _ h => Measure.ae_count_iff.mp h
  have hAll := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := (Measure.count : Measure Bool))).ae hx
  constructor
  · filter_upwards [hAll] with z hz
    change p (z,true)/(p (z,false)+p (z,true))=p' (z,true)/(p' (z,false)+p' (z,true))
    rw [hz z.2 true,hz z.2 false]
  · filter_upwards [hAll] with z hz
    change (if z.2 then (1 : ℝ) else -1)*
      (p ((z.1,false),false)+p ((z.1,false),true)+p ((z.1,true),false)+p ((z.1,true),true))/
      (p (z,false)+p (z,true)) = _
    simp only [Definitions.selectedAlpha,binaryAlphaSlice]
    rw [hz false false,hz false true,hz true false,hz true true,hz z.2 false,hz z.2 true]

/-- Assume [positivity of `l`](hyp:hl); [the quantified membership requirements `∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX Measure.count Measure.count (binarySliceClass l u) model PQ.1 PQ.2 (p PQ.1) (q PQ.2)`](hyp:hAdAll); [the pointwise identities or nonvanishing requirements `∀ PQ ∈ model, PQ.2 = trainingMarginal PQ.1`](hyp:hNoShift). Then [The binary selected nuisance classes satisfy the owner predicate with the same raw slice selectors](goal).

In notation: `Assumptions.BkOwner1 μX Measure.count Measure.count (binarySliceClass l u) model (fun P => selectedFunctionClass (μX.prod Measure.count) (Definitions.selectedGamma binaryGammaSlice (p P))) (fun P Q => selectedFunctionClass (μX.prod Measure.count) (Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q))) (fun x h => selectedFunctionClass Measure.count (binaryGammaSlice x h)) (fun x h k => selectedFunctionClass Measure.count (binaryAlphaSlice x h k)) binaryGammaSlice binaryAlphaSlice p q`. -/
lemma binary_owner {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (p : ProbabilityMeasure ((X × Bool) × Bool) → (X × Bool) × Bool → ℝ)
    (q : ProbabilityMeasure (X × Bool) → X × Bool → ℝ)
    (hAdAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model PQ.1 PQ.2 (p PQ.1) (q PQ.2))
    (hNoShift : ∀ PQ ∈ model, PQ.2=trainingMarginal PQ.1) :
    Assumptions.BkOwner1 μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model
      (fun P => selectedFunctionClass (μX.prod (Measure.count : Measure Bool)) (Definitions.selectedGamma binaryGammaSlice (p P)))
      (fun P Q => selectedFunctionClass (μX.prod (Measure.count : Measure Bool)) (Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)))
      (fun x h => selectedFunctionClass (Measure.count : Measure Bool) (binaryGammaSlice x h))
      (fun x h k => selectedFunctionClass (Measure.count : Measure Bool) (binaryAlphaSlice x h k))
      binaryGammaSlice binaryAlphaSlice p q := by
  constructor
  · intro P Q praw qraw hRaw
    have hLaw := hAdAll (P,Q) hRaw.1
    have heq : praw =ᵐ[(μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)] p P :=
      (ApplicationDensityComponents.density_rn_toReal_ae _ P praw hRaw.2.1).symm.trans
        (ApplicationDensityComponents.density_rn_toReal_ae _ P (p P) hLaw.2.1)
    have hN := binary_nuisance_congr_ae μX praw (p P) qraw (q Q) heq
    have hMeas := binary_nuisance_measurable praw qraw hRaw.2.1.1
    have hg := (AteRieszComponents.binary_candidate_domain μX l u hl model P Q (p P) (q Q) hLaw).2.2
    have ha := (AteRieszComponents.binary_candidate_riesz_data μX l u hl model P Q (p P) (q Q) hLaw (hNoShift (P,Q) hRaw.1)).2.1
    refine ⟨selected_class_version_of_ae _ _ _ hMeas.1 hg hN.1,
      selected_class_version_of_ae _ _ _ hMeas.2 ha hN.2,?_⟩
    exact ae_of_all _ fun x => ⟨selected_class_version _ _ (measurable_of_countable _) (bool_memLp _),
      selected_class_version _ _ (measurable_of_countable _) (bool_memLp _)⟩
  · intro P Q hLaw
    exact binary_nuisance_measurable (p P) (q Q) hLaw.2.1.1

/-- Assume [selected global and fibre L2 versions for every admissible raw presentation, and measurability at the statistical density choices (`Assumptions.BkOwner1 μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) M model γC αC Γγ Γα valueγ valueα pStat qStat`)](hyp:hOwner). Then [The binary owner property implies the conditional L2 slice-dependence property](goal).

The conclusion in notation is `Assumptions.ConditionalSliceDependence μX Measure.count Measure.count M model γC αC Γγ Γα valueγ valueα`. -/
lemma binary_slice_dependence_of_owner {X : Type*} [MeasurableSpace X]
    (μX : Measure X)
    (M : Set (Bool × Bool → ℝ))
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (γC : ProbabilityMeasure ((X × Bool) × Bool) → Lp ℝ 2 (μX.prod (Measure.count : Measure Bool)))
    (αC : ProbabilityMeasure ((X × Bool) × Bool) → ProbabilityMeasure (X × Bool) → Lp ℝ 2 (μX.prod (Measure.count : Measure Bool)))
    (Γγ : X → (Bool × Bool → ℝ) → Lp ℝ 2 (Measure.count : Measure Bool))
    (Γα : X → (Bool × Bool → ℝ) → (Bool → ℝ) → Lp ℝ 2 (Measure.count : Measure Bool))
    (valueγ : X → (Bool × Bool → ℝ) → Bool → ℝ)
    (valueα : X → (Bool × Bool → ℝ) → (Bool → ℝ) → Bool → ℝ)
    {pStat : ProbabilityMeasure ((X × Bool) × Bool) → (X × Bool) × Bool → ℝ}
    {qStat : ProbabilityMeasure (X × Bool) → X × Bool → ℝ}
    (hOwner : Assumptions.BkOwner1 μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      M model γC αC Γγ Γα valueγ valueα pStat qStat) :
    Assumptions.ConditionalSliceDependence μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      M model γC αC Γγ Γα valueγ valueα := by
  intro P Q p q hAd
  obtain ⟨hG,hA,hSlices⟩ := hOwner P Q p q hAd
  have hg := Measure.ae_ae_of_ae_prod (selectedVersion_ae_eq _ _ hG).symm
  have ha := Measure.ae_ae_of_ae_prod (selectedVersion_ae_eq _ _ hA).symm
  filter_upwards [hSlices,hg,ha] with x hx hgx hax
  refine ⟨hx.1,hx.2,?_,?_⟩
  · have hf := bool_memLp (fun d => (γC P : X × Bool → ℝ) (x,d))
    refine ⟨hf,?_⟩
    exact ((hf.toLp_eq_toLp_iff hx.1.2.choose).mpr hgx).trans hx.1.2.choose_spec
  · have hf := bool_memLp (fun d => (αC P Q : X × Bool → ℝ) (x,d))
    refine ⟨hf,?_⟩
    exact ((hf.toLp_eq_toLp_iff hx.2.2.choose).mpr hax).trans hx.2.2.choose_spec


/-- Assume [`phat` represents the density of `Phat` relative to `(binaryReference μX)`](hyp:hp); [`l` is positive](hyp:hl). Then [The concrete selected binary densities and nuisance classes satisfy both the owner condition for global and slice L2 versions and the conditional-slice dependence condition on the no-shift local binary model](goal). -/
lemma concrete_binary_owner_and_slices {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat) (l u r : ℝ) (hl : 0 < l) :
    let p := binaryPresentation μX Phat phat
    let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
    let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)
    let γC := fun P => selectedFunctionClass (μX.prod (Measure.count : Measure Bool)) (Definitions.selectedGamma binaryGammaSlice (p P))
    let αC := fun P Q => selectedFunctionClass (μX.prod (Measure.count : Measure Bool)) (Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q))
    let Γγ := fun x h => selectedFunctionClass (Measure.count : Measure Bool) (binaryGammaSlice x h)
    let Γα := fun x h k => selectedFunctionClass (Measure.count : Measure Bool) (binaryAlphaSlice x h k)
    Assumptions.BkOwner1 μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model γC αC Γγ Γα binaryGammaSlice binaryAlphaSlice p q ∧
    Assumptions.ConditionalSliceDependence μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model γC αC Γγ Γα binaryGammaSlice binaryAlphaSlice := by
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
  have hOwner := binary_owner μX l u hl model p q hAdAll hNoShift
  exact ⟨hOwner,binary_slice_dependence_of_owner μX _ model _ _ _ _ _ _ hOwner⟩

end Papers.GeneralFunctional.AteOwnerSliceComponents
