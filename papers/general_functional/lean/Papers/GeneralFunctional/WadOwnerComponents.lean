module
public import Papers.GeneralFunctional.WadSliceComponents
public import Papers.GeneralFunctional.AteOwnerSliceComponents
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.WadOwnerComponents
open WadSliceComponents

/-- With [strict positivity of `l`](hyp:hl); [nonnegativity of `B`](hyp:hB); [membership of `h` in `wadSliceClass l u Cd`](hyp:hh); [for every `(d : ℝ)`, the bound `|derivWithin ω (Icc 0 1) d| ≤ B`](hyp:hWeight); [membership of `d` in `Icc 0 1`](hyp:hd), [Original dose marginal bounds give one uniform bound on the actual WAD Riesz slice](goal). -/
lemma alpha_slice_bound {X : Type*} (x : X) (h : ℝ × Bool → ℝ) (k ω : ℝ → ℝ)
    (l u Cd B : ℝ) (hl : 0 < l) (hB : 0 ≤ B) (hh : h ∈ wadSliceClass l u Cd)
    (hWeight : ∀ d, |derivWithin ω (Set.Icc 0 1) d| ≤ B)
    (d : ℝ) (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    |wadAlphaSlice ω x h k d| ≤ B*(4*u)/l := by
  have hm := slice_marginal_bounds h l u Cd hh d hd
  have hi := slice_marginal_integral_bounds h l u Cd hh
  have hmpos : 0 < h (d,false)+h (d,true) := hl.trans_le hm.1
  have hipos : 0 < ∫ v in (0 : ℝ)..1,h (v,false)+h (v,true) := hl.trans_le hi.1
  have hu : 0 ≤ u := by linarith [hi.1,hi.2]
  rw [wadAlphaSlice,abs_div,abs_mul,abs_neg,abs_of_pos hipos,abs_of_pos hmpos]
  apply (div_le_iff₀ hmpos).mpr
  calc
    _ ≤ B*(4*u) := mul_le_mul (hWeight d) hi.2 hipos.le hB
    _ = (B*(4*u)/l)*l := by field_simp
    _ ≤ (B*(4*u)/l)*(h (d,false)+h (d,true)) := mul_le_mul_of_nonneg_left hm.1 (by positivity)

/-- With [measurability of `p`](hyp:hp); [a C1 probability-density weight on the unit interval that vanishes at both endpoints for `ω`](hyp:hω), [The actual raw WAD nuisances are jointly measurable from the supplied joint density](goal). -/
lemma nuisance_measurable {X : Type*} [MeasurableSpace X]
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ) (hp : Measurable p)
    (ω : ℝ → ℝ) (hω : WadWeight ω) :
    Measurable (Definitions.selectedGamma continuousGammaSlice p) ∧
    Measurable (Definitions.selectedAlpha (wadAlphaSlice ω) p q) := by
  have hm : Measurable (fun z : X × ℝ => p (z,false)+p (z,true)) :=
    (hp.comp (measurable_id.prodMk measurable_const)).add (hp.comp (measurable_id.prodMk measurable_const))
  have hInt := WeakIntervalComponents.measurable_interval_integral
    (fun z : X × ℝ => p (z,false)+p (z,true)) hm
    (fun _ => 0) (fun _ => 1) measurable_const measurable_const (fun _ => by norm_num)
  exact ⟨WadTargetComponents.regression_measurable p hp,
    (((WadTargetComponents.weight_derivative_measurable ω hω).comp measurable_snd).neg.mul
      (hInt.comp measurable_fst)).div hm⟩

/-- Assume [positivity of `l`](hyp:hl); [nonnegativity of `B`](hyp:hB); [the quantified bounds `∀ (d : ℝ), |derivWithin ω (Set.Icc 0 1) d| ≤ B`](hyp:hWeight); [almost-everywhere fibre membership `∀ᵐ (x : X) ∂μX, (fun dy => p ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd`](hyp:hSlice). Then [On the full reference measure the original raw nuisances satisfy uniform almost-everywhere bounds from the original smooth fibres](goal).

In notation: `(∀ᵐ (z : X × ℝ) ∂μX.prod intervalReference, |Definitions.selectedGamma continuousGammaSlice p z| ≤ 1) ∧ ∀ᵐ (z : X × ℝ) ∂μX.prod intervalReference, |Definitions.selectedAlpha (wadAlphaSlice ω) p q z| ≤ B * (4 * u) / l`. -/
lemma nuisance_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (l u Cd B : ℝ) (hl : 0 < l) (hB : 0 ≤ B) (ω : ℝ → ℝ)
    (hWeight : ∀ d, |derivWithin ω (Set.Icc 0 1) d| ≤ B)
    (hSlice : ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) :
    (∀ᵐ z ∂μX.prod intervalReference, |Definitions.selectedGamma continuousGammaSlice p z| ≤ 1) ∧
    (∀ᵐ z ∂μX.prod intervalReference, |Definitions.selectedAlpha (wadAlphaSlice ω) p q z| ≤ B*(4*u)/l) := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  have hx := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae hSlice
  have hd := (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).ae
    (ae_restrict_mem measurableSet_Icc : ∀ᵐ d ∂intervalReference,d ∈ Set.Icc (0 : ℝ) 1)
  constructor
  · filter_upwards [hx,hd] with z hz hdin
    have hr := gamma_slice_range z.1 _ l u Cd hl hz z.2 hdin
    change |continuousGammaSlice z.1 (fun dy : ℝ × Bool => p ((z.1,dy.1),dy.2)) z.2| ≤ 1
    rw [abs_of_nonneg hr.1]
    exact hr.2
  · filter_upwards [hx,hd] with z hz hdin
    exact alpha_slice_bound z.1 _ (fun d => q (z.1,d)) ω l u Cd B hl hB hz hWeight z.2 hdin

/-- Assume [`p` is measurable](hyp:hp); [`l` is positive](hyp:hl); [`ω` is a C1 unit-interval density vanishing at both endpoints](hyp:hω); [for almost every `x ∂μX`, `(fun dy : ℝ × Bool => p ((x,dy.1),dy.2))` belongs to `wadSliceClass l u Cd`](hyp:hSlice). Then [Both actual raw WAD nuisance functions belong to the global reference L2 spaces on every original smooth presentation](goal). -/
lemma nuisance_memLp {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : Measurable p) (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (hSlice : ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) :
    MemLp (Definitions.selectedGamma continuousGammaSlice p) 2 (μX.prod intervalReference) ∧
    MemLp (Definitions.selectedAlpha (wadAlphaSlice ω) p q) 2 (μX.prod intervalReference) := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  obtain ⟨B,hB,hWeight⟩ := WadTargetComponents.weight_derivative_bound ω hω
  have hm := nuisance_measurable p q hp ω hω
  have hb := nuisance_bounds μX p q l u Cd B hl hB.le ω hWeight hSlice
  exact ⟨MemLp.of_bound hm.1.aestronglyMeasurable 1 (by simpa only [Real.norm_eq_abs] using hb.1),
    MemLp.of_bound hm.2.aestronglyMeasurable (B*(4*u)/l) (by simpa only [Real.norm_eq_abs] using hb.2)⟩

/-- Assume [almost-everywhere equality `p =ᵐ[continuousReference μX] p'`](hyp:heq). Then [Reference-almost-everywhere equality of raw training densities preserves both actual WAD nuisance versions,with no condition on target density versions](goal).

The conclusion in notation is `Definitions.selectedGamma continuousGammaSlice p =ᵐ[μX.prod intervalReference] Definitions.selectedGamma continuousGammaSlice p' ∧ Definitions.selectedAlpha (wadAlphaSlice ω) p q =ᵐ[μX.prod intervalReference] Definitions.selectedAlpha (wadAlphaSlice ω) p' q'`. -/
lemma nuisance_congr_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (p p' : (X × ℝ) × Bool → ℝ) (q q' : X × ℝ → ℝ) (ω : ℝ → ℝ)
    (heq : p =ᵐ[continuousReference μX] p') :
    Definitions.selectedGamma continuousGammaSlice p =ᵐ[μX.prod intervalReference]
      Definitions.selectedGamma continuousGammaSlice p' ∧
    Definitions.selectedAlpha (wadAlphaSlice ω) p q =ᵐ[μX.prod intervalReference]
      Definitions.selectedAlpha (wadAlphaSlice ω) p' q' := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  have hz := (Measure.ae_ae_of_ae_prod heq).mono fun _ h => Measure.ae_count_iff.mp h
  have hx := Measure.ae_ae_of_ae_prod hz
  have hInt : ∀ᵐ x ∂μX,
      (∫ d in (0 : ℝ)..1,p ((x,d),false)+p ((x,d),true))=
      ∫ d in (0 : ℝ)..1,p' ((x,d),false)+p' ((x,d),true) := by
    filter_upwards [hx] with x hx
    apply ApplicationDensityComponents.interval_integral_eq_of_interval_ae _ 1 (by norm_num)
    exact hx.mono fun d hd => by dsimp only; rw [hd false,hd true]
  have hIntZ := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae hInt
  constructor
  · filter_upwards [hz] with z h
    change p (z,true)/(p (z,false)+p (z,true))=p' (z,true)/(p' (z,false)+p' (z,true))
    rw [h false,h true]
  · filter_upwards [hz,hIntZ] with z h hi
    change -derivWithin ω (Set.Icc 0 1) z.2*(∫ d in (0 : ℝ)..1,p ((z.1,d),false)+p ((z.1,d),true))/(p (z,false)+p (z,true)) = _
    change _ = -derivWithin ω (Set.Icc 0 1) z.2*(∫ d in (0 : ℝ)..1,p' ((z.1,d),false)+p' ((z.1,d),true))/(p' (z,false)+p' (z,true))
    rw [h false,h true,hi]

/-- Assume [positivity of `l`](hyp:hl); [continuous differentiability of the weight on the unit interval, unit-interval density normalization, and zero endpoint values (`WadWeight ω`)](hyp:hω); [the quantified membership requirements `∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX intervalReference Measure.count (wadSliceClass l u Cd) model PQ.1 PQ.2 (p PQ.1) (q PQ.2)`](hyp:hAdAll). Then [The original WAD owner predicate holds on every admitted raw presentation with the unchanged statistical classes and value maps](goal).

In notation: `Assumptions.BkOwner1 μX intervalReference Measure.count (wadSliceClass l u Cd) model (fun P => selectedFunctionClass (μX.prod intervalReference) (Definitions.selectedGamma continuousGammaSlice (p P))) (fun P Q => selectedFunctionClass (μX.prod intervalReference) (Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q))) (fun x h => selectedFunctionClass intervalReference (continuousGammaSlice x h)) (fun x h k => selectedFunctionClass intervalReference (wadAlphaSlice ω x h k)) continuousGammaSlice (wadAlphaSlice ω) p q`. -/
lemma owner {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l)
    (ω : ℝ → ℝ) (hω : WadWeight ω)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (p : ProbabilityMeasure ((X × ℝ) × Bool) → (X × ℝ) × Bool → ℝ)
    (q : ProbabilityMeasure (X × ℝ) → X × ℝ → ℝ)
    (hAdAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX intervalReference
      (Measure.count : Measure Bool) (wadSliceClass l u Cd) model PQ.1 PQ.2 (p PQ.1) (q PQ.2)) :
    Assumptions.BkOwner1 μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model
      (fun P => selectedFunctionClass (μX.prod intervalReference) (Definitions.selectedGamma continuousGammaSlice (p P)))
      (fun P Q => selectedFunctionClass (μX.prod intervalReference) (Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)))
      (fun x h => selectedFunctionClass intervalReference (continuousGammaSlice x h))
      (fun x h k => selectedFunctionClass intervalReference (wadAlphaSlice ω x h k))
      continuousGammaSlice (wadAlphaSlice ω) p q := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  constructor
  · intro P Q praw qraw hRaw
    have hLaw := hAdAll (P,Q) hRaw.1
    have heq : praw =ᵐ[continuousReference μX] p P :=
      (ApplicationDensityComponents.density_rn_toReal_ae _ P praw hRaw.2.1).symm.trans
        (ApplicationDensityComponents.density_rn_toReal_ae _ P (p P) hLaw.2.1)
    have hN := nuisance_congr_ae μX praw (p P) qraw (q Q) ω heq
    have hMeas := nuisance_measurable praw qraw hRaw.2.1.1 ω hω
    have hLp := nuisance_memLp μX (p P) (q Q) hLaw.2.1.1 l u Cd hl ω hω
      (hLaw.2.2.2.mono fun _ hx => hx.1)
    refine ⟨AteOwnerSliceComponents.selected_class_version_of_ae _ _ _ hMeas.1 hLp.1 hN.1,
      AteOwnerSliceComponents.selected_class_version_of_ae _ _ _ hMeas.2 hLp.2 hN.2,?_⟩
    filter_upwards [hRaw.2.2.2] with x hx
    exact selected_slice_versions x _ (fun d => qraw (x,d)) ω l u Cd hl hx.1
      (hRaw.2.1.1.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)) hω
  · intro P Q hLaw
    exact nuisance_measurable (p P) (q Q) hLaw.2.1.1 ω hω

/-- Assume [selected global and fibre L2 versions for every admissible raw presentation, and measurability at the statistical density choices (`Assumptions.BkOwner1 μX intervalReference μW M model γC αC Γγ Γα valueγ valueα pStat qStat`)](hyp:hOwner). Then [For a continuous dose coordinate the complete owner predicate implies the original almost-everywhere conditional L2 slice factorization](goal).

The conclusion in notation is `Assumptions.ConditionalSliceDependence μX intervalReference μW M model γC αC Γγ Γα valueγ valueα`. -/
lemma slice_dependence_of_owner {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    (μX : Measure X) (μW : Measure W)
    (M : Set (ℝ × W → ℝ))
    (model : Set (ProbabilityMeasure ((X × ℝ) × W) × ProbabilityMeasure (X × ℝ)))
    (γC : ProbabilityMeasure ((X × ℝ) × W) → Lp ℝ 2 (μX.prod intervalReference))
    (αC : ProbabilityMeasure ((X × ℝ) × W) → ProbabilityMeasure (X × ℝ) → Lp ℝ 2 (μX.prod intervalReference))
    (Γγ : X → (ℝ × W → ℝ) → Lp ℝ 2 intervalReference)
    (Γα : X → (ℝ × W → ℝ) → (ℝ → ℝ) → Lp ℝ 2 intervalReference)
    (valueγ : X → (ℝ × W → ℝ) → ℝ → ℝ)
    (valueα : X → (ℝ × W → ℝ) → (ℝ → ℝ) → ℝ → ℝ)
    {pStat : ProbabilityMeasure ((X × ℝ) × W) → (X × ℝ) × W → ℝ}
    {qStat : ProbabilityMeasure (X × ℝ) → X × ℝ → ℝ}
    (hOwner : Assumptions.BkOwner1 μX intervalReference μW M model γC αC Γγ Γα valueγ valueα pStat qStat) :
    Assumptions.ConditionalSliceDependence μX intervalReference μW M model γC αC Γγ Γα valueγ valueα := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  intro P Q p q hAd
  obtain ⟨hG,hA,hSlices⟩ := hOwner P Q p q hAd
  have hg := Measure.ae_ae_of_ae_prod (selectedVersion_ae_eq _ _ hG).symm
  have ha := Measure.ae_ae_of_ae_prod (selectedVersion_ae_eq _ _ hA).symm
  filter_upwards [hSlices,hg,ha] with x hx hgx hax
  refine ⟨hx.1,hx.2,?_,?_⟩
  · have hf := hx.1.2.choose.ae_eq (Filter.EventuallyEq.symm hgx)
    refine ⟨hf,?_⟩
    exact ((hf.toLp_eq_toLp_iff hx.1.2.choose).mpr hgx).trans hx.1.2.choose_spec
  · have hf := hx.2.2.choose.ae_eq (Filter.EventuallyEq.symm hax)
    refine ⟨hf,?_⟩
    exact ((hf.toLp_eq_toLp_iff hx.2.2.choose).mpr hax).trans hx.2.2.choose_spec

-- keep: Currently unused saved-checkpoint/API compatibility endpoint concrete_owner_and_slice in WadOwnerComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [`phat` represents the density of `Phat` relative to `(continuousReference μX)`](hyp:hp); [the positive lower and upper constants `l u` bound `phat` almost everywhere under the continuous reference based on `μX`](hyp:hb); [`phat` has C1 dose sections with absolute derivative bounded by the positive constant `Cd`](hyp:hd); [`ω` is a C1 unit-interval density vanishing at both endpoints](hyp:hω). Then [Every candidate in the complete original WAD smooth coupled model satisfies both original owner and conditional-slice predicates](goal). -/
lemma concrete_owner_and_slice {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd r : ℝ)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (ω : ℝ → ℝ) (hω : WadWeight ω) :
    let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let laws := applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l/2) (2*u)
    let smooth := {P ∈ laws | ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p P ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd}
    let model := noShiftLocalModel smooth
    let γC := fun P => selectedFunctionClass (μX.prod intervalReference) (Definitions.selectedGamma continuousGammaSlice (p P))
    let αC := fun P Q => selectedFunctionClass (μX.prod intervalReference) (Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q))
    let Γγ := fun x h => selectedFunctionClass intervalReference (continuousGammaSlice x h)
    let Γα := fun x h k => selectedFunctionClass intervalReference (wadAlphaSlice ω x h k)
    Assumptions.BkOwner1 μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model γC αC Γγ Γα continuousGammaSlice (wadAlphaSlice ω) p q ∧
    Assumptions.ConditionalSliceDependence μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model γC αC Γγ Γα continuousGammaSlice (wadAlphaSlice ω) := by
  dsimp only
  have hWeak := WadAnchorComponents.anchor_weak_domain μX phat hp.1 Cd hd
  have hAll := WadAnchorComponents.candidate_admissible μX Phat phat hp Cd hWeak l u r
  have hOwner := owner μX l u Cd hb.1 ω hω _ _ _ (fun PQ hPQ => hAll PQ.1 PQ.2 hPQ)
  exact ⟨hOwner,slice_dependence_of_owner μX (Measure.count : Measure Bool) _ _ _ _ _ _ _ _ hOwner⟩
end Papers.GeneralFunctional.WadOwnerComponents
