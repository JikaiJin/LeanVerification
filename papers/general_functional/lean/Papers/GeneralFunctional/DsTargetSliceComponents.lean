module
public import Papers.GeneralFunctional.DsRieszComponents
public import Papers.GeneralFunctional.DsOwnerSliceComponents
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
namespace Papers.GeneralFunctional.DsTargetSliceComponents

/-- For [the first known covariate density `f₁` and the second known covariate density `f₂`](hyp:f₁,f₂), [the covariate evaluation point `x`](hyp:x), [the raw singleton-and-outcome training slice `h`](hyp:h), [the ignored raw target slice `_k`](hyp:_k), define [the singleton-slice regression multiplied by the known covariate-density difference f₂ x − f₁ x, independent of the raw target section](goal).

Names the original DS signed regression slice,which ignores the raw target-density section and preserves the original global known-law difference. -/
noncomputable def dsTargetSlice {X : Type*} (f₁ f₂ : X → ℝ)
    (x : X) (h : PUnit × Bool → ℝ) (_k : PUnit → ℝ) : ℝ :=
  dsGammaSlice x h (PUnit.unit : PUnit.{1})*(f₂ x-f₁ x)

/-- Assume [positivity `0 < l`](hyp:hl), and [the density representation `RepresentsDensity μX F₁ f₁`](hyp:hf₁), and [the density representation `RepresentsDensity μX F₂ f₂`](hyp:hf₂), and [one positive constant bounding the absolute values of both known functions everywhere (`Assumptions.DsKnownDensitiesBounded f₁ f₂ CF`)](hyp:hKnown), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool) {h | ∀ o,l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd). Then [Every admitted original raw DS regression has an absolutely integrable signed known-density-weighted slice under the original reference](goal).

The conclusion in notation is `Integrable (fun x => DsTargetSliceComponents.dsTargetSlice f₁ f₂ x (Definitions.ConditionalDensitySlices p q x).1 (Definitions.ConditionalDensitySlices p q x).2) μX`. -/
lemma raw_slice_integrable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u CF : ℝ) (hl : 0 < l)
    (F₁ F₂ : ProbabilityMeasure X) (f₁ f₂ : X → ℝ)
    (hf₁ : RepresentsDensity μX F₁ f₁) (hf₂ : RepresentsDensity μX F₂ f₂)
    (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF)
    (model : Set (ProbabilityMeasure ((X × PUnit) × Bool) × ProbabilityMeasure (X × PUnit)))
    (P : ProbabilityMeasure ((X × PUnit) × Bool)) (Q : ProbabilityMeasure (X × PUnit))
    (p : (X × PUnit) × Bool → ℝ) (q : X × PUnit → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model P Q p q) :
    Integrable (fun x => dsTargetSlice f₁ f₂ x (Definitions.ConditionalDensitySlices p q x).1
      (Definitions.ConditionalDensitySlices p q x).2) μX := by
  have hG := (DsRieszComponents.candidate_gamma_data μX l u hl model P Q p q hAd).2.1
  obtain ⟨_hM,_hW,hI⟩ := DsRieszComponents.candidate_riesz_data μX l u CF hl F₁ F₂ f₁ f₂ hf₁ hf₂ hKnown model P Q p q
    (Definitions.selectedGamma dsGammaSlice p) hAd
  exact (hI (Definitions.selectedGamma dsGammaSlice p) hG).1

/-- With [strict positivity of `l`](hyp:hl); [`f₁` representing the density of `F₁` relative to `μX`](hyp:hf₁); [`f₂` representing the density of `F₂` relative to `μX`](hyp:hf₂); [one positive constant bounding both known densities in absolute value for `f₁ f₂ CF`](hyp:hKnown); [for every `PQ ∈ model`, membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μX Measure.count Measure.count {h | ∀ (o : PUnit.{u_2 + 1} × Bool), l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (p PQ.1) (q PQ.2)`](hyp:hAdAll), [The full original DS TargetSliceIntegral predicate holds for all admissible raw density versions with the original global integral map](goal). -/
lemma target_slice_representation {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u CF : ℝ) (hl : 0 < l)
    (F₁ F₂ : ProbabilityMeasure X) (f₁ f₂ : X → ℝ)
    (hf₁ : RepresentsDensity μX F₁ f₁) (hf₂ : RepresentsDensity μX F₂ f₂)
    (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF)
    (model : Set (ProbabilityMeasure ((X × PUnit) × Bool) × ProbabilityMeasure (X × PUnit)))
    (p : ProbabilityMeasure ((X × PUnit) × Bool) → (X × PUnit) × Bool → ℝ)
    (q : ProbabilityMeasure (X × PUnit) → X × PUnit → ℝ)
    (hAdAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (p PQ.1) (q PQ.2)) :
    Assumptions.TargetSliceIntegral μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model (DsRieszComponents.globalShiftMap μX f₁ f₂)
      (fun P => Definitions.selectedGamma dsGammaSlice (p P)) (dsTargetSlice f₁ f₂) := by
  intro P Q praw qraw hRaw
  have hLaw := hAdAll (P,Q) hRaw.1
  have hI := raw_slice_integrable μX l u CF hl F₁ F₂ f₁ f₂ hf₁ hf₂ hKnown model P Q praw qraw hRaw
  have hpeq : praw =ᵐ[(μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure Bool)] p P :=
    (ApplicationDensityComponents.density_rn_toReal_ae _ P praw hRaw.2.1).symm.trans
      (ApplicationDensityComponents.density_rn_toReal_ae _ P (p P) hLaw.2.1)
  have hG := (DsOwnerSliceComponents.nuisance_congr_ae μX f₁ f₂ praw (p P) qraw (q Q) hpeq).1
  have hGX := (Measure.ae_ae_of_ae_prod hG).mono fun x hx => Measure.ae_count_iff.mp hx PUnit.unit
  refine ⟨hI,?_⟩
  change (∫ z,DsRieszComponents.globalShiftMap μX f₁ f₂ z (Definitions.selectedGamma dsGammaSlice (p P)) ∂(Q : Measure (X × PUnit))) = _
  have hConst : (∫ z,DsRieszComponents.globalShiftMap μX f₁ f₂ z (Definitions.selectedGamma dsGammaSlice (p P)) ∂(Q : Measure (X × PUnit))) =
      ∫ x,Definitions.selectedGamma dsGammaSlice (p P) (x,PUnit.unit)*(f₂ x-f₁ x) ∂μX := by
    simp [DsRieszComponents.globalShiftMap]
  rw [hConst]
  apply integral_congr_ae
  filter_upwards [hGX] with x hx
  change Definitions.selectedGamma dsGammaSlice (p P) (x,PUnit.unit)*(f₂ x-f₁ x) =
    Definitions.selectedGamma dsGammaSlice praw (x,PUnit.unit)*(f₂ x-f₁ x)
  rw [hx]

/-- With [`phat` representing the density of `Phat` relative to `(μX.prod Measure.count)`](hyp:hAnchor); [strict positivity of `l`](hyp:hl); [`f₁` representing the density of `F₁` relative to `μX`](hyp:hf₁); [`f₂` representing the density of `F₂` relative to `μX`](hyp:hf₂), [The actual DsTarget of every member of the original full lifted noShift model equals the original global target functional,including arbitrary anchored null versions](goal). -/
lemma actual_target_agreement {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (Phat : ProbabilityMeasure (X × Bool)) (phat : X × Bool → ℝ)
    (hAnchor : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) Phat phat)
    (r l u : ℝ) (hl : 0 < l)
    (F₁ F₂ : ProbabilityMeasure X) (f₁ f₂ : X → ℝ)
    (hf₁ : RepresentsDensity μX F₁ f₁) (hf₂ : RepresentsDensity μX F₂ f₂) :
    let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure Bool)) (fun _ => True) phat r l u) trainingMarginal
    let p := absentPresentation μX (Measure.count : Measure Bool) (fun _ => True) Phat phat
    ∀ PQ ∈ model,Definitions.DsTarget μX (dropAbsentLaw PQ.1) F₁ F₂ =
      Definitions.CsTargetFunctional (DsRieszComponents.globalShiftMap μX f₁ f₂)
        (fun P => Definitions.selectedGamma dsGammaSlice (p P)) PQ.1 PQ.2 := by
  dsimp only
  intro ⟨P,Q⟩ hPQ
  obtain ⟨R,hR,hP,hQ⟩ := hPQ
  change P=liftAbsentLaw R at hP
  change Q=liftAbsentTarget (trainingMarginal R) at hQ
  subst P
  subst Q
  obtain ⟨ρ,hρ,_hRegular,_hDistance,hBox⟩ := hR
  have hT := DsLawComponents.known_shift_target_representation μX R ρ hρ l u hl hBox F₁ F₂ f₁ f₂ hf₁ hf₂
  have hAE := AteApplicationComponents.anchored_application_density_ae (μX.prod (Measure.count : Measure Bool))
    (fun _ => True) Phat phat hAnchor R ρ hρ
  have hMean := DsLawComponents.binary_mean_congr_ae μX _ ρ hAE
  simp only [Definitions.CsTargetFunctional,DsRieszComponents.globalShiftMap,integral_const,
    probReal_univ,one_smul,AttLawComponents.drop_lift]
  rw [hT.2]
  apply integral_congr_ae
  filter_upwards [hMean] with x hx
  simp only [Definitions.selectedGamma,dsGammaSlice,absentPresentation,AttLawComponents.drop_lift]
  change binaryMean ρ x*(f₂ x-f₁ x) =
    binaryMean (anchoredApplicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) Phat phat R) x*(f₂ x-f₁ x)
  rw [hx]

/-- Assume [`phat` represents the density of `Phat` relative to `(μX.prod (Measure.count : Measure Bool))`](hyp:hAnchor); [`l` is positive](hyp:hl); [`f₁` represents the density of `F₁` relative to `μX`](hyp:hf₁); [`f₂` represents the density of `F₂` relative to `μX`](hyp:hf₂); [`f₁ f₂` have absolute values bounded by the positive constant `CF`](hyp:hKnown). Then [The full original lifted DS model satisfies the complete target slice predicate and actual DsTarget agreement using its original selected presentations and global map](goal). -/
lemma concrete_ds_target_slice_and_agreement {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (Phat : ProbabilityMeasure (X × Bool)) (phat : X × Bool → ℝ)
    (hAnchor : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) Phat phat)
    (r l u CF : ℝ) (hl : 0 < l)
    (F₁ F₂ : ProbabilityMeasure X) (f₁ f₂ : X → ℝ)
    (hf₁ : RepresentsDensity μX F₁ f₁) (hf₂ : RepresentsDensity μX F₂ f₂)
    (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF) :
    let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure Bool)) (fun _ => True) phat r l u) trainingMarginal
    let p := absentPresentation μX (Measure.count : Measure Bool) (fun _ => True) Phat phat
    let γ := fun P => Definitions.selectedGamma dsGammaSlice (p P)
    Assumptions.TargetSliceIntegral μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model (DsRieszComponents.globalShiftMap μX f₁ f₂) γ (dsTargetSlice f₁ f₂) ∧
    ∀ PQ ∈ model,Definitions.DsTarget μX (dropAbsentLaw PQ.1) F₁ F₂ =
      Definitions.CsTargetFunctional (DsRieszComponents.globalShiftMap μX f₁ f₂) γ PQ.1 PQ.2 := by
  dsimp only
  let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure Bool)) (fun _ => True) phat r l u) trainingMarginal
  let p := absentPresentation μX (Measure.count : Measure Bool) (fun _ => True) Phat phat
  let q := applicationDensity (μX.prod (Measure.count : Measure PUnit)) (fun _ => True)
  have hAll : ∀ PQ ∈ model,Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (p PQ.1) (q PQ.2) := by
    intro PQ hPQ
    exact DsRieszComponents.lifted_no_shift_candidate_admissible μX Phat phat hAnchor r l u PQ.1 PQ.2 hPQ
  exact ⟨target_slice_representation μX l u CF hl F₁ F₂ f₁ f₂ hf₁ hf₂ hKnown model p q hAll,
    actual_target_agreement μX Phat phat hAnchor r l u hl F₁ F₂ f₁ f₂ hf₁ hf₂⟩

end Papers.GeneralFunctional.DsTargetSliceComponents
