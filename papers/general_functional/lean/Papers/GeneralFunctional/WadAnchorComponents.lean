module
public import Papers.GeneralFunctional.Helpers.WeakTargets
public import Papers.GeneralFunctional.EqdAnchorComponents
public import Papers.GeneralFunctional.AteApplicationComponents
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.WadAnchorComponents

/-- Assume [the function `p` of type `(X × ℝ) × Bool → ℝ`](hyp:p); [the evaluation point `o`](hyp:o). Then [Names the same fixed weak interval derivative applied to each raw density dose section without changing the operator](goal). -/
noncomputable def weakDensityDerivative {X : Type*} (p : (X × ℝ) × Bool → ℝ) (o : (X × ℝ) × Bool) : ℝ :=
  weakIntervalDerivative (fun d => p ((o.1.1,d),o.2)) o.1.2

/-- Assume [measurability of `p`](hyp:hp). Then [The original joint density yields a jointly measurable fixed weak dose derivative through an explicit coordinate swap](goal).

The conclusion in notation is `Measurable (WadAnchorComponents.weakDensityDerivative p)`. -/
lemma weak_density_derivative_measurable {X : Type*} [MeasurableSpace X]
    (p : (X × ℝ) × Bool → ℝ) (hp : Measurable p) : Measurable (weakDensityDerivative p) := by
  let F : (X × Bool) × ℝ → ℝ := fun z => p ((z.1.1,z.2),z.1.2)
  have hF : Measurable F := hp.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
  have hRestr : Measurable (fun z : (X × Bool) × Set.Icc (0 : ℝ) 1 => F (z.1,z.2)) :=
    hF.comp (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))
  have hOp := measurable_weakIntervalDerivative_with_param (f := F) hRestr
  let σ : (X × ℝ) × Bool → (X × Bool) × ℝ := fun o => ((o.1.1,o.2),o.1.2)
  have hσ : Measurable σ := (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  have hM := hOp.comp hσ
  have hEq : (fun z : (X × Bool) × ℝ => weakIntervalDerivative (fun t => F (z.1,t)) z.2) ∘ σ=weakDensityDerivative p := by
    funext o
    rfl
  rwa [hEq] at hM

/-- With [a positive treatment-derivative budget and C1 anchor-density sections obeying that bound for `p Cd`](hyp:hd), [The original C1 dose sections satisfy the full original weak test identity with the fixed derivative operator](goal). -/
lemma density_sections_weak {X : Type*} (p : (X × ℝ) × Bool → ℝ) (Cd : ℝ)
    (hd : Assumptions.WadAnchorDensityDerivative p Cd) (x : X) (y : Bool) :
    HasWeakIntervalDerivative (fun d => p ((x,d),y)) (fun d => weakDensityDerivative p ((x,d),y)) :=
  WeakSmoothComponents.c1_operator (hd.2 x y).1

/-- Assume [measurability (`Measurable p`)](hyp:hp); [the WAD anchor dose differentiability and derivative bound (`Assumptions.WadAnchorDensityDerivative p Cd`)](hyp:hd). Then [The fixed weak dose derivative satisfies the original derivative budget almost everywhere under the original continuous reference](goal).

In notation: `∀ᵐ (o : (X × ℝ) × Bool) ∂continuousReference μX, |WadAnchorComponents.weakDensityDerivative p o| ≤ Cd`. -/
lemma weak_density_derivative_bound {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × Bool → ℝ) (hp : Measurable p)
    (Cd : ℝ) (hd : Assumptions.WadAnchorDensityDerivative p Cd) :
    ∀ᵐ o ∂continuousReference μX,|weakDensityDerivative p o| ≤ Cd := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  have hMeas := weak_density_derivative_measurable p hp
  have hIn : ∀ᵐ d ∂intervalReference,d ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hEach (x : X) (y : Bool) : ∀ᵐ d ∂intervalReference,|weakDensityDerivative p ((x,d),y)| ≤ Cd := by
    have hEq := WeakSmoothComponents.c1_operator_ae (hd.2 x y).1
    filter_upwards [hEq,hIn] with d heq hdin
    change |weakIntervalDerivative (fun v => p ((x,v),y)) d| ≤ Cd
    rw [← heq]
    exact (hd.2 x y).2 d hdin
  have hSet : MeasurableSet {z : X × ℝ | ∀ y : Bool,|weakDensityDerivative p (z,y)| ≤ Cd} := by
    have hEq : {z : X × ℝ | ∀ y : Bool,|weakDensityDerivative p (z,y)| ≤ Cd}=
        {z : X × ℝ | |weakDensityDerivative p (z,false)| ≤ Cd} ∩ {z : X × ℝ | |weakDensityDerivative p (z,true)| ≤ Cd} := by
      ext z
      constructor
      · intro h;exact ⟨h false,h true⟩
      · rintro ⟨hf,ht⟩ y;cases y;exact hf;exact ht
    rw [hEq]
    exact (measurableSet_le (hMeas.comp (measurable_id.prodMk measurable_const)).abs measurable_const).inter
      (measurableSet_le (hMeas.comp (measurable_id.prodMk measurable_const)).abs measurable_const)
  have hOuter : ∀ᵐ z ∂μX.prod intervalReference,∀ y : Bool,|weakDensityDerivative p (z,y)| ≤ Cd := by
    apply (Measure.ae_prod_iff_ae_ae hSet).mpr
    exact ae_of_all _ fun x => by
      filter_upwards [hEach x false,hEach x true] with d hf ht
      intro y
      cases y;exact hf;exact ht
  have hLift := (Measure.quasiMeasurePreserving_fst (μ := μX.prod intervalReference) (ν := (Measure.count : Measure Bool))).ae hOuter
  exact hLift.mono fun o ho => ho o.2

/-- Assume [measurability (`Measurable p`)](hyp:hp); [the WAD anchor dose differentiability and derivative bound (`Assumptions.WadAnchorDensityDerivative p Cd`)](hyp:hd). Then [The original anchor derivative assumptions imply the complete original weak density domain with its unchanged derivative budget](goal).

In notation: `WadWeakDomain μX Cd p`. -/
lemma anchor_weak_domain {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × Bool → ℝ) (hp : Measurable p)
    (Cd : ℝ) (hd : Assumptions.WadAnchorDensityDerivative p Cd) : WadWeakDomain μX Cd p := by
  refine ⟨weakDensityDerivative p,weak_density_derivative_measurable p hp,ae_of_all _ (fun x y => density_sections_weak p Cd hd x y),?_⟩
  exact (weak_density_derivative_bound μX p hp Cd hd).mono fun o ho => ho.trans (by linarith [hd.1])

/-- Assume [the positive lower and upper constants `l u` bound `p` almost everywhere under the continuous reference based on `μX`](hyp:hb); [`p` has C1 dose sections with absolute derivative bounded by the positive constant `Cd`](hyp:hd). Then [Original almost-everywhere joint bounds and dose continuity give bounds at every closed-interval dose on one full-measure covariate fiber set](goal). -/
lemma anchor_bounds_fibers {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × Bool → ℝ) (l u Cd : ℝ)
    (hb : Assumptions.WadAnchorDensityBounds μX p l u) (hd : Assumptions.WadAnchorDensityDerivative p Cd) :
    ∀ᵐ x ∂μX,∀ d ∈ Set.Icc (0 : ℝ) 1,∀ y : Bool,l ≤ p ((x,d),y) ∧ p ((x,d),y) ≤ u := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  have hDose := (Measure.ae_ae_of_ae_prod hb.2.2).mono fun _ h => Measure.ae_count_iff.mp h
  have hX := Measure.ae_ae_of_ae_prod hDose
  filter_upwards [hX] with x hx
  intro d hdin y
  exact EqdAnchorComponents.continuous_ae_bounds (hd.2 x y).1.continuousOn l u (hx.mono fun d h => h y) d hdin

/-- With [positive lower and upper bounds containing the WAD anchor density almost everywhere for `μX p l u`](hyp:hb); [a positive treatment-derivative budget and C1 anchor-density sections obeying that bound for `p Cd`](hyp:hd), [The same original raw anchor belongs to the declared smooth slice class almost everywhere in X](goal). -/
lemma anchor_slice_class {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × Bool → ℝ) (l u Cd : ℝ)
    (hb : Assumptions.WadAnchorDensityBounds μX p l u) (hd : Assumptions.WadAnchorDensityDerivative p Cd) :
    ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd := by
  filter_upwards [anchor_bounds_fibers μX p l u Cd hb hd] with x hx
  refine ⟨fun y => (hd.2 x y).1,?_⟩
  intro d hdin y
  have hB := hx d hdin y
  exact ⟨by linarith [hB.1,hb.1],by linarith [hB.2,hb.2.1],(hd.2 x y).2 d hdin |>.trans (by linarith [hd.1])⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint anchor_good_set in WadAnchorComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [the WAD anchor density lower and upper bounds (`Assumptions.WadAnchorDensityBounds μX p l u`)](hyp:hb); [the WAD anchor dose differentiability and derivative bound (`Assumptions.WadAnchorDensityDerivative p Cd`)](hyp:hd). Then [Chooses a measurable full-measure covariate set with all dose bounds while retaining arbitrary exceptional raw anchor fibers](goal).

In notation: `∃ s, MeasurableSet s ∧ (∀ᵐ (x : X) ∂μX, x ∈ s) ∧ ∀ x ∈ s, ∀ d ∈ Set.Icc 0 1, ∀ (y : Bool), l ≤ p ((x, d), y) ∧ p ((x, d), y) ≤ u`. -/
lemma anchor_good_set {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × Bool → ℝ) (l u Cd : ℝ)
    (hb : Assumptions.WadAnchorDensityBounds μX p l u) (hd : Assumptions.WadAnchorDensityDerivative p Cd) :
    ∃ s : Set X,MeasurableSet s ∧ (∀ᵐ x ∂μX,x ∈ s) ∧
      ∀ x ∈ s,∀ d ∈ Set.Icc (0 : ℝ) 1,∀ y : Bool,l ≤ p ((x,d),y) ∧ p ((x,d),y) ≤ u :=
  EqdAnchorComponents.measurable_good_subset μX _ (anchor_bounds_fibers μX p l u Cd hb hd)

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) Phat p`](hyp:hp), and [positive lower and upper anchor-density bounds holding almost everywhere under the continuous-dose binary-outcome reference (`Assumptions.WadAnchorDensityBounds μX p l u`)](hyp:hb), and [positive dose-derivative budget, C1 dose sections, and the stated within-derivative cap at every covariate and outcome (`Assumptions.WadAnchorDensityDerivative p Cd`)](hyp:hd). Then [The original represented anchor belongs to the full original weak local law class without replacing its density presentation](goal).

The conclusion in notation is `Phat ∈ applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) p r (l / 2) (2 * u)`. -/
lemma anchor_in_laws {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (p : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat p) (l u Cd r : ℝ)
    (hb : Assumptions.WadAnchorDensityBounds μX p l u) (hd : Assumptions.WadAnchorDensityDerivative p Cd) :
    Phat ∈ applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) p r (l/2) (2*u) := by
  refine ⟨p,hp,anchor_weak_domain μX p hp.1 Cd hd,?_,?_⟩
  · change eLpNorm (fun o => p o-p o) ⊤ _ ≤ _
    simp only [sub_self]
    change eLpNorm (0 : ((X × ℝ) × Bool) → ℝ) ⊤ _ ≤ _
    rw [eLpNorm_zero]
    exact bot_le
  · exact hb.2.2.mono fun o ho => ⟨by linarith [ho.1,hb.1],by linarith [ho.2,hb.2.1]⟩


/-- With [`phat` representing the density of `Phat` relative to `(continuousReference μX)`](hyp:hAnchor); [a measurable treatment derivative satisfying the genuine weak derivative identity on almost every covariate fibre for each outcome and the joint-reference bound 2*Cd for `μX Cd phat`](hyp:hAnchorWeak); [membership of `P` in `applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l / 2) (2 * u)`](hyp:hP), [Every original weak local candidate has the actual anchored selected weak presentation,representation,density-distance and local density bounds](goal). -/
lemma selected_candidate {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hAnchor : RepresentsDensity (continuousReference μX) Phat phat) (Cd : ℝ) (hAnchorWeak : WadWeakDomain μX Cd phat)
    (r l u : ℝ) (P : ProbabilityMeasure ((X × ℝ) × Bool))
    (hP : P ∈ applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l/2) (2*u)) :
    let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat P
    RepresentsDensity (continuousReference μX) P p ∧ WadWeakDomain μX Cd p ∧
      densityDistance (continuousReference μX) p phat ≤ ENNReal.ofReal r ∧
      ∀ᵐ o ∂continuousReference μX,l/2 ≤ p o ∧ p o ≤ 2*u := by
  classical
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  let : SigmaFinite (continuousReference μX) := by dsimp only [continuousReference];infer_instance
  dsimp only
  let μ := continuousReference μX
  let regular := WadWeakDomain μX Cd
  let p := anchoredApplicationDensity μ regular Phat phat P
  obtain ⟨p₀,hRep,hWeak,hDist,hBounds⟩ := hP
  have hAE : p =ᵐ[μ] p₀ := AteApplicationComponents.anchored_application_density_ae μ regular Phat phat hAnchor P p₀ hRep
  have hWeakSel : regular p := by
    by_cases hSelf : P=Phat
    · subst P
      simpa [p,regular,anchoredApplicationDensity] using hAnchorWeak
    · have hExists : ∃ q,RepresentsDensity μ P q ∧ regular q := ⟨p₀,hRep,hWeak⟩
      dsimp only [p,anchoredApplicationDensity]
      rw [if_neg hSelf,applicationDensity,dif_pos hExists]
      exact (Classical.choose_spec hExists).2
  refine ⟨AteApplicationComponents.anchored_application_density_represents μ regular Phat phat hAnchor P p₀ hRep,hWeakSel,?_,?_⟩
  · have hEq : (fun o => p o-phat o) =ᵐ[μ] (fun o => p₀ o-phat o) := hAE.sub (EventuallyEq.rfl : phat =ᵐ[μ] phat)
    exact (eLpNorm_congr_ae hEq).trans_le hDist
  · filter_upwards [hAE,hBounds] with o ho hb
    change l/2 ≤ p o ∧ p o ≤ 2*u
    rw [show p o=p₀ o from ho]
    exact hb

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) P p`)](hyp:hp). Then [Every represented continuous-dose binary law has absolutely integrable joint conditional sections almost everywhere in X](goal).

In notation: `∀ᵐ (x : X) ∂μX, Integrable (fun dy => p ((x, dy.1), dy.2)) (intervalReference.prod Measure.count)`. -/
lemma joint_slice_integrable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (p : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p) :
    ∀ᵐ x ∂μX,Integrable (fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) (intervalReference.prod (Measure.count : Measure Bool)) := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  have hI := DensityPresentationComponents.represented_density_integrable (continuousReference μX) P p hp
  have hNorm : Integrable (fun z : X × ℝ => ∫ y : Bool,‖p (z,y)‖ ∂Measure.count) (μX.prod intervalReference) := hI.norm.integral_prod_left
  filter_upwards [hNorm.prod_right_ae] with x hx
  have hMeas : Measurable (fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) := hp.1.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  exact (integrable_prod_iff hMeas.aestronglyMeasurable).mpr ⟨ae_of_all _ (fun _ => Integrable.of_finite),hx⟩

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hAnchor), and [the specified weak-dose density domain with its dose derivative budget (`WadWeakDomain μX Cd phat`)](hyp:hAnchorWeak). Then [Every candidate in the original declared smooth model has the complete original admissible joint and actual target-marginal presentations](goal).

The conclusion in notation is `have p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat; have q := applicationDensity (μX.prod intervalReference) fun x => True; have laws := applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l / 2) (2 * u); have smooth := {P | P ∈ laws ∧ ∀ᵐ (x : X) ∂μX, (fun dy => p P ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd}; have model := noShiftLocalModel smooth; ∀ (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ)), (P, Q) ∈ model → Assumptions.AdmissiblePresentation μX intervalReference Measure.count (wadSliceClass l u Cd) model P Q (p P) (q Q)`. -/
lemma candidate_admissible {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hAnchor : RepresentsDensity (continuousReference μX) Phat phat) (Cd : ℝ) (hAnchorWeak : WadWeakDomain μX Cd phat)
    (l u r : ℝ) :
    let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let laws := applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l/2) (2*u)
    let smooth := {P ∈ laws | ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p P ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd}
    let model := noShiftLocalModel smooth
    ∀ P Q,(P,Q) ∈ model → Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model P Q (p P) (q Q) := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  let : SigmaFinite (continuousReference μX) := by dsimp only [continuousReference];infer_instance
  dsimp only
  intro P Q hPQ
  let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
  let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
  have hMember := hPQ
  obtain ⟨hP,hQ⟩ := hPQ
  have hPres := selected_candidate μX Phat phat hAnchor Cd hAnchorWeak r l u P hP.1
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod intervalReference) (Measure.count : Measure Bool) P (p P) hPres.1
  have hQRep : RepresentsDensity (μX.prod intervalReference) Q (q Q) := by
    rw [show Q=trainingMarginal P from hQ]
    exact ApplicationDensityComponents.application_density_represents (μX.prod intervalReference) (fun _ => True) (trainingMarginal P) _ hMarg
  have hPI := joint_slice_integrable μX P (p P) hPres.1
  have hQI := (DensityPresentationComponents.represented_density_integrable (μX.prod intervalReference) Q (q Q) hQRep).prod_right_ae
  refine ⟨hMember,hPres.1,hQRep,?_⟩
  filter_upwards [hP.2,hPI,hQI] with x hM hPInt hQInt
  exact ⟨hM,hPInt,hQInt⟩


/-- Assume [`phat` represents the density of `Phat` relative to `(continuousReference μX)`](hyp:hp); [the positive lower and upper constants `l u` bound `phat` almost everywhere under the continuous reference based on `μX`](hyp:hb); [`phat` has C1 dose sections with absolute derivative bounded by the positive constant `Cd`](hyp:hd). Then [The actual original anchor pair belongs to the declared smooth coupled model with its original raw density unchanged](goal). -/
lemma anchor_smooth_membership {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd r : ℝ)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd) :
    let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let laws := applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l/2) (2*u)
    let smooth := {P ∈ laws | ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p P ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd}
    (Phat,trainingMarginal Phat) ∈ noShiftLocalModel smooth := by
  dsimp only
  refine ⟨⟨anchor_in_laws μX Phat phat hp l u Cd r hb hd,?_⟩,rfl⟩
  have hSelf : anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat Phat=phat := by simp [anchoredApplicationDensity]
  simpa only [hSelf] using anchor_slice_class μX phat l u Cd hb hd

/-- With [`phat` representing the density of `Phat` relative to `(continuousReference μX)`](hyp:hp); [positive lower and upper bounds containing the WAD anchor density almost everywhere for `μX phat l u`](hyp:hb); [a positive treatment-derivative budget and C1 anchor-density sections obeying that bound for `phat Cd`](hyp:hd), [The original source hypotheses imply the complete original smooth-model anchor admissibility predicate](goal). -/
lemma anchor_admissible {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd r : ℝ)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd) :
    let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let laws := applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l/2) (2*u)
    let smooth := {P ∈ laws | ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p P ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd}
    Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd)
      (noShiftLocalModel smooth) Phat (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat)) := by
  have hWeak := anchor_weak_domain μX phat hp.1 Cd hd
  exact candidate_admissible μX Phat phat hp Cd hWeak l u r Phat (trainingMarginal Phat)
    (anchor_smooth_membership μX Phat phat hp l u Cd r hb hd)

/-- Assume [positivity `0 < l`](hyp:hl), and [the identity `(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd`](hyp:hSlice). Then [A declared positive smooth slice has the original C1 continuous outcome regression on the entire closed dose interval](goal).

The conclusion in notation is `ContDiffOn ℝ 1 (continuousRegression p x) (Set.Icc 0 1)`. -/
lemma regression_c1 {X : Type*} (p : (X × ℝ) × Bool → ℝ) (x : X) (l u Cd : ℝ) (hl : 0 < l)
    (hSlice : (fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) :
    ContDiffOn ℝ 1 (continuousRegression p x) (Set.Icc (0 : ℝ) 1) := by
  apply (hSlice.1 true).div ((hSlice.1 false).add (hSlice.1 true))
  intro d hdin
  have hf := (hSlice.2 d hdin false).1
  have ht := (hSlice.2 d hdin true).1
  exact ne_of_gt (by linarith : 0 < p ((x,d),false)+p ((x,d),true))

/-- Assume [`f` is C`1` on `(Set.Icc (0 : ℝ) 1)` over `ℝ`](hyp:hf). Then [Ordinary and closed-interval derivatives agree almost everywhere for the original C1 interval class](goal). -/
lemma deriv_eq_within_ae {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.Icc (0 : ℝ) 1)) :
    deriv f =ᵐ[intervalReference] derivWithin f (Set.Icc 0 1) := by
  change deriv f =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] derivWithin f (Set.Icc 0 1)
  rw [← restrict_Ioo_eq_restrict_Icc]
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  exact ae_of_all _ fun t ht =>
    ((hf.differentiableOn (by norm_num) t (Set.Ioo_subset_Icc_self ht)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).deriv

/-- With [continuous differentiability of `f` on `(Icc 0 1)`](hyp:hf); [a C1 probability-density weight on the unit interval that vanishes at both endpoints for `ω`](hyp:hω), [The fixed weak regression derivative and original C1 boundary-zero weight satisfy the exact weighted integration-by-parts target identity](goal). -/
lemma weighted_weak_integration_by_parts {f ω : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc (0 : ℝ) 1)) (hω : WadWeight ω) :
    (∫ d in (0 : ℝ)..1,ω d*weakIntervalDerivative f d)=
      ∫ d in (0 : ℝ)..1,-derivWithin ω (Set.Icc 0 1) d*f d := by
  have hACf : AbsolutelyContinuousOnInterval f 0 1 := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hf
  have hACω : AbsolutelyContinuousOnInterval ω 0 1 := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hω.1
  have hEqf : weakIntervalDerivative f =ᵐ[intervalReference] deriv f :=
    (WeakSmoothComponents.c1_operator_ae hf).symm.trans (deriv_eq_within_ae hf).symm
  have hLeft := ApplicationDensityComponents.interval_integral_eq_of_interval_ae
    ((EventuallyEq.rfl : ω =ᵐ[intervalReference] ω).fun_mul hEqf) 1 (by norm_num)
  have hRight := ApplicationDensityComponents.interval_integral_eq_of_interval_ae
    ((deriv_eq_within_ae hω.1).fun_mul (EventuallyEq.rfl : f =ᵐ[intervalReference] f)) 1 (by norm_num)
  have hIBP : (∫ d in (0 : ℝ)..1,ω d*deriv f d)=-(∫ d in (0 : ℝ)..1,deriv ω d*f d) := by
    simpa only [hω.2.2.1,hω.2.2.2,zero_mul,sub_zero,zero_sub] using hACω.integral_mul_deriv_eq_deriv_mul hACf
  calc
    _ = ∫ d in (0 : ℝ)..1,ω d*deriv f d := hLeft
    _ = -(∫ d in (0 : ℝ)..1,deriv ω d*f d) := hIBP
    _ = -(∫ d in (0 : ℝ)..1,derivWithin ω (Set.Icc 0 1) d*f d) := congrArg Neg.neg hRight
    _ = _ := by
      rw [← intervalIntegral.integral_neg]
      congr 1
      funext d
      ring

end Papers.GeneralFunctional.WadAnchorComponents
