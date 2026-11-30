module

public import Papers.GeneralFunctional.AttLawComponents
public import Papers.GeneralFunctional.Case1HellingerComponents
public import Papers.GeneralFunctional.AteApplicationComponents
public import Papers.GeneralFunctional.AttTargetDensityComponents

public section
open MeasureTheory
namespace Papers.GeneralFunctional.AttPresentationComponents

/-- [Adding a singleton coordinate pushes the original covariate reference to its exact product with singleton counting measure](goal). -/
lemma target_reference {X : Type*} [MeasurableSpace X] (μX : Measure X) [SFinite μX] :
    μX.map (fun x => (x,PUnit.unit)) = μX.prod (Measure.count : Measure PUnit) := by
  rw [Subsingleton.count_eq_dirac PUnit.unit,Measure.prod_dirac]

/-- [Adding the unused singleton coordinate transports the original joint reference to the exact framework joint reference](goal). -/
lemma joint_reference {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    (μX : Measure X) (μW : Measure W) [SFinite μX] [SFinite μW] :
    (μX.prod μW).map (fun o => ((o.1,PUnit.unit),o.2)) =
      (μX.prod (Measure.count : Measure PUnit)).prod μW := by
  change (μX.prod μW).map (Prod.map (fun x => (x,PUnit.unit)) id) = _
  have hm : Measurable (fun x : X => (x,PUnit.unit)) := measurable_id.prodMk measurable_const
  rw [← Measure.map_prod_map μX μW hm measurable_id,
    Measure.map_id,target_reference]

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity μX Q q`)](hyp:hq). Then [Transports every original represented target density through its actual singleton probability lift without fixing raw null versions](goal).

In notation: `RepresentsDensity (μX.prod Measure.count) (liftAbsentTarget Q) fun z => q z.1`. -/
lemma target_density_lift {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [SFinite μX] (Q : ProbabilityMeasure X) (q : X → ℝ)
    (hq : RepresentsDensity μX Q q) :
    RepresentsDensity (μX.prod (Measure.count : Measure PUnit)) (liftAbsentTarget Q)
      (fun z => q z.1) := by
  let e : X ≃ᵐ X × PUnit := (MeasurableEquiv.prodPUnit (α := X)).symm
  have h := Case1HellingerComponents.raw_density_map_equiv μX Q q hq e
  change RepresentsDensity (μX.map (fun x => (x,PUnit.unit))) (liftAbsentTarget Q) (fun z => q z.1) at h
  rw [target_reference] at h
  exact h

/-- Assume [the density representation `RepresentsDensity (μX.prod μW) P p`](hyp:hp). Then [Transports every original represented joint density through its actual singleton observation lift](goal).

The conclusion in notation is `RepresentsDensity ((μX.prod Measure.count).prod μW) (liftAbsentLaw P) fun o => p (o.1.1, o.2)`. -/
lemma joint_density_lift {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    (μX : Measure X) (μW : Measure W) [SFinite μX] [SFinite μW]
    (P : ProbabilityMeasure (X × W)) (p : X × W → ℝ)
    (hp : RepresentsDensity (μX.prod μW) P p) :
    RepresentsDensity ((μX.prod (Measure.count : Measure PUnit)).prod μW) (liftAbsentLaw P)
      (fun o => p (o.1.1,o.2)) := by
  let e : X × W ≃ᵐ (X × PUnit) × W :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.prodPUnit (α := X)).symm (MeasurableEquiv.refl W)
  have h := Case1HellingerComponents.raw_density_map_equiv (μX.prod μW) P p hp e
  change RepresentsDensity ((μX.prod μW).map (fun o => ((o.1,PUnit.unit),o.2)))
    (liftAbsentLaw P) (fun o => p (o.1.1,o.2)) at h
  rw [joint_reference] at h
  exact h

/-- Assume [`phat` represents the density of `Phat` relative to `(μX.prod μW)`](hyp:hAnchor); [`p` represents the density of `P` relative to `(μX.prod μW)`](hyp:hp). Then [The original anchored absentPresentation selector represents each lifted candidate law with the unchanged anchor convention](goal). -/
lemma absent_presentation_represents {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    (μX : Measure X) (μW : Measure W) [SigmaFinite μX] [SigmaFinite μW]
    (regular : (X × W → ℝ) → Prop)
    (Phat : ProbabilityMeasure (X × W)) (phat : X × W → ℝ)
    (hAnchor : RepresentsDensity (μX.prod μW) Phat phat)
    (P : ProbabilityMeasure (X × W)) (p : X × W → ℝ)
    (hp : RepresentsDensity (μX.prod μW) P p) :
    RepresentsDensity ((μX.prod (Measure.count : Measure PUnit)).prod μW) (liftAbsentLaw P)
      (absentPresentation μX μW regular Phat phat (liftAbsentLaw P)) := by
  have hBase := AteApplicationComponents.anchored_application_density_represents (μX.prod μW)
    regular Phat phat hAnchor P p hp
  have hLift := joint_density_lift μX μW P _ hBase
  change RepresentsDensity ((μX.prod (Measure.count : Measure PUnit)).prod μW) (liftAbsentLaw P)
    (fun o => anchoredApplicationDensity (μX.prod μW) regular Phat phat (dropAbsentLaw (liftAbsentLaw P)) (o.1.1,o.2))
  rw [AttLawComponents.drop_lift]
  exact hLift

/-- Assume [`q` represents the density of `Q` relative to `μX`](hyp:hq). Then [The original lifted target density selector represents the actual lifted target probability law](goal). -/
lemma selected_target_lift_represents {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [SigmaFinite μX]
    (Q : ProbabilityMeasure X) (q : X → ℝ) (hq : RepresentsDensity μX Q q) :
    RepresentsDensity (μX.prod absentReference) (liftAbsentTarget Q)
      (applicationDensity (μX.prod absentReference) (fun _ => True) (liftAbsentTarget Q)) := by
  let : SigmaFinite absentReference := by unfold absentReference;infer_instance
  exact ApplicationDensityComponents.application_density_represents _ (fun _ => True) _ _
    (target_density_lift μX Q q hq)

/-- With [`q` representing the density of `Q` relative to `μX`](hyp:hq), [The original lifted target density selector agrees reference almost everywhere with the corresponding original raw target density](goal). -/
lemma selected_target_lift_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [SigmaFinite μX]
    (Q : ProbabilityMeasure X) (q : X → ℝ) (hq : RepresentsDensity μX Q q) :
    applicationDensity (μX.prod absentReference) (fun _ => True) (liftAbsentTarget Q) =ᵐ[μX.prod absentReference]
      (fun z => q z.1) := by
  let : SigmaFinite absentReference := by unfold absentReference;infer_instance
  exact ApplicationDensityComponents.application_density_ae _ (fun _ => True) _ _
    (target_density_lift μX Q q hq)

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod Measure.count) Phat phat`)](hyp:hAnchor); [positivity of `l`](hyp:hl); [membership `(P, Q) ∈ absentModel (applicationLawClass (μX.prod Measure.count) (fun x => True) phat r l u) attTargetLaw`](hyp:hPQ). Then [Every member of the original full lifted ATT model supplies the complete original admissible presentation with its actual prescribed target law](goal).

In notation: `Assumptions.AdmissiblePresentation μX absentReference Measure.count {h | ∀ (o : PUnit.{u_2 + 1} × Bool × Bool), l ≤ h o ∧ h o ≤ u} (absentModel (applicationLawClass (μX.prod Measure.count) (fun x => True) phat r l u) attTargetLaw) P Q (absentPresentation μX Measure.count (fun x => True) Phat phat P) (applicationDensity (μX.prod absentReference) (fun x => True) Q)`. -/
lemma att_lifted_candidate_admissible {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hAnchor : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat phat)
    (r l u : ℝ) (hl : 0 < l)
    (P : ProbabilityMeasure ((X × PUnit) × (Bool × Bool))) (Q : ProbabilityMeasure (X × PUnit))
    (hPQ : (P,Q) ∈ absentModel
      (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) phat r l u) attTargetLaw) :
    Assumptions.AdmissiblePresentation μX absentReference (Measure.count : Measure (Bool × Bool))
      {h | ∀ o, l ≤ h o ∧ h o ≤ u}
      (absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
        (fun _ => True) phat r l u) attTargetLaw) P Q
      (absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) Phat phat P)
      (applicationDensity (μX.prod absentReference) (fun _ => True) Q) := by
  have hMember := hPQ
  obtain ⟨R,hR,hP,hQ⟩ := hPQ
  change P = liftAbsentLaw R at hP
  change Q = liftAbsentTarget (attTargetLaw R) at hQ
  subst P
  subst Q
  have hLaw := hR
  obtain ⟨p,hp,_hregular,_hdist,hbound⟩ := hR
  have hRep := absent_presentation_represents μX (Measure.count : Measure (Bool × Bool))
    (fun _ => True) Phat phat hAnchor R p hp
  have hTarget := AttTargetDensityComponents.candidate_target_represents μX phat p r l u hl R hp hLaw
  have hTargetLift := selected_target_lift_represents μX (attTargetLaw R) _ hTarget
  refine ⟨hMember,hRep,hTargetLift,?_⟩
  have hAE := AteApplicationComponents.anchored_application_density_ae
    (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) Phat phat hAnchor R p hp
  filter_upwards [Measure.ae_ae_of_ae_prod hAE,Measure.ae_ae_of_ae_prod hbound] with x heq hb
  let : IsFiniteMeasure absentReference := by unfold absentReference;infer_instance
  refine ⟨?_,Integrable.of_finite,Integrable.of_finite⟩
  intro o
  change l ≤ anchoredApplicationDensity (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) Phat phat (dropAbsentLaw (liftAbsentLaw R)) (x,o.2) ∧
    anchoredApplicationDensity (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) Phat phat (dropAbsentLaw (liftAbsentLaw R)) (x,o.2) ≤ u
  rw [AttLawComponents.drop_lift,Measure.ae_count_iff.mp heq o.2]
  exact Measure.ae_count_iff.mp hb o.2

end Papers.GeneralFunctional.AttPresentationComponents
