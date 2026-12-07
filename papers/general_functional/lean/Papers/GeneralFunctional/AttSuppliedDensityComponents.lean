module
public import Papers.GeneralFunctional.T9
import all Papers.GeneralFunctional.AttScoreComponents
@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
universe v
namespace Papers.GeneralFunctional.AttSuppliedDensityComponents.AttMainDirectionComponents
open Papers.GeneralFunctional.AttMainDirectionComponents
open Papers.GeneralFunctional.AttRawDirectionComponents Papers.GeneralFunctional.AttLiftedFeasibilityComponents

/-- [A sign balances the actual control mass and represented target density, with the original integrability and unit-square conclusions](goal).
Assume [a measurable covariate space](hyp:X),
  [the probability reference](hyp:μX),
  [the represented anchor and its original joint density](hyp:P,phat,hp),
  [the original overlap and marginal bounds](hyp:c,l,u,hc,hOverlap,hBounds),
  [a real covariate function bounded below by l and above by u](hyp:qWitness),
  [slicing nondegeneracy](hyp:hNondeg),
  [the represented target law and density](hyp:Qhat,qhat,hq).
The statistical selectors, coupled laws, experiments and all original conclusions remain unchanged. -/
lemma original_anchor_balanced_sign {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat)
    (c l u : ℝ) (hc : Assumptions.AttConstant c)
    (hOverlap : Assumptions.AttAnchorOverlap (fun o => phat (o.1.1,(o.1.2,o.2))) c)
    {qWitness : X → ℝ}
    (hBounds : Assumptions.AttAnchorMarginalBounds (fun o => phat (o.1.1,(o.1.2,o.2)))
      qWitness l u)
    (hNondeg : Assumptions.AttSlicingNondegeneracy μX)
    (Qhat : ProbabilityMeasure (X × PUnit.{v+1})) (qhat : X × PUnit.{v+1} → ℝ)
    (hq : RepresentsDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) Qhat qhat) :
    Integrable (fun x => qhat (x,PUnit.unit)) μX ∧ (∫ x,qhat (x,PUnit.unit) ∂μX)=1 ∧
    ∃ φ : X → ℝ,Measurable φ ∧ (∀ x,|φ x|=1) ∧ (∀ x,(φ x)^2=1) ∧
      (∫ x,φ x*(phat (x,(false,false))+phat (x,(false,true))) ∂μX)=0 ∧
      (∫ x,φ x*qhat (x,PUnit.unit) ∂μX)=0 := by
  have hl : 0 < l*c^2 := mul_pos hBounds.1 (sq_pos_of_pos hc.1)
  have hCells := original_anchor_cell_bounds phat _ c l u hc hOverlap hBounds
  have hPAbs (o : X × (Bool × Bool)) : |phat o| ≤ u := by
    rw [abs_of_nonneg (hl.le.trans (hCells o).1)]
    exact (hCells o).2
  have hm : Measurable (fun x => phat (x,(false,false))+phat (x,(false,true))) :=
    (hp.1.comp (measurable_id.prodMk measurable_const)).add (hp.1.comp (measurable_id.prodMk measurable_const))
  have hmI : Integrable (fun x => phat (x,(false,false))+phat (x,(false,true))) μX := by
    apply Integrable.of_bound hm.aestronglyMeasurable (2*u)
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      exact (abs_add_le _ _).trans (by linarith [hPAbs (x,(false,false)),hPAbs (x,(false,true))])
  obtain ⟨hqI,hqMass⟩ := target_unit_section_mass μX Qhat qhat hq
  let w : Bool → X → ℝ := fun i => if i then (fun x => qhat (x,PUnit.unit)) else
    (fun x => phat (x,(false,false))+phat (x,(false,true)))
  have hw : ∀ i,Integrable (w i) μX := by intro i;cases i;exact hmI;exact hqI
  obtain ⟨φ,hφ,hAbs,hSq,hBal⟩ := balanced_sign μX (Classical.choice hNondeg.2) w hw
  exact ⟨hqI,hqMass,φ,hφ,hAbs,hSq,hBal false,hBal true⟩


/-- [The complete original ATT main-direction tuple exists with its feasibility, invariance, curvature and parametric clauses](goal).
Assume [a measurable covariate space](hyp:X),
  [the probability reference](hyp:μX),
  [the represented anchor and its original joint density](hyp:P,phat,hp),
  [the original overlap and marginal bounds](hyp:c,l,u,hc,hOverlap,hBounds),
  [a real covariate function bounded below by l and above by u](hyp:qWitness),
  [slicing nondegeneracy](hyp:hNondeg),
  [the positive local radius](hyp:r,hr).
The statistical selectors, coupled laws, experiments and all original conclusions remain unchanged. -/
lemma concrete_att_main_directions {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat)
    (c l u r : ℝ) (hc : Assumptions.AttConstant c)
    (hOverlap : Assumptions.AttAnchorOverlap (fun o => phat (o.1.1,(o.1.2,o.2))) c)
    {qWitness : X → ℝ}
    (hBounds : Assumptions.AttAnchorMarginalBounds (fun o => phat (o.1.1,(o.1.2,o.2)))
      qWitness l u)
    (hNondeg : Assumptions.AttSlicingNondegeneracy μX) (hr : 0 < r) :
    let ell := l*c^2
    let μ := (μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))
    let ν := μX.prod (Measure.count : Measure PUnit.{v+1})
    let Phat : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) := liftAbsentLaw P
    let Qhat : ProbabilityMeasure (X × PUnit.{v+1}) := liftAbsentTarget (attTargetLaw P)
    let pSel : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → (X × PUnit.{v+1}) × (Bool × Bool) → ℝ :=
      absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
    let qSel := applicationDensity ν (fun _ => True)
    let pHat := fun o : (X × PUnit.{v+1}) × (Bool × Bool) => phat (o.1.1,o.2)
    let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) phat r (ell/2) (2*u)) attTargetLaw
    let γ := fun R => Definitions.selectedGamma attGammaSlice (pSel R)
    let χ := Definitions.CsTargetFunctional (fun z h => h z) γ
    Assumptions.MainDirectionsWith μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o,ell/2 ≤ h o ∧ h o ≤ 2*u} model Phat Qhat pSel qSel pHat (qSel Qhat)
      (ReferenceDirectionNormComponents.referenceDensityGauge μ) (ReferenceDirectionNormComponents.referenceDensityGauge ν)
      χ attGammaSlice attAlphaSlice true false := by
  classical
  dsimp only
  let ell := l*c^2
  let μ := (μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))
  let ν := μX.prod (Measure.count : Measure PUnit.{v+1})
  let Phat : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) := liftAbsentLaw P
  let Qhat : ProbabilityMeasure (X × PUnit.{v+1}) := liftAbsentTarget (attTargetLaw P)
  let pSel : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → (X × PUnit.{v+1}) × (Bool × Bool) → ℝ :=
    absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
  let qSel := applicationDensity ν (fun _ => True)
  let pHat := fun o : (X × PUnit.{v+1}) × (Bool × Bool) => phat (o.1.1,o.2)
  let qhat := qSel Qhat
  let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
    (fun _ => True) phat r (ell/2) (2*u)) attTargetLaw
  let γ := fun R => Definitions.selectedGamma attGammaSlice (pSel R)
  let χ := Definitions.CsTargetFunctional (fun z h => h z) γ
  let nG := ReferenceDirectionNormComponents.referenceDensityGauge μ
  let nK := ReferenceDirectionNormComponents.referenceDensityGauge ν
  have hell : 0 < ell := mul_pos hBounds.1 (sq_pos_of_pos hc.1)
  have hPoint : ∀ o,ell ≤ phat o ∧ phat o ≤ u := original_anchor_cell_bounds phat _ c l u hc hOverlap hBounds
  have hTreated := AttLawComponents.represented_treated_positive μX P phat hp
    (ae_of_all _ fun o => lt_of_lt_of_le hell (hPoint o).1)
  have hFlatQ := AttTargetDensityComponents.selected_target_represents μX P phat hp hTreated
  have hq : RepresentsDensity ν Qhat qhat := AttPresentationComponents.selected_target_lift_represents μX (attTargetLaw P) _ hFlatQ
  obtain ⟨_hqI,_hqMass,φ,hφ,hAbs,hSq,hCenter,_hTargetCenter⟩ :=
    original_anchor_balanced_sign μX P phat hp c l u hc hOverlap hBounds hNondeg Qhat qhat hq
  have hBound : ∀ x,|φ x| ≤ 1 := fun x => (hAbs x).le
  let d := controlProportionalDirection pHat φ
  let e := controlMeanDirection pHat φ
  let dc := controlMeanDirection pHat (fun _ => 1)
  obtain ⟨ct,_hct,_hHalf,hAt,hInv,hTwo,hMods,hFC,hJC,hRect,hRectRev,hRectC⟩ :=
    concrete_control_feasible_tuple μX P phat hp Qhat qhat rfl hq hTreated ell u r hell hBounds.2.1 hr hPoint φ hφ hBound hCenter
  have hFD := (hAt.2 d (by simp [d,pHat])).1
  have hFE := (hAt.2 e (by simp [e,pHat])).1
  have hLoc := Case1GapComponents.regular_rectangle_local_directions μX (Measure.count : Measure PUnit.{v+1})
    (Measure.count : Measure (Bool × Bool)) _ model Phat Qhat pHat pHat qhat qhat nG nK d e r hFD hFE hRect
  have hLocC := (Case1GapComponents.regular_rectangle_local_directions μX (Measure.count : Measure PUnit.{v+1})
    (Measure.count : Measure (Bool × Bool)) _ model Phat Qhat pHat pHat qhat qhat nG nK dc dc r hFC hFC hRectC).1
  obtain ⟨a,ha,hSeg⟩ := hLoc.1.2
  have hBase := Case1FeasibilityComponents.regular_base_of_segment μX (Measure.count : Measure PUnit.{v+1})
    (Measure.count : Measure (Bool × Bool)) _ model Phat Qhat pHat pHat qhat qhat d r a ha.le hSeg
  have hAdAll := fun (PQ : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit.{v+1}))
      (hPQ : PQ ∈ model) => AttPresentationComponents.att_lifted_candidate_admissible μX P phat hp r (ell/2) (2*u) (half_pos hell) PQ.1 PQ.2 hPQ
  have hQB (PQ : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit.{v+1}))
      (hPQ : PQ ∈ model) : ∀ᵐ z ∂ν,|qSel PQ.2 z| ≤ (2*u)/(ell/2) := by
    have h := AttScoreComponents.full_model_target_bounds μX phat r (ell/2) (2*u) (half_pos hell) PQ.1 PQ.2 hPQ
    filter_upwards [h] with z hz
    change 2*(ell/2) ≤ qSel PQ.2 z ∧ qSel PQ.2 z ≤ (2*u)/(ell/2) at hz
    rw [abs_of_nonneg ((mul_pos (by norm_num : (0 : ℝ) < 2) (half_pos hell)).le.trans hz.1)]
    exact hz.2
  have hRep := AttOwnerSliceComponents.target_slice_representation μX (ell/2) (2*u) (half_pos hell) model pSel qSel hAdAll
  have hG := ReferenceDirectionNormComponents.gauge_isDirectionNorm μ
  have hK := ReferenceDirectionNormComponents.gauge_isDirectionNorm ν
  have hMass : ∀ z : X × PUnit.{v+1},pHat (z,(false,false))+pHat (z,(false,true)) ≠ 0 := by
    intro z
    change phat (z.1,(false,false))+phat (z.1,(false,true)) ≠ 0
    linarith [(hPoint (z.1,(false,false))).1,(hPoint (z.1,(false,true))).1]
  obtain ⟨hMixed,hMixedRev,hFirst⟩ := control_statistical_derivative_witnesses μX (ell/2) (2*u) ((2*u)/(ell/2)) (half_pos hell)
    model pSel qSel hAdAll hQB γ hRep pHat qhat nG nK hG hK r Phat Qhat pHat qhat hBase φ hSq hMass
    hLoc.1 hLoc.2 hLocC hRect hRectRev hRectC
  refine ⟨d,e,e,d,dc,ct,hAt,hInv,hTwo,?_,⟨hFC,hJC,?_⟩,?_,?_⟩
  · exact ⟨by rw [hMixed];norm_num,by rw [hMixedRev];norm_num⟩
  · rw [hFirst]
    norm_num
  · intro _
    exact hMods
  · intro hFalse
    cases hFalse

end Papers.GeneralFunctional.AttSuppliedDensityComponents.AttMainDirectionComponents

namespace Papers.GeneralFunctional.AttSuppliedDensityComponents.AttApplicationComponents
open Papers.GeneralFunctional.AttApplicationComponents

/-- [The original ATT application framework holds with every model, norm, regularity and curvature clause retained](goal).
Assume [a measurable covariate space](hyp:X),
  [the probability reference](hyp:μX),
  [the represented anchor and its original joint density](hyp:P,phat,hp),
  [the original overlap and marginal bounds](hyp:c,l,u,hc,hOverlap,hBounds),
  [a real covariate function bounded below by l and above by u](hyp:qWitness),
  [slicing nondegeneracy](hyp:hNondeg),
  [the positive local radius](hyp:r,hr),
  [the fixed floor parameter](hyp:floor).
The statistical selectors, coupled laws, experiments and all original conclusions remain unchanged. -/
lemma concrete_att_application_framework {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat)
    (c l u r : ℝ) (hc : Assumptions.AttConstant c)
    (hOverlap : Assumptions.AttAnchorOverlap (fun o => phat (o.1.1,(o.1.2,o.2))) c)
    {qWitness : X → ℝ}
    (hBounds : Assumptions.AttAnchorMarginalBounds (fun o => phat (o.1.1,(o.1.2,o.2)))
      qWitness l u)
    (hNondeg : Assumptions.AttSlicingNondegeneracy μX) (hr : 0 < r) (floor : ℝ) :
    let ell := l*c^2
    let Phat : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) := liftAbsentLaw P
    let Qhat : ProbabilityMeasure (X × PUnit.{v+1}) := liftAbsentTarget (attTargetLaw P)
    let pSel : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → (X × PUnit.{v+1}) × (Bool × Bool) → ℝ :=
      absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
    let qSel := applicationDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) (fun _ => True)
    let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) phat r (ell/2) (2*u)) attTargetLaw
    let γ := fun R => Definitions.selectedGamma attGammaSlice (pSel R)
    let χ := Definitions.CsTargetFunctional (fun z h => h z) γ
    ApplicationFramework μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o,ell/2 ≤ h o ∧ h o ≤ 2*u} model Phat Qhat pSel qSel attGammaSlice attAlphaSlice
      (fun z h => h z) (fun o a => (if o.2.1 then 0 else 1)*((if o.2.2 then 1 else 0)-a)) χ false floor := by
  classical
  dsimp only
  let ell := l*c^2
  let μ := (μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))
  let ν := μX.prod (Measure.count : Measure PUnit.{v+1})
  let Phat : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) := liftAbsentLaw P
  let Qhat : ProbabilityMeasure (X × PUnit.{v+1}) := liftAbsentTarget (attTargetLaw P)
  let p : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → (X × PUnit.{v+1}) × (Bool × Bool) → ℝ :=
    absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
  let q := applicationDensity ν (fun _ => True)
  let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
    (fun _ => True) phat r (ell/2) (2*u)) attTargetLaw
  let M : Set (PUnit.{v+1} × (Bool × Bool) → ℝ) := {h | ∀ o,ell/2 ≤ h o ∧ h o ≤ 2*u}
  let γ := fun R => Definitions.selectedGamma attGammaSlice (p R)
  let χ := Definitions.CsTargetFunctional (fun z h => h z) γ
  let nG := ReferenceDirectionNormComponents.referenceDensityGauge μ
  let nK := ReferenceDirectionNormComponents.referenceDensityGauge ν
  change ApplicationFramework μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
    M model Phat Qhat p q attGammaSlice attAlphaSlice (fun z h => h z) AttScoreComponents.attMeanScore χ false floor
  have hell : 0 < ell := mul_pos hBounds.1 (sq_pos_of_pos hc.1)
  have hG : IsDirectionNorm μ nG := ReferenceDirectionNormComponents.gauge_isDirectionNorm μ
  have hK : IsDirectionNorm ν nK := ReferenceDirectionNormComponents.gauge_isDirectionNorm ν
  have hModG : ∀ (ψ : X → ℝ) (C : ℝ),Measurable ψ → (∀ x,|ψ x| ≤ C) →
      ∀ g : (X × PUnit.{v+1}) × (Bool × Bool) → ℝ,Integrable g μ →
        nG (μ.withDensityᵥ (fun o => ψ o.1.1*g o)) ≤ ENNReal.ofReal C*nG (μ.withDensityᵥ g) := by
    intro ψ C hψ hBound g hg
    exact ReferenceDirectionNormComponents.gauge_modulation μ (fun o => ψ o.1.1) g
      (hψ.comp (measurable_fst.comp measurable_fst)) hg C (fun o => hBound o.1.1)
  have hModK : ∀ (ψ : X → ℝ) (C : ℝ),Measurable ψ → (∀ x,|ψ x| ≤ C) →
      ∀ k : X × PUnit.{v+1} → ℝ,Integrable k ν →
        nK (ν.withDensityᵥ (fun z => ψ z.1*k z)) ≤ ENNReal.ofReal C*nK (ν.withDensityᵥ k) := by
    intro ψ C hψ hBound k hk
    exact ReferenceDirectionNormComponents.gauge_modulation ν (fun z => ψ z.1) k
      (hψ.comp measurable_fst) hk C (fun z => hBound z.1)
  have hPoint := AttLiftedFeasibilityComponents.original_anchor_cell_bounds phat _ c l u hc hOverlap hBounds
  have hLaw : P ∈ applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) phat r (ell/2) (2*u) := by
    refine ⟨phat,hp,True.intro,?_,?_⟩
    · change eLpNorm (fun o => phat o-phat o) ⊤ _ ≤ _
      simp only [sub_self]
      change eLpNorm (0 : X × (Bool × Bool) → ℝ) ⊤ _ ≤ _
      rw [eLpNorm_zero]
      exact bot_le
    · exact ae_of_all _ fun o => ⟨by linarith [(hPoint o).1],by linarith [(hPoint o).2,hBounds.2.1]⟩
  have hMem : (Phat,Qhat) ∈ model := ⟨P,hLaw,rfl,rfl⟩
  have hAnchor := AttPresentationComponents.att_lifted_candidate_admissible μX P phat hp r (ell/2) (2*u) (half_pos hell) Phat Qhat hMem
  have hSelf : p Phat=(fun o => phat (o.1.1,o.2)) := AttUniformNuisanceComponents.absent_anchor_value μX
    (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
  obtain ⟨hOwner,hSlice,hRep⟩ := AttOwnerSliceComponents.concrete_att_owner_slices_and_target μX P phat hp r (ell/2) (2*u) (half_pos hell)
  obtain ⟨hRiesz,hIntegrable⟩ := AttRieszComponents.concrete_att_riesz_and_expectations μX P phat hp r (ell/2) (2*u) (half_pos hell)
  obtain ⟨d₀,d₁,e₀,e₁,dc,ct,hMain,hInv,hTwo,hCurv,hParam,hMod,hPure⟩ :=
    Papers.GeneralFunctional.AttSuppliedDensityComponents.AttMainDirectionComponents.concrete_att_main_directions μX P phat hp c l u r hc hOverlap hBounds hNondeg hr
  obtain ⟨L₁,L₂,hL₁,hL₂,hFloor,hUniform⟩ := AttUniformNuisanceComponents.concrete_att_uniform_nuisance_regularity
    μX P phat hp r (ell/2) (2*u) (half_pos hell) nG nK hG hK floor
  obtain ⟨hC2,hDeriv,hTaylor,hChanges⟩ := hUniform r ct
  obtain ⟨hDom,hTargetC2⟩ := AttTargetRegularityComponents.concrete_att_slice_and_target_C2
    μX P phat hp r (ell/2) (2*u) r (half_pos hell) nG nK hG hK
  obtain ⟨Lχ₂,Lχ₃,hLχ₂,hLχ₃,hHess⟩ := AttTargetHessianComponents.concrete_att_target_hessian_bounds
    μX P phat hp r (ell/2) (2*u) (half_pos hell) nG nK hG hK
  have hMom : ∀ RS ∈ model,Definitions.ScoreMoment RS.1 γ AttScoreComponents.attMeanScore := by
    intro RS hRS
    have hAd := AttPresentationComponents.att_lifted_candidate_admissible μX P phat hp r (ell/2) (2*u) (half_pos hell) RS.1 RS.2 hRS
    exact AttScoreComponents.candidate_score_moment μX (ell/2) (2*u) (half_pos hell) model RS.1 RS.2 (p RS.1) (q RS.2) hAd
  refine ⟨nG,nK,AteRieszComponents.referenceFunctionDomain ν,AttOwnerSliceComponents.attTargetSlice,
    r,ct,L₁,L₂,Lχ₂,Lχ₃,d₀,d₁,e₀,e₁,dc,hG,hK,hModG,hModK,hAnchor,
    att_slice_box_convex (ell/2) (2*u),hOwner,hSlice,hRiesz,hIntegrable,hRep,
    (fun _ _ => rfl),hDom,hFloor,⟨hr,hMain.1,hL₁,hL₂,hLχ₂,hLχ₃⟩,
    hC2,hDeriv,hTaylor,hChanges,hTargetC2,hHess r ct,hMain,?_,?_,hCurv,hParam,hMod rfl,hPure,hMom⟩
  · rw [hSelf]
    exact hInv
  · rw [hSelf]
    exact hTwo


/-- [The full original lifted control-mean lower rate holds in the actual coupled experiment](goal).
Assume [a measurable covariate space](hyp:X),
  [the probability reference](hyp:μX),
  [the represented anchor and its original joint density](hyp:P,phat,hp),
  [the original overlap and marginal bounds](hyp:c,l,u,hc,hOverlap,hBounds),
  [a real covariate function bounded below by l and above by u](hyp:qWitness),
  [slicing nondegeneracy](hyp:hNondeg),
  [the positive local radius](hyp:r,hr),
  [the quantile level and original floor conditions](hyp:ξ,cmin,hξ,hFloor).
The statistical selectors, coupled laws, experiments and all original conclusions remain unchanged. -/
lemma concrete_att_lifted_lower_rate {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat)
    (c l u r : ℝ) (hc : Assumptions.AttConstant c)
    (hOverlap : Assumptions.AttAnchorOverlap (fun o => phat (o.1.1,(o.1.2,o.2))) c)
    {qWitness : X → ℝ}
    (hBounds : Assumptions.AttAnchorMarginalBounds (fun o => phat (o.1.1,(o.1.2,o.2)))
      qWitness l u)
    (hNondeg : Assumptions.AttSlicingNondegeneracy μX) (hr : 0 < r)
    (ξ cmin : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ) (hFloor : 0 < cmin) :
    let ell := l*c^2
    let Phat : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) := liftAbsentLaw P
    let Qhat : ProbabilityMeasure (X × PUnit.{v+1}) := liftAbsentTarget (attTargetLaw P)
    let p : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → (X × PUnit.{v+1}) × (Bool × Bool) → ℝ :=
      absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
    let q := applicationDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) (fun _ => True)
    let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) phat r (ell/2) (2*u)) attTargetLaw
    let γ := fun R => Definitions.selectedGamma attGammaSlice (p R)
    let α := fun R S => Definitions.selectedAlpha attAlphaSlice (p R) (q S)
    let χ := Definitions.CsTargetFunctional (fun z h => h z) γ
    ConcreteLowerRate χ γ α model Phat Qhat ξ cmin ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false := by
  classical
  dsimp only
  let ell := l*c^2
  let M : Set (PUnit.{v+1} × (Bool × Bool) → ℝ) := {h | ∀ o,ell/2 ≤ h o ∧ h o ≤ 2*u}
  let μ := (μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))
  let ν := μX.prod (Measure.count : Measure PUnit.{v+1})
  let Phat : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) := liftAbsentLaw P
  let Qhat : ProbabilityMeasure (X × PUnit.{v+1}) := liftAbsentTarget (attTargetLaw P)
  let p : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → (X × PUnit.{v+1}) × (Bool × Bool) → ℝ :=
    absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
  let q := applicationDensity ν (fun _ => True)
  let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
    (fun _ => True) phat r (ell/2) (2*u)) attTargetLaw
  let coupling := fun R S => (R,S) ∈ model
  let γ := fun R => Definitions.selectedGamma attGammaSlice (p R)
  let α := fun R S => Definitions.selectedAlpha attAlphaSlice (p R) (q S)
  let χ := Definitions.CsTargetFunctional (fun z h => h z) γ
  let νρ := fun R => conditionalScoreDerivative (Measure.count : Measure (Bool × Bool)) (p R) AttScoreComponents.attMeanScore (γ R)
  let νm := fun R S z => -α R S z*νρ R z
  let γC := fun R => selectedFunctionClass ν (γ R)
  let αC := fun R S => selectedFunctionClass ν (α R S)
  let Γγ := fun (x : X) h => selectedFunctionClass (Measure.count : Measure PUnit.{v+1}) (attGammaSlice x h)
  let Γα := fun (x : X) h k => selectedFunctionClass (Measure.count : Measure PUnit.{v+1}) (attAlphaSlice x h k)
  have hell : 0 < ell := mul_pos hBounds.1 (sq_pos_of_pos hc.1)
  have hFrame : ApplicationFramework μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      M model Phat Qhat p q attGammaSlice attAlphaSlice (fun z h => h z) AttScoreComponents.attMeanScore χ false :=
    concrete_att_application_framework μX P phat hp c l u r hc hOverlap hBounds hNondeg hr 0
  have hAdAll : ∀ PQ ∈ model,Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1})
      (Measure.count : Measure (Bool × Bool)) M model PQ.1 PQ.2 (p PQ.1) (q PQ.2) := by
    intro PQ hPQ
    exact AttPresentationComponents.att_lifted_candidate_admissible μX P phat hp r (ell/2) (2*u) (half_pos hell) PQ.1 PQ.2 hPQ
  have hModelEq : feasibleModel μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) M p q coupling=model :=
    AteConcreteApplicationComponents.selected_feasible_model_eq μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) M model p q hAdAll
  obtain ⟨normG,normK,domain,Φ,rReg,ct,L₁,L₂,Lχ₂,Lχ₃,d₀,d₁,e₀,e₁,dc,
    hG,hK,hModG,hModK,hAnchor,hConv,hOwner,hSlice,hRiesz,hInt,hRep,_hChiEq,hDom,_hFloorFrame,hNeigh,
    hC2,hDeriv,hTaylor,hChange,hTargetC2,hHessian,hAt,hInv,hTwo,hCurv,hParam,hMod,hPure,hScore⟩ := hFrame
  have hDirections : Assumptions.MainDirectionsWith μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      M model Phat Qhat p q (p Phat) (q Qhat) normG normK χ attGammaSlice attAlphaSlice true false :=
    ⟨d₀,d₁,e₀,e₁,dc,ct,hAt,hInv,hTwo,hCurv,hParam,(fun _ => hMod),hPure⟩
  have hSelf : p Phat=(fun o => phat (o.1.1,o.2)) := AttUniformNuisanceComponents.absent_anchor_value μX
    (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
  have hPoint := AttLiftedFeasibilityComponents.original_anchor_cell_bounds phat _ c l u hc hOverlap hBounds
  let b₁ := max (2*u) ((2*u)/(ell/2))
  have hb₁ : ell/2 ≤ b₁ := by
    obtain ⟨o⟩ := P.nonempty
    have hL : ell/2 ≤ 2*u := by linarith [(hPoint o).1,(hPoint o).2,hBounds.2.1]
    exact hL.trans (le_max_left _ _)
  have hDensity : Assumptions.DensityBounded μ ν Phat Qhat (p Phat) (q Qhat) := by
    refine ⟨ell/2,b₁,hAnchor.2.1,hAnchor.2.2.1,half_pos hell,hb₁,?_,?_⟩
    · rw [hSelf]
      exact ae_of_all _ fun o => ⟨by linarith [(hPoint (o.1.1,o.2)).1],
        (hPoint (o.1.1,o.2)).2.trans ((by linarith [hBounds.2.1] : u ≤ 2*u).trans (le_max_left _ _))⟩
    · have hB := AttScoreComponents.full_model_target_bounds μX phat r (ell/2) (2*u) (half_pos hell) Phat Qhat hAnchor.1
      filter_upwards [hB] with z hz
      change 2*(ell/2) ≤ q Qhat z ∧ q Qhat z ≤ (2*u)/(ell/2) at hz
      exact ⟨by linarith [hz.1],hz.2.trans (le_max_right _ _)⟩
  have hNontrivial : Assumptions.CondSpaceNontrivial μX := by
    simpa only [Assumptions.CondSpaceNontrivial,Definitions.NondegeneracyIndex] using Classical.choice hNondeg.2
  obtain ⟨_δ,_hδ,C,hC,hRate⟩ := MainMixedBias
    (μ₁ := μX) (μ₂ := (Measure.count : Measure PUnit.{v+1})) (μW := (Measure.count : Measure (Bool × Bool)))
    (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat)
    (normG := normG) (normK := normK) (m₁ := (fun z h => h z)) (ρ := AttScoreComponents.attMeanScore)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γC) (αClass := αC)
    (Γγ := Γγ) (Γα := Γα) (valueγ := attGammaSlice) (valueα := attAlphaSlice)
    (Φ := Φ) (r := rReg) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (cmin := cmin) (ξ := ξ)
    (h_anchor := by simpa only [hModelEq] using hAnchor)
    (h_normG := hG) (h_normK := hK) (h_normModG := hModG) (h_normModK := hModK)
    (h_density := hDensity) (h_nontrivial := hNontrivial) (h_convex := hConv)
    (h_slice := by simpa only [hModelEq] using hSlice)
    (h_riesz := by simpa only [hModelEq] using hRiesz)
    (h_integrable := by simpa only [hModelEq] using hInt)
    (h_representation := by simpa only [hModelEq] using hRep)
    (h_dominated := by simpa only [hModelEq] using hDom)
    (h_neighborhood := hNeigh)
    (h_nuisanceC2 := by simpa only [hModelEq] using hC2)
    (h_nuisanceBounds := by simpa only [hModelEq] using hDeriv)
    (h_remainder := by simpa only [hModelEq] using hTaylor)
    (h_change := by simpa only [hModelEq] using hChange)
    (h_targetC2 := by simpa only [hModelEq] using hTargetC2)
    (h_hessian := by simpa only [hModelEq] using hHessian)
    (h_directions := by simpa only [hModelEq] using hDirections)
    (h_owner := by simpa only [hModelEq] using hOwner)
    (h_quantile := hξ) (h_floorConstant := hFloor)
    (h_affine := AttScoreComponents.score_affine)
    (h_score := by simpa only [hModelEq] using hScore)
  refine ⟨C,hC,?_⟩
  intro εγ εα hRegime
  have hReg := AteConcreteApplicationComponents.example_regime_main_floor cmin εγ εα hRegime
  obtain ⟨N,hLarge⟩ := hRate εγ εα hReg.1 hReg.2
  refine ⟨N,?_⟩
  intro n hn hN
  have hBound := hLarge n hn hN
  simp only [hModelEq] at hBound
  change ENNReal.ofReal (C*((εγ n : ℝ)*(εα n : ℝ)+0+(Real.sqrt n)⁻¹)) ≤ _
  simpa only [add_zero,csRiskAt,dif_pos hN] using hBound

end Papers.GeneralFunctional.AttSuppliedDensityComponents.AttApplicationComponents

namespace Papers.GeneralFunctional.AttSuppliedDensityComponents.AttRateTransportComponents
open Papers.GeneralFunctional.AttRateTransportComponents

/-- [The full control-mean lower rate transfers to the original flat observation experiment](goal).
Assume [a measurable covariate space](hyp:X),
  [the probability reference](hyp:μX),
  [the represented anchor and its original joint density](hyp:P,phat,hp),
  [the original overlap and marginal bounds](hyp:c,l,u,hc,hOverlap,hBounds),
  [a real covariate function bounded below by l and above by u](hyp:qWitness),
  [slicing nondegeneracy](hyp:hNondeg),
  [the positive local radius](hyp:r,hr),
  [the quantile level and original floor conditions](hyp:ξ,cmin,hξ,hFloor).
The statistical selectors, coupled laws, experiments and all original conclusions remain unchanged. -/
lemma concrete_att_flat_control_lower_rate {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat)
    (c l u r : ℝ) (hc : Assumptions.AttConstant c)
    (hOverlap : Assumptions.AttAnchorOverlap (fun o => phat (o.1.1,(o.1.2,o.2))) c)
    {qWitness : X → ℝ}
    (hBounds : Assumptions.AttAnchorMarginalBounds (fun o => phat (o.1.1,(o.1.2,o.2)))
      qWitness l u)
    (hNondeg : Assumptions.AttSlicingNondegeneracy μX) (hr : 0 < r)
    (ξ cmin : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ) (hFloor : 0 < cmin) :
    let p := anchoredApplicationDensity (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) P phat
    let q := applicationDensity μX (fun _ => True)
    let laws := applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) phat r (l*c^2/2) (2*u)
    let model := coupledApplicationClass laws attTargetLaw
    let γ := fun R x => p R (x,(false,true))/(p R (x,(false,false))+p R (x,(false,true)))
    let α := fun R Q x => q Q x/(p R (x,(false,false))+p R (x,(false,true)))
    let χ := fun R (Q : ProbabilityMeasure X) => ∫ x,γ R x ∂(Q : Measure X)
    ConcreteLowerRate χ γ α model P (attTargetLaw P) ξ cmin ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false := by
  classical
  dsimp only
  let ell := l*c^2
  let laws := applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) phat r (ell/2) (2*u)
  let pF := anchoredApplicationDensity (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) P phat
  let qF := applicationDensity μX (fun _ => True)
  let pL : ProbabilityMeasure ((X × PUnit.{1}) × (Bool × Bool)) → (X × PUnit.{1}) × (Bool × Bool) → ℝ :=
    absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
  let qL := applicationDensity (μX.prod (Measure.count : Measure PUnit.{1})) (fun _ => True)
  let gF := fun R x => pF R (x,(false,true))/(pF R (x,(false,false))+pF R (x,(false,true)))
  let aF := fun R Q x => qF Q x/(pF R (x,(false,false))+pF R (x,(false,true)))
  let gL := fun R => Definitions.selectedGamma attGammaSlice (pL R)
  let aL := fun R Q => Definitions.selectedAlpha attAlphaSlice (pL R) (qL Q)
  let χF := fun R (Q : ProbabilityMeasure X) => ∫ x,gF R x ∂(Q : Measure X)
  let χL := Definitions.CsTargetFunctional (fun z h => h z) gL
  let mF := coupledApplicationClass laws attTargetLaw
  let mL : Set (ProbabilityMeasure ((X × PUnit.{1}) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit.{1})) :=
    absentModel laws attTargetLaw
  let hξPos : 0 < ξ ∧ ξ < 1 := ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩
  have hell : 0 < ell := mul_pos hBounds.1 (sq_pos_of_pos hc.1)
  have hFrame : ApplicationFramework μX (Measure.count : Measure PUnit.{1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o,ell/2 ≤ h o ∧ h o ≤ 2*u} mL (liftAbsentLaw P) (liftAbsentTarget (attTargetLaw P)) pL qL
      attGammaSlice attAlphaSlice (fun z h => h z)
      (fun o a => (if o.2.1 then 0 else 1)*((if o.2.2 then 1 else 0)-a)) χL false :=
    Papers.GeneralFunctional.AttSuppliedDensityComponents.AttApplicationComponents.concrete_att_application_framework μX P phat hp c l u r hc hOverlap hBounds hNondeg hr 0
  obtain ⟨_nG,_nK,_domain,_Φ,_rReg,_ct,_L₁,_L₂,_Lχ₂,_Lχ₃,_d₀,_d₁,_e₀,_e₁,_dc,
    _hG,_hK,_hModG,_hModK,hAnchor,_hRest⟩ := hFrame
  have hPmem : P ∈ laws := by
    obtain ⟨R,hR,hPR,_hQR⟩ := hAnchor.1
    have hEq : P=R := AttLawComponents.lifted_law_injective hPR
    rwa [← hEq] at hR
  have hLiftRate : ConcreteLowerRate χL gL aL mL (liftAbsentLaw P) (liftAbsentTarget (attTargetLaw P)) ξ cmin hξPos false :=
    Papers.GeneralFunctional.AttSuppliedDensityComponents.AttApplicationComponents.concrete_att_lifted_lower_rate μX P phat hp c l u r hc hOverlap hBounds hNondeg hr ξ cmin hξ hFloor
  obtain ⟨C,hC,hRate⟩ := hLiftRate
  refine ⟨C,hC,?_⟩
  intro εγ εα hRegime
  obtain ⟨N,hLarge⟩ := hRate εγ εα hRegime
  refine ⟨N,?_⟩
  intro n hn hN
  let fClass := fittedUncertaintyClass mF gF aF (gF P) (aF P (attTargetLaw P)) (εγ n) (εα n)
  let lClass := fittedUncertaintyClass mL gL aL (gL (liftAbsentLaw P))
    (aL (liftAbsentLaw P) (liftAbsentTarget (attTargetLaw P))) (εγ n) (εα n)
  let Φ : (ProbabilityMeasure (X × (Bool × Bool)) × ProbabilityMeasure X) →
      (ProbabilityMeasure ((X × PUnit.{1}) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit.{1})) :=
    fun RS => (liftAbsentLaw RS.1,liftAbsentTarget RS.2)
  let drop := sampleMap (fun o : (X × PUnit.{1}) × (Bool × Bool) => (o.1.1,o.2)) Prod.fst n
  have hDrop : Measurable drop := sample_map_measurable _ _
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd) measurable_fst n
  have hCover : ∀ PQ ∈ lClass,∃ RS ∈ fClass,Φ RS=PQ :=
    att_fitted_class_lift_cover μX P phat hp r (ell/2) (2*u) (half_pos hell) hPmem (εγ n) (εα n)
  have hExperiment : ∀ RS ∈ fClass,(jointSampleLaw (Φ RS).1 (Φ RS).2 n).map drop=jointSampleLaw RS.1 RS.2 n := by
    intro RS _hRS
    exact singleton_joint_sample_drop RS.1 RS.2 n
  have hTarget : ∀ RS ∈ fClass,χL (Φ RS).1 (Φ RS).2=χF RS.1 RS.2 := by
    intro RS _hRS
    exact control_target_lift μX P phat hp.1 RS.1 RS.2
  have hRisk : Definitions.CsMinimaxRisk χL n hN ξ hξPos lClass ≤ Definitions.CsMinimaxRisk χF n hN ξ hξPos fClass :=
    cs_minimax_le_of_experiment_map χF χL n hN ξ hξPos fClass lClass Φ drop hDrop hCover hExperiment hTarget
  have hB := hLarge n hn hN
  simp only [csRiskAt,dif_pos hN] at hB ⊢
  exact hB.trans hRisk

end Papers.GeneralFunctional.AttSuppliedDensityComponents.AttRateTransportComponents

namespace Papers.GeneralFunctional.AttSuppliedDensityComponents.AttHardClassComponents
open Papers.GeneralFunctional.AttHardClassComponents
open Papers.GeneralFunctional.AttRawDirectionComponents Papers.GeneralFunctional.AttLiftedFeasibilityComponents
open Papers.GeneralFunctional.AttMainDirectionComponents
open Papers.GeneralFunctional.AttSuppliedDensityComponents.AttMainDirectionComponents

/-- [The original shared main tuple exists with control support for every supplied witness](goal).
Assume [a measurable covariate space](hyp:X),
  [the probability reference](hyp:μX),
  [the represented anchor and its original joint density](hyp:P,phat,hp),
  [the original overlap and marginal bounds](hyp:c,l,u,hc,hOverlap,hBounds),
  [a real covariate function bounded below by l and above by u](hyp:qWitness),
  [slicing nondegeneracy](hyp:hNondeg),
  [the positive local radius](hyp:r,hr).
The statistical selectors, coupled laws, experiments and all original conclusions remain unchanged. -/
lemma concrete_att_supported_main_tuple {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat)
    (c l u r : ℝ) (hc : Assumptions.AttConstant c)
    (hOverlap : Assumptions.AttAnchorOverlap (fun o => phat (o.1.1,(o.1.2,o.2))) c)
    {qWitness : X → ℝ}
    (hBounds : Assumptions.AttAnchorMarginalBounds (fun o => phat (o.1.1,(o.1.2,o.2)))
      qWitness l u)
    (hNondeg : Assumptions.AttSlicingNondegeneracy μX) (hr : 0 < r) :
    let ell := l*c^2
    let μ := (μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))
    let ν := μX.prod (Measure.count : Measure PUnit.{v+1})
    let Phat : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) := liftAbsentLaw P
    let Qhat : ProbabilityMeasure (X × PUnit.{v+1}) := liftAbsentTarget (attTargetLaw P)
    let pSel : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → (X × PUnit.{v+1}) × (Bool × Bool) → ℝ :=
      absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
    let qSel := applicationDensity ν (fun _ => True)
    let pHat := fun o : (X × PUnit.{v+1}) × (Bool × Bool) => phat (o.1.1,o.2)
    let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) phat r (ell/2) (2*u)) attTargetLaw
    let γ := fun R => Definitions.selectedGamma attGammaSlice (pSel R)
    let χ := Definitions.CsTargetFunctional (fun z h => h z) γ
    ∃ (d₀ d₁ e₀ e₁ dc : RawDirection (X × PUnit.{v+1}) (Bool × Bool)) (ct : ℝ),
      Assumptions.MainDirectionsAt μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
        model Phat Qhat pSel qSel (ReferenceDirectionNormComponents.referenceDensityGauge μ)
        (ReferenceDirectionNormComponents.referenceDensityGauge ν) d₀ d₁ e₀ e₁ ct ∧
      Assumptions.InvariantDirections pHat (qSel Qhat) attGammaSlice attAlphaSlice d₀ e₀ ct ∧
      Assumptions.TwoStepFeasibility μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
        {h | ∀ o,ell/2 ≤ h o ∧ h o ≤ 2*u} model Phat Qhat pHat (qSel Qhat) d₀ d₁ e₀ e₁ ct ∧
      Assumptions.MixedCurvatureNonzero μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
        Phat Qhat χ d₀ d₁ e₀ e₁ ∧
      Assumptions.ParametricDirectionAt μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
        model Phat Qhat pSel qSel (ReferenceDirectionNormComponents.referenceDensityGauge μ)
        (ReferenceDirectionNormComponents.referenceDensityGauge ν) χ dc ∧
      Assumptions.MainModulation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
        model Phat Qhat d₀ d₁ e₀ e₁ dc ∧
      ∀ a ∈ ({d₀,d₁,e₀,e₁,dc} : Set (RawDirection (X × PUnit.{v+1}) (Bool × Bool))),∀ o,o.2.1=true → a.1 o=0 := by
  classical
  dsimp only
  let ell := l*c^2
  let μ := (μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))
  let ν := μX.prod (Measure.count : Measure PUnit.{v+1})
  let Phat : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) := liftAbsentLaw P
  let Qhat : ProbabilityMeasure (X × PUnit.{v+1}) := liftAbsentTarget (attTargetLaw P)
  let pSel : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → (X × PUnit.{v+1}) × (Bool × Bool) → ℝ :=
    absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
  let qSel := applicationDensity ν (fun _ => True)
  let pHat := fun o : (X × PUnit.{v+1}) × (Bool × Bool) => phat (o.1.1,o.2)
  let qhat := qSel Qhat
  let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
    (fun _ => True) phat r (ell/2) (2*u)) attTargetLaw
  let γ := fun R => Definitions.selectedGamma attGammaSlice (pSel R)
  let χ := Definitions.CsTargetFunctional (fun z h => h z) γ
  let nG := ReferenceDirectionNormComponents.referenceDensityGauge μ
  let nK := ReferenceDirectionNormComponents.referenceDensityGauge ν
  have hell : 0 < ell := mul_pos hBounds.1 (sq_pos_of_pos hc.1)
  have hPoint : ∀ o,ell ≤ phat o ∧ phat o ≤ u := original_anchor_cell_bounds phat _ c l u hc hOverlap hBounds
  have hTreated := AttLawComponents.represented_treated_positive μX P phat hp
    (ae_of_all _ fun o => lt_of_lt_of_le hell (hPoint o).1)
  have hFlatQ := AttTargetDensityComponents.selected_target_represents μX P phat hp hTreated
  have hq : RepresentsDensity ν Qhat qhat := AttPresentationComponents.selected_target_lift_represents μX (attTargetLaw P) _ hFlatQ
  obtain ⟨_hqI,_hqMass,φ,hφ,hAbs,hSq,hCenter,_hTargetCenter⟩ :=
    original_anchor_balanced_sign μX P phat hp c l u hc hOverlap hBounds hNondeg Qhat qhat hq
  have hBound : ∀ x,|φ x| ≤ 1 := fun x => (hAbs x).le
  let d := controlProportionalDirection pHat φ
  let e := controlMeanDirection pHat φ
  let dc := controlMeanDirection pHat (fun _ => 1)
  obtain ⟨ct,_hct,_hHalf,hAt,hInv,hTwo,hMods,hFC,hJC,hRect,hRectRev,hRectC⟩ :=
    concrete_control_feasible_tuple μX P phat hp Qhat qhat rfl hq hTreated ell u r hell hBounds.2.1 hr hPoint φ hφ hBound hCenter
  have hFD := (hAt.2 d (by simp [d,pHat])).1
  have hFE := (hAt.2 e (by simp [e,pHat])).1
  have hLoc := Case1GapComponents.regular_rectangle_local_directions μX (Measure.count : Measure PUnit.{v+1})
    (Measure.count : Measure (Bool × Bool)) _ model Phat Qhat pHat pHat qhat qhat nG nK d e r hFD hFE hRect
  have hLocC := (Case1GapComponents.regular_rectangle_local_directions μX (Measure.count : Measure PUnit.{v+1})
    (Measure.count : Measure (Bool × Bool)) _ model Phat Qhat pHat pHat qhat qhat nG nK dc dc r hFC hFC hRectC).1
  obtain ⟨a,ha,hSeg⟩ := hLoc.1.2
  have hBase := Case1FeasibilityComponents.regular_base_of_segment μX (Measure.count : Measure PUnit.{v+1})
    (Measure.count : Measure (Bool × Bool)) _ model Phat Qhat pHat pHat qhat qhat d r a ha.le hSeg
  have hAdAll := fun (PQ : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit.{v+1}))
      (hPQ : PQ ∈ model) => AttPresentationComponents.att_lifted_candidate_admissible μX P phat hp r (ell/2) (2*u) (half_pos hell) PQ.1 PQ.2 hPQ
  have hQB (PQ : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit.{v+1}))
      (hPQ : PQ ∈ model) : ∀ᵐ z ∂ν,|qSel PQ.2 z| ≤ (2*u)/(ell/2) := by
    have h := AttScoreComponents.full_model_target_bounds μX phat r (ell/2) (2*u) (half_pos hell) PQ.1 PQ.2 hPQ
    filter_upwards [h] with z hz
    change 2*(ell/2) ≤ qSel PQ.2 z ∧ qSel PQ.2 z ≤ (2*u)/(ell/2) at hz
    rw [abs_of_nonneg ((mul_pos (by norm_num : (0 : ℝ) < 2) (half_pos hell)).le.trans hz.1)]
    exact hz.2
  have hRep := AttOwnerSliceComponents.target_slice_representation μX (ell/2) (2*u) (half_pos hell) model pSel qSel hAdAll
  have hG := ReferenceDirectionNormComponents.gauge_isDirectionNorm μ
  have hK := ReferenceDirectionNormComponents.gauge_isDirectionNorm ν
  have hMass : ∀ z : X × PUnit.{v+1},pHat (z,(false,false))+pHat (z,(false,true)) ≠ 0 := by
    intro z
    change phat (z.1,(false,false))+phat (z.1,(false,true)) ≠ 0
    linarith [(hPoint (z.1,(false,false))).1,(hPoint (z.1,(false,true))).1]
  obtain ⟨hMixed,hMixedRev,hFirst⟩ := control_statistical_derivative_witnesses μX (ell/2) (2*u) ((2*u)/(ell/2)) (half_pos hell)
    model pSel qSel hAdAll hQB γ hRep pHat qhat nG nK hG hK r Phat Qhat pHat qhat hBase φ hSq hMass
    hLoc.1 hLoc.2 hLocC hRect hRectRev hRectC
  have hSuppD : ∀ o : (X × PUnit.{v+1}) × (Bool × Bool),o.2.1=true → d.1 o=0 := by
    rintro ⟨z,D,Y⟩ hD
    change D=true at hD
    subst D
    exact (directions_control_support pHat φ).1 z Y
  have hSuppE : ∀ o : (X × PUnit.{v+1}) × (Bool × Bool),o.2.1=true → e.1 o=0 := by
    rintro ⟨z,D,Y⟩ hD
    change D=true at hD
    subst D
    exact (directions_control_support pHat φ).2.1 z Y
  have hSuppC : ∀ o : (X × PUnit.{v+1}) × (Bool × Bool),o.2.1=true → dc.1 o=0 := by
    rintro ⟨z,D,Y⟩ hD
    change D=true at hD
    subst D
    exact (directions_control_support pHat (fun _ => 1)).2.1 z Y
  refine ⟨d,e,e,d,dc,ct,hAt,hInv,hTwo,?_,⟨hFC,hJC,?_⟩,hMods,?_⟩
  · exact ⟨by rw [hMixed];norm_num,by rw [hMixedRev];norm_num⟩
  · rw [hFirst]
    norm_num
  · intro a ha o ho
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact hSuppD o ho
    · exact hSuppE o ho
    · exact hSuppE o ho
    · exact hSuppD o ho
    · exact hSuppC o ho


/-- [The original main directions retain every clause in the model with the same measure on treated observations](goal).
Assume [a measurable covariate space](hyp:X),
  [the probability reference](hyp:μX),
  [the represented anchor and its original joint density](hyp:P,phat,hp),
  [the original overlap and marginal bounds](hyp:c,l,u,hc,hOverlap,hBounds),
  [a real covariate function bounded below by l and above by u](hyp:qWitness),
  [slicing nondegeneracy](hyp:hNondeg),
  [the positive local radius](hyp:r,hr).
The statistical selectors, coupled laws, experiments and all original conclusions remain unchanged. -/
lemma concrete_att_treated_main_directions {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat)
    (c l u r : ℝ) (hc : Assumptions.AttConstant c)
    (hOverlap : Assumptions.AttAnchorOverlap (fun o => phat (o.1.1,(o.1.2,o.2))) c)
    {qWitness : X → ℝ}
    (hBounds : Assumptions.AttAnchorMarginalBounds (fun o => phat (o.1.1,(o.1.2,o.2)))
      qWitness l u)
    (hNondeg : Assumptions.AttSlicingNondegeneracy μX) (hr : 0 < r) :
    let ell := l*c^2
    let μ := (μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))
    let ν := μX.prod (Measure.count : Measure PUnit.{v+1})
    let Phat : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) := liftAbsentLaw P
    let Qhat : ProbabilityMeasure (X × PUnit.{v+1}) := liftAbsentTarget (attTargetLaw P)
    let pSel : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → (X × PUnit.{v+1}) × (Bool × Bool) → ℝ :=
      absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
    let qSel := applicationDensity ν (fun _ => True)
    let pHat := fun o : (X × PUnit.{v+1}) × (Bool × Bool) => phat (o.1.1,o.2)
    let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) phat r (ell/2) (2*u)) attTargetLaw
    let γ := fun R => Definitions.selectedGamma attGammaSlice (pSel R)
    let χ := Definitions.CsTargetFunctional (fun z h => h z) γ
    Assumptions.MainDirectionsWith μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o,ell/2 ≤ h o ∧ h o ≤ 2*u} (treatedRestrictionModel model Phat) Phat Qhat pSel qSel pHat (qSel Qhat)
      (ReferenceDirectionNormComponents.referenceDensityGauge μ) (ReferenceDirectionNormComponents.referenceDensityGauge ν)
      χ attGammaSlice attAlphaSlice true false := by
  classical
  dsimp only
  let ell := l*c^2
  let μ := (μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))
  let ν := μX.prod (Measure.count : Measure PUnit.{v+1})
  let Phat : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) := liftAbsentLaw P
  let Qhat : ProbabilityMeasure (X × PUnit.{v+1}) := liftAbsentTarget (attTargetLaw P)
  let pSel : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → (X × PUnit.{v+1}) × (Bool × Bool) → ℝ :=
    absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
  let qSel := applicationDensity ν (fun _ => True)
  let pHat := fun o : (X × PUnit.{v+1}) × (Bool × Bool) => phat (o.1.1,o.2)
  let qhat := qSel Qhat
  let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
    (fun _ => True) phat r (ell/2) (2*u)) attTargetLaw
  let γ := fun R => Definitions.selectedGamma attGammaSlice (pSel R)
  let χ := Definitions.CsTargetFunctional (fun z h => h z) γ
  let nG := ReferenceDirectionNormComponents.referenceDensityGauge μ
  let nK := ReferenceDirectionNormComponents.referenceDensityGauge ν
  have hell : 0 < ell := mul_pos hBounds.1 (sq_pos_of_pos hc.1)
  have hBase : RepresentsDensity μ Phat (pSel Phat) :=
    AttPresentationComponents.absent_presentation_represents μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat hp P phat hp
  have hRaw : RepresentsDensity μ Phat pHat :=
    AttPresentationComponents.joint_density_lift μX (Measure.count : Measure (Bool × Bool)) P phat hp
  have hAll (R : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool))) (S : ProbabilityMeasure (X × PUnit.{v+1}))
      (hRS : (R,S) ∈ model) : RepresentsDensity μ R (pSel R) :=
    (AttPresentationComponents.att_lifted_candidate_admissible μX P phat hp r (ell/2) (2*u) (half_pos hell) R S hRS).2.1
  obtain ⟨d₀,d₁,e₀,e₁,dc,ct,hAt,hInv,hTwo,hCurv,hParam,hMods,hSupport⟩ :=
    concrete_att_supported_main_tuple μX P phat hp c l u r hc hOverlap hBounds hNondeg hr
  exact main_conditions_treated_model μX (Measure.count : Measure PUnit.{v+1}) {h | ∀ o,ell/2 ≤ h o ∧ h o ≤ 2*u}
    model Phat Qhat pSel qSel pHat (qSel Qhat) hBase hRaw hAll nG nK χ attGammaSlice attAlphaSlice
    d₀ d₁ e₀ e₁ dc ct hAt hInv hTwo hCurv hParam hMods hSupport


/-- [The original application framework for the model with the same measure on treated observations retains every clause](goal).
Assume [a measurable covariate space](hyp:X),
  [the probability reference](hyp:μX),
  [the represented anchor and its original joint density](hyp:P,phat,hp),
  [the original overlap and marginal bounds](hyp:c,l,u,hc,hOverlap,hBounds),
  [a real covariate function bounded below by l and above by u](hyp:qWitness),
  [slicing nondegeneracy](hyp:hNondeg),
  [the positive local radius](hyp:r,hr),
  [the fixed floor parameter](hyp:floor).
The statistical selectors, coupled laws, experiments and all original conclusions remain unchanged. -/
lemma concrete_att_treated_application_framework {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat)
    (c l u r : ℝ) (hc : Assumptions.AttConstant c)
    (hOverlap : Assumptions.AttAnchorOverlap (fun o => phat (o.1.1,(o.1.2,o.2))) c)
    {qWitness : X → ℝ}
    (hBounds : Assumptions.AttAnchorMarginalBounds (fun o => phat (o.1.1,(o.1.2,o.2)))
      qWitness l u)
    (hNondeg : Assumptions.AttSlicingNondegeneracy μX) (hr : 0 < r) (floor : ℝ) :
    let ell := l*c^2
    let Phat : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) := liftAbsentLaw P
    let Qhat : ProbabilityMeasure (X × PUnit.{v+1}) := liftAbsentTarget (attTargetLaw P)
    let pSel : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → (X × PUnit.{v+1}) × (Bool × Bool) → ℝ :=
      absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
    let qSel := applicationDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) (fun _ => True)
    let fullModel := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) phat r (ell/2) (2*u)) attTargetLaw
    let model := treatedRestrictionModel fullModel Phat
    let γ := fun R => Definitions.selectedGamma attGammaSlice (pSel R)
    let χ := Definitions.CsTargetFunctional (fun z h => h z) γ
    ApplicationFramework μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o,ell/2 ≤ h o ∧ h o ≤ 2*u} model Phat Qhat pSel qSel attGammaSlice attAlphaSlice
      (fun z h => h z) (fun o a => (if o.2.1 then 0 else 1)*((if o.2.2 then 1 else 0)-a)) χ false floor := by
  classical
  dsimp only
  let ell := l*c^2
  let μ := (μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))
  let ν := μX.prod (Measure.count : Measure PUnit.{v+1})
  let Phat : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) := liftAbsentLaw P
  let Qhat : ProbabilityMeasure (X × PUnit.{v+1}) := liftAbsentTarget (attTargetLaw P)
  let p : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → (X × PUnit.{v+1}) × (Bool × Bool) → ℝ :=
    absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
  let q := applicationDensity ν (fun _ => True)
  let fullModel := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
    (fun _ => True) phat r (ell/2) (2*u)) attTargetLaw
  let model := treatedRestrictionModel fullModel Phat
  let M : Set (PUnit.{v+1} × (Bool × Bool) → ℝ) := {h | ∀ o,ell/2 ≤ h o ∧ h o ≤ 2*u}
  let γ := fun R => Definitions.selectedGamma attGammaSlice (p R)
  let χ := Definitions.CsTargetFunctional (fun z h => h z) γ
  let nG := ReferenceDirectionNormComponents.referenceDensityGauge μ
  let nK := ReferenceDirectionNormComponents.referenceDensityGauge ν
  change ApplicationFramework μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
    M model Phat Qhat p q attGammaSlice attAlphaSlice (fun z h => h z) AttScoreComponents.attMeanScore χ false floor
  have hell : 0 < ell := mul_pos hBounds.1 (sq_pos_of_pos hc.1)
  have hG : IsDirectionNorm μ nG := ReferenceDirectionNormComponents.gauge_isDirectionNorm μ
  have hK : IsDirectionNorm ν nK := ReferenceDirectionNormComponents.gauge_isDirectionNorm ν
  have hModG : ∀ (ψ : X → ℝ) (C : ℝ),Measurable ψ → (∀ x,|ψ x| ≤ C) →
      ∀ g : (X × PUnit.{v+1}) × (Bool × Bool) → ℝ,Integrable g μ →
        nG (μ.withDensityᵥ (fun o => ψ o.1.1*g o)) ≤ ENNReal.ofReal C*nG (μ.withDensityᵥ g) := by
    intro ψ C hψ hBound g hg
    exact ReferenceDirectionNormComponents.gauge_modulation μ (fun o => ψ o.1.1) g
      (hψ.comp (measurable_fst.comp measurable_fst)) hg C (fun o => hBound o.1.1)
  have hModK : ∀ (ψ : X → ℝ) (C : ℝ),Measurable ψ → (∀ x,|ψ x| ≤ C) →
      ∀ k : X × PUnit.{v+1} → ℝ,Integrable k ν →
        nK (ν.withDensityᵥ (fun z => ψ z.1*k z)) ≤ ENNReal.ofReal C*nK (ν.withDensityᵥ k) := by
    intro ψ C hψ hBound k hk
    exact ReferenceDirectionNormComponents.gauge_modulation ν (fun z => ψ z.1) k
      (hψ.comp measurable_fst) hk C (fun z => hBound z.1)
  have hPoint := AttLiftedFeasibilityComponents.original_anchor_cell_bounds phat _ c l u hc hOverlap hBounds
  have hLaw : P ∈ applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) phat r (ell/2) (2*u) := by
    refine ⟨phat,hp,True.intro,?_,?_⟩
    · change eLpNorm (fun o => phat o-phat o) ⊤ _ ≤ _
      simp only [sub_self]
      change eLpNorm (0 : X × (Bool × Bool) → ℝ) ⊤ _ ≤ _
      rw [eLpNorm_zero]
      exact bot_le
    · exact ae_of_all _ fun o => ⟨by linarith [(hPoint o).1],by linarith [(hPoint o).2,hBounds.2.1]⟩
  have hFullMem : (Phat,Qhat) ∈ fullModel := ⟨P,hLaw,rfl,rfl⟩
  have hAnchorFull := AttPresentationComponents.att_lifted_candidate_admissible μX P phat hp r (ell/2) (2*u) (half_pos hell) Phat Qhat hFullMem
  have hAnchor := admissible_treated_model μX (Measure.count : Measure PUnit.{v+1}) M fullModel Phat Phat Qhat _ _ hAnchorFull rfl
  have hSelf : p Phat=(fun o => phat (o.1.1,o.2)) := AttUniformNuisanceComponents.absent_anchor_value μX
    (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
  have hAdAll : ∀ PQ ∈ model,Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1})
      (Measure.count : Measure (Bool × Bool)) M model PQ.1 PQ.2 (p PQ.1) (q PQ.2) := by
    intro PQ hPQ
    have hFull := AttPresentationComponents.att_lifted_candidate_admissible μX P phat hp r (ell/2) (2*u) (half_pos hell) PQ.1 PQ.2 hPQ.1
    exact admissible_treated_model μX (Measure.count : Measure PUnit.{v+1}) M fullModel Phat PQ.1 PQ.2 _ _ hFull hPQ.2
  have hQB : ∀ PQ ∈ model,∀ᵐ z ∂ν,|q PQ.2 z| ≤ (2*u)/(ell/2) := by
    intro PQ hPQ
    have h := AttScoreComponents.full_model_target_bounds μX phat r (ell/2) (2*u) (half_pos hell) PQ.1 PQ.2 hPQ.1
    filter_upwards [h] with z hz
    change 2*(ell/2) ≤ q PQ.2 z ∧ q PQ.2 z ≤ (2*u)/(ell/2) at hz
    rw [abs_of_nonneg ((mul_pos (by norm_num : (0 : ℝ) < 2) (half_pos hell)).le.trans hz.1)]
    exact hz.2
  have hOwner := AttOwnerSliceComponents.owner μX (ell/2) (2*u) ((2*u)/(ell/2)) (half_pos hell) model p q hAdAll hQB
  have hSlice := AttOwnerSliceComponents.slice_dependence_of_owner μX M model _ _ _ _ _ _ hOwner
  have hRep := AttOwnerSliceComponents.target_slice_representation μX (ell/2) (2*u) (half_pos hell) model p q hAdAll
  have hRiesz := AttRieszComponents.linear_riesz_objects μX (ell/2) (2*u) ((2*u)/(ell/2)) (half_pos hell) model p q hAdAll hQB
  have hIntegrable := AttRieszComponents.expectations_integrable μX (ell/2) (2*u) ((2*u)/(ell/2)) (half_pos hell) model p q hAdAll hQB
  obtain ⟨d₀,d₁,e₀,e₁,dc,ct,hMain,hInv,hTwo,hCurv,hParam,hMod,hPure⟩ :=
    concrete_att_treated_main_directions μX P phat hp c l u r hc hOverlap hBounds hNondeg hr
  obtain ⟨L₁,L₂,hL₁,hL₂,hFloor,hUniform⟩ := AttUniformNuisanceComponents.uniform_nuisance_regularity
    μX (ell/2) (2*u) ((2*u)/(ell/2)) (half_pos hell) model p q hAdAll hQB Phat (p Phat) (q Qhat) hAnchor.2.1 nG nK hG hK floor
  obtain ⟨hC2,hDeriv,hTaylor,hChanges⟩ := hUniform r ct
  have hDom := AttTargetRegularityComponents.slice_differentiation_under_integral
    μX (ell/2) (2*u) ((2*u)/(ell/2)) (half_pos hell) model p q hAdAll hQB (p Phat) (q Qhat) nG nK hG hK r
  have hTargetC2 := TargetSliceRegularityComponents.target_C2_from_slice_hypotheses μX (Measure.count : Measure PUnit.{v+1})
    (Measure.count : Measure (Bool × Bool)) M model (p Phat) (q Qhat) nG nK r (fun z h => h z) γ
    AttOwnerSliceComponents.attTargetSlice hRep hDom
  obtain ⟨Lχ₂,Lχ₃,hLχ₂,hLχ₃,hHess⟩ := AttTargetHessianComponents.target_hessian_bounds
    μX (ell/2) (2*u) ((2*u)/(ell/2)) (half_pos hell) model p q hAdAll hQB γ hRep (p Phat) (q Qhat) nG nK hG hK
  have hMom : ∀ RS ∈ model,Definitions.ScoreMoment RS.1 γ AttScoreComponents.attMeanScore := by
    intro RS hRS
    have hAd := hAdAll RS hRS
    exact AttScoreComponents.candidate_score_moment μX (ell/2) (2*u) (half_pos hell) model RS.1 RS.2 (p RS.1) (q RS.2) hAd
  refine ⟨nG,nK,AteRieszComponents.referenceFunctionDomain ν,AttOwnerSliceComponents.attTargetSlice,
    r,ct,L₁,L₂,Lχ₂,Lχ₃,d₀,d₁,e₀,e₁,dc,hG,hK,hModG,hModK,hAnchor,
    AttApplicationComponents.att_slice_box_convex (ell/2) (2*u),hOwner,hSlice,hRiesz,hIntegrable,hRep,
    (fun _ _ => rfl),hDom,hFloor,⟨hr,hMain.1,hL₁,hL₂,hLχ₂,hLχ₃⟩,
    hC2,hDeriv,hTaylor,hChanges,hTargetC2,hHess r ct,hMain,?_,?_,hCurv,hParam,hMod rfl,hPure,hMom⟩
  · rw [hSelf]
    exact hInv
  · rw [hSelf]
    exact hTwo


/-- [The full original lifted control-mean lower rate holds in the model with the same measure on treated observations](goal).
Assume [a measurable covariate space](hyp:X),
  [the probability reference](hyp:μX),
  [the represented anchor and its original joint density](hyp:P,phat,hp),
  [the original overlap and marginal bounds](hyp:c,l,u,hc,hOverlap,hBounds),
  [a real covariate function bounded below by l and above by u](hyp:qWitness),
  [slicing nondegeneracy](hyp:hNondeg),
  [the positive local radius](hyp:r,hr),
  [the quantile level and original floor conditions](hyp:ξ,cmin,hξ,hFloor).
The statistical selectors, coupled laws, experiments and all original conclusions remain unchanged. -/
lemma concrete_att_treated_control_lower_rate {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat)
    (c l u r : ℝ) (hc : Assumptions.AttConstant c)
    (hOverlap : Assumptions.AttAnchorOverlap (fun o => phat (o.1.1,(o.1.2,o.2))) c)
    {qWitness : X → ℝ}
    (hBounds : Assumptions.AttAnchorMarginalBounds (fun o => phat (o.1.1,(o.1.2,o.2)))
      qWitness l u)
    (hNondeg : Assumptions.AttSlicingNondegeneracy μX) (hr : 0 < r)
    (ξ cmin : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ) (hFloor : 0 < cmin) :
    let ell := l*c^2
    let Phat : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) := liftAbsentLaw P
    let Qhat : ProbabilityMeasure (X × PUnit.{v+1}) := liftAbsentTarget (attTargetLaw P)
    let p : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → (X × PUnit.{v+1}) × (Bool × Bool) → ℝ :=
      absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
    let q := applicationDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) (fun _ => True)
    let fullModel := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) phat r (ell/2) (2*u)) attTargetLaw
    let model := treatedRestrictionModel fullModel Phat
    let γ := fun R => Definitions.selectedGamma attGammaSlice (p R)
    let α := fun R S => Definitions.selectedAlpha attAlphaSlice (p R) (q S)
    let χ := Definitions.CsTargetFunctional (fun z h => h z) γ
    ConcreteLowerRate χ γ α model Phat Qhat ξ cmin ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false := by
  classical
  dsimp only
  let ell := l*c^2
  let M : Set (PUnit.{v+1} × (Bool × Bool) → ℝ) := {h | ∀ o,ell/2 ≤ h o ∧ h o ≤ 2*u}
  let μ := (μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))
  let ν := μX.prod (Measure.count : Measure PUnit.{v+1})
  let Phat : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) := liftAbsentLaw P
  let Qhat : ProbabilityMeasure (X × PUnit.{v+1}) := liftAbsentTarget (attTargetLaw P)
  let p : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → (X × PUnit.{v+1}) × (Bool × Bool) → ℝ :=
    absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
  let q := applicationDensity ν (fun _ => True)
  let fullModel := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
    (fun _ => True) phat r (ell/2) (2*u)) attTargetLaw
  let model := treatedRestrictionModel fullModel Phat
  let coupling := fun R S => (R,S) ∈ model
  let γ := fun R => Definitions.selectedGamma attGammaSlice (p R)
  let α := fun R S => Definitions.selectedAlpha attAlphaSlice (p R) (q S)
  let χ := Definitions.CsTargetFunctional (fun z h => h z) γ
  let νρ := fun R => conditionalScoreDerivative (Measure.count : Measure (Bool × Bool)) (p R) AttScoreComponents.attMeanScore (γ R)
  let νm := fun R S z => -α R S z*νρ R z
  let γC := fun R => selectedFunctionClass ν (γ R)
  let αC := fun R S => selectedFunctionClass ν (α R S)
  let Γγ := fun (x : X) h => selectedFunctionClass (Measure.count : Measure PUnit.{v+1}) (attGammaSlice x h)
  let Γα := fun (x : X) h k => selectedFunctionClass (Measure.count : Measure PUnit.{v+1}) (attAlphaSlice x h k)
  have hell : 0 < ell := mul_pos hBounds.1 (sq_pos_of_pos hc.1)
  have hFrame : ApplicationFramework μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      M model Phat Qhat p q attGammaSlice attAlphaSlice (fun z h => h z) AttScoreComponents.attMeanScore χ false :=
    concrete_att_treated_application_framework μX P phat hp c l u r hc hOverlap hBounds hNondeg hr 0
  have hAdAll : ∀ PQ ∈ model,Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1})
      (Measure.count : Measure (Bool × Bool)) M model PQ.1 PQ.2 (p PQ.1) (q PQ.2) := by
    intro PQ hPQ
    have hFull := AttPresentationComponents.att_lifted_candidate_admissible μX P phat hp r (ell/2) (2*u) (half_pos hell) PQ.1 PQ.2 hPQ.1
    exact admissible_treated_model μX (Measure.count : Measure PUnit.{v+1}) M fullModel Phat PQ.1 PQ.2 _ _ hFull hPQ.2
  have hModelEq : feasibleModel μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) M p q coupling=model :=
    AteConcreteApplicationComponents.selected_feasible_model_eq μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) M model p q hAdAll
  obtain ⟨normG,normK,domain,Φ,rReg,ct,L₁,L₂,Lχ₂,Lχ₃,d₀,d₁,e₀,e₁,dc,
    hG,hK,hModG,hModK,hAnchor,hConv,hOwner,hSlice,hRiesz,hInt,hRep,_hChiEq,hDom,_hFloorFrame,hNeigh,
    hC2,hDeriv,hTaylor,hChange,hTargetC2,hHessian,hAt,hInv,hTwo,hCurv,hParam,hMod,hPure,hScore⟩ := hFrame
  have hDirections : Assumptions.MainDirectionsWith μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      M model Phat Qhat p q (p Phat) (q Qhat) normG normK χ attGammaSlice attAlphaSlice true false :=
    ⟨d₀,d₁,e₀,e₁,dc,ct,hAt,hInv,hTwo,hCurv,hParam,(fun _ => hMod),hPure⟩
  have hSelf : p Phat=(fun o => phat (o.1.1,o.2)) := AttUniformNuisanceComponents.absent_anchor_value μX
    (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
  have hPoint := AttLiftedFeasibilityComponents.original_anchor_cell_bounds phat _ c l u hc hOverlap hBounds
  let b₁ := max (2*u) ((2*u)/(ell/2))
  have hb₁ : ell/2 ≤ b₁ := by
    obtain ⟨o⟩ := P.nonempty
    have hL : ell/2 ≤ 2*u := by linarith [(hPoint o).1,(hPoint o).2,hBounds.2.1]
    exact hL.trans (le_max_left _ _)
  have hDensity : Assumptions.DensityBounded μ ν Phat Qhat (p Phat) (q Qhat) := by
    refine ⟨ell/2,b₁,hAnchor.2.1,hAnchor.2.2.1,half_pos hell,hb₁,?_,?_⟩
    · rw [hSelf]
      exact ae_of_all _ fun o => ⟨by linarith [(hPoint (o.1.1,o.2)).1],
        (hPoint (o.1.1,o.2)).2.trans ((by linarith [hBounds.2.1] : u ≤ 2*u).trans (le_max_left _ _))⟩
    · have hB := AttScoreComponents.full_model_target_bounds μX phat r (ell/2) (2*u) (half_pos hell) Phat Qhat hAnchor.1.1
      filter_upwards [hB] with z hz
      change 2*(ell/2) ≤ q Qhat z ∧ q Qhat z ≤ (2*u)/(ell/2) at hz
      exact ⟨by linarith [hz.1],hz.2.trans (le_max_right _ _)⟩
  have hNontrivial : Assumptions.CondSpaceNontrivial μX := by
    simpa only [Assumptions.CondSpaceNontrivial,Definitions.NondegeneracyIndex] using Classical.choice hNondeg.2
  obtain ⟨_δ,_hδ,C,hC,hRate⟩ := MainMixedBias
    (μ₁ := μX) (μ₂ := (Measure.count : Measure PUnit.{v+1})) (μW := (Measure.count : Measure (Bool × Bool)))
    (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat)
    (normG := normG) (normK := normK) (m₁ := (fun z h => h z)) (ρ := AttScoreComponents.attMeanScore)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γC) (αClass := αC)
    (Γγ := Γγ) (Γα := Γα) (valueγ := attGammaSlice) (valueα := attAlphaSlice)
    (Φ := Φ) (r := rReg) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (cmin := cmin) (ξ := ξ)
    (h_anchor := by simpa only [hModelEq] using hAnchor)
    (h_normG := hG) (h_normK := hK) (h_normModG := hModG) (h_normModK := hModK)
    (h_density := hDensity) (h_nontrivial := hNontrivial) (h_convex := hConv)
    (h_slice := by simpa only [hModelEq] using hSlice)
    (h_riesz := by simpa only [hModelEq] using hRiesz)
    (h_integrable := by simpa only [hModelEq] using hInt)
    (h_representation := by simpa only [hModelEq] using hRep)
    (h_dominated := by simpa only [hModelEq] using hDom)
    (h_neighborhood := hNeigh)
    (h_nuisanceC2 := by simpa only [hModelEq] using hC2)
    (h_nuisanceBounds := by simpa only [hModelEq] using hDeriv)
    (h_remainder := by simpa only [hModelEq] using hTaylor)
    (h_change := by simpa only [hModelEq] using hChange)
    (h_targetC2 := by simpa only [hModelEq] using hTargetC2)
    (h_hessian := by simpa only [hModelEq] using hHessian)
    (h_directions := by simpa only [hModelEq] using hDirections)
    (h_owner := by simpa only [hModelEq] using hOwner)
    (h_quantile := hξ) (h_floorConstant := hFloor)
    (h_affine := AttScoreComponents.score_affine)
    (h_score := by simpa only [hModelEq] using hScore)
  refine ⟨C,hC,?_⟩
  intro εγ εα hRegime
  have hReg := AteConcreteApplicationComponents.example_regime_main_floor cmin εγ εα hRegime
  obtain ⟨N,hLarge⟩ := hRate εγ εα hReg.1 hReg.2
  refine ⟨N,?_⟩
  intro n hn hN
  have hBound := hLarge n hn hN
  simp only [hModelEq] at hBound
  change ENNReal.ofReal (C*((εγ n : ℝ)*(εα n : ℝ)+0+(Real.sqrt n)⁻¹)) ≤ _
  simpa only [add_zero,csRiskAt,dif_pos hN] using hBound

end Papers.GeneralFunctional.AttSuppliedDensityComponents.AttHardClassComponents

namespace Papers.GeneralFunctional.AttSuppliedDensityComponents.AttThetaComponents
open Papers.GeneralFunctional.AttThetaComponents

/-- [The full original ATT lower rate holds in the lifted independent experiment](goal).
Assume [a measurable covariate space](hyp:X),
  [the probability reference](hyp:μX),
  [the represented anchor and its original joint density](hyp:P,phat,hp),
  [the original overlap and marginal bounds](hyp:c,l,u,hc,hOverlap,hBounds),
  [a real covariate function bounded below by l and above by u](hyp:qWitness),
  [slicing nondegeneracy](hyp:hNondeg),
  [the positive local radius](hyp:r,hr),
  [the quantile level and original floor conditions](hyp:ξ,cmin,hξ,hFloor).
The statistical selectors, coupled laws, experiments and all original conclusions remain unchanged. -/
lemma concrete_att_lifted_att_lower_rate {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat)
    (c l u r : ℝ) (hc : Assumptions.AttConstant c)
    (hOverlap : Assumptions.AttAnchorOverlap (fun o => phat (o.1.1,(o.1.2,o.2))) c)
    {qWitness : X → ℝ}
    (hBounds : Assumptions.AttAnchorMarginalBounds (fun o => phat (o.1.1,(o.1.2,o.2)))
      qWitness l u)
    (hNondeg : Assumptions.AttSlicingNondegeneracy μX) (hr : 0 < r)
    (ξ cmin : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ) (hFloor : 0 < cmin) :
    let ell := l*c^2
    let Phat : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) := liftAbsentLaw P
    let Qhat : ProbabilityMeasure (X × PUnit.{v+1}) := liftAbsentTarget (attTargetLaw P)
    let p : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → (X × PUnit.{v+1}) × (Bool × Bool) → ℝ :=
      absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
    let q := applicationDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) (fun _ => True)
    let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) phat r (ell/2) (2*u)) attTargetLaw
    let γ := fun R => Definitions.selectedGamma attGammaSlice (p R)
    let α := fun R S => Definitions.selectedAlpha attAlphaSlice (p R) (q S)
    let χ := Definitions.CsTargetFunctional (fun z h => h z) γ
    let θ := fun (R : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool))) (_Q : ProbabilityMeasure (X × PUnit.{v+1})) =>
      (∫ o,(if o.2.2 then (1 : ℝ) else 0) ∂
        (((R : Measure ((X × PUnit.{v+1}) × (Bool × Bool))) {o | o.2.1=true})⁻¹ •
          (R : Measure ((X × PUnit.{v+1}) × (Bool × Bool))).restrict {o | o.2.1=true}))-χ R (attTargetLaw R)
    ConcreteLowerRate θ γ α model Phat Qhat ξ cmin ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false := by
  classical
  dsimp only
  let ell := l*c^2
  let laws := applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) phat r (ell/2) (2*u)
  let Phat : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) := liftAbsentLaw P
  let Qhat : ProbabilityMeasure (X × PUnit.{v+1}) := liftAbsentTarget (attTargetLaw P)
  let p : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → (X × PUnit.{v+1}) × (Bool × Bool) → ℝ :=
    absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
  let q := applicationDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) (fun _ => True)
  let model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit.{v+1})) :=
    absentModel laws attTargetLaw
  let hard := AttHardClassComponents.treatedRestrictionModel model Phat
  let γ := fun R => Definitions.selectedGamma attGammaSlice (p R)
  let α := fun R S => Definitions.selectedAlpha attAlphaSlice (p R) (q S)
  let χ := Definitions.CsTargetFunctional (fun z h => h z) γ
  let θ := fun (R : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool))) (_Q : ProbabilityMeasure (X × PUnit.{v+1})) =>
    (∫ o,(if o.2.2 then (1 : ℝ) else 0) ∂
      (((R : Measure ((X × PUnit.{v+1}) × (Bool × Bool))) {o | o.2.1=true})⁻¹ •
        (R : Measure ((X × PUnit.{v+1}) × (Bool × Bool))).restrict {o | o.2.1=true}))-χ R (attTargetLaw R)
  let hξPos : 0 < ξ ∧ ξ < 1 := ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩
  have hell : 0 < ell := mul_pos hBounds.1 (sq_pos_of_pos hc.1)
  have hHardRate : ConcreteLowerRate χ γ α hard Phat Qhat ξ cmin hξPos false :=
    Papers.GeneralFunctional.AttSuppliedDensityComponents.AttHardClassComponents.concrete_att_treated_control_lower_rate μX P phat hp c l u r hc hOverlap hBounds hNondeg hr ξ cmin hξ hFloor
  obtain ⟨C,hC,hRate⟩ := hHardRate
  refine ⟨C,hC,?_⟩
  intro εγ εα hRegime
  obtain ⟨N,hLarge⟩ := hRate εγ εα hRegime
  refine ⟨N,?_⟩
  intro n hn hN
  let hClass := fittedUncertaintyClass hard γ α (γ Phat) (α Phat Qhat) (εγ n) (εα n)
  let fClass := fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ n) (εα n)
  have hCoupled : ∀ RS ∈ hClass,RS.2=attTargetLaw RS.1 := by
    intro RS hRS
    obtain ⟨R,hR,hObs,hCov⟩ := hRS.1.1
    change RS.1=liftAbsentLaw R at hObs
    change RS.2=liftAbsentTarget (attTargetLaw R) at hCov
    have hPos := AttLawComponents.candidate_treated_positive μX phat r (ell/2) (2*u) (half_pos hell) R hR
    rw [hObs,hCov,att_target_law_lift R hPos]
  have hRestr : ∀ RS ∈ hClass,(Phat : Measure ((X × PUnit.{v+1}) × (Bool × Bool))).restrict {o | o.2.1=true}=
      (RS.1 : Measure ((X × PUnit.{v+1}) × (Bool × Bool))).restrict {o | o.2.1=true} := by
    intro RS hRS
    exact hRS.1.2
  have hRiskEq : Definitions.CsMinimaxRisk θ n hN ξ hξPos hClass=Definitions.CsMinimaxRisk χ n hN ξ hξPos hClass :=
    AttHardClassComponents.att_minimax_eq_control_on_treated_class Phat χ n hN ξ hξPos hClass hCoupled hRestr
  have hClassSub : hClass ⊆ fClass := AttRateTransportComponents.fitted_class_mono_model hard model (fun _ h => h.1)
    γ α (γ Phat) (α Phat Qhat) (εγ n) (εα n)
  have hRiskMono := MainRateComponents.cs_minimax_mono_class θ n hN ξ hξPos hClass fClass hClassSub
  have hB := hLarge n hn hN
  simp only [csRiskAt,dif_pos hN] at hB ⊢
  rw [← hRiskEq] at hB
  exact hB.trans hRiskMono


/-- [The full original ATT lower rate transfers to the flat observation experiment](goal).
Assume [a measurable covariate space](hyp:X),
  [the probability reference](hyp:μX),
  [the represented anchor and its original joint density](hyp:P,phat,hp),
  [the original overlap and marginal bounds](hyp:c,l,u,hc,hOverlap,hBounds),
  [a real covariate function bounded below by l and above by u](hyp:qWitness),
  [slicing nondegeneracy](hyp:hNondeg),
  [the positive local radius](hyp:r,hr),
  [the quantile level and original floor conditions](hyp:ξ,cmin,hξ,hFloor).
The statistical selectors, coupled laws, experiments and all original conclusions remain unchanged. -/
lemma concrete_att_flat_att_lower_rate {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat)
    (c l u r : ℝ) (hc : Assumptions.AttConstant c)
    (hOverlap : Assumptions.AttAnchorOverlap (fun o => phat (o.1.1,(o.1.2,o.2))) c)
    {qWitness : X → ℝ}
    (hBounds : Assumptions.AttAnchorMarginalBounds (fun o => phat (o.1.1,(o.1.2,o.2)))
      qWitness l u)
    (hNondeg : Assumptions.AttSlicingNondegeneracy μX) (hr : 0 < r)
    (ξ cmin : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ) (hFloor : 0 < cmin) :
    let p := anchoredApplicationDensity (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) P phat
    let q := applicationDensity μX (fun _ => True)
    let laws := applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) phat r (l*c^2/2) (2*u)
    let model := coupledApplicationClass laws attTargetLaw
    let γ := fun R x => p R (x,(false,true))/(p R (x,(false,false))+p R (x,(false,true)))
    let α := fun R Q x => q Q x/(p R (x,(false,false))+p R (x,(false,true)))
    let χ := fun R (Q : ProbabilityMeasure X) => ∫ x,γ R x ∂(Q : Measure X)
    let θ := fun (R : ProbabilityMeasure (X × (Bool × Bool))) (_Q : ProbabilityMeasure X) =>
      (∫ o,(if o.2.2 then (1 : ℝ) else 0) ∂
        (((R : Measure (X × (Bool × Bool))) {o | o.2.1=true})⁻¹ •
          (R : Measure (X × (Bool × Bool))).restrict {o | o.2.1=true}))-χ R (attTargetLaw R)
    ConcreteLowerRate θ γ α model P (attTargetLaw P) ξ cmin ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false := by
  classical
  dsimp only
  let ell := l*c^2
  let laws := applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) phat r (ell/2) (2*u)
  let pF := anchoredApplicationDensity (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) P phat
  let qF := applicationDensity μX (fun _ => True)
  let pL : ProbabilityMeasure ((X × PUnit.{1}) × (Bool × Bool)) → (X × PUnit.{1}) × (Bool × Bool) → ℝ :=
    absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
  let qL := applicationDensity (μX.prod (Measure.count : Measure PUnit.{1})) (fun _ => True)
  let gF := fun R x => pF R (x,(false,true))/(pF R (x,(false,false))+pF R (x,(false,true)))
  let aF := fun R Q x => qF Q x/(pF R (x,(false,false))+pF R (x,(false,true)))
  let gL := fun R => Definitions.selectedGamma attGammaSlice (pL R)
  let aL := fun R Q => Definitions.selectedAlpha attAlphaSlice (pL R) (qL Q)
  let χF := fun R (Q : ProbabilityMeasure X) => ∫ x,gF R x ∂(Q : Measure X)
  let χL := Definitions.CsTargetFunctional (fun z h => h z) gL
  let θF := fun (R : ProbabilityMeasure (X × (Bool × Bool))) (_Q : ProbabilityMeasure X) =>
    (∫ o,(if o.2.2 then (1 : ℝ) else 0) ∂
      (((R : Measure (X × (Bool × Bool))) {o | o.2.1=true})⁻¹ •
        (R : Measure (X × (Bool × Bool))).restrict {o | o.2.1=true}))-χF R (attTargetLaw R)
  let θL := fun (R : ProbabilityMeasure ((X × PUnit.{1}) × (Bool × Bool))) (_Q : ProbabilityMeasure (X × PUnit.{1})) =>
    (∫ o,(if o.2.2 then (1 : ℝ) else 0) ∂
      (((R : Measure ((X × PUnit.{1}) × (Bool × Bool))) {o | o.2.1=true})⁻¹ •
        (R : Measure ((X × PUnit.{1}) × (Bool × Bool))).restrict {o | o.2.1=true}))-χL R (attTargetLaw R)
  let mF := coupledApplicationClass laws attTargetLaw
  let mL : Set (ProbabilityMeasure ((X × PUnit.{1}) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit.{1})) :=
    absentModel laws attTargetLaw
  let hξPos : 0 < ξ ∧ ξ < 1 := ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩
  have hell : 0 < ell := mul_pos hBounds.1 (sq_pos_of_pos hc.1)
  have hFrame : ApplicationFramework μX (Measure.count : Measure PUnit.{1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o,ell/2 ≤ h o ∧ h o ≤ 2*u} mL (liftAbsentLaw P) (liftAbsentTarget (attTargetLaw P)) pL qL
      attGammaSlice attAlphaSlice (fun z h => h z)
      (fun o a => (if o.2.1 then 0 else 1)*((if o.2.2 then 1 else 0)-a)) χL false :=
    Papers.GeneralFunctional.AttSuppliedDensityComponents.AttApplicationComponents.concrete_att_application_framework μX P phat hp c l u r hc hOverlap hBounds hNondeg hr 0
  obtain ⟨_nG,_nK,_domain,_Φ,_rReg,_ct,_L₁,_L₂,_Lχ₂,_Lχ₃,_d₀,_d₁,_e₀,_e₁,_dc,
    _hG,_hK,_hModG,_hModK,hAnchor,_hRest⟩ := hFrame
  have hPmem : P ∈ laws := by
    obtain ⟨R,hR,hPR,_hQR⟩ := hAnchor.1
    have hEq : P=R := AttLawComponents.lifted_law_injective hPR
    rwa [← hEq] at hR
  have hLiftRate : ConcreteLowerRate θL gL aL mL (liftAbsentLaw P) (liftAbsentTarget (attTargetLaw P)) ξ cmin hξPos false :=
    concrete_att_lifted_att_lower_rate μX P phat hp c l u r hc hOverlap hBounds hNondeg hr ξ cmin hξ hFloor
  obtain ⟨C,hC,hRate⟩ := hLiftRate
  refine ⟨C,hC,?_⟩
  intro εγ εα hRegime
  obtain ⟨N,hLarge⟩ := hRate εγ εα hRegime
  refine ⟨N,?_⟩
  intro n hn hN
  let fClass := fittedUncertaintyClass mF gF aF (gF P) (aF P (attTargetLaw P)) (εγ n) (εα n)
  let lClass := fittedUncertaintyClass mL gL aL (gL (liftAbsentLaw P))
    (aL (liftAbsentLaw P) (liftAbsentTarget (attTargetLaw P))) (εγ n) (εα n)
  let Φ : (ProbabilityMeasure (X × (Bool × Bool)) × ProbabilityMeasure X) →
      (ProbabilityMeasure ((X × PUnit.{1}) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit.{1})) :=
    fun RS => (liftAbsentLaw RS.1,liftAbsentTarget RS.2)
  let drop := AttRateTransportComponents.sampleMap (fun o : (X × PUnit.{1}) × (Bool × Bool) => (o.1.1,o.2)) Prod.fst n
  have hDrop : Measurable drop := AttRateTransportComponents.sample_map_measurable _ _
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd) measurable_fst n
  have hCover : ∀ PQ ∈ lClass,∃ RS ∈ fClass,Φ RS=PQ :=
    AttRateTransportComponents.att_fitted_class_lift_cover μX P phat hp r (ell/2) (2*u) (half_pos hell) hPmem (εγ n) (εα n)
  have hExperiment : ∀ RS ∈ fClass,(jointSampleLaw (Φ RS).1 (Φ RS).2 n).map drop=jointSampleLaw RS.1 RS.2 n := by
    intro RS _hRS
    exact AttRateTransportComponents.singleton_joint_sample_drop RS.1 RS.2 n
  have hTarget : ∀ RS ∈ fClass,θL (Φ RS).1 (Φ RS).2=θF RS.1 RS.2 := by
    intro RS hRS
    have hPos := AttLawComponents.candidate_treated_positive μX phat r (ell/2) (2*u) (half_pos hell) RS.1 hRS.1.1
    have hChi : χL (liftAbsentLaw RS.1) (liftAbsentTarget (attTargetLaw RS.1))=χF RS.1 (attTargetLaw RS.1) :=
      AttRateTransportComponents.control_target_lift μX P phat hp.1 RS.1 (attTargetLaw RS.1)
    change (∫ o,(if o.2.2 then (1 : ℝ) else 0) ∂
        (((liftAbsentLaw RS.1 : Measure ((X × PUnit.{1}) × (Bool × Bool))) {o | o.2.1=true})⁻¹ •
          (liftAbsentLaw RS.1 : Measure ((X × PUnit.{1}) × (Bool × Bool))).restrict {o | o.2.1=true}))-
      χL (liftAbsentLaw RS.1) (attTargetLaw (liftAbsentLaw RS.1))=
      (∫ o,(if o.2.2 then (1 : ℝ) else 0) ∂
        (((RS.1 : Measure (X × (Bool × Bool))) {o | o.2.1=true})⁻¹ •
          (RS.1 : Measure (X × (Bool × Bool))).restrict {o | o.2.1=true}))-χF RS.1 (attTargetLaw RS.1)
    rw [treated_mean_lift,att_target_law_lift RS.1 hPos,hChi]
  have hRisk : Definitions.CsMinimaxRisk θL n hN ξ hξPos lClass ≤ Definitions.CsMinimaxRisk θF n hN ξ hξPos fClass :=
    AttRateTransportComponents.cs_minimax_le_of_experiment_map θF θL n hN ξ hξPos fClass lClass Φ drop hDrop hCover hExperiment hTarget
  have hB := hLarge n hn hN
  simp only [csRiskAt,dif_pos hN] at hB ⊢
  exact hB.trans hRisk

end Papers.GeneralFunctional.AttSuppliedDensityComponents.AttThetaComponents

namespace Papers.GeneralFunctional.AttSuppliedDensityComponents
variable {X : Type*} [MeasurableSpace X]

/-- [An ATT framework exists, and the control-mean and ATT minimax quantile risks have lower rate given by the product of nuisance errors plus the inverse square root of sample size](goal).
Assume a measurable covariate space,
  [the probability reference](hyp:μX),
  [the represented anchor and its original joint density](hyp:Phat,phat,hp),
  [the original overlap and marginal bounds](hyp:c,l,u,hc,hoverlap,hb),
  [a real covariate function bounded below by l and above by u](hyp:qWitness),
  [slicing nondegeneracy](hyp:hnondeg),
  [the quantile level and original floor conditions](hyp:ξ,cmin,hξ,hfloor).
The statistical selectors, coupled laws, experiments and all original conclusions remain unchanged. -/
theorem Att
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat phat)
    (c l u ξ cmin : ℝ) (hc : Assumptions.AttConstant c)
    (hoverlap : Assumptions.AttAnchorOverlap (fun o => phat (o.1.1, (o.1.2, o.2))) c)
    {qWitness : X → ℝ}
    (hb : Assumptions.AttAnchorMarginalBounds
      (fun o => phat (o.1.1, (o.1.2, o.2)))
      qWitness l u)
    (hnondeg : Assumptions.AttSlicingNondegeneracy μX)
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hfloor : 0 < cmin) :
    ∃ r : ℝ, 0 < r ∧
    let μ := μX.prod (Measure.count : Measure (Bool × Bool))
    let p := anchoredApplicationDensity μ (fun _ => True) Phat phat
    let q := applicationDensity μX (fun _ => True)
    let laws := applicationLawClass μ (fun _ => True) phat r (l * c ^ 2 / 2) (2 * u)
    let model := coupledApplicationClass laws attTargetLaw
    let γ := fun P x => p P (x, (false, true)) / (p P (x, (false, false)) + p P (x, (false, true)))
    let α := fun P Q x => q Q x / (p P (x, (false, false)) + p P (x, (false, true)))
    let χ := fun P (Q : ProbabilityMeasure X) => ∫ x, γ P x ∂(Q : Measure X)
    let θ := fun (P : ProbabilityMeasure (X × (Bool × Bool))) (_Q : ProbabilityMeasure X) =>
      (∫ o, (if o.2.2 then (1 : ℝ) else 0) ∂
        (((P : Measure (X × (Bool × Bool))) {o | o.2.1 = true})⁻¹ •
          (P : Measure (X × (Bool × Bool))).restrict {o | o.2.1 = true})) -
        χ P (attTargetLaw P)
    let plift := absentPresentation μX (Measure.count : Measure (Bool × Bool))
      (fun _ => True) Phat phat
    let qlift := applicationDensity (μX.prod absentReference) (fun _ => True)
    let mlift := absentModel laws attTargetLaw
    let χlift := fun P Q => Definitions.CsTargetFunctional (fun z h => h z)
      (fun R => Definitions.selectedGamma attGammaSlice (plift R)) P Q
    ApplicationFramework μX absentReference (Measure.count : Measure (Bool × Bool))
      {h | ∀ o, l * c ^ 2 / 2 ≤ h o ∧ h o ≤ 2 * u} mlift
      (liftAbsentLaw Phat) (liftAbsentTarget (attTargetLaw Phat)) plift qlift
      attGammaSlice attAlphaSlice (fun z h => h z)
      (fun o a => (if o.2.1 then 0 else 1) * ((if o.2.2 then 1 else 0) - a)) χlift false ∧
    ConcreteLowerRate χ γ α model Phat (attTargetLaw Phat) ξ cmin
      ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false ∧
    ConcreteLowerRate θ γ α model Phat (attTargetLaw Phat) ξ cmin
      ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false := by
  refine ⟨1,by norm_num,?_⟩
  dsimp only
  refine ⟨?_,?_,?_⟩
  · exact Papers.GeneralFunctional.AttSuppliedDensityComponents.AttApplicationComponents.concrete_att_application_framework μX Phat phat hp c l u 1 hc hoverlap hb hnondeg (by norm_num) 0
  · exact Papers.GeneralFunctional.AttSuppliedDensityComponents.AttRateTransportComponents.concrete_att_flat_control_lower_rate μX Phat phat hp c l u 1 hc hoverlap hb hnondeg (by norm_num) ξ cmin hξ hfloor
  · exact Papers.GeneralFunctional.AttSuppliedDensityComponents.AttThetaComponents.concrete_att_flat_att_lower_rate μX Phat phat hp c l u 1 hc hoverlap hb hnondeg (by norm_num) ξ cmin hξ hfloor

/-- [An ATT framework exists, and both the control-mean and ATT minimax lower rates hold for the actual treated-covariate coupling with a supplied certified density version](goal).
Assume a measurable covariate space,
  [the probability reference](hyp:μX),
  [the represented anchor and its original joint density](hyp:Phat,phat,hp),
  [the original overlap and marginal bounds](hyp:c,l,u,hc,hoverlap,hb),
  [a real covariate function bounded below by l and above by u](hyp:qWitness),
  [slicing nondegeneracy](hyp:hnondeg),
  [the quantile level and original floor conditions](hyp:ξ,cmin,hξ,hfloor),
  [its actual target-law density certificate](hyp:_hqWitness).
The statistical selectors, coupled laws, experiments and all original conclusions remain unchanged. -/
theorem AttSuppliedTargetDensity
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat phat)
    (c l u ξ cmin : ℝ) (hc : Assumptions.AttConstant c)
    (hoverlap : Assumptions.AttAnchorOverlap (fun o => phat (o.1.1, (o.1.2, o.2))) c)
    (qWitness : X → ℝ)
    (_hqWitness : RepresentsDensity μX (attTargetLaw Phat) qWitness)
    (hb : Assumptions.AttAnchorMarginalBounds
      (fun o => phat (o.1.1, (o.1.2, o.2)))
      qWitness l u)
    (hnondeg : Assumptions.AttSlicingNondegeneracy μX)
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hfloor : 0 < cmin) :
    ∃ r : ℝ, 0 < r ∧
    let μ := μX.prod (Measure.count : Measure (Bool × Bool))
    let p := anchoredApplicationDensity μ (fun _ => True) Phat phat
    let q := applicationDensity μX (fun _ => True)
    let laws := applicationLawClass μ (fun _ => True) phat r (l * c ^ 2 / 2) (2 * u)
    let model := coupledApplicationClass laws attTargetLaw
    let γ := fun P x => p P (x, (false, true)) / (p P (x, (false, false)) + p P (x, (false, true)))
    let α := fun P Q x => q Q x / (p P (x, (false, false)) + p P (x, (false, true)))
    let χ := fun P (Q : ProbabilityMeasure X) => ∫ x, γ P x ∂(Q : Measure X)
    let θ := fun (P : ProbabilityMeasure (X × (Bool × Bool))) (_Q : ProbabilityMeasure X) =>
      (∫ o, (if o.2.2 then (1 : ℝ) else 0) ∂
        (((P : Measure (X × (Bool × Bool))) {o | o.2.1 = true})⁻¹ •
          (P : Measure (X × (Bool × Bool))).restrict {o | o.2.1 = true})) -
        χ P (attTargetLaw P)
    let plift := absentPresentation μX (Measure.count : Measure (Bool × Bool))
      (fun _ => True) Phat phat
    let qlift := applicationDensity (μX.prod absentReference) (fun _ => True)
    let mlift := absentModel laws attTargetLaw
    let χlift := fun P Q => Definitions.CsTargetFunctional (fun z h => h z)
      (fun R => Definitions.selectedGamma attGammaSlice (plift R)) P Q
    ApplicationFramework μX absentReference (Measure.count : Measure (Bool × Bool))
      {h | ∀ o, l * c ^ 2 / 2 ≤ h o ∧ h o ≤ 2 * u} mlift
      (liftAbsentLaw Phat) (liftAbsentTarget (attTargetLaw Phat)) plift qlift
      attGammaSlice attAlphaSlice (fun z h => h z)
      (fun o a => (if o.2.1 then 0 else 1) * ((if o.2.2 then 1 else 0) - a)) χlift false ∧
    ConcreteLowerRate χ γ α model Phat (attTargetLaw Phat) ξ cmin
      ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false ∧
    ConcreteLowerRate θ γ α model Phat (attTargetLaw Phat) ξ cmin
      ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false  := by
  exact Papers.GeneralFunctional.AttSuppliedDensityComponents.Att μX Phat phat hp
    c l u ξ cmin hc hoverlap (qWitness := qWitness) hb hnondeg hξ hfloor

/-- [The ATT framework and both complete minimax lower rates hold at any supplied positive locality radius, with actual treated-covariate coupling and the certified density version](goal).
Assume a measurable covariate space,
  [the probability reference](hyp:μX),
  [the represented anchor and its original joint density](hyp:Phat,phat,hp),
  [the original overlap and marginal bounds](hyp:c,l,u,hc,hoverlap,hb),
  [a real covariate function bounded below by l and above by u](hyp:qWitness),
  [slicing nondegeneracy](hyp:hnondeg),
  [the positive local radius](hyp:r,hr),
  [the quantile level and original floor conditions](hyp:ξ,cmin,hξ,hfloor),
  [its actual target-law density certificate](hyp:_hqWitness).
The statistical selectors, coupled laws, experiments and all original conclusions remain unchanged. -/
theorem AttSuppliedTargetDensityForRadius
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat phat)
    (c l u ξ cmin : ℝ) (hc : Assumptions.AttConstant c)
    (hoverlap : Assumptions.AttAnchorOverlap (fun o => phat (o.1.1, (o.1.2, o.2))) c)
    (qWitness : X → ℝ)
    (_hqWitness : RepresentsDensity μX (attTargetLaw Phat) qWitness)
    (hb : Assumptions.AttAnchorMarginalBounds
      (fun o => phat (o.1.1, (o.1.2, o.2)))
      qWitness l u)
    (hnondeg : Assumptions.AttSlicingNondegeneracy μX)
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hfloor : 0 < cmin)
    (r : ℝ) (hr : 0 < r) :
    let μ := μX.prod (Measure.count : Measure (Bool × Bool))
    let p := anchoredApplicationDensity μ (fun _ => True) Phat phat
    let q := applicationDensity μX (fun _ => True)
    let laws := applicationLawClass μ (fun _ => True) phat r (l * c ^ 2 / 2) (2 * u)
    let model := coupledApplicationClass laws attTargetLaw
    let γ := fun P x => p P (x, (false, true)) / (p P (x, (false, false)) + p P (x, (false, true)))
    let α := fun P Q x => q Q x / (p P (x, (false, false)) + p P (x, (false, true)))
    let χ := fun P (Q : ProbabilityMeasure X) => ∫ x, γ P x ∂(Q : Measure X)
    let θ := fun (P : ProbabilityMeasure (X × (Bool × Bool))) (_Q : ProbabilityMeasure X) =>
      (∫ o, (if o.2.2 then (1 : ℝ) else 0) ∂
        (((P : Measure (X × (Bool × Bool))) {o | o.2.1 = true})⁻¹ •
          (P : Measure (X × (Bool × Bool))).restrict {o | o.2.1 = true})) -
        χ P (attTargetLaw P)
    let plift := absentPresentation μX (Measure.count : Measure (Bool × Bool))
      (fun _ => True) Phat phat
    let qlift := applicationDensity (μX.prod absentReference) (fun _ => True)
    let mlift := absentModel laws attTargetLaw
    let χlift := fun P Q => Definitions.CsTargetFunctional (fun z h => h z)
      (fun R => Definitions.selectedGamma attGammaSlice (plift R)) P Q
    ApplicationFramework μX absentReference (Measure.count : Measure (Bool × Bool))
      {h | ∀ o, l * c ^ 2 / 2 ≤ h o ∧ h o ≤ 2 * u} mlift
      (liftAbsentLaw Phat) (liftAbsentTarget (attTargetLaw Phat)) plift qlift
      attGammaSlice attAlphaSlice (fun z h => h z)
      (fun o a => (if o.2.1 then 0 else 1) * ((if o.2.2 then 1 else 0) - a)) χlift false ∧
    ConcreteLowerRate χ γ α model Phat (attTargetLaw Phat) ξ cmin
      ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false ∧
    ConcreteLowerRate θ γ α model Phat (attTargetLaw Phat) ξ cmin
      ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · exact Papers.GeneralFunctional.AttSuppliedDensityComponents.AttApplicationComponents.concrete_att_application_framework μX Phat phat hp c l u r hc hoverlap hb hnondeg hr 0
  · exact Papers.GeneralFunctional.AttSuppliedDensityComponents.AttRateTransportComponents.concrete_att_flat_control_lower_rate μX Phat phat hp c l u r hc hoverlap hb hnondeg hr ξ cmin hξ hfloor
  · exact Papers.GeneralFunctional.AttSuppliedDensityComponents.AttThetaComponents.concrete_att_flat_att_lower_rate μX Phat phat hp c l u r hc hoverlap hb hnondeg hr ξ cmin hξ hfloor

end Papers.GeneralFunctional.AttSuppliedDensityComponents

#print axioms Papers.GeneralFunctional.AttSuppliedDensityComponents.AttMainDirectionComponents.original_anchor_balanced_sign
#print axioms Papers.GeneralFunctional.AttSuppliedDensityComponents.AttMainDirectionComponents.concrete_att_main_directions
#print axioms Papers.GeneralFunctional.AttSuppliedDensityComponents.AttApplicationComponents.concrete_att_application_framework
#print axioms Papers.GeneralFunctional.AttSuppliedDensityComponents.AttApplicationComponents.concrete_att_lifted_lower_rate
#print axioms Papers.GeneralFunctional.AttSuppliedDensityComponents.AttRateTransportComponents.concrete_att_flat_control_lower_rate
#print axioms Papers.GeneralFunctional.AttSuppliedDensityComponents.AttHardClassComponents.concrete_att_supported_main_tuple
#print axioms Papers.GeneralFunctional.AttSuppliedDensityComponents.AttHardClassComponents.concrete_att_treated_main_directions
#print axioms Papers.GeneralFunctional.AttSuppliedDensityComponents.AttHardClassComponents.concrete_att_treated_application_framework
#print axioms Papers.GeneralFunctional.AttSuppliedDensityComponents.AttHardClassComponents.concrete_att_treated_control_lower_rate
#print axioms Papers.GeneralFunctional.AttSuppliedDensityComponents.AttThetaComponents.concrete_att_lifted_att_lower_rate
#print axioms Papers.GeneralFunctional.AttSuppliedDensityComponents.AttThetaComponents.concrete_att_flat_att_lower_rate
#print axioms Papers.GeneralFunctional.AttSuppliedDensityComponents.Att

#print axioms Papers.GeneralFunctional.AttSuppliedDensityComponents.AttSuppliedTargetDensity

#print axioms Papers.GeneralFunctional.AttSuppliedDensityComponents.AttSuppliedTargetDensityForRadius
