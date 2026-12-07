module
public import Papers.GeneralFunctional.AttLiftedFeasibilityComponents

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
namespace Papers.GeneralFunctional.AttMainDirectionComponents

open AttRawDirectionComponents AttLiftedFeasibilityComponents
universe v

/-- Assume [the density representation `RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat`](hyp:hp), and [the overlap constant strictly between zero and one half (`Assumptions.AttConstant c`)](hyp:hc), and [the identity `Assumptions.AttAnchorOverlap (fun o => phat (o.1.1,(o.1.2,o.2))) c`](hyp:hOverlap), and [the identity `Assumptions.AttAnchorMarginalBounds (fun o => phat (o.1.1,(o.1.2,o.2))) (applicationDensity μX (fun _ => True) (attTargetLaw P)) l u`](hyp:hBounds), and [a probability covariate reference admitting the specified nondegeneracy structure with parameter ten (`Assumptions.AttSlicingNondegeneracy μX`)](hyp:hNondeg), and [the density representation `RepresentsDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) Qhat qhat`](hyp:hq). Then [Original ATT anchor and slicing assumptions provide one sign balancing the actual control mass and actual target density](goal).

The conclusion in notation is `Integrable (fun x => qhat (x, PUnit.unit)) μX ∧ ∫ (x : X), qhat (x, PUnit.unit) ∂μX = 1 ∧ ∃ φ, Measurable φ ∧ (∀ (x : X), |φ x| = 1) ∧ (∀ (x : X), φ x ^ 2 = 1) ∧ ∫ (x : X), φ x * (phat (x, false, false) + phat (x, false, true)) ∂μX = 0 ∧ ∫ (x : X), φ x * qhat (x, PUnit.unit) ∂μX = 0`. -/
lemma original_anchor_balanced_sign {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat)
    (c l u : ℝ) (hc : Assumptions.AttConstant c)
    (hOverlap : Assumptions.AttAnchorOverlap (fun o => phat (o.1.1,(o.1.2,o.2))) c)
    (hBounds : Assumptions.AttAnchorMarginalBounds (fun o => phat (o.1.1,(o.1.2,o.2)))
      (applicationDensity μX (fun _ => True) (attTargetLaw P)) l u)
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

/-- Assume [absolute integrability (`Integrable (AttRawDirectionComponents.controlMeanDirection p φ).1 ((μX.prod Measure.count).prod Measure.count)`)](hyp:hI). Then [The explicit mean-one control profile is centered without any control-mass balance assumption](goal).

In notation: `RawCentered μX Measure.count Measure.count (AttRawDirectionComponents.controlMeanDirection p φ)`. -/
lemma mean_direction_centered {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (p : (X × PUnit.{v+1}) × (Bool × Bool) → ℝ) (φ : X → ℝ)
    (hI : Integrable (controlMeanDirection p φ).1
      ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool)))) :
    RawCentered μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) (controlMeanDirection p φ) := by
  constructor
  · rw [withDensityᵥ_apply hI MeasurableSet.univ,Measure.restrict_univ,mean_total_integral μX p φ hI]
  · change ((μX.prod (Measure.count : Measure PUnit.{v+1})).withDensityᵥ (0 : X × PUnit.{v+1} → ℝ)) Set.univ=0
    rw [withDensityᵥ_zero]
    rfl

/-- Assume [the density representation `RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat`](hyp:hp), and [the identity `Qhat=liftAbsentTarget (attTargetLaw P)`](hyp:hQhat), and [the density representation `RepresentsDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) Qhat qhat`](hyp:hq), and [positivity `0 < (P : Measure (X × (Bool × Bool))) {o | o.2.1=true}`](hyp:hTreated), and [positivity `0 < l`](hyp:hl), and [positivity `0 < u`](hyp:hu), and [positivity `0 < r`](hyp:hr), and [the quantified bounds and implications `∀ o,l ≤ phat o ∧ phat o ≤ u`](hyp:hpBox), and [measurability of `φ`](hyp:hφ), and [the quantified bounds and implications `∀ x,|φ x| ≤ 1`](hyp:hφBound), and [the identity `(∫ x,φ x*(phat (x,(false,false))+phat (x,(false,true))) ∂μX)=0`](hyp:hCenter). Then [The explicitly constructed control-proportional and control-mean pair and the constant-profile control-mean direction admit one common ct strictly positive and at most 1/2, finite feasible main paths, designated nuisance invariance, two centered-modulation rectangles, modulation closure for the same tuple, a finite feasible fifth direction, and regular rectangles for the pair in both orders and for the fifth direction with itself](goal).

One control-mass-balanced multiplier yields the same finite feasible invariant modulation-closed tuple and genuine regular rectangles,including a separate mean-one direction. -/
lemma concrete_control_feasible_tuple {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat)
    (Qhat : ProbabilityMeasure (X × PUnit.{v+1})) (qhat : X × PUnit.{v+1} → ℝ)
    (hQhat : Qhat=liftAbsentTarget (attTargetLaw P))
    (hq : RepresentsDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) Qhat qhat)
    (hTreated : 0 < (P : Measure (X × (Bool × Bool))) {o | o.2.1=true})
    (l u r : ℝ) (hl : 0 < l) (hu : 0 < u) (hr : 0 < r)
    (hpBox : ∀ o,l ≤ phat o ∧ phat o ≤ u)
    (φ : X → ℝ) (hφ : Measurable φ) (hφBound : ∀ x,|φ x| ≤ 1)
    (hCenter : (∫ x,φ x*(phat (x,(false,false))+phat (x,(false,true))) ∂μX)=0) :
    let μ := (μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))
    let ν := μX.prod (Measure.count : Measure PUnit.{v+1})
    let pHat := fun o : (X × PUnit.{v+1}) × (Bool × Bool) => phat (o.1.1,o.2)
    let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) phat r (l/2) (2*u)) attTargetLaw
    let pSel := absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
    let qSel := applicationDensity ν (fun _ => True)
    let nG := ReferenceDirectionNormComponents.referenceDensityGauge μ
    let nK := ReferenceDirectionNormComponents.referenceDensityGauge ν
    let d := controlProportionalDirection pHat φ
    let e := controlMeanDirection pHat φ
    let dc := controlMeanDirection pHat (fun _ => 1)
    ∃ ct : ℝ,0 < ct ∧ ct ≤ 1/2 ∧
      Assumptions.MainDirectionsAt μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
        model (liftAbsentLaw P) Qhat pSel qSel nG nK d e e d ct ∧
      Assumptions.InvariantDirections pHat qhat attGammaSlice attAlphaSlice d e ct ∧
      Assumptions.TwoStepFeasibility μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
        {h | ∀ o,l/2 ≤ h o ∧ h o ≤ 2*u} model (liftAbsentLaw P) Qhat pHat qhat d e e d ct ∧
      Assumptions.MainModulation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
        model (liftAbsentLaw P) Qhat d e e d dc ∧
      FiniteRawDirection μ ν nG nK dc ∧
      Definitions.JointPerturbation μ ν pSel qSel model (liftAbsentLaw P) Qhat (μ.withDensityᵥ dc.1) (ν.withDensityᵥ dc.2) ∧
      RegularRectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
        {h | ∀ o,l/2 ≤ h o ∧ h o ≤ 2*u} model pHat qhat r (liftAbsentLaw P) Qhat pHat qhat d e ∧
      RegularRectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
        {h | ∀ o,l/2 ≤ h o ∧ h o ≤ 2*u} model pHat qhat r (liftAbsentLaw P) Qhat pHat qhat e d ∧
      RegularRectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
        {h | ∀ o,l/2 ≤ h o ∧ h o ≤ 2*u} model pHat qhat r (liftAbsentLaw P) Qhat pHat qhat dc dc := by
  classical
  dsimp only
  let pHat := fun o : (X × PUnit.{v+1}) × (Bool × Bool) => phat (o.1.1,o.2)
  let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
    (fun _ => True) phat r (l/2) (2*u)) attTargetLaw
  let d := controlProportionalDirection pHat φ
  let e := controlMeanDirection pHat φ
  let dc := controlMeanDirection pHat (fun _ => 1)
  let B := 1+2*u
  have hB : 0 < B := by dsimp only [B];positivity
  have hUB : 2*u ≤ B := by dsimp only [B];linarith
  have hpLift := AttPresentationComponents.joint_density_lift μX (Measure.count : Measure (Bool × Bool)) P phat hp
  have hpAbs : ∀ o,|pHat o| ≤ u := by
    intro o
    rw [abs_of_nonneg (hl.le.trans (hpBox (o.1.1,o.2)).1)]
    exact (hpBox (o.1.1,o.2)).2
  have hOneBound : ∀ x : X,|(1 : ℝ)| ≤ 1 := fun _ => by norm_num
  have hF := directions_finite_gauge μX pHat φ hpLift.1 hφ u hu.le hpAbs hφBound
  have hFc := (directions_finite_gauge μX pHat (fun _ => 1) hpLift.1 measurable_const u hu.le hpAbs hOneBound).2
  have hC := directions_centered μX pHat φ hF.1.2.1 hF.2.2.1 hCenter
  have hCc := mean_direction_centered μX pHat (fun _ => 1) hFc.2.1
  have hBound := directions_bounded pHat φ u hu.le hpAbs hφBound
  have hBoundc := (directions_bounded pHat (fun _ => 1) u hu.le hpAbs hOneBound).2
  have hdB : ∀ o,|d.1 o| ≤ B := fun o => (hBound.1 o).trans hUB
  have heB : ∀ o,|e.1 o| ≤ B := fun o => (hBound.2 o).trans hUB
  have hcB : ∀ o,|dc.1 o| ≤ B := fun o => (hBoundc o).trans hUB
  have hSupport := directions_control_support pHat φ
  have hSupportc := directions_control_support pHat (fun _ => 1)
  have hJD := bounded_control_lifted_joint_perturbation_and_modulation μX P phat hp Qhat qhat hQhat hq hTreated
    l u r B hl hr hB hpBox d hF.1.1 hSupport.2.2.1 hdB hSupport.1 hC.1 hF.1
  have hJE := bounded_control_lifted_joint_perturbation_and_modulation μX P phat hp Qhat qhat hQhat hq hTreated
    l u r B hl hr hB hpBox e hF.2.1 hSupport.2.2.2 heB hSupport.2.1 hC.2 hF.2
  have hJC := bounded_control_lifted_joint_perturbation_and_modulation μX P phat hp Qhat qhat hQhat hq hTreated
    l u r B hl hr hB hpBox dc hFc.1 hSupportc.2.2.2 hcB hSupportc.2.1 hCc hFc
  obtain ⟨ct,hct,hHalf,hData⟩ := bounded_control_lifted_modulation_rectangle μX P phat hp Qhat qhat hQhat hq
    hTreated l u r r B hl hr hr hB hpBox d e hF.1.1 hF.2.1 hSupport.2.2.1 hSupport.2.2.2 hdB heB hSupport.1 hSupport.2.1
  have hMain : Assumptions.MainDirectionsAt μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      model (liftAbsentLaw P) Qhat (absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat)
      (applicationDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) (fun _ => True))
      (ReferenceDirectionNormComponents.referenceDensityGauge ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))))
      (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod (Measure.count : Measure PUnit.{v+1}))) d e e d ct := by
    refine ⟨hct,?_⟩
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨hF.1,hJD.1⟩
    · exact ⟨hF.2,hJE.1⟩
    · exact ⟨hF.2,hJE.1⟩
    · exact ⟨hF.1,hJD.1⟩
  have hMass : ∀ z : X × PUnit.{v+1},pHat (z,(false,false))+pHat (z,(false,true)) ≠ 0 := by
    intro z
    have h0 := (hpBox (z.1,(false,false))).1
    have h1 := (hpBox (z.1,(false,true))).1
    change phat (z.1,(false,false))+phat (z.1,(false,true)) ≠ 0
    linarith
  have hInv : Assumptions.InvariantDirections pHat qhat attGammaSlice attAlphaSlice d e ct := by
    intro t ht
    have hScale : ∀ x,1+t*φ x ≠ 0 := by
      intro x
      have hAbs : |t*φ x| ≤ 1/2 := calc
        _ = |t| * |φ x| := abs_mul _ _
        _ ≤ ct*1 := mul_le_mul ht (hφBound x) (abs_nonneg _) hct.le
        _ = ct := mul_one _
        _ ≤ 1/2 := hHalf
      have hLow := neg_abs_le (t*φ x)
      linarith
    exact ⟨fun z => congrFun (proportional_gamma_invariance pHat qhat φ t hMass hScale) z,
      fun z => congrFun (mean_alpha_invariance pHat qhat φ t) z⟩
  have hTwo : Assumptions.TwoStepFeasibility μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o,l/2 ≤ h o ∧ h o ≤ 2*u} model (liftAbsentLaw P) Qhat pHat qhat d e e d ct := by
    intro ψ hψ hBound
    constructor
    · intro hD hE
      exact (hData ψ hψ hBound hD hE).1
    · intro hE hD
      exact Case1FeasibilityComponents.presented_rectangle_swap μX (Measure.count : Measure PUnit.{v+1})
        (Measure.count : Measure (Bool × Bool)) _ model (liftAbsentLaw P) Qhat pHat qhat
        (modulateRaw ψ d) (modulateRaw ψ e) ct (hData ψ hψ hBound hD hE).1
  have hMods : Assumptions.MainModulation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      model (liftAbsentLaw P) Qhat d e e d dc := by
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact hJD.2
    · exact hJE.2
    · exact hJE.2
    · exact hJD.2
    · exact hJC.2
  have hOneCenterD : RawCentered μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) (modulateRaw (fun _ => 1) d) := by
    rw [Case1GapComponents.modulateRaw_one];exact hC.1
  have hOneCenterE : RawCentered μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) (modulateRaw (fun _ => 1) e) := by
    rw [Case1GapComponents.modulateRaw_one];exact hC.2
  have hOne := hData (fun _ => 1) measurable_const hOneBound hOneCenterD hOneCenterE
  simp only [Case1GapComponents.modulateRaw_one] at hOne
  have hReg : RegularRectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o,l/2 ≤ h o ∧ h o ≤ 2*u} model pHat qhat r (liftAbsentLaw P) Qhat pHat qhat d e := ⟨ct,ct,hct,hct,hOne.1,hOne.2⟩
  have hRegRev : RegularRectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o,l/2 ≤ h o ∧ h o ≤ 2*u} model pHat qhat r (liftAbsentLaw P) Qhat pHat qhat e d := by
    refine ⟨ct,ct,hct,hct,Case1FeasibilityComponents.presented_rectangle_swap μX
      (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) _ model
      (liftAbsentLaw P) Qhat pHat qhat d e ct hOne.1,?_⟩
    intro s t hs ht
    have hSP : Definitions.twoParameterDensity pHat e.1 d.1 s t=Definitions.twoParameterDensity pHat d.1 e.1 t s := by
      funext o;dsimp only [Definitions.twoParameterDensity];ring
    have hSQ : Definitions.twoParameterDensity qhat e.2 d.2 s t=Definitions.twoParameterDensity qhat d.2 e.2 t s := by
      funext z;dsimp only [Definitions.twoParameterDensity];ring
    rw [hSP,hSQ]
    exact hOne.2 t s ht hs
  obtain ⟨ctc,hctc,_hHalfc,hDataC⟩ := bounded_control_lifted_modulation_rectangle μX P phat hp Qhat qhat hQhat hq
    hTreated l u r r B hl hr hr hB hpBox dc dc hFc.1 hFc.1 hSupportc.2.2.2 hSupportc.2.2.2 hcB hcB hSupportc.2.1 hSupportc.2.1
  have hOneCenterC : RawCentered μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) (modulateRaw (fun _ => 1) dc) := by
    rw [Case1GapComponents.modulateRaw_one];exact hCc
  have hOneC := hDataC (fun _ => 1) measurable_const hOneBound hOneCenterC hOneCenterC
  simp only [Case1GapComponents.modulateRaw_one] at hOneC
  have hRegC : RegularRectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o,l/2 ≤ h o ∧ h o ≤ 2*u} model pHat qhat r (liftAbsentLaw P) Qhat pHat qhat dc dc :=
    ⟨ctc,ctc,hctc,hctc,hOneC.1,hOneC.2⟩
  exact ⟨ct,hct,hHalf,hMain,hInv,hTwo,hMods,hFc,hJC.1,hReg,hRegRev,hRegC⟩

/-- Assume [`l` is positive](hyp:hl); [for every `PQ ∈ model`, the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (pSelected PQ.1) (qSelected PQ.2)`)](hyp:hAdAll); [for every `PQ ∈ model`, for almost every `z ∂μX.prod (Measure.count : Measure PUnit.{v+1})`, `|qSelected PQ.2 z|` is at most `Bq`](hyp:hqB); [the target equals an integrable outer integral of the designated raw slice functional for every admissible presentation (`Assumptions.TargetSliceIntegral μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model (fun z h => h z) γ AttOwnerSliceComponents.attTargetSlice`)](hyp:hRep); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool)))`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod (Measure.count : Measure PUnit.{v+1}))`](hyp:hK); [the base presentation is admissible and both density distances obey the stated neighborhood cap (`RegularBase μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r P Q p q`)](hyp:hBase); [for every `x`, `(φ x)^2` equals `1`](hyp:hSq); [for every `z`, `p (z,(false,false))+p (z,(false,true))` differs from `0`](hyp:hMass). Then [Genuine actual statistical derivatives of the feasible control pair equal minus one in both orders,and the mean-one direction has first derivative one](goal). -/
lemma control_statistical_derivative_witnesses {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u Bq : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit.{v+1})))
    (pSelected : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → (X × PUnit.{v+1}) × (Bool × Bool) → ℝ)
    (qSelected : ProbabilityMeasure (X × PUnit.{v+1}) → X × PUnit.{v+1} → ℝ)
    (hAdAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1})
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (pSelected PQ.1) (qSelected PQ.2))
    (hqB : ∀ PQ ∈ model, ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit.{v+1}), |qSelected PQ.2 z| ≤ Bq)
    (γ : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → X × PUnit.{v+1} → ℝ)
    (hRep : Assumptions.TargetSliceIntegral μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o, l ≤ h o ∧ h o ≤ u} model (fun z h => h z) γ AttOwnerSliceComponents.attTargetSlice)
    (phatRaw : (X × PUnit.{v+1}) × (Bool × Bool) → ℝ) (qhatRaw : X × PUnit.{v+1} → ℝ)
    (normG : SignedMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → ℝ≥0∞)
    (normK : SignedMeasure (X × PUnit.{v+1}) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit.{v+1})) normK) (r : ℝ)
    (P : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool))) (Q : ProbabilityMeasure (X × PUnit.{v+1}))
    (p : (X × PUnit.{v+1}) × (Bool × Bool) → ℝ) (q : X × PUnit.{v+1} → ℝ)
    (hBase : RegularBase μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r P Q p q)
    (φ : X → ℝ) (hSq : ∀ x,(φ x)^2=1)
    (hMass : ∀ z,p (z,(false,false))+p (z,(false,true)) ≠ 0) :
    let d := controlProportionalDirection p φ
    let e := controlMeanDirection p φ
    let dc := controlMeanDirection p (fun _ => 1)
    LocalDirection μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r P Q p q d →
    LocalDirection μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r P Q p q e →
    LocalDirection μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r P Q p q dc →
    RegularRectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r P Q p q d e →
    RegularRectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r P Q p q e d →
    RegularRectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r P Q p q dc dc →
    targetSecondRaw μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) P Q
      (Definitions.CsTargetFunctional (fun z h => h z) γ) d e = -1 ∧
    targetSecondRaw μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) P Q
      (Definitions.CsTargetFunctional (fun z h => h z) γ) e d = -1 ∧
    targetFirstRaw μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) P Q
      (Definitions.CsTargetFunctional (fun z h => h z) γ) dc = 1 := by
  dsimp only
  intro hd he hc hDE hED hCC
  let d := controlProportionalDirection p φ
  let e := controlMeanDirection p φ
  let dc := controlMeanDirection p (fun _ => 1)
  have hqMass := (target_unit_section_mass μX Q q hBase.1.2.2.1).2
  have hInt : AttTargetHessianComponents.attTargetMixedIntegrand p q d e=(fun x => -q (x,PUnit.unit)) := by
    funext x
    rw [direction_mixed_integrand_value p q φ x (hMass (x,PUnit.unit)),hSq x,mul_one]
  have hDEActual := (AttTargetHessianComponents.target_second_integral μX l u Bq hl model pSelected qSelected hAdAll hqB γ hRep
    phatRaw qhatRaw normG normK hG hK r P Q p q hBase d e hd he hDE).2
  have hEDActual := (AttTargetHessianComponents.target_second_integral μX l u Bq hl model pSelected qSelected hAdAll hqB γ hRep
    phatRaw qhatRaw normG normK hG hK r P Q p q hBase e d he hd hED).2
  rw [hInt,integral_neg,hqMass] at hDEActual
  rw [← target_mixed_integrand_symmetry p q d e,hInt,integral_neg,hqMass] at hEDActual
  have hDom := AttTargetRegularityComponents.slice_differentiation_under_integral μX l u Bq hl model pSelected qSelected hAdAll hqB
    phatRaw qhatRaw normG normK hG hK r
  have hFirst := Case1GapComponents.target_first_as_slice_integral μX (Measure.count : Measure PUnit.{v+1})
    (Measure.count : Measure (Bool × Bool)) {h | ∀ o,l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r
    (fun z h => h z) γ AttOwnerSliceComponents.attTargetSlice hRep hDom P Q p q dc dc hBase hc hc hCC
  have hFirstInt : (fun x => sliceTargetFirst AttOwnerSliceComponents.attTargetSlice p q dc x)=(fun x => q (x,PUnit.unit)) := by
    funext x
    simpa only [mul_one] using mean_slice_first_value p q (fun _ => 1) x hMass
  rw [hFirstInt,hqMass] at hFirst
  exact ⟨hDEActual,hEDActual,hFirst⟩

/-- Assume [the density representation `RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat`](hyp:hp), and [the overlap constant strictly between zero and one half (`Assumptions.AttConstant c`)](hyp:hc), and [the raw anchor propensity and both arm means lying pointwise between c and1−c](hyp:hOverlap), and [strictly positive lower and upper constants bounding both the raw anchor covariate mass and the raw target density at every covariate](hyp:hBounds), and [a probability covariate reference admitting the specified nondegeneracy structure with parameter ten (`Assumptions.AttSlicingNondegeneracy μX`)](hyp:hNondeg), and [positivity `0 < r`](hyp:hr). Then [Original ATT source assumptions imply the complete original shared modulation-closed main direction tuple with actual mixed and parametric derivatives on the full model](goal).

The conclusion in notation is `have ell := l * c ^ 2; have μ := (μX.prod Measure.count).prod Measure.count; have ν := μX.prod Measure.count; have Phat := liftAbsentLaw P; have Qhat := liftAbsentTarget (attTargetLaw P); have pSel := absentPresentation μX Measure.count (fun x => True) P phat; have qSel := applicationDensity ν fun x => True; have pHat := fun o => phat (o.1.1, o.2); have model := absentModel (applicationLawClass (μX.prod Measure.count) (fun x => True) phat r (ell / 2) (2 * u)) attTargetLaw; have γ := fun R => Definitions.selectedGamma attGammaSlice (pSel R); have χ := Definitions.CsTargetFunctional (fun z h => h z) γ; Assumptions.MainDirectionsWith μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool × Bool), ell / 2 ≤ h o ∧ h o ≤ 2 * u} model Phat Qhat pSel qSel pHat (qSel Qhat) (ReferenceDirectionNormComponents.referenceDensityGauge μ) (ReferenceDirectionNormComponents.referenceDensityGauge ν) χ attGammaSlice attAlphaSlice true false`. -/
lemma concrete_att_main_directions {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat)
    (c l u r : ℝ) (hc : Assumptions.AttConstant c)
    (hOverlap : Assumptions.AttAnchorOverlap (fun o => phat (o.1.1,(o.1.2,o.2))) c)
    (hBounds : Assumptions.AttAnchorMarginalBounds (fun o => phat (o.1.1,(o.1.2,o.2)))
      (applicationDensity μX (fun _ => True) (attTargetLaw P)) l u)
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

end Papers.GeneralFunctional.AttMainDirectionComponents
