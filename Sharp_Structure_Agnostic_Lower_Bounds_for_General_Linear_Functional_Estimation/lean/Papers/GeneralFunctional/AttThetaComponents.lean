module
public import Papers.GeneralFunctional.AttHardClassComponents

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.AttThetaComponents

universe v

/-- [The singleton observation lift preserves the actual treated event mass exactly](goal). -/
lemma treated_mass_lift {X : Type*} [MeasurableSpace X]
    (P : ProbabilityMeasure (X × (Bool × Bool))) :
    (liftAbsentLaw P : Measure ((X × PUnit.{v+1}) × (Bool × Bool))) {o | o.2.1=true}=
      (P : Measure (X × (Bool × Bool))) {o | o.2.1=true} := by
  have hf : Measurable (fun o : X × (Bool × Bool) => ((o.1,(PUnit.unit : PUnit.{v+1})),o.2)) :=
    (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  have hEvent : MeasurableSet {o : (X × PUnit.{v+1}) × (Bool × Bool) | o.2.1=true} :=
    (measurable_fst.comp measurable_snd) (measurableSet_singleton true)
  change (P : Measure (X × (Bool × Bool))).map (fun o => ((o.1,PUnit.unit),o.2)) _ = _
  rw [Measure.map_apply hf hEvent]
  rfl

/-- [The entire treated observation restriction commutes with the exact singleton lift](goal). -/
lemma treated_restriction_lift {X : Type*} [MeasurableSpace X]
    (P : ProbabilityMeasure (X × (Bool × Bool))) :
    (liftAbsentLaw P : Measure ((X × PUnit.{v+1}) × (Bool × Bool))).restrict {o | o.2.1=true}=
      ((P : Measure (X × (Bool × Bool))).restrict {o | o.2.1=true}).map (fun o => ((o.1,PUnit.unit),o.2)) := by
  have hf : Measurable (fun o : X × (Bool × Bool) => ((o.1,(PUnit.unit : PUnit.{v+1})),o.2)) :=
    (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  have hEvent : MeasurableSet {o : (X × PUnit.{v+1}) × (Bool × Bool) | o.2.1=true} :=
    (measurable_fst.comp measurable_snd) (measurableSet_singleton true)
  change ((P : Measure (X × (Bool × Bool))).map (fun o => ((o.1,PUnit.unit),o.2))).restrict _ = _
  rw [Measure.restrict_map hf hEvent]
  rfl

/-- [The actual restriction-and-normalization treated measure commutes with singleton lifting under the original zero-mass convention as well](goal). -/
lemma treated_conditioning_lift {X : Type*} [MeasurableSpace X]
    (P : ProbabilityMeasure (X × (Bool × Bool))) :
    ((liftAbsentLaw P : Measure ((X × PUnit.{v+1}) × (Bool × Bool))) {o | o.2.1=true})⁻¹ •
      (liftAbsentLaw P : Measure ((X × PUnit.{v+1}) × (Bool × Bool))).restrict {o | o.2.1=true}=
    (((P : Measure (X × (Bool × Bool))) {o | o.2.1=true})⁻¹ •
      (P : Measure (X × (Bool × Bool))).restrict {o | o.2.1=true}).map (fun o => ((o.1,PUnit.unit),o.2)) := by
  rw [treated_mass_lift,treated_restriction_lift,Measure.map_smul]

/-- [The original normalized treated outcome mean is unchanged by adding the singleton coordinate](goal). -/
lemma treated_mean_lift {X : Type*} [MeasurableSpace X]
    (P : ProbabilityMeasure (X × (Bool × Bool))) :
    (∫ o,(if o.2.2 then (1 : ℝ) else 0) ∂
      (((liftAbsentLaw P : Measure ((X × PUnit.{v+1}) × (Bool × Bool))) {o | o.2.1=true})⁻¹ •
        (liftAbsentLaw P : Measure ((X × PUnit.{v+1}) × (Bool × Bool))).restrict {o | o.2.1=true}))=
    (∫ o,(if o.2.2 then (1 : ℝ) else 0) ∂
      (((P : Measure (X × (Bool × Bool))) {o | o.2.1=true})⁻¹ •
        (P : Measure (X × (Bool × Bool))).restrict {o | o.2.1=true})) := by
  rw [treated_conditioning_lift]
  have hf : Measurable (fun o : X × (Bool × Bool) => ((o.1,(PUnit.unit : PUnit.{v+1})),o.2)) :=
    (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  have hY : Measurable (fun o : (X × PUnit.{v+1}) × (Bool × Bool) => if o.2.2 then (1 : ℝ) else 0) :=
    (measurable_of_countable (fun y : Bool => if y then (1 : ℝ) else 0)).comp (measurable_snd.comp measurable_snd)
  exact integral_map hf.aemeasurable hY.aestronglyMeasurable

/-- Assume [positivity of `↑P {o | o.2.1 = true}`](hyp:hPos). Then [At actual positive treated mass,the original coupled ATT target law commutes exactly with the singleton lift](goal).

In notation: `attTargetLaw (liftAbsentLaw P) = liftAbsentTarget (attTargetLaw P)`. -/
lemma att_target_law_lift {X : Type*} [MeasurableSpace X]
    (P : ProbabilityMeasure (X × (Bool × Bool)))
    (hPos : 0 < (P : Measure (X × (Bool × Bool))) {o | o.2.1=true}) :
    attTargetLaw (liftAbsentLaw P : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)))=
      (liftAbsentTarget (attTargetLaw P) : ProbabilityMeasure (X × PUnit.{v+1})) := by
  have hObs : Measurable (fun o : X × (Bool × Bool) => ((o.1,(PUnit.unit : PUnit.{v+1})),o.2)) :=
    (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  have hX : Measurable (fun x : X => (x,(PUnit.unit : PUnit.{v+1}))) := measurable_id.prodMk measurable_const
  have hPosL : 0 < (liftAbsentLaw P : Measure ((X × PUnit.{v+1}) × (Bool × Bool))) {o | o.2.1=true} := by
    rw [treated_mass_lift]
    exact hPos
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  rw [AttLawComponents.target_apply (liftAbsentLaw P) hPosL s hs]
  change _=((attTargetLaw P : Measure X).map (fun x => (x,PUnit.unit))) s
  rw [Measure.map_apply hX hs,AttLawComponents.target_apply P hPos _ (hX hs),treated_mass_lift]
  have hEvent : MeasurableSet {o : (X × PUnit.{v+1}) × (Bool × Bool) | o.2.1=true} :=
    (measurable_fst.comp measurable_snd) (measurableSet_singleton true)
  change _*((P : Measure (X × (Bool × Bool))).map (fun o => ((o.1,PUnit.unit),o.2)))
    (Prod.fst ⁻¹' s ∩ {o | o.2.1=true}) = _
  rw [Measure.map_apply hObs ((measurable_fst hs).inter hEvent)]
  rfl

/-- With [`phat` representing the density of `P` relative to `(μX.prod Measure.count)`](hyp:hp); [the overlap constant lying strictly between zero and one half for `c`](hyp:hc); [pointwise bounds between c and 1-c for the density-defined propensity and both arm means for `(fun o => phat (o.1.1, o.1.2, o.2)) c`](hyp:hOverlap); [positive lower and upper constants bounding both the binary training covariate mass and target density at every point for `(fun o => phat (o.1.1, o.1.2, o.2)) (applicationDensity μX (fun x => True) (attTargetLaw P)) l u`](hyp:hBounds); [a probability covariate measure admitting an order-ten nondegenerate family for `μX`](hyp:hNondeg); [strict positivity of `r`](hyp:hr); [the quantile level lying strictly between one half and one for `ξ`](hyp:hξ); [strict positivity of `cmin`](hyp:hFloor), [A genuine treated-law-fixed control bound and exact hard-class risk identity imply the ATT lower rate on the ORIGINAL FULL lifted model,with all source radii and experiment quantifiers](goal). -/
lemma concrete_att_lifted_att_lower_rate {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat)
    (c l u r : ℝ) (hc : Assumptions.AttConstant c)
    (hOverlap : Assumptions.AttAnchorOverlap (fun o => phat (o.1.1,(o.1.2,o.2))) c)
    (hBounds : Assumptions.AttAnchorMarginalBounds (fun o => phat (o.1.1,(o.1.2,o.2)))
      (applicationDensity μX (fun _ => True) (attTargetLaw P)) l u)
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
    AttHardClassComponents.concrete_att_treated_control_lower_rate μX P phat hp c l u r hc hOverlap hBounds hNondeg hr ξ cmin hξ hFloor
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

/-- Assume [the density representation `RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat`](hyp:hp), and [the overlap constant strictly between zero and one half (`Assumptions.AttConstant c`)](hyp:hc), and [the raw anchor propensity and both arm means lying pointwise between c and1−c](hyp:hOverlap), and [strictly positive lower and upper constants bounding both the raw anchor covariate mass and the raw target density at every covariate](hyp:hBounds), and [a probability covariate reference admitting the specified nondegeneracy structure with parameter ten (`Assumptions.AttSlicingNondegeneracy μX`)](hyp:hNondeg), and [positivity `0 < r`](hyp:hr), and [the confidence level strictly between one half and one (`Assumptions.ExamplesQuantileLevel ξ`)](hyp:hξ), and [positivity `0 < cmin`](hyp:hFloor). Then [Original ATT assumptions imply the exact requested ATT lower rate on the ORIGINAL FULL flat model and original independent experiment,without replacing the final model by its hard subset](goal).

The conclusion in notation is `have p := anchoredApplicationDensity (μX.prod Measure.count) (fun x => True) P phat; have q := applicationDensity μX fun x => True; have laws := applicationLawClass (μX.prod Measure.count) (fun x => True) phat r (l * c ^ 2 / 2) (2 * u); have model := coupledApplicationClass laws attTargetLaw; have γ := fun R x => p R (x, false, true) / (p R (x, false, false) + p R (x, false, true)); have α := fun R Q x => q Q x / (p R (x, false, false) + p R (x, false, true)); have χ := fun R Q => ∫ (x : X), γ R x ∂↑Q; have θ := fun R _Q => ∫ (o : X × Bool × Bool), if o.2.2 = true then 1 else 0 ∂(↑R {o | o.2.1 = true})⁻¹ • (↑R).restrict {o | o.2.1 = true} - χ R (attTargetLaw R); ConcreteLowerRate θ γ α model P (attTargetLaw P) ξ cmin ⋯ false`. -/
lemma concrete_att_flat_att_lower_rate {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat)
    (c l u r : ℝ) (hc : Assumptions.AttConstant c)
    (hOverlap : Assumptions.AttAnchorOverlap (fun o => phat (o.1.1,(o.1.2,o.2))) c)
    (hBounds : Assumptions.AttAnchorMarginalBounds (fun o => phat (o.1.1,(o.1.2,o.2)))
      (applicationDensity μX (fun _ => True) (attTargetLaw P)) l u)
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
    AttApplicationComponents.concrete_att_application_framework μX P phat hp c l u r hc hOverlap hBounds hNondeg hr 0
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

end Papers.GeneralFunctional.AttThetaComponents
