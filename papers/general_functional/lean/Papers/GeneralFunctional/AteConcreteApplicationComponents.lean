module
public import Papers.GeneralFunctional.AteDirectionFeasibilityComponents
public import Papers.GeneralFunctional.T6
public import Papers.GeneralFunctional.ParametricPathComponents
public import Papers.GeneralFunctional.AteDirectionFeasibilityComponents
@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.AteConcreteApplicationComponents
open AteRawDirectionComponents AteDirectionFeasibilityComponents
/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (binaryReference μX) Phat phat`)](hyp:hp); [the positive ATE overlap constant below one half (`Assumptions.AteConstant c`)](hyp:hc); [overlap bounds for the anchor propensity and both outcome regressions (`Assumptions.AteAnchorOverlap (binaryPropensity phat) (binaryArmMean phat) c`)](hyp:hOverlap); [the positive lower and finite upper anchor covariate-density bounds (`Assumptions.AteAnchorMarginalBounds (binaryCovariateMass phat) lX uX`)](hyp:hMarginal); [positivity of `r`](hyp:hr). Then [Constructs the same feasible, invariant and modulation-closed binary tuple with actual gauge norms and a common positive radius](goal). -/
lemma concrete_binary_feasible_directions {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat)
    (c lX uX r : ℝ) (hc : Assumptions.AteConstant c)
    (hOverlap : Assumptions.AteAnchorOverlap (binaryPropensity phat) (binaryArmMean phat) c)
    (hMarginal : Assumptions.AteAnchorMarginalBounds (binaryCovariateMass phat) lX uX) (hr : 0 < r) :
    let l := lX*c^2
    let B := 1+|uX|
    let Qhat := trainingMarginal Phat
    let qhat := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) Qhat
    let model := noShiftLocalModel (binaryLocalLaws μX phat r l uX)
    let p := binaryPresentation μX Phat phat
    let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
    let normG := ReferenceDirectionNormComponents.referenceDensityGauge
      ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
    let normK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod (Measure.count : Measure Bool))
    let d := binaryPropensityDirection phat
    let e := binaryTreatedMeanDirection phat
    ∃ ct : ℝ, 0 < ct ∧ ct ≤ (min (l/2) r)/(4*B) ∧
      Assumptions.MainDirectionsAt μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
        model Phat Qhat p q normG normK d e e d ct ∧
      Assumptions.InvariantDirections phat qhat binaryGammaSlice binaryAlphaSlice d e ct ∧
      Assumptions.TwoStepFeasibility μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
        (binarySliceClass l uX) model Phat Qhat phat qhat d e e d ct ∧
      Assumptions.MainModulation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
        model Phat Qhat d e e d e ∧
      RegularRectangle μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
        (binarySliceClass l uX) model phat qhat r Phat Qhat phat qhat d e ∧
      RegularRectangle μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
        (binarySliceClass l uX) model phat qhat r Phat Qhat phat qhat e d := by
  classical
  dsimp only
  let l := lX*c^2
  let B := 1+|uX|
  let Qhat := trainingMarginal Phat
  let qhat := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) Qhat
  let model := noShiftLocalModel (binaryLocalLaws μX phat r l uX)
  let d := binaryPropensityDirection phat
  let e := binaryTreatedMeanDirection phat
  have hl : 0 < l := mul_pos hMarginal.1 (sq_pos_of_pos hc.1)
  have hB : 0 < B := by dsimp only [B];positivity
  have hUB : uX ≤ B := by dsimp only [B];linarith [le_abs_self uX]
  have hAnchor := AteApplicationComponents.anchor_binary_admissible μX Phat phat hp c lX uX r hc hOverlap hMarginal
  have hAnchorP : binaryPresentation μX Phat phat Phat=phat := by simp [binaryPresentation,anchoredApplicationDensity]
  rw [hAnchorP] at hAnchor
  have hPoint := AteApplicationComponents.anchor_binary_cell_bounds phat c lX uX hc hOverlap hMarginal
  have hpBox : ∀ᵐ o ∂binaryReference μX, l ≤ phat o ∧ phat o ≤ uX :=
    ae_of_all _ fun o => hPoint o.1.1 o.1.2 o.2
  have hBaseX := AteTargetRegularityComponents.binary_base_slice_bounds μX l uX hl model
    Phat Qhat phat qhat hAnchor rfl
  have hBaseZ := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := (Measure.count : Measure Bool))).ae hBaseX
  have hQLower : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), l ≤ qhat z := hBaseZ.mono fun z hz => (hz.2 z.2).1
  have hF := binary_directions_finite_gauge μX phat hp.1 c lX uX hc hOverlap hMarginal
  have hC := binary_directions_centered_and_coupled μX phat hp.1 c lX uX hc hOverlap hMarginal
  have hBounds := binary_directions_bounded phat c lX uX hc hOverlap hMarginal
  have hDG : ∀ᵐ o ∂binaryReference μX, |d.1 o| ≤ B := ae_of_all _ fun o => (hBounds.1 o).trans hUB
  have hEG : ∀ᵐ o ∂binaryReference μX, |e.1 o| ≤ B := ae_of_all _ fun o => (hBounds.2.2.1 o).trans hUB
  have hDK : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), |d.2 z| ≤ B := ae_of_all _ fun z => (hBounds.2.1 z).trans hUB
  have hEK : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), |e.2 z| ≤ B := ae_of_all _ fun z => (hBounds.2.2.2 z).trans hUB
  have hDdata : Measurable d.1 ∧ Integrable d.1 (binaryReference μX) ∧ Measurable d.2 ∧
      Integrable d.2 (μX.prod (Measure.count : Measure Bool)) := ⟨hF.1.1,hF.1.2.1,hF.1.2.2.1,hF.1.2.2.2.1⟩
  have hEdata : Measurable e.1 ∧ Integrable e.1 (binaryReference μX) ∧ Measurable e.2 ∧
      Integrable e.2 (μX.prod (Measure.count : Measure Bool)) := ⟨hF.2.1,hF.2.2.1,hF.2.2.2.1,hF.2.2.2.2.1⟩
  obtain ⟨ct,hct,hCap,hData⟩ := bounded_binary_modulation_rectangle μX Phat Qhat phat qhat hp hAnchor.2.2.1 rfl
    l uX r B hl hr hB hpBox hQLower d e hDdata hEdata hC.1.2.1 hC.2.2.1 hDG hEG hDK hEK
  have hJD := bounded_binary_joint_perturbation_and_modulation μX Phat Qhat phat qhat hp hAnchor.2.2.1 rfl
    l uX r B hl hr hB hpBox hQLower hAnchor.1 d hF.1 hC.1.1 hC.1.2.1 hDG hDK
  have hJE := bounded_binary_joint_perturbation_and_modulation μX Phat Qhat phat qhat hp hAnchor.2.2.1 rfl
    l uX r B hl hr hB hpBox hQLower hAnchor.1 e hF.2 hC.2.1 hC.2.2.1 hEG hEK
  obtain ⟨hDP,hEP,hD0,hE0⟩ := binary_direction_projection_and_centering phat
  have hModC (ψ : X → ℝ) (hψ : Measurable ψ) (hBound : ∀ x, |ψ x| ≤ 1) :
      RawCentered μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (modulateRaw ψ d) ∧
      RawCentered μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (modulateRaw ψ e) :=
    ⟨binary_modulated_centered_of_fiber_sums μX d hF.1.2.1 hF.1.2.2.2.1 hDP hD0 ψ hψ hBound,
      binary_modulated_centered_of_fiber_sums μX e hF.2.2.1 hF.2.2.2.2.1 hEP hE0 ψ hψ hBound⟩
  have hAllRect (ψ : X → ℝ) (hψ : Measurable ψ) (hBound : ∀ x, |ψ x| ≤ 1) :=
    hData ψ hψ hBound (hModC ψ hψ hBound).1 (hModC ψ hψ hBound).2
  have hMain : Assumptions.MainDirectionsAt μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      model Phat Qhat (binaryPresentation μX Phat phat)
      (applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True))
      (ReferenceDirectionNormComponents.referenceDensityGauge ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)))
      (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod (Measure.count : Measure Bool))) d e e d ct := by
    refine ⟨hct,?_⟩
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨hF.1,hJD.1⟩
    · exact ⟨hF.2,hJE.1⟩
    · exact ⟨hF.2,hJE.1⟩
    · exact ⟨hF.1,hJD.1⟩
  have hM : ∀ x b, binaryTreatmentMass phat x b ≠ 0 := fun x b =>
    (AteApplicationComponents.binary_arm_mass_bounds phat c lX uX hc.1 hOverlap hMarginal x b).2.2.ne'
  have hInv : Assumptions.InvariantDirections phat qhat binaryGammaSlice binaryAlphaSlice d e ct := by
    intro t ht
    have hMt : ∀ x b, binaryTreatmentMass (Definitions.affineDensity phat d.1 t) x b ≠ 0 := by
      intro x b
      have hCell (y : Bool) : l/2 ≤ Definitions.affineDensity phat d.1 t ((x,b),y) := by
        have hb : |d.1 ((x,b),y)| ≤ B := (hBounds.1 ((x,b),y)).trans hUB
        have h0 : |(0 : ℝ)| ≤ B := by simpa only [abs_zero] using hB.le
        have hs := ht.trans hCap
        have ht0 : |(0 : ℝ)| ≤ (min (l/2) r)/(4*B) := by simpa only [abs_zero] using (hct.le.trans hCap)
        have h := two_parameter_density_box l uX r B (phat ((x,b),y)) (d.1 ((x,b),y)) 0 t 0 hl hr hB
          (hPoint x b y) hb h0 hs ht0
        simpa only [Definitions.affineDensity,zero_mul,add_zero] using h.1
      have hmPos : 0 < binaryTreatmentMass (Definitions.affineDensity phat d.1 t) x b := by
        change 0 < (Definitions.affineDensity phat d.1 t) ((x,b),false)+(Definitions.affineDensity phat d.1 t) ((x,b),true)
        linarith [hCell false,hCell true]
      exact hmPos.ne'
    exact ⟨fun z => congrFun (propensity_gamma_invariance phat qhat t hM hMt) z,
      fun z => congrFun (treated_mean_alpha_invariance phat qhat t) z⟩
  have hTwo : Assumptions.TwoStepFeasibility μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l uX) model Phat Qhat phat qhat d e e d ct := by
    intro ψ hψ hBound
    have hRect := (hAllRect ψ hψ hBound).1
    exact ⟨fun _ _ => hRect,fun _ _ => Case1FeasibilityComponents.presented_rectangle_swap μX
      (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l uX) model
      Phat Qhat phat qhat (modulateRaw ψ d) (modulateRaw ψ e) ct hRect⟩
  have hMods : Assumptions.MainModulation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      model Phat Qhat d e e d e := by
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact hJD.2
    · exact hJE.2
    · exact hJE.2
    · exact hJD.2
    · exact hJE.2
  have hOne := hAllRect (fun _ => 1) measurable_const (by intro x;norm_num)
  simp only [Case1GapComponents.modulateRaw_one] at hOne
  have hReg : RegularRectangle μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l uX) model phat qhat r Phat Qhat phat qhat d e := ⟨ct,ct,hct,hct,hOne.1,hOne.2⟩
  have hRegRev : RegularRectangle μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l uX) model phat qhat r Phat Qhat phat qhat e d := by
    refine ⟨ct,ct,hct,hct,Case1FeasibilityComponents.presented_rectangle_swap μX
      (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l uX) model
      Phat Qhat phat qhat d e ct hOne.1,?_⟩
    intro s t hs ht
    have hSP : Definitions.twoParameterDensity phat e.1 d.1 s t=Definitions.twoParameterDensity phat d.1 e.1 t s := by
      funext o;dsimp only [Definitions.twoParameterDensity];ring
    have hSQ : Definitions.twoParameterDensity qhat e.2 d.2 s t=Definitions.twoParameterDensity qhat d.2 e.2 t s := by
      funext z;dsimp only [Definitions.twoParameterDensity];ring
    rw [hSP,hSQ]
    exact hOne.2 t s ht hs
  exact ⟨ct,hct,hCap,hMain,hInv,hTwo,hMods,hReg,hRegRev⟩

end Papers.GeneralFunctional.AteConcreteApplicationComponents
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.AteConcreteApplicationComponents
open AteRawDirectionComponents AteTargetHessianComponents AteTargetSliceComponents

/-- Assume [the density representation `RepresentsDensity (μX.prod (Measure.count : Measure Bool)) Q q`](hyp:hq). Then [The represented target covariate density is integrable, nonnegative almost everywhere and has unit total mass](goal).

The conclusion in notation is `Integrable (fun x => q (x, false) + q (x, true)) μX ∧ (∀ᵐ (x : X) ∂μX, 0 ≤ q (x, false) + q (x, true)) ∧ ∫ (x : X), q (x, false) + q (x, true) ∂μX = 1`. -/
lemma binary_target_covariate_mass {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (Q : ProbabilityMeasure (X × Bool)) (q : X × Bool → ℝ)
    (hq : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) Q q) :
    Integrable (fun x => q (x,false)+q (x,true)) μX ∧
      (∀ᵐ x ∂μX, 0 ≤ q (x,false)+q (x,true)) ∧
      (∫ x, q (x,false)+q (x,true) ∂μX)=1 := by
  let w := fun x => q (x,false)+q (x,true)
  have hM := GeneralUpperBiasComponents.marginal_represents μX (Measure.count : Measure Bool) Q q hq
  have hEq : marginalDensity (Measure.count : Measure Bool) q=w := by
    funext x
    simp [marginalDensity,w,integral_count,Fintype.univ_bool,add_comm]
  rw [hEq] at hM
  exact ⟨DensityPresentationComponents.represented_density_integrable μX (trainingMarginal Q) w hM,
    hM.2.1,GeneralUpperBiasComponents.represented_density_mass μX (trainingMarginal Q) w hM⟩

/-- With [`phat` representing the density of `Phat` relative to `(binaryReference μX)`](hyp:hp); [the overlap constant lying strictly between zero and one half for `c`](hyp:hc); [pointwise bounds between c and 1-c for the propensity and both arm regressions for `(binaryPropensity phat) (binaryArmMean phat) c`](hyp:hOverlap); [positive lower and upper constants bounding the covariate density at every point for `(binaryCovariateMass phat) lX uX`](hyp:hMarginal); [a positive presented rectangle whose two density distances remain within the anchor neighborhood for `μX Measure.count Measure.count (binarySliceClass (lX * c ^ 2) uX) (noShiftLocalModel (binaryLocalLaws μX phat r (lX * c ^ 2) uX)) phat (applicationDensity (μX.prod Measure.count) (fun x => True) (trainingMarginal Phat)) r Phat (trainingMarginal Phat) phat (applicationDensity (μX.prod Measure.count) (fun x => True) (trainingMarginal Phat)) (AteRawDirectionComponents.binaryPropensityDirection phat) (AteRawDirectionComponents.binaryTreatedMeanDirection phat)`](hyp:hRect); [a positive presented rectangle whose two density distances remain within the anchor neighborhood for `μX Measure.count Measure.count (binarySliceClass (lX * c ^ 2) uX) (noShiftLocalModel (binaryLocalLaws μX phat r (lX * c ^ 2) uX)) phat (applicationDensity (μX.prod Measure.count) (fun x => True) (trainingMarginal Phat)) r Phat (trainingMarginal Phat) phat (applicationDensity (μX.prod Measure.count) (fun x => True) (trainingMarginal Phat)) (AteRawDirectionComponents.binaryTreatedMeanDirection phat) (AteRawDirectionComponents.binaryPropensityDirection phat)`](hyp:hRectRev), [Computes the actual mean-direction target derivative as one and proves the actual forward mixed derivative is at most minus one](goal). -/
lemma concrete_binary_target_direction_derivatives {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat)
    (c lX uX r : ℝ) (hc : Assumptions.AteConstant c)
    (hOverlap : Assumptions.AteAnchorOverlap (binaryPropensity phat) (binaryArmMean phat) c)
    (hMarginal : Assumptions.AteAnchorMarginalBounds (binaryCovariateMass phat) lX uX)
    (hRect : RegularRectangle μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass (lX*c^2) uX) (noShiftLocalModel (binaryLocalLaws μX phat r (lX*c^2) uX))
      phat (applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) (trainingMarginal Phat)) r
      Phat (trainingMarginal Phat) phat
      (applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) (trainingMarginal Phat))
      (binaryPropensityDirection phat) (binaryTreatedMeanDirection phat))
    (hRectRev : RegularRectangle μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass (lX*c^2) uX) (noShiftLocalModel (binaryLocalLaws μX phat r (lX*c^2) uX))
      phat (applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) (trainingMarginal Phat)) r
      Phat (trainingMarginal Phat) phat
      (applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) (trainingMarginal Phat))
      (binaryTreatedMeanDirection phat) (binaryPropensityDirection phat)) :
    let p := binaryPresentation μX Phat phat
    let γ := fun P => Definitions.selectedGamma binaryGammaSlice (p P)
    let χ := Definitions.CsTargetFunctional armContrastMap γ
    let Qhat := trainingMarginal Phat
    let d := binaryPropensityDirection phat
    let e := binaryTreatedMeanDirection phat
    targetFirstRaw μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) Phat Qhat χ e=1 ∧
      targetSecondRaw μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) Phat Qhat χ d e ≤ -1 ∧
      targetSecondRaw μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) Phat Qhat χ e d=
        targetSecondRaw μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) Phat Qhat χ d e := by
  classical
  dsimp only
  let l := lX*c^2
  let Qhat := trainingMarginal Phat
  let qhat := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) Qhat
  let model := noShiftLocalModel (binaryLocalLaws μX phat r l uX)
  let p := binaryPresentation μX Phat phat
  let γ := fun P => Definitions.selectedGamma binaryGammaSlice (p P)
  let χ := Definitions.CsTargetFunctional armContrastMap γ
  let normG := ReferenceDirectionNormComponents.referenceDensityGauge ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
  let normK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod (Measure.count : Measure Bool))
  let d := binaryPropensityDirection phat
  let e := binaryTreatedMeanDirection phat
  have hl : 0 < l := mul_pos hMarginal.1 (sq_pos_of_pos hc.1)
  have hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG :=
    ReferenceDirectionNormComponents.gauge_isDirectionNorm _
  have hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK :=
    ReferenceDirectionNormComponents.gauge_isDirectionNorm _
  have hAnchor := AteApplicationComponents.anchor_binary_admissible μX Phat phat hp c lX uX r hc hOverlap hMarginal
  have hSelf : binaryPresentation μX Phat phat Phat=phat := by simp [binaryPresentation,anchoredApplicationDensity]
  rw [hSelf] at hAnchor
  have hBase : RegularBase μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l uX) model phat qhat r Phat Qhat phat qhat := by
    refine ⟨hAnchor,?_,?_⟩
    · rw [ParametricPathComponents.density_distance_zero_of_ae _ phat phat (Filter.EventuallyEq.refl _ _)]
      exact bot_le
    · rw [ParametricPathComponents.density_distance_zero_of_ae _ qhat qhat (Filter.EventuallyEq.refl _ _)]
      exact bot_le
  have hF := binary_directions_finite_gauge μX phat hp.1 c lX uX hc hOverlap hMarginal
  have hDirs := Case1GapComponents.regular_rectangle_local_directions μX
    (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l uX) model
    Phat Qhat phat phat qhat qhat normG normK d e r hF.1 hF.2 hRect
  have hRevDirs := Case1GapComponents.regular_rectangle_local_directions μX
    (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l uX) model
    Phat Qhat phat phat qhat qhat normG normK e d r hF.2 hF.1 hRectRev
  have hRep := concrete_binary_target_slice_representation μX Phat phat hp l uX r hl
  have hNoShift : ∀ PQ ∈ model, PQ.2=trainingMarginal PQ.1 := fun _ h => h.2
  have hDom := AteTargetRegularityComponents.binary_slice_differentiation_under_integral μX l uX hl model
    phat qhat normG normK hG hK r hNoShift
  have hW := binary_target_covariate_mass μX Qhat qhat hAnchor.2.2.1
  let w := fun x => qhat (x,false)+qhat (x,true)
  have hM : ∀ x b, binaryTreatmentMass phat x b ≠ 0 := fun x b =>
    (AteApplicationComponents.binary_arm_mass_bounds phat c lX uX hc.1 hOverlap hMarginal x b).2.2.ne'
  have hFirstId := Case1GapComponents.target_first_as_slice_integral μX
    (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l uX) model
    phat qhat normG normK r armContrastMap γ AteTargetSliceComponents.binaryTargetSlice
    hRep hDom Phat Qhat phat qhat d e hBase hDirs.1 hDirs.2 hRect
  have hFirst : targetFirstRaw μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) Phat Qhat χ e=1 := by
    rw [hFirstId]
    calc
      _ = ∫ x, w x ∂μX := integral_congr_ae (ae_of_all _ fun x => treated_mean_slice_first_value phat qhat x hM)
      _ = 1 := hW.2.2
  have hI := binary_target_second_integral μX l uX hl model γ hRep hNoShift phat qhat
    normG normK hG hK r Phat Qhat phat qhat hBase d e hDirs.1 hDirs.2 hRect
  have hIRev := binary_target_second_integral μX l uX hl model γ hRep hNoShift phat qhat
    normG normK hG hK r Phat Qhat phat qhat hBase e d hRevDirs.1 hRevDirs.2 hRectRev
  have hBound : ∀ᵐ x ∂μX, binaryTargetMixedIntegrand phat qhat d e x ≤ -w x := by
    filter_upwards [hW.2.1] with x hx
    have hArm := AteApplicationComponents.binary_arm_mass_bounds phat c lX uX hc.1 hOverlap hMarginal x true
    have hRatio : 1 ≤ binaryCovariateMass phat x/binaryTreatmentMass phat x true :=
      (le_div_iff₀ hArm.2.2).mpr (by simpa only [one_mul] using hArm.2.1)
    have hMul : w x ≤ w x*(binaryCovariateMass phat x/binaryTreatmentMass phat x true) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hRatio hx
    calc
      _ = -(w x*(binaryCovariateMass phat x/binaryTreatmentMass phat x true)) :=
        (binary_direction_mixed_integrand_value phat qhat x hArm.2.2.ne').trans (by dsimp only [w];ring)
      _ ≤ -w x := neg_le_neg hMul
  have hIntegralBound := integral_mono_ae hI.1 hW.1.neg hBound
  have hNegW : (∫ x, -w x ∂μX)= -1 := by rw [integral_neg,hW.2.2]
  change (∫ x, binaryTargetMixedIntegrand phat qhat d e x ∂μX) ≤ ∫ x, -w x ∂μX at hIntegralBound
  rw [hNegW] at hIntegralBound
  have hMixed : targetSecondRaw μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) Phat Qhat χ d e ≤ -1 :=
    hI.2.trans_le hIntegralBound
  have hSym : targetSecondRaw μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) Phat Qhat χ e d=
      targetSecondRaw μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) Phat Qhat χ d e := by
    rw [hIRev.2,hI.2,binary_target_mixed_integrand_symmetry phat qhat e d]
  exact ⟨hFirst,hMixed,hSym⟩


/-- Assume [the density representation `RepresentsDensity (binaryReference μX) Phat phat`](hyp:hp), and [the overlap constant strictly between zero and one half (`Assumptions.AteConstant c`)](hyp:hc), and [the anchor propensity and both outcome-arm means bounded between the overlap constant and its complement at every covariate (`Assumptions.AteAnchorOverlap (binaryPropensity phat) (binaryArmMean phat) c`)](hyp:hOverlap), and [positive pointwise lower and upper bounds for the anchor covariate density (`Assumptions.AteAnchorMarginalBounds (binaryCovariateMass phat) lX uX`)](hyp:hMarginal), and [positivity `0 < r`](hyp:hr). Then [Proves the original modulated binary main-direction predicate with the same norms, tuple and radius, including nonzero statistical derivatives](goal).

The conclusion in notation is `have l := lX * c ^ 2; have Qhat := trainingMarginal Phat; have p := binaryPresentation μX Phat phat; have q := applicationDensity (μX.prod Measure.count) fun x => True; have γ := fun P => Definitions.selectedGamma binaryGammaSlice (p P); have χ := Definitions.CsTargetFunctional armContrastMap γ; have model := noShiftLocalModel (binaryLocalLaws μX phat r l uX); have normG := ReferenceDirectionNormComponents.referenceDensityGauge ((μX.prod Measure.count).prod Measure.count); have normK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod Measure.count); Assumptions.MainDirectionsWith μX Measure.count Measure.count (binarySliceClass l uX) model Phat Qhat p q phat (q Qhat) normG normK χ binaryGammaSlice binaryAlphaSlice true false`. -/
lemma concrete_binary_main_directions {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat)
    (c lX uX r : ℝ) (hc : Assumptions.AteConstant c)
    (hOverlap : Assumptions.AteAnchorOverlap (binaryPropensity phat) (binaryArmMean phat) c)
    (hMarginal : Assumptions.AteAnchorMarginalBounds (binaryCovariateMass phat) lX uX) (hr : 0 < r) :
    let l := lX*c^2
    let Qhat := trainingMarginal Phat
    let p := binaryPresentation μX Phat phat
    let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma binaryGammaSlice (p P)
    let χ := Definitions.CsTargetFunctional armContrastMap γ
    let model := noShiftLocalModel (binaryLocalLaws μX phat r l uX)
    let normG := ReferenceDirectionNormComponents.referenceDensityGauge
      ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
    let normK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod (Measure.count : Measure Bool))
    Assumptions.MainDirectionsWith μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l uX) model Phat Qhat p q phat (q Qhat) normG normK χ binaryGammaSlice binaryAlphaSlice true false := by
  classical
  dsimp only
  let l := lX*c^2
  let Qhat := trainingMarginal Phat
  let p := binaryPresentation μX Phat phat
  let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
  let γ := fun P => Definitions.selectedGamma binaryGammaSlice (p P)
  let χ := Definitions.CsTargetFunctional armContrastMap γ
  let model := noShiftLocalModel (binaryLocalLaws μX phat r l uX)
  let normG := ReferenceDirectionNormComponents.referenceDensityGauge
    ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
  let normK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod (Measure.count : Measure Bool))
  let d := binaryPropensityDirection phat
  let e := binaryTreatedMeanDirection phat
  obtain ⟨ct,_hct,_hCap,hAt,hInv,hTwo,hMod,hRect,hRectRev⟩ :=
    AteConcreteApplicationComponents.concrete_binary_feasible_directions μX Phat phat hp c lX uX r hc hOverlap hMarginal hr
  obtain ⟨hFirst,hMixed,hSym⟩ := concrete_binary_target_direction_derivatives μX Phat phat hp c lX uX r hc hOverlap hMarginal hRect hRectRev
  have hMixedNZ : targetSecondRaw μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) Phat Qhat χ d e ≠ 0 := by
    intro h0
    rw [h0] at hMixed
    linarith
  have hRevNZ : targetSecondRaw μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) Phat Qhat χ e d ≠ 0 := by
    rw [hSym]
    exact hMixedNZ
  have hMeanFeasible := hAt.2 e (by simp [e])
  have hParam : Assumptions.ParametricDirectionAt μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      model Phat Qhat p q normG normK χ e := by
    exact ⟨hMeanFeasible.1,hMeanFeasible.2,by rw [hFirst];norm_num⟩
  refine ⟨d,e,e,d,e,ct,hAt,hInv,hTwo,⟨hMixedNZ,hRevNZ⟩,hParam,?_,?_⟩
  · intro _
    exact hMod
  · intro hFalse
    cases hFalse


/-- Assume [`phat` represents the density of `Phat` relative to `(binaryReference μX)`](hyp:hp); [the overlap constant lies strictly between zero and one half (`Assumptions.AteConstant c`)](hyp:hc); [the propensity and both arm means lie pointwise between the overlap margin and one minus that margin (`Assumptions.AteAnchorOverlap (binaryPropensity phat) (binaryArmMean phat) c`)](hyp:hOverlap); [both density-bound constants are positive and bound the covariate density at every point (`Assumptions.AteAnchorMarginalBounds (binaryCovariateMass phat) lX uX`)](hyp:hMarginal); [`r` is positive](hyp:hr). Then [Constructs the complete original binary framework output from the original anchor conditions, without assuming that output as a premise](goal). -/
lemma concrete_binary_application_framework {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat)
    (c lX uX r : ℝ) (hc : Assumptions.AteConstant c)
    (hOverlap : Assumptions.AteAnchorOverlap (binaryPropensity phat) (binaryArmMean phat) c)
    (hMarginal : Assumptions.AteAnchorMarginalBounds (binaryCovariateMass phat) lX uX) (hr : 0 < r) :
    let l := lX*c^2
    let p := binaryPresentation μX Phat phat
    let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma binaryGammaSlice (p P)
    let χ := Definitions.CsTargetFunctional armContrastMap γ
    let model := noShiftLocalModel (binaryLocalLaws μX phat r l uX)
    ApplicationFramework μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l uX) model Phat (trainingMarginal Phat) p q
      binaryGammaSlice binaryAlphaSlice armContrastMap binaryMeanScore χ false := by
  classical
  dsimp only
  let l := lX*c^2
  let p := binaryPresentation μX Phat phat
  let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
  let Qhat := trainingMarginal Phat
  let γ := fun P => Definitions.selectedGamma binaryGammaSlice (p P)
  let χ := Definitions.CsTargetFunctional armContrastMap γ
  let model := noShiftLocalModel (binaryLocalLaws μX phat r l uX)
  let μ := (μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)
  let ν := μX.prod (Measure.count : Measure Bool)
  let normG := ReferenceDirectionNormComponents.referenceDensityGauge μ
  let normK := ReferenceDirectionNormComponents.referenceDensityGauge ν
  have hl : 0 < l := mul_pos hMarginal.1 (sq_pos_of_pos hc.1)
  have hG : IsDirectionNorm μ normG := ReferenceDirectionNormComponents.gauge_isDirectionNorm μ
  have hK : IsDirectionNorm ν normK := ReferenceDirectionNormComponents.gauge_isDirectionNorm ν
  have hModG : ∀ (ψ : X → ℝ) (C : ℝ), Measurable ψ → (∀ x, |ψ x| ≤ C) →
      ∀ g : (X × Bool) × Bool → ℝ, Integrable g μ →
      normG (μ.withDensityᵥ (fun o => ψ o.1.1*g o)) ≤ ENNReal.ofReal C*normG (μ.withDensityᵥ g) := by
    intro ψ C hψ hBound g hg
    exact ReferenceDirectionNormComponents.gauge_modulation μ (fun o => ψ o.1.1) g
      (hψ.comp (measurable_fst.comp measurable_fst)) hg C (fun o => hBound o.1.1)
  have hModK : ∀ (ψ : X → ℝ) (C : ℝ), Measurable ψ → (∀ x, |ψ x| ≤ C) →
      ∀ k : X × Bool → ℝ, Integrable k ν →
      normK (ν.withDensityᵥ (fun z => ψ z.1*k z)) ≤ ENNReal.ofReal C*normK (ν.withDensityᵥ k) := by
    intro ψ C hψ hBound k hk
    exact ReferenceDirectionNormComponents.gauge_modulation ν (fun z => ψ z.1) k
      (hψ.comp measurable_fst) hk C (fun z => hBound z.1)
  have hAnchor := AteApplicationComponents.anchor_binary_admissible μX Phat phat hp c lX uX r hc hOverlap hMarginal
  have hSelf : p Phat=phat := by simp [p,binaryPresentation,anchoredApplicationDensity]
  obtain ⟨hOwner,hSlice⟩ := AteOwnerSliceComponents.concrete_binary_owner_and_slices μX Phat phat hp l uX r hl
  obtain ⟨hRiesz,hIntegrable⟩ := AteRieszComponents.concrete_binary_riesz_and_expectations μX Phat phat hp l uX r hl
  have hRep := concrete_binary_target_slice_representation μX Phat phat hp l uX r hl
  obtain ⟨d₀,d₁,e₀,e₁,dc,ct,hMain,hInv,hTwo,hCurv,hParam,hMod,hPure⟩ :=
    concrete_binary_main_directions μX Phat phat hp c lX uX r hc hOverlap hMarginal hr
  obtain ⟨L₁,L₂,hL₁,hL₂,hC2,hBounds,hTaylor,hChanges⟩ :=
    AteFirstDerivativeChangeComponents.binary_uniform_nuisance_regularity μX l uX hl model Phat Qhat
      (p Phat) (q Qhat) hAnchor normG normK hG hK r ct
  obtain ⟨hDom,hTargetC2⟩ := AteTargetRegularityComponents.concrete_binary_slice_and_target_C2 μX Phat phat hp l uX r hl normG normK hG hK
  obtain ⟨Lχ₂,Lχ₃,hLχ₂,hLχ₃,hHessian⟩ :=
    concrete_binary_target_hessian_bounds μX Phat phat hp l uX r ct hl normG normK hG hK
  have hMom : ∀ RS ∈ model, Definitions.ScoreMoment RS.1 γ binaryMeanScore := by
    intro RS hRS
    exact AteApplicationComponents.binary_candidate_score_moment μX Phat phat hp r l uX hl RS.1 RS.2 hRS
  refine ⟨normG,normK,AteRieszComponents.referenceFunctionDomain ν,AteTargetSliceComponents.binaryTargetSlice,
    r,ct,L₁,L₂,Lχ₂,Lχ₃,d₀,d₁,e₀,e₁,dc,hG,hK,hModG,hModK,hAnchor,
    AteApplicationComponents.binary_slice_class_convex l uX,hOwner,hSlice,hRiesz,hIntegrable,hRep,
    (fun _ _ => rfl),hDom,le_min hL₁.le hL₂.le,⟨hr,hMain.1,hL₁,hL₂,hLχ₂,hLχ₃⟩,
    hC2,hBounds,hTaylor,hChanges,hTargetC2,hHessian,hMain,?_,?_,hCurv,hParam,hMod rfl,hPure,hMom⟩
  · rw [show binaryPresentation μX Phat phat Phat=phat from hSelf]
    exact hInv
  · rw [show binaryPresentation μX Phat phat Phat=phat from hSelf]
    exact hTwo


end Papers.GeneralFunctional.AteConcreteApplicationComponents
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.AteConcreteApplicationComponents

/-- Assume [the quantified membership requirements `∀ PQ ∈ model, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model PQ.1 PQ.2 (p PQ.1) (q PQ.2)`](hyp:hAll). Then [Selected admissible presentations for all original candidates identify the abstract feasible model with the unchanged coupled model](goal).

In notation: `(feasibleModel μ₁ μ₂ μW M p q fun P Q => (P, Q) ∈ model) = model`. -/
lemma selected_feasible_model_eq {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (hAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model PQ.1 PQ.2 (p PQ.1) (q PQ.2)) :
    feasibleModel μ₁ μ₂ μW M p q (fun P Q => (P,Q) ∈ model)=model := by
  ext PQ
  constructor
  · rintro ⟨_hp,_hq,_hPair,hModel⟩
    exact hModel
  · intro hModel
    have hAd := hAll PQ hModel
    have hp := hAd.2.1
    have hq := hAd.2.2.1
    have hPac : (PQ.1 : Measure ((Z₁ × Z₂) × W)) ≪ (μ₁.prod μ₂).prod μW := by
      rw [← hp.2.2]
      exact withDensity_absolutelyContinuous _ _
    have hQac : (PQ.2 : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂ := by
      rw [← hq.2.2]
      exact withDensity_absolutelyContinuous _ _
    exact ⟨hp,hq,⟨⟨hPac,hAd.2.2.2.mono fun x hx => ⟨hx.2.1,hx.1⟩⟩,hQac⟩,hModel⟩

/-- Assume [the functions `εγ εα` of type `ℕ → ℝ≥0`](hyp:εγ,εα). Then [Converts the original positive-count radius regime to the general vanishing-radius and root-floor hypotheses without changing either radius sequence](goal). -/
lemma example_regime_main_floor (cmin : ℝ) (εγ εα : ℕ → ℝ≥0)
    (h : Assumptions.ExampleRadiusRegime cmin εγ εα) :
    Assumptions.TolerancesVanish (fun n => (εγ n : ℝ)) (fun n => (εα n : ℝ)) ∧
      Assumptions.MainMixedBiasToleranceFloor cmin (fun n => (εγ n : ℝ)) (fun n => (εα n : ℝ)) := by
  obtain ⟨N,hFloor⟩ := h.2.2.2
  refine ⟨⟨h.2.1,h.2.2.1⟩,⟨h.1,max N 1,?_⟩⟩
  intro n hn
  exact hFloor n ((le_max_left N 1).trans hn)
    (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hn))


/-- With [`phat` representing the density of `Phat` relative to `(binaryReference μX)`](hyp:hp); [the overlap constant lying strictly between zero and one half for `c`](hyp:hc); [pointwise bounds between c and 1-c for the propensity and both arm regressions for `(binaryPropensity phat) (binaryArmMean phat) c`](hyp:hOverlap); [positive lower and upper constants bounding the covariate density at every point for `(binaryCovariateMass phat) lX uX`](hyp:hMarginal); [strict positivity of `r`](hyp:hr); [a probability covariate measure admitting an order-ten nondegenerate family for `μX`](hyp:hNondeg); [the quantile level lying strictly between one half and one for `ξ`](hyp:hξ); [strict positivity of `cmin`](hyp:hFloor), [Derives the complete original binary framework and lower rate on the full original model from the original source inputs](goal). -/
lemma concrete_binary_application_and_lower_rate {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat)
    (c lX uX r ξ cmin : ℝ) (hc : Assumptions.AteConstant c)
    (hOverlap : Assumptions.AteAnchorOverlap (binaryPropensity phat) (binaryArmMean phat) c)
    (hMarginal : Assumptions.AteAnchorMarginalBounds (binaryCovariateMass phat) lX uX) (hr : 0 < r)
    (hNondeg : Assumptions.AteSlicingNondegeneracy μX)
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hFloor : 0 < cmin) :
    let l := lX*c^2
    let p := binaryPresentation μX Phat phat
    let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma binaryGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
    let χ := Definitions.CsTargetFunctional armContrastMap γ
    let model := noShiftLocalModel (binaryLocalLaws μX phat r l uX)
    ApplicationFramework μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l uX) model Phat (trainingMarginal Phat) p q
      binaryGammaSlice binaryAlphaSlice armContrastMap binaryMeanScore χ false ∧
    ConcreteLowerRate χ γ α model Phat (trainingMarginal Phat) ξ cmin
      ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false := by
  classical
  dsimp only
  let l := lX*c^2
  let M := binarySliceClass l uX
  let p := binaryPresentation μX Phat phat
  let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
  let γ := fun P => Definitions.selectedGamma binaryGammaSlice (p P)
  let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
  let χ := Definitions.CsTargetFunctional armContrastMap γ
  let Qhat := trainingMarginal Phat
  let model := noShiftLocalModel (binaryLocalLaws μX phat r l uX)
  let coupling := fun P Q => (P,Q) ∈ model
  let ν := μX.prod (Measure.count : Measure Bool)
  let νρ := fun R => conditionalScoreDerivative (Measure.count : Measure Bool) (p R) binaryMeanScore (γ R)
  let νm := fun R S z => -α R S z*νρ R z
  let γC := fun R => selectedFunctionClass ν (γ R)
  let αC := fun R S => selectedFunctionClass ν (α R S)
  let Γγ := fun (x : X) h => selectedFunctionClass (Measure.count : Measure Bool) (binaryGammaSlice x h)
  let Γα := fun (x : X) h k => selectedFunctionClass (Measure.count : Measure Bool) (binaryAlphaSlice x h k)
  have hl : 0 < l := mul_pos hMarginal.1 (sq_pos_of_pos hc.1)
  have hFrame : ApplicationFramework μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      M model Phat Qhat p q binaryGammaSlice binaryAlphaSlice armContrastMap binaryMeanScore χ false :=
    AteConcreteApplicationComponents.concrete_binary_application_framework μX Phat phat hp c lX uX r hc hOverlap hMarginal hr
  refine ⟨hFrame,?_⟩
  have hAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      M model PQ.1 PQ.2 (p PQ.1) (q PQ.2) := by
    intro PQ hPQ
    exact AteApplicationComponents.binary_candidate_admissible μX Phat phat hp r l uX PQ.1 PQ.2 hPQ
  have hModelEq : feasibleModel μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) M p q coupling=model :=
    selected_feasible_model_eq μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) M model p q hAll
  obtain ⟨normG,normK,domain,Φ,rReg,ct,L₁,L₂,Lχ₂,Lχ₃,d₀,d₁,e₀,e₁,dc,
    hG,hK,hModG,hModK,hAnchor,hConv,hOwner,hSlice,hRiesz,hInt,hRep,_hChiEq,hDom,_hFloorFrame,hNeigh,
    hC2,hBounds,hTaylor,hChange,hTargetC2,hHessian,hAt,hInv,hTwo,hCurv,hParam,hMod,hPure,hScore⟩ := hFrame
  have hDirections : Assumptions.MainDirectionsWith μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      M model Phat Qhat p q (p Phat) (q Qhat) normG normK χ binaryGammaSlice binaryAlphaSlice true false :=
    ⟨d₀,d₁,e₀,e₁,dc,ct,hAt,hInv,hTwo,hCurv,hParam,(fun _ => hMod),hPure⟩
  have hDensity := AteApplicationComponents.anchor_binary_density_bounded μX Phat phat hp c lX uX hc hOverlap hMarginal
  have hNontrivial : Assumptions.CondSpaceNontrivial μX := by
    simpa only [Assumptions.CondSpaceNontrivial,Definitions.NondegeneracyIndex] using Classical.choice hNondeg.2
  obtain ⟨_δ,_hδ,C,hC,hRate⟩ := MainMixedBias
    (μ₁ := μX) (μ₂ := (Measure.count : Measure Bool)) (μW := (Measure.count : Measure Bool))
    (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat)
    (normG := normG) (normK := normK) (m₁ := armContrastMap) (ρ := binaryMeanScore)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γC) (αClass := αC)
    (Γγ := Γγ) (Γα := Γα) (valueγ := binaryGammaSlice) (valueα := binaryAlphaSlice)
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
    (h_nuisanceBounds := by simpa only [hModelEq] using hBounds)
    (h_remainder := by simpa only [hModelEq] using hTaylor)
    (h_change := by simpa only [hModelEq] using hChange)
    (h_targetC2 := by simpa only [hModelEq] using hTargetC2)
    (h_hessian := by simpa only [hModelEq] using hHessian)
    (h_directions := by simpa only [hModelEq] using hDirections)
    (h_owner := by simpa only [hModelEq] using hOwner)
    (h_quantile := hξ) (h_floorConstant := hFloor)
    (h_affine := AteApplicationComponents.binary_score_affine)
    (h_score := by simpa only [hModelEq] using hScore)
  refine ⟨C,hC,?_⟩
  intro εγ εα hRegime
  have hReg := example_regime_main_floor cmin εγ εα hRegime
  obtain ⟨N,hLarge⟩ := hRate εγ εα hReg.1 hReg.2
  refine ⟨N,?_⟩
  intro n hn hN
  have hBound := hLarge n hn hN
  simp only [hModelEq] at hBound
  change ENNReal.ofReal (C*((εγ n : ℝ)*(εα n : ℝ)+0+(Real.sqrt n)⁻¹)) ≤ _
  simpa only [add_zero,csRiskAt,dif_pos hN] using hBound

end Papers.GeneralFunctional.AteConcreteApplicationComponents
