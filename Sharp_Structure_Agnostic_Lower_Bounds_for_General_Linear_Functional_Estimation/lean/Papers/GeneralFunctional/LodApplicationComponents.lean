module
public import Papers.GeneralFunctional.LodMainDirectionComponents
public import Papers.GeneralFunctional.AteConcreteApplicationComponents
public import Papers.GeneralFunctional.T7
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace Papers.GeneralFunctional.LodApplicationComponents
open LodTargetSliceComponents

/-- Assume [a represented binary anchor density with positive ordered pointwise lower and upper bounds (`Assumptions.LodAnchorDensity μX Phat phat l u`)](hyp:hb). Then [The original pointwise LOD anchor box supplies the actual anchored admissible presentation in the unchanged full local model](goal).

The conclusion in notation is `Assumptions.AdmissiblePresentation μX Measure.count Measure.count (binarySliceClass l u) (noShiftLocalModel (binaryLocalLaws μX phat r l u)) Phat (trainingMarginal Phat) (binaryPresentation μX Phat phat Phat) (applicationDensity (μX.prod Measure.count) (fun x => True) (trainingMarginal Phat))`. -/
lemma anchor_admissible {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (l u r : ℝ) (hb : Assumptions.LodAnchorDensity μX Phat phat l u) :
    Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) (noShiftLocalModel (binaryLocalLaws μX phat r l u)) Phat (trainingMarginal Phat)
      (binaryPresentation μX Phat phat Phat)
      (applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) (trainingMarginal Phat)) := by
  have hLaw : Phat ∈ binaryLocalLaws μX phat r l u := by
    refine ⟨phat,hb.1,True.intro,?_,?_⟩
    · change eLpNorm (fun o => phat o-phat o) ⊤ _ ≤ _
      simp only [sub_self]
      change eLpNorm (0 : ((X × Bool) × Bool) → ℝ) ⊤ _ ≤ _
      rw [eLpNorm_zero]
      exact bot_le
    · exact ae_of_all _ fun o => ⟨by linarith [(hb.2.2.2 o).1,hb.2.1],by linarith [(hb.2.2.2 o).2,hb.2.1,hb.2.2.1]⟩
  exact AteApplicationComponents.binary_candidate_admissible μX Phat phat hb.1 r l u Phat (trainingMarginal Phat) ⟨hLaw,rfl⟩

/-- Assume [an anchor density representation with positive lower and finite upper pointwise cell bounds (`Assumptions.LodAnchorDensity μX Phat phat l u`)](hyp:hb); [positivity of `r`](hyp:hr); [positive actual covariate probability that the treated arm response mean differs from one half (`Assumptions.LodNondegeneracy Phat phat`)](hyp:hNonzero); [the pointwise identities or nonvanishing requirements `∀ PQ ∈ noShiftLocalModel (binaryLocalLaws μX phat r l u), χ PQ.1 PQ.2 = Definitions.CsTargetFunctional armContrastMap (fun P => Definitions.selectedGamma lodGammaSlice (binaryPresentation μX Phat phat P)) PQ.1 PQ.2`](hyp:hActual). Then [Assembles the complete original pure application framework for any target agreeing on the full coupled model, with nuisance constants above any requested floor](goal).

In notation: `ApplicationFramework μX Measure.count Measure.count (binarySliceClass l u) (noShiftLocalModel (binaryLocalLaws μX phat r l u)) Phat (trainingMarginal Phat) (binaryPresentation μX Phat phat) (applicationDensity (μX.prod Measure.count) fun x => True) lodGammaSlice binaryAlphaSlice armContrastMap lodScore χ true floor`. -/
lemma framework_for_target {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (l u r : ℝ) (hb : Assumptions.LodAnchorDensity μX Phat phat l u) (hr : 0 < r)
    (hNonzero : Assumptions.LodNondegeneracy Phat phat)
    (χ : ProbabilityMeasure ((X × Bool) × Bool) → ProbabilityMeasure (X × Bool) → ℝ)
    (hActual : ∀ PQ ∈ noShiftLocalModel (binaryLocalLaws μX phat r l u),
      χ PQ.1 PQ.2=Definitions.CsTargetFunctional armContrastMap
        (fun P => Definitions.selectedGamma lodGammaSlice (binaryPresentation μX Phat phat P)) PQ.1 PQ.2)
    (floor : ℝ) :
    ApplicationFramework μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) (noShiftLocalModel (binaryLocalLaws μX phat r l u)) Phat (trainingMarginal Phat)
      (binaryPresentation μX Phat phat) (applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True))
      lodGammaSlice binaryAlphaSlice armContrastMap lodScore χ true floor := by
  classical
  let p := binaryPresentation μX Phat phat
  let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
  let Qhat := trainingMarginal Phat
  let γ := fun P => Definitions.selectedGamma lodGammaSlice (p P)
  let χIntegral := Definitions.CsTargetFunctional armContrastMap γ
  let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)
  let μ := (μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)
  let ν := μX.prod (Measure.count : Measure Bool)
  let normG := ReferenceDirectionNormComponents.referenceDensityGauge μ
  let normK := ReferenceDirectionNormComponents.referenceDensityGauge ν
  have hl := hb.2.1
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
  have hAnchor := anchor_admissible μX Phat phat l u r hb
  have hSelf : binaryPresentation μX Phat phat Phat=phat := by simp [binaryPresentation,anchoredApplicationDensity]
  obtain ⟨hOwner,hSlice⟩ := concrete_lod_owner_and_slices μX Phat phat hb.1 l u r hl
  obtain ⟨hRiesz,hIntegrable,hMom⟩ := LodRieszComponents.concrete_lod_riesz_and_expectations μX Phat phat hb.1 r l u hl
  have hRep := concrete_lod_target_slice_representation μX Phat phat hb.1 l u r hl
  obtain ⟨d₀,d₁,e₀,e₁,dc,ct,hMain,hInv,hTwo,hCurv,hParam,hMod,hPure⟩ :=
    LodMainDirectionComponents.concrete_main_directions_for_target μX Phat phat l u r hb hr hNonzero χ hActual
  obtain ⟨L₁,L₂,hL₁,hL₂,hFloor,hAll⟩ :=
    LodUniformNuisanceComponents.concrete_lod_uniform_nuisance_regularity μX Phat phat l u r hb normG normK hG hK floor
  obtain ⟨hC2,hBounds,hTaylor,hChanges⟩ := hAll r ct
  obtain ⟨hDom,hIntegralC2,_hActualC2⟩ := LodTargetRegularityComponents.concrete_lod_slice_and_target_C2
    μX Phat phat hb.1 l u r r hl normG normK hG hK
  have hTargetC2 := DsTargetRegularityComponents.target_C2_congr_on_model μX (Measure.count : Measure Bool)
    (Measure.count : Measure Bool) (binarySliceClass l u) model (p Phat) (q Qhat) normG normK r
    χ χIntegral hActual hIntegralC2
  have hNoShift : ∀ PQ ∈ model,PQ.2=trainingMarginal PQ.1 := fun PQ hPQ => hPQ.2
  obtain ⟨Lχ₂,Lχ₃,hLχ₂,hLχ₃,hHessAll⟩ := LodTargetHessianComponents.uniform_target_hessian_bounds
    μX l u hl model γ hRep hNoShift (p Phat) (q Qhat) normG normK hG hK
  have hHessian := hHessAll r ct χ hActual
  refine ⟨normG,normK,AteRieszComponents.referenceFunctionDomain ν,LodTargetSliceComponents.lodTargetSlice,
    r,ct,L₁,L₂,Lχ₂,Lχ₃,d₀,d₁,e₀,e₁,dc,hG,hK,hModG,hModK,hAnchor,
    AteApplicationComponents.binary_slice_class_convex l u,hOwner,hSlice,hRiesz,hIntegrable,hRep,
    hActual,hDom,le_min hFloor.1 hFloor.2,⟨hr,hMain.1,hL₁,hL₂,hLχ₂,hLχ₃⟩,
    ?_,?_,?_,?_,hTargetC2,hHessian,hMain,?_,?_,hCurv,hParam,hMod rfl,hPure,hMom⟩
  · simpa only [hSelf] using hC2
  · simpa only [hSelf] using hBounds
  · simpa only [hSelf] using hTaylor
  · simpa only [hSelf] using hChanges
  · simpa only [hSelf] using hInv
  · simpa only [hSelf] using hTwo

/-- Assume [an anchor density representation with positive lower and finite upper pointwise cell bounds (`Assumptions.LodAnchorDensity μX Phat phat l u`)](hyp:hb); [positivity of `r`](hyp:hr); [positive actual covariate probability that the treated arm response mean differs from one half (`Assumptions.LodNondegeneracy Phat phat`)](hyp:hNonzero). Then [The original anchor and nondegeneracy assumptions imply the complete original pure application framework for the actual LOD target](goal).

In notation: `ApplicationFramework μX Measure.count Measure.count (binarySliceClass l u) (noShiftLocalModel (binaryLocalLaws μX phat r l u)) Phat (trainingMarginal Phat) (binaryPresentation μX Phat phat) (applicationDensity (μX.prod Measure.count) fun x => True) lodGammaSlice binaryAlphaSlice armContrastMap lodScore (fun P _Q => Definitions.LodTarget μX P) true floor`. -/
lemma actual_framework {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (l u r : ℝ) (hb : Assumptions.LodAnchorDensity μX Phat phat l u) (hr : 0 < r)
    (hNonzero : Assumptions.LodNondegeneracy Phat phat) (floor : ℝ) :
    ApplicationFramework μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) (noShiftLocalModel (binaryLocalLaws μX phat r l u)) Phat (trainingMarginal Phat)
      (binaryPresentation μX Phat phat) (applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True))
      lodGammaSlice binaryAlphaSlice armContrastMap lodScore (fun P _Q => Definitions.LodTarget μX P) true floor := by
  exact framework_for_target μX Phat phat l u r hb hr hNonzero _
    (concrete_lod_target_agreement μX Phat phat hb.1 l u r) floor

/-- Assume [a represented binary anchor density with positive ordered pointwise lower and upper bounds (`Assumptions.LodAnchorDensity μX Phat phat l u`)](hyp:hb), and [positivity `0 < r`](hyp:hr), and [the treated-arm mean differing from one half on a set of positive covariate-marginal probability (`Assumptions.LodNondegeneracy Phat phat`)](hyp:hNonzero). Then [The same original assumptions imply the complete pure application framework for the integral target used by the general theorem](goal).

The conclusion in notation is `ApplicationFramework μX Measure.count Measure.count (binarySliceClass l u) (noShiftLocalModel (binaryLocalLaws μX phat r l u)) Phat (trainingMarginal Phat) (binaryPresentation μX Phat phat) (applicationDensity (μX.prod Measure.count) fun x => True) lodGammaSlice binaryAlphaSlice armContrastMap lodScore (Definitions.CsTargetFunctional armContrastMap fun P => Definitions.selectedGamma lodGammaSlice (binaryPresentation μX Phat phat P)) true floor`. -/
lemma integral_framework {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (l u r : ℝ) (hb : Assumptions.LodAnchorDensity μX Phat phat l u) (hr : 0 < r)
    (hNonzero : Assumptions.LodNondegeneracy Phat phat) (floor : ℝ) :
    ApplicationFramework μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) (noShiftLocalModel (binaryLocalLaws μX phat r l u)) Phat (trainingMarginal Phat)
      (binaryPresentation μX Phat phat) (applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True))
      lodGammaSlice binaryAlphaSlice armContrastMap lodScore
      (Definitions.CsTargetFunctional armContrastMap (fun P => Definitions.selectedGamma lodGammaSlice (binaryPresentation μX Phat phat P))) true floor := by
  exact framework_for_target μX Phat phat l u r hb hr hNonzero _ (fun _ _ => rfl) floor


/-- Assume [a represented binary anchor density with positive ordered pointwise lower and upper bounds (`Assumptions.LodAnchorDensity μX Phat phat l u`)](hyp:hb). Then [Both selected binary anchor density presentations represent their laws and admit one common positive lower and finite ordered upper almost-everywhere density bound](goal).

Derives common positive lower and finite upper bounds for both actual anchor densities from the original pointwise joint box.

The conclusion in notation is `Assumptions.DensityBounded (binaryReference μX) (μX.prod Measure.count) Phat (trainingMarginal Phat) (binaryPresentation μX Phat phat Phat) (applicationDensity (μX.prod Measure.count) (fun x => True) (trainingMarginal Phat))`. -/
lemma anchor_density_bounded {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (l u : ℝ) (hb : Assumptions.LodAnchorDensity μX Phat phat l u) :
    Assumptions.DensityBounded (binaryReference μX) (μX.prod (Measure.count : Measure Bool))
      Phat (trainingMarginal Phat) (binaryPresentation μX Phat phat Phat)
      (applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) (trainingMarginal Phat)) := by
  have hSelf : binaryPresentation μX Phat phat Phat=phat := by simp [binaryPresentation,anchoredApplicationDensity]
  rw [hSelf]
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod (Measure.count : Measure Bool))
    (Measure.count : Measure Bool) Phat phat hb.1
  have hQ := ApplicationDensityComponents.application_density_represents (μX.prod (Measure.count : Measure Bool))
    (fun _ => True) (trainingMarginal Phat) _ hMarg
  have hAE := (ApplicationDensityComponents.application_density_ae (μX.prod (Measure.count : Measure Bool))
    (fun _ => True) (trainingMarginal Phat) _ hMarg).trans
      (Filter.EventuallyEq.of_eq (AteApplicationComponents.binary_marginal_density phat))
  refine ⟨l,2*u,hb.1,hQ,hb.2.1,by linarith [hb.2.1,hb.2.2.1],?_,?_⟩
  · exact ae_of_all _ fun o => ⟨(hb.2.2.2 o).1,by linarith [(hb.2.2.2 o).2,hb.2.1,hb.2.2.1]⟩
  · filter_upwards [hAE] with z hz
    rw [hz]
    unfold binaryTreatmentMass
    constructor <;>linarith [(hb.2.2.2 (z,false)).1,(hb.2.2.2 (z,false)).2,
      (hb.2.2.2 (z,true)).1,(hb.2.2.2 (z,true)).2,hb.2.1]

/-- Assume [the raw density represents the anchor law and lies pointwise between a positive lower bound and its upper bound (`Assumptions.LodAnchorDensity μX Phat phat l u`)](hyp:hb); [`r` is positive](hyp:hr); [the treated conditional mean differs from one half on a set of positive actual covariate probability (`Assumptions.LodNondegeneracy Phat phat`)](hyp:hNonzero); [the conditioning reference has a nondegenerate slicing object at the designated nondegeneracy index (`Assumptions.CondSpaceNontrivial μX`)](hyp:hNontrivial); [`ξ` lies strictly between one half and one](hyp:hξ); [`cmin` is positive](hyp:hFloor). Then [Derives the complete original quadratic plus product plus root quantile lower rate on the unchanged full coupled model from the general theorem](goal). -/
lemma concrete_integral_lower_rate {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (l u r ξ cmin : ℝ) (hb : Assumptions.LodAnchorDensity μX Phat phat l u) (hr : 0 < r)
    (hNonzero : Assumptions.LodNondegeneracy Phat phat)
    (hNontrivial : Assumptions.CondSpaceNontrivial μX)
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hFloor : 0 < cmin) :
    let p := binaryPresentation μX Phat phat
    let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma lodGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
    let χ := Definitions.CsTargetFunctional armContrastMap γ
    let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)
    ConcreteLowerRate χ γ α model Phat (trainingMarginal Phat) ξ cmin
      ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ true := by
  classical
  dsimp only
  let p := binaryPresentation μX Phat phat
  let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
  let γ := fun P => Definitions.selectedGamma lodGammaSlice (p P)
  let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
  let χ := Definitions.CsTargetFunctional armContrastMap γ
  let M := binarySliceClass l u
  let Qhat := trainingMarginal Phat
  let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)
  let coupling := fun P Q => (P,Q) ∈ model
  let ν := μX.prod (Measure.count : Measure Bool)
  let νρ := fun R => conditionalScoreDerivative (Measure.count : Measure Bool) (p R) lodScore (γ R)
  let νm := fun R S z => -α R S z*νρ R z
  let γC := fun R => selectedFunctionClass ν (γ R)
  let αC := fun R S => selectedFunctionClass ν (α R S)
  let Γγ := fun (x : X) h => selectedFunctionClass (Measure.count : Measure Bool) (lodGammaSlice x h)
  let Γα := fun (x : X) h k => selectedFunctionClass (Measure.count : Measure Bool) (binaryAlphaSlice x h k)
  have hFrame : ApplicationFramework μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      M model Phat Qhat p q lodGammaSlice binaryAlphaSlice armContrastMap lodScore χ true :=
    integral_framework μX Phat phat l u r hb hr hNonzero 0
  have hAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      M model PQ.1 PQ.2 (p PQ.1) (q PQ.2) := by
    intro PQ hPQ
    exact AteApplicationComponents.binary_candidate_admissible μX Phat phat hb.1 r l u PQ.1 PQ.2 hPQ
  have hModelEq : feasibleModel μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) M p q coupling=model :=
    AteConcreteApplicationComponents.selected_feasible_model_eq μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) M model p q hAll
  obtain ⟨normG,normK,domain,Φ,rReg,ct,L₁,L₂,Lχ₂,Lχ₃,d₀,d₁,e₀,e₁,dc,
    hG,hK,hModG,hModK,hAnchor,hConv,hOwner,hSlice,hRiesz,hInt,hRep,_hChiEq,hDom,_hFloorFrame,hNeigh,
    hC2,hBounds,hTaylor,hChange,hTargetC2,hHessian,hAt,hInv,hTwo,hCurv,hParam,hMod,hPure,_hScore⟩ := hFrame
  have hDirections : Assumptions.MainDirectionsWith μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      M model Phat Qhat p q (p Phat) (q Qhat) normG normK χ lodGammaSlice binaryAlphaSlice true true :=
    ⟨d₀,d₁,e₀,e₁,dc,ct,hAt,hInv,hTwo,hCurv,hParam,(fun _ => hMod),hPure⟩
  have hDensity := anchor_density_bounded μX Phat phat l u hb
  obtain ⟨_δ,_hδ,C,hC,hRate⟩ := Main
    (μ₁ := μX) (μ₂ := (Measure.count : Measure Bool)) (μW := (Measure.count : Measure Bool))
    (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat)
    (normG := normG) (normK := normK) (m₁ := armContrastMap) (ρ := lodScore)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γC) (αClass := αC)
    (Γγ := Γγ) (Γα := Γα) (valueγ := lodGammaSlice) (valueα := binaryAlphaSlice)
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
  refine ⟨C,hC,?_⟩
  intro εγ εα hRegime
  have hReg := AteConcreteApplicationComponents.example_regime_main_floor cmin εγ εα hRegime
  obtain ⟨N,hLarge⟩ := hRate εγ εα hReg.1 hReg.2
  refine ⟨N,?_⟩
  intro n hn hN
  have hBound := hLarge n hn hN
  simp only [hModelEq] at hBound
  change ENNReal.ofReal (C*((εγ n : ℝ)*(εα n : ℝ)+(εγ n : ℝ)^2+(Real.sqrt n)⁻¹)) ≤ _
  simpa only [add_zero,csRiskAt,dif_pos hN] using hBound

end Papers.GeneralFunctional.LodApplicationComponents
