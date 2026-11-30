module
public import Papers.GeneralFunctional.AttRateTransportComponents
public import Papers.GeneralFunctional.DsRieszComponents
public import Papers.GeneralFunctional.DsApplicationComponents
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.DsRateTransportComponents

universe v

/-- With [measurability of `phat`](hyp:hp); [measurability of `f₁`](hyp:hf₁); [measurability of `f₂`](hyp:hf₂), [Both original flat DS selected nuisance functions are measurable at EVERY probability law from the original measurable anchor and known density functions](goal). -/
lemma flat_nuisances_measurable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (P : ProbabilityMeasure (X × Bool)) (phat : X × Bool → ℝ) (hp : Measurable phat)
    (f₁ f₂ : X → ℝ) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (R : ProbabilityMeasure (X × Bool)) :
    let p := anchoredApplicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) P phat
    Measurable (binaryMean (p R)) ∧ Measurable (fun x => (f₂ x-f₁ x)/(p R (x,false)+p R (x,true))) := by
  dsimp only
  have hm := AttRateTransportComponents.anchored_density_measurable (μX.prod (Measure.count : Measure Bool)) (fun _ => True) P phat hp R
  exact ⟨DsLawComponents.binary_mean_measurable _ hm,(hf₂.sub hf₁).div
    ((hm.comp (measurable_id.prodMk (measurable_const (a := false)))).add (hm.comp (measurable_id.prodMk (measurable_const (a := true)))))⟩

/-- [The actual lifted DS selected regression equals the pointwise singleton lift of the original flat selected binary mean](goal). -/
lemma selected_gamma_lift {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (P : ProbabilityMeasure (X × Bool)) (phat : X × Bool → ℝ) (R : ProbabilityMeasure (X × Bool)) :
    Definitions.selectedGamma dsGammaSlice
      (absentPresentation μX (Measure.count : Measure Bool) (fun _ => True) P phat (liftAbsentLaw R : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool)))=
    (fun z => binaryMean (anchoredApplicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) P phat R) z.1) := by
  funext z
  simp only [Definitions.selectedGamma,dsGammaSlice,absentPresentation,AttLawComponents.drop_lift,binaryMean]

/-- [The original DS lifted auxiliary equals the pointwise singleton lift of the exact original flat signed-density auxiliary,with physical target law retained](goal). -/
lemma selected_alpha_lift {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (P : ProbabilityMeasure (X × Bool)) (phat : X × Bool → ℝ) (f₁ f₂ : X → ℝ)
    (R : ProbabilityMeasure (X × Bool)) (Q : ProbabilityMeasure X) :
    Definitions.selectedAlpha (dsAlphaSlice f₁ f₂)
      (absentPresentation μX (Measure.count : Measure Bool) (fun _ => True) P phat (liftAbsentLaw R : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool)))
      (applicationDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) (fun _ => True) (liftAbsentTarget Q))=
    (fun z => (f₂ z.1-f₁ z.1)/
      (anchoredApplicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) P phat R (z.1,false)+
        anchoredApplicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) P phat R (z.1,true))) := by
  funext z
  simp only [Definitions.selectedAlpha,dsAlphaSlice,absentPresentation,AttLawComponents.drop_lift]

/-- [Dropping the actual singleton observation lift preserves the original DsTarget exactly](goal). -/
lemma target_lift {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (F₁ F₂ : ProbabilityMeasure X) (R : ProbabilityMeasure (X × Bool)) :
    Definitions.DsTarget μX (dropAbsentLaw (liftAbsentLaw R : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool))) F₁ F₂=
      Definitions.DsTarget μX R F₁ F₂ := by rw [AttLawComponents.drop_lift]

/-- Assume [measurability of `phat`](hyp:hp), and [measurability of `f₁`](hyp:hf₁), and [measurability of `f₂`](hyp:hf₂). Then [Every lifted fitted candidate drops to an original full noShift fitted candidate at the SAME two unsquared radii,with BOTH exact L2 errors under its ACTUAL training marginal](goal).

The conclusion in notation is `have pF := anchoredApplicationDensity (μX.prod Measure.count) (fun x => True) P phat; have pL := absentPresentation μX Measure.count (fun x => True) P phat; have qL := applicationDensity (μX.prod Measure.count) fun x => True; have gF := fun R => binaryMean (pF R); have aF := fun R _Q x => (f₂ x - f₁ x) / (pF R (x, false) + pF R (x, true)); have gL := fun R => Definitions.selectedGamma dsGammaSlice (pL R); have aL := fun R Q => Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) (pL R) (qL Q); ∀ (g a : NNReal), ∀ PQ ∈ fittedUncertaintyClass (absentModel laws trainingMarginal) gL aL (gL (liftAbsentLaw P)) (aL (liftAbsentLaw P) (liftAbsentTarget (trainingMarginal P))) g a, ∃ RS ∈ fittedUncertaintyClass (noShiftLocalModel laws) gF aF (gF P) (aF P (trainingMarginal P)) g a, (liftAbsentLaw RS.1, liftAbsentTarget RS.2) = PQ`. -/
lemma fitted_class_lift_cover {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (P : ProbabilityMeasure (X × Bool)) (phat : X × Bool → ℝ) (hp : Measurable phat)
    (f₁ f₂ : X → ℝ) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (laws : Set (ProbabilityMeasure (X × Bool))) :
    let pF := anchoredApplicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) P phat
    let pL : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) → (X × PUnit.{v+1}) × Bool → ℝ :=
      absentPresentation μX (Measure.count : Measure Bool) (fun _ => True) P phat
    let qL := applicationDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) (fun _ => True)
    let gF := fun R => binaryMean (pF R)
    let aF := fun R (_Q : ProbabilityMeasure X) x => (f₂ x-f₁ x)/(pF R (x,false)+pF R (x,true))
    let gL := fun R => Definitions.selectedGamma dsGammaSlice (pL R)
    let aL := fun R Q => Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) (pL R) (qL Q)
    ∀ g a : ℝ≥0,∀ PQ ∈ fittedUncertaintyClass (absentModel laws trainingMarginal) gL aL
      (gL (liftAbsentLaw P)) (aL (liftAbsentLaw P) (liftAbsentTarget (trainingMarginal P))) g a,
      ∃ RS ∈ fittedUncertaintyClass (noShiftLocalModel laws) gF aF (gF P) (aF P (trainingMarginal P)) g a,
        ((liftAbsentLaw RS.1 : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool)),
          (liftAbsentTarget RS.2 : ProbabilityMeasure (X × PUnit.{v+1})))=PQ := by
  dsimp only
  let pF := anchoredApplicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) P phat
  let pL : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) → (X × PUnit.{v+1}) × Bool → ℝ := absentPresentation μX (Measure.count : Measure Bool) (fun _ => True) P phat
  let qL := applicationDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) (fun _ => True)
  let gF := fun R => binaryMean (pF R)
  let aF := fun R (_Q : ProbabilityMeasure X) x => (f₂ x-f₁ x)/(pF R (x,false)+pF R (x,true))
  let gL := fun R => Definitions.selectedGamma dsGammaSlice (pL R)
  let aL := fun R Q => Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) (pL R) (qL Q)
  intro g a PQ hPQ
  rcases PQ with ⟨RL,QL⟩
  obtain ⟨hModel,_hFitG,_hFitA,_hCandG,_hCandA,hGerr,hAerr⟩ := hPQ
  obtain ⟨R,hR,hRL,hQL⟩ := hModel
  change RL=liftAbsentLaw R at hRL
  change QL=liftAbsentTarget (trainingMarginal R) at hQL
  subst RL
  subst QL
  have hMeasP := flat_nuisances_measurable μX P phat hp f₁ f₂ hf₁ hf₂ P
  have hMeasR := flat_nuisances_measurable μX P phat hp f₁ f₂ hf₁ hf₂ R
  have hGP : gL (liftAbsentLaw P)=(fun z => gF P z.1) := selected_gamma_lift μX P phat P
  have hGR : gL (liftAbsentLaw R)=(fun z => gF R z.1) := selected_gamma_lift μX P phat R
  have hAP : aL (liftAbsentLaw P) (liftAbsentTarget (trainingMarginal P))=(fun z => aF P (trainingMarginal P) z.1) := selected_alpha_lift μX P phat f₁ f₂ P (trainingMarginal P)
  have hAR : aL (liftAbsentLaw R) (liftAbsentTarget (trainingMarginal R))=(fun z => aF R (trainingMarginal R) z.1) := selected_alpha_lift μX P phat f₁ f₂ R (trainingMarginal R)
  have hGEq : l2Error (trainingMarginal (liftAbsentLaw R) : Measure (X × PUnit.{v+1}))
      (gL (liftAbsentLaw P)) (gL (liftAbsentLaw R))=l2Error (trainingMarginal R : Measure X) (gF P) (gF R) := by
    rw [hGP,hGR,AttLawComponents.marginal_lift]
    exact AttRateTransportComponents.singleton_l2_error (trainingMarginal R) (gF P) (gF R) hMeasP.1 hMeasR.1
  have hAEq : l2Error (trainingMarginal (liftAbsentLaw R) : Measure (X × PUnit.{v+1}))
      (aL (liftAbsentLaw P) (liftAbsentTarget (trainingMarginal P))) (aL (liftAbsentLaw R) (liftAbsentTarget (trainingMarginal R)))=
      l2Error (trainingMarginal R : Measure X) (aF P (trainingMarginal P)) (aF R (trainingMarginal R)) := by
    rw [hAP,hAR,AttLawComponents.marginal_lift]
    exact AttRateTransportComponents.singleton_l2_error (trainingMarginal R) _ _ hMeasP.2 hMeasR.2
  rw [hGEq] at hGerr
  rw [hAEq] at hAerr
  exact ⟨(R,trainingMarginal R),⟨⟨hR,rfl⟩,hMeasP.1,hMeasP.2,hMeasR.1,hMeasR.2,hGerr,hAerr⟩,rfl⟩


/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod Measure.count) P phat`)](hyp:hp); [positivity of `l`](hyp:hl); [positivity of `u`](hyp:hu); [the numerical bounds `l ≤ u`](hyp:hlu); [positivity of `r`](hyp:hr); [the almost-everywhere bounds `∀ᵐ (o : X × Bool) ∂μX.prod Measure.count, l ≤ phat o ∧ phat o ≤ u`](hyp:hpBox); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity μX F₁ f₁`)](hyp:hf₁); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity μX F₂ f₂`)](hyp:hf₂); [the known covariate-shift density bounds (`Assumptions.DsKnownDensitiesBounded f₁ f₂ CF`)](hyp:hKnown); [distinctness of the known covariate-shift distributions (`Assumptions.DsDistributionsDistinct F₁ F₂`)](hyp:hDistinct); [the covariate-shift slicing nondegeneracy (`Assumptions.DsSlicingNondegeneracy μX`)](hyp:hNondeg); [the confidence level lying strictly between one half and one (`Assumptions.ExamplesQuantileLevel ξ`)](hyp:hξ); [positivity of `cmin`](hyp:hFloor). Then [Original DS source assumptions imply the EXACT FULL original flat ConcreteLowerRate for actual DsTarget and original independentNplusN experiment,all original regimes retained](goal). -/
lemma concrete_ds_flat_lower_rate {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × Bool)) (phat : X × Bool → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) P phat)
    (l u CF r : ℝ) (hl : 0 < l) (hu : 0 < u) (hlu : l ≤ u) (hr : 0 < r)
    (hpBox : ∀ᵐ o ∂μX.prod (Measure.count : Measure Bool),l ≤ phat o ∧ phat o ≤ u)
    (F₁ F₂ : ProbabilityMeasure X) (f₁ f₂ : X → ℝ)
    (hf₁ : RepresentsDensity μX F₁ f₁) (hf₂ : RepresentsDensity μX F₂ f₂)
    (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF)
    (hDistinct : Assumptions.DsDistributionsDistinct F₁ F₂)
    (hNondeg : Assumptions.DsSlicingNondegeneracy μX)
    (ξ cmin : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ) (hFloor : 0 < cmin) :
    let p := anchoredApplicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) P phat
    let laws := applicationLawClass (μX.prod (Measure.count : Measure Bool)) (fun _ => True) phat r (l/2) (2*u)
    let model := noShiftLocalModel laws
    let γ := fun R => binaryMean (p R)
    let α := fun R (_Q : ProbabilityMeasure X) x => (f₂ x-f₁ x)/(p R (x,false)+p R (x,true))
    let χ := fun R (_Q : ProbabilityMeasure X) => Definitions.DsTarget μX R F₁ F₂
    ConcreteLowerRate χ γ α model P (trainingMarginal P) ξ cmin ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false := by
  classical
  dsimp only
  let laws := applicationLawClass (μX.prod (Measure.count : Measure Bool)) (fun _ => True) phat r (l/2) (2*u)
  let pF := anchoredApplicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) P phat
  let pL : ProbabilityMeasure ((X × PUnit.{1}) × Bool) → (X × PUnit.{1}) × Bool → ℝ := absentPresentation μX (Measure.count : Measure Bool) (fun _ => True) P phat
  let qL := applicationDensity (μX.prod (Measure.count : Measure PUnit.{1})) (fun _ => True)
  let gF := fun R => binaryMean (pF R)
  let aF := fun R (_Q : ProbabilityMeasure X) x => (f₂ x-f₁ x)/(pF R (x,false)+pF R (x,true))
  let gL := fun R => Definitions.selectedGamma dsGammaSlice (pL R)
  let aL := fun R Q => Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) (pL R) (qL Q)
  let χF := fun R (_Q : ProbabilityMeasure X) => Definitions.DsTarget μX R F₁ F₂
  let χL := fun (R : ProbabilityMeasure ((X × PUnit.{1}) × Bool)) (_Q : ProbabilityMeasure (X × PUnit.{1})) => Definitions.DsTarget μX (dropAbsentLaw R) F₁ F₂
  let mF := noShiftLocalModel laws
  let mL : Set (ProbabilityMeasure ((X × PUnit.{1}) × Bool) × ProbabilityMeasure (X × PUnit.{1})) := absentModel laws trainingMarginal
  let hξPos : 0 < ξ ∧ ξ < 1 := ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩
  have hLiftRate : ConcreteLowerRate χL gL aL mL (liftAbsentLaw P) (liftAbsentTarget (trainingMarginal P)) ξ cmin hξPos false :=
    DsApplicationComponents.concrete_ds_lifted_lower_rate μX P phat hp l u CF r hl hu hlu hr hpBox F₁ F₂ f₁ f₂ hf₁ hf₂ hKnown hDistinct hNondeg ξ cmin hξ hFloor
  obtain ⟨C,hC,hRate⟩ := hLiftRate
  refine ⟨C,hC,?_⟩
  intro εγ εα hRegime
  obtain ⟨N,hLarge⟩ := hRate εγ εα hRegime
  refine ⟨N,?_⟩
  intro n hn hN
  let fClass := fittedUncertaintyClass mF gF aF (gF P) (aF P (trainingMarginal P)) (εγ n) (εα n)
  let lClass := fittedUncertaintyClass mL gL aL (gL (liftAbsentLaw P))
    (aL (liftAbsentLaw P) (liftAbsentTarget (trainingMarginal P))) (εγ n) (εα n)
  let Φ : (ProbabilityMeasure (X × Bool) × ProbabilityMeasure X) →
      (ProbabilityMeasure ((X × PUnit.{1}) × Bool) × ProbabilityMeasure (X × PUnit.{1})) := fun RS => (liftAbsentLaw RS.1,liftAbsentTarget RS.2)
  let drop := AttRateTransportComponents.sampleMap (fun o : (X × PUnit.{1}) × Bool => (o.1.1,o.2)) Prod.fst n
  have hDrop : Measurable drop := AttRateTransportComponents.sample_map_measurable _ _
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd) measurable_fst n
  have hCover : ∀ PQ ∈ lClass,∃ RS ∈ fClass,Φ RS=PQ := fitted_class_lift_cover μX P phat hp.1 f₁ f₂ hf₁.1 hf₂.1 laws (εγ n) (εα n)
  have hExperiment : ∀ RS ∈ fClass,(jointSampleLaw (Φ RS).1 (Φ RS).2 n).map drop=jointSampleLaw RS.1 RS.2 n := by
    intro RS _hRS
    exact AttRateTransportComponents.singleton_joint_sample_drop RS.1 RS.2 n
  have hTarget : ∀ RS ∈ fClass,χL (Φ RS).1 (Φ RS).2=χF RS.1 RS.2 := by
    intro RS _hRS
    exact target_lift μX F₁ F₂ RS.1
  have hRisk : Definitions.CsMinimaxRisk χL n hN ξ hξPos lClass ≤ Definitions.CsMinimaxRisk χF n hN ξ hξPos fClass :=
    AttRateTransportComponents.cs_minimax_le_of_experiment_map χF χL n hN ξ hξPos fClass lClass Φ drop hDrop hCover hExperiment hTarget
  have hB := hLarge n hn hN
  simp only [csRiskAt,dif_pos hN] at hB ⊢
  exact hB.trans hRisk

end Papers.GeneralFunctional.DsRateTransportComponents
