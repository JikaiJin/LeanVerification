module
public import Papers.GeneralFunctional.DsRawDirectionComponents
public import Papers.GeneralFunctional.DsTargetHessianComponents
public import Papers.GeneralFunctional.DsLiftedFeasibilityComponents
@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Papers.GeneralFunctional.DsMainDirectionComponents

universe v

/-- [The original signed DS mixed integrand is symmetric in both raw directions,including zero raw marginal values](goal). -/
lemma mixed_integrand_symmetric {X : Type*} (f₁ f₂ : X → ℝ)
    (p : (X × PUnit.{v+1}) × Bool → ℝ) (q : X × PUnit.{v+1} → ℝ)
    (d e : RawDirection (X × PUnit.{v+1}) Bool) (x : X) :
    DsTargetHessianComponents.dsTargetMixedIntegrand f₁ f₂ p q d e x=
      DsTargetHessianComponents.dsTargetMixedIntegrand f₁ f₂ p q e d x := by
  unfold DsTargetHessianComponents.dsTargetMixedIntegrand
  ring

/-- Assume [nonvanishing `p ((x, PUnit.unit), false) + p ((x, PUnit.unit), true) ≠ 0`](hyp:hm). Then [At every genuine nonzero raw marginal,the proportional/mean signed mixed integrand equals minus the squared sign times squared known-density difference](goal).

In notation: `DsTargetHessianComponents.dsTargetMixedIntegrand f₁ f₂ p q (DsRawDirectionComponents.proportionalDirection p fun z => φ z.1) (DsRawDirectionComponents.meanDirection p fun z => φ z.1 * (f₂ z.1 - f₁ z.1)) x = -φ x ^ 2 * (f₂ x - f₁ x) ^ 2`. -/
lemma mixed_proportional_mean_formula {X : Type*} (f₁ f₂ φ : X → ℝ)
    (p : (X × PUnit.{v+1}) × Bool → ℝ) (q : X × PUnit.{v+1} → ℝ) (x : X)
    (hm : p ((x,PUnit.unit),false)+p ((x,PUnit.unit),true) ≠ 0) :
    DsTargetHessianComponents.dsTargetMixedIntegrand f₁ f₂ p q
      (DsRawDirectionComponents.proportionalDirection p (fun z => φ z.1))
      (DsRawDirectionComponents.meanDirection p (fun z => φ z.1*(f₂ z.1-f₁ z.1))) x=
      -(φ x)^2*(f₂ x-f₁ x)^2 := by
  dsimp only [DsTargetHessianComponents.dsTargetMixedIntegrand,DsRawDirectionComponents.proportionalDirection,DsRawDirectionComponents.meanDirection]
  simp only [Bool.false_eq_true,↓reduceIte]
  field_simp [hm]
  ring

/-- Assume [`p ((x,PUnit.unit),false)+p ((x,PUnit.unit),true)` differs from `0`](hyp:hm). Then [The reversed mean/proportional ordering has the same exact signed mixed integrand](goal). -/
lemma mixed_mean_proportional_formula {X : Type*} (f₁ f₂ φ : X → ℝ)
    (p : (X × PUnit.{v+1}) × Bool → ℝ) (q : X × PUnit.{v+1} → ℝ) (x : X)
    (hm : p ((x,PUnit.unit),false)+p ((x,PUnit.unit),true) ≠ 0) :
    DsTargetHessianComponents.dsTargetMixedIntegrand f₁ f₂ p q
      (DsRawDirectionComponents.meanDirection p (fun z => φ z.1*(f₂ z.1-f₁ z.1)))
      (DsRawDirectionComponents.proportionalDirection p (fun z => φ z.1)) x=
      -(φ x)^2*(f₂ x-f₁ x)^2 := by
  rw [mixed_integrand_symmetric]
  exact mixed_proportional_mean_formula f₁ f₂ φ p q x hm

/-- With [nonvanishing of `DsNuisanceRegularityComponents.binaryMarginalMap p (x, PUnit.unit)`](hyp:hm), [The original raw mean-direction target slice first derivative equals the prescribed mean displacement times the signed known-density difference](goal). -/
lemma mean_slice_first_formula {X : Type*} (f₁ f₂ : X → ℝ)
    (p : (X × PUnit.{v+1}) × Bool → ℝ) (q a : X × PUnit.{v+1} → ℝ) (x : X)
    (hm : DsNuisanceRegularityComponents.binaryMarginalMap p (x,PUnit.unit) ≠ 0) :
    sliceTargetFirst (DsTargetSliceComponents.dsTargetSlice f₁ f₂) p q (DsRawDirectionComponents.meanDirection p a) x=
      a (x,PUnit.unit)*(f₂ x-f₁ x) := by
  change deriv (fun t => binaryMean (Definitions.affineDensity p (DsRawDirectionComponents.meanDirection p a).1 t)
    (x,PUnit.unit)*(f₂ x-f₁ x)) 0=_
  have hCurve (t : ℝ) := DsRawDirectionComponents.binary_mean_mean_curve p a t (x,PUnit.unit) hm
  simp_rw [hCurve]
  have hD := ((hasDerivAt_const (0 : ℝ) (binaryMean p (x,PUnit.unit))).add
    ((hasDerivAt_id (0 : ℝ)).mul_const (a (x,PUnit.unit)))).mul_const (f₂ x-f₁ x)
  simpa only [Pi.add_apply,id_eq,zero_add,one_mul] using hD.deriv


/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod Measure.count) P phat`)](hyp:hp); [positivity of `l`](hyp:hl); [positivity of `u`](hyp:hu); [the almost-everywhere bounds `∀ᵐ (o : X × Bool) ∂μX.prod Measure.count, l ≤ phat o ∧ phat o ≤ u`](hyp:hpBox); [measurability (`Measurable f₁`)](hyp:hf₁); [measurability (`Measurable f₂`)](hyp:hf₂); [the known covariate-shift density bounds (`Assumptions.DsKnownDensitiesBounded f₁ f₂ CF`)](hyp:hKnown); [measurability (`Measurable φ`)](hyp:hφ); [the quantified bounds `∀ (x : X), |φ x| ≤ 1`](hyp:hφB); [the equality `∫ (x : X), φ x * (phat (x, false) + phat (x, true)) ∂μX = 0`](hyp:hCenter). Then [One common positive cap bounds the SAME three source raw profiles,which have actual finite reference gauges,zero signed masses and correct signed marginal companions](goal).

In notation: `have ν := μX.prod Measure.count; have μ := ν.prod Measure.count; have pHat := fun o => phat (o.1.1, o.2); have d := DsRawDirectionComponents.proportionalDirection pHat fun z => φ z.1; have e := DsRawDirectionComponents.meanDirection pHat fun z => φ z.1 * (f₂ z.1 - f₁ z.1); have dc := DsRawDirectionComponents.meanDirection pHat fun z => f₂ z.1 - f₁ z.1; ∃ B, 0 < B ∧ ∀ a ∈ {d, e, dc}, FiniteRawDirection μ ν (ReferenceDirectionNormComponents.referenceDensityGauge μ) (ReferenceDirectionNormComponents.referenceDensityGauge ν) a ∧ (∀ᵐ (o : (X × PUnit.{v + 1}) × Bool) ∂μ, |a.1 o| ≤ B) ∧ (∀ᵐ (z : X × PUnit.{v + 1}) ∂ν, |a.2 z| ≤ B) ∧ (μ.withDensityᵥ a.1).map Prod.fst = ν.withDensityᵥ a.2 ∧ RawCentered μX Measure.count Measure.count a`. -/
lemma concrete_raw_tuple_geometry {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × Bool)) (phat : X × Bool → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) P phat)
    (l u CF : ℝ) (hl : 0 < l) (hu : 0 < u)
    (hpBox : ∀ᵐ o ∂μX.prod (Measure.count : Measure Bool),l ≤ phat o ∧ phat o ≤ u)
    (f₁ f₂ φ : X → ℝ) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF) (hφ : Measurable φ) (hφB : ∀ x,|φ x| ≤ 1)
    (hCenter : (∫ x,φ x*(phat (x,false)+phat (x,true)) ∂μX)=0) :
    let ν := μX.prod (Measure.count : Measure PUnit.{v+1})
    let μ := ν.prod (Measure.count : Measure Bool)
    let pHat := fun o : (X × PUnit.{v+1}) × Bool => phat (o.1.1,o.2)
    let d := DsRawDirectionComponents.proportionalDirection pHat (fun z => φ z.1)
    let e := DsRawDirectionComponents.meanDirection pHat (fun z => φ z.1*(f₂ z.1-f₁ z.1))
    let dc := DsRawDirectionComponents.meanDirection pHat (fun z => f₂ z.1-f₁ z.1)
    ∃ B : ℝ,0 < B ∧ ∀ a ∈ ({d,e,dc} : Set (RawDirection (X × PUnit.{v+1}) Bool)),
      FiniteRawDirection μ ν (ReferenceDirectionNormComponents.referenceDensityGauge μ) (ReferenceDirectionNormComponents.referenceDensityGauge ν) a ∧
      (∀ᵐ o ∂μ,|a.1 o| ≤ B) ∧ (∀ᵐ z ∂ν,|a.2 z| ≤ B) ∧
      (μ.withDensityᵥ a.1).map Prod.fst=ν.withDensityᵥ a.2 ∧
      RawCentered μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) a := by
  dsimp only
  let ν := μX.prod (Measure.count : Measure PUnit.{v+1})
  let μ := ν.prod (Measure.count : Measure Bool)
  let pHat := fun o : (X × PUnit.{v+1}) × Bool => phat (o.1.1,o.2)
  let aφ : X × PUnit.{v+1} → ℝ := fun z => φ z.1
  let aΔ : X × PUnit.{v+1} → ℝ := fun z => f₂ z.1-f₁ z.1
  let aφΔ : X × PUnit.{v+1} → ℝ := fun z => φ z.1*(f₂ z.1-f₁ z.1)
  let B := 1+2*u+4*CF*u
  have hCF : 0 < CF := hKnown.1
  have hB : 0 < B := by dsimp only [B];positivity
  have hCapφ : 2*(1 : ℝ)*u ≤ B := by dsimp only [B];nlinarith [mul_nonneg hCF.le hu.le]
  have hCapΔ : 2*(2*CF)*u ≤ B := by dsimp only [B];nlinarith
  have hPM : Measurable pHat := (AttPresentationComponents.joint_density_lift μX (Measure.count : Measure Bool) P phat hp).1
  have hPAbs : ∀ᵐ o ∂μX.prod (Measure.count : Measure Bool),|phat o| ≤ u := hpBox.mono fun o ho => by
    rw [abs_of_nonneg (hl.le.trans ho.1)]
    exact ho.2
  have hPBound : ∀ᵐ o ∂μ,|pHat o| ≤ u := DsLiftedFeasibilityComponents.joint_ae_lift μX _ hPAbs
  have hφM : Measurable aφ := hφ.comp measurable_fst
  have hΔM : Measurable aΔ := (hf₂.sub hf₁).comp measurable_fst
  have hφΔM : Measurable aφΔ := hφM.mul hΔM
  have hΔB : ∀ z,|aΔ z| ≤ 2*CF := fun z => (abs_sub _ _).trans (by
    have h := hKnown.2 z.1
    linarith [h.1,h.2])
  have hφΔB : ∀ z,|aφΔ z| ≤ 2*CF := by
    intro z
    change |φ z.1*(f₂ z.1-f₁ z.1)| ≤ 2*CF
    rw [abs_mul]
    exact (mul_le_mul (hφB z.1) (hΔB z) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hFB := DsRawDirectionComponents.directions_finite_gauge ν pHat aφ hPM hφM u 1 hu.le zero_le_one hPBound (ae_of_all _ fun z => hφB z.1)
  have hFE := DsRawDirectionComponents.directions_finite_gauge ν pHat aφΔ hPM hφΔM u (2*CF) hu.le (by positivity) hPBound (ae_of_all _ hφΔB)
  have hFC := DsRawDirectionComponents.directions_finite_gauge ν pHat aΔ hPM hΔM u (2*CF) hu.le (by positivity) hPBound (ae_of_all _ hΔB)
  have hBB := DsRawDirectionComponents.directions_ae_bounded ν pHat aφ u 1 hu.le zero_le_one hPBound (ae_of_all _ fun z => hφB z.1)
  have hBE := DsRawDirectionComponents.directions_ae_bounded ν pHat aφΔ u (2*CF) hu.le (by positivity) hPBound (ae_of_all _ hφΔB)
  have hBC := DsRawDirectionComponents.directions_ae_bounded ν pHat aΔ u (2*CF) hu.le (by positivity) hPBound (ae_of_all _ hΔB)
  have hMapD := (DsRawDirectionComponents.directions_signed_marginal ν pHat aφ hFB.1.2.1 hFB.2.2.1).1
  have hMapE := (DsRawDirectionComponents.directions_signed_marginal ν pHat aφΔ hFE.1.2.1 hFE.2.2.1).2
  have hMapC := (DsRawDirectionComponents.directions_signed_marginal ν pHat aΔ hFC.1.2.1 hFC.2.2.1).2
  have hCenterCov : (∫ z,aφ z*(pHat (z,false)+pHat (z,true)) ∂ν)=0 := by
    change (∫ z,(DsRawDirectionComponents.proportionalDirection pHat aφ).2 z ∂ν)=0
    rw [integral_prod _ hFB.1.2.2.2.1]
    simpa [integral_count,DsRawDirectionComponents.proportionalDirection,pHat,aφ] using hCenter
  have hCenterD : RawCentered μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      (DsRawDirectionComponents.proportionalDirection pHat aφ) := by
    have h := DsRawDirectionComponents.directions_signed_totals ν pHat aφ hFB.1.2.1 hFB.2.2.1 hFB.1.2.2.2.1 hCenterCov
    exact ⟨h.1,h.2.1⟩
  have hMeanCenter (a : X × PUnit.{v+1} → ℝ) (hI : Integrable (DsRawDirectionComponents.meanDirection pHat a).1 μ) :
      RawCentered μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) (DsRawDirectionComponents.meanDirection pHat a) := by
    constructor
    · rw [withDensityᵥ_apply hI MeasurableSet.univ,Measure.restrict_univ,DsRawDirectionComponents.mean_total_integral ν pHat a hI]
    · change (ν.withDensityᵥ (0 : X × PUnit.{v+1} → ℝ)) Set.univ=0
      rw [withDensityᵥ_zero]
      rfl
  refine ⟨B,hB,?_⟩
  intro a ha
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl
  · exact ⟨hFB.1,hBB.1.mono (fun _ h => h.trans hCapφ),hBB.2.1.mono (fun _ h => h.trans hCapφ),hMapD,hCenterD⟩
  · exact ⟨hFE.2,hBE.2.2.1.mono (fun _ h => h.trans hCapΔ),hBE.2.2.2.mono (fun _ h => h.trans hCapΔ),hMapE,hMeanCenter aφΔ hFE.2.2.1⟩
  · exact ⟨hFC.2,hBC.2.2.1.mono (fun _ h => h.trans hCapΔ),hBC.2.2.2.mono (fun _ h => h.trans hCapΔ),hMapC,hMeanCenter aΔ hFC.2.2.1⟩

/-- Assume [the density representation `RepresentsDensity (μX.prod (Measure.count : Measure Bool)) P phat`](hyp:hp), and [the identity `Qhat=trainingMarginal (liftAbsentLaw P)`](hyp:hQhat), and [the density representation `RepresentsDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) Qhat qhat`](hyp:hq), and [positivity `0 < l`](hyp:hl), and [positivity `0 < u`](hyp:hu), and [positivity `0 < r`](hyp:hr), and [the almost-everywhere bounds `∀ᵐ o ∂μX.prod (Measure.count : Measure Bool),l ≤ phat o ∧ phat o ≤ u`](hyp:hpBox), and [measurability of `f₁`](hyp:hf₁), and [measurability of `f₂`](hyp:hf₂), and [one positive constant bounding the absolute values of both known functions everywhere (`Assumptions.DsKnownDensitiesBounded f₁ f₂ CF`)](hyp:hKnown), and [measurability of `φ`](hyp:hφ), and [the quantified bounds and implications `∀ x,|φ x| ≤ 1`](hyp:hφBound), and [the identity `(∫ x,φ x*(phat (x,false)+phat (x,true)) ∂μX)=0`](hyp:hCenter). Then [The explicitly constructed proportional and mean directions and the fixed comparison mean direction admit one common ct strictly positive and at most 1/2, finite feasible main paths, designated raw-nuisance invariance, two centered-modulation rectangles, modulation closure, a finite feasible fifth direction and regular rectangles for the pair in both orders and the fifth direction with itself](goal).

ONE SAME original DS five-direction tuple satisfies finite feasibility,pointwise invariance,all centered-modulation rectangles,complete modulation and genuine original regular rectangles. -/
lemma concrete_ds_feasible_tuple {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × Bool)) (phat : X × Bool → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) P phat)
    (Qhat : ProbabilityMeasure (X × PUnit.{v+1})) (qhat : X × PUnit.{v+1} → ℝ)
    (hQhat : Qhat=trainingMarginal (liftAbsentLaw P))
    (hq : RepresentsDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) Qhat qhat)
    (l u CF r : ℝ) (hl : 0 < l) (hu : 0 < u) (hr : 0 < r)
    (hpBox : ∀ᵐ o ∂μX.prod (Measure.count : Measure Bool),l ≤ phat o ∧ phat o ≤ u)
    (f₁ f₂ : X → ℝ) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF)
    (φ : X → ℝ) (hφ : Measurable φ) (hφBound : ∀ x,|φ x| ≤ 1)
    (hCenter : (∫ x,φ x*(phat (x,false)+phat (x,true)) ∂μX)=0) :
    let μ := (μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)
    let ν := μX.prod (Measure.count : Measure PUnit.{v+1})
    let pHat := fun o : (X × PUnit.{v+1}) × Bool => phat (o.1.1,o.2)
    let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure Bool))
      (fun _ => True) phat r (l/2) (2*u)) trainingMarginal
    let pSel := absentPresentation μX (Measure.count : Measure Bool) (fun _ => True) P phat
    let qSel := applicationDensity ν (fun _ => True)
    let nG := ReferenceDirectionNormComponents.referenceDensityGauge μ
    let nK := ReferenceDirectionNormComponents.referenceDensityGauge ν
    let d := DsRawDirectionComponents.proportionalDirection pHat (fun z => φ z.1)
    let e := DsRawDirectionComponents.meanDirection pHat (fun z => φ z.1*(f₂ z.1-f₁ z.1))
    let dc := DsRawDirectionComponents.meanDirection pHat (fun z => f₂ z.1-f₁ z.1)
    ∃ ct : ℝ,0 < ct ∧ ct ≤ 1/2 ∧
      Assumptions.MainDirectionsAt μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
        model (liftAbsentLaw P) Qhat pSel qSel nG nK d e e d ct ∧
      Assumptions.InvariantDirections pHat qhat dsGammaSlice (dsAlphaSlice f₁ f₂) d e ct ∧
      Assumptions.TwoStepFeasibility μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
        {h | ∀ o,l/2 ≤ h o ∧ h o ≤ 2*u} model (liftAbsentLaw P) Qhat pHat qhat d e e d ct ∧
      Assumptions.MainModulation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
        model (liftAbsentLaw P) Qhat d e e d dc ∧
      FiniteRawDirection μ ν nG nK dc ∧
      Definitions.JointPerturbation μ ν pSel qSel model (liftAbsentLaw P) Qhat (μ.withDensityᵥ dc.1) (ν.withDensityᵥ dc.2) ∧
      RegularRectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
        {h | ∀ o,l/2 ≤ h o ∧ h o ≤ 2*u} model pHat qhat r (liftAbsentLaw P) Qhat pHat qhat d e ∧
      RegularRectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
        {h | ∀ o,l/2 ≤ h o ∧ h o ≤ 2*u} model pHat qhat r (liftAbsentLaw P) Qhat pHat qhat e d ∧
      RegularRectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
        {h | ∀ o,l/2 ≤ h o ∧ h o ≤ 2*u} model pHat qhat r (liftAbsentLaw P) Qhat pHat qhat dc dc := by
  classical
  dsimp only
  let ν := μX.prod (Measure.count : Measure PUnit.{v+1})
  let μ := ν.prod (Measure.count : Measure Bool)
  let pHat := fun o : (X × PUnit.{v+1}) × Bool => phat (o.1.1,o.2)
  let model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})) :=
    absentModel (applicationLawClass (μX.prod (Measure.count : Measure Bool)) (fun _ => True) phat r (l/2) (2*u)) trainingMarginal
  let d := DsRawDirectionComponents.proportionalDirection pHat (fun z => φ z.1)
  let e := DsRawDirectionComponents.meanDirection pHat (fun z => φ z.1*(f₂ z.1-f₁ z.1))
  let dc := DsRawDirectionComponents.meanDirection pHat (fun z => f₂ z.1-f₁ z.1)
  obtain ⟨B,hB,hGeo⟩ := concrete_raw_tuple_geometry μX P phat hp l u CF hl hu hpBox f₁ f₂ φ hf₁ hf₂ hKnown hφ hφBound hCenter
  have hD := hGeo d (by simp only [Set.mem_insert_iff,Set.mem_singleton_iff];exact Or.inl rfl)
  have hE := hGeo e (by simp only [Set.mem_insert_iff,Set.mem_singleton_iff];exact Or.inr (Or.inl rfl))
  have hC := hGeo dc (by simp only [Set.mem_insert_iff,Set.mem_singleton_iff];exact Or.inr (Or.inr rfl))
  have hJD := DsLiftedFeasibilityComponents.bounded_lifted_joint_perturbation_and_modulation μX P phat hp Qhat qhat hQhat hq
    l u r B hl hr hB hpBox d hD.1.1 hD.1.2.2.1 hD.2.1 hD.2.2.1 hD.2.2.2.1 hD.2.2.2.2
  have hJE := DsLiftedFeasibilityComponents.bounded_lifted_joint_perturbation_and_modulation μX P phat hp Qhat qhat hQhat hq
    l u r B hl hr hB hpBox e hE.1.1 hE.1.2.2.1 hE.2.1 hE.2.2.1 hE.2.2.2.1 hE.2.2.2.2
  have hJC := DsLiftedFeasibilityComponents.bounded_lifted_joint_perturbation_and_modulation μX P phat hp Qhat qhat hQhat hq
    l u r B hl hr hB hpBox dc hC.1.1 hC.1.2.2.1 hC.2.1 hC.2.2.1 hC.2.2.2.1 hC.2.2.2.2
  obtain ⟨ct,hct,hHalf,hData⟩ := DsLiftedFeasibilityComponents.bounded_lifted_no_shift_rectangle μX P phat hp Qhat qhat hQhat hq
    l u r r B hl hr hr hB hpBox d e hD.1.1 hE.1.1 hD.1.2.2.1 hE.1.2.2.1
    hD.2.1 hE.2.1 hD.2.2.1 hE.2.2.1 hD.2.2.2.1 hE.2.2.2.1
  have hOneBound : ∀ x : X,|(1 : ℝ)| ≤ 1 := fun _ => by norm_num
  have hMain : Assumptions.MainDirectionsAt μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      model (liftAbsentLaw P) Qhat (absentPresentation μX (Measure.count : Measure Bool) (fun _ => True) P phat)
      (applicationDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) (fun _ => True))
      (ReferenceDirectionNormComponents.referenceDensityGauge ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)))
      (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod (Measure.count : Measure PUnit.{v+1}))) d e e d ct := by
    refine ⟨hct,?_⟩
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨hD.1,hJD.1⟩
    · exact ⟨hE.1,hJE.1⟩
    · exact ⟨hE.1,hJE.1⟩
    · exact ⟨hD.1,hJD.1⟩
  have hInv : Assumptions.InvariantDirections pHat qhat dsGammaSlice (dsAlphaSlice f₁ f₂) d e ct := by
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
    exact ⟨fun z => congrFun (DsRawDirectionComponents.ds_gamma_proportional_invariant pHat qhat (fun z => φ z.1) t (fun z => hScale z.1)) z,
      fun z => congrFun (DsRawDirectionComponents.ds_alpha_mean_invariant f₁ f₂ pHat qhat (fun z => φ z.1*(f₂ z.1-f₁ z.1)) t) z⟩
  have hTwo : Assumptions.TwoStepFeasibility μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l/2 ≤ h o ∧ h o ≤ 2*u} model (liftAbsentLaw P) Qhat pHat qhat d e e d ct := by
    intro ψ hψ hBound
    constructor
    · intro hD hE
      exact (hData ψ hψ hBound hD hE).1
    · intro hE hD
      exact Case1FeasibilityComponents.presented_rectangle_swap μX (Measure.count : Measure PUnit.{v+1})
        (Measure.count : Measure Bool) _ model (liftAbsentLaw P) Qhat pHat qhat
        (modulateRaw ψ d) (modulateRaw ψ e) ct (hData ψ hψ hBound hD hE).1
  have hMods : Assumptions.MainModulation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      model (liftAbsentLaw P) Qhat d e e d dc := by
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact hJD.2
    · exact hJE.2
    · exact hJE.2
    · exact hJD.2
    · exact hJC.2
  have hOneCenterD : RawCentered μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) (modulateRaw (fun _ => 1) d) := by
    rw [Case1GapComponents.modulateRaw_one];exact hD.2.2.2.2
  have hOneCenterE : RawCentered μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) (modulateRaw (fun _ => 1) e) := by
    rw [Case1GapComponents.modulateRaw_one];exact hE.2.2.2.2
  have hOne := hData (fun _ => 1) measurable_const hOneBound hOneCenterD hOneCenterE
  simp only [Case1GapComponents.modulateRaw_one] at hOne
  have hReg : RegularRectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l/2 ≤ h o ∧ h o ≤ 2*u} model pHat qhat r (liftAbsentLaw P) Qhat pHat qhat d e := ⟨ct,ct,hct,hct,hOne.1,hOne.2⟩
  have hRegRev : RegularRectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l/2 ≤ h o ∧ h o ≤ 2*u} model pHat qhat r (liftAbsentLaw P) Qhat pHat qhat e d := by
    refine ⟨ct,ct,hct,hct,Case1FeasibilityComponents.presented_rectangle_swap μX
      (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) _ model
      (liftAbsentLaw P) Qhat pHat qhat d e ct hOne.1,?_⟩
    intro s t hs ht
    have hSP : Definitions.twoParameterDensity pHat e.1 d.1 s t=Definitions.twoParameterDensity pHat d.1 e.1 t s := by
      funext o;dsimp only [Definitions.twoParameterDensity];ring
    have hSQ : Definitions.twoParameterDensity qhat e.2 d.2 s t=Definitions.twoParameterDensity qhat d.2 e.2 t s := by
      funext z;dsimp only [Definitions.twoParameterDensity];ring
    rw [hSP,hSQ]
    exact hOne.2 t s ht hs
  obtain ⟨ctc,hctc,_hHalfc,hDataC⟩ := DsLiftedFeasibilityComponents.bounded_lifted_no_shift_rectangle μX P phat hp Qhat qhat hQhat hq
    l u r r B hl hr hr hB hpBox dc dc hC.1.1 hC.1.1 hC.1.2.2.1 hC.1.2.2.1
    hC.2.1 hC.2.1 hC.2.2.1 hC.2.2.1 hC.2.2.2.1 hC.2.2.2.1
  have hOneCenterC : RawCentered μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) (modulateRaw (fun _ => 1) dc) := by
    rw [Case1GapComponents.modulateRaw_one];exact hC.2.2.2.2
  have hOneC := hDataC (fun _ => 1) measurable_const hOneBound hOneCenterC hOneCenterC
  simp only [Case1GapComponents.modulateRaw_one] at hOneC
  have hRegC : RegularRectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l/2 ≤ h o ∧ h o ≤ 2*u} model pHat qhat r (liftAbsentLaw P) Qhat pHat qhat dc dc :=
    ⟨ctc,ctc,hctc,hctc,hOneC.1,hOneC.2⟩
  exact ⟨ct,hct,hHalf,hMain,hInv,hTwo,hMods,hC.1,hJC.1,hReg,hRegRev,hRegC⟩



/-- Assume [the quantified identities and implications `∀ PQ ∈ model,χ PQ.1 PQ.2=ψ PQ.1 PQ.2`](hyp:hEq), and [a positive presented rectangle whose raw densities stay within the anchor neighborhood (`RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q d e`)](hyp:hRect). Then [Targets agreeing on the actual model have equal original statistical first derivatives on an admitted direction rectangle](goal).

The conclusion in notation is `targetFirstRaw μ₁ μ₂ μW P Q χ e = targetFirstRaw μ₁ μ₂ μW P Q ψ e`. -/
lemma target_first_congr_on_rectangle {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ) (r : ℝ)
    (χ ψ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (hEq : ∀ PQ ∈ model,χ PQ.1 PQ.2=ψ PQ.1 PQ.2)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ) (d e : RawDirection (Z₁ × Z₂) W)
    (hRect : RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q d e) :
    targetFirstRaw μ₁ μ₂ μW P Q χ e=targetFirstRaw μ₁ μ₂ μW P Q ψ e := by
  obtain ⟨a,b,ha,hb,hPresented,_hNeighborhood⟩ := hRect
  have heq : (fun t => χ (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) t)
      (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ e.2) t)) =ᶠ[𝓝 0]
      (fun t => ψ (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) t)
        (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ e.2) t)) := by
    filter_upwards [Ioo_mem_nhds (show -b < (0 : ℝ) by linarith) hb] with t ht
    have hAd := Case1GapComponents.rectangle_actual_admissible μ₁ μ₂ μW M model P Q p q d e a b 0 t hPresented
      (by simpa using ha.le) (abs_lt.mpr ht).le
    simpa only [signedTwoParameterLaw,Case1GapComponents.signedPathLaw_time_zero] using hEq _ hAd.1
  exact heq.deriv_eq

/-- Assume [positivity `0 < l`](hyp:hl), and [measurability of `f₁`](hyp:hf₁), and [measurability of `f₂`](hyp:hf₂), and [one positive constant bounding the absolute values of both known functions everywhere (`Assumptions.DsKnownDensitiesBounded f₁ f₂ CF`)](hyp:hKnown), and [integrability of the actual raw target slice and equality of the target with its first-coordinate integral for every admissible presentation (`Assumptions.TargetSliceIntegral μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model (DsRieszComponents.globalShiftMap μX f₁ f₂) γ (DsTargetSliceComponents.dsTargetSlice f₁ f₂)`)](hyp:hRep), and [the quantified identities and implications `∀ PQ ∈ model,χ PQ.1 PQ.2=Definitions.CsTargetFunctional (DsRieszComponents.globalShiftMap μX f₁ f₂) γ PQ.1 PQ.2`](hyp:hActual), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod (Measure.count : Measure PUnit.{v+1})) normK`)](hyp:hK), and [admissibility and both essential density distances lying within the anchor cap (`RegularBase μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r P Q p q`)](hyp:hBase), and [the quantified identities and implications `∀ x,(φ x)^2=1`](hyp:hSq). Then [If the displayed proportional, mean-difference, and parametric directions are locally admitted and the rectangles (d,e), (e,d), and (dc,dc) are regular, both ordered actual target mixed derivatives equal minus the integral of (f₂−f₁)², and the actual first target derivative in direction dc equals the positive integral of (f₂−f₁)²](goal).

The conclusion in notation is `have d := DsRawDirectionComponents.proportionalDirection p fun z => φ z.1; have e := DsRawDirectionComponents.meanDirection p fun z => φ z.1 * (f₂ z.1 - f₁ z.1); have dc := DsRawDirectionComponents.meanDirection p fun z => f₂ z.1 - f₁ z.1; LocalDirection μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool), l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r P Q p q d → LocalDirection μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool), l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r P Q p q e → LocalDirection μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool), l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r P Q p q dc → RegularRectangle μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool), l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r P Q p q d e → RegularRectangle μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool), l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r P Q p q e d → RegularRectangle μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool), l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r P Q p q dc dc → targetSecondRaw μX Measure.count Measure.count P Q χ d e = -∫ (x : X), (f₂ x - f₁ x) ^ 2 ∂μX ∧ targetSecondRaw μX Measure.count Measure.count P Q χ e d = -∫ (x : X), (f₂ x - f₁ x) ^ 2 ∂μX ∧ targetFirstRaw μX Measure.count Measure.count P Q χ dc = ∫ (x : X), (f₂ x - f₁ x) ^ 2 ∂μX`. -/
lemma ds_statistical_derivative_witnesses {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u CF : ℝ) (hl : 0 < l)
    (f₁ f₂ : X → ℝ) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF)
    (model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})))
    (γ : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) → X × PUnit.{v+1} → ℝ)
    (hRep : Assumptions.TargetSliceIntegral μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o, l ≤ h o ∧ h o ≤ u} model (DsRieszComponents.globalShiftMap μX f₁ f₂) γ (DsTargetSliceComponents.dsTargetSlice f₁ f₂))
    (χ : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) → ProbabilityMeasure (X × PUnit.{v+1}) → ℝ)
    (hActual : ∀ PQ ∈ model,χ PQ.1 PQ.2=Definitions.CsTargetFunctional (DsRieszComponents.globalShiftMap μX f₁ f₂) γ PQ.1 PQ.2)
    (phatRaw : (X × PUnit.{v+1}) × Bool → ℝ) (qhatRaw : X × PUnit.{v+1} → ℝ)
    (normG : SignedMeasure ((X × PUnit.{v+1}) × Bool) → ℝ≥0∞)
    (normK : SignedMeasure (X × PUnit.{v+1}) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit.{v+1})) normK) (r : ℝ)
    (P : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool)) (Q : ProbabilityMeasure (X × PUnit.{v+1}))
    (p : (X × PUnit.{v+1}) × Bool → ℝ) (q : X × PUnit.{v+1} → ℝ)
    (hBase : RegularBase μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r P Q p q)
    (φ : X → ℝ) (hSq : ∀ x,(φ x)^2=1) :
    let d := DsRawDirectionComponents.proportionalDirection p (fun z => φ z.1)
    let e := DsRawDirectionComponents.meanDirection p (fun z => φ z.1*(f₂ z.1-f₁ z.1))
    let dc := DsRawDirectionComponents.meanDirection p (fun z => f₂ z.1-f₁ z.1)
    LocalDirection μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r P Q p q d →
    LocalDirection μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r P Q p q e →
    LocalDirection μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r P Q p q dc →
    RegularRectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r P Q p q d e →
    RegularRectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r P Q p q e d →
    RegularRectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r P Q p q dc dc →
    targetSecondRaw μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) P Q
      χ d e = -(∫ x,(f₂ x-f₁ x)^2 ∂μX) ∧
    targetSecondRaw μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) P Q
      χ e d = -(∫ x,(f₂ x-f₁ x)^2 ∂μX) ∧
    targetFirstRaw μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) P Q
      χ dc = ∫ x,(f₂ x-f₁ x)^2 ∂μX := by
  dsimp only
  intro hd he hc hDE hED hCC
  let d := DsRawDirectionComponents.proportionalDirection p (fun z => φ z.1)
  let e := DsRawDirectionComponents.meanDirection p (fun z => φ z.1*(f₂ z.1-f₁ z.1))
  let dc := DsRawDirectionComponents.meanDirection p (fun z => f₂ z.1-f₁ z.1)
  have hCells := DsNuisanceRegularityComponents.admitted_binary_cells μX l u model P Q p q hBase.1
  have hMass : ∀ᵐ x ∂μX,p ((x,PUnit.unit),false)+p ((x,PUnit.unit),true) ≠ 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod hCells] with x hx
    have h := Measure.ae_count_iff.mp hx PUnit.unit
    have h0 := (h false).1
    have h1 := (h true).1
    linarith
  have hInt : DsTargetHessianComponents.dsTargetMixedIntegrand f₁ f₂ p q d e =ᵐ[μX] (fun x => -(f₂ x-f₁ x)^2) := by
    filter_upwards [hMass] with x hx
    simpa only [hSq x,neg_one_mul] using mixed_proportional_mean_formula f₁ f₂ φ p q x hx
  have hIntRev : DsTargetHessianComponents.dsTargetMixedIntegrand f₁ f₂ p q e d =ᵐ[μX] (fun x => -(f₂ x-f₁ x)^2) := by
    filter_upwards [hMass] with x hx
    simpa only [hSq x,neg_one_mul] using mixed_mean_proportional_formula f₁ f₂ φ p q x hx
  have hDEActual := (DsTargetHessianComponents.target_second_integral μX l u CF hl f₁ f₂ hf₁ hf₂ hKnown model γ hRep χ hActual
    phatRaw qhatRaw normG normK hG hK r P Q p q hBase d e hd he hDE).2
  have hEDActual := (DsTargetHessianComponents.target_second_integral μX l u CF hl f₁ f₂ hf₁ hf₂ hKnown model γ hRep χ hActual
    phatRaw qhatRaw normG normK hG hK r P Q p q hBase e d he hd hED).2
  have hDEValue := hDEActual.trans (integral_congr_ae hInt)
  have hEDValue := hEDActual.trans (integral_congr_ae hIntRev)
  rw [integral_neg] at hDEValue hEDValue
  have hDom := DsTargetRegularityComponents.slice_differentiation_under_integral μX l u CF hl f₁ f₂ hf₁ hf₂ hKnown model
    phatRaw qhatRaw normG normK hG hK r
  have hFirst := Case1GapComponents.target_first_as_slice_integral μX (Measure.count : Measure PUnit.{v+1})
    (Measure.count : Measure Bool) {h | ∀ o,l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r
    (DsRieszComponents.globalShiftMap μX f₁ f₂) γ (DsTargetSliceComponents.dsTargetSlice f₁ f₂) hRep hDom P Q p q dc dc hBase hc hc hCC
  have hFirstCong := target_first_congr_on_rectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
    {h | ∀ o,l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r χ (Definitions.CsTargetFunctional (DsRieszComponents.globalShiftMap μX f₁ f₂) γ)
    hActual P Q p q dc dc hCC
  have hFirstInt : (fun x => sliceTargetFirst (DsTargetSliceComponents.dsTargetSlice f₁ f₂) p q dc x)=ᵐ[μX] (fun x => (f₂ x-f₁ x)^2) := by
    filter_upwards [hMass] with x hx
    simpa only [pow_two] using mean_slice_first_formula f₁ f₂ p q (fun z => f₂ z.1-f₁ z.1) x hx
  exact ⟨hDEValue,hEDValue,hFirstCong.trans (hFirst.trans (integral_congr_ae hFirstInt))⟩


/-- Assume [`phat` represents the density of `P` relative to `(μX.prod (Measure.count : Measure Bool))`](hyp:hp); [`l` is positive](hyp:hl); [`u` is positive](hyp:hu); [`r` is positive](hyp:hr); [for almost every `o ∂μX.prod (Measure.count : Measure Bool)`, `l` is at most `phat o` and `phat o` is at most `u`](hyp:hpBox); [`f₁` represents the density of `F₁` relative to `μX`](hyp:hf₁); [`f₂` represents the density of `F₂` relative to `μX`](hyp:hf₂); [`f₁ f₂` have absolute values bounded by the positive constant `CF`](hyp:hKnown); [`F₁` and `F₂` are distinct probability laws](hyp:hDistinct); [`μX` admits the specified ten-dimensional nondegenerate slicing object](hyp:hNondeg). Then [Original DS source laws,bounds,actual known-law distinctness and nondegeneracy imply the COMPLETE original MainDirectionsWith true false predicate on the FULL original lifted model](goal). -/
lemma concrete_ds_main_directions {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × Bool)) (phat : X × Bool → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) P phat)
    (l u CF r : ℝ) (hl : 0 < l) (hu : 0 < u) (hr : 0 < r)
    (hpBox : ∀ᵐ o ∂μX.prod (Measure.count : Measure Bool),l ≤ phat o ∧ phat o ≤ u)
    (F₁ F₂ : ProbabilityMeasure X) (f₁ f₂ : X → ℝ)
    (hf₁ : RepresentsDensity μX F₁ f₁) (hf₂ : RepresentsDensity μX F₂ f₂)
    (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF)
    (hDistinct : Assumptions.DsDistributionsDistinct F₁ F₂)
    (hNondeg : Assumptions.DsSlicingNondegeneracy μX) :
    let μ := (μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)
    let ν := μX.prod (Measure.count : Measure PUnit.{v+1})
    let Phat : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) := liftAbsentLaw P
    let Qhat : ProbabilityMeasure (X × PUnit.{v+1}) := liftAbsentTarget (trainingMarginal P)
    let pSel : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) → (X × PUnit.{v+1}) × Bool → ℝ :=
      absentPresentation μX (Measure.count : Measure Bool) (fun _ => True) P phat
    let qSel : ProbabilityMeasure (X × PUnit.{v+1}) → X × PUnit.{v+1} → ℝ := applicationDensity ν (fun _ => True)
    let pHat := fun o : (X × PUnit.{v+1}) × Bool => phat (o.1.1,o.2)
    let model := (absentModel (applicationLawClass (μX.prod (Measure.count : Measure Bool))
      (fun _ => True) phat r (l/2) (2*u)) trainingMarginal : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})))
    let χ := fun R (_S : ProbabilityMeasure (X × PUnit.{v+1})) => Definitions.DsTarget μX (dropAbsentLaw R) F₁ F₂
    Assumptions.MainDirectionsWith μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l/2 ≤ h o ∧ h o ≤ 2*u} model Phat Qhat pSel qSel pHat (qSel Qhat)
      (ReferenceDirectionNormComponents.referenceDensityGauge μ) (ReferenceDirectionNormComponents.referenceDensityGauge ν)
      χ dsGammaSlice (dsAlphaSlice f₁ f₂) true false := by
  classical
  dsimp only
  let ν := μX.prod (Measure.count : Measure PUnit.{v+1})
  let μ := ν.prod (Measure.count : Measure Bool)
  let Phat : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) := liftAbsentLaw P
  let Qhat : ProbabilityMeasure (X × PUnit.{v+1}) := liftAbsentTarget (trainingMarginal P)
  let pSel : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) → (X × PUnit.{v+1}) × Bool → ℝ :=
    absentPresentation μX (Measure.count : Measure Bool) (fun _ => True) P phat
  let qSel : ProbabilityMeasure (X × PUnit.{v+1}) → X × PUnit.{v+1} → ℝ := applicationDensity ν (fun _ => True)
  let pHat := fun o : (X × PUnit.{v+1}) × Bool => phat (o.1.1,o.2)
  let model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})) :=
    absentModel (applicationLawClass (μX.prod (Measure.count : Measure Bool)) (fun _ => True) phat r (l/2) (2*u)) trainingMarginal
  let γ := fun R => Definitions.selectedGamma dsGammaSlice (pSel R)
  let χ := fun R (_S : ProbabilityMeasure (X × PUnit.{v+1})) => Definitions.DsTarget μX (dropAbsentLaw R) F₁ F₂
  let nG := ReferenceDirectionNormComponents.referenceDensityGauge μ
  let nK := ReferenceDirectionNormComponents.referenceDensityGauge ν
  have hQhat : Qhat=trainingMarginal Phat := (AttLawComponents.marginal_lift P).symm
  have hBaseRep : RepresentsDensity μ Phat pHat := AttPresentationComponents.joint_density_lift μX (Measure.count : Measure Bool) P phat hp
  have hMarg := GeneralUpperBiasComponents.marginal_represents ν (Measure.count : Measure Bool) Phat pHat hBaseRep
  rw [← hQhat] at hMarg
  have hq : RepresentsDensity ν Qhat (qSel Qhat) := ApplicationDensityComponents.application_density_represents ν (fun _ => True) Qhat _ hMarg
  obtain ⟨φ,hφ,hAbs,hSq,hCenter⟩ := DsRawDirectionComponents.original_anchor_balanced_sign μX P phat hp hNondeg
  have hBound : ∀ x,|φ x| ≤ 1 := fun x => (hAbs x).le
  let d := DsRawDirectionComponents.proportionalDirection pHat (fun z => φ z.1)
  let e := DsRawDirectionComponents.meanDirection pHat (fun z => φ z.1*(f₂ z.1-f₁ z.1))
  let dc := DsRawDirectionComponents.meanDirection pHat (fun z => f₂ z.1-f₁ z.1)
  obtain ⟨ct,_hct,_hHalf,hAt,hInv,hTwo,hMods,hFC,hJC,hRect,hRectRev,hRectC⟩ :=
    concrete_ds_feasible_tuple μX P phat hp Qhat (qSel Qhat) hQhat hq l u CF r hl hu hr hpBox f₁ f₂ hf₁.1 hf₂.1 hKnown φ hφ hBound hCenter
  have hFD := (hAt.2 d (by simp only [Set.mem_insert_iff,Set.mem_singleton_iff];exact Or.inl rfl)).1
  have hFE := (hAt.2 e (by simp only [Set.mem_insert_iff,Set.mem_singleton_iff];exact Or.inr (Or.inl rfl))).1
  have hLoc := Case1GapComponents.regular_rectangle_local_directions μX (Measure.count : Measure PUnit.{v+1})
    (Measure.count : Measure Bool) {h | ∀ o,l/2 ≤ h o ∧ h o ≤ 2*u} model Phat Qhat pHat pHat (qSel Qhat) (qSel Qhat) nG nK d e r hFD hFE hRect
  have hLocC := (Case1GapComponents.regular_rectangle_local_directions μX (Measure.count : Measure PUnit.{v+1})
    (Measure.count : Measure Bool) {h | ∀ o,l/2 ≤ h o ∧ h o ≤ 2*u} model Phat Qhat pHat pHat (qSel Qhat) (qSel Qhat) nG nK dc dc r hFC hFC hRectC).1
  obtain ⟨a,ha,hSeg⟩ := hLoc.1.2
  have hBase := Case1FeasibilityComponents.regular_base_of_segment μX (Measure.count : Measure PUnit.{v+1})
    (Measure.count : Measure Bool) {h | ∀ o,l/2 ≤ h o ∧ h o ≤ 2*u} model Phat Qhat pHat pHat (qSel Qhat) (qSel Qhat) d r a ha.le hSeg
  have hData : Assumptions.TargetSliceIntegral μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l/2 ≤ h o ∧ h o ≤ 2*u} model (DsRieszComponents.globalShiftMap μX f₁ f₂) γ (DsTargetSliceComponents.dsTargetSlice f₁ f₂) ∧
      ∀ RS ∈ model,χ RS.1 RS.2=Definitions.CsTargetFunctional (DsRieszComponents.globalShiftMap μX f₁ f₂) γ RS.1 RS.2 :=
    DsTargetSliceComponents.concrete_ds_target_slice_and_agreement μX P phat hp r (l/2) (2*u) CF (half_pos hl) F₁ F₂ f₁ f₂ hf₁ hf₂ hKnown
  have hG := ReferenceDirectionNormComponents.gauge_isDirectionNorm μ
  have hK := ReferenceDirectionNormComponents.gauge_isDirectionNorm ν
  obtain ⟨hMixed,hMixedRev,hFirst⟩ := ds_statistical_derivative_witnesses μX (l/2) (2*u) CF (half_pos hl) f₁ f₂ hf₁.1 hf₂.1 hKnown
    model γ hData.1 χ hData.2 pHat (qSel Qhat) nG nK hG hK r Phat Qhat pHat (qSel Qhat) hBase φ hSq
    hLoc.1 hLoc.2 hLocC hRect hRectRev hRectC
  have hPositive := DsLawComponents.known_difference_square_positive μX F₁ F₂ f₁ f₂ hf₁ hf₂ CF hKnown hDistinct
  refine ⟨d,e,e,d,dc,ct,hAt,hInv,hTwo,?_,⟨hFC,hJC,?_⟩,?_,?_⟩
  · exact ⟨by rw [hMixed];exact neg_ne_zero.mpr hPositive.ne',by rw [hMixedRev];exact neg_ne_zero.mpr hPositive.ne'⟩
  · rw [hFirst]
    exact hPositive.ne'
  · intro _
    exact hMods
  · intro hFalse
    cases hFalse

end Papers.GeneralFunctional.DsMainDirectionComponents
