module
public import Papers.GeneralFunctional.DsMainDirectionComponents
public import Papers.GeneralFunctional.DsUniformNuisanceComponents
public import Papers.GeneralFunctional.DsOwnerSliceComponents
public import Papers.GeneralFunctional.AteConcreteApplicationComponents
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
namespace Papers.GeneralFunctional.DsApplicationComponents

universe v

/-- [The original singleton-by-binary slice box is convex and all its raw sections are integrable](goal). -/
lemma slice_box_convex (l u : ℝ) :
    Assumptions.SliceClassConvex (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} := by
  constructor
  · intro f hf g hg a b ha hb hab o
    change l ≤ a*f o+b*g o ∧ a*f o+b*g o ≤ u
    have hL : a*l+b*l=l := by rw [← add_mul,hab,one_mul]
    have hU : a*u+b*u=u := by rw [← add_mul,hab,one_mul]
    exact ⟨by linarith [mul_le_mul_of_nonneg_left (hf o).1 ha,mul_le_mul_of_nonneg_left (hg o).1 hb],
      by linarith [mul_le_mul_of_nonneg_left (hf o).2 ha,mul_le_mul_of_nonneg_left (hg o).2 hb]⟩
  · intro f _hf
    exact Integrable.of_finite

/-- Assume [`phat` represents the density of `P` relative to `(μX.prod (Measure.count : Measure Bool))`](hyp:hp); [`l` is positive](hyp:hl); [`u` is positive](hyp:hu); [`r` is positive](hyp:hr); [for almost every `o ∂μX.prod (Measure.count : Measure Bool)`, `l` is at most `phat o` and `phat o` is at most `u`](hyp:hpBox); [`f₁` represents the density of `F₁` relative to `μX`](hyp:hf₁); [`f₂` represents the density of `F₂` relative to `μX`](hyp:hf₂); [`f₁ f₂` have absolute values bounded by the positive constant `CF`](hyp:hKnown); [`F₁` and `F₂` are distinct probability laws](hyp:hDistinct); [`μX` admits the specified ten-dimensional nondegenerate slicing object](hyp:hNondeg). Then [Original DS source assumptions imply the COMPLETE original full-model ApplicationFramework with actual target,global map,binary score and constants above ANY requested floor](goal). -/
lemma concrete_ds_application_framework {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × Bool)) (phat : X × Bool → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) P phat)
    (l u CF r : ℝ) (hl : 0 < l) (hu : 0 < u) (hr : 0 < r)
    (hpBox : ∀ᵐ o ∂μX.prod (Measure.count : Measure Bool),l ≤ phat o ∧ phat o ≤ u)
    (F₁ F₂ : ProbabilityMeasure X) (f₁ f₂ : X → ℝ)
    (hf₁ : RepresentsDensity μX F₁ f₁) (hf₂ : RepresentsDensity μX F₂ f₂)
    (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF)
    (hDistinct : Assumptions.DsDistributionsDistinct F₁ F₂)
    (hNondeg : Assumptions.DsSlicingNondegeneracy μX) (floor : ℝ) :
    let ν := μX.prod (Measure.count : Measure PUnit.{v+1})
    let Phat : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) := liftAbsentLaw P
    let Qhat : ProbabilityMeasure (X × PUnit.{v+1}) := liftAbsentTarget (trainingMarginal P)
    let p : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) → (X × PUnit.{v+1}) × Bool → ℝ := absentPresentation μX (Measure.count : Measure Bool) (fun _ => True) P phat
    let q : ProbabilityMeasure (X × PUnit.{v+1}) → X × PUnit.{v+1} → ℝ := applicationDensity ν (fun _ => True)
    let model := (absentModel (applicationLawClass (μX.prod (Measure.count : Measure Bool)) (fun _ => True) phat r (l/2) (2*u)) trainingMarginal :
      Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})))
    let χ := fun (R : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool)) (_S : ProbabilityMeasure (X × PUnit.{v+1})) => Definitions.DsTarget μX (dropAbsentLaw R) F₁ F₂
    ApplicationFramework μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l/2 ≤ h o ∧ h o ≤ 2*u} model Phat Qhat p q dsGammaSlice (dsAlphaSlice f₁ f₂)
      (DsRieszComponents.globalShiftMap μX f₁ f₂) binaryMeanScore χ false floor := by
  classical
  dsimp only
  let ν := μX.prod (Measure.count : Measure PUnit.{v+1})
  let μ := ν.prod (Measure.count : Measure Bool)
  let Phat : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) := liftAbsentLaw P
  let Qhat : ProbabilityMeasure (X × PUnit.{v+1}) := liftAbsentTarget (trainingMarginal P)
  let p : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) → (X × PUnit.{v+1}) × Bool → ℝ := absentPresentation μX (Measure.count : Measure Bool) (fun _ => True) P phat
  let q : ProbabilityMeasure (X × PUnit.{v+1}) → X × PUnit.{v+1} → ℝ := applicationDensity ν (fun _ => True)
  let model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})) :=
    absentModel (applicationLawClass (μX.prod (Measure.count : Measure Bool)) (fun _ => True) phat r (l/2) (2*u)) trainingMarginal
  let χ := fun (R : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool)) (_S : ProbabilityMeasure (X × PUnit.{v+1})) => Definitions.DsTarget μX (dropAbsentLaw R) F₁ F₂
  let nG := ReferenceDirectionNormComponents.referenceDensityGauge μ
  let nK := ReferenceDirectionNormComponents.referenceDensityGauge ν
  have hG := ReferenceDirectionNormComponents.gauge_isDirectionNorm μ
  have hK := ReferenceDirectionNormComponents.gauge_isDirectionNorm ν
  have hModG : ∀ (ψ : X → ℝ) (C : ℝ),Measurable ψ → (∀ x,|ψ x| ≤ C) →
      ∀ g : (X × PUnit.{v+1}) × Bool → ℝ,Integrable g μ →
        nG (μ.withDensityᵥ (fun o => ψ o.1.1*g o)) ≤ ENNReal.ofReal C*nG (μ.withDensityᵥ g) := by
    intro ψ C hψ hBound g hg
    exact ReferenceDirectionNormComponents.gauge_modulation μ (fun o => ψ o.1.1) g
      (hψ.comp (measurable_fst.comp measurable_fst)) hg C (fun o => hBound o.1.1)
  have hModK : ∀ (ψ : X → ℝ) (C : ℝ),Measurable ψ → (∀ x,|ψ x| ≤ C) →
      ∀ k : X × PUnit.{v+1} → ℝ,Integrable k ν →
        nK (ν.withDensityᵥ (fun z => ψ z.1*k z)) ≤ ENNReal.ofReal C*nK (ν.withDensityᵥ k) := by
    intro ψ C hψ hBound k hk
    exact ReferenceDirectionNormComponents.gauge_modulation ν (fun z => ψ z.1) k (hψ.comp measurable_fst) hk C (fun z => hBound z.1)
  have hLaw : P ∈ applicationLawClass (μX.prod (Measure.count : Measure Bool)) (fun _ => True) phat r (l/2) (2*u) := by
    refine ⟨phat,hp,True.intro,?_,?_⟩
    · change eLpNorm (fun o => phat o-phat o) ⊤ _ ≤ _
      simp only [sub_self]
      change eLpNorm (0 : X × Bool → ℝ) ⊤ _ ≤ _
      rw [eLpNorm_zero]
      exact bot_le
    · exact hpBox.mono fun o ho => ⟨by linarith [ho.1],by linarith [ho.2]⟩
  have hMem : (Phat,Qhat) ∈ model := ⟨P,hLaw,rfl,rfl⟩
  have hAnchor := DsRieszComponents.lifted_no_shift_candidate_admissible μX P phat hp r (l/2) (2*u) Phat Qhat hMem
  have hSelf : p Phat=(fun o => phat (o.1.1,o.2)) := AttUniformNuisanceComponents.absent_anchor_value μX (Measure.count : Measure Bool) (fun _ => True) P phat
  obtain ⟨hOwner,hSlice⟩ := DsOwnerSliceComponents.concrete_ds_owner_and_slice μX P phat hp r (l/2) (2*u) CF (half_pos hl) f₁ f₂ hf₁.1 hf₂.1 hKnown
  obtain ⟨hRep,hChiEq⟩ := DsTargetSliceComponents.concrete_ds_target_slice_and_agreement μX P phat hp r (l/2) (2*u) CF (half_pos hl) F₁ F₂ f₁ f₂ hf₁ hf₂ hKnown
  obtain ⟨hRiesz,hIntegrable,hMom⟩ := DsRieszComponents.concrete_ds_riesz_and_expectations μX P phat hp r (l/2) (2*u) CF (half_pos hl) F₁ F₂ f₁ f₂ hf₁ hf₂ hKnown
  obtain ⟨d₀,d₁,e₀,e₁,dc,ct,hMain,hInv,hTwo,hCurv,hParam,hMod,hPure⟩ :=
    DsMainDirectionComponents.concrete_ds_main_directions μX P phat hp l u CF r hl hu hr hpBox F₁ F₂ f₁ f₂ hf₁ hf₂ hKnown hDistinct hNondeg
  obtain ⟨L₁,L₂,hL₁,hL₂,hFloor,hUniform⟩ := DsUniformNuisanceComponents.concrete_ds_uniform_nuisance_regularity
    μX P phat hp r (l/2) (2*u) CF (half_pos hl) f₁ f₂ hf₁.1 hf₂.1 hKnown nG nK hG hK floor
  obtain ⟨hC2,hDeriv,hTaylor,hChanges⟩ := hUniform r ct
  obtain ⟨hDom,hTargetC2⟩ := DsTargetRegularityComponents.concrete_ds_slice_and_target_C2
    μX P phat hp r (l/2) (2*u) CF r (half_pos hl) F₁ F₂ f₁ f₂ hf₁ hf₂ hKnown nG nK hG hK
  obtain ⟨Lχ₂,Lχ₃,hLχ₂,hLχ₃,hHess⟩ := DsTargetHessianComponents.concrete_ds_target_hessian_bounds
    μX P phat hp r (l/2) (2*u) CF (half_pos hl) F₁ F₂ f₁ f₂ hf₁ hf₂ hKnown nG nK hG hK
  refine ⟨nG,nK,AteRieszComponents.referenceFunctionDomain ν,DsTargetSliceComponents.dsTargetSlice f₁ f₂,
    r,ct,L₁,L₂,Lχ₂,Lχ₃,d₀,d₁,e₀,e₁,dc,hG,hK,hModG,hModK,hAnchor,slice_box_convex (l/2) (2*u),
    hOwner,hSlice,hRiesz,hIntegrable,hRep,hChiEq,hDom,hFloor,⟨hr,hMain.1,hL₁,hL₂,hLχ₂,hLχ₃⟩,
    hC2,hDeriv,hTaylor,hChanges,hTargetC2,hHess r ct,hMain,?_,?_,hCurv,hParam,hMod rfl,hPure,hMom⟩
  · change Assumptions.InvariantDirections (p Phat) (q Qhat) dsGammaSlice (dsAlphaSlice f₁ f₂) d₀ e₀ ct
    rw [hSelf]
    exact hInv
  · change Assumptions.TwoStepFeasibility μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l/2 ≤ h o ∧ h o ≤ 2*u} model Phat Qhat (p Phat) (q Qhat) d₀ d₁ e₀ e₁ ct
    rw [hSelf]
    exact hTwo


/-- [The formal ordinary density-selector binary regression is measurable and reference-AE bounded between zero and one in both regular-choice and RN fallback branches](goal). -/
lemma application_mean_data {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (P : ProbabilityMeasure (X × Bool)) :
    Measurable (binaryMean (applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) P)) ∧
    ∀ᵐ x ∂μX,0 ≤ binaryMean (applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) P) x ∧
      binaryMean (applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) P) x ≤ 1 := by
  let p := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) P
  have hm : Measurable p := ApplicationDensityComponents.application_density_measurable _ (fun _ => True) P
  have hNN : ∀ᵐ o ∂μX.prod (Measure.count : Measure Bool),0 ≤ p o := by
    classical
    by_cases h : ∃ q : X × Bool → ℝ,RepresentsDensity (μX.prod (Measure.count : Measure Bool)) P q ∧ True
    · change ∀ᵐ o ∂μX.prod (Measure.count : Measure Bool),0 ≤ applicationDensity _ (fun _ => True) P o
      rw [applicationDensity,dif_pos h]
      exact (Classical.choose_spec h).1.2.1
    · change ∀ᵐ o ∂μX.prod (Measure.count : Measure Bool),0 ≤ applicationDensity _ (fun _ => True) P o
      rw [applicationDensity,dif_neg h]
      exact ae_of_all _ fun _ => ENNReal.toReal_nonneg
  refine ⟨DsLawComponents.binary_mean_measurable p hm,?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hNN] with x hx
  have h0 := Measure.ae_count_iff.mp hx false
  have h1 := Measure.ae_count_iff.mp hx true
  change 0 ≤ p (x,true)/(p (x,false)+p (x,true)) ∧ p (x,true)/(p (x,false)+p (x,true)) ≤ 1
  by_cases hM : p (x,false)+p (x,true)=0
  · rw [hM,div_zero]
    exact ⟨le_rfl,zero_le_one⟩
  · have hPos : 0 < p (x,false)+p (x,true) := lt_of_le_of_ne (add_nonneg h0 h1) (Ne.symm hM)
    exact ⟨div_nonneg h1 hPos.le,(div_le_one hPos).mpr (by linarith)⟩

/-- Assume [the density representation `RepresentsDensity μX F₁ f₁`](hyp:hf₁), and [the density representation `RepresentsDensity μX F₂ f₂`](hyp:hf₂). Then [After absolute integrability against BOTH actual known probability laws,the actual DsTarget equals the signed reference integral for EVERY probability law](goal).

The conclusion in notation is `Integrable (fun x => binaryMean (applicationDensity (μX.prod Measure.count) (fun x => True) P) x * (f₂ x - f₁ x)) μX ∧ Definitions.DsTarget μX P F₁ F₂ = ∫ (x : X), binaryMean (applicationDensity (μX.prod Measure.count) (fun x => True) P) x * (f₂ x - f₁ x) ∂μX`. -/
lemma actual_target_global_integral {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (P : ProbabilityMeasure (X × Bool))
    (F₁ F₂ : ProbabilityMeasure X) (f₁ f₂ : X → ℝ)
    (hf₁ : RepresentsDensity μX F₁ f₁) (hf₂ : RepresentsDensity μX F₂ f₂) :
    Integrable (fun x => binaryMean (applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) P) x*(f₂ x-f₁ x)) μX ∧
    Definitions.DsTarget μX P F₁ F₂=∫ x,binaryMean (applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) P) x*(f₂ x-f₁ x) ∂μX := by
  let γ := binaryMean (applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) P)
  obtain ⟨hm,hB⟩ := application_mean_data μX P
  have hAbs : ∀ᵐ x ∂μX,‖γ x‖ ≤ 1 := hB.mono fun x hx => by
    rw [Real.norm_eq_abs,abs_of_nonneg hx.1]
    exact hx.2
  have hI₁ := DensityPresentationComponents.represented_density_integrable μX F₁ f₁ hf₁
  have hI₂ := DensityPresentationComponents.represented_density_integrable μX F₂ f₂ hf₂
  have hP₁ := hI₁.bdd_mul hm.aestronglyMeasurable hAbs
  have hP₂ := hI₂.bdd_mul hm.aestronglyMeasurable hAbs
  have hRewrite : (fun x => γ x*f₂ x-γ x*f₁ x)=(fun x => γ x*(f₂ x-f₁ x)) := by funext x;ring
  refine ⟨hRewrite ▸ hP₂.sub hP₁,?_⟩
  unfold Definitions.DsTarget
  dsimp only
  rw [GeneralUpperBiasComponents.represented_integral μX F₂ f₂ γ hf₂,
    GeneralUpperBiasComponents.represented_integral μX F₁ f₁ γ hf₁,← integral_sub hP₂ hP₁,hRewrite]

/-- With [`phat` representing the density of `Phat` relative to `(μX.prod Measure.count)`](hyp:hp), [Anchored and ordinary selected binary regressions agree reference-AE at EVERY probability law,including the actual anchor and all raw null versions](goal). -/
lemma anchored_mean_global_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (Phat : ProbabilityMeasure (X × Bool)) (phat : X × Bool → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) Phat phat) (R : ProbabilityMeasure (X × Bool)) :
    binaryMean (anchoredApplicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) Phat phat R) =ᵐ[μX]
      binaryMean (applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) R) := by
  classical
  by_cases h : R=Phat
  · subst R
    simpa [anchoredApplicationDensity] using
      (DsLawComponents.binary_mean_congr_ae μX _ phat (ApplicationDensityComponents.application_density_ae _ (fun _ => True) Phat phat hp)).symm
  · simp only [anchoredApplicationDensity,if_neg h]
    exact Filter.EventuallyEq.rfl

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod Measure.count) Phat phat`)](hyp:hp); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity μX F₁ f₁`)](hyp:hf₁); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity μX F₂ f₂`)](hyp:hf₂). Then [The actual lifted DsTarget and original CsTargetFunctional of the GLOBAL map and original selected regression are equal as FUNCTIONS on ALL probability-law pairs](goal).

In notation: `(fun R _S => Definitions.DsTarget μX (dropAbsentLaw R) F₁ F₂) = Definitions.CsTargetFunctional (DsRieszComponents.globalShiftMap μX f₁ f₂) fun R => Definitions.selectedGamma dsGammaSlice (absentPresentation μX Measure.count (fun x => True) Phat phat R)`. -/
lemma actual_target_global_function_equality {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (Phat : ProbabilityMeasure (X × Bool)) (phat : X × Bool → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) Phat phat)
    (F₁ F₂ : ProbabilityMeasure X) (f₁ f₂ : X → ℝ)
    (hf₁ : RepresentsDensity μX F₁ f₁) (hf₂ : RepresentsDensity μX F₂ f₂) :
    (fun (R : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool)) (_S : ProbabilityMeasure (X × PUnit.{v+1})) => Definitions.DsTarget μX (dropAbsentLaw R) F₁ F₂)=
    Definitions.CsTargetFunctional (DsRieszComponents.globalShiftMap μX f₁ f₂)
      (fun R => Definitions.selectedGamma dsGammaSlice (absentPresentation μX (Measure.count : Measure Bool) (fun _ => True) Phat phat R)) := by
  funext R S
  change Definitions.DsTarget μX (dropAbsentLaw R) F₁ F₂=(∫ _z : X × PUnit.{v+1},
    (∫ x,Definitions.selectedGamma dsGammaSlice (absentPresentation μX (Measure.count : Measure Bool) (fun _ => True) Phat phat R) (x,PUnit.unit)*(f₂ x-f₁ x) ∂μX) ∂(S : Measure (X × PUnit.{v+1})))
  simp only [integral_const,probReal_univ,one_smul]
  rw [(actual_target_global_integral μX (dropAbsentLaw R) F₁ F₂ f₁ f₂ hf₁ hf₂).2]
  apply integral_congr_ae
  filter_upwards [anchored_mean_global_ae μX Phat phat hp (dropAbsentLaw R)] with x hx
  change binaryMean (applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) (dropAbsentLaw R)) x*(f₂ x-f₁ x)=
    binaryMean (anchoredApplicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) Phat phat (dropAbsentLaw R)) x*(f₂ x-f₁ x)
  rw [hx]


/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod Measure.count) P phat`)](hyp:hp); [positivity of `l`](hyp:hl); [positivity of `u`](hyp:hu); [the numerical bounds `l ≤ u`](hyp:hlu); [positivity of `r`](hyp:hr); [the almost-everywhere bounds `∀ᵐ (o : X × Bool) ∂μX.prod Measure.count, l ≤ phat o ∧ phat o ≤ u`](hyp:hpBox); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity μX F₁ f₁`)](hyp:hf₁); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity μX F₂ f₂`)](hyp:hf₂); [the known covariate-shift density bounds (`Assumptions.DsKnownDensitiesBounded f₁ f₂ CF`)](hyp:hKnown); [distinctness of the known covariate-shift distributions (`Assumptions.DsDistributionsDistinct F₁ F₂`)](hyp:hDistinct); [the covariate-shift slicing nondegeneracy (`Assumptions.DsSlicingNondegeneracy μX`)](hyp:hNondeg); [the confidence level lying strictly between one half and one (`Assumptions.ExamplesQuantileLevel ξ`)](hyp:hξ); [positivity of `cmin`](hyp:hFloor). Then [The original full lifted DS model has the EXACT original complete ConcreteLowerRate for the ACTUAL target,with original unsquared radius sequences,all orders and source regimes](goal). -/
lemma concrete_ds_lifted_lower_rate {X : Type*} [MeasurableSpace X]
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
    let ν := μX.prod (Measure.count : Measure PUnit.{v+1})
    let Phat : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) := liftAbsentLaw P
    let Qhat : ProbabilityMeasure (X × PUnit.{v+1}) := liftAbsentTarget (trainingMarginal P)
    let p : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) → (X × PUnit.{v+1}) × Bool → ℝ :=
      absentPresentation μX (Measure.count : Measure Bool) (fun _ => True) P phat
    let q : ProbabilityMeasure (X × PUnit.{v+1}) → X × PUnit.{v+1} → ℝ := applicationDensity ν (fun _ => True)
    let model := (absentModel (applicationLawClass (μX.prod (Measure.count : Measure Bool)) (fun _ => True) phat r (l/2) (2*u)) trainingMarginal :
      Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})))
    let γ := fun R => Definitions.selectedGamma dsGammaSlice (p R)
    let α := fun R S => Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) (p R) (q S)
    let χ := fun (R : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool)) (_S : ProbabilityMeasure (X × PUnit.{v+1})) =>
      Definitions.DsTarget μX (dropAbsentLaw R) F₁ F₂
    ConcreteLowerRate χ γ α model Phat Qhat ξ cmin ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false := by
  classical
  dsimp only
  let M : Set (PUnit.{v+1} × Bool → ℝ) := {h | ∀ o,l/2 ≤ h o ∧ h o ≤ 2*u}
  let ν := μX.prod (Measure.count : Measure PUnit.{v+1})
  let μ := ν.prod (Measure.count : Measure Bool)
  let Phat : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) := liftAbsentLaw P
  let Qhat : ProbabilityMeasure (X × PUnit.{v+1}) := liftAbsentTarget (trainingMarginal P)
  let p : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) → (X × PUnit.{v+1}) × Bool → ℝ :=
    absentPresentation μX (Measure.count : Measure Bool) (fun _ => True) P phat
  let q : ProbabilityMeasure (X × PUnit.{v+1}) → X × PUnit.{v+1} → ℝ := applicationDensity ν (fun _ => True)
  let model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})) :=
    absentModel (applicationLawClass (μX.prod (Measure.count : Measure Bool)) (fun _ => True) phat r (l/2) (2*u)) trainingMarginal
  let coupling := fun R S => (R,S) ∈ model
  let γ := fun R => Definitions.selectedGamma dsGammaSlice (p R)
  let α := fun R S => Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) (p R) (q S)
  let χ := Definitions.CsTargetFunctional (DsRieszComponents.globalShiftMap μX f₁ f₂) γ
  let χactual := fun (R : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool)) (_S : ProbabilityMeasure (X × PUnit.{v+1})) =>
    Definitions.DsTarget μX (dropAbsentLaw R) F₁ F₂
  have hGlobal : χactual=χ := actual_target_global_function_equality μX P phat hp F₁ F₂ f₁ f₂ hf₁ hf₂
  change ConcreteLowerRate χactual γ α model Phat Qhat ξ cmin ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false
  rw [hGlobal]
  let νρ := fun R => conditionalScoreDerivative (Measure.count : Measure Bool) (p R) binaryMeanScore (γ R)
  let νm := fun R S z => -α R S z*νρ R z
  let γC := fun R => selectedFunctionClass ν (γ R)
  let αC := fun R S => selectedFunctionClass ν (α R S)
  let Γγ := fun (x : X) h => selectedFunctionClass (Measure.count : Measure PUnit.{v+1}) (dsGammaSlice x h)
  let Γα := fun (x : X) h k => selectedFunctionClass (Measure.count : Measure PUnit.{v+1}) (dsAlphaSlice f₁ f₂ x h k)
  have hFrameActual : ApplicationFramework μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      M model Phat Qhat p q dsGammaSlice (dsAlphaSlice f₁ f₂) (DsRieszComponents.globalShiftMap μX f₁ f₂) binaryMeanScore χactual false :=
    concrete_ds_application_framework μX P phat hp l u CF r hl hu hr hpBox F₁ F₂ f₁ f₂ hf₁ hf₂ hKnown hDistinct hNondeg 0
  rw [hGlobal] at hFrameActual
  have hAdAll : ∀ PQ ∈ model,Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      M model PQ.1 PQ.2 (p PQ.1) (q PQ.2) := by
    intro PQ hPQ
    exact DsRieszComponents.lifted_no_shift_candidate_admissible μX P phat hp r (l/2) (2*u) PQ.1 PQ.2 hPQ
  have hModelEq : feasibleModel μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) M p q coupling=model :=
    AteConcreteApplicationComponents.selected_feasible_model_eq μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) M model p q hAdAll
  obtain ⟨normG,normK,domain,Φ,rReg,ct,L₁,L₂,Lχ₂,Lχ₃,d₀,d₁,e₀,e₁,dc,
    hG,hK,hModG,hModK,hAnchor,hConv,hOwner,hSlice,hRiesz,hInt,hRep,_hChiEq,hDom,_hFloorFrame,hNeigh,
    hC2,hDeriv,hTaylor,hChange,hTargetC2,hHessian,hAt,hInv,hTwo,hCurv,hParam,hMod,hPure,hScore⟩ := hFrameActual
  have hDirections : Assumptions.MainDirectionsWith μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      M model Phat Qhat p q (p Phat) (q Qhat) normG normK χ dsGammaSlice (dsAlphaSlice f₁ f₂) true false :=
    ⟨d₀,d₁,e₀,e₁,dc,ct,hAt,hInv,hTwo,hCurv,hParam,(fun _ => hMod),hPure⟩
  have hSelf : p Phat=(fun o => phat (o.1.1,o.2)) := AttUniformNuisanceComponents.absent_anchor_value μX (Measure.count : Measure Bool) (fun _ => True) P phat
  have hMarg := DsRieszComponents.candidate_marginal_data μX (l/2) (2*u) model Phat Qhat (p Phat) (q Qhat) hAnchor
  have hMargRep : RepresentsDensity ν Qhat (DsNuisanceRegularityComponents.binaryMarginalMap (p Phat)) := by
    have h := hMarg.1
    rw [← show Qhat=trainingMarginal Phat from (AttLawComponents.marginal_lift P).symm] at h
    exact h
  have hQeq : q Qhat =ᵐ[ν] DsNuisanceRegularityComponents.binaryMarginalMap (p Phat) :=
    (ApplicationDensityComponents.density_rn_toReal_ae ν Qhat _ hAnchor.2.2.1).symm.trans
      (ApplicationDensityComponents.density_rn_toReal_ae ν Qhat _ hMargRep)
  have hDensity : Assumptions.DensityBounded μ ν Phat Qhat (p Phat) (q Qhat) := by
    refine ⟨l/2,4*u,hAnchor.2.1,hAnchor.2.2.1,half_pos hl,by linarith,?_,?_⟩
    · rw [hSelf]
      have hLiftBox := DsLiftedFeasibilityComponents.joint_ae_lift μX _ hpBox
      exact hLiftBox.mono fun o ho => ⟨by linarith [ho.1],by linarith [ho.2]⟩
    · filter_upwards [hQeq,hMarg.2] with z hz hB
      rw [hz]
      exact ⟨by linarith [hB.1],by linarith [hB.2]⟩
  have hNontrivial : Assumptions.CondSpaceNontrivial μX := by
    simpa only [Assumptions.CondSpaceNontrivial,Definitions.NondegeneracyIndex] using Classical.choice hNondeg
  obtain ⟨_δ,_hδ,C,hC,hRate⟩ := MainMixedBias
    (μ₁ := μX) (μ₂ := (Measure.count : Measure PUnit.{v+1})) (μW := (Measure.count : Measure Bool))
    (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat)
    (normG := normG) (normK := normK) (m₁ := (DsRieszComponents.globalShiftMap μX f₁ f₂)) (ρ := binaryMeanScore)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γC) (αClass := αC)
    (Γγ := Γγ) (Γα := Γα) (valueγ := dsGammaSlice) (valueα := (dsAlphaSlice f₁ f₂))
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
    (h_affine := AteApplicationComponents.binary_score_affine)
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

end Papers.GeneralFunctional.DsApplicationComponents
