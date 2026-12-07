module
public import Papers.GeneralFunctional.DsTargetRegularityComponents
public import Papers.GeneralFunctional.AteTargetHessianComponents
@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Papers.GeneralFunctional.DsTargetHessianComponents

universe v

/-- Assume [the functions `f₁ f₂` of type `X → ℝ`](hyp:f₁,f₂); [the function `p` of type `(X × PUnit.{v+1}) × Bool → ℝ`](hyp:p); [the function `_q` of type `X × PUnit.{v+1} → ℝ`](hyp:_q); [the raw direction densities `d e`](hyp:d,e); [the evaluation point `x`](hyp:x). Then [Names the original DS signed mixed integrand with fixed known-density difference and no physical target-input contribution](goal). -/
noncomputable def dsTargetMixedIntegrand {X : Type*} (f₁ f₂ : X → ℝ)
    (p : (X × PUnit.{v+1}) × Bool → ℝ) (_q : X × PUnit.{v+1} → ℝ)
    (d e : RawDirection (X × PUnit.{v+1}) Bool) (x : X) : ℝ :=
  let z := (x,PUnit.unit)
  let n := p (z,true)
  let m := p (z,false)+p (z,true)
  let ad := d.1 (z,true)
  let bd := d.1 (z,false)+d.1 (z,true)
  let ae := e.1 (z,true)
  let be := e.1 (z,false)+e.1 (z,true)
  (f₂ x-f₁ x)*((2*n*bd*be-ad*m*be-ae*m*bd)/m^3)

/-- Assume [nonvanishing `p ((x, PUnit.unit), false) + p ((x, PUnit.unit), true) ≠ 0`](hyp:hm). Then [The original raw DS slice mixed derivative equals its signed mixed integrand wherever the genuine joint marginal is nonzero](goal).

In notation: `sliceTargetSecond (DsTargetSliceComponents.dsTargetSlice f₁ f₂) p q d e x = DsTargetHessianComponents.dsTargetMixedIntegrand f₁ f₂ p q d e x`. -/
lemma target_slice_second_formula {X : Type*}
    (f₁ f₂ : X → ℝ) (p : (X × PUnit.{v+1}) × Bool → ℝ) (q : X × PUnit.{v+1} → ℝ)
    (d e : RawDirection (X × PUnit.{v+1}) Bool) (x : X)
    (hm : p ((x,PUnit.unit),false)+p ((x,PUnit.unit),true) ≠ 0) :
    sliceTargetSecond (DsTargetSliceComponents.dsTargetSlice f₁ f₂) p q d e x = dsTargetMixedIntegrand f₁ f₂ p q d e x := by
  change deriv (fun s => deriv (fun t => DsTargetSliceComponents.dsTargetSlice f₁ f₂ x
    (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
      (Definitions.twoParameterDensity q d.2 e.2 s t) x).1
    (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
      (Definitions.twoParameterDensity q d.2 e.2 s t) x).2) 0) 0 = _
  simp_rw [DsTargetRegularityComponents.target_slice_two_parameter_curve]
  have hD := AteTargetRegularityComponents.weighted_affine_ratio_mixed_partial
    (p ((x,PUnit.unit),true)) (p ((x,PUnit.unit),false)+p ((x,PUnit.unit),true))
    (d.1 ((x,PUnit.unit),true)) (d.1 ((x,PUnit.unit),false)+d.1 ((x,PUnit.unit),true))
    (e.1 ((x,PUnit.unit),true)) (e.1 ((x,PUnit.unit),false)+e.1 ((x,PUnit.unit),true))
    (f₂ x-f₁ x) 0 0 0 0 (by simpa only [zero_mul,add_zero] using hm)
  simpa only [zero_mul,mul_zero,add_zero,zero_add,dsTargetMixedIntegrand] using hD.deriv

/-- With [for every `PQ ∈ model`, the equality `χ PQ.1 PQ.2 = ψ PQ.1 PQ.2`](hyp:hEq); [a positive presented rectangle whose two density distances remain within the anchor neighborhood for `μ₁ μ₂ μW M model phat qhat r P Q p q d e`](hyp:hRect), [Targets agreeing on the actual model have equal original statistical second derivatives on every original admitted direction rectangle](goal). -/
lemma target_second_congr_on_rectangle {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ) (r : ℝ)
    (χ ψ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (hEq : ∀ PQ ∈ model,χ PQ.1 PQ.2=ψ PQ.1 PQ.2)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ) (d e : RawDirection (Z₁ × Z₂) W)
    (hRect : RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q d e) :
    targetSecondRaw μ₁ μ₂ μW P Q χ d e=targetSecondRaw μ₁ μ₂ μW P Q ψ d e := by
  obtain ⟨a,b,ha,hb,hPresented,_hNeighborhood⟩ := hRect
  have heq : (fun s => deriv (fun t => χ
      (signedTwoParameterLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) s t)
      (signedTwoParameterLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) ((μ₁.prod μ₂).withDensityᵥ e.2) s t)) 0) =ᶠ[𝓝 0]
    (fun s => deriv (fun t => ψ
      (signedTwoParameterLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) s t)
      (signedTwoParameterLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) ((μ₁.prod μ₂).withDensityᵥ e.2) s t)) 0) := by
    filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with s hs
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds (show -b < (0 : ℝ) by linarith) hb] with t ht
    have hAd := Case1GapComponents.rectangle_actual_admissible μ₁ μ₂ μW M model P Q p q d e a b s t hPresented
      (abs_lt.mpr hs).le (abs_lt.mpr ht).le
    exact hEq _ hAd.1
  exact heq.deriv_eq

/-- With [strict positivity of `l`](hyp:hl); [measurability of `f₁`](hyp:hf₁); [measurability of `f₂`](hyp:hf₂); [one positive constant bounding both known densities in absolute value for `f₁ f₂ CF`](hyp:hKnown); [membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool), l ≤ h o ∧ h o ≤ u} model P Q p q`](hyp:hAd); [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `((μX.prod Measure.count).prod Measure.count) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod Measure.count) normK`](hyp:hK); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK d`](hyp:hd); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK e`](hyp:he), [Original DS boxes and genuine finite direction norms give one fixed covariate full-measure set with separate base and homogeneous direction caps](goal). -/
lemma separate_target_coefficients {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u CF : ℝ) (hl : 0 < l)
    (f₁ f₂ : X → ℝ) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF)
    (model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})))
    (P : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool)) (Q : ProbabilityMeasure (X × PUnit.{v+1}))
    (p : (X × PUnit.{v+1}) × Bool → ℝ) (q : X × PUnit.{v+1} → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1})
      (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q)
    (normG : SignedMeasure ((X × PUnit.{v+1}) × Bool) → ℝ≥0∞)
    (normK : SignedMeasure (X × PUnit.{v+1}) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit.{v+1})) normK)
    (d e : RawDirection (X × PUnit.{v+1}) Bool)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK d)
    (he : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK e) :
    let C := 1+2*|u|+2*CF
    let Nd := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) normG normK d
    let Ne := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) normG normK e
    ∀ᵐ x ∂μX,2*l ≤ p ((x,PUnit.unit),false)+p ((x,PUnit.unit),true) ∧
      |p ((x,PUnit.unit),true)| ≤ C ∧
      |p ((x,PUnit.unit),false)+p ((x,PUnit.unit),true)| ≤ C ∧ |f₂ x-f₁ x| ≤ C ∧
      |d.1 ((x,PUnit.unit),true)| ≤ 2*Nd ∧
      |d.1 ((x,PUnit.unit),false)+d.1 ((x,PUnit.unit),true)| ≤ 2*Nd ∧
      |e.1 ((x,PUnit.unit),true)| ≤ 2*Ne ∧
      |e.1 ((x,PUnit.unit),false)+e.1 ((x,PUnit.unit),true)| ≤ 2*Ne ∧
      |(0 : ℝ)| ≤ 2*Nd ∧ |(0 : ℝ)| ≤ 2*Ne := by
  dsimp only
  let C := 1+2*|u|+2*CF
  let Nd := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) normG normK d
  let Ne := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) normG normK e
  have hNd : 0 ≤ Nd := ENNReal.toReal_nonneg
  have hNe : 0 ≤ Ne := ENNReal.toReal_nonneg
  obtain ⟨_hn,_hm,_had,_hbd,hgd⟩ := DsUniformNuisanceComponents.separate_coefficients μX false l u CF hl f₁ f₂ hf₁ hf₂ hKnown model P Q p q hAd normG normK hG hK d hd
  obtain ⟨_hne,_hme,_hae,_hbe,hge⟩ := DsUniformNuisanceComponents.separate_coefficients μX false l u CF hl f₁ f₂ hf₁ hf₂ hKnown model P Q p q hAd normG normK hG hK e he
  filter_upwards [Measure.ae_ae_of_ae_prod hgd,Measure.ae_ae_of_ae_prod hge] with x hgd hge
  have gd := Measure.ae_count_iff.mp hgd PUnit.unit
  have ge := Measure.ae_count_iff.mp hge PUnit.unit
  have hw : |f₂ x-f₁ x| ≤ C := (abs_sub _ _).trans (by
    have hh := hKnown.2 x
    dsimp only [C]
    linarith [hh.1,hh.2,abs_nonneg u])
  exact ⟨gd.1,gd.2.1,gd.2.2.1,hw,gd.2.2.2.1,gd.2.2.2.2,ge.2.2.2.1,ge.2.2.2.2,
    by simpa only [abs_zero] using (show 0 ≤ 2*Nd by positivity),
    by simpa only [abs_zero] using (show 0 ≤ 2*Ne by positivity)⟩


/-- Assume [`l` is positive](hyp:hl); [`f₁` is measurable](hyp:hf₁); [`f₂` is measurable](hyp:hf₂); [`f₁ f₂` have absolute values bounded by the positive constant `CF`](hyp:hKnown); [the target equals an integrable outer integral of the designated raw slice functional for every admissible presentation (`Assumptions.TargetSliceIntegral μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model (DsRieszComponents.globalShiftMap μX f₁ f₂) γ (DsTargetSliceComponents.dsTargetSlice f₁ f₂)`)](hyp:hRep); [for every `PQ ∈ model`, `χ PQ.1 PQ.2` equals `Definitions.CsTargetFunctional (DsRieszComponents.globalShiftMap μX f₁ f₂) γ PQ.1 PQ.2`](hyp:hActual); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool))`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod (Measure.count : Measure PUnit.{v+1}))`](hyp:hK); [the base presentation is admissible and both density distances obey the stated neighborhood cap (`RegularBase μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r P Q p q`)](hyp:hBase); [the direction `d` has finite size and a positive feasible affine segment (`LocalDirection μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r P Q p q d`)](hyp:hd); [the direction `e` has finite size and a positive feasible affine segment (`LocalDirection μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r P Q p q e`)](hyp:he); [a positive two-sided parameter rectangle realizes admissible probability laws with literal affine densities staying within both specified anchor-distance caps (`RegularRectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r P Q p q d e`)](hyp:hRect). Then [After proving absolute integrability,the ACTUAL original statistical target second derivative equals the signed mixed-integrand integral](goal). -/
lemma target_second_integral {X : Type*} [MeasurableSpace X]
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
    (d e : RawDirection (X × PUnit.{v+1}) Bool)
    (hd : LocalDirection μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r P Q p q d)
    (he : LocalDirection μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r P Q p q e)
    (hRect : RegularRectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r P Q p q d e) :
    Integrable (dsTargetMixedIntegrand f₁ f₂ p q d e) μX ∧
      targetSecondRaw μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) P Q
        χ d e = ∫ x,dsTargetMixedIntegrand f₁ f₂ p q d e x ∂μX := by
  have hDom := DsTargetRegularityComponents.slice_differentiation_under_integral μX l u CF hl f₁ f₂ hf₁ hf₂ hKnown model
    phatRaw qhatRaw normG normK hG hK r
  have hCells := separate_target_coefficients μX l u CF hl f₁ f₂ hf₁ hf₂ hKnown model P Q p q hBase.1 normG normK hG hK d e hd.1 he.1
  have hEq : sliceTargetSecond (DsTargetSliceComponents.dsTargetSlice f₁ f₂) p q d e =ᵐ[μX] dsTargetMixedIntegrand f₁ f₂ p q d e := by
    filter_upwards [hCells] with x hx
    apply target_slice_second_formula f₁ f₂ p q d e x
    have hPos : 0 < p ((x,PUnit.unit),false)+p ((x,PUnit.unit),true) := by linarith [hx.1]
    exact hPos.ne'
  obtain ⟨a,b,ha,hb,_hPr,B₀,B₁,B₂,_hB₀,_hB₁,hB₂,hMeas,hBounds⟩ := hDom P Q p q hBase d e hd he hRect
  have h0a : |(0 : ℝ)| ≤ a := by simpa using ha.le
  have h0b : |(0 : ℝ)| ≤ b := by simpa using hb.le
  have hM0 : AEStronglyMeasurable (sliceTargetSecond (DsTargetSliceComponents.dsTargetSlice f₁ f₂) p q d e) μX := (hMeas 0 0 h0a h0b).2.2
  have hBound0 : ∀ᵐ x ∂μX,‖sliceTargetSecond (DsTargetSliceComponents.dsTargetSlice f₁ f₂) p q d e x‖ ≤ B₂ x := by
    filter_upwards [hBounds] with x hx
    have h := (hx 0 0 h0a h0b).2.2.2.2
    change |sliceTargetSecond (DsTargetSliceComponents.dsTargetSlice f₁ f₂) p q d e x| ≤ B₂ x at h
    simpa only [Real.norm_eq_abs] using h
  have hI : Integrable (sliceTargetSecond (DsTargetSliceComponents.dsTargetSlice f₁ f₂) p q d e) μX := hB₂.mono' hM0 hBound0
  have hSecond := Case1GapComponents.target_second_as_slice_integral μX
    (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r
    (DsRieszComponents.globalShiftMap μX f₁ f₂) γ (DsTargetSliceComponents.dsTargetSlice f₁ f₂) hRep hDom P Q p q d e hBase hd he hRect
  have hCong := target_second_congr_on_rectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
    {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r χ (Definitions.CsTargetFunctional (DsRieszComponents.globalShiftMap μX f₁ f₂) γ) hActual P Q p q d e hRect
  exact ⟨hI.congr hEq,hCong.trans (hSecond.trans (integral_congr_ae hEq))⟩


/-- Assume [positivity of `l`](hyp:hl); [measurability (`Measurable f₁`)](hyp:hf₁); [measurability (`Measurable f₂`)](hyp:hf₂); [the known covariate-shift density bounds (`Assumptions.DsKnownDensitiesBounded f₁ f₂ CF`)](hyp:hKnown); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool), l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × PUnit.{v + 1}) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × PUnit.{v + 1}) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm ((μX.prod Measure.count).prod Measure.count) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod Measure.count) normK`)](hyp:hK); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK d`)](hyp:hd); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK e`)](hyp:he). Then [Bounds the signed DS mixed integrand with one base-only constant and both original direction norm factors](goal).

In notation: `have C := 1 + 2 * |u| + 2 * CF; have Nd := rawDirectionNorm μX Measure.count Measure.count normG normK d; have Ne := rawDirectionNorm μX Measure.count Measure.count normG normK e; ∀ᵐ (x : X) ∂μX, |DsTargetHessianComponents.dsTargetMixedIntegrand f₁ f₂ p q d e x| ≤ 4 * (4 * C / (2 * l) ^ 2 + 4 * C ^ 2 / (2 * l) ^ 3) * Nd * Ne`. -/
lemma mixed_integrand_bound {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u CF : ℝ) (hl : 0 < l)
    (f₁ f₂ : X → ℝ) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF)
    (model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})))
    (P : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool)) (Q : ProbabilityMeasure (X × PUnit.{v+1}))
    (p : (X × PUnit.{v+1}) × Bool → ℝ) (q : X × PUnit.{v+1} → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1})
      (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q)
    (normG : SignedMeasure ((X × PUnit.{v+1}) × Bool) → ℝ≥0∞)
    (normK : SignedMeasure (X × PUnit.{v+1}) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit.{v+1})) normK)
    (d e : RawDirection (X × PUnit.{v+1}) Bool)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK d)
    (he : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK e) :
    let C := 1+2*|u|+2*CF
    let Nd := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) normG normK d
    let Ne := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) normG normK e
    ∀ᵐ x ∂μX, |dsTargetMixedIntegrand f₁ f₂ p q d e x| ≤ (4*(4*C/(2*l)^2+4*C^2/(2*l)^3))*Nd*Ne := by
  dsimp only
  let C := 1+2*|u|+2*CF
  let Nd := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) normG normK d
  let Ne := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) normG normK e
  have hc := separate_target_coefficients μX l u CF hl f₁ f₂ hf₁ hf₂ hKnown model P Q p q hAd normG normK hG hK d e hd he
  filter_upwards [hc] with x hx
  obtain ⟨hmL,hnC,hmC,hqC,hadD,hbdD,haeE,hbeE,hkdD,hkeE⟩ := hx
  have h := AteTargetHessianComponents.weighted_mixed_homogeneous_bound _ _ _ _ _ _ _ _ _
    C (2*Nd) (2*Ne) (2*l) (by positivity) hmL hnC hmC hqC hadD hbdD haeE hbeE hkdD hkeE
  have h0 : |dsTargetMixedIntegrand f₁ f₂ p q d e x| ≤ (4*C/(2*l)^2+4*C^2/(2*l)^3)*(2*Nd)*(2*Ne) := by
    simpa only [zero_mul,zero_add,dsTargetMixedIntegrand] using h
  exact h0.trans_eq (by ring)


/-- Assume [positivity `0 < l`](hyp:hl), and [measurability of `f₁`](hyp:hf₁), and [measurability of `f₂`](hyp:hf₂), and [one positive constant bounding the absolute values of both known functions everywhere (`Assumptions.DsKnownDensitiesBounded f₁ f₂ CF`)](hyp:hKnown), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod (Measure.count : Measure PUnit.{v+1})) normK`)](hyp:hK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK a`)](hyp:ha), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK d`)](hyp:hd), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK e`)](hyp:he), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model Pt Qt (Definitions.affineDensity p a.1 t) (Definitions.affineDensity q a.2 t)`)](hyp:hAt). Then [Bounds mixed-integrand changes between actual admitted endpoints with the original time factor and all three finite direction norms](goal).

The conclusion in notation is `have C := 1 + 2 * |u| + 2 * CF; have K1 := 2 / (2 * l) ^ 2 + 2 * C ^ 2 / (2 * l) ^ 4; have K2 := 2 / (2 * l) ^ 3 + 6 * C ^ 3 / (2 * l) ^ 6 + 4 * C / (2 * l) ^ 4; have N := rawDirectionNorm μX Measure.count Measure.count normG normK a; have Nd := rawDirectionNorm μX Measure.count Measure.count normG normK d; have Ne := rawDirectionNorm μX Measure.count Measure.count normG normK e; ∀ᵐ (x : X) ∂μX, |DsTargetHessianComponents.dsTargetMixedIntegrand f₁ f₂ (Definitions.affineDensity p a.1 t) (Definitions.affineDensity q a.2 t) d e x - DsTargetHessianComponents.dsTargetMixedIntegrand f₁ f₂ p q d e x| ≤ 8 * (2 * K1 + 4 * C / (2 * l) ^ 3 + C * K2) * |t| * N * Nd * Ne`. -/
lemma mixed_integrand_change_bound {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u CF : ℝ) (hl : 0 < l)
    (f₁ f₂ : X → ℝ) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF)
    (model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})))
    (P : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool)) (Q : ProbabilityMeasure (X × PUnit.{v+1}))
    (p : (X × PUnit.{v+1}) × Bool → ℝ) (q : X × PUnit.{v+1} → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1})
      (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q)
    (normG : SignedMeasure ((X × PUnit.{v+1}) × Bool) → ℝ≥0∞)
    (normK : SignedMeasure (X × PUnit.{v+1}) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit.{v+1})) normK)
    (a d e : RawDirection (X × PUnit.{v+1}) Bool)
    (ha : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK a)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK d)
    (he : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK e)
    (Pt : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool)) (Qt : ProbabilityMeasure (X × PUnit.{v+1})) (t : ℝ)
    (hAt : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1})
      (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model Pt Qt
      (Definitions.affineDensity p a.1 t) (Definitions.affineDensity q a.2 t)) :
    let C := 1+2*|u|+2*CF
    let K1 := 2/(2*l)^2+2*C^2/(2*l)^4
    let K2 := 2/(2*l)^3+6*C^3/(2*l)^6+4*C/(2*l)^4
    let N := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) normG normK a
    let Nd := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) normG normK d
    let Ne := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) normG normK e
    ∀ᵐ x ∂μX, |dsTargetMixedIntegrand f₁ f₂ (Definitions.affineDensity p a.1 t) (Definitions.affineDensity q a.2 t) d e x-
      dsTargetMixedIntegrand f₁ f₂ p q d e x| ≤
      (8*(2*K1+4*C/(2*l)^3+C*K2))*|t| *N*Nd*Ne := by
  dsimp only
  let C := 1+2*|u|+2*CF
  let K1 := 2/(2*l)^2+2*C^2/(2*l)^4
  let K2 := 2/(2*l)^3+6*C^3/(2*l)^6+4*C/(2*l)^4
  let N := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) normG normK a
  let Nd := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) normG normK d
  let Ne := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) normG normK e
  let pt := Definitions.affineDensity p a.1 t
  let qt := Definitions.affineDensity q a.2 t
  have hBase := separate_target_coefficients μX l u CF hl f₁ f₂ hf₁ hf₂ hKnown model P Q p q hAd normG normK hG hK d e hd he
  have hStep := separate_target_coefficients μX l u CF hl f₁ f₂ hf₁ hf₂ hKnown model Pt Qt pt qt hAt normG normK hG hK d e hd he
  have hPath := separate_target_coefficients μX l u CF hl f₁ f₂ hf₁ hf₂ hKnown model P Q p q hAd normG normK hG hK a d ha hd
  filter_upwards [hBase,hStep,hPath] with x hx ht hxPath
  obtain ⟨hmL,hnC,hmC,hqC,hadD,hbdD,haeE,hbeE,hkdD,hkeE⟩ := hx
  obtain ⟨hvL,huC,hvC,_hwC,_hadD,_hbdD,_haeE,_hbeE,_hkdD,_hkeE⟩ := ht
  obtain ⟨_hl,_hn,_hm,_hq,han,ham,_hdn,_hdm,_hak,_hdk⟩ := hxPath
  let z := (x,PUnit.unit)
  have hNdiff : |pt (z,true)-p (z,true)| ≤ |t| * (2*N) := by
    have hDelta : pt (z,true)-p (z,true)=t*a.1 (z,true) := by
      dsimp only [pt,Definitions.affineDensity]
      ring
    rw [hDelta,abs_mul]
    exact mul_le_mul_of_nonneg_left han (abs_nonneg t)
  have hMdiff : |(pt (z,false)+pt (z,true))-(p (z,false)+p (z,true))| ≤ |t| * (2*N) := by
    have hDelta : (pt (z,false)+pt (z,true))-(p (z,false)+p (z,true)) =
        t*(a.1 (z,false)+a.1 (z,true)) := by
      dsimp only [pt,Definitions.affineDensity]
      ring
    rw [hDelta,abs_mul]
    exact mul_le_mul_of_nonneg_left ham (abs_nonneg t)
  have hQdiff : |(f₂ x-f₁ x)-(f₂ x-f₁ x)| ≤ |t| * (2*N) := by
    rw [sub_self,abs_zero]
    positivity
  have h := AteTargetHessianComponents.weighted_mixed_change_bound
    (p (z,true)) (pt (z,true)) (p (z,false)+p (z,true))
    (pt (z,false)+pt (z,true)) (f₂ x-f₁ x) (f₂ x-f₁ x)
    (d.1 (z,true)) (d.1 (z,false)+d.1 (z,true))
    (e.1 (z,true)) (e.1 (z,false)+e.1 (z,true)) (0 : ℝ) (0 : ℝ)
    (2*l) C (2*Nd) (2*Ne) (|t| * (2*N)) (by positivity) hmL hvL hnC huC hmC hvC hqC
    hadD hbdD haeE hbeE hkdD hkeE hNdiff hMdiff hQdiff
  have h0 : |dsTargetMixedIntegrand f₁ f₂ pt qt d e x-dsTargetMixedIntegrand f₁ f₂ p q d e x| ≤
      (2*K1+4*C/(2*l)^3+C*K2)*(2*Nd)*(2*Ne)*(|t| * (2*N)) := by
    simpa only [zero_mul,zero_add,dsTargetMixedIntegrand] using h
  exact h0.trans_eq (by ring)


/-- Assume [positivity `0 < l`](hyp:hl), and [measurability of `f₁`](hyp:hf₁), and [measurability of `f₂`](hyp:hf₂), and [one positive constant bounding the absolute values of both known functions everywhere (`Assumptions.DsKnownDensitiesBounded f₁ f₂ CF`)](hyp:hKnown), and [integrability of the actual raw target slice and equality of the target with its first-coordinate integral for every admissible presentation (`Assumptions.TargetSliceIntegral μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model (DsRieszComponents.globalShiftMap μX f₁ f₂) γ (DsTargetSliceComponents.dsTargetSlice f₁ f₂)`)](hyp:hRep), and [the quantified identities and implications `∀ PQ ∈ model,χ PQ.1 PQ.2=Definitions.CsTargetFunctional (DsRieszComponents.globalShiftMap μX f₁ f₂) γ PQ.1 PQ.2`](hyp:hActual), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod (Measure.count : Measure PUnit.{v+1})) normK`)](hyp:hK), and [admissibility and both essential density distances lying within the anchor cap (`RegularBase μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r P Q p q`)](hyp:hBase), and [finite direction size together with a positive feasible regular segment (`LocalDirection μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r P Q p q d`)](hyp:hd), and [finite direction size together with a positive feasible regular segment (`LocalDirection μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r P Q p q e`)](hyp:he), and [a positive presented rectangle whose raw densities stay within the anchor neighborhood (`RegularRectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r P Q p q d e`)](hyp:hRect). Then [The actual DS target Hessian obeys the original two-direction bound through its genuine statistical integral representation](goal).

The conclusion in notation is `have C := 1 + 2 * |u| + 2 * CF; have Nd := rawDirectionNorm μX Measure.count Measure.count normG normK d; have Ne := rawDirectionNorm μX Measure.count Measure.count normG normK e; |targetSecondRaw μX Measure.count Measure.count P Q χ d e| ≤ 4 * (4 * C / (2 * l) ^ 2 + 4 * C ^ 2 / (2 * l) ^ 3) * Nd * Ne`. -/
lemma target_hessian_norm_bound {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u CF : ℝ) (hl : 0 < l)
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
    (d e : RawDirection (X × PUnit.{v+1}) Bool)
    (hd : LocalDirection μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r P Q p q d)
    (he : LocalDirection μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r P Q p q e)
    (hRect : RegularRectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r P Q p q d e) :
    let C := 1+2*|u|+2*CF
    let Nd := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) normG normK d
    let Ne := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) normG normK e
    |targetSecondRaw μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) P Q
      χ d e| ≤ (4*(4*C/(2*l)^2+4*C^2/(2*l)^3))*Nd*Ne := by
  let C := 1+2*|u|+2*CF
  let Nd := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) normG normK d
  let Ne := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) normG normK e
  have hI := target_second_integral μX l u CF hl f₁ f₂ hf₁ hf₂ hKnown model γ hRep χ hActual
    phatRaw qhatRaw normG normK hG hK r P Q p q hBase d e hd he hRect
  have hBound := mixed_integrand_bound μX l u CF hl f₁ f₂ hf₁ hf₂ hKnown model P Q p q hBase.1 normG normK hG hK d e hd.1 he.1
  rw [hI.2]
  have hNorm := norm_integral_le_of_norm_le_const (μ := μX) (f := dsTargetMixedIntegrand f₁ f₂ p q d e)
    (C := (4*(4*C/(2*l)^2+4*C^2/(2*l)^3))*Nd*Ne)
    (hBound.mono fun x hx => by simpa only [Real.norm_eq_abs] using hx)
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using hNorm


/-- Assume [positivity of `l`](hyp:hl); [measurability (`Measurable f₁`)](hyp:hf₁); [measurability (`Measurable f₂`)](hyp:hf₂); [the known covariate-shift density bounds (`Assumptions.DsKnownDensitiesBounded f₁ f₂ CF`)](hyp:hKnown); [the target representation as the integral of conditional slice functionals (`Assumptions.TargetSliceIntegral μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool), l ≤ h o ∧ h o ≤ u} model (DsRieszComponents.globalShiftMap μX f₁ f₂) γ (DsTargetSliceComponents.dsTargetSlice f₁ f₂)`)](hyp:hRep); [the pointwise identities or nonvanishing requirements `∀ PQ ∈ model, χ PQ.1 PQ.2 = Definitions.CsTargetFunctional (DsRieszComponents.globalShiftMap μX f₁ f₂) γ PQ.1 PQ.2`](hyp:hActual); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × PUnit.{v + 1}) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × PUnit.{v + 1}) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm ((μX.prod Measure.count).prod Measure.count) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod Measure.count) normK`)](hyp:hK); [admissibility of the base laws and raw density versions in the regularity neighborhood (`RegularBase μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool), l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r P Q p q`)](hyp:hBase); [local admissibility and finite norms of the density direction (`LocalDirection μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool), l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r P Q p q d`)](hyp:hd); [local admissibility and finite norms of the density direction (`LocalDirection μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool), l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r P Q p q e`)](hyp:he); [admissibility of the two-direction regularity rectangle (`RegularRectangle μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool), l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r P Q p q d e`)](hyp:hRect); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK a`)](hyp:ha); [admissibility of the two-direction regularity rectangle (`RegularRectangle μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool), l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r Pt Qt (Definitions.affineDensity p a.1 t) (Definitions.affineDensity q a.2 t) d e`)](hyp:hRectT). Then [The actual DS target Hessian change obeys the full admitted-path bound,deriving endpoint regularity from the original endpoint rectangle](goal).

In notation: `have C := 1 + 2 * |u| + 2 * CF; have K1 := 2 / (2 * l) ^ 2 + 2 * C ^ 2 / (2 * l) ^ 4; have K2 := 2 / (2 * l) ^ 3 + 6 * C ^ 3 / (2 * l) ^ 6 + 4 * C / (2 * l) ^ 4; have N := rawDirectionNorm μX Measure.count Measure.count normG normK a; have Nd := rawDirectionNorm μX Measure.count Measure.count normG normK d; have Ne := rawDirectionNorm μX Measure.count Measure.count normG normK e; |targetSecondRaw μX Measure.count Measure.count Pt Qt χ d e - targetSecondRaw μX Measure.count Measure.count P Q χ d e| ≤ 8 * (2 * K1 + 4 * C / (2 * l) ^ 3 + C * K2) * |t| * N * Nd * Ne`. -/
lemma target_hessian_change_bound {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u CF : ℝ) (hl : 0 < l)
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
    (d e : RawDirection (X × PUnit.{v+1}) Bool)
    (hd : LocalDirection μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r P Q p q d)
    (he : LocalDirection μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r P Q p q e)
    (hRect : RegularRectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r P Q p q d e)
    (a : RawDirection (X × PUnit.{v+1}) Bool)
    (ha : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK a)
    (Pt : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool)) (Qt : ProbabilityMeasure (X × PUnit.{v+1})) (t : ℝ)
    (hRectT : RegularRectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r Pt Qt
      (Definitions.affineDensity p a.1 t) (Definitions.affineDensity q a.2 t) d e) :
    let C := 1+2*|u|+2*CF
    let K1 := 2/(2*l)^2+2*C^2/(2*l)^4
    let K2 := 2/(2*l)^3+6*C^3/(2*l)^6+4*C/(2*l)^4
    let N := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) normG normK a
    let Nd := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) normG normK d
    let Ne := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) normG normK e
    |targetSecondRaw μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) Pt Qt
      χ d e-
      targetSecondRaw μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) P Q
      χ d e| ≤
      (8*(2*K1+4*C/(2*l)^3+C*K2))*|t| *N*Nd*Ne := by
  let C := 1+2*|u|+2*CF
  let K1 := 2/(2*l)^2+2*C^2/(2*l)^4
  let K2 := 2/(2*l)^3+6*C^3/(2*l)^6+4*C/(2*l)^4
  let N := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) normG normK a
  let Nd := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) normG normK d
  let Ne := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) normG normK e
  let pt := Definitions.affineDensity p a.1 t
  let qt := Definitions.affineDensity q a.2 t
  have hDirsT := Case1GapComponents.regular_rectangle_local_directions μX (Measure.count : Measure PUnit.{v+1})
    (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model
    Pt Qt phatRaw pt qhatRaw qt normG normK d e r hd.1 he.1 hRectT
  obtain ⟨ρ,hρ,hSeg⟩ := hDirsT.1.2
  have hBaseT := Case1FeasibilityComponents.regular_base_of_segment μX (Measure.count : Measure PUnit.{v+1})
    (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model
    Pt Qt phatRaw pt qhatRaw qt d r ρ hρ.le hSeg
  have hI0 := target_second_integral μX l u CF hl f₁ f₂ hf₁ hf₂ hKnown model γ hRep χ hActual
    phatRaw qhatRaw normG normK hG hK r P Q p q hBase d e hd he hRect
  have hIt := target_second_integral μX l u CF hl f₁ f₂ hf₁ hf₂ hKnown model γ hRep χ hActual
    phatRaw qhatRaw normG normK hG hK r Pt Qt pt qt hBaseT d e hDirsT.1 hDirsT.2 hRectT
  have hBound := mixed_integrand_change_bound μX l u CF hl f₁ f₂ hf₁ hf₂ hKnown model P Q p q hBase.1 normG normK hG hK
    a d e ha hd.1 he.1 Pt Qt t hBaseT.1
  rw [hIt.2,hI0.2,← integral_sub hIt.1 hI0.1]
  have hNorm := norm_integral_le_of_norm_le_const (μ := μX)
    (f := fun x => dsTargetMixedIntegrand f₁ f₂ pt qt d e x-dsTargetMixedIntegrand f₁ f₂ p q d e x)
    (C := (8*(2*K1+4*C/(2*l)^3+C*K2))*|t| *N*Nd*Ne)
    (hBound.mono fun x hx => by simpa only [Real.norm_eq_abs] using hx)
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using hNorm


/-- Assume [`l` is positive](hyp:hl); [`f₁` is measurable](hyp:hf₁); [`f₂` is measurable](hyp:hf₂); [`f₁ f₂` have absolute values bounded by the positive constant `CF`](hyp:hKnown); [the target equals an integrable outer integral of the designated raw slice functional for every admissible presentation (`Assumptions.TargetSliceIntegral μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model (DsRieszComponents.globalShiftMap μX f₁ f₂) γ (DsTargetSliceComponents.dsTargetSlice f₁ f₂)`)](hyp:hRep); [for every `PQ ∈ model`, `χ PQ.1 PQ.2` equals `Definitions.CsTargetFunctional (DsRieszComponents.globalShiftMap μX f₁ f₂) γ PQ.1 PQ.2`](hyp:hActual); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool))`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod (Measure.count : Measure PUnit.{v+1}))`](hyp:hK). Then [Both complete original DS Hessian clauses hold with shared positive constants chosen before all regularity radii and windows](goal). -/
lemma target_hessian_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u CF : ℝ) (hl : 0 < l)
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
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit.{v+1})) normK) :
    ∃ Lχ₂ Lχ₃ : ℝ,0 < Lχ₂ ∧ 0 < Lχ₃ ∧ ∀ r ct : ℝ,
      Assumptions.TargetHessianBounds μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
        {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK
        χ r ct Lχ₂ Lχ₃ := by
  let C := 1+2*|u|+2*CF
  let K1 := 2/(2*l)^2+2*C^2/(2*l)^4
  let K2 := 2/(2*l)^3+6*C^3/(2*l)^6+4*C/(2*l)^4
  let H2 := 4*(4*C/(2*l)^2+4*C^2/(2*l)^3)
  let H3 := 8*(2*K1+4*C/(2*l)^3+C*K2)
  let Lχ₂ := 1+H2
  let Lχ₃ := 1+H3
  have hCF : 0 < CF := hKnown.1
  have hC : 0 < C := by dsimp only [C];positivity
  have hH2 : 0 ≤ H2 := by dsimp only [H2];positivity
  have hH3 : 0 ≤ H3 := by dsimp only [H3,K1,K2];positivity
  have hLχ₂ : 0 < Lχ₂ := by dsimp only [Lχ₂];positivity
  have hLχ₃ : 0 < Lχ₃ := by dsimp only [Lχ₃];positivity
  have hH2le : H2 ≤ Lχ₂ := by dsimp only [Lχ₂];linarith
  have hH3le : H3 ≤ Lχ₃ := by dsimp only [Lχ₃];linarith
  refine ⟨Lχ₂,Lχ₃,hLχ₂,hLχ₃,?_⟩
  intro r ct P Q p q hBase
  constructor
  · intro d e hd he hRect
    have h := target_hessian_norm_bound μX l u CF hl f₁ f₂ hf₁ hf₂ hKnown model γ hRep χ hActual
      phatRaw qhatRaw normG normK hG hK r P Q p q hBase d e hd he hRect
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH2le ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
  · intro a d e ρ t hDomain hd he hRect
    dsimp only
    intro hRectT
    have h := target_hessian_change_bound μX l u CF hl f₁ f₂ hf₁ hf₂ hKnown model γ hRep χ hActual
      phatRaw qhatRaw normG normK hG hK r P Q p q hBase d e hd he hRect a hDomain.1.1
      (signedPathLaw P (((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)).withDensityᵥ a.1) t)
      (signedPathLaw Q ((μX.prod (Measure.count : Measure PUnit.{v+1})).withDensityᵥ a.2) t) t hRectT
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH3le (abs_nonneg t))
        ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)


/-- With [`phat` representing the density of `Phat` relative to `(μX.prod Measure.count)`](hyp:hAnchor); [strict positivity of `l`](hyp:hl); [`f₁` representing the density of `F₁` relative to `μX`](hyp:hf₁); [`f₂` representing the density of `F₂` relative to `μX`](hyp:hf₂); [one positive constant bounding both known densities in absolute value for `f₁ f₂ CF`](hyp:hKnown); [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `((μX.prod Measure.count).prod Measure.count) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod Measure.count) normK`](hyp:hK), [The full original lifted noShift model satisfies BOTH COMPLETE original TargetHessianBounds clauses for the ACTUAL DsTarget and original statistical derivative operators](goal). -/
lemma concrete_ds_target_hessian_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure (X × Bool)) (phat : X × Bool → ℝ)
    (hAnchor : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) Phat phat)
    (rModel l u CF : ℝ) (hl : 0 < l)
    (F₁ F₂ : ProbabilityMeasure X) (f₁ f₂ : X → ℝ)
    (hf₁ : RepresentsDensity μX F₁ f₁) (hf₂ : RepresentsDensity μX F₂ f₂)
    (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF)
    (normG : SignedMeasure ((X × PUnit.{v+1}) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × PUnit.{v+1}) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit.{v+1})) normK) :
    let model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})) :=
      absentModel (applicationLawClass (μX.prod (Measure.count : Measure Bool)) (fun _ => True) phat rModel l u) trainingMarginal
    let p : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) → (X × PUnit.{v+1}) × Bool → ℝ := absentPresentation μX (Measure.count : Measure Bool) (fun _ => True) Phat phat
    let q : ProbabilityMeasure (X × PUnit.{v+1}) → X × PUnit.{v+1} → ℝ := applicationDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) (fun _ => True)
    let χ := fun P (_Q : ProbabilityMeasure (X × PUnit.{v+1})) => Definitions.DsTarget μX (dropAbsentLaw P) F₁ F₂
    ∃ Lχ₂ Lχ₃ : ℝ,0 < Lχ₂ ∧ 0 < Lχ₃ ∧ ∀ r ct : ℝ,
      Assumptions.TargetHessianBounds μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
        {h | ∀ o,l ≤ h o ∧ h o ≤ u} model (p (liftAbsentLaw Phat)) (q (liftAbsentTarget (trainingMarginal Phat))) normG normK χ r ct Lχ₂ Lχ₃ := by
  dsimp only
  let model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})) :=
    absentModel (applicationLawClass (μX.prod (Measure.count : Measure Bool)) (fun _ => True) phat rModel l u) trainingMarginal
  let p : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) → (X × PUnit.{v+1}) × Bool → ℝ := absentPresentation μX (Measure.count : Measure Bool) (fun _ => True) Phat phat
  let q : ProbabilityMeasure (X × PUnit.{v+1}) → X × PUnit.{v+1} → ℝ := applicationDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) (fun _ => True)
  let γ := fun P => Definitions.selectedGamma dsGammaSlice (p P)
  let χ := fun P (_Q : ProbabilityMeasure (X × PUnit.{v+1})) => Definitions.DsTarget μX (dropAbsentLaw P) F₁ F₂
  have hData : Assumptions.TargetSliceIntegral μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model (DsRieszComponents.globalShiftMap μX f₁ f₂) γ (DsTargetSliceComponents.dsTargetSlice f₁ f₂) ∧
      ∀ PQ ∈ model,χ PQ.1 PQ.2=Definitions.CsTargetFunctional (DsRieszComponents.globalShiftMap μX f₁ f₂) γ PQ.1 PQ.2 :=
    DsTargetSliceComponents.concrete_ds_target_slice_and_agreement μX Phat phat hAnchor rModel l u CF hl F₁ F₂ f₁ f₂ hf₁ hf₂ hKnown
  exact target_hessian_bounds μX l u CF hl f₁ f₂ hf₁.1 hf₂.1 hKnown model γ hData.1 χ hData.2
    (p (liftAbsentLaw Phat)) (q (liftAbsentTarget (trainingMarginal Phat))) normG normK hG hK

end Papers.GeneralFunctional.DsTargetHessianComponents
