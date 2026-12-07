module

public import Papers.GeneralFunctional.AttTargetRegularityComponents
public import Papers.GeneralFunctional.AteTargetHessianComponents

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
namespace Papers.GeneralFunctional.AttTargetHessianComponents

universe v

/-- For [the function `p` with type `(X × PUnit.{v+1}) × (Bool × Bool) → ℝ`](hyp:p), and [the function `q` with type `X × PUnit.{v+1} → ℝ`](hyp:q), and [the pair of raw training and target direction densities `d, e`](hyp:d,e), and [the object of type `X` `x`](hyp:x), [Define the ATT mixed target-slice integrand to be the first target direction times the first control-regression derivative in the second direction, plus the second target direction times the first control-regression derivative in the first direction, plus the base target density times the mixed control-regression ratio derivative](goal).

Names the original ATT target mixed integrand with both changing-target mass cross terms and the full control ratio curvature. -/
noncomputable def attTargetMixedIntegrand {X : Type*}
    (p : (X × PUnit.{v+1}) × (Bool × Bool) → ℝ) (q : X × PUnit.{v+1} → ℝ)
    (d e : RawDirection (X × PUnit.{v+1}) (Bool × Bool)) (x : X) : ℝ :=
  let z := (x,PUnit.unit)
  let n := p (z,(false,true))
  let m := p (z,(false,false))+p (z,(false,true))
  let ad := d.1 (z,(false,true))
  let bd := d.1 (z,(false,false))+d.1 (z,(false,true))
  let ae := e.1 (z,(false,true))
  let be := e.1 (z,(false,false))+e.1 (z,(false,true))
  d.2 z*((ae*m-n*be)/m^2)+e.2 z*((ad*m-n*bd)/m^2)+
    q z*((2*n*bd*be-ad*m*be-ae*m*bd)/m^3)

/-- With [nonvanishing of `p ((x, PUnit.unit), false, false) + p ((x, PUnit.unit), false, true)`](hyp:hm), [Identifies the actual original raw slice mixed derivative with the integrand wherever the control denominator is nonzero](goal). -/
lemma target_slice_second_formula {X : Type*}
    (p : (X × PUnit.{v+1}) × (Bool × Bool) → ℝ) (q : X × PUnit.{v+1} → ℝ)
    (d e : RawDirection (X × PUnit.{v+1}) (Bool × Bool)) (x : X)
    (hm : p ((x,PUnit.unit),(false,false))+p ((x,PUnit.unit),(false,true)) ≠ 0) :
    sliceTargetSecond AttOwnerSliceComponents.attTargetSlice p q d e x = attTargetMixedIntegrand p q d e x := by
  change deriv (fun s => deriv (fun t => AttOwnerSliceComponents.attTargetSlice x
    (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
      (Definitions.twoParameterDensity q d.2 e.2 s t) x).1
    (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
      (Definitions.twoParameterDensity q d.2 e.2 s t) x).2) 0) 0 = _
  simp_rw [AttTargetRegularityComponents.target_slice_two_parameter_curve]
  have hD := AteTargetRegularityComponents.weighted_affine_ratio_mixed_partial
    (p ((x,PUnit.unit),(false,true))) (p ((x,PUnit.unit),(false,false))+p ((x,PUnit.unit),(false,true)))
    (d.1 ((x,PUnit.unit),(false,true))) (d.1 ((x,PUnit.unit),(false,false))+d.1 ((x,PUnit.unit),(false,true)))
    (e.1 ((x,PUnit.unit),(false,true))) (e.1 ((x,PUnit.unit),(false,false))+e.1 ((x,PUnit.unit),(false,true)))
    (q (x,PUnit.unit)) (d.2 (x,PUnit.unit)) (e.2 (x,PUnit.unit)) 0 0 (by simpa only [zero_mul,add_zero] using hm)
  simpa only [zero_mul,add_zero,attTargetMixedIntegrand] using hD.deriv

/-- Assume [positivity `0 < l`](hyp:hl), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd), and [the almost-everywhere bounds `∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit.{v+1}), |q z| ≤ Bq`](hyp:hqB), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod (Measure.count : Measure PUnit.{v+1})) normK`)](hyp:hK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))) (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK d`)](hyp:hd), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))) (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK e`)](hyp:he). Then [Derives base-only density bounds and separate homogeneous direction caps on a fixed covariate full-measure set](goal).

The conclusion in notation is `have C := 1 + 4 * |u| + |Bq|; have Nd := rawDirectionNorm μX Measure.count Measure.count normG normK d; have Ne := rawDirectionNorm μX Measure.count Measure.count normG normK e; ∀ᵐ (x : X) ∂μX, 2 * l ≤ p ((x, PUnit.unit), false, false) + p ((x, PUnit.unit), false, true) ∧ |p ((x, PUnit.unit), false, true)| ≤ C ∧ |p ((x, PUnit.unit), false, false) + p ((x, PUnit.unit), false, true)| ≤ C ∧ |q (x, PUnit.unit)| ≤ C ∧ |d.1 ((x, PUnit.unit), false, true)| ≤ 2 * Nd ∧ |d.1 ((x, PUnit.unit), false, false) + d.1 ((x, PUnit.unit), false, true)| ≤ 2 * Nd ∧ |e.1 ((x, PUnit.unit), false, true)| ≤ 2 * Ne ∧ |e.1 ((x, PUnit.unit), false, false) + e.1 ((x, PUnit.unit), false, true)| ≤ 2 * Ne ∧ |d.2 (x, PUnit.unit)| ≤ 2 * Nd ∧ |e.2 (x, PUnit.unit)| ≤ 2 * Ne`. -/
lemma separate_target_coefficients {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u Bq : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit.{v+1})))
    (P : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool))) (Q : ProbabilityMeasure (X × PUnit.{v+1}))
    (p : (X × PUnit.{v+1}) × (Bool × Bool) → ℝ) (q : X × PUnit.{v+1} → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1})
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q)
    (hqB : ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit.{v+1}), |q z| ≤ Bq)
    (normG : SignedMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → ℝ≥0∞)
    (normK : SignedMeasure (X × PUnit.{v+1}) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit.{v+1})) normK)
    (d e : RawDirection (X × PUnit.{v+1}) (Bool × Bool))
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool)))
      (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK d)
    (he : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool)))
      (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK e) :
    let C := 1+4*|u|+|Bq|
    let Nd := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) normG normK d
    let Ne := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) normG normK e
    ∀ᵐ x ∂μX,2*l ≤ p ((x,PUnit.unit),(false,false))+p ((x,PUnit.unit),(false,true)) ∧
      |p ((x,PUnit.unit),(false,true))| ≤ C ∧
      |p ((x,PUnit.unit),(false,false))+p ((x,PUnit.unit),(false,true))| ≤ C ∧ |q (x,PUnit.unit)| ≤ C ∧
      |d.1 ((x,PUnit.unit),(false,true))| ≤ 2*Nd ∧
      |d.1 ((x,PUnit.unit),(false,false))+d.1 ((x,PUnit.unit),(false,true))| ≤ 2*Nd ∧
      |e.1 ((x,PUnit.unit),(false,true))| ≤ 2*Ne ∧
      |e.1 ((x,PUnit.unit),(false,false))+e.1 ((x,PUnit.unit),(false,true))| ≤ 2*Ne ∧
      |d.2 (x,PUnit.unit)| ≤ 2*Nd ∧ |e.2 (x,PUnit.unit)| ≤ 2*Ne := by
  obtain ⟨_hn,_hm,_had,_hbd,hgd⟩ := AttUniformNuisanceComponents.separate_coefficients μX false l u Bq hl
    model P Q p q hAd hqB normG normK hG hK d hd
  obtain ⟨_hna,_hma,_hakd,_hbkd,had⟩ := AttUniformNuisanceComponents.separate_coefficients μX true l u Bq hl
    model P Q p q hAd hqB normG normK hG hK d hd
  obtain ⟨_hne,_hme,_hae,_hbe,hge⟩ := AttUniformNuisanceComponents.separate_coefficients μX false l u Bq hl
    model P Q p q hAd hqB normG normK hG hK e he
  obtain ⟨_hnae,_hmae,_hake,_hbke,hae⟩ := AttUniformNuisanceComponents.separate_coefficients μX true l u Bq hl
    model P Q p q hAd hqB normG normK hG hK e he
  filter_upwards [Measure.ae_ae_of_ae_prod hgd,Measure.ae_ae_of_ae_prod had,
    Measure.ae_ae_of_ae_prod hge,Measure.ae_ae_of_ae_prod hae] with x hgd had hge hae
  have gd := Measure.ae_count_iff.mp hgd PUnit.unit
  have ad := Measure.ae_count_iff.mp had PUnit.unit
  have ge := Measure.ae_count_iff.mp hge PUnit.unit
  have ae := Measure.ae_count_iff.mp hae PUnit.unit
  exact ⟨gd.1,gd.2.1,gd.2.2.1,ad.2.1,gd.2.2.2.1,gd.2.2.2.2,ge.2.2.2.1,ge.2.2.2.2,
    ad.2.2.2.1,ae.2.2.2.1⟩

/-- Assume [positivity `0 < l`](hyp:hl), and [the indexed family `hAdAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (pSelected PQ.1) (qSelected PQ.2)`](hyp:hAdAll), and [the quantified bounds and implications `∀ PQ ∈ model, ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit.{v+1}), |qSelected PQ.2 z| ≤ Bq`](hyp:hqB), and [integrability of the actual raw target slice and equality of the target with its first-coordinate integral for every admissible presentation (`Assumptions.TargetSliceIntegral μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model (fun z h => h z) γ AttOwnerSliceComponents.attTargetSlice`)](hyp:hRep), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod (Measure.count : Measure PUnit.{v+1})) normK`)](hyp:hK), and [admissibility and both essential density distances lying within the anchor cap (`RegularBase μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r P Q p q`)](hyp:hBase), and [finite direction size together with a positive feasible regular segment (`LocalDirection μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r P Q p q d`)](hyp:hd), and [finite direction size together with a positive feasible regular segment (`LocalDirection μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r P Q p q e`)](hyp:he), and [a positive presented rectangle whose raw densities stay within the anchor neighborhood (`RegularRectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r P Q p q d e`)](hyp:hRect). Then [Proves absolute integrability before identifying the actual statistical target second derivative with the exact mixed-integrand integral](goal).

The conclusion in notation is `Integrable (AttTargetHessianComponents.attTargetMixedIntegrand p q d e) μX ∧ targetSecondRaw μX Measure.count Measure.count P Q (Definitions.CsTargetFunctional (fun z h => h z) γ) d e = ∫ (x : X), AttTargetHessianComponents.attTargetMixedIntegrand p q d e x ∂μX`. -/
lemma target_second_integral {X : Type*} [MeasurableSpace X]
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
    (d e : RawDirection (X × PUnit.{v+1}) (Bool × Bool))
    (hd : LocalDirection μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r P Q p q d)
    (he : LocalDirection μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r P Q p q e)
    (hRect : RegularRectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r P Q p q d e) :
    Integrable (attTargetMixedIntegrand p q d e) μX ∧
      targetSecondRaw μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) P Q
        (Definitions.CsTargetFunctional (fun z h => h z) γ) d e = ∫ x,attTargetMixedIntegrand p q d e x ∂μX := by
  have hDom := AttTargetRegularityComponents.slice_differentiation_under_integral μX l u Bq hl model pSelected qSelected
    hAdAll hqB phatRaw qhatRaw normG normK hG hK r
  have hLaw := hAdAll (P,Q) hBase.1.1
  have hqeq : q =ᵐ[μX.prod (Measure.count : Measure PUnit.{v+1})] qSelected Q :=
    (ApplicationDensityComponents.density_rn_toReal_ae _ Q q hBase.1.2.2.1).symm.trans
      (ApplicationDensityComponents.density_rn_toReal_ae _ Q (qSelected Q) hLaw.2.2.1)
  have hqRaw : ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit.{v+1}), |q z| ≤ Bq := by
    filter_upwards [hqeq,hqB (P,Q) hBase.1.1] with z hz hb
    rw [hz]
    exact hb
  have hCells := separate_target_coefficients μX l u Bq hl model P Q p q hBase.1 hqRaw normG normK hG hK d e hd.1 he.1
  have hEq : sliceTargetSecond AttOwnerSliceComponents.attTargetSlice p q d e =ᵐ[μX] attTargetMixedIntegrand p q d e := by
    filter_upwards [hCells] with x hx
    apply target_slice_second_formula p q d e x
    have hPos : 0 < p ((x,PUnit.unit),(false,false))+p ((x,PUnit.unit),(false,true)) := by linarith [hx.1]
    exact hPos.ne'
  obtain ⟨a,b,ha,hb,_hPr,B₀,B₁,B₂,_hB₀,_hB₁,hB₂,hMeas,hBounds⟩ := hDom P Q p q hBase d e hd he hRect
  have h0a : |(0 : ℝ)| ≤ a := by simpa using ha.le
  have h0b : |(0 : ℝ)| ≤ b := by simpa using hb.le
  have hM0 : AEStronglyMeasurable (sliceTargetSecond AttOwnerSliceComponents.attTargetSlice p q d e) μX :=
    (hMeas 0 0 h0a h0b).2.2
  have hBound0 : ∀ᵐ x ∂μX, ‖sliceTargetSecond AttOwnerSliceComponents.attTargetSlice p q d e x‖ ≤ B₂ x := by
    filter_upwards [hBounds] with x hx
    have h := (hx 0 0 h0a h0b).2.2.2.2
    change |sliceTargetSecond AttOwnerSliceComponents.attTargetSlice p q d e x| ≤ B₂ x at h
    simpa only [Real.norm_eq_abs] using h
  have hI : Integrable (sliceTargetSecond AttOwnerSliceComponents.attTargetSlice p q d e) μX := hB₂.mono' hM0 hBound0
  have hSecond := Case1GapComponents.target_second_as_slice_integral μX
    (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model
    phatRaw qhatRaw normG normK r (fun z h => h z) γ AttOwnerSliceComponents.attTargetSlice hRep hDom
    P Q p q d e hBase hd he hRect
  exact ⟨hI.congr hEq,hSecond.trans (integral_congr_ae hEq)⟩

/-- Assume [`l` is positive](hyp:hl); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd); [for almost every `z ∂μX.prod (Measure.count : Measure PUnit.{v+1})`, `|q z|` is at most `Bq`](hyp:hqB); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool)))`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod (Measure.count : Measure PUnit.{v+1}))`](hyp:hK); [`d` has measurable integrable component densities and finite total signed-direction size for `((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))) (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK`](hyp:hd); [`e` has measurable integrable component densities and finite total signed-direction size for `((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))) (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK`](hyp:he). Then [Bounds the original mixed integrand by a base-only constant times both original direction norms](goal). -/
lemma mixed_integrand_bound {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u Bq : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit.{v+1})))
    (P : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool))) (Q : ProbabilityMeasure (X × PUnit.{v+1}))
    (p : (X × PUnit.{v+1}) × (Bool × Bool) → ℝ) (q : X × PUnit.{v+1} → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1})
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q)
    (hqB : ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit.{v+1}), |q z| ≤ Bq)
    (normG : SignedMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → ℝ≥0∞)
    (normK : SignedMeasure (X × PUnit.{v+1}) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit.{v+1})) normK)
    (d e : RawDirection (X × PUnit.{v+1}) (Bool × Bool))
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool)))
      (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK d)
    (he : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool)))
      (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK e) :
    let C := 1+4*|u|+|Bq|
    let Nd := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) normG normK d
    let Ne := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) normG normK e
    ∀ᵐ x ∂μX, |attTargetMixedIntegrand p q d e x| ≤ (4*(4*C/(2*l)^2+4*C^2/(2*l)^3))*Nd*Ne := by
  dsimp only
  let C := 1+4*|u|+|Bq|
  let Nd := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) normG normK d
  let Ne := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) normG normK e
  have hc := separate_target_coefficients μX l u Bq hl model P Q p q hAd hqB normG normK hG hK d e hd he
  filter_upwards [hc] with x hx
  obtain ⟨hmL,hnC,hmC,hqC,hadD,hbdD,haeE,hbeE,hkdD,hkeE⟩ := hx
  have h := AteTargetHessianComponents.weighted_mixed_homogeneous_bound _ _ _ _ _ _ _ _ _
    C (2*Nd) (2*Ne) (2*l) (by positivity) hmL hnC hmC hqC hadD hbdD haeE hbeE hkdD hkeE
  change |attTargetMixedIntegrand p q d e x| ≤ _ at h
  exact h.trans_eq (by ring)

/-- Assume [positivity of `l`](hyp:hl); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool × Bool), l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd); [the almost-everywhere bounds `∀ᵐ (z : X × PUnit.{v + 1}) ∂μX.prod Measure.count, |q z| ≤ Bq`](hyp:hqB); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × PUnit.{v + 1}) × Bool × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × PUnit.{v + 1}) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm ((μX.prod Measure.count).prod Measure.count) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod Measure.count) normK`)](hyp:hK); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK a`)](hyp:ha); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK d`)](hyp:hd); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK e`)](hyp:he); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool × Bool), l ≤ h o ∧ h o ≤ u} model Pt Qt (Definitions.affineDensity p a.1 t) (Definitions.affineDensity q a.2 t)`)](hyp:hAt); [the almost-everywhere bounds `∀ᵐ (z : X × PUnit.{v + 1}) ∂μX.prod Measure.count, |Definitions.affineDensity q a.2 t z| ≤ Bq`](hyp:hqAt). Then [Bounds the integrand change between admitted affine endpoints with the time factor and all three original direction norms](goal).

In notation: `have C := 1 + 4 * |u| + |Bq|; have K1 := 2 / (2 * l) ^ 2 + 2 * C ^ 2 / (2 * l) ^ 4; have K2 := 2 / (2 * l) ^ 3 + 6 * C ^ 3 / (2 * l) ^ 6 + 4 * C / (2 * l) ^ 4; have N := rawDirectionNorm μX Measure.count Measure.count normG normK a; have Nd := rawDirectionNorm μX Measure.count Measure.count normG normK d; have Ne := rawDirectionNorm μX Measure.count Measure.count normG normK e; ∀ᵐ (x : X) ∂μX, |AttTargetHessianComponents.attTargetMixedIntegrand (Definitions.affineDensity p a.1 t) (Definitions.affineDensity q a.2 t) d e x - AttTargetHessianComponents.attTargetMixedIntegrand p q d e x| ≤ 8 * (2 * K1 + 4 * C / (2 * l) ^ 3 + C * K2) * |t| * N * Nd * Ne`. -/
lemma mixed_integrand_change_bound {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u Bq : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit.{v+1})))
    (P : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool))) (Q : ProbabilityMeasure (X × PUnit.{v+1}))
    (p : (X × PUnit.{v+1}) × (Bool × Bool) → ℝ) (q : X × PUnit.{v+1} → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1})
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q)
    (hqB : ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit.{v+1}), |q z| ≤ Bq)
    (normG : SignedMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → ℝ≥0∞)
    (normK : SignedMeasure (X × PUnit.{v+1}) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit.{v+1})) normK)
    (a d e : RawDirection (X × PUnit.{v+1}) (Bool × Bool))
    (ha : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool)))
      (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK a)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool)))
      (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK d)
    (he : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool)))
      (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK e)
    (Pt : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool))) (Qt : ProbabilityMeasure (X × PUnit.{v+1})) (t : ℝ)
    (hAt : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1})
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model Pt Qt
      (Definitions.affineDensity p a.1 t) (Definitions.affineDensity q a.2 t))
    (hqAt : ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit.{v+1}), |Definitions.affineDensity q a.2 t z| ≤ Bq) :
    let C := 1+4*|u|+|Bq|
    let K1 := 2/(2*l)^2+2*C^2/(2*l)^4
    let K2 := 2/(2*l)^3+6*C^3/(2*l)^6+4*C/(2*l)^4
    let N := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) normG normK a
    let Nd := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) normG normK d
    let Ne := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) normG normK e
    ∀ᵐ x ∂μX, |attTargetMixedIntegrand (Definitions.affineDensity p a.1 t) (Definitions.affineDensity q a.2 t) d e x-
      attTargetMixedIntegrand p q d e x| ≤
      (8*(2*K1+4*C/(2*l)^3+C*K2))*|t| *N*Nd*Ne := by
  dsimp only
  let C := 1+4*|u|+|Bq|
  let K1 := 2/(2*l)^2+2*C^2/(2*l)^4
  let K2 := 2/(2*l)^3+6*C^3/(2*l)^6+4*C/(2*l)^4
  let N := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) normG normK a
  let Nd := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) normG normK d
  let Ne := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) normG normK e
  let pt := Definitions.affineDensity p a.1 t
  let qt := Definitions.affineDensity q a.2 t
  have hBase := separate_target_coefficients μX l u Bq hl model P Q p q hAd hqB normG normK hG hK d e hd he
  have hStep := separate_target_coefficients μX l u Bq hl model Pt Qt pt qt hAt hqAt normG normK hG hK d e hd he
  have hPath := separate_target_coefficients μX l u Bq hl model P Q p q hAd hqB normG normK hG hK a d ha hd
  filter_upwards [hBase,hStep,hPath] with x hx ht hxPath
  obtain ⟨hmL,hnC,hmC,hqC,hadD,hbdD,haeE,hbeE,hkdD,hkeE⟩ := hx
  obtain ⟨hvL,huC,hvC,_hwC,_hadD,_hbdD,_haeE,_hbeE,_hkdD,_hkeE⟩ := ht
  obtain ⟨_hl,_hn,_hm,_hq,han,ham,_hdn,_hdm,hak,_hdk⟩ := hxPath
  let z := (x,PUnit.unit)
  have hNdiff : |pt (z,(false,true))-p (z,(false,true))| ≤ |t| * (2*N) := by
    have hDelta : pt (z,(false,true))-p (z,(false,true))=t*a.1 (z,(false,true)) := by
      dsimp only [pt,Definitions.affineDensity]
      ring
    rw [hDelta,abs_mul]
    exact mul_le_mul_of_nonneg_left han (abs_nonneg t)
  have hMdiff : |(pt (z,(false,false))+pt (z,(false,true)))-(p (z,(false,false))+p (z,(false,true)))| ≤ |t| * (2*N) := by
    have hDelta : (pt (z,(false,false))+pt (z,(false,true)))-(p (z,(false,false))+p (z,(false,true))) =
        t*(a.1 (z,(false,false))+a.1 (z,(false,true))) := by
      dsimp only [pt,Definitions.affineDensity]
      ring
    rw [hDelta,abs_mul]
    exact mul_le_mul_of_nonneg_left ham (abs_nonneg t)
  have hQdiff : |qt z-q z| ≤ |t| * (2*N) := by
    have hDelta : qt z-q z=t*a.2 z := by
      dsimp only [qt,Definitions.affineDensity]
      ring
    rw [hDelta,abs_mul]
    exact mul_le_mul_of_nonneg_left hak (abs_nonneg t)
  have h := AteTargetHessianComponents.weighted_mixed_change_bound
    (p (z,(false,true))) (pt (z,(false,true))) (p (z,(false,false))+p (z,(false,true)))
    (pt (z,(false,false))+pt (z,(false,true))) (q z) (qt z)
    (d.1 (z,(false,true))) (d.1 (z,(false,false))+d.1 (z,(false,true)))
    (e.1 (z,(false,true))) (e.1 (z,(false,false))+e.1 (z,(false,true))) (d.2 z) (e.2 z)
    (2*l) C (2*Nd) (2*Ne) (|t| * (2*N)) (by positivity) hmL hvL hnC huC hmC hvC hqC
    hadD hbdD haeE hbeE hkdD hkeE hNdiff hMdiff hQdiff
  change |attTargetMixedIntegrand pt qt d e x-attTargetMixedIntegrand p q d e x| ≤ _ at h
  exact h.trans_eq (by ring)

/-- Assume [positivity of `l`](hyp:hl); [the quantified bounds `∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool × Bool), l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (pSelected PQ.1) (qSelected PQ.2)`](hyp:hAdAll); [the quantified bounds `∀ PQ ∈ model, ∀ᵐ (z : X × PUnit.{v + 1}) ∂μX.prod Measure.count, |qSelected PQ.2 z| ≤ Bq`](hyp:hqB); [the target representation as the integral of conditional slice functionals (`Assumptions.TargetSliceIntegral μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool × Bool), l ≤ h o ∧ h o ≤ u} model (fun z h => h z) γ AttOwnerSliceComponents.attTargetSlice`)](hyp:hRep); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × PUnit.{v + 1}) × Bool × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × PUnit.{v + 1}) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm ((μX.prod Measure.count).prod Measure.count) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod Measure.count) normK`)](hyp:hK); [admissibility of the base laws and raw density versions in the regularity neighborhood (`RegularBase μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool × Bool), l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r P Q p q`)](hyp:hBase); [local admissibility and finite norms of the density direction (`LocalDirection μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool × Bool), l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r P Q p q d`)](hyp:hd); [local admissibility and finite norms of the density direction (`LocalDirection μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool × Bool), l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r P Q p q e`)](hyp:he); [admissibility of the two-direction regularity rectangle (`RegularRectangle μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool × Bool), l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r P Q p q d e`)](hyp:hRect). Then [Bounds the actual original target Hessian by the product of both direction norms using its genuine statistical integral representation](goal).

In notation: `have C := 1 + 4 * |u| + |Bq|; have Nd := rawDirectionNorm μX Measure.count Measure.count normG normK d; have Ne := rawDirectionNorm μX Measure.count Measure.count normG normK e; |targetSecondRaw μX Measure.count Measure.count P Q (Definitions.CsTargetFunctional (fun z h => h z) γ) d e| ≤ 4 * (4 * C / (2 * l) ^ 2 + 4 * C ^ 2 / (2 * l) ^ 3) * Nd * Ne`. -/
lemma target_hessian_norm_bound {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Bq : ℝ) (hl : 0 < l)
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
    (d e : RawDirection (X × PUnit.{v+1}) (Bool × Bool))
    (hd : LocalDirection μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r P Q p q d)
    (he : LocalDirection μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r P Q p q e)
    (hRect : RegularRectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r P Q p q d e) :
    let C := 1+4*|u|+|Bq|
    let Nd := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) normG normK d
    let Ne := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) normG normK e
    |targetSecondRaw μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) P Q
      (Definitions.CsTargetFunctional (fun z h => h z) γ) d e| ≤ (4*(4*C/(2*l)^2+4*C^2/(2*l)^3))*Nd*Ne := by
  let C := 1+4*|u|+|Bq|
  let Nd := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) normG normK d
  let Ne := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) normG normK e
  have hLaw := hAdAll (P,Q) hBase.1.1
  have hqeq : q =ᵐ[μX.prod (Measure.count : Measure PUnit.{v+1})] qSelected Q :=
    (ApplicationDensityComponents.density_rn_toReal_ae _ Q q hBase.1.2.2.1).symm.trans
      (ApplicationDensityComponents.density_rn_toReal_ae _ Q (qSelected Q) hLaw.2.2.1)
  have hqRaw : ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit.{v+1}), |q z| ≤ Bq := by
    filter_upwards [hqeq,hqB (P,Q) hBase.1.1] with z hz hb
    rw [hz]
    exact hb
  have hI := target_second_integral μX l u Bq hl model pSelected qSelected hAdAll hqB γ hRep
    phatRaw qhatRaw normG normK hG hK r P Q p q hBase d e hd he hRect
  have hBound := mixed_integrand_bound μX l u Bq hl model P Q p q hBase.1 hqRaw normG normK hG hK d e hd.1 he.1
  rw [hI.2]
  have hNorm := norm_integral_le_of_norm_le_const (μ := μX) (f := attTargetMixedIntegrand p q d e)
    (C := (4*(4*C/(2*l)^2+4*C^2/(2*l)^3))*Nd*Ne)
    (hBound.mono fun x hx => by simpa only [Real.norm_eq_abs] using hx)
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using hNorm

/-- Assume [`l` is positive](hyp:hl); [for every `PQ ∈ model`, the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (pSelected PQ.1) (qSelected PQ.2)`)](hyp:hAdAll); [for every `PQ ∈ model`, for almost every `z ∂μX.prod (Measure.count : Measure PUnit.{v+1})`, `|qSelected PQ.2 z|` is at most `Bq`](hyp:hqB); [the target equals an integrable outer integral of the designated raw slice functional for every admissible presentation (`Assumptions.TargetSliceIntegral μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model (fun z h => h z) γ AttOwnerSliceComponents.attTargetSlice`)](hyp:hRep); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool)))`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod (Measure.count : Measure PUnit.{v+1}))`](hyp:hK); [the base presentation is admissible and both density distances obey the stated neighborhood cap (`RegularBase μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r P Q p q`)](hyp:hBase); [the direction `d` has finite size and a positive feasible affine segment (`LocalDirection μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r P Q p q d`)](hyp:hd); [the direction `e` has finite size and a positive feasible affine segment (`LocalDirection μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r P Q p q e`)](hyp:he); [a positive two-sided parameter rectangle realizes admissible probability laws with literal affine densities staying within both specified anchor-distance caps (`RegularRectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r P Q p q d e`)](hyp:hRect); [`a` has measurable integrable component densities and finite total signed-direction size for `((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))) (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK`](hyp:ha); [a positive two-sided parameter rectangle realizes admissible probability laws with literal affine densities staying within both specified anchor-distance caps (`RegularRectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r Pt Qt (Definitions.affineDensity p a.1 t) (Definitions.affineDensity q a.2 t) d e`)](hyp:hRectT). Then [Bounds the actual Hessian change on the source endpoint rectangle while deriving endpoint regularity without a new premise](goal). -/
lemma target_hessian_change_bound {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Bq : ℝ) (hl : 0 < l)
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
    (d e : RawDirection (X × PUnit.{v+1}) (Bool × Bool))
    (hd : LocalDirection μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r P Q p q d)
    (he : LocalDirection μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r P Q p q e)
    (hRect : RegularRectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r P Q p q d e)
    (a : RawDirection (X × PUnit.{v+1}) (Bool × Bool))
    (ha : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool)))
      (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK a)
    (Pt : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool))) (Qt : ProbabilityMeasure (X × PUnit.{v+1})) (t : ℝ)
    (hRectT : RegularRectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw r Pt Qt
      (Definitions.affineDensity p a.1 t) (Definitions.affineDensity q a.2 t) d e) :
    let C := 1+4*|u|+|Bq|
    let K1 := 2/(2*l)^2+2*C^2/(2*l)^4
    let K2 := 2/(2*l)^3+6*C^3/(2*l)^6+4*C/(2*l)^4
    let N := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) normG normK a
    let Nd := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) normG normK d
    let Ne := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) normG normK e
    |targetSecondRaw μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) Pt Qt
      (Definitions.CsTargetFunctional (fun z h => h z) γ) d e-
      targetSecondRaw μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) P Q
      (Definitions.CsTargetFunctional (fun z h => h z) γ) d e| ≤
      (8*(2*K1+4*C/(2*l)^3+C*K2))*|t| *N*Nd*Ne := by
  let C := 1+4*|u|+|Bq|
  let K1 := 2/(2*l)^2+2*C^2/(2*l)^4
  let K2 := 2/(2*l)^3+6*C^3/(2*l)^6+4*C/(2*l)^4
  let N := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) normG normK a
  let Nd := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) normG normK d
  let Ne := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) normG normK e
  let pt := Definitions.affineDensity p a.1 t
  let qt := Definitions.affineDensity q a.2 t
  have hDirsT := Case1GapComponents.regular_rectangle_local_directions μX (Measure.count : Measure PUnit.{v+1})
    (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model
    Pt Qt phatRaw pt qhatRaw qt normG normK d e r hd.1 he.1 hRectT
  obtain ⟨ρ,hρ,hSeg⟩ := hDirsT.1.2
  have hBaseT := Case1FeasibilityComponents.regular_base_of_segment μX (Measure.count : Measure PUnit.{v+1})
    (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model
    Pt Qt phatRaw pt qhatRaw qt d r ρ hρ.le hSeg
  have hLaw := hAdAll (P,Q) hBase.1.1
  have hLawT := hAdAll (Pt,Qt) hBaseT.1.1
  have hqeq : q =ᵐ[μX.prod (Measure.count : Measure PUnit.{v+1})] qSelected Q :=
    (ApplicationDensityComponents.density_rn_toReal_ae _ Q q hBase.1.2.2.1).symm.trans
      (ApplicationDensityComponents.density_rn_toReal_ae _ Q (qSelected Q) hLaw.2.2.1)
  have hqeqT : qt =ᵐ[μX.prod (Measure.count : Measure PUnit.{v+1})] qSelected Qt :=
    (ApplicationDensityComponents.density_rn_toReal_ae _ Qt qt hBaseT.1.2.2.1).symm.trans
      (ApplicationDensityComponents.density_rn_toReal_ae _ Qt (qSelected Qt) hLawT.2.2.1)
  have hqRaw : ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit.{v+1}), |q z| ≤ Bq := by
    filter_upwards [hqeq,hqB (P,Q) hBase.1.1] with z hz hb
    rw [hz]
    exact hb
  have hqRawT : ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit.{v+1}), |qt z| ≤ Bq := by
    filter_upwards [hqeqT,hqB (Pt,Qt) hBaseT.1.1] with z hz hb
    rw [hz]
    exact hb
  have hI0 := target_second_integral μX l u Bq hl model pSelected qSelected hAdAll hqB γ hRep
    phatRaw qhatRaw normG normK hG hK r P Q p q hBase d e hd he hRect
  have hIt := target_second_integral μX l u Bq hl model pSelected qSelected hAdAll hqB γ hRep
    phatRaw qhatRaw normG normK hG hK r Pt Qt pt qt hBaseT d e hDirsT.1 hDirsT.2 hRectT
  have hBound := mixed_integrand_change_bound μX l u Bq hl model P Q p q hBase.1 hqRaw normG normK hG hK
    a d e ha hd.1 he.1 Pt Qt t hBaseT.1 hqRawT
  rw [hIt.2,hI0.2,← integral_sub hIt.1 hI0.1]
  have hNorm := norm_integral_le_of_norm_le_const (μ := μX)
    (f := fun x => attTargetMixedIntegrand pt qt d e x-attTargetMixedIntegrand p q d e x)
    (C := (8*(2*K1+4*C/(2*l)^3+C*K2))*|t| *N*Nd*Ne)
    (hBound.mono fun x hx => by simpa only [Real.norm_eq_abs] using hx)
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using hNorm

/-- With [strict positivity of `l`](hyp:hl); [for every `PQ ∈ model`, membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool × Bool), l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (pSelected PQ.1) (qSelected PQ.2)`](hyp:hAdAll); [for every `PQ ∈ model`, for almost every `z` under `μX.prod Measure.count`, the bound `|qSelected PQ.2 z| ≤ Bq`](hyp:hqB); [absolute integrability of the raw slice integrand and equality of its integral with the actual target at every admissible presentation for `μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool × Bool), l ≤ h o ∧ h o ≤ u} model (fun z h => h z) γ AttOwnerSliceComponents.attTargetSlice`](hyp:hRep); [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `((μX.prod Measure.count).prod Measure.count) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod Measure.count) normK`](hyp:hK), [Proves both complete original target Hessian clauses with shared positive base-only constants before all regularity radii and windows](goal). -/
lemma target_hessian_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Bq : ℝ) (hl : 0 < l)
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
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit.{v+1})) normK) :
    ∃ Lχ₂ Lχ₃ : ℝ,0 < Lχ₂ ∧ 0 < Lχ₃ ∧ ∀ r ct : ℝ,
      Assumptions.TargetHessianBounds μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
        {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK
        (Definitions.CsTargetFunctional (fun z h => h z) γ) r ct Lχ₂ Lχ₃ := by
  let C := 1+4*|u|+|Bq|
  let K1 := 2/(2*l)^2+2*C^2/(2*l)^4
  let K2 := 2/(2*l)^3+6*C^3/(2*l)^6+4*C/(2*l)^4
  let H2 := 4*(4*C/(2*l)^2+4*C^2/(2*l)^3)
  let H3 := 8*(2*K1+4*C/(2*l)^3+C*K2)
  let Lχ₂ := 1+H2
  let Lχ₃ := 1+H3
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
    have h := target_hessian_norm_bound μX l u Bq hl model pSelected qSelected hAdAll hqB γ hRep
      phatRaw qhatRaw normG normK hG hK r P Q p q hBase d e hd he hRect
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH2le ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
  · intro a d e ρ t hDomain hd he hRect
    dsimp only
    intro hRectT
    have h := target_hessian_change_bound μX l u Bq hl model pSelected qSelected hAdAll hqB γ hRep
      phatRaw qhatRaw normG normK hG hK r P Q p q hBase d e hd he hRect a hDomain.1.1
      (signedPathLaw P (((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))).withDensityᵥ a.1) t)
      (signedPathLaw Q ((μX.prod (Measure.count : Measure PUnit.{v+1})).withDensityᵥ a.2) t) t hRectT
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH3le (abs_nonneg t))
        ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)

/-- With [`phat` representing the density of `Phat` relative to `(μX.prod Measure.count)`](hyp:hAnchor); [strict positivity of `l`](hyp:hl); [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `((μX.prod absentReference).prod Measure.count) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod absentReference) normK`](hyp:hK), [Derives the full original ATT target Hessian bounds on the unchanged full model and selectors with the entire admitted path domain retained](goal). -/
lemma concrete_att_target_hessian_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hAnchor : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat phat)
    (rModel l u : ℝ) (hl : 0 < l)
    (normG : SignedMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → ℝ≥0∞)
    (normK : SignedMeasure (X × PUnit.{v+1}) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod absentReference).prod (Measure.count : Measure (Bool × Bool))) normG)
    (hK : IsDirectionNorm (μX.prod absentReference) normK) :
    let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) phat rModel l u) attTargetLaw
    let p := absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) Phat phat
    let q := applicationDensity (μX.prod absentReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma attGammaSlice (p P)
    let χ := Definitions.CsTargetFunctional (fun z h => h z) γ
    ∃ Lχ₂ Lχ₃ : ℝ,0 < Lχ₂ ∧ 0 < Lχ₃ ∧ ∀ r ct : ℝ,
      Assumptions.TargetHessianBounds μX absentReference (Measure.count : Measure (Bool × Bool))
        {h | ∀ o, l ≤ h o ∧ h o ≤ u} model (p (liftAbsentLaw Phat)) (q (liftAbsentTarget (attTargetLaw Phat)))
          normG normK χ r ct Lχ₂ Lχ₃ := by
  dsimp only
  let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
    (fun _ => True) phat rModel l u) attTargetLaw
  let p := absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) Phat phat
  let q := applicationDensity (μX.prod absentReference) (fun _ => True)
  have hAdAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1})
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (p PQ.1) (q PQ.2) := by
    intro PQ hPQ
    exact AttPresentationComponents.att_lifted_candidate_admissible μX Phat phat hAnchor rModel l u hl PQ.1 PQ.2 hPQ
  have hqB : ∀ PQ ∈ model, ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit.{v+1}), |q PQ.2 z| ≤ u/l := by
    intro PQ hPQ
    filter_upwards [AttScoreComponents.full_model_target_bounds μX phat rModel l u hl PQ.1 PQ.2 hPQ] with z hz
    change |applicationDensity (μX.prod absentReference) (fun _ => True) PQ.2 z| ≤ u/l
    rw [abs_of_nonneg (by linarith [hz.1])]
    exact hz.2
  have hRep := (AttOwnerSliceComponents.concrete_att_owner_slices_and_target μX Phat phat hAnchor rModel l u hl).2.2
  exact target_hessian_bounds μX l u (u/l) hl model p q hAdAll hqB _ hRep _ _ normG normK hG hK

end Papers.GeneralFunctional.AttTargetHessianComponents
