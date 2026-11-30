module
public import Papers.GeneralFunctional.Helpers.ExampleReadings
public import Papers.GeneralFunctional.EqdAnchorComponents
public import Papers.GeneralFunctional.EqdImplicitComponents
public import Papers.GeneralFunctional.ApplicationDensityComponents
public import Papers.GeneralFunctional.DensityPresentationComponents
public section

set_option autoImplicit false
open MeasureTheory
namespace Papers.GeneralFunctional.SuppliedEqdQuantileComponents

/-- Assume [positivity `0 < l`](hyp:hl), and [positivity `0 < u`](hyp:hu), and [positivity `0 < q ∧ q < 1`](hyp:hq), and [twice within-differentiable treatment sections and once within-differentiable outcome sections at all physical points (`Assumptions.EqdDensityDifferentiability p`)](hyp:hc), and [the pointwise lower and upper density bounds throughout every physical treatment-outcome square (`Assumptions.Bk8 p l u`)](hyp:hPointwise). Then [The boundary-separation conclusion holds for the supplied density itself under its explicit pointwise presentation bounds](goal).

The conclusion in notation is `l * q / (2 * u) ≤ eqdQuantileRaw p q (x, t) ∧ eqdQuantileRaw p q (x, t) ≤ 1 - l * (1 - q) / (2 * u)`. -/
lemma supplied_density_quantile_bound {X : Type*} [MeasurableSpace X]
    (p : (X × ℝ) × ℝ → ℝ) (l u q : ℝ)
    (hl : 0 < l) (hu : 0 < u) (hq : 0 < q ∧ q < 1)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hPointwise : Assumptions.Bk8 p l u) :
    ∀ x t,t ∈ Set.Icc (0 : ℝ) 1 →
      l*q/(2*u) ≤ eqdQuantileRaw p q (x,t) ∧
        eqdQuantileRaw p q (x,t) ≤ 1-l*(1-q)/(2*u) := by
  intro x t ht
  have hContinuous : ContinuousOn (fun y => p ((x,t),y)) (Set.Icc (0 : ℝ) 1) :=
    fun y hy => (hc.2 x t ht y hy).continuousWithinAt
  simpa only [eqdQuantileRaw,eqdMarginal] using
    EqdAnchorComponents.positive_density_quantile_bounds hContinuous l u hl hu
      (fun y hy => hPointwise x t y ht hy) q hq

end Papers.GeneralFunctional.SuppliedEqdQuantileComponents

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.SuppliedEqdQuantileComponents

/-- Assume [`p` has the specified mixed treatment orders zero to one and outcome orders zero to three, with continuous uniformly bounded mixed sections and the required genuine within derivatives](hyp:hm). Then [The original mixed-section bound supplies a finite derivative envelope for the supplied density; it need not equal the separately stated essential budget](goal). -/
lemma supplied_treatment_derivative_envelope {X : Type*}
    (p : (X × ℝ) × ℝ → ℝ) (hm : Assumptions.EqdDensityMixedDerivatives p) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ x t,t ∈ Set.Icc (0 : ℝ) 1 → ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |derivWithin (fun v => p ((x,v),y)) (Set.Icc 0 1) t| ≤ C := by
  obtain ⟨C,hC⟩ := hm (1 : Fin 2) (0 : Fin 4)
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro x t ht y hy
  simpa only [Fin.val_one,Fin.val_zero,iteratedDerivWithin_one,iteratedDerivWithin_zero] using
    ((hC x).2.2 t ht y hy).trans (le_max_left C 0)

/-- With [strict positivity of `l`](hyp:hl); [strict positivity of `q` and the strict bound `q < 1`](hyp:hq); [first and second within-differentiability of physical treatment sections and first within-differentiability of physical outcome sections for `p`](hyp:hc); [joint continuity and uniform bounds for treatment orders zero and one and outcome orders zero through three, with the specified successive within-derivative identities for `p`](hyp:hm); [lower and upper pointwise bounds on the chosen density over every physical treatment-outcome square, including exceptional covariate fibres for `p l u`](hyp:hPointwise), [The exact original coordinate derivative formula holds for the same supplied physical density, including the interval's one-sided endpoint convention](goal). -/
lemma supplied_density_quantile_coordinate_derivative {X : Type*} [MeasurableSpace X]
    (p : (X × ℝ) × ℝ → ℝ) (l u q : ℝ) (hl : 0 < l) (hq : 0 < q ∧ q < 1)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hm : Assumptions.EqdDensityMixedDerivatives p)
    (hPointwise : Assumptions.Bk8 p l u) :
    ∀ x t,t ∈ Set.Icc (0 : ℝ) 1 →
      let yq := eqdQuantileRaw p q (x,t)
      let dg := -(∫ y in (0 : ℝ)..yq,derivWithin (fun s => p ((x,s),y)) (Set.Icc 0 1) t)/p ((x,t),yq) +
        q*(∫ y in (0 : ℝ)..1,derivWithin (fun s => p ((x,s),y)) (Set.Icc 0 1) t)/p ((x,t),yq)
      HasDerivWithinAt (fun s => eqdQuantileRaw p q (x,s)) dg (Set.Icc 0 1) t := by
  obtain ⟨C,hC,hDx⟩ := supplied_treatment_derivative_envelope p hm
  intro x t ht
  let f : ℝ × ℝ → ℝ := fun z => p ((x,z.1),z.2)
  have hF := (EqdAnchorComponents.mixed_basic_continuity p hm x).1
  have hImplicit := EqdImplicitComponents.density_quantile_derivative f hF
    (EqdAnchorComponents.smooth_sections p hc hm x).1 l C hl hC
    (fun s hs y hy => (hPointwise x s y hs hy).1) (hDx x) q hq
  have h := (hImplicit t ht).1
  let yq := eqdQuantileRaw p q (x,t)
  let A := ∫ y in (0 : ℝ)..yq,derivWithin (fun s => p ((x,s),y)) (Set.Icc 0 1) t
  let B := ∫ y in (0 : ℝ)..1,derivWithin (fun s => p ((x,s),y)) (Set.Icc 0 1) t
  let D := p ((x,t),yq)
  change HasDerivWithinAt (fun s => eqdQuantileRaw p q (x,s)) ((q*B-A)/D) (Set.Icc 0 1) t at h
  have hAlg : (q*B-A)/D = -A/D+q*B/D := by ring
  rw [hAlg] at h
  exact h

/-- With [joint continuity and uniform bounds for treatment orders zero and one and outcome orders zero through three, with the specified successive within-derivative identities for `p`](hyp:hm); [positive budgets bounding the first treatment, first outcome and second outcome within-derivatives almost everywhere for `μX p CX CY₁ CY₂`](hyp:hd), [The original joint essential derivative budget extends across the continuous physical square on almost every remaining-coordinate fibre, without controlling null outer fibres](goal). -/
lemma supplied_treatment_budget_on_ae_fibres {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × ℝ → ℝ)
    (CX CY₁ CY₂ : ℝ) (hm : Assumptions.EqdDensityMixedDerivatives p)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂) :
    ∀ᵐ x ∂μX,∀ t ∈ Set.Icc (0 : ℝ) 1,∀ y ∈ Set.Icc (0 : ℝ) 1,
      |derivWithin (fun s => p ((x,s),y)) (Set.Icc 0 1) t| ≤ CX := by
  have : SigmaFinite intervalReference := by dsimp only [intervalReference]; infer_instance
  have hNested := Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod hd.2.2.2)
  filter_upwards [hNested] with x hx
  have hBudget : ∀ᵐ t ∂intervalReference,∀ᵐ y ∂intervalReference,
      -CX ≤ derivWithin (fun s => p ((x,s),y)) (Set.Icc 0 1) t ∧
      derivWithin (fun s => p ((x,s),y)) (Set.Icc 0 1) t ≤ CX :=
    hx.mono fun t ht => ht.mono fun y hy => abs_le.mp hy.1
  have hPlane := (EqdAnchorComponents.mixed_basic_continuity p hm x).2.1
  have hAll := EqdAnchorComponents.nested_interval_ae_bounds hPlane (-CX) CX hBudget
  intro t ht y hy
  exact abs_le.mpr (hAll t ht y hy)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint supplied_quantile_derivative_essential_bound in SuppliedEqdQuantileComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [positivity of `l`](hyp:hl); [the numerical bounds `0 < q ∧ q < 1`](hyp:hq); [the EQD density differentiability requirements (`Assumptions.EqdDensityDifferentiability p`)](hyp:hc); [existence, continuity, and bounds of the EQD mixed density derivatives (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hm); [the EQD density derivative bounds (`Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂`)](hyp:hd); [pointwise lower and upper bounds on the designated anchor density throughout the physical dose-outcome square (`Assumptions.Bk8 p l u`)](hyp:hPointwise). Then [The actual within-coordinate derivative of the certified quantile obeys the original essential-supremum bound under the same product reference](goal).

In notation: `eLpNorm (fun z => derivWithin (fun s => eqdQuantileRaw p q (z.1, s)) (Set.Icc 0 1) z.2) ⊤ (μX.prod intervalReference) ≤ ENNReal.ofReal (2 * CX / l)`. -/
lemma supplied_quantile_derivative_essential_bound {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hl : 0 < l) (hq : 0 < q ∧ q < 1)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hm : Assumptions.EqdDensityMixedDerivatives p)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hPointwise : Assumptions.Bk8 p l u) :
    eLpNorm (fun z : X × ℝ => derivWithin (fun s => eqdQuantileRaw p q (z.1,s))
      (Set.Icc 0 1) z.2) ⊤ (μX.prod intervalReference) ≤ ENNReal.ofReal (2*CX/l) := by
  have : SigmaFinite intervalReference := by dsimp only [intervalReference]; infer_instance
  have hOuter := supplied_treatment_budget_on_ae_fibres μX p CX CY₁ CY₂ hm hd
  have hPulled := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae hOuter
  have hTime : ∀ᵐ t ∂intervalReference,t ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [intervalReference]
    exact ae_restrict_mem measurableSet_Icc
  have hPhysical := (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).ae hTime
  have hBound : ∀ᵐ z : X × ℝ ∂μX.prod intervalReference,
      ‖derivWithin (fun s => eqdQuantileRaw p q (z.1,s)) (Set.Icc 0 1) z.2‖ ≤ 2*CX/l := by
    filter_upwards [hPulled,hPhysical] with z hz ht
    let f : ℝ × ℝ → ℝ := fun ty => p ((z.1,ty.1),ty.2)
    have hImplicit := EqdImplicitComponents.density_quantile_derivative f
      (EqdAnchorComponents.mixed_basic_continuity p hm z.1).1
      (EqdAnchorComponents.smooth_sections p hc hm z.1).1 l CX hl hd.1.le
      (fun t htt y hy => (hPointwise z.1 t y htt hy).1) hz q hq
    let yq := eqdQuantileRaw p q (z.1,z.2)
    let D := (q*(∫ y in (0 : ℝ)..1,derivWithin (fun s => p ((z.1,s),y)) (Set.Icc 0 1) z.2)-
      (∫ y in (0 : ℝ)..yq,derivWithin (fun s => p ((z.1,s),y)) (Set.Icc 0 1) z.2))/p ((z.1,z.2),yq)
    have hWithin : HasDerivWithinAt (fun s => eqdQuantileRaw p q (z.1,s)) D (Set.Icc 0 1) z.2 :=
      (hImplicit z.2 ht).1
    have hD : |D| ≤ 2*CX/l := (hImplicit z.2 ht).2
    rw [Real.norm_eq_abs,hWithin.derivWithin (uniqueDiffOn_Icc_zero_one _ ht)]
    exact hD
  simpa using (eLpNorm_le_of_ae_bound (p := (⊤ : ENNReal)) hBound)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint supplied_quantile_derivative_reading in SuppliedEqdQuantileComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [positivity `0 < l`](hyp:hl), and [positivity `0 < q ∧ q < 1`](hyp:hq), and [twice within-differentiable treatment sections and once within-differentiable outcome sections at all physical points (`Assumptions.EqdDensityDifferentiability p`)](hyp:hc), and [existence of outcome derivatives through order three and treatment derivatives of those sections, with joint physical-section continuity and uniform bounds for treatment order below two and outcome order below four (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hm), and [the pointwise lower and upper density bounds throughout every physical treatment-outcome square (`Assumptions.Bk8 p l u`)](hyp:hPointwise). Then [The same supplied quantile has its ordinary interior derivative and the declared one-sided boundary derivatives](goal).

The conclusion in notation is `Assumptions.NewPin62 (eqdQuantileRaw p q) fun z => derivWithin (fun s => eqdQuantileRaw p q (z.1, s)) (Set.Icc 0 1) z.2`. -/
lemma supplied_quantile_derivative_reading {X : Type*} [MeasurableSpace X]
    (p : (X × ℝ) × ℝ → ℝ) (l u q : ℝ) (hl : 0 < l) (hq : 0 < q ∧ q < 1)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hm : Assumptions.EqdDensityMixedDerivatives p)
    (hPointwise : Assumptions.Bk8 p l u) :
    Assumptions.NewPin62 (eqdQuantileRaw p q)
      (fun z => derivWithin (fun s => eqdQuantileRaw p q (z.1,s)) (Set.Icc 0 1) z.2) := by
  intro x t ht
  have h := supplied_density_quantile_coordinate_derivative p l u q hl hq hc hm hPointwise x t ht
  have hWithin := h.congr_deriv (h.derivWithin (uniqueDiffOn_Icc_zero_one t ht)).symm
  refine ⟨hWithin,?_⟩
  intro hInt
  exact hWithin.hasDerivAt (Icc_mem_nhds hInt.1 hInt.2)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint supplied_quantile_derivative_bound_under_dominated_measure in SuppliedEqdQuantileComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [`l` is positive](hyp:hl); [`q` is positive and `q` is strictly less than `1`](hyp:hq); [`p` has two genuine treatment derivatives and one genuine outcome derivative within the closed unit intervals](hyp:hc); [`p` has the specified mixed treatment orders zero to one and outcome orders zero to three, with continuous uniformly bounded mixed sections and the required genuine within derivatives](hyp:hm); [the positive budgets `CX CY₁ CY₂` bound the treatment, first outcome, and second outcome derivatives of `p` almost everywhere under the reference based on `μX`](hyp:hd); [the raw anchor density lies pointwise between its lower and upper constants at every covariate and physical treatment-outcome pair (`Assumptions.Bk8 p l u`)](hyp:hPointwise); [`ν` is absolutely continuous with respect to `μX.prod intervalReference`](hyp:hν). Then [The same essential derivative budget holds under every covariate measure absolutely continuous with respect to the original reference](goal). -/
lemma supplied_quantile_derivative_bound_under_dominated_measure {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hl : 0 < l) (hq : 0 < q ∧ q < 1)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hm : Assumptions.EqdDensityMixedDerivatives p)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hPointwise : Assumptions.Bk8 p l u)
    (ν : Measure (X × ℝ)) (hν : ν ≪ μX.prod intervalReference) :
    eLpNorm (fun z : X × ℝ => derivWithin (fun s => eqdQuantileRaw p q (z.1,s))
      (Set.Icc 0 1) z.2) ⊤ ν ≤ ENNReal.ofReal (2*CX/l) := by
  have : SigmaFinite intervalReference := by dsimp only [intervalReference]; infer_instance
  have hOuter := supplied_treatment_budget_on_ae_fibres μX p CX CY₁ CY₂ hm hd
  have hPulled := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae hOuter
  have hTime : ∀ᵐ t ∂intervalReference,t ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [intervalReference]
    exact ae_restrict_mem measurableSet_Icc
  have hPhysical := (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).ae hTime
  have hBound : ∀ᵐ z : X × ℝ ∂μX.prod intervalReference,
      ‖derivWithin (fun s => eqdQuantileRaw p q (z.1,s)) (Set.Icc 0 1) z.2‖ ≤ 2*CX/l := by
    filter_upwards [hPulled,hPhysical] with z hz ht
    let f : ℝ × ℝ → ℝ := fun ty => p ((z.1,ty.1),ty.2)
    have hImplicit := EqdImplicitComponents.density_quantile_derivative f
      (EqdAnchorComponents.mixed_basic_continuity p hm z.1).1
      (EqdAnchorComponents.smooth_sections p hc hm z.1).1 l CX hl hd.1.le
      (fun t htt y hy => (hPointwise z.1 t y htt hy).1) hz q hq
    let yq := eqdQuantileRaw p q (z.1,z.2)
    let D := (q*(∫ y in (0 : ℝ)..1,derivWithin (fun s => p ((z.1,s),y)) (Set.Icc 0 1) z.2)-
      (∫ y in (0 : ℝ)..yq,derivWithin (fun s => p ((z.1,s),y)) (Set.Icc 0 1) z.2))/p ((z.1,z.2),yq)
    have hWithin : HasDerivWithinAt (fun s => eqdQuantileRaw p q (z.1,s)) D (Set.Icc 0 1) z.2 :=
      (hImplicit z.2 ht).1
    have hD : |D| ≤ 2*CX/l := (hImplicit z.2 ht).2
    rw [Real.norm_eq_abs,hWithin.derivWithin (uniqueDiffOn_Icc_zero_one _ ht)]
    exact hD
  simpa using (eLpNorm_le_of_ae_bound (p := (⊤ : ENNReal)) (hBound.filter_mono hν.ae_le))


end Papers.GeneralFunctional.SuppliedEqdQuantileComponents

set_option autoImplicit false
open MeasureTheory
namespace Papers.GeneralFunctional.SuppliedEqdQuantileComponents

/-- Assume [`p` represents the density of `P` relative to `((μX.prod intervalReference).prod intervalReference)`](hyp:hp); [`p'` represents the density of `P` relative to `((μX.prod intervalReference).prod intervalReference)`](hyp:hp'). Then [Two represented densities of the same law give the same conditional quantile class under the original covariate reference, without pointwise identification](goal). -/
lemma same_law_quantile_class {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (P : ProbabilityMeasure ((X × ℝ) × ℝ))
    (p p' : (X × ℝ) × ℝ → ℝ) (q : ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hp' : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p') :
    eqdQuantileRaw p q =ᵐ[μX.prod intervalReference] eqdQuantileRaw p' q := by
  have hDensity : p =ᵐ[(μX.prod intervalReference).prod intervalReference] p' := by
    apply (DensityPresentationComponents.represented_density_integrable _ P p hp).ae_eq_of_withDensityᵥ_eq
      (DensityPresentationComponents.represented_density_integrable _ P p' hp')
    rw [DensityPresentationComponents.represented_density_signed _ P p hp,
      DensityPresentationComponents.represented_density_signed _ P p' hp']
  exact ApplicationDensityComponents.eqd_quantile_ae μX p p' q hDensity

end Papers.GeneralFunctional.SuppliedEqdQuantileComponents
namespace Papers.GeneralFunctional.SuppliedEqdQuantileComponents
open MeasureTheory
open scoped ENNReal NNReal Topology
/-- Assume [positivity of `l`](hyp:hl); [positivity of `CX`](hyp:hCX); [the numerical bounds `0 < q ∧ q < 1`](hyp:hq); [existence, continuity, and bounds of the EQD mixed density derivatives (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hm); [pointwise lower and upper bounds on the designated anchor density throughout the physical dose-outcome square (`Assumptions.Bk8 p l u`)](hyp:hBox); [the EQD smooth-density domain with its lower, upper, and derivative budgets (`EqdSmoothDomain l u (CX / 2) (CY₁ / 2) (CY₂ / 2) p`)](hyp:hJet). Then [The actual conditional quantile has the indicated within-dose derivative given by its differentiated prefix and full-mass integrals divided by its density at the quantile, with absolute value at most 2CX/l](goal).

One supplied certified physical density has the original coordinate formula and pointwise budget.

In notation: `have yq := eqdQuantileRaw p q (x, t); have dg := (-∫ (y : ℝ) in 0..yq, derivWithin (fun s => p ((x, s), y)) (Set.Icc 0 1) t) / p ((x, t), yq) + (q * ∫ (y : ℝ) in 0..1, derivWithin (fun s => p ((x, s), y)) (Set.Icc 0 1) t) / p ((x, t), yq); HasDerivWithinAt (fun s => eqdQuantileRaw p q (x, s)) dg (Set.Icc 0 1) t ∧ |dg| ≤ 2 * CX / l`. -/
lemma supplied_certified_quantile_derivative_pointwise {X : Type*} [MeasurableSpace X]
    (p : (X × ℝ) × ℝ → ℝ) (l u CX CY₁ CY₂ q : ℝ)
    (hl : 0 < l) (hCX : 0 < CX) (hq : 0 < q ∧ q < 1)
    (hm : Assumptions.EqdDensityMixedDerivatives p)
    (hBox : Assumptions.Bk8 p l u)
    (hJet : EqdSmoothDomain l u (CX/2) (CY₁/2) (CY₂/2) p) :
    ∀ x t,t ∈ Set.Icc (0 : ℝ) 1 →
      let yq := eqdQuantileRaw p q (x,t)
      let dg := -(∫ y in (0 : ℝ)..yq,derivWithin (fun s => p ((x,s),y)) (Set.Icc 0 1) t)/p ((x,t),yq) +
        q*(∫ y in (0 : ℝ)..1,derivWithin (fun s => p ((x,s),y)) (Set.Icc 0 1) t)/p ((x,t),yq)
      HasDerivWithinAt (fun s => eqdQuantileRaw p q (x,s)) dg (Set.Icc 0 1) t ∧ |dg| ≤ 2*CX/l := by
  intro x t ht
  let f : ℝ × ℝ → ℝ := fun z => p ((x,z.1),z.2)
  have hDX : ∀ s ∈ Set.Icc (0 : ℝ) 1,∀ y ∈ Set.Icc (0 : ℝ) 1,
      |derivWithin (fun v => f (v,y)) (Set.Icc 0 1) s| ≤ CX := by
    intro s hs y hy
    simpa only [show 2*(CX/2)=CX by ring] using ((hJet x).2.2 s hs y hy).2.2.1
  have hh := EqdImplicitComponents.density_quantile_derivative f
    (EqdAnchorComponents.mixed_basic_continuity p hm x).1 (hJet x).1 l CX hl hCX.le
    (fun s hs y hy => (hBox x s y hs hy).1) hDX q hq
  have h := hh t ht
  let yq := eqdQuantileRaw p q (x,t)
  let A := ∫ y in (0 : ℝ)..yq,derivWithin (fun s => p ((x,s),y)) (Set.Icc 0 1) t
  let B := ∫ y in (0 : ℝ)..1,derivWithin (fun s => p ((x,s),y)) (Set.Icc 0 1) t
  let D := p ((x,t),yq)
  change HasDerivWithinAt (fun s => eqdQuantileRaw p q (x,s)) ((q*B-A)/D) (Set.Icc 0 1) t ∧ |(q*B-A)/D| ≤ 2*CX/l at h
  have hAlg : (q*B-A)/D = -A/D+q*B/D := by ring
  rw [hAlg] at h
  exact h


end Papers.GeneralFunctional.SuppliedEqdQuantileComponents
