module
public import Papers.GeneralFunctional.WadOwnerComponents
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.WadPhysicalSliceComponents

/-- Assume [the function `ω` of type `ℝ → ℝ`](hyp:ω); [the evaluation point `x`](hyp:x); [the function `h` of type `ℝ × Bool → ℝ`](hyp:h); [the function `k` of type `ℝ → ℝ`](hyp:k). Then [Retains the physical target-density section in the original WAD target-slice formula](goal). -/
noncomputable def wadTargetSlice {X : Type*} (ω : ℝ → ℝ) (x : X)
    (h : ℝ × Bool → ℝ) (k : ℝ → ℝ) : ℝ :=
  (∫ d, k d ∂intervalReference)*(∫ d in (0 : ℝ)..1,-derivWithin ω (Set.Icc 0 1) d*continuousGammaSlice x h d)

/-- Assume [measurability (`Measurable p`)](hyp:hp); [positivity of `l`](hyp:hl); [continuous differentiability of the weight on the unit interval, unit-interval density normalization, and zero endpoint values (`WadWeight ω`)](hyp:hω); [almost-everywhere fibre membership `∀ᵐ (x : X) ∂μX, (fun dy => p ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd`](hyp:hSlice). Then [The actual raw WAD linear integral is measurable and uniformly bounded on the original full-measure smooth covariate fibres](goal).

In notation: `(Measurable fun x => wadLinearMap ω (x, 0) (Definitions.selectedGamma continuousGammaSlice p)) ∧ ∃ B, 0 < B ∧ ∀ᵐ (x : X) ∂μX, |wadLinearMap ω (x, 0) (Definitions.selectedGamma continuousGammaSlice p)| ≤ B`. -/
lemma raw_linear_data {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × Bool → ℝ) (hp : Measurable p)
    (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (hSlice : ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) :
    Measurable (fun x => wadLinearMap ω (x,(0 : ℝ)) (Definitions.selectedGamma continuousGammaSlice p)) ∧
    ∃ B : ℝ,0 < B ∧ ∀ᵐ x ∂μX,|wadLinearMap ω (x,(0 : ℝ)) (Definitions.selectedGamma continuousGammaSlice p)| ≤ B := by
  refine ⟨WadTargetComponents.linear_integral_measurable _ (WadTargetComponents.regression_measurable p hp) ω hω,?_⟩
  obtain ⟨B,hB,hWeight⟩ := WadTargetComponents.weight_derivative_bound ω hω
  refine ⟨B,hB,?_⟩
  filter_upwards [hSlice] with x hx
  exact WadTargetComponents.linear_integral_bound _ ω B hB.le hWeight
    (fun d hd => WadSliceComponents.gamma_slice_range x _ l u Cd hl hx d hd)

/-- Assume [measurability of `p`](hyp:hp), and [the density representation `RepresentsDensity (μX.prod intervalReference) Q q`](hyp:hq), and [positivity `0 < l`](hyp:hl), and [C1 regularity on the closed unit interval, unit-interval density normalization, and zero values at both endpoints (`WadWeight ω`)](hyp:hω), and [the almost-everywhere identities `∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd`](hyp:hSlice). Then [Absolute integrability precedes Fubini in the physical target-density slice identity for every original smooth raw presentation](goal).

The conclusion in notation is `Integrable (fun x => WadPhysicalSliceComponents.wadTargetSlice ω x (Definitions.ConditionalDensitySlices p q x).1 (Definitions.ConditionalDensitySlices p q x).2) μX ∧ ∫ (z : X × ℝ), wadLinearMap ω z (Definitions.selectedGamma continuousGammaSlice p) ∂↑Q = ∫ (x : X), WadPhysicalSliceComponents.wadTargetSlice ω x (Definitions.ConditionalDensitySlices p q x).1 (Definitions.ConditionalDensitySlices p q x).2 ∂μX`. -/
lemma target_slice_integral_formula {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ) (hp : Measurable p)
    (hq : RepresentsDensity (μX.prod intervalReference) Q q)
    (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (hSlice : ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) :
    Integrable (fun x => wadTargetSlice ω x (Definitions.ConditionalDensitySlices p q x).1
      (Definitions.ConditionalDensitySlices p q x).2) μX ∧
    (∫ z,wadLinearMap ω z (Definitions.selectedGamma continuousGammaSlice p) ∂(Q : Measure (X × ℝ)))=
      ∫ x,wadTargetSlice ω x (Definitions.ConditionalDensitySlices p q x).1
        (Definitions.ConditionalDensitySlices p q x).2 ∂μX := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  obtain ⟨hm,B,hB,hBound⟩ := raw_linear_data μX p hp l u Cd hl ω hω hSlice
  have hqI := DensityPresentationComponents.represented_density_integrable (μX.prod intervalReference) Q q hq
  have hb := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae hBound
  have hW : Integrable (fun z : X × ℝ => wadLinearMap ω z (Definitions.selectedGamma continuousGammaSlice p)*q z)
      (μX.prod intervalReference) :=
    hqI.bdd_mul (hm.comp measurable_fst).aestronglyMeasurable
      (hb.mono fun z hz => by simpa only [Real.norm_eq_abs,wadLinearMap] using hz)
  have hFormula (x : X) :
      (∫ d,wadLinearMap ω (x,d) (Definitions.selectedGamma continuousGammaSlice p)*q (x,d) ∂intervalReference)=
      wadTargetSlice ω x (Definitions.ConditionalDensitySlices p q x).1
        (Definitions.ConditionalDensitySlices p q x).2 := by
    change (∫ d,(∫ v in (0 : ℝ)..1,-derivWithin ω (Set.Icc 0 1) v*continuousRegression p x v)*q (x,d) ∂intervalReference)=_
    rw [integral_const_mul]
    exact mul_comm _ _
  constructor
  · exact hW.integral_prod_left.congr (ae_of_all _ hFormula)
  · rw [GeneralUpperBiasComponents.represented_integral _ Q q _ hq,integral_prod _ hW]
    exact integral_congr_ae (ae_of_all _ hFormula)

/-- Assume [`f` equals `g` almost everywhere under `μX.prod intervalReference`](hyp:hfg). Then [Reference-almost-everywhere nuisance equality preserves the actual nonlocal WAD integral on almost every covariate fibre](goal). -/
lemma linear_map_congr_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (ω : ℝ → ℝ) (f g : X × ℝ → ℝ)
    (hfg : f =ᵐ[μX.prod intervalReference] g) :
    ∀ᵐ x ∂μX,∀ d : ℝ,wadLinearMap ω (x,d) f=wadLinearMap ω (x,d) g := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  filter_upwards [Measure.ae_ae_of_ae_prod hfg] with x hx
  intro d
  apply ApplicationDensityComponents.interval_integral_eq_of_interval_ae _ 1 (by norm_num)
  exact hx.mono fun v hv => congrArg (fun a : ℝ => -derivWithin ω (Set.Icc 0 1) v*a) hv

/-- With [strict positivity of `l`](hyp:hl); [a C1 probability-density weight on the unit interval that vanishes at both endpoints for `ω`](hyp:hω); [for every `PQ ∈ model`, membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μX intervalReference Measure.count (wadSliceClass l u Cd) model PQ.1 PQ.2 (p PQ.1) (q PQ.2)`](hyp:hAdAll), [The complete original WAD target-slice predicate holds for every admitted raw presentation and the fixed actual statistical nuisance](goal). -/
lemma target_slice_representation {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (p : ProbabilityMeasure ((X × ℝ) × Bool) → (X × ℝ) × Bool → ℝ)
    (q : ProbabilityMeasure (X × ℝ) → X × ℝ → ℝ)
    (hAdAll : ∀ PQ ∈ model,Assumptions.AdmissiblePresentation μX intervalReference
      (Measure.count : Measure Bool) (wadSliceClass l u Cd) model PQ.1 PQ.2 (p PQ.1) (q PQ.2)) :
    Assumptions.TargetSliceIntegral μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model (wadLinearMap ω)
      (fun P => Definitions.selectedGamma continuousGammaSlice (p P)) (wadTargetSlice ω) := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  intro P Q praw qraw hRaw
  obtain ⟨hI,hFormula⟩ := target_slice_integral_formula μX Q praw qraw hRaw.2.1.1 hRaw.2.2.1 l u Cd hl ω hω
    (hRaw.2.2.2.mono fun _ hx => hx.1)
  have hLaw := hAdAll (P,Q) hRaw.1
  have heq : praw =ᵐ[continuousReference μX] p P :=
    (ApplicationDensityComponents.density_rn_toReal_ae _ P praw hRaw.2.1).symm.trans
      (ApplicationDensityComponents.density_rn_toReal_ae _ P (p P) hLaw.2.1)
  have hg := (WadOwnerComponents.nuisance_congr_ae μX praw (p P) qraw (q Q) ω heq).1
  have hx := linear_map_congr_ae μX ω _ _ hg
  have hz := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae hx
  have hAC : (Q : Measure (X × ℝ)) ≪ μX.prod intervalReference := by
    rw [← hRaw.2.2.1.2.2]
    exact withDensity_absolutelyContinuous _ _
  refine ⟨hI,?_⟩
  change (∫ z,wadLinearMap ω z (Definitions.selectedGamma continuousGammaSlice (p P)) ∂(Q : Measure (X × ℝ)))=_
  rw [← hFormula]
  apply integral_congr_ae
  filter_upwards [hAC.ae_le hz] with z hz
  exact (hz z.2).symm

/-- With [`phat` representing the density of `Phat` relative to `(continuousReference μX)`](hyp:hp); [positive lower and upper bounds containing the WAD anchor density almost everywhere for `μX phat l u`](hyp:hb); [a positive treatment-derivative budget and C1 anchor-density sections obeying that bound for `phat Cd`](hyp:hd); [a C1 probability-density weight on the unit interval that vanishes at both endpoints for `ω`](hyp:hω), [The full original WAD smooth coupled model satisfies the complete physical target-slice representation predicate](goal). -/
lemma concrete_target_slice_representation {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd r : ℝ)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (ω : ℝ → ℝ) (hω : WadWeight ω) :
    let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let laws := applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l/2) (2*u)
    let smooth := {P ∈ laws | ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p P ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd}
    let model := noShiftLocalModel smooth
    Assumptions.TargetSliceIntegral μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model (wadLinearMap ω)
      (fun P => Definitions.selectedGamma continuousGammaSlice (p P)) (wadTargetSlice ω) := by
  dsimp only
  have hWeak := WadAnchorComponents.anchor_weak_domain μX phat hp.1 Cd hd
  have hAll := WadAnchorComponents.candidate_admissible μX Phat phat hp Cd hWeak l u r
  exact target_slice_representation μX l u Cd hb.1 ω hω _ _ _ (fun PQ hPQ => hAll PQ.1 PQ.2 hPQ)
end Papers.GeneralFunctional.WadPhysicalSliceComponents
