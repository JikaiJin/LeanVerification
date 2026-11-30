module
public import Papers.GeneralFunctional.WadTargetComponents
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.WadSliceComponents

/-- Assume [membership or inclusion `h ∈ wadSliceClass l u Cd`](hyp:hh), and [membership or inclusion `d ∈ Set.Icc (0 : ℝ) 1`](hyp:hd). Then [Original dose-slice bounds control the actual binary dose marginal at every closed-interval dose](goal).

The conclusion in notation is `l ≤ h (d, false) + h (d, true) ∧ h (d, false) + h (d, true) ≤ 4 * u`. -/
lemma slice_marginal_bounds (h : ℝ × Bool → ℝ) (l u Cd : ℝ)
    (hh : h ∈ wadSliceClass l u Cd) (d : ℝ) (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    l ≤ h (d,false)+h (d,true) ∧ h (d,false)+h (d,true) ≤ 4*u := by
  have hf := hh.2 d hd false
  have ht := hh.2 d hd true
  constructor <;> linarith

/-- With [membership of `h` in `wadSliceClass l u Cd`](hyp:hh), [Original smooth dose sections give genuine interval integrability of the binary marginal](goal). -/
lemma slice_marginal_integrable (h : ℝ × Bool → ℝ) (l u Cd : ℝ)
    (hh : h ∈ wadSliceClass l u Cd) :
    IntervalIntegrable (fun d => h (d,false)+h (d,true)) volume 0 1 := by
  exact ((hh.1 false).continuousOn.add (hh.1 true).continuousOn).intervalIntegrable_of_Icc (by norm_num)

/-- Assume [`h` belongs to `wadSliceClass l u Cd`](hyp:hh). Then [The integrated binary marginal retains the original lower and upper bounds](goal). -/
lemma slice_marginal_integral_bounds (h : ℝ × Bool → ℝ) (l u Cd : ℝ)
    (hh : h ∈ wadSliceClass l u Cd) :
    l ≤ (∫ d in (0 : ℝ)..1,h (d,false)+h (d,true)) ∧
      (∫ d in (0 : ℝ)..1,h (d,false)+h (d,true)) ≤ 4*u := by
  have hi := slice_marginal_integrable h l u Cd hh
  constructor
  · have hb := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => l) volume 0 1) hi
      (fun d hd => (slice_marginal_bounds h l u Cd hh d hd).1)
    simpa using hb
  · have hb := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hi
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => 4*u) volume 0 1)
      (fun d hd => (slice_marginal_bounds h l u Cd hh d hd).2)
    simpa using hb

/-- Assume [positivity of `l`](hyp:hl); [membership `h ∈ wadSliceClass l u Cd`](hyp:hh). Then [The actual regression slice is continuously differentiable on its original closed interval](goal).

In notation: `ContDiffOn ℝ 1 (continuousGammaSlice x h) (Set.Icc 0 1)`. -/
lemma gamma_slice_c1 {X : Type*} (x : X) (h : ℝ × Bool → ℝ) (l u Cd : ℝ)
    (hl : 0 < l) (hh : h ∈ wadSliceClass l u Cd) :
    ContDiffOn ℝ 1 (continuousGammaSlice x h) (Set.Icc (0 : ℝ) 1) := by
  apply (hh.1 true).div ((hh.1 false).add (hh.1 true))
  intro d hd
  exact ne_of_gt (hl.trans_le (slice_marginal_bounds h l u Cd hh d hd).1)

/-- Assume [`l` is positive](hyp:hl); [`h` belongs to `wadSliceClass l u Cd`](hyp:hh); [`d` belongs to `Set.Icc (0 : ℝ) 1`](hyp:hd). Then [The actual regression slice remains between zero and one on the original interval](goal). -/
lemma gamma_slice_range {X : Type*} (x : X) (h : ℝ × Bool → ℝ) (l u Cd : ℝ)
    (hl : 0 < l) (hh : h ∈ wadSliceClass l u Cd)
    (d : ℝ) (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ continuousGammaSlice x h d ∧ continuousGammaSlice x h d ≤ 1 := by
  have hf := (hh.2 d hd false).1
  have ht := (hh.2 d hd true).1
  have hm : 0 < h (d,false)+h (d,true) := hl.trans_le (slice_marginal_bounds h l u Cd hh d hd).1
  exact ⟨div_nonneg (by linarith) hm.le,(div_le_one hm).mpr (by linarith)⟩

/-- Assume [positivity of `l`](hyp:hl); [membership `h ∈ wadSliceClass l u Cd`](hyp:hh); [continuous differentiability of the weight on the unit interval, unit-interval density normalization, and zero endpoint values (`WadWeight ω`)](hyp:hω). Then [The actual WAD Riesz slice is continuous on the interval under only the original interval weight regularity](goal).

In notation: `ContinuousOn (wadAlphaSlice ω x h k) (Set.Icc 0 1)`. -/
lemma alpha_slice_continuous {X : Type*} (x : X) (h : ℝ × Bool → ℝ) (k ω : ℝ → ℝ)
    (l u Cd : ℝ) (hl : 0 < l) (hh : h ∈ wadSliceClass l u Cd) (hω : WadWeight ω) :
    ContinuousOn (wadAlphaSlice ω x h k) (Set.Icc (0 : ℝ) 1) := by
  have hd := ((contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mp hω.1).2
  apply (hd.neg.mul continuousOn_const).div ((hh.1 false).continuousOn.add (hh.1 true).continuousOn)
  intro d hdin
  exact ne_of_gt (hl.trans_le (slice_marginal_bounds h l u Cd hh d hdin).1)

/-- Assume [measurability (`Measurable p`)](hyp:hp); [almost-everywhere fibre membership `∀ᵐ (x : X) ∂μX, (fun dy => p ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd`](hyp:hSlice). Then [Every jointly measurable raw presentation with almost-everywhere original smooth slices satisfies the unchanged weak derivative budget](goal).

In notation: `∀ᵐ (o : (X × ℝ) × Bool) ∂continuousReference μX, |WadAnchorComponents.weakDensityDerivative p o| ≤ 2 * Cd`. -/
lemma smooth_slices_weak_derivative_bound {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × Bool → ℝ) (hp : Measurable p)
    (l u Cd : ℝ) (hSlice : ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) :
    ∀ᵐ o ∂continuousReference μX,|WadAnchorComponents.weakDensityDerivative p o| ≤ 2*Cd := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  have hMeas := WadAnchorComponents.weak_density_derivative_measurable p hp
  have hIn : ∀ᵐ d ∂intervalReference,d ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hSet : MeasurableSet {z : X × ℝ | ∀ y : Bool,|WadAnchorComponents.weakDensityDerivative p (z,y)| ≤ 2*Cd} := by
    have hEq : {z : X × ℝ | ∀ y : Bool,|WadAnchorComponents.weakDensityDerivative p (z,y)| ≤ 2*Cd}=
        {z : X × ℝ | |WadAnchorComponents.weakDensityDerivative p (z,false)| ≤ 2*Cd} ∩
        {z : X × ℝ | |WadAnchorComponents.weakDensityDerivative p (z,true)| ≤ 2*Cd} := by
      ext z
      constructor
      · intro h;exact ⟨h false,h true⟩
      · rintro ⟨hf,ht⟩ y;cases y;exact hf;exact ht
    rw [hEq]
    exact (measurableSet_le (hMeas.comp (measurable_id.prodMk measurable_const)).abs measurable_const).inter
      (measurableSet_le (hMeas.comp (measurable_id.prodMk measurable_const)).abs measurable_const)
  have hOuter : ∀ᵐ z ∂μX.prod intervalReference,∀ y : Bool,|WadAnchorComponents.weakDensityDerivative p (z,y)| ≤ 2*Cd := by
    apply (Measure.ae_prod_iff_ae_ae hSet).mpr
    filter_upwards [hSlice] with x hx
    have hEach (y : Bool) : ∀ᵐ d ∂intervalReference,|WadAnchorComponents.weakDensityDerivative p ((x,d),y)| ≤ 2*Cd := by
      have hEq := WeakSmoothComponents.c1_operator_ae (hx.1 y)
      filter_upwards [hEq,hIn] with d heq hdin
      change |weakIntervalDerivative (fun v => p ((x,v),y)) d| ≤ 2*Cd
      rw [← heq]
      exact (hx.2 d hdin y).2.2
    filter_upwards [hEach false,hEach true] with d hf ht
    intro y
    cases y;exact hf;exact ht
  have hLift := (Measure.quasiMeasurePreserving_fst (μ := μX.prod intervalReference) (ν := (Measure.count : Measure Bool))).ae hOuter
  exact hLift.mono fun o ho => ho o.2

/-- Assume [measurability of `p`](hyp:hp), and [the almost-everywhere identities `∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd`](hyp:hSlice). Then [Almost-everywhere original smooth slices imply the full original weak density domain without any all-covariate regularity premise](goal).

The conclusion in notation is `WadWeakDomain μX Cd p`. -/
lemma smooth_slices_weak_domain {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × Bool → ℝ) (hp : Measurable p)
    (l u Cd : ℝ) (hSlice : ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) :
    WadWeakDomain μX Cd p := by
  refine ⟨WadAnchorComponents.weakDensityDerivative p,WadAnchorComponents.weak_density_derivative_measurable p hp,?_,
    smooth_slices_weak_derivative_bound μX p hp l u Cd hSlice⟩
  filter_upwards [hSlice] with x hx
  intro y
  exact WeakSmoothComponents.c1_operator (hx.1 y)

/-- Assume [`f` is continuous on `(Set.Icc (0 : ℝ) 1)`](hyp:hf). Then [Closed-interval continuity gives reference L2 membership without imposing measurability outside that interval](goal). -/
lemma continuous_interval_memLp (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    MemLp f 2 intervalReference := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  apply MemLp.of_bound (by simpa only [intervalReference] using hf.aestronglyMeasurable measurableSet_Icc) B
  filter_upwards [ae_restrict_mem measurableSet_Icc] with d hd
  exact hB d hd

/-- With [strict positivity of `l`](hyp:hl); [membership of `h` in `wadSliceClass l u Cd`](hyp:hh), [Every original smooth regression slice defines its genuine reference L2 class](goal). -/
lemma gamma_slice_memLp {X : Type*} (x : X) (h : ℝ × Bool → ℝ) (l u Cd : ℝ)
    (hl : 0 < l) (hh : h ∈ wadSliceClass l u Cd) :
    MemLp (continuousGammaSlice x h) 2 intervalReference :=
  continuous_interval_memLp _ (gamma_slice_c1 x h l u Cd hl hh).continuousOn

/-- With [strict positivity of `l`](hyp:hl); [membership of `h` in `wadSliceClass l u Cd`](hyp:hh); [a C1 probability-density weight on the unit interval that vanishes at both endpoints for `ω`](hyp:hω), [Every original smooth WAD Riesz slice defines its genuine reference L2 class](goal). -/
lemma alpha_slice_memLp {X : Type*} (x : X) (h : ℝ × Bool → ℝ) (k ω : ℝ → ℝ)
    (l u Cd : ℝ) (hl : 0 < l) (hh : h ∈ wadSliceClass l u Cd) (hω : WadWeight ω) :
    MemLp (wadAlphaSlice ω x h k) 2 intervalReference :=
  continuous_interval_memLp _ (alpha_slice_continuous x h k ω l u Cd hl hh hω)

/-- Assume [measurability of `h`](hyp:hm). Then [Jointly measurable raw density slices give globally measurable actual regression values](goal).

The conclusion in notation is `Measurable (continuousGammaSlice x h)`. -/
lemma gamma_slice_measurable {X : Type*} (x : X) (h : ℝ × Bool → ℝ) (hm : Measurable h) :
    Measurable (continuousGammaSlice x h) := by
  exact (hm.comp (measurable_id.prodMk measurable_const)).div
    ((hm.comp (measurable_id.prodMk measurable_const)).add (hm.comp (measurable_id.prodMk measurable_const)))

/-- Assume [measurability of `h`](hyp:hm), and [C1 regularity on the closed unit interval, unit-interval density normalization, and zero values at both endpoints (`WadWeight ω`)](hyp:hω). Then [Original interval-only weight regularity suffices for globally measurable actual WAD Riesz values on measurable raw slices](goal).

The conclusion in notation is `Measurable (wadAlphaSlice ω x h k)`. -/
lemma alpha_slice_measurable {X : Type*} (x : X) (h : ℝ × Bool → ℝ) (k ω : ℝ → ℝ)
    (hm : Measurable h) (hω : WadWeight ω) :
    Measurable (wadAlphaSlice ω x h k) := by
  exact ((WadTargetComponents.weight_derivative_measurable ω hω).neg.mul measurable_const).div
    ((hm.comp (measurable_id.prodMk measurable_const)).add (hm.comp (measurable_id.prodMk measurable_const)))

/-- Assume [positivity of `l`](hyp:hl); [membership `h ∈ wadSliceClass l u Cd`](hyp:hh); [measurability (`Measurable h`)](hyp:hm); [continuous differentiability of the weight on the unit interval, unit-interval density normalization, and zero endpoint values (`WadWeight ω`)](hyp:hω). Then [Original measurable smooth raw slices satisfy both exact selected-L2-version predicates with the unchanged value maps](goal).

In notation: `Assumptions.IsSelectedL2Version intervalReference (selectedFunctionClass intervalReference (continuousGammaSlice x h)) (continuousGammaSlice x h) ∧ Assumptions.IsSelectedL2Version intervalReference (selectedFunctionClass intervalReference (wadAlphaSlice ω x h k)) (wadAlphaSlice ω x h k)`. -/
lemma selected_slice_versions {X : Type*} (x : X) (h : ℝ × Bool → ℝ) (k ω : ℝ → ℝ)
    (l u Cd : ℝ) (hl : 0 < l) (hh : h ∈ wadSliceClass l u Cd) (hm : Measurable h) (hω : WadWeight ω) :
    Assumptions.IsSelectedL2Version intervalReference
      (selectedFunctionClass intervalReference (continuousGammaSlice x h)) (continuousGammaSlice x h) ∧
    Assumptions.IsSelectedL2Version intervalReference
      (selectedFunctionClass intervalReference (wadAlphaSlice ω x h k)) (wadAlphaSlice ω x h k) := by
  classical
  have hg := gamma_slice_memLp x h l u Cd hl hh
  have ha := alpha_slice_memLp x h k ω l u Cd hl hh hω
  constructor
  · exact ⟨(gamma_slice_measurable x h hm).aestronglyMeasurable,hg,by rw [selectedFunctionClass,dif_pos hg]⟩
  · exact ⟨(alpha_slice_measurable x h k ω hm hω).aestronglyMeasurable,ha,by rw [selectedFunctionClass,dif_pos ha]⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint actual_target_from_smooth_slices in WadSliceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [`p` represents the density of `P` relative to `(continuousReference μX)`](hyp:hp); [`l` is positive](hyp:hl); [for almost every `o ∂continuousReference μX`, `l/2` is at most `p o` and `p o` is at most `2*u`](hyp:hBounds); [for almost every `x ∂μX`, `(fun dy : ℝ × Bool => p ((x,dy.1),dy.2))` belongs to `wadSliceClass l u Cd`](hyp:hSmooth); [`ω` is a C1 unit-interval density vanishing at both endpoints](hyp:hω); [`Q` equals `trainingMarginal P`](hyp:hQ). Then [Arbitrary original smooth raw presentations have actual target agreement after deriving their full weak domain,without an extra weak-regularity premise](goal). -/
lemma actual_target_from_smooth_slices {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (hp : RepresentsDensity (continuousReference μX) P p)
    (l u Cd : ℝ) (hl : 0 < l)
    (hBounds : ∀ᵐ o ∂continuousReference μX,l/2 ≤ p o ∧ p o ≤ 2*u)
    (hSmooth : ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (hQ : Q=trainingMarginal P) :
    Definitions.WadTarget μX P ω =
      ∫ z : X × ℝ,wadLinearMap ω z (Definitions.selectedGamma continuousGammaSlice p) ∂(Q : Measure _) := by
  exact (WadTargetComponents.actual_target_raw_agreement μX P Q p hp l u Cd hl hBounds
    (smooth_slices_weak_domain μX p hp.1 l u Cd hSmooth) hSmooth ω hω hQ).2.2
end Papers.GeneralFunctional.WadSliceComponents
