module
public import Papers.GeneralFunctional.AttRateTransportComponents
import all Papers.GeneralFunctional.AttScoreComponents

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.AttHardClassComponents

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod Measure.count) P p`)](hyp:hp); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod Measure.count) R (Definitions.twoParameterDensity p g h s t)`)](hyp:hR); [the pointwise identities or nonvanishing requirements `∀ (o : X × Bool × Bool), o.2.1 = true → g o = 0`](hyp:hg); [the pointwise identities or nonvanishing requirements `∀ (o : X × Bool × Bool), o.2.1 = true → h o = 0`](hyp:hh). Then [Every actual represented two-parameter control-only endpoint preserves the entire treated observation restriction,without a radius or normalization premise](goal).

In notation: `(↑P).restrict {o | o.2.1 = true} = (↑R).restrict {o | o.2.1 = true}`. -/
lemma two_parameter_treated_restriction {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (P R : ProbabilityMeasure (X × (Bool × Bool)))
    (p g h : X × (Bool × Bool) → ℝ) (s t : ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P p)
    (hR : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) R (Definitions.twoParameterDensity p g h s t))
    (hg : ∀ o,o.2.1=true → g o=0) (hh : ∀ o,o.2.1=true → h o=0) :
    (P : Measure (X × (Bool × Bool))).restrict {o | o.2.1=true}=
      (R : Measure (X × (Bool × Bool))).restrict {o | o.2.1=true} := by
  have hEvent : MeasurableSet {o : X × (Bool × Bool) | o.2.1=true} :=
    (measurable_fst.comp measurable_snd) (measurableSet_singleton true)
  apply AttLawComponents.represented_restrict_eq _ P R p _ hp hR _ hEvent
  filter_upwards [ae_restrict_mem hEvent] with o ho
  simp only [Definitions.twoParameterDensity,hg o ho,hh o ho,mul_zero,add_zero]

/-- Assume [the density representation `RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P p`](hyp:hp), and [the density representation `RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) R r`](hyp:hR), and [measurability of `g`](hyp:hgm), and [integrability expressed by `Integrable g (μX.prod (Measure.count : Measure (Bool × Bool)))`](hyp:hgi), and [the identity `(R : Measure (X × (Bool × Bool))).toSignedMeasure= (P : Measure (X × (Bool × Bool))).toSignedMeasure+t • (μX.prod (Measure.count : Measure (Bool × Bool))).withDensityᵥ g`](hyp:hSigned), and [the quantified identities and implications `∀ o,o.2.1=true → g o=0`](hyp:hg). Then [An actual signed affine control path preserves the treated restriction even when its endpoint is supplied by an arbitrary original law selector](goal).

The conclusion in notation is `(↑P).restrict {o | o.2.1 = true} = (↑R).restrict {o | o.2.1 = true}`. -/
lemma signed_affine_treated_restriction {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (P R : ProbabilityMeasure (X × (Bool × Bool)))
    (p r g : X × (Bool × Bool) → ℝ) (t : ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P p)
    (hR : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) R r)
    (hgm : Measurable g) (hgi : Integrable g (μX.prod (Measure.count : Measure (Bool × Bool))))
    (hSigned : (R : Measure (X × (Bool × Bool))).toSignedMeasure=
      (P : Measure (X × (Bool × Bool))).toSignedMeasure+t • (μX.prod (Measure.count : Measure (Bool × Bool))).withDensityᵥ g)
    (hg : ∀ o,o.2.1=true → g o=0) :
    (P : Measure (X × (Bool × Bool))).restrict {o | o.2.1=true}=
      (R : Measure (X × (Bool × Bool))).restrict {o | o.2.1=true} := by
  have hAffine := DensityPresentationComponents.affine_density_represents _ P R p r g hp hR hgm hgi t hSigned
  have hEvent : MeasurableSet {o : X × (Bool × Bool) | o.2.1=true} :=
    (measurable_fst.comp measurable_snd) (measurableSet_singleton true)
  apply AttLawComponents.represented_restrict_eq _ P R p _ hp hAffine _ hEvent
  filter_upwards [ae_restrict_mem hEvent] with o ho
  simp only [hg o ho,mul_zero,add_zero]

/-- Assume [`(P : Measure (X × (Bool × Bool))).restrict {o | o.2.1=true}` equals `(R : Measure (X × (Bool × Bool))).restrict {o | o.2.1=true}`](hyp:hRestr). Then [Equality of entire treated restrictions fixes the actual treated outcome mean,including the original normalization convention](goal). -/
lemma treated_mean_eq_of_restriction {X : Type*} [MeasurableSpace X]
    (P R : ProbabilityMeasure (X × (Bool × Bool)))
    (hRestr : (P : Measure (X × (Bool × Bool))).restrict {o | o.2.1=true}=
      (R : Measure (X × (Bool × Bool))).restrict {o | o.2.1=true}) :
    (∫ o,(if o.2.2 then (1 : ℝ) else 0) ∂
      (((R : Measure (X × (Bool × Bool))) {o | o.2.1=true})⁻¹ •
        (R : Measure (X × (Bool × Bool))).restrict {o | o.2.1=true}))=
    (∫ o,(if o.2.2 then (1 : ℝ) else 0) ∂
      (((P : Measure (X × (Bool × Bool))) {o | o.2.1=true})⁻¹ •
        (P : Measure (X × (Bool × Bool))).restrict {o | o.2.1=true})) := by
  rw [← AttLawComponents.conditioned_measure_eq_of_restrict_eq P R _ hRestr]

/-- Assume [the equality `Q = attTargetLaw R`](hyp:hCoupled); [the equality `(↑P).restrict {o | o.2.1 = true} = (↑R).restrict {o | o.2.1 = true}`](hyp:hRestr). Then [On actual coupled candidates with the entire treated law fixed,the original ATT target is exactly a fixed offset minus its control-mean component](goal).

In notation: `∫ (o : X × Bool × Bool), if o.2.2 = true then 1 else 0 ∂(↑R {o | o.2.1 = true})⁻¹ • (↑R).restrict {o | o.2.1 = true} - χ R (attTargetLaw R) = ∫ (o : X × Bool × Bool), if o.2.2 = true then 1 else 0 ∂(↑P {o | o.2.1 = true})⁻¹ • (↑P).restrict {o | o.2.1 = true} - χ R Q`. -/
lemma att_target_offset_on_treated_class {X : Type*} [MeasurableSpace X]
    (P R : ProbabilityMeasure (X × (Bool × Bool))) (Q : ProbabilityMeasure X)
    (χ : ProbabilityMeasure (X × (Bool × Bool)) → ProbabilityMeasure X → ℝ)
    (hCoupled : Q=attTargetLaw R)
    (hRestr : (P : Measure (X × (Bool × Bool))).restrict {o | o.2.1=true}=
      (R : Measure (X × (Bool × Bool))).restrict {o | o.2.1=true}) :
    (∫ o,(if o.2.2 then (1 : ℝ) else 0) ∂
      (((R : Measure (X × (Bool × Bool))) {o | o.2.1=true})⁻¹ •
        (R : Measure (X × (Bool × Bool))).restrict {o | o.2.1=true}))-χ R (attTargetLaw R)=
    (∫ o,(if o.2.2 then (1 : ℝ) else 0) ∂
      (((P : Measure (X × (Bool × Bool))) {o | o.2.1=true})⁻¹ •
        (P : Measure (X × (Bool × Bool))).restrict {o | o.2.1=true}))-χ R Q := by
  rw [treated_mean_eq_of_restriction P R hRestr,hCoupled]

/-- Assume [`N` is positive](hyp:hN); [`ξ` is positive and `ξ` is strictly less than `1`](hyp:hξ); [for every `RS ∈ classOfLaws`, `RS.2` equals `attTargetLaw RS.1`](hyp:hCoupled); [for every `RS ∈ classOfLaws`, `(P : Measure (X × (Bool × Bool))).restrict {o | o.2.1=true}` equals `(RS.1 : Measure (X × (Bool × Bool))).restrict {o | o.2.1=true}`](hyp:hRestr). Then [On any actual coupled candidate class with the entire treated law fixed,the original ATT minimax quantile risk equals the control-component risk exactly](goal). -/
lemma att_minimax_eq_control_on_treated_class {X : Type*} [MeasurableSpace X]
    (P : ProbabilityMeasure (X × (Bool × Bool)))
    (χ : ProbabilityMeasure (X × (Bool × Bool)) → ProbabilityMeasure X → ℝ)
    (N : ℕ) (hN : 0 < N) (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1)
    (classOfLaws : Set (ProbabilityMeasure (X × (Bool × Bool)) × ProbabilityMeasure X))
    (hCoupled : ∀ RS ∈ classOfLaws,RS.2=attTargetLaw RS.1)
    (hRestr : ∀ RS ∈ classOfLaws,(P : Measure (X × (Bool × Bool))).restrict {o | o.2.1=true}=
      (RS.1 : Measure (X × (Bool × Bool))).restrict {o | o.2.1=true}) :
    let θ := fun (R : ProbabilityMeasure (X × (Bool × Bool))) (_Q : ProbabilityMeasure X) =>
      (∫ o,(if o.2.2 then (1 : ℝ) else 0) ∂
        (((R : Measure (X × (Bool × Bool))) {o | o.2.1=true})⁻¹ •
          (R : Measure (X × (Bool × Bool))).restrict {o | o.2.1=true}))-χ R (attTargetLaw R)
    Definitions.CsMinimaxRisk θ N hN ξ hξ classOfLaws=Definitions.CsMinimaxRisk χ N hN ξ hξ classOfLaws := by
  dsimp only
  let a := ∫ o,(if o.2.2 then (1 : ℝ) else 0) ∂
    (((P : Measure (X × (Bool × Bool))) {o | o.2.1=true})⁻¹ •
      (P : Measure (X × (Bool × Bool))).restrict {o | o.2.1=true})
  refine (AttRateTransportComponents.cs_minimax_congr_on_class _ (fun R Q => a-χ R Q) N hN ξ hξ classOfLaws ?_).trans
    (AttRateTransportComponents.cs_minimax_offset_reflection χ a N hN ξ hξ classOfLaws)
  intro RS hRS
  exact att_target_offset_on_treated_class P RS.1 RS.2 χ (hCoupled RS hRS) (hRestr RS hRS)

/-- For [the parameter `model` in `Set (ProbabilityMeasure (Z × Bool × Bool) × ProbabilityMeasure Z)`](hyp:model); [the probability law `P` on `(Z × Bool × Bool)`](hyp:P), [A proof-only subset of a candidate model fixes the entire treated joint observation restriction at the anchor law](goal). -/
def treatedRestrictionModel {Z : Type*} [MeasurableSpace Z]
    (model : Set (ProbabilityMeasure (Z × (Bool × Bool)) × ProbabilityMeasure Z))
    (P : ProbabilityMeasure (Z × (Bool × Bool))) :=
  {RS | RS ∈ model ∧ (P : Measure (Z × (Bool × Bool))).restrict {o | o.2.1=true}=
    (RS.1 : Measure (Z × (Bool × Bool))).restrict {o | o.2.1=true}}

/-- With [membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μ₁ μ₂ Measure.count M model R Q p q`](hyp:hAd); [the equality `(↑P).restrict {o | o.2.1 = true} = (↑R).restrict {o | o.2.1 = true}`](hyp:hRestr), [Restricting only model membership preserves every raw density and slice condition in the original admissibility predicate](goal). -/
lemma admissible_treated_model {Z₁ Z₂ : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (M : Set (Z₂ × (Bool × Bool) → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × (Bool × Bool)) × ProbabilityMeasure (Z₁ × Z₂)))
    (P R : ProbabilityMeasure ((Z₁ × Z₂) × (Bool × Bool))) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × (Bool × Bool) → ℝ) (q : Z₁ × Z₂ → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μ₁ μ₂ (Measure.count : Measure (Bool × Bool)) M model R Q p q)
    (hRestr : (P : Measure ((Z₁ × Z₂) × (Bool × Bool))).restrict {o | o.2.1=true}=
      (R : Measure ((Z₁ × Z₂) × (Bool × Bool))).restrict {o | o.2.1=true}) :
    Assumptions.AdmissiblePresentation μ₁ μ₂ (Measure.count : Measure (Bool × Bool)) M
      (treatedRestrictionModel model P) R Q p q := by
  exact ⟨⟨hAd.1,hRestr⟩,hAd.2⟩

/-- Assume [the density representation `RepresentsDensity (μZ.prod (Measure.count : Measure (Bool × Bool))) P (p P)`](hyp:hp), and [the indexed family `hAll : ∀ R S,(R,S) ∈ model → RepresentsDensity (μZ.prod (Measure.count : Measure (Bool × Bool))) R (p R)`](hyp:hAll), and [measurability of `g`](hyp:hgm), and [integrability expressed by `Integrable g (μZ.prod (Measure.count : Measure (Bool × Bool)))`](hyp:hgi), and [the quantified identities and implications `∀ o,o.2.1=true → g o=0`](hyp:hg), and [the specified finite signed directions admitting local coupled probability-law paths with finite density distances (`Definitions.JointPerturbation (μZ.prod (Measure.count : Measure (Bool × Bool))) μZ p q model P Q ((μZ.prod (Measure.count : Measure (Bool × Bool))).withDensityᵥ g) (μZ.withDensityᵥ k)`)](hyp:hFull). Then [Every actual control-supported joint local path remains in the treated-law-fixed proof subset with its original radius,selectors and finite density distances](goal).

The conclusion in notation is `Definitions.JointPerturbation (μZ.prod Measure.count) μZ p q (AttHardClassComponents.treatedRestrictionModel model P) P Q ((μZ.prod Measure.count).withDensityᵥ g) (μZ.withDensityᵥ k)`. -/
lemma joint_perturbation_treated_model {Z : Type*} [MeasurableSpace Z]
    (μZ : Measure Z)
    (model : Set (ProbabilityMeasure (Z × (Bool × Bool)) × ProbabilityMeasure Z))
    (P : ProbabilityMeasure (Z × (Bool × Bool))) (Q : ProbabilityMeasure Z)
    (p : ProbabilityMeasure (Z × (Bool × Bool)) → Z × (Bool × Bool) → ℝ)
    (q : ProbabilityMeasure Z → Z → ℝ)
    (hp : RepresentsDensity (μZ.prod (Measure.count : Measure (Bool × Bool))) P (p P))
    (hAll : ∀ R S,(R,S) ∈ model → RepresentsDensity (μZ.prod (Measure.count : Measure (Bool × Bool))) R (p R))
    (g : Z × (Bool × Bool) → ℝ) (k : Z → ℝ) (hgm : Measurable g)
    (hgi : Integrable g (μZ.prod (Measure.count : Measure (Bool × Bool))))
    (hg : ∀ o,o.2.1=true → g o=0)
    (hFull : Definitions.JointPerturbation (μZ.prod (Measure.count : Measure (Bool × Bool))) μZ p q model P Q
      ((μZ.prod (Measure.count : Measure (Bool × Bool))).withDensityᵥ g) (μZ.withDensityᵥ k)) :
    Definitions.JointPerturbation (μZ.prod (Measure.count : Measure (Bool × Bool))) μZ p q (treatedRestrictionModel model P) P Q
      ((μZ.prod (Measure.count : Measure (Bool × Bool))).withDensityᵥ g) (μZ.withDensityᵥ k) := by
  refine ⟨hFull.density,?_⟩
  obtain ⟨ct,hct,hData⟩ := hFull.path
  refine ⟨ct,hct,?_⟩
  intro t ht
  obtain ⟨R,S,hR,hS,hMem,hDistP,hDistQ⟩ := hData t ht
  have hRestr := signed_affine_treated_restriction μZ P R (p P) (p R) g t hp (hAll R S hMem) hgm hgi hR hg
  exact ⟨R,S,hR,hS,⟨hMem,hRestr⟩,hDistP,hDistQ⟩

/-- With [`(p P)` represents the density of `P` relative to `((μ₁.prod μ₂).prod (Measure.count : Measure (Bool × Bool)))`](hyp:hp); [for every `R S`, `(R,S)` belongs to `model` implies `(p R)` represents the density of `R` relative to `((μ₁.prod μ₂).prod (Measure.count : Measure (Bool × Bool)))`](hyp:hAll); [`g` is measurable](hyp:hgm); [`g` is integrable under `((μ₁.prod μ₂).prod (Measure.count : Measure (Bool × Bool)))`](hyp:hgi); [for every `o`, `o.2.1` equals `true` implies `g o` equals `0`](hyp:hg); [one positive radius working for every measurable first-coordinate multiplier bounded by one whose two modulated signed densities are centered, with actual probability-law realizations in the model for both signed affine paths throughout that radius](hyp:hFull), [Every centered multiplier bounded by one for the control directions admits the same common positive modulation radius within the treated-observation-law-fixed subset of the model](goal).

Every original centered bounded control modulation remains feasible in the treated-law-fixed proof subset under the SAME common positive radius. -/
lemma modulation_path_treated_model {Z₁ Z₂ : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × (Bool × Bool)) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × (Bool × Bool))) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × (Bool × Bool)) → (Z₁ × Z₂) × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod (Measure.count : Measure (Bool × Bool))) P (p P))
    (hAll : ∀ R S,(R,S) ∈ model → RepresentsDensity ((μ₁.prod μ₂).prod (Measure.count : Measure (Bool × Bool))) R (p R))
    (g : (Z₁ × Z₂) × (Bool × Bool) → ℝ) (k : Z₁ × Z₂ → ℝ) (hgm : Measurable g)
    (hgi : Integrable g ((μ₁.prod μ₂).prod (Measure.count : Measure (Bool × Bool))))
    (hg : ∀ o,o.2.1=true → g o=0)
    (hFull : Assumptions.Z1ModulationPath μ₁ μ₂ (Measure.count : Measure (Bool × Bool)) model P Q g k) :
    Assumptions.Z1ModulationPath μ₁ μ₂ (Measure.count : Measure (Bool × Bool)) (treatedRestrictionModel model P) P Q g k := by
  obtain ⟨ct,hct,hData⟩ := hFull
  refine ⟨ct,hct,?_⟩
  intro ψ hψ hBound
  dsimp only
  intro hG0 hK0 t ht
  obtain ⟨R,S,hR,hS,hMem⟩ := hData ψ hψ hBound hG0 hK0 t ht
  have hModM : Measurable (fun o : (Z₁ × Z₂) × (Bool × Bool) => ψ o.1.1*g o) :=
    (hψ.comp (measurable_fst.comp measurable_fst)).mul hgm
  have hModI : Integrable (fun o : (Z₁ × Z₂) × (Bool × Bool) => ψ o.1.1*g o)
      ((μ₁.prod μ₂).prod (Measure.count : Measure (Bool × Bool))) := by
    apply hgi.bdd_mul (c := 1) (hψ.comp (measurable_fst.comp measurable_fst)).aestronglyMeasurable
    exact ae_of_all _ fun o => by simpa only [Real.norm_eq_abs,Function.comp_apply] using hBound o.1.1
  have hModSupport : ∀ o : (Z₁ × Z₂) × (Bool × Bool),o.2.1=true → ψ o.1.1*g o=0 := by
    intro o ho
    rw [hg o ho,mul_zero]
  have hRestr := signed_affine_treated_restriction (μ₁.prod μ₂) P R (p P) (p R) _ t hp (hAll R S hMem)
    hModM hModI hR hModSupport
  exact ⟨R,S,hR,hS,⟨hMem,hRestr⟩⟩

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity ((μ₁.prod μ₂).prod Measure.count) P p`)](hyp:hp); [the pointwise identities or nonvanishing requirements `∀ (o : (Z₁ × Z₂) × Bool × Bool), o.2.1 = true → d.1 o = 0`](hyp:hd); [the pointwise identities or nonvanishing requirements `∀ (o : (Z₁ × Z₂) × Bool × Bool), o.2.1 = true → e.1 o = 0`](hyp:he); [existence of probability endpoints realizing every raw affine density in the parameter rectangle (`PresentedRectangle μ₁ μ₂ Measure.count M model P Q p q d e a b`)](hyp:hFull). Then [Every actual control-supported presented rectangle remains admissible in the treated-law-fixed proof subset without changing its two time windows or raw versions](goal).

In notation: `PresentedRectangle μ₁ μ₂ Measure.count M (AttHardClassComponents.treatedRestrictionModel model P) P Q p q d e a b`. -/
lemma presented_rectangle_treated_model {Z₁ Z₂ : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (M : Set (Z₂ × (Bool × Bool) → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × (Bool × Bool)) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × (Bool × Bool))) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × (Bool × Bool) → ℝ) (q : Z₁ × Z₂ → ℝ)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod (Measure.count : Measure (Bool × Bool))) P p)
    (d e : RawDirection (Z₁ × Z₂) (Bool × Bool))
    (hd : ∀ o,o.2.1=true → d.1 o=0) (he : ∀ o,o.2.1=true → e.1 o=0)
    (a b : ℝ) (hFull : PresentedRectangle μ₁ μ₂ (Measure.count : Measure (Bool × Bool)) M model P Q p q d e a b) :
    PresentedRectangle μ₁ μ₂ (Measure.count : Measure (Bool × Bool)) M (treatedRestrictionModel model P) P Q p q d e a b := by
  intro s t hs ht
  obtain ⟨R,S,hR,hS,hAd⟩ := hFull s t hs ht
  have hRestr := two_parameter_treated_restriction (μ₁.prod μ₂) P R p d.1 e.1 s t hp hAd.2.1 hd he
  exact ⟨R,S,hR,hS,admissible_treated_model μ₁ μ₂ M model P R S _ _ hAd hRestr⟩

/-- Assume [the density representation `RepresentsDensity ((μ₁.prod μ₂).prod (Measure.count : Measure (Bool × Bool))) P (p P)`](hyp:hp), and [the density representation `RepresentsDensity ((μ₁.prod μ₂).prod (Measure.count : Measure (Bool × Bool))) P phat`](hyp:hpRaw), and [every law pair (R,S) in the model has its training law R represented by the selected density p(R) under the triple reference](hyp:hAll), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [one positive common path cap and finite, feasible perturbations for each of the four designated raw directions (`Assumptions.MainDirectionsAt μ₁ μ₂ (Measure.count : Measure (Bool × Bool)) model P Q p q normG normK d₀ d₁ e₀ e₁ ct`)](hyp:hAt), and [invariance of the specified regression and auxiliary paths in the designated directions (`Assumptions.InvariantDirections phat qhat valueγ valueα d₀ e₀ ct`)](hyp:hInv), and [presented rectangles for both designated pairs under every unit-bounded measurable modulation that centers both members of the pair (`Assumptions.TwoStepFeasibility μ₁ μ₂ (Measure.count : Measure (Bool × Bool)) M model P Q phat qhat d₀ d₁ e₀ e₁ ct`)](hyp:hTwo), and [nonzero actual target mixed derivatives for both designated direction pairs (`Assumptions.MixedCurvatureNonzero μ₁ μ₂ (Measure.count : Measure (Bool × Bool)) P Q χ d₀ d₁ e₀ e₁`)](hyp:hCurv), and [finiteness and feasibility of the fixed fifth direction and a nonzero first derivative of the actual target (`Assumptions.ParametricDirectionAt μ₁ μ₂ (Measure.count : Measure (Bool × Bool)) model P Q p q normG normK χ dc`)](hyp:hParam), and [for each of the same five raw direction pairs, a positive radius realizing model probability paths under every unit-bounded measurable covariate modulation whose two signed components are centered (`Assumptions.MainModulation μ₁ μ₂ (Measure.count : Measure (Bool × Bool)) model P Q d₀ d₁ e₀ e₁ dc`)](hyp:hMods), and [the quantified identities and implications `∀ a ∈ ({d₀,d₁,e₀,e₁,dc} : Set (RawDirection (Z₁ × Z₂) (Bool × Bool))),∀ o,o.2.1=true → a.1 o=0`](hyp:hSupport). Then [The same shared finite feasible main-direction construction satisfies nuisance invariance, nonzero mixed curvatures, the nonzero parametric derivative and bounded centered modulation after restricting the model to laws with the treated component fixed; the quadratic flag is false](goal).

A complete explicit control-supported main tuple restricts to the treated-law-fixed proof subset while preserving its norms,operators,radius and actual statistical derivatives.

The conclusion in notation is `Assumptions.MainDirectionsWith μ₁ μ₂ Measure.count M (AttHardClassComponents.treatedRestrictionModel model P) P Q p q phat qhat normG normK χ valueγ valueα true false`. -/
lemma main_conditions_treated_model {Z₁ Z₂ : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (M : Set (Z₂ × (Bool × Bool) → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × (Bool × Bool)) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × (Bool × Bool))) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × (Bool × Bool)) → (Z₁ × Z₂) × (Bool × Bool) → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (phat : (Z₁ × Z₂) × (Bool × Bool) → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod (Measure.count : Measure (Bool × Bool))) P (p P))
    (hpRaw : RepresentsDensity ((μ₁.prod μ₂).prod (Measure.count : Measure (Bool × Bool))) P phat)
    (hAll : ∀ R S,(R,S) ∈ model → RepresentsDensity ((μ₁.prod μ₂).prod (Measure.count : Measure (Bool × Bool))) R (p R))
    (normG : SignedMeasure ((Z₁ × Z₂) × (Bool × Bool)) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × (Bool × Bool)) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (valueγ : Z₁ → (Z₂ × (Bool × Bool) → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × (Bool × Bool) → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) (Bool × Bool)) (ct : ℝ)
    (hAt : Assumptions.MainDirectionsAt μ₁ μ₂ (Measure.count : Measure (Bool × Bool)) model P Q p q normG normK d₀ d₁ e₀ e₁ ct)
    (hInv : Assumptions.InvariantDirections phat qhat valueγ valueα d₀ e₀ ct)
    (hTwo : Assumptions.TwoStepFeasibility μ₁ μ₂ (Measure.count : Measure (Bool × Bool)) M model P Q phat qhat d₀ d₁ e₀ e₁ ct)
    (hCurv : Assumptions.MixedCurvatureNonzero μ₁ μ₂ (Measure.count : Measure (Bool × Bool)) P Q χ d₀ d₁ e₀ e₁)
    (hParam : Assumptions.ParametricDirectionAt μ₁ μ₂ (Measure.count : Measure (Bool × Bool)) model P Q p q normG normK χ dc)
    (hMods : Assumptions.MainModulation μ₁ μ₂ (Measure.count : Measure (Bool × Bool)) model P Q d₀ d₁ e₀ e₁ dc)
    (hSupport : ∀ a ∈ ({d₀,d₁,e₀,e₁,dc} : Set (RawDirection (Z₁ × Z₂) (Bool × Bool))),∀ o,o.2.1=true → a.1 o=0) :
    Assumptions.MainDirectionsWith μ₁ μ₂ (Measure.count : Measure (Bool × Bool)) M (treatedRestrictionModel model P)
      P Q p q phat qhat normG normK χ valueγ valueα true false := by
  have hFinite (a : RawDirection (Z₁ × Z₂) (Bool × Bool)) (ha : a ∈ ({d₀,d₁,e₀,e₁,dc} : Set (RawDirection (Z₁ × Z₂) (Bool × Bool)))) :
      FiniteRawDirection ((μ₁.prod μ₂).prod (Measure.count : Measure (Bool × Bool))) (μ₁.prod μ₂) normG normK a := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact (hAt.2 a (by simp)).1
    · exact (hAt.2 a (by simp)).1
    · exact (hAt.2 a (by simp)).1
    · exact (hAt.2 a (by simp)).1
    · exact hParam.1
  have hJoint (a : RawDirection (Z₁ × Z₂) (Bool × Bool)) (ha : a ∈ ({d₀,d₁,e₀,e₁,dc} : Set (RawDirection (Z₁ × Z₂) (Bool × Bool))))
      (hJD : Definitions.JointPerturbation ((μ₁.prod μ₂).prod (Measure.count : Measure (Bool × Bool))) (μ₁.prod μ₂) p q model P Q
        (((μ₁.prod μ₂).prod (Measure.count : Measure (Bool × Bool))).withDensityᵥ a.1) ((μ₁.prod μ₂).withDensityᵥ a.2)) :=
    joint_perturbation_treated_model (μ₁.prod μ₂) model P Q p q hp hAll a.1 a.2 (hFinite a ha).1 (hFinite a ha).2.1 (hSupport a ha) hJD
  have hFourFive (a : RawDirection (Z₁ × Z₂) (Bool × Bool))
      (ha : a ∈ ({d₀,d₁,e₀,e₁} : Set (RawDirection (Z₁ × Z₂) (Bool × Bool)))) :
      a ∈ ({d₀,d₁,e₀,e₁,dc} : Set (RawDirection (Z₁ × Z₂) (Bool × Bool))) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha ⊢
    rcases ha with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  have hAtHard : Assumptions.MainDirectionsAt μ₁ μ₂ (Measure.count : Measure (Bool × Bool))
      (treatedRestrictionModel model P) P Q p q normG normK d₀ d₁ e₀ e₁ ct := by
    refine ⟨hAt.1,?_⟩
    intro a ha
    exact ⟨(hAt.2 a ha).1,hJoint a (hFourFive a ha) (hAt.2 a ha).2⟩
  have hModSupport (a : RawDirection (Z₁ × Z₂) (Bool × Bool))
      (ha : a ∈ ({d₀,d₁,e₀,e₁,dc} : Set (RawDirection (Z₁ × Z₂) (Bool × Bool)))) (ψ : Z₁ → ℝ) :
      ∀ o,o.2.1=true → (modulateRaw ψ a).1 o=0 := by
    intro o ho
    change ψ o.1.1*a.1 o=0
    rw [hSupport a ha o ho,mul_zero]
  have hTwoHard : Assumptions.TwoStepFeasibility μ₁ μ₂ (Measure.count : Measure (Bool × Bool)) M
      (treatedRestrictionModel model P) P Q phat qhat d₀ d₁ e₀ e₁ ct := by
    intro ψ hψ hBound
    obtain ⟨hD,hE⟩ := hTwo ψ hψ hBound
    constructor
    · intro hC0 hC1
      exact presented_rectangle_treated_model μ₁ μ₂ M model P Q phat qhat hpRaw _ _
        (hModSupport d₀ (by simp) ψ) (hModSupport d₁ (by simp) ψ) ct ct (hD hC0 hC1)
    · intro hC0 hC1
      exact presented_rectangle_treated_model μ₁ μ₂ M model P Q phat qhat hpRaw _ _
        (hModSupport e₀ (by simp) ψ) (hModSupport e₁ (by simp) ψ) ct ct (hE hC0 hC1)
  have hParamHard : Assumptions.ParametricDirectionAt μ₁ μ₂ (Measure.count : Measure (Bool × Bool))
      (treatedRestrictionModel model P) P Q p q normG normK χ dc :=
    ⟨hParam.1,hJoint dc (by simp) hParam.2.1,hParam.2.2⟩
  have hModHard : Assumptions.MainModulation μ₁ μ₂ (Measure.count : Measure (Bool × Bool))
      (treatedRestrictionModel model P) P Q d₀ d₁ e₀ e₁ dc := by
    intro a ha
    exact modulation_path_treated_model μ₁ μ₂ model P Q p hp hAll a.1 a.2
      (hFinite a ha).1 (hFinite a ha).2.1 (hSupport a ha) (hMods a ha)
  refine ⟨d₀,d₁,e₀,e₁,dc,ct,hAtHard,hInv,hTwoHard,hCurv,hParamHard,(fun _ => hModHard),?_⟩
  intro hFalse
  cases hFalse

open AttRawDirectionComponents AttLiftedFeasibilityComponents AttMainDirectionComponents
universe v

/-- Assume [the density representation `RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat`](hyp:hp), and [the overlap constant strictly between zero and one half (`Assumptions.AttConstant c`)](hyp:hc), and [the identity `Assumptions.AttAnchorOverlap (fun o => phat (o.1.1,(o.1.2,o.2))) c`](hyp:hOverlap), and [the identity `Assumptions.AttAnchorMarginalBounds (fun o => phat (o.1.1,(o.1.2,o.2))) (applicationDensity μX (fun _ => True) (attTargetLaw P)) l u`](hyp:hBounds), and [a probability covariate reference admitting the specified nondegeneracy structure with parameter ten (`Assumptions.AttSlicingNondegeneracy μX`)](hyp:hNondeg), and [positivity `0 < r`](hyp:hr). Then [For the lifted ATT anchor and target laws, there is one tuple of five raw directions with a positive common cap, finite feasible main paths, designated nuisance invariance, two centered-modulation rectangles, nonzero mixed target curvatures, a nonzero feasible parametric target derivative, and bounded centered modulation; every member of this same tuple has training density identically zero on treated observations](goal).

Exposes the original explicitly constructed shared main tuple together with joint control support for every witness,without inferring support from an existential statement. -/
lemma concrete_att_supported_main_tuple {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat)
    (c l u r : ℝ) (hc : Assumptions.AttConstant c)
    (hOverlap : Assumptions.AttAnchorOverlap (fun o => phat (o.1.1,(o.1.2,o.2))) c)
    (hBounds : Assumptions.AttAnchorMarginalBounds (fun o => phat (o.1.1,(o.1.2,o.2)))
      (applicationDensity μX (fun _ => True) (attTargetLaw P)) l u)
    (hNondeg : Assumptions.AttSlicingNondegeneracy μX) (hr : 0 < r) :
    let ell := l*c^2
    let μ := (μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))
    let ν := μX.prod (Measure.count : Measure PUnit.{v+1})
    let Phat : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) := liftAbsentLaw P
    let Qhat : ProbabilityMeasure (X × PUnit.{v+1}) := liftAbsentTarget (attTargetLaw P)
    let pSel : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → (X × PUnit.{v+1}) × (Bool × Bool) → ℝ :=
      absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
    let qSel := applicationDensity ν (fun _ => True)
    let pHat := fun o : (X × PUnit.{v+1}) × (Bool × Bool) => phat (o.1.1,o.2)
    let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) phat r (ell/2) (2*u)) attTargetLaw
    let γ := fun R => Definitions.selectedGamma attGammaSlice (pSel R)
    let χ := Definitions.CsTargetFunctional (fun z h => h z) γ
    ∃ (d₀ d₁ e₀ e₁ dc : RawDirection (X × PUnit.{v+1}) (Bool × Bool)) (ct : ℝ),
      Assumptions.MainDirectionsAt μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
        model Phat Qhat pSel qSel (ReferenceDirectionNormComponents.referenceDensityGauge μ)
        (ReferenceDirectionNormComponents.referenceDensityGauge ν) d₀ d₁ e₀ e₁ ct ∧
      Assumptions.InvariantDirections pHat (qSel Qhat) attGammaSlice attAlphaSlice d₀ e₀ ct ∧
      Assumptions.TwoStepFeasibility μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
        {h | ∀ o,ell/2 ≤ h o ∧ h o ≤ 2*u} model Phat Qhat pHat (qSel Qhat) d₀ d₁ e₀ e₁ ct ∧
      Assumptions.MixedCurvatureNonzero μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
        Phat Qhat χ d₀ d₁ e₀ e₁ ∧
      Assumptions.ParametricDirectionAt μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
        model Phat Qhat pSel qSel (ReferenceDirectionNormComponents.referenceDensityGauge μ)
        (ReferenceDirectionNormComponents.referenceDensityGauge ν) χ dc ∧
      Assumptions.MainModulation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
        model Phat Qhat d₀ d₁ e₀ e₁ dc ∧
      ∀ a ∈ ({d₀,d₁,e₀,e₁,dc} : Set (RawDirection (X × PUnit.{v+1}) (Bool × Bool))),∀ o,o.2.1=true → a.1 o=0 := by
  classical
  dsimp only
  let ell := l*c^2
  let μ := (μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))
  let ν := μX.prod (Measure.count : Measure PUnit.{v+1})
  let Phat : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) := liftAbsentLaw P
  let Qhat : ProbabilityMeasure (X × PUnit.{v+1}) := liftAbsentTarget (attTargetLaw P)
  let pSel : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → (X × PUnit.{v+1}) × (Bool × Bool) → ℝ :=
    absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
  let qSel := applicationDensity ν (fun _ => True)
  let pHat := fun o : (X × PUnit.{v+1}) × (Bool × Bool) => phat (o.1.1,o.2)
  let qhat := qSel Qhat
  let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
    (fun _ => True) phat r (ell/2) (2*u)) attTargetLaw
  let γ := fun R => Definitions.selectedGamma attGammaSlice (pSel R)
  let χ := Definitions.CsTargetFunctional (fun z h => h z) γ
  let nG := ReferenceDirectionNormComponents.referenceDensityGauge μ
  let nK := ReferenceDirectionNormComponents.referenceDensityGauge ν
  have hell : 0 < ell := mul_pos hBounds.1 (sq_pos_of_pos hc.1)
  have hPoint : ∀ o,ell ≤ phat o ∧ phat o ≤ u := original_anchor_cell_bounds phat _ c l u hc hOverlap hBounds
  have hTreated := AttLawComponents.represented_treated_positive μX P phat hp
    (ae_of_all _ fun o => lt_of_lt_of_le hell (hPoint o).1)
  have hFlatQ := AttTargetDensityComponents.selected_target_represents μX P phat hp hTreated
  have hq : RepresentsDensity ν Qhat qhat := AttPresentationComponents.selected_target_lift_represents μX (attTargetLaw P) _ hFlatQ
  obtain ⟨_hqI,_hqMass,φ,hφ,hAbs,hSq,hCenter,_hTargetCenter⟩ :=
    original_anchor_balanced_sign μX P phat hp c l u hc hOverlap hBounds hNondeg Qhat qhat hq
  have hBound : ∀ x,|φ x| ≤ 1 := fun x => (hAbs x).le
  let d := controlProportionalDirection pHat φ
  let e := controlMeanDirection pHat φ
  let dc := controlMeanDirection pHat (fun _ => 1)
  obtain ⟨ct,_hct,_hHalf,hAt,hInv,hTwo,hMods,hFC,hJC,hRect,hRectRev,hRectC⟩ :=
    concrete_control_feasible_tuple μX P phat hp Qhat qhat rfl hq hTreated ell u r hell hBounds.2.1 hr hPoint φ hφ hBound hCenter
  have hFD := (hAt.2 d (by simp [d,pHat])).1
  have hFE := (hAt.2 e (by simp [e,pHat])).1
  have hLoc := Case1GapComponents.regular_rectangle_local_directions μX (Measure.count : Measure PUnit.{v+1})
    (Measure.count : Measure (Bool × Bool)) _ model Phat Qhat pHat pHat qhat qhat nG nK d e r hFD hFE hRect
  have hLocC := (Case1GapComponents.regular_rectangle_local_directions μX (Measure.count : Measure PUnit.{v+1})
    (Measure.count : Measure (Bool × Bool)) _ model Phat Qhat pHat pHat qhat qhat nG nK dc dc r hFC hFC hRectC).1
  obtain ⟨a,ha,hSeg⟩ := hLoc.1.2
  have hBase := Case1FeasibilityComponents.regular_base_of_segment μX (Measure.count : Measure PUnit.{v+1})
    (Measure.count : Measure (Bool × Bool)) _ model Phat Qhat pHat pHat qhat qhat d r a ha.le hSeg
  have hAdAll := fun (PQ : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit.{v+1}))
      (hPQ : PQ ∈ model) => AttPresentationComponents.att_lifted_candidate_admissible μX P phat hp r (ell/2) (2*u) (half_pos hell) PQ.1 PQ.2 hPQ
  have hQB (PQ : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit.{v+1}))
      (hPQ : PQ ∈ model) : ∀ᵐ z ∂ν,|qSel PQ.2 z| ≤ (2*u)/(ell/2) := by
    have h := AttScoreComponents.full_model_target_bounds μX phat r (ell/2) (2*u) (half_pos hell) PQ.1 PQ.2 hPQ
    filter_upwards [h] with z hz
    change 2*(ell/2) ≤ qSel PQ.2 z ∧ qSel PQ.2 z ≤ (2*u)/(ell/2) at hz
    rw [abs_of_nonneg ((mul_pos (by norm_num : (0 : ℝ) < 2) (half_pos hell)).le.trans hz.1)]
    exact hz.2
  have hRep := AttOwnerSliceComponents.target_slice_representation μX (ell/2) (2*u) (half_pos hell) model pSel qSel hAdAll
  have hG := ReferenceDirectionNormComponents.gauge_isDirectionNorm μ
  have hK := ReferenceDirectionNormComponents.gauge_isDirectionNorm ν
  have hMass : ∀ z : X × PUnit.{v+1},pHat (z,(false,false))+pHat (z,(false,true)) ≠ 0 := by
    intro z
    change phat (z.1,(false,false))+phat (z.1,(false,true)) ≠ 0
    linarith [(hPoint (z.1,(false,false))).1,(hPoint (z.1,(false,true))).1]
  obtain ⟨hMixed,hMixedRev,hFirst⟩ := control_statistical_derivative_witnesses μX (ell/2) (2*u) ((2*u)/(ell/2)) (half_pos hell)
    model pSel qSel hAdAll hQB γ hRep pHat qhat nG nK hG hK r Phat Qhat pHat qhat hBase φ hSq hMass
    hLoc.1 hLoc.2 hLocC hRect hRectRev hRectC
  have hSuppD : ∀ o : (X × PUnit.{v+1}) × (Bool × Bool),o.2.1=true → d.1 o=0 := by
    rintro ⟨z,D,Y⟩ hD
    change D=true at hD
    subst D
    exact (directions_control_support pHat φ).1 z Y
  have hSuppE : ∀ o : (X × PUnit.{v+1}) × (Bool × Bool),o.2.1=true → e.1 o=0 := by
    rintro ⟨z,D,Y⟩ hD
    change D=true at hD
    subst D
    exact (directions_control_support pHat φ).2.1 z Y
  have hSuppC : ∀ o : (X × PUnit.{v+1}) × (Bool × Bool),o.2.1=true → dc.1 o=0 := by
    rintro ⟨z,D,Y⟩ hD
    change D=true at hD
    subst D
    exact (directions_control_support pHat (fun _ => 1)).2.1 z Y
  refine ⟨d,e,e,d,dc,ct,hAt,hInv,hTwo,?_,⟨hFC,hJC,?_⟩,hMods,?_⟩
  · exact ⟨by rw [hMixed];norm_num,by rw [hMixedRev];norm_num⟩
  · rw [hFirst]
    norm_num
  · intro a ha o ho
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact hSuppD o ho
    · exact hSuppE o ho
    · exact hSuppE o ho
    · exact hSuppD o ho
    · exact hSuppC o ho

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod Measure.count) P phat`)](hyp:hp); [the ATT overlap constant lying strictly between zero and one half (`Assumptions.AttConstant c`)](hyp:hc); [the anchor treatment and control response overlap bounds (`Assumptions.AttAnchorOverlap (fun o => phat (o.1.1, o.1.2, o.2)) c`)](hyp:hOverlap); [positive lower and upper bounds on both the anchor covariate density and the target density (`Assumptions.AttAnchorMarginalBounds (fun o => phat (o.1.1, o.1.2, o.2)) (applicationDensity μX (fun x => True) (attTargetLaw P)) l u`)](hyp:hBounds); [the ATT covariate slicing nondegeneracy (`Assumptions.AttSlicingNondegeneracy μX`)](hyp:hNondeg); [positivity of `r`](hyp:hr). Then [Original ATT source assumptions imply the complete original main tuple on the treated-law-fixed proof subset,with actual paths and every centered modulation](goal). -/
lemma concrete_att_treated_main_directions {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat)
    (c l u r : ℝ) (hc : Assumptions.AttConstant c)
    (hOverlap : Assumptions.AttAnchorOverlap (fun o => phat (o.1.1,(o.1.2,o.2))) c)
    (hBounds : Assumptions.AttAnchorMarginalBounds (fun o => phat (o.1.1,(o.1.2,o.2)))
      (applicationDensity μX (fun _ => True) (attTargetLaw P)) l u)
    (hNondeg : Assumptions.AttSlicingNondegeneracy μX) (hr : 0 < r) :
    let ell := l*c^2
    let μ := (μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))
    let ν := μX.prod (Measure.count : Measure PUnit.{v+1})
    let Phat : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) := liftAbsentLaw P
    let Qhat : ProbabilityMeasure (X × PUnit.{v+1}) := liftAbsentTarget (attTargetLaw P)
    let pSel : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → (X × PUnit.{v+1}) × (Bool × Bool) → ℝ :=
      absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
    let qSel := applicationDensity ν (fun _ => True)
    let pHat := fun o : (X × PUnit.{v+1}) × (Bool × Bool) => phat (o.1.1,o.2)
    let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) phat r (ell/2) (2*u)) attTargetLaw
    let γ := fun R => Definitions.selectedGamma attGammaSlice (pSel R)
    let χ := Definitions.CsTargetFunctional (fun z h => h z) γ
    Assumptions.MainDirectionsWith μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o,ell/2 ≤ h o ∧ h o ≤ 2*u} (treatedRestrictionModel model Phat) Phat Qhat pSel qSel pHat (qSel Qhat)
      (ReferenceDirectionNormComponents.referenceDensityGauge μ) (ReferenceDirectionNormComponents.referenceDensityGauge ν)
      χ attGammaSlice attAlphaSlice true false := by
  classical
  dsimp only
  let ell := l*c^2
  let μ := (μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))
  let ν := μX.prod (Measure.count : Measure PUnit.{v+1})
  let Phat : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) := liftAbsentLaw P
  let Qhat : ProbabilityMeasure (X × PUnit.{v+1}) := liftAbsentTarget (attTargetLaw P)
  let pSel : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → (X × PUnit.{v+1}) × (Bool × Bool) → ℝ :=
    absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
  let qSel := applicationDensity ν (fun _ => True)
  let pHat := fun o : (X × PUnit.{v+1}) × (Bool × Bool) => phat (o.1.1,o.2)
  let qhat := qSel Qhat
  let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
    (fun _ => True) phat r (ell/2) (2*u)) attTargetLaw
  let γ := fun R => Definitions.selectedGamma attGammaSlice (pSel R)
  let χ := Definitions.CsTargetFunctional (fun z h => h z) γ
  let nG := ReferenceDirectionNormComponents.referenceDensityGauge μ
  let nK := ReferenceDirectionNormComponents.referenceDensityGauge ν
  have hell : 0 < ell := mul_pos hBounds.1 (sq_pos_of_pos hc.1)
  have hBase : RepresentsDensity μ Phat (pSel Phat) :=
    AttPresentationComponents.absent_presentation_represents μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat hp P phat hp
  have hRaw : RepresentsDensity μ Phat pHat :=
    AttPresentationComponents.joint_density_lift μX (Measure.count : Measure (Bool × Bool)) P phat hp
  have hAll (R : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool))) (S : ProbabilityMeasure (X × PUnit.{v+1}))
      (hRS : (R,S) ∈ model) : RepresentsDensity μ R (pSel R) :=
    (AttPresentationComponents.att_lifted_candidate_admissible μX P phat hp r (ell/2) (2*u) (half_pos hell) R S hRS).2.1
  obtain ⟨d₀,d₁,e₀,e₁,dc,ct,hAt,hInv,hTwo,hCurv,hParam,hMods,hSupport⟩ :=
    concrete_att_supported_main_tuple μX P phat hp c l u r hc hOverlap hBounds hNondeg hr
  exact main_conditions_treated_model μX (Measure.count : Measure PUnit.{v+1}) {h | ∀ o,ell/2 ≤ h o ∧ h o ≤ 2*u}
    model Phat Qhat pSel qSel pHat (qSel Qhat) hBase hRaw hAll nG nK χ attGammaSlice attAlphaSlice
    d₀ d₁ e₀ e₁ dc ct hAt hInv hTwo hCurv hParam hMods hSupport

/-- With [`phat` representing the density of `P` relative to `(μX.prod Measure.count)`](hyp:hp); [the overlap constant lying strictly between zero and one half for `c`](hyp:hc); [pointwise bounds between c and 1-c for the density-defined propensity and both arm means for `(fun o => phat (o.1.1, o.1.2, o.2)) c`](hyp:hOverlap); [positive lower and upper constants bounding both the binary training covariate mass and target density at every point for `(fun o => phat (o.1.1, o.1.2, o.2)) (applicationDensity μX (fun x => True) (attTargetLaw P)) l u`](hyp:hBounds); [a probability covariate measure admitting an order-ten nondegenerate family for `μX`](hyp:hNondeg); [strict positivity of `r`](hyp:hr), [The proof-only treated-law-fixed subset has the complete original ATT analytical framework and actual main tuple with unchanged selectors,score and norms](goal). -/
lemma concrete_att_treated_application_framework {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat)
    (c l u r : ℝ) (hc : Assumptions.AttConstant c)
    (hOverlap : Assumptions.AttAnchorOverlap (fun o => phat (o.1.1,(o.1.2,o.2))) c)
    (hBounds : Assumptions.AttAnchorMarginalBounds (fun o => phat (o.1.1,(o.1.2,o.2)))
      (applicationDensity μX (fun _ => True) (attTargetLaw P)) l u)
    (hNondeg : Assumptions.AttSlicingNondegeneracy μX) (hr : 0 < r) (floor : ℝ) :
    let ell := l*c^2
    let Phat : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) := liftAbsentLaw P
    let Qhat : ProbabilityMeasure (X × PUnit.{v+1}) := liftAbsentTarget (attTargetLaw P)
    let pSel : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → (X × PUnit.{v+1}) × (Bool × Bool) → ℝ :=
      absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
    let qSel := applicationDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) (fun _ => True)
    let fullModel := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) phat r (ell/2) (2*u)) attTargetLaw
    let model := treatedRestrictionModel fullModel Phat
    let γ := fun R => Definitions.selectedGamma attGammaSlice (pSel R)
    let χ := Definitions.CsTargetFunctional (fun z h => h z) γ
    ApplicationFramework μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o,ell/2 ≤ h o ∧ h o ≤ 2*u} model Phat Qhat pSel qSel attGammaSlice attAlphaSlice
      (fun z h => h z) (fun o a => (if o.2.1 then 0 else 1)*((if o.2.2 then 1 else 0)-a)) χ false floor := by
  classical
  dsimp only
  let ell := l*c^2
  let μ := (μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))
  let ν := μX.prod (Measure.count : Measure PUnit.{v+1})
  let Phat : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) := liftAbsentLaw P
  let Qhat : ProbabilityMeasure (X × PUnit.{v+1}) := liftAbsentTarget (attTargetLaw P)
  let p : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → (X × PUnit.{v+1}) × (Bool × Bool) → ℝ :=
    absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
  let q := applicationDensity ν (fun _ => True)
  let fullModel := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
    (fun _ => True) phat r (ell/2) (2*u)) attTargetLaw
  let model := treatedRestrictionModel fullModel Phat
  let M : Set (PUnit.{v+1} × (Bool × Bool) → ℝ) := {h | ∀ o,ell/2 ≤ h o ∧ h o ≤ 2*u}
  let γ := fun R => Definitions.selectedGamma attGammaSlice (p R)
  let χ := Definitions.CsTargetFunctional (fun z h => h z) γ
  let nG := ReferenceDirectionNormComponents.referenceDensityGauge μ
  let nK := ReferenceDirectionNormComponents.referenceDensityGauge ν
  change ApplicationFramework μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
    M model Phat Qhat p q attGammaSlice attAlphaSlice (fun z h => h z) AttScoreComponents.attMeanScore χ false floor
  have hell : 0 < ell := mul_pos hBounds.1 (sq_pos_of_pos hc.1)
  have hG : IsDirectionNorm μ nG := ReferenceDirectionNormComponents.gauge_isDirectionNorm μ
  have hK : IsDirectionNorm ν nK := ReferenceDirectionNormComponents.gauge_isDirectionNorm ν
  have hModG : ∀ (ψ : X → ℝ) (C : ℝ),Measurable ψ → (∀ x,|ψ x| ≤ C) →
      ∀ g : (X × PUnit.{v+1}) × (Bool × Bool) → ℝ,Integrable g μ →
        nG (μ.withDensityᵥ (fun o => ψ o.1.1*g o)) ≤ ENNReal.ofReal C*nG (μ.withDensityᵥ g) := by
    intro ψ C hψ hBound g hg
    exact ReferenceDirectionNormComponents.gauge_modulation μ (fun o => ψ o.1.1) g
      (hψ.comp (measurable_fst.comp measurable_fst)) hg C (fun o => hBound o.1.1)
  have hModK : ∀ (ψ : X → ℝ) (C : ℝ),Measurable ψ → (∀ x,|ψ x| ≤ C) →
      ∀ k : X × PUnit.{v+1} → ℝ,Integrable k ν →
        nK (ν.withDensityᵥ (fun z => ψ z.1*k z)) ≤ ENNReal.ofReal C*nK (ν.withDensityᵥ k) := by
    intro ψ C hψ hBound k hk
    exact ReferenceDirectionNormComponents.gauge_modulation ν (fun z => ψ z.1) k
      (hψ.comp measurable_fst) hk C (fun z => hBound z.1)
  have hPoint := AttLiftedFeasibilityComponents.original_anchor_cell_bounds phat _ c l u hc hOverlap hBounds
  have hLaw : P ∈ applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) phat r (ell/2) (2*u) := by
    refine ⟨phat,hp,True.intro,?_,?_⟩
    · change eLpNorm (fun o => phat o-phat o) ⊤ _ ≤ _
      simp only [sub_self]
      change eLpNorm (0 : X × (Bool × Bool) → ℝ) ⊤ _ ≤ _
      rw [eLpNorm_zero]
      exact bot_le
    · exact ae_of_all _ fun o => ⟨by linarith [(hPoint o).1],by linarith [(hPoint o).2,hBounds.2.1]⟩
  have hFullMem : (Phat,Qhat) ∈ fullModel := ⟨P,hLaw,rfl,rfl⟩
  have hAnchorFull := AttPresentationComponents.att_lifted_candidate_admissible μX P phat hp r (ell/2) (2*u) (half_pos hell) Phat Qhat hFullMem
  have hAnchor := admissible_treated_model μX (Measure.count : Measure PUnit.{v+1}) M fullModel Phat Phat Qhat _ _ hAnchorFull rfl
  have hSelf : p Phat=(fun o => phat (o.1.1,o.2)) := AttUniformNuisanceComponents.absent_anchor_value μX
    (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
  have hAdAll : ∀ PQ ∈ model,Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1})
      (Measure.count : Measure (Bool × Bool)) M model PQ.1 PQ.2 (p PQ.1) (q PQ.2) := by
    intro PQ hPQ
    have hFull := AttPresentationComponents.att_lifted_candidate_admissible μX P phat hp r (ell/2) (2*u) (half_pos hell) PQ.1 PQ.2 hPQ.1
    exact admissible_treated_model μX (Measure.count : Measure PUnit.{v+1}) M fullModel Phat PQ.1 PQ.2 _ _ hFull hPQ.2
  have hQB : ∀ PQ ∈ model,∀ᵐ z ∂ν,|q PQ.2 z| ≤ (2*u)/(ell/2) := by
    intro PQ hPQ
    have h := AttScoreComponents.full_model_target_bounds μX phat r (ell/2) (2*u) (half_pos hell) PQ.1 PQ.2 hPQ.1
    filter_upwards [h] with z hz
    change 2*(ell/2) ≤ q PQ.2 z ∧ q PQ.2 z ≤ (2*u)/(ell/2) at hz
    rw [abs_of_nonneg ((mul_pos (by norm_num : (0 : ℝ) < 2) (half_pos hell)).le.trans hz.1)]
    exact hz.2
  have hOwner := AttOwnerSliceComponents.owner μX (ell/2) (2*u) ((2*u)/(ell/2)) (half_pos hell) model p q hAdAll hQB
  have hSlice := AttOwnerSliceComponents.slice_dependence_of_owner μX M model _ _ _ _ _ _ hOwner
  have hRep := AttOwnerSliceComponents.target_slice_representation μX (ell/2) (2*u) (half_pos hell) model p q hAdAll
  have hRiesz := AttRieszComponents.linear_riesz_objects μX (ell/2) (2*u) ((2*u)/(ell/2)) (half_pos hell) model p q hAdAll hQB
  have hIntegrable := AttRieszComponents.expectations_integrable μX (ell/2) (2*u) ((2*u)/(ell/2)) (half_pos hell) model p q hAdAll hQB
  obtain ⟨d₀,d₁,e₀,e₁,dc,ct,hMain,hInv,hTwo,hCurv,hParam,hMod,hPure⟩ :=
    concrete_att_treated_main_directions μX P phat hp c l u r hc hOverlap hBounds hNondeg hr
  obtain ⟨L₁,L₂,hL₁,hL₂,hFloor,hUniform⟩ := AttUniformNuisanceComponents.uniform_nuisance_regularity
    μX (ell/2) (2*u) ((2*u)/(ell/2)) (half_pos hell) model p q hAdAll hQB Phat (p Phat) (q Qhat) hAnchor.2.1 nG nK hG hK floor
  obtain ⟨hC2,hDeriv,hTaylor,hChanges⟩ := hUniform r ct
  have hDom := AttTargetRegularityComponents.slice_differentiation_under_integral
    μX (ell/2) (2*u) ((2*u)/(ell/2)) (half_pos hell) model p q hAdAll hQB (p Phat) (q Qhat) nG nK hG hK r
  have hTargetC2 := TargetSliceRegularityComponents.target_C2_from_slice_hypotheses μX (Measure.count : Measure PUnit.{v+1})
    (Measure.count : Measure (Bool × Bool)) M model (p Phat) (q Qhat) nG nK r (fun z h => h z) γ
    AttOwnerSliceComponents.attTargetSlice hRep hDom
  obtain ⟨Lχ₂,Lχ₃,hLχ₂,hLχ₃,hHess⟩ := AttTargetHessianComponents.target_hessian_bounds
    μX (ell/2) (2*u) ((2*u)/(ell/2)) (half_pos hell) model p q hAdAll hQB γ hRep (p Phat) (q Qhat) nG nK hG hK
  have hMom : ∀ RS ∈ model,Definitions.ScoreMoment RS.1 γ AttScoreComponents.attMeanScore := by
    intro RS hRS
    have hAd := hAdAll RS hRS
    exact AttScoreComponents.candidate_score_moment μX (ell/2) (2*u) (half_pos hell) model RS.1 RS.2 (p RS.1) (q RS.2) hAd
  refine ⟨nG,nK,AteRieszComponents.referenceFunctionDomain ν,AttOwnerSliceComponents.attTargetSlice,
    r,ct,L₁,L₂,Lχ₂,Lχ₃,d₀,d₁,e₀,e₁,dc,hG,hK,hModG,hModK,hAnchor,
    AttApplicationComponents.att_slice_box_convex (ell/2) (2*u),hOwner,hSlice,hRiesz,hIntegrable,hRep,
    (fun _ _ => rfl),hDom,hFloor,⟨hr,hMain.1,hL₁,hL₂,hLχ₂,hLχ₃⟩,
    hC2,hDeriv,hTaylor,hChanges,hTargetC2,hHess r ct,hMain,?_,?_,hCurv,hParam,hMod rfl,hPure,hMom⟩
  · rw [hSelf]
    exact hInv
  · rw [hSelf]
    exact hTwo

/-- Assume [`phat` represents the density of `P` relative to `(μX.prod (Measure.count : Measure (Bool × Bool)))`](hyp:hp); [the overlap constant lies strictly between zero and one half (`Assumptions.AttConstant c`)](hyp:hc); [the binary propensity and both binary arm means lie pointwise between the margin and one minus that margin (`Assumptions.AttAnchorOverlap (fun o => phat (o.1.1,(o.1.2,o.2))) c`)](hyp:hOverlap); [both positive constants bound the binary covariate mass and the target covariate density pointwise (`Assumptions.AttAnchorMarginalBounds (fun o => phat (o.1.1,(o.1.2,o.2))) (applicationDensity μX (fun _ => True) (attTargetLaw P)) l u`)](hyp:hBounds); [`μX` is a probability reference admitting the specified ten-dimensional nondegenerate slicing object](hyp:hNondeg); [`r` is positive](hyp:hr); [`ξ` lies strictly between one half and one](hyp:hξ); [`cmin` is positive](hyp:hFloor). Then [Original ATT assumptions yield a genuine control-mean lower bound on the treated-law-fixed proof subset itself,including its parametric term and every original radius ordering](goal). -/
lemma concrete_att_treated_control_lower_rate {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat)
    (c l u r : ℝ) (hc : Assumptions.AttConstant c)
    (hOverlap : Assumptions.AttAnchorOverlap (fun o => phat (o.1.1,(o.1.2,o.2))) c)
    (hBounds : Assumptions.AttAnchorMarginalBounds (fun o => phat (o.1.1,(o.1.2,o.2)))
      (applicationDensity μX (fun _ => True) (attTargetLaw P)) l u)
    (hNondeg : Assumptions.AttSlicingNondegeneracy μX) (hr : 0 < r)
    (ξ cmin : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ) (hFloor : 0 < cmin) :
    let ell := l*c^2
    let Phat : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) := liftAbsentLaw P
    let Qhat : ProbabilityMeasure (X × PUnit.{v+1}) := liftAbsentTarget (attTargetLaw P)
    let p : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → (X × PUnit.{v+1}) × (Bool × Bool) → ℝ :=
      absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
    let q := applicationDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) (fun _ => True)
    let fullModel := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) phat r (ell/2) (2*u)) attTargetLaw
    let model := treatedRestrictionModel fullModel Phat
    let γ := fun R => Definitions.selectedGamma attGammaSlice (p R)
    let α := fun R S => Definitions.selectedAlpha attAlphaSlice (p R) (q S)
    let χ := Definitions.CsTargetFunctional (fun z h => h z) γ
    ConcreteLowerRate χ γ α model Phat Qhat ξ cmin ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false := by
  classical
  dsimp only
  let ell := l*c^2
  let M : Set (PUnit.{v+1} × (Bool × Bool) → ℝ) := {h | ∀ o,ell/2 ≤ h o ∧ h o ≤ 2*u}
  let μ := (μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))
  let ν := μX.prod (Measure.count : Measure PUnit.{v+1})
  let Phat : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) := liftAbsentLaw P
  let Qhat : ProbabilityMeasure (X × PUnit.{v+1}) := liftAbsentTarget (attTargetLaw P)
  let p : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → (X × PUnit.{v+1}) × (Bool × Bool) → ℝ :=
    absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
  let q := applicationDensity ν (fun _ => True)
  let fullModel := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
    (fun _ => True) phat r (ell/2) (2*u)) attTargetLaw
  let model := treatedRestrictionModel fullModel Phat
  let coupling := fun R S => (R,S) ∈ model
  let γ := fun R => Definitions.selectedGamma attGammaSlice (p R)
  let α := fun R S => Definitions.selectedAlpha attAlphaSlice (p R) (q S)
  let χ := Definitions.CsTargetFunctional (fun z h => h z) γ
  let νρ := fun R => conditionalScoreDerivative (Measure.count : Measure (Bool × Bool)) (p R) AttScoreComponents.attMeanScore (γ R)
  let νm := fun R S z => -α R S z*νρ R z
  let γC := fun R => selectedFunctionClass ν (γ R)
  let αC := fun R S => selectedFunctionClass ν (α R S)
  let Γγ := fun (x : X) h => selectedFunctionClass (Measure.count : Measure PUnit.{v+1}) (attGammaSlice x h)
  let Γα := fun (x : X) h k => selectedFunctionClass (Measure.count : Measure PUnit.{v+1}) (attAlphaSlice x h k)
  have hell : 0 < ell := mul_pos hBounds.1 (sq_pos_of_pos hc.1)
  have hFrame : ApplicationFramework μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      M model Phat Qhat p q attGammaSlice attAlphaSlice (fun z h => h z) AttScoreComponents.attMeanScore χ false :=
    concrete_att_treated_application_framework μX P phat hp c l u r hc hOverlap hBounds hNondeg hr 0
  have hAdAll : ∀ PQ ∈ model,Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1})
      (Measure.count : Measure (Bool × Bool)) M model PQ.1 PQ.2 (p PQ.1) (q PQ.2) := by
    intro PQ hPQ
    have hFull := AttPresentationComponents.att_lifted_candidate_admissible μX P phat hp r (ell/2) (2*u) (half_pos hell) PQ.1 PQ.2 hPQ.1
    exact admissible_treated_model μX (Measure.count : Measure PUnit.{v+1}) M fullModel Phat PQ.1 PQ.2 _ _ hFull hPQ.2
  have hModelEq : feasibleModel μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) M p q coupling=model :=
    AteConcreteApplicationComponents.selected_feasible_model_eq μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) M model p q hAdAll
  obtain ⟨normG,normK,domain,Φ,rReg,ct,L₁,L₂,Lχ₂,Lχ₃,d₀,d₁,e₀,e₁,dc,
    hG,hK,hModG,hModK,hAnchor,hConv,hOwner,hSlice,hRiesz,hInt,hRep,_hChiEq,hDom,_hFloorFrame,hNeigh,
    hC2,hDeriv,hTaylor,hChange,hTargetC2,hHessian,hAt,hInv,hTwo,hCurv,hParam,hMod,hPure,hScore⟩ := hFrame
  have hDirections : Assumptions.MainDirectionsWith μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      M model Phat Qhat p q (p Phat) (q Qhat) normG normK χ attGammaSlice attAlphaSlice true false :=
    ⟨d₀,d₁,e₀,e₁,dc,ct,hAt,hInv,hTwo,hCurv,hParam,(fun _ => hMod),hPure⟩
  have hSelf : p Phat=(fun o => phat (o.1.1,o.2)) := AttUniformNuisanceComponents.absent_anchor_value μX
    (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
  have hPoint := AttLiftedFeasibilityComponents.original_anchor_cell_bounds phat _ c l u hc hOverlap hBounds
  let b₁ := max (2*u) ((2*u)/(ell/2))
  have hb₁ : ell/2 ≤ b₁ := by
    obtain ⟨o⟩ := P.nonempty
    have hL : ell/2 ≤ 2*u := by linarith [(hPoint o).1,(hPoint o).2,hBounds.2.1]
    exact hL.trans (le_max_left _ _)
  have hDensity : Assumptions.DensityBounded μ ν Phat Qhat (p Phat) (q Qhat) := by
    refine ⟨ell/2,b₁,hAnchor.2.1,hAnchor.2.2.1,half_pos hell,hb₁,?_,?_⟩
    · rw [hSelf]
      exact ae_of_all _ fun o => ⟨by linarith [(hPoint (o.1.1,o.2)).1],
        (hPoint (o.1.1,o.2)).2.trans ((by linarith [hBounds.2.1] : u ≤ 2*u).trans (le_max_left _ _))⟩
    · have hB := AttScoreComponents.full_model_target_bounds μX phat r (ell/2) (2*u) (half_pos hell) Phat Qhat hAnchor.1.1
      filter_upwards [hB] with z hz
      change 2*(ell/2) ≤ q Qhat z ∧ q Qhat z ≤ (2*u)/(ell/2) at hz
      exact ⟨by linarith [hz.1],hz.2.trans (le_max_right _ _)⟩
  have hNontrivial : Assumptions.CondSpaceNontrivial μX := by
    simpa only [Assumptions.CondSpaceNontrivial,Definitions.NondegeneracyIndex] using Classical.choice hNondeg.2
  obtain ⟨_δ,_hδ,C,hC,hRate⟩ := MainMixedBias
    (μ₁ := μX) (μ₂ := (Measure.count : Measure PUnit.{v+1})) (μW := (Measure.count : Measure (Bool × Bool)))
    (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat)
    (normG := normG) (normK := normK) (m₁ := (fun z h => h z)) (ρ := AttScoreComponents.attMeanScore)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γC) (αClass := αC)
    (Γγ := Γγ) (Γα := Γα) (valueγ := attGammaSlice) (valueα := attAlphaSlice)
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
    (h_affine := AttScoreComponents.score_affine)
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

end Papers.GeneralFunctional.AttHardClassComponents
