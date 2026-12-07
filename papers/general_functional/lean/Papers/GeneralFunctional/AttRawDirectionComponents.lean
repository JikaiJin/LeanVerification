module
public import Papers.GeneralFunctional.AttTargetHessianComponents
public import Papers.GeneralFunctional.AttControlPreservationComponents
public import Papers.GeneralFunctional.AteRawDirectionComponents
public import Papers.GeneralFunctional.SimultaneousBalanceComponents

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
namespace Papers.GeneralFunctional.AttRawDirectionComponents

universe v

/-- Assume [the conditioning reference has a nondegenerate slicing object at the designated nondegeneracy index (`Assumptions.CondSpaceNontrivial μ`)](hyp:hNondeg); [for every `i`, `(w i)` is integrable under `μ`](hyp:hw). Then [Constructs one measurable sign balancing both supplied integrable weights, with absolute value and square exactly one everywhere](goal). -/
lemma balanced_sign {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (hNondeg : Assumptions.CondSpaceNontrivial μ) (w : Bool → X → ℝ)
    (hw : ∀ i, Integrable (w i) μ) :
    ∃ φ : X → ℝ,Measurable φ ∧ (∀ x,|φ x|=1) ∧ (∀ x,(φ x)^2=1) ∧
      ∀ i : Bool,(∫ x,φ x*w i x ∂μ)=0 := by
  classical
  obtain ⟨B,hB,_hDisjoint,_hCover,hBalance⟩ :=
    SimultaneousBalanceComponents.finite_family_balance μ hNondeg w hw (by norm_num) 1
  let S := B (0 : Fin (2^1))
  have hS : MeasurableSet S := hB _
  let φ : X → ℝ := fun x => if x ∈ S then 1 else -1
  have hφ : Measurable φ := measurable_const.piecewise hS measurable_const
  refine ⟨φ,hφ,?_,?_,?_⟩
  · intro x
    by_cases hx : x ∈ S <;> simp [φ,hx]
  · intro x
    by_cases hx : x ∈ S <;> simp [φ,hx]
  · intro i
    have hEq : (fun x => φ x*w i x)=(fun x => 2*S.indicator (w i) x-w i x) := by
      funext x
      by_cases hx : x ∈ S
      · simp only [φ,if_pos hx,one_mul,Set.indicator_of_mem hx]
        ring
      · simp [φ,hx]
    rw [hEq,integral_sub (((hw i).indicator hS).const_mul 2) (hw i),integral_const_mul,integral_indicator hS]
    have hb := hBalance (0 : Fin (2^1)) i
    change (∫ x in S,w i x ∂μ)=_ at hb
    norm_num at hb
    linarith

/-- For [the function `p` with type `(X × PUnit.{v+1}) × (Bool × Bool) → ℝ`](hyp:p), and [the function `φ` with type `X → ℝ`](hyp:φ), [Define the control-only proportional direction by multiplying the training density by the covariate profile in the control arm, setting it to zero in the treated arm, and taking zero target direction](goal).

Defines the control-only proportional joint-density direction with an identically zero target companion. -/
noncomputable def controlProportionalDirection {X : Type*}
    (p : (X × PUnit.{v+1}) × (Bool × Bool) → ℝ) (φ : X → ℝ) : RawDirection (X × PUnit.{v+1}) (Bool × Bool) :=
  (fun o => (if o.2.1 then (0 : ℝ) else 1)*φ o.1.1*p o,fun _ => 0)

/-- For [the lifted binary joint density `p`](hyp:p), [the covariate modulation profile `φ`](hyp:φ), define [the control-only mean direction with joint density equal to the control indicator times the signed outcome indicator times φ times the control arm mass, and target density identically zero](goal).

Defines the control-only outcome-mean joint-density direction with an identically zero target companion. -/
noncomputable def controlMeanDirection {X : Type*}
    (p : (X × PUnit.{v+1}) × (Bool × Bool) → ℝ) (φ : X → ℝ) : RawDirection (X × PUnit.{v+1}) (Bool × Bool) :=
  (fun o => (if o.2.1 then (0 : ℝ) else 1)*(if o.2.2 then (1 : ℝ) else -1)*φ o.1.1*
    (p (o.1,(false,false))+p (o.1,(false,true))),fun _ => 0)

/-- With [measurability of `p`](hyp:hp); [measurability of `φ`](hyp:hφ), [Proves measurability of both components of both explicit raw directions](goal). -/
lemma directions_measurable {X : Type*} [MeasurableSpace X]
    (p : (X × PUnit.{v+1}) × (Bool × Bool) → ℝ) (φ : X → ℝ) (hp : Measurable p) (hφ : Measurable φ) :
    Measurable (controlProportionalDirection p φ).1 ∧ Measurable (controlProportionalDirection p φ).2 ∧
    Measurable (controlMeanDirection p φ).1 ∧ Measurable (controlMeanDirection p φ).2 := by
  have hMask : Measurable (fun b : Bool => if b then (0 : ℝ) else 1) := measurable_of_countable _
  have hSign : Measurable (fun b : Bool => if b then (1 : ℝ) else -1) := measurable_of_countable _
  have hC : Measurable (fun o : (X × PUnit.{v+1}) × (Bool × Bool) =>
      p (o.1,(false,false))+p (o.1,(false,true))) :=
    (hp.comp (measurable_fst.prodMk measurable_const)).add (hp.comp (measurable_fst.prodMk measurable_const))
  exact ⟨((hMask.comp (measurable_fst.comp measurable_snd)).mul (hφ.comp (measurable_fst.comp measurable_fst))).mul hp,
    measurable_const,(((hMask.comp (measurable_fst.comp measurable_snd)).mul
      (hSign.comp (measurable_snd.comp measurable_snd))).mul (hφ.comp (measurable_fst.comp measurable_fst))).mul hC,
    measurable_const⟩

/-- Assume [`U` is nonnegative](hyp:hU); [for every `o`, `|p o|` is at most `U`](hyp:hp); [for every `x`, `|φ x|` is at most `1`](hyp:hφ). Then [Bounds both raw joint profiles uniformly from a bounded base density and a bounded covariate multiplier](goal). -/
lemma directions_bounded {X : Type*}
    (p : (X × PUnit.{v+1}) × (Bool × Bool) → ℝ) (φ : X → ℝ) (U : ℝ) (hU : 0 ≤ U)
    (hp : ∀ o,|p o| ≤ U) (hφ : ∀ x,|φ x| ≤ 1) :
    (∀ o,|(controlProportionalDirection p φ).1 o| ≤ 2*U) ∧
      (∀ o,|(controlMeanDirection p φ).1 o| ≤ 2*U) := by
  constructor
  · intro o
    change |(if o.2.1 then (0 : ℝ) else 1)*φ o.1.1*p o| ≤ 2*U
    cases o.2.1
    · simp only [Bool.false_eq_true,↓reduceIte,one_mul,abs_mul]
      have h := mul_le_mul (hφ o.1.1) (hp o) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      exact h.trans (by simpa only [one_mul] using (show U ≤ 2*U by linarith))
    · simp only [↓reduceIte,zero_mul,abs_zero]
      positivity
  · intro o
    have hCtrl : |p (o.1,(false,false))+p (o.1,(false,true))| ≤ 2*U :=
      (abs_add_le _ _).trans (by linarith [hp (o.1,(false,false)),hp (o.1,(false,true))])
    have hSign : |(if o.2.2 then (1 : ℝ) else -1)|=1 := by cases o.2.2 <;> norm_num
    change |(if o.2.1 then (0 : ℝ) else 1)*(if o.2.2 then (1 : ℝ) else -1)*φ o.1.1*
      (p (o.1,(false,false))+p (o.1,(false,true)))| ≤ 2*U
    cases o.2.1
    · simp only [Bool.false_eq_true,↓reduceIte,one_mul,abs_mul,hSign,one_mul]
      exact (mul_le_mul (hφ o.1.1) hCtrl (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).trans_eq (one_mul _)
    · simp only [↓reduceIte,zero_mul,abs_zero]
      positivity

/-- With [for every `(z : X × PUnit.{v + 1})`, nonvanishing of `p (z, false, false) + p (z, false, true)`](hyp:hMass); [for every `(x : X)`, nonvanishing of `1 + t * φ x`](hyp:hScale), [Proves exact raw control-regression invariance along the proportional direction wherever the common scale remains nonzero](goal). -/
lemma proportional_gamma_invariance {X : Type*}
    (p : (X × PUnit.{v+1}) × (Bool × Bool) → ℝ) (q : X × PUnit.{v+1} → ℝ) (φ : X → ℝ) (t : ℝ)
    (hMass : ∀ z,p (z,(false,false))+p (z,(false,true)) ≠ 0)
    (hScale : ∀ x,1+t*φ x ≠ 0) :
    rawGamma attGammaSlice (Definitions.affineDensity p (controlProportionalDirection p φ).1 t)
      (Definitions.affineDensity q (controlProportionalDirection p φ).2 t)=rawGamma attGammaSlice p q := by
  funext z
  change Definitions.selectedGamma attGammaSlice (Definitions.affineDensity p (controlProportionalDirection p φ).1 t) z =
    Definitions.selectedGamma attGammaSlice p z
  rw [AttScoreComponents.selected_gamma_formula,AttScoreComponents.selected_gamma_formula]
  simp only [Definitions.affineDensity,controlProportionalDirection,Bool.false_eq_true,↓reduceIte,one_mul]
  have hDen : p (z,(false,false))+t*(φ z.1*p (z,(false,false)))+
      (p (z,(false,true))+t*(φ z.1*p (z,(false,true)))) =
      (1+t*φ z.1)*(p (z,(false,false))+p (z,(false,true))) := by ring
  rw [hDen]
  field_simp [hMass z,hScale z.1]

/-- Assume [for every `z`, `p (z,(false,false))+p (z,(false,true))` differs from `0`](hyp:hMass). Then [Identifies the exact affine raw control-regression curve along the mean direction at nonzero control mass](goal). -/
lemma mean_gamma_curve {X : Type*}
    (p : (X × PUnit.{v+1}) × (Bool × Bool) → ℝ) (q : X × PUnit.{v+1} → ℝ) (φ : X → ℝ) (t : ℝ)
    (hMass : ∀ z,p (z,(false,false))+p (z,(false,true)) ≠ 0) :
    rawGamma attGammaSlice (Definitions.affineDensity p (controlMeanDirection p φ).1 t)
      (Definitions.affineDensity q (controlMeanDirection p φ).2 t) =
        (fun z => rawGamma attGammaSlice p q z+t*φ z.1) := by
  funext z
  change Definitions.selectedGamma attGammaSlice (Definitions.affineDensity p (controlMeanDirection p φ).1 t) z =
    Definitions.selectedGamma attGammaSlice p z+t*φ z.1
  rw [AttScoreComponents.selected_gamma_formula,AttScoreComponents.selected_gamma_formula]
  simp only [Definitions.affineDensity,controlMeanDirection,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul]
  have hDen : p (z,(false,false))+t*(-φ z.1*(p (z,(false,false))+p (z,(false,true))))+
      (p (z,(false,true))+t*(φ z.1*(p (z,(false,false))+p (z,(false,true))))) = p (z,(false,false))+p (z,(false,true)) := by ring
  rw [hDen]
  field_simp [hMass z]

/-- [Proves exact target-dependent raw auxiliary invariance along the mean direction at every real time](goal). -/
lemma mean_alpha_invariance {X : Type*}
    (p : (X × PUnit.{v+1}) × (Bool × Bool) → ℝ) (q : X × PUnit.{v+1} → ℝ) (φ : X → ℝ) (t : ℝ) :
    rawAlpha attAlphaSlice (Definitions.affineDensity p (controlMeanDirection p φ).1 t)
      (Definitions.affineDensity q (controlMeanDirection p φ).2 t)=rawAlpha attAlphaSlice p q := by
  funext z
  change Definitions.selectedAlpha attAlphaSlice (Definitions.affineDensity p (controlMeanDirection p φ).1 t)
    (Definitions.affineDensity q (controlMeanDirection p φ).2 t) z = Definitions.selectedAlpha attAlphaSlice p q z
  rw [AttScoreComponents.selected_alpha_formula,AttScoreComponents.selected_alpha_formula]
  simp only [Definitions.affineDensity,controlMeanDirection,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul,mul_zero,add_zero]
  congr 1
  ring

/-- Assume [measurability of `p`](hyp:hp), and [measurability of `φ`](hyp:hφ), and [nonnegativity `0 ≤ U`](hyp:hU), and [the quantified bounds and implications `∀ o,|p o| ≤ U`](hyp:hpB), and [the quantified bounds and implications `∀ x,|φ x| ≤ 1`](hyp:hφB). Then [Proves genuine finiteness of both directions in the explicit reference density gauges using bounded densities](goal).

The conclusion in notation is `FiniteRawDirection ((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) (ReferenceDirectionNormComponents.referenceDensityGauge ((μX.prod Measure.count).prod Measure.count)) (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod Measure.count)) (AttRawDirectionComponents.controlProportionalDirection p φ) ∧ FiniteRawDirection ((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) (ReferenceDirectionNormComponents.referenceDensityGauge ((μX.prod Measure.count).prod Measure.count)) (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod Measure.count)) (AttRawDirectionComponents.controlMeanDirection p φ)`. -/
lemma directions_finite_gauge {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (p : (X × PUnit.{v+1}) × (Bool × Bool) → ℝ) (φ : X → ℝ)
    (hp : Measurable p) (hφ : Measurable φ) (U : ℝ) (hU : 0 ≤ U)
    (hpB : ∀ o,|p o| ≤ U) (hφB : ∀ x,|φ x| ≤ 1) :
    FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool)))
      (μX.prod (Measure.count : Measure PUnit.{v+1}))
      (ReferenceDirectionNormComponents.referenceDensityGauge ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))))
      (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod (Measure.count : Measure PUnit.{v+1}))) (controlProportionalDirection p φ) ∧
    FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool)))
      (μX.prod (Measure.count : Measure PUnit.{v+1}))
      (ReferenceDirectionNormComponents.referenceDensityGauge ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))))
      (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod (Measure.count : Measure PUnit.{v+1}))) (controlMeanDirection p φ) := by
  obtain ⟨hpm,hpk,hmm,hmk⟩ := directions_measurable p φ hp hφ
  obtain ⟨hpBound,hmBound⟩ := directions_bounded p φ U hU hpB hφB
  constructor
  · apply AteRawDirectionComponents.bounded_direction_finite_gauge _ _ _ hpm hpk (2*U) (ae_of_all _ hpBound)
    exact ae_of_all _ fun _ => by change |(0 : ℝ)| ≤ 2*U;simp only [abs_zero];positivity
  · apply AteRawDirectionComponents.bounded_direction_finite_gauge _ _ _ hmm hmk (2*U) (ae_of_all _ hmBound)
    exact ae_of_all _ fun _ => by change |(0 : ℝ)| ≤ 2*U;simp only [abs_zero];positivity

/-- Assume [`(controlProportionalDirection p φ).1` is integrable under `((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool)))`](hyp:hI). Then [Identifies the proportional joint profile total integral with its covariate control-mass weighted integral](goal). -/
lemma proportional_total_integral {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (p : (X × PUnit.{v+1}) × (Bool × Bool) → ℝ) (φ : X → ℝ)
    (hI : Integrable (controlProportionalDirection p φ).1
      ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool)))) :
    (∫ o,(controlProportionalDirection p φ).1 o ∂(μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))) =
      ∫ x,φ x*(p ((x,PUnit.unit),(false,false))+p ((x,PUnit.unit),(false,true))) ∂μX := by
  rw [integral_prod _ hI,integral_prod _ hI.integral_prod_left]
  congr 1
  funext x
  simp [integral_count,Fintype.sum_prod_type,Fintype.univ_bool,controlProportionalDirection]
  ring

/-- Assume [integrability expressed by `Integrable (controlMeanDirection p φ).1 ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool)))`](hyp:hI). Then [Proves that every control-mean profile has zero total joint integral by cancellation of its outcome cells](goal).

The conclusion in notation is `∫ (o : (X × PUnit.{v + 1}) × Bool × Bool), (AttRawDirectionComponents.controlMeanDirection p φ).1 o ∂(μX.prod Measure.count).prod Measure.count = 0`. -/
lemma mean_total_integral {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (p : (X × PUnit.{v+1}) × (Bool × Bool) → ℝ) (φ : X → ℝ)
    (hI : Integrable (controlMeanDirection p φ).1
      ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool)))) :
    (∫ o,(controlMeanDirection p φ).1 o ∂(μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))) = 0 := by
  rw [integral_prod _ hI]
  have hFiber (z : X × PUnit.{v+1}) : (∫ w : Bool × Bool,(controlMeanDirection p φ).1 (z,w) ∂Measure.count)=0 := by
    simp [integral_count,Fintype.sum_prod_type,Fintype.univ_bool,controlMeanDirection]
  simp only [hFiber,integral_zero]

/-- Assume [absolute integrability (`Integrable (AttRawDirectionComponents.controlProportionalDirection p φ).1 ((μX.prod Measure.count).prod Measure.count)`)](hyp:hpI); [absolute integrability (`Integrable (AttRawDirectionComponents.controlMeanDirection p φ).1 ((μX.prod Measure.count).prod Measure.count)`)](hyp:hmI); [the equality `∫ (x : X), φ x * (p ((x, PUnit.unit), false, false) + p ((x, PUnit.unit), false, true)) ∂μX = 0`](hyp:hCenter). Then [Proves both original raw signed-mass centering conditions from the control-weight balance and integrability](goal).

In notation: `RawCentered μX Measure.count Measure.count (AttRawDirectionComponents.controlProportionalDirection p φ) ∧ RawCentered μX Measure.count Measure.count (AttRawDirectionComponents.controlMeanDirection p φ)`. -/
lemma directions_centered {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (p : (X × PUnit.{v+1}) × (Bool × Bool) → ℝ) (φ : X → ℝ)
    (hpI : Integrable (controlProportionalDirection p φ).1
      ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))))
    (hmI : Integrable (controlMeanDirection p φ).1
      ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))))
    (hCenter : (∫ x,φ x*(p ((x,PUnit.unit),(false,false))+p ((x,PUnit.unit),(false,true))) ∂μX)=0) :
    RawCentered μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) (controlProportionalDirection p φ) ∧
    RawCentered μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) (controlMeanDirection p φ) := by
  constructor
  · constructor
    · rw [withDensityᵥ_apply hpI MeasurableSet.univ,Measure.restrict_univ,proportional_total_integral μX p φ hpI,hCenter]
    · change ((μX.prod (Measure.count : Measure PUnit.{v+1})).withDensityᵥ (0 : X × PUnit.{v+1} → ℝ)) Set.univ=0
      rw [withDensityᵥ_zero]
      rfl
  · constructor
    · rw [withDensityᵥ_apply hmI MeasurableSet.univ,Measure.restrict_univ,mean_total_integral μX p φ hmI]
    · change ((μX.prod (Measure.count : Measure PUnit.{v+1})).withDensityᵥ (0 : X × PUnit.{v+1} → ℝ)) Set.univ=0
      rw [withDensityᵥ_zero]
      rfl

/-- [Proves both profiles vanish on treated observations and both target companions vanish everywhere](goal). -/
lemma directions_control_support {X : Type*}
    (p : (X × PUnit.{v+1}) × (Bool × Bool) → ℝ) (φ : X → ℝ) :
    (∀ z y,(controlProportionalDirection p φ).1 (z,(true,y))=0) ∧
    (∀ z y,(controlMeanDirection p φ).1 (z,(true,y))=0) ∧
    (controlProportionalDirection p φ).2=0 ∧ (controlMeanDirection p φ).2=0 := by
  simp [controlProportionalDirection,controlMeanDirection]
  rfl

/-- [Proves symmetry of the original ATT mixed integrand including at zero denominators](goal). -/
lemma target_mixed_integrand_symmetry {X : Type*}
    (p : (X × PUnit.{v+1}) × (Bool × Bool) → ℝ) (q : X × PUnit.{v+1} → ℝ)
    (d e : RawDirection (X × PUnit.{v+1}) (Bool × Bool)) :
    AttTargetHessianComponents.attTargetMixedIntegrand p q d e=
      AttTargetHessianComponents.attTargetMixedIntegrand p q e d := by
  funext x
  dsimp only [AttTargetHessianComponents.attTargetMixedIntegrand]
  ring

/-- With [nonvanishing of `p ((x, PUnit.unit), false, false) + p ((x, PUnit.unit), false, true)`](hyp:hMass), [Computes the proposed pair mixed integrand as minus target density times multiplier squared at nonzero control mass, without assuming statistical feasibility](goal). -/
lemma direction_mixed_integrand_value {X : Type*}
    (p : (X × PUnit.{v+1}) × (Bool × Bool) → ℝ) (q : X × PUnit.{v+1} → ℝ)
    (φ : X → ℝ) (x : X)
    (hMass : p ((x,PUnit.unit),(false,false))+p ((x,PUnit.unit),(false,true)) ≠ 0) :
    AttTargetHessianComponents.attTargetMixedIntegrand p q
      (controlProportionalDirection p φ) (controlMeanDirection p φ) x = -q (x,PUnit.unit)*(φ x)^2 := by
  simp only [AttTargetHessianComponents.attTargetMixedIntegrand,controlProportionalDirection,
    controlMeanDirection,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul,zero_mul,zero_add]
  field_simp [hMass]
  ring

/-- Assume [the pointwise identities or nonvanishing requirements `∀ (z : X × PUnit.{v + 1}), p (z, false, false) + p (z, false, true) ≠ 0`](hyp:hMass). Then [Computes the original raw target slice first derivative along the mean profile as target density times the multiplier](goal).

In notation: `sliceTargetFirst AttOwnerSliceComponents.attTargetSlice p q (AttRawDirectionComponents.controlMeanDirection p φ) x = q (x, PUnit.unit) * φ x`. -/
lemma mean_slice_first_value {X : Type*}
    (p : (X × PUnit.{v+1}) × (Bool × Bool) → ℝ) (q : X × PUnit.{v+1} → ℝ)
    (φ : X → ℝ) (x : X)
    (hMass : ∀ z,p (z,(false,false))+p (z,(false,true)) ≠ 0) :
    sliceTargetFirst AttOwnerSliceComponents.attTargetSlice p q (controlMeanDirection p φ) x =
      q (x,PUnit.unit)*φ x := by
  have hCurve (t : ℝ) : AttOwnerSliceComponents.attTargetSlice x
      (Definitions.ConditionalDensitySlices (Definitions.affineDensity p (controlMeanDirection p φ).1 t)
        (Definitions.affineDensity q (controlMeanDirection p φ).2 t) x).1
      (Definitions.ConditionalDensitySlices (Definitions.affineDensity p (controlMeanDirection p φ).1 t)
        (Definitions.affineDensity q (controlMeanDirection p φ).2 t) x).2 =
      AttOwnerSliceComponents.attTargetSlice x (Definitions.ConditionalDensitySlices p q x).1
        (Definitions.ConditionalDensitySlices p q x).2+t*(q (x,PUnit.unit)*φ x) := by
    change (Definitions.affineDensity q (controlMeanDirection p φ).2 t) (x,PUnit.unit)*
      rawGamma attGammaSlice (Definitions.affineDensity p (controlMeanDirection p φ).1 t)
        (Definitions.affineDensity q (controlMeanDirection p φ).2 t) (x,PUnit.unit) =
      q (x,PUnit.unit)*rawGamma attGammaSlice p q (x,PUnit.unit)+t*(q (x,PUnit.unit)*φ x)
    rw [mean_gamma_curve p q φ t hMass]
    simp only [Definitions.affineDensity,controlMeanDirection,mul_zero,add_zero]
    ring
  unfold sliceTargetFirst
  simp_rw [hCurve]
  exact ((hasDerivAt_mul_const (q (x,PUnit.unit)*φ x)).const_add
    (AttOwnerSliceComponents.attTargetSlice x (Definitions.ConditionalDensitySlices p q x).1
      (Definitions.ConditionalDensitySlices p q x).2)).deriv

end Papers.GeneralFunctional.AttRawDirectionComponents
