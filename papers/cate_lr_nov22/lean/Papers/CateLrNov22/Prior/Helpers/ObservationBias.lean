module
public import Papers.CateLrNov22.Prior.Helpers.ObservationBiasMoments

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

@[expose] public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
noncomputable section
variable {P : Causalean.PO.POSystem} {X : Type*} [MeasurableSpace X]
/-- For [an observation system](hyp:S), [fixed outcome regressions](hyp:hatG), and
[a fixed propensity estimate](hyp:hatM), the [mixed-bias identities](goal)
[form the regression and induced-weight errors](step:1),
[define bias as the conditional mean of the doubly robust pseudo-outcome minus CATE](step:2),
and [require this bias almost surely to equal both the negative conditional mean
of the product of the selected errors and the propensity error times the sum of
the treated regression error divided by the estimated propensity and the control
regression error divided by one minus that propensity](step:3). -/
def assumption_pin_25 (S : ObservationSystem (P := P) (X := X))
    (hatG : Bool → X → ℝ) (hatM : X → ℝ) : Prop :=
    let error := mixed_bias_errors hatG (inducedWeight hatM) (outcomeRegression S) (trueWeight S)
    let bias := fun omega =>
      P.μ[fun w => dr_pseudo_outcome (observation S w) hatG (inducedWeight hatM) |
        S.toPOBackdoorSystem.sigmaX] omega - cate S (observedX S omega)
    (bias =ᵐ[P.μ] fun omega => -P.μ[fun w =>
      error.2 (observedD S w) (observedX S w) * error.1 (observedD S w) (observedX S w) |
        S.toPOBackdoorSystem.sigmaX] omega) ∧
    (bias =ᵐ[P.μ] fun omega =>
      (hatM (observedX S omega)-propensity S (observedX S omega)) *
      (error.1 true (observedX S omega)/hatM (observedX S omega) +
       error.1 false (observedX S omega)/(1-hatM (observedX S omega))))
/-- Given [fixed arm-specific outcome regression estimates](hyp:hatG) and
[a fixed propensity estimate](hyp:hatM), if [the fixed nuisance functions are measurable and clipped to their propensity
and outcome intervals](hyp:hfixed), [the true propensity satisfies overlap](hyp:hoverlap),
[observed outcomes satisfy consistency](hyp:hconsistency),
[treatment and potential outcomes satisfy conditional independence given covariates](hyp:hindependence),
[the pin-7 consistency assumption also holds](hyp:hpin), and
[observed outcomes lie in the given interval of width Ymax minus Ymin](hyp:houtcome),
then [the conditional pseudo-outcome bias satisfies both mixed-bias identities](goal). -/
lemma mixed_bias (S : ObservationSystem (P := P) (X := X))
    (hatG : Bool → X → ℝ) (hatM : X → ℝ) (co Ymin Ymax : ℝ)
    (hfixed : assumption_mixed_bias_fixed hatG hatM co Ymin Ymax)
    (hoverlap : overlapAt S co)
    (hconsistency : assumption_unconfoundedness_consistency S)
    (hindependence : assumption_unconfoundedness_independence S)
    (hpin : assumption_pin_7 S) (houtcome : intervalOutcome S Ymin Ymax (Ymax-Ymin)) :
    assumption_pin_25 S hatG hatM := by
  let G := S.toPOBackdoorSystem.sigmaX
  let g : Bool → P.Ω → ℝ := fun a w => hatG a (observedX S w)
  let q : Bool → P.Ω → ℝ := fun a w => outcomeRegression S a (observedX S w)
  let v : Bool → P.Ω → ℝ := fun a w => inducedWeight hatM a (observedX S w)
  let v₀ : Bool → P.Ω → ℝ := fun a w => trueWeight S a (observedX S w)
  have hX : Measurable[G] (observedX S) := comap_measurable _
  have hg (a : Bool) : StronglyMeasurable[G] (g a) := by
    first | fun_prop | exact ((hfixed.1 a).comp hX).stronglyMeasurable
  have hq (a : Bool) : StronglyMeasurable[G] (q a) := by
    first | fun_prop | exact ((S.2.1 a).comp hX).stronglyMeasurable
  have hm : Measurable[G] (fun w => hatM (observedX S w)) := hfixed.2.1.comp hX
  have hp : Measurable[G] (fun w => propensity S (observedX S w)) := S.2.2.1.comp hX
  have hv (a : Bool) : StronglyMeasurable[G] (v a) := by
    dsimp [v, inducedWeight]
    first | fun_prop | exact ((measurable_const.div hm).sub
      (measurable_const.div (measurable_const.sub hm))).stronglyMeasurable
  have hv₀ (a : Bool) : StronglyMeasurable[G] (v₀ a) := by
    dsimp [v₀, trueWeight, inducedWeight]
    first | fun_prop | exact ((measurable_const.div hp).sub
      (measurable_const.div (measurable_const.sub hp))).stronglyMeasurable
  have hgi (a : Bool) : Integrable (g a) P.μ := by
    apply Integrable.of_mem_Icc Ymin Ymax
    · exact ((hg a).mono S.toPOBackdoorSystem.sigmaX_le).measurable.aemeasurable
    · exact Filter.Eventually.of_forall (fun w => hfixed.2.2.2 a (observedX S w))
  have hqi (a : Bool) : Integrable (q a) P.μ :=
    observation_regression_integrable S co Ymin Ymax hoverlap houtcome a
  have hb (a : Bool) : ∀ w, ‖v a w‖ ≤ 1/co :=
    fun w => inducedWeight_bound hatM co hoverlap.1 hfixed.2.2.1 a (observedX S w)
  have hpRange : ∀ᵐ w ∂P.μ, co ≤ propensity S (observedX S w) ∧
      propensity S (observedX S w) ≤ 1-co :=
    ae_of_ae_map S.toPOBackdoorSystem.measurable_factualX.aemeasurable hoverlap.2.2
  have hb₀ (a : Bool) : ∀ᵐ w ∂P.μ, ‖v₀ a w‖ ≤ 1/co := by
    filter_upwards [hpRange] with w hw
    exact inducedWeight_bound (fun _ : Unit => propensity S (observedX S w)) co
      hoverlap.1 (fun _ => hw) a ()
  let residual : Bool → P.Ω → ℝ := fun a w => v a w *
    ({w | observedD S w = a}).indicator (fun w => observedY S w - g a w) w
  have hres (a : Bool) := observation_weighted_arm_residual S a (g a) (v a)
    (hg a) (hgi a) (hv a) (1/co) (Filter.Eventually.of_forall (hb a))
  have hdecomp : (fun w => dr_pseudo_outcome (observation S w) hatG (inducedWeight hatM)) =
      (g true - g false) + residual true + residual false := by
    funext w
    cases hd : observedD S w <;>
      simp [dr_pseudo_outcome, observation, ObservationSystem.factualZ, residual,
        g, v, observedX, observedD, observedY, inducedWeight] at hd ⊢ <;>
      simp [hd] <;> ring
  have hmean : P.μ[fun w => dr_pseudo_outcome (observation S w) hatG (inducedWeight hatM) | G] =ᵐ[P.μ]
      fun w => g true w - g false w +
        v true w * (q true w - g true w) * propensity S (observedX S w) +
        v false w * (q false w - g false w) * (1-propensity S (observedX S w)) := by
    rw [hdecomp]
    have hsum := condExp_add (((hgi true).sub (hgi false)).add (hres true).1)
      (hres false).1 G
    have hsum' := condExp_add ((hgi true).sub (hgi false)) (hres true).1 G
    have hbase : P.μ[g true - g false | G] = g true - g false :=
      condExp_of_stronglyMeasurable S.toPOBackdoorSystem.sigmaX_le
        ((hg true).sub (hg false)) ((hgi true).sub (hgi false))
    filter_upwards [hsum, hsum', (hres true).2, (hres false).2] with w hs hs' ht hf
    change P.μ[(g true - g false) + residual true + residual false | G] w = _ at hs ⊢
    change P.μ[(g true - g false) + residual true | G] w = _ at hs'
    change P.μ[residual true | G] w = _ at ht
    change P.μ[residual false | G] w = _ at hf
    rw [hs]
    simp only [Pi.add_apply]
    rw [hs']
    simp only [Pi.add_apply]
    rw [hbase, ht, hf]
    rfl
  let f : Bool → P.Ω → ℝ := fun a w => (v a w - v₀ a w) * (g a w - q a w)
  have hf (a : Bool) : StronglyMeasurable[G] (f a) :=
    ((hv a).sub (hv₀ a)).mul ((hg a).sub (hq a))
  have hfi (a : Bool) : Integrable (f a) P.μ := by
    apply ((hgi a).sub (hqi a)).bdd_mul
      (((hv a).sub (hv₀ a)).mono S.toPOBackdoorSystem.sigmaX_le).aestronglyMeasurable
    filter_upwards [hb₀ a] with w hw
    exact (norm_sub_le _ _).trans (add_le_add (hb a w) hw)
  have hprod := observation_binary_condExp S f hf hfi
  have hm0 (w : P.Ω) : hatM (observedX S w) ≠ 0 :=
    (hoverlap.1.trans_le (hfixed.2.2.1 _).1).ne'
  have hm1 (w : P.Ω) : 1-hatM (observedX S w) ≠ 0 := by
    have := (hfixed.2.2.1 (observedX S w)).2
    have : 0 < 1-hatM (observedX S w) := by linarith [hoverlap.1]
    exact this.ne'
  constructor
  · filter_upwards [hmean, hprod, hpRange] with w hm hpr hpw
    change P.μ[fun w => dr_pseudo_outcome (observation S w) hatG (inducedWeight hatM) | G] w -
      cate S (observedX S w) = -P.μ[fun w => f (observedD S w) w | G] w
    rw [hm, hpr]
    have hp0 : propensity S (observedX S w) ≠ 0 := (hoverlap.1.trans_le hpw.1).ne'
    have hp1 : 1-propensity S (observedX S w) ≠ 0 := by
      have : 0 < 1-propensity S (observedX S w) := by linarith [hpw.2, hoverlap.1]
      exact this.ne'
    dsimp [g, q, v, v₀, f, cate, trueWeight, inducedWeight]
    field_simp [hm0 w, hm1 w, hp0, hp1]
    <;> ring
  · filter_upwards [hmean] with w hm
    change P.μ[fun w => dr_pseudo_outcome (observation S w) hatG (inducedWeight hatM) | G] w -
      cate S (observedX S w) = _
    rw [hm]
    dsimp [g, q, v, cate, mixed_bias_errors, inducedWeight]
    field_simp [hm0 w, hm1 w]
    <;> ring
end
end Papers.CateLrNov22.Prior
