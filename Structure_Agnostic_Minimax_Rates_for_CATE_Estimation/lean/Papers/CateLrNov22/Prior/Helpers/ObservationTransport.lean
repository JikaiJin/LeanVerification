module
public import Papers.CateLrNov22.Prior.Helpers.Observation

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

@[expose] public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
universe uOmega
open MeasureTheory
noncomputable section
/-- Under [a population measure](hyp:mu), for [covariates](hyp:Xv),
[binary treatment](hyp:D), and [control and treated potential outcomes](hyp:Y0,Y1),
[conditional factorization](goal) means that, given covariates, the conditional
mean of the product of any measurable potential-outcome event indicator and any
treatment event indicator equals the product of their conditional means almost surely. -/
def conditionalFactorization {Omega X : Type*} [MeasurableSpace Omega] [MeasurableSpace X]
    (mu : Measure Omega) (Xv : Omega → X) (D : Omega → Bool) (Y0 Y1 : Omega → ℝ) : Prop :=
  conditionalIndicatorFactorization mu Xv D Y0 Y1
/-- Given [a population probability measure](hyp:mu), [covariates](hyp:Xv),
[binary treatment](hyp:D), [observed outcomes](hyp:Y), and
[arm-specific potential outcomes](hyp:Ypot), with [measurable covariates](hyp:hX),
[measurable treatment](hyp:hD), [measurable observed outcomes](hyp:hY), and
[measurable potential outcomes in both arms](hyp:hYpot), the
[potential-outcome system with its covariate and treatment specification](goal)
retains the original sample space and probability measure, uses the observed
outcome factually, and uses the corresponding potential outcome when treatment is assigned. -/
@[reducible] noncomputable def observationPOData {Omega : Type uOmega} [MeasurableSpace Omega]
    {X : Type} [MeasurableSpace X] (mu : Measure Omega) [IsProbabilityMeasure mu]
    (Xv : Omega → X) (D : Omega → Bool) (Y : Omega → ℝ)
    (Ypot : Bool → Omega → ℝ)
    (hX : Measurable Xv) (hD : Measurable D) (hY : Measurable Y)
    (hYpot : ∀ a, Measurable (Ypot a)) :
    Σ P : Causalean.PO.POSystem.{0,0,uOmega}, Causalean.PO.POBackdoorSystem P X := by
  classical
  let Value : Option Bool → Type := fun v => match v with
    | none => X
    | some false => Bool
    | some true => ℝ
  let measValue : ∀ v, MeasurableSpace (Value v) := fun v => match v with
    | none => inferInstanceAs (MeasurableSpace X)
    | some false => inferInstanceAs (MeasurableSpace Bool)
    | some true => inferInstanceAs (MeasurableSpace ℝ)
  let : ∀ v, MeasurableSpace (Value v) := measValue
  let ev : Causalean.PO.Regime (Option Bool) Value → Omega → ∀ v, Value v :=
    fun r w v => match v with
    | none => Xv w
    | some false => D w
    | some true => if h : some false ∈ r.target then
        Ypot (r.assign (some false) h) w
      else Y w
  have hev (r) : Measurable (ev r) := by
    apply measurable_pi_lambda
    intro v
    cases v with
    | none => exact hX
    | some b =>
      cases b with
      | false => exact hD
      | true =>
        dsimp [ev]
        split_ifs
        · exact hYpot _
        · exact hY
  let P : Causalean.PO.POSystem :=
    { V := Option Bool
      X := Value
      measX := measValue
      Ω := Omega
      μ := mu
      eval := ev
      measurable_eval := hev }
  let B : Causalean.PO.POBackdoorSystem P X :=
    { D := some false
      Y := some true
      Xvar := ⟨none, MeasurableEquiv.refl X⟩
      hDbool := MeasurableEquiv.refl Bool
      hYreal := MeasurableEquiv.refl ℝ
      hDY := by change (some false : Option Bool) ≠ some true; decide
      hDX := by simp
      hYX := by simp }
  exact ⟨P, B⟩

/-- Suppose [covariates](hyp:hX), [treatment](hyp:hD), [observed outcomes](hyp:hY),
[control potential outcomes](hyp:hY0), [treated potential outcomes](hyp:hY1),
[both outcome regression functions](hyp:hg0), and [the propensity function](hyp:hm0)
are measurable; [co is positive](hyp:hco) and [less than one half](hyp:hco1);
[the propensity at observed covariates lies between co and one minus co almost surely](hyp:hoverlap);
[the outcome endpoints are ordered and observed outcomes lie between them almost surely](hyp:houtcome);
[g0 represents the outcome conditional mean given treatment and covariates](hyp:hreg);
[m0 represents the treatment conditional mean given covariates](hyp:hprop);
[observed outcomes agree with the potential outcome selected by treatment almost surely](hyp:hcons);
and [treatment and the potential-outcome pair satisfy conditional indicator factorization
given covariates](hyp:hind). Then [there exists an observation system preserving
the observable law, covariate law, both regression functions and propensity almost
everywhere, consistency, conditional independence, overlap, and the joint law of
covariates, treatment, observed outcomes, and both potential outcomes](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma canonical_observation_system {Omega : Type uOmega} [MeasurableSpace Omega]
    (mu : Measure Omega) [IsProbabilityMeasure mu] (X : Type) [MeasurableSpace X]
    (Xv : Omega → X) (D : Omega → Bool) (Y Y0 Y1 : Omega → ℝ)
    (g0 : Bool → X → ℝ) (m0 : X → ℝ) (co Ymin Ymax : ℝ)
    (hX : Measurable Xv) (hD : Measurable D) (hY : Measurable Y)
    (hY0 : Measurable Y0) (hY1 : Measurable Y1) (hg0 : ∀ a, Measurable (g0 a)) (hm0 : Measurable m0)
    (hco : 0 < co) (hco1 : co < 1/2)
    (hoverlap : ∀ᵐ w ∂mu, co ≤ m0 (Xv w) ∧ m0 (Xv w) ≤ 1-co)
    (houtcome : Ymin ≤ Ymax ∧ ∀ᵐ w ∂mu, Ymin ≤ Y w ∧ Y w ≤ Ymax)
    (hreg : mu[Y | MeasurableSpace.comap (fun w => (D w,Xv w)) inferInstance] =ᵐ[mu]
      fun w => g0 (D w) (Xv w))
    (hprop : mu[fun w => if D w then (1 : ℝ) else 0 | MeasurableSpace.comap Xv inferInstance] =ᵐ[mu]
      fun w => m0 (Xv w))
    (hcons : Y =ᵐ[mu] fun w => if D w then Y1 w else Y0 w)
    (hind : conditionalFactorization mu Xv D Y0 Y1) :
    ∃ P : Causalean.PO.POSystem.{0,0,uOmega}, ∃ S : @ObservationSystem P X inferInstance,
        S.P_Z = mu.map (fun w => (Xv w,D w,Y w)) ∧
        designLaw S = mu.map Xv ∧
        (∀ a, outcomeRegression S a =ᵐ[mu.map Xv] g0 a) ∧
        propensity S =ᵐ[mu.map Xv] m0 ∧
        assumption_unconfoundedness_consistency S ∧ assumption_unconfoundedness_independence S ∧
        overlapAt S co ∧
        P.μ.map (fun w => (observedX S w,observedD S w,observedY S w,potentialY S false w,potentialY S true w)) =
          mu.map (fun w => (Xv w,D w,Y w,Y0 w,Y1 w)) := by
  classical
  let data := observationPOData mu Xv D Y
    (fun a w => if a then Y1 w else Y0 w) hX hD hY
    (fun a => by cases a <;> assumption)
  let P : Causalean.PO.POSystem.{0,0,uOmega} := data.1
  let B : Causalean.PO.POBackdoorSystem P X := data.2
  -- Only the off-design propensity values require repair; its version is unchanged.
  let m : X → ℝ := fun x => min (max (m0 x) 0) 1
  have hm : Measurable m := by fun_prop
  have hmrange (x) : 0 ≤ m x ∧ m x ≤ 1 := by
    dsimp [m]
    exact ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  have hmeq : (fun w => m (Xv w)) =ᵐ[mu] fun w => m0 (Xv w) := by
    filter_upwards [hoverlap] with w hw
    dsimp [m]
    rw [max_eq_left (by linarith : 0 ≤ m0 (Xv w)),
      min_eq_left (by linarith : m0 (Xv w) ≤ 1)]
  have hYint : Integrable Y mu := by
    apply Integrable.mono' (integrable_const (max |Ymin| |Ymax|)) hY.aestronglyMeasurable
    filter_upwards [houtcome.2] with w hw
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by have := le_max_left |Ymin| |Ymax|; have := neg_abs_le Ymin; linarith,
      by have := le_max_right |Ymin| |Ymax|; have := le_abs_self Ymax; linarith⟩
  let S : @ObservationSystem P X inferInstance :=
    ⟨(B, g0, m), hg0, hm, hmrange, hreg, hprop.trans hmeq.symm, hYint⟩
  have hSX : observedX S = Xv := rfl
  have hSD : observedD S = D := rfl
  have hSP (a : Bool) : potentialY S a = if a then Y1 else Y0 := by
    cases a <;> rfl
  have hmmap : m =ᵐ[mu.map Xv] m0 := by
    apply (ae_map_iff hX.aemeasurable (measurableSet_eq_fun hm hm0)).2
    exact hmeq
  refine ⟨P, S, rfl, rfl, fun a => Filter.EventuallyEq.rfl, hmmap, ?_, ?_, ?_, ?_⟩
  · exact hcons
  · simpa only [assumption_unconfoundedness_independence, hSX, hSD, hSP,
      conditionalFactorization, Bool.false_eq_true, if_false, if_true] using hind
  · refine ⟨hco, hco1, ?_⟩
    change ∀ᵐ x ∂mu.map Xv, co ≤ m x ∧ m x ≤ 1-co
    apply (ae_map_iff hX.aemeasurable
      ((measurableSet_le measurable_const hm).inter
        (measurableSet_le hm measurable_const))).2
    filter_upwards [hoverlap, hmeq] with w hw heq
    change co ≤ m (Xv w) ∧ m (Xv w) ≤ 1-co
    rw [heq]
    exact hw
  · rfl
end
end Papers.CateLrNov22.Prior
