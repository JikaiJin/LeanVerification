module
public import Papers.CateLrNov22.Prior.Helpers.ObservationMoments

/-! Integrability and binary conditional expectations for the mixed-bias identity. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
noncomputable section
variable {P : Causalean.PO.POSystem} {X : Type*} [MeasurableSpace X]

/-- If [overlap holds with constant co](hyp:ho) and
[observed outcomes lie between L and U](hyp:hY), then
[the outcome regression for either treatment arm, evaluated at observed covariates,
lies between L and U almost surely](goal). -/
lemma observation_regression_range (S : ObservationSystem (P := P) (X := X))
    (co L U : ℝ) (ho : overlapAt S co) (hY : intervalOutcome S L U (U-L)) (a : Bool) :
    ∀ᵐ w ∂P.μ, L ≤ outcomeRegression S a (observedX S w) ∧
      outcomeRegression S a (observedX S w) ≤ U := by
  have hD : Measurable (observedD S) := by fun_prop [observedD]
  let A := {w | observedD S w = a}
  have hA : MeasurableSet A := hD (measurableSet_singleton a)
  have hi := (integrable_const (1 : ℝ) (μ := P.μ)).indicator hA
  have hy := S.factualY_integrable.indicator hA
  have hlo : (fun w => L * A.indicator (fun _ => (1 : ℝ)) w) ≤ᵐ[P.μ]
      A.indicator (observedY S) := by
    filter_upwards [hY.2.2] with w hw
    by_cases ha : w ∈ A <;> simp [ha, hw.1]
  have hup : A.indicator (observedY S) ≤ᵐ[P.μ]
      (fun w => U * A.indicator (fun _ => (1 : ℝ)) w) := by
    filter_upwards [hY.2.2] with w hw
    by_cases ha : w ∈ A <;> simp [ha, hw.2]
  have hl := condExp_mono (m := S.toPOBackdoorSystem.sigmaX) (hi.const_mul L) hy hlo
  have hu := condExp_mono (m := S.toPOBackdoorSystem.sigmaX) hy (hi.const_mul U) hup
  have hL := condExp_smul (μ := P.μ) L (A.indicator (fun _ => (1 : ℝ)))
    S.toPOBackdoorSystem.sigmaX
  have hU := condExp_smul (μ := P.μ) U (A.indicator (fun _ => (1 : ℝ)))
    S.toPOBackdoorSystem.sigmaX
  filter_upwards [hl, hu, hL, hU, observation_arm_moment S a,
    observation_arm_probability S a, observation_arm_probability_pos S co ho a]
    with w hl hu hL hU hm hp hpos
  change P.μ[fun w => L * A.indicator (fun _ => (1 : ℝ)) w |
    S.toPOBackdoorSystem.sigmaX] w = L * P.μ[A.indicator (fun _ => (1 : ℝ)) |
    S.toPOBackdoorSystem.sigmaX] w at hL
  change P.μ[fun w => U * A.indicator (fun _ => (1 : ℝ)) w |
    S.toPOBackdoorSystem.sigmaX] w = U * P.μ[A.indicator (fun _ => (1 : ℝ)) |
    S.toPOBackdoorSystem.sigmaX] w at hU
  change P.μ[A.indicator (observedY S) | S.toPOBackdoorSystem.sigmaX] w = _ at hm
  change P.μ[A.indicator (fun _ => (1 : ℝ)) | S.toPOBackdoorSystem.sigmaX] w = _ at hp
  change P.μ[fun w => L * A.indicator (fun _ => (1 : ℝ)) w |
    S.toPOBackdoorSystem.sigmaX] w ≤
    P.μ[A.indicator (observedY S) | S.toPOBackdoorSystem.sigmaX] w at hl
  change P.μ[A.indicator (observedY S) | S.toPOBackdoorSystem.sigmaX] w ≤
    P.μ[fun w => U * A.indicator (fun _ => (1 : ℝ)) w |
    S.toPOBackdoorSystem.sigmaX] w at hu
  rw [hL, hm, ← hp] at hl
  rw [hU, hm, ← hp] at hu
  constructor <;> nlinarith

/-- If [overlap holds with constant co](hyp:ho) and
[observed outcomes lie between L and U](hyp:hY), then
[the outcome regression for either arm, evaluated at observed covariates, is integrable](goal). -/
lemma observation_regression_integrable (S : ObservationSystem (P := P) (X := X))
    (co L U : ℝ) (ho : overlapAt S co) (hY : intervalOutcome S L U (U-L)) (a : Bool) :
    Integrable (fun w => outcomeRegression S a (observedX S w)) P.μ := by
  apply Integrable.of_mem_Icc L U
  · exact ((S.2.1 a).comp S.toPOBackdoorSystem.measurable_factualX).aemeasurable
  · exact observation_regression_range S co L U ho hY a

/-- If [co is positive](hyp:hc) and [the propensity function m lies between co
and one minus co everywhere](hyp:hm), then [the absolute induced inverse-propensity
weight for either arm at any covariate value is at most one divided by co](goal). -/
lemma inducedWeight_bound (m : X → ℝ) (co : ℝ) (hc : 0 < co)
    (hm : ∀ x, co ≤ m x ∧ m x ≤ 1-co) (a : Bool) (x : X) :
    ‖inducedWeight m a x‖ ≤ 1/co := by
  have hp : 0 < m x := hc.trans_le (hm x).1
  have hq : 0 < 1-m x := by linarith [(hm x).2]
  cases a
  · simpa [inducedWeight, abs_of_pos hq, Real.norm_eq_abs] using
      one_div_le_one_div_of_le hc (show co ≤ 1-m x by linarith [(hm x).2])
  · simpa [inducedWeight, abs_of_pos hp, Real.norm_eq_abs] using
      one_div_le_one_div_of_le hc (hm x).1

/-- If [each arm-specific function is measurable with respect to covariates](hyp:hf)
and [integrable](hyp:hi), then [the conditional mean given covariates of the function
selected by observed treatment equals, almost surely, the treated function times
the propensity plus the control function times one minus the propensity](goal). -/
lemma observation_binary_condExp (S : ObservationSystem (P := P) (X := X))
    (f : Bool → P.Ω → ℝ)
    (hf : ∀ a, StronglyMeasurable[S.toPOBackdoorSystem.sigmaX] (f a))
    (hi : ∀ a, Integrable (f a) P.μ) :
    P.μ[fun w => f (observedD S w) w | S.toPOBackdoorSystem.sigmaX] =ᵐ[P.μ]
      fun w => f true w * propensity S (observedX S w) +
        f false w * (1-propensity S (observedX S w)) := by
  have hD : Measurable (observedD S) := by fun_prop [observedD]
  have hiA (a : Bool) := (hi a).indicator (hD (measurableSet_singleton a))
  have hp (a : Bool) :
      P.μ[({w | observedD S w = a}).indicator (f a) | S.toPOBackdoorSystem.sigmaX] =ᵐ[P.μ]
        fun w => f a w * (if a then propensity S (observedX S w)
          else 1-propensity S (observedX S w)) := by
    have heq : f a * ({w | observedD S w = a}).indicator (fun _ => (1 : ℝ)) =
        ({w | observedD S w = a}).indicator (f a) := by
      funext w
      by_cases hw : observedD S w = a <;> simp [hw]
    have hpull := condExp_mul_of_stronglyMeasurable_left (hf a)
      (heq ▸ hiA a) ((integrable_const (1 : ℝ) (μ := P.μ)).indicator
        (hD (measurableSet_singleton a)))
    change P.μ[f a * ({w | observedD S w = a}).indicator (fun _ => (1 : ℝ)) |
      S.toPOBackdoorSystem.sigmaX] =ᵐ[P.μ] _ at hpull
    rw [heq] at hpull
    filter_upwards [hpull, observation_arm_probability S a] with w hw ha
    change P.μ[({w | observedD S w = a}).indicator (f a) |
      S.toPOBackdoorSystem.sigmaX] w = f a w *
      P.μ[({w | observedD S w = a}).indicator (fun _ => (1 : ℝ)) |
        S.toPOBackdoorSystem.sigmaX] w at hw
    exact hw.trans (congrArg (fun t => f a w * t) ha)
  have heq : (fun w => f (observedD S w) w) =
      ({w | observedD S w = true}).indicator (f true) +
      ({w | observedD S w = false}).indicator (f false) := by
    funext w
    cases h : observedD S w <;> simp [h]
  rw [heq]
  filter_upwards [condExp_add (hiA true) (hiA false) S.toPOBackdoorSystem.sigmaX,
    hp true, hp false] with w hs ht hf
  change P.μ[({w | observedD S w = true}).indicator (f true) +
    ({w | observedD S w = false}).indicator (f false) | S.toPOBackdoorSystem.sigmaX] w =
    P.μ[({w | observedD S w = true}).indicator (f true) | S.toPOBackdoorSystem.sigmaX] w +
    P.μ[({w | observedD S w = false}).indicator (f false) | S.toPOBackdoorSystem.sigmaX] w at hs
  simpa only [ht, hf, ite_true, Bool.false_eq_true, ite_false] using hs

/-- If [g is measurable with respect to covariates](hyp:hg) and [integrable](hyp:hgi),
[v is measurable with respect to covariates](hyp:hv), and
[the absolute value of v is at most C almost surely](hyp:hb), then
[v times the observed-outcome residual from g, restricted to arm a, is integrable,
and its conditional mean given covariates equals almost surely v times the
arm-specific regression error relative to g times the conditional probability of arm a](goal). -/
lemma observation_weighted_arm_residual (S : ObservationSystem (P := P) (X := X))
    (a : Bool) (g v : P.Ω → ℝ)
    (hg : StronglyMeasurable[S.toPOBackdoorSystem.sigmaX] g) (hgi : Integrable g P.μ)
    (hv : StronglyMeasurable[S.toPOBackdoorSystem.sigmaX] v)
    (C : ℝ) (hb : ∀ᵐ w ∂P.μ, ‖v w‖ ≤ C) :
    Integrable (fun w => v w * ({w | observedD S w = a}).indicator
      (fun w => observedY S w - g w) w) P.μ ∧
    P.μ[fun w => v w * ({w | observedD S w = a}).indicator
      (fun w => observedY S w - g w) w | S.toPOBackdoorSystem.sigmaX] =ᵐ[P.μ]
      fun w => v w * (outcomeRegression S a (observedX S w) - g w) *
        (if a then propensity S (observedX S w) else 1-propensity S (observedX S w)) := by
  have hD : Measurable (observedD S) := by fun_prop [observedD]
  let A := {w | observedD S w = a}
  have hA : MeasurableSet A := hD (measurableSet_singleton a)
  have hI := (integrable_const (1 : ℝ) (μ := P.μ)).indicator hA
  have hgI := hgi.indicator hA
  have hr := (S.factualY_integrable.sub hgi).indicator hA
  have hv₀ : AEStronglyMeasurable v P.μ := (hv.mono S.toPOBackdoorSystem.sigmaX_le).aestronglyMeasurable
  have hvr := hr.bdd_mul hv₀ hb
  refine ⟨hvr, ?_⟩
  have heq : g * A.indicator (fun _ => (1 : ℝ)) = A.indicator g := by
    funext w
    by_cases hw : w ∈ A <;> simp [hw]
  have hgCE := condExp_mul_of_stronglyMeasurable_left hg (heq ▸ hgI) hI
  change P.μ[g * A.indicator (fun _ => (1 : ℝ)) | S.toPOBackdoorSystem.sigmaX] =ᵐ[P.μ] _ at hgCE
  rw [heq] at hgCE
  have hs : A.indicator (fun w => observedY S w - g w) =
      A.indicator (observedY S) - A.indicator g := by
    funext w
    by_cases hw : w ∈ A <;> simp [hw]
  have hres := condExp_sub (S.factualY_integrable.indicator hA) hgI S.toPOBackdoorSystem.sigmaX
  have hpull := condExp_mul_of_stronglyMeasurable_left hv hvr hr
  filter_upwards [hpull, hres, hgCE, observation_arm_moment S a,
    observation_arm_probability S a] with w hw hs' hg' hy hp
  change P.μ[fun w => v w * A.indicator (fun w => observedY S w - g w) w |
    S.toPOBackdoorSystem.sigmaX] w = v w *
      P.μ[A.indicator (fun w => observedY S w - g w) | S.toPOBackdoorSystem.sigmaX] w at hw
  change P.μ[A.indicator (observedY S) - A.indicator g | S.toPOBackdoorSystem.sigmaX] w =
    P.μ[A.indicator (observedY S) | S.toPOBackdoorSystem.sigmaX] w -
    P.μ[A.indicator g | S.toPOBackdoorSystem.sigmaX] w at hs'
  change P.μ[A.indicator g | S.toPOBackdoorSystem.sigmaX] w = g w *
    P.μ[A.indicator (fun _ => (1 : ℝ)) | S.toPOBackdoorSystem.sigmaX] w at hg'
  change P.μ[A.indicator (observedY S) | S.toPOBackdoorSystem.sigmaX] w = _ at hy
  change P.μ[A.indicator (fun _ => (1 : ℝ)) | S.toPOBackdoorSystem.sigmaX] w = _ at hp
  change P.μ[fun w => v w * A.indicator (fun w => observedY S w - g w) w |
    S.toPOBackdoorSystem.sigmaX] w = _
  rw [hw, hs, hs', hg', hy, hp]
  ring

end
end Papers.CateLrNov22.Prior
