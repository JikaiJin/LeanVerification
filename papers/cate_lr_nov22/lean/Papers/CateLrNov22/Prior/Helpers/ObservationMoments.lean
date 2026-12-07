module
public import Papers.CateLrNov22.Prior.Helpers.Observation
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-! Conditional residual and arm-moment identities for the supplied observable regressions. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory

/-- If [Y is integrable](hyp:hY), [q equals its conditional mean given an information
set almost surely](hyp:hq), and [that information set is contained in the ambient
measurable information](hyp:hm), then [the conditional mean of Y minus q given
the same information is zero almost surely](goal). -/
lemma conditional_residual_centered {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    {Y q : Ω → ℝ} (hY : Integrable Y μ) (hq : μ[Y | m] =ᵐ[μ] q)
    (hm : m ≤ m₀) : μ[Y - q | m] =ᵐ[μ] 0 := by
  have heq : Y - q =ᵐ[μ] Y - μ[Y | m] := by
    filter_upwards [hq] with w hw
    simp only [Pi.sub_apply, hw]
  refine (condExp_congr_ae heq).trans ?_
  filter_upwards [condExp_sub hY
      (integrable_condExp (μ := μ) (f := Y) (m := m)) m,
    condExp_condExp_of_le (μ := μ) (f := Y) le_rfl hm] with w hs ht
  simpa only [Pi.sub_apply, ht, sub_self, Pi.zero_apply] using hs

/-- Suppose [the first information set is contained in the second](hyp:h₁₂),
[the second is contained in the ambient measurable information](hyp:h₂₀),
[Y is integrable](hyp:hY), [q is its conditional mean given the second information
set almost surely](hyp:hq), [f is measurable with respect to the first information
set](hyp:hf), [A is measurable with respect to the second](hyp:hA), and
[q equals f on A](hyp:hAf). Then [the conditional mean of Y restricted to A,
given the first information set, equals f times the conditional probability of A
almost surely](goal). -/
lemma conditional_arm_moment {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {m₁ m₂ : MeasurableSpace Ω}
    (h₁₂ : m₁ ≤ m₂) (h₂₀ : m₂ ≤ m₀)
    (Y q f : Ω → ℝ) (hY : Integrable Y μ)
    (hq : μ[Y | m₂] =ᵐ[μ] q) (hf : StronglyMeasurable[m₁] f)
    (A : Set Ω) (hA : MeasurableSet[m₂] A) (hAf : Set.EqOn q f A) :
    μ[A.indicator Y | m₁] =ᵐ[μ]
      fun ω => f ω * μ[A.indicator (fun _ => (1 : ℝ)) | m₁] ω := by
  classical
  have hA₀ : MeasurableSet[m₀] A := h₂₀ A hA
  have hqint : Integrable q μ := integrable_condExp.congr hq
  have hrestricted : A.indicator q = A.indicator f := by
    funext ω
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω, hAf hω]
    · simp only [Set.indicator_of_notMem hω]
  have hfint : Integrable (A.indicator f) μ := by
    rw [← hrestricted]
    exact hqint.indicator hA₀
  have hbig : μ[A.indicator Y | m₂] =ᵐ[μ] A.indicator f := by
    filter_upwards [condExp_indicator hY hA, hq] with ω hi hqω
    rw [hi]
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω, hqω, hAf hω]
    · simp only [Set.indicator_of_notMem hω]
  have hproduct : f * A.indicator (fun _ => (1 : ℝ)) = A.indicator f := by
    funext ω
    by_cases hω : ω ∈ A <;> simp [hω]
  have hfg : Integrable (f * A.indicator (fun _ => (1 : ℝ))) μ := by
    rw [hproduct]
    exact hfint
  have hpull := condExp_mul_of_stronglyMeasurable_left hf hfg
    ((integrable_const (1 : ℝ)).indicator hA₀)
  have hsmall : μ[A.indicator f | m₁] =ᵐ[μ]
      fun ω => f ω * μ[A.indicator (fun _ => (1 : ℝ)) | m₁] ω := by
    filter_upwards [hpull] with ω hω
    simpa only [hproduct, Pi.mul_apply] using hω
  exact (condExp_condExp_of_le h₁₂ h₂₀).symm.trans
    ((condExp_congr_ae hbig).trans hsmall)


variable {P : Causalean.PO.POSystem} {X : Type*} [MeasurableSpace X]

/-- For either treatment arm, [the conditional probability of observing that arm,
given covariates, equals the propensity for treatment and one minus the propensity
for control, almost surely](goal). -/
lemma observation_arm_probability (S : ObservationSystem (P := P) (X := X)) (a : Bool) :
    P.μ[({w | observedD S w = a}).indicator (fun _ => (1 : ℝ)) |
      S.toPOBackdoorSystem.sigmaX] =ᵐ[P.μ]
      fun w => if a then propensity S (observedX S w) else 1 - propensity S (observedX S w) := by
  have hD : Measurable (observedD S) := by fun_prop [observedD]
  have htrue : ({w | observedD S w = true}).indicator (fun _ => (1 : ℝ)) =
      (fun w => if observedD S w then (1 : ℝ) else 0) := by
    funext w
    cases h : observedD S w <;> simp [h]
  have hp : P.μ[({w | observedD S w = true}).indicator (fun _ => (1 : ℝ)) |
      S.toPOBackdoorSystem.sigmaX] =ᵐ[P.μ]
      fun w => propensity S (observedX S w) := by
    rw [htrue]
    exact S.2.2.2.2.2.1
  cases a
  · have hfalse : ({w | observedD S w = false}).indicator (fun _ => (1 : ℝ)) =
        (fun _ => (1 : ℝ)) - ({w | observedD S w = true}).indicator (fun _ => (1 : ℝ)) := by
      funext w
      cases h : observedD S w <;> simp [h]
    rw [hfalse]
    filter_upwards [condExp_sub (integrable_const (1 : ℝ) (μ := P.μ))
      ((integrable_const (1 : ℝ) (μ := P.μ)).indicator (hD (measurableSet_singleton true)))
      S.toPOBackdoorSystem.sigmaX, hp] with w hs hw
    change P.μ[(fun _ => (1 : ℝ)) - {w | observedD S w = true}.indicator
      (fun _ => (1 : ℝ)) | S.toPOBackdoorSystem.sigmaX] w =
      P.μ[fun _ => (1 : ℝ) | S.toPOBackdoorSystem.sigmaX] w -
        P.μ[{w | observedD S w = true}.indicator (fun _ => (1 : ℝ)) |
          S.toPOBackdoorSystem.sigmaX] w at hs
    simpa only [condExp_const S.toPOBackdoorSystem.sigmaX_le, hw,
      Bool.false_eq_true, ite_false] using hs
  · exact hp

/-- For either treatment arm, [the conditional mean given covariates of the observed
outcome multiplied by the arm indicator equals the arm-specific outcome regression
times the conditional arm probability, almost surely](goal). -/
lemma observation_arm_moment (S : ObservationSystem (P := P) (X := X)) (a : Bool) :
    P.μ[({w | observedD S w = a}).indicator (observedY S) |
      S.toPOBackdoorSystem.sigmaX] =ᵐ[P.μ]
      fun w => outcomeRegression S a (observedX S w) *
        (if a then propensity S (observedX S w) else 1 - propensity S (observedX S w)) := by
  let mJoint := MeasurableSpace.comap (fun w => (observedD S w, observedX S w)) inferInstance
  have hX : Measurable[mJoint] (observedX S) :=
    measurable_snd.comp (comap_measurable (fun w => (observedD S w, observedX S w)))
  have hD : Measurable[mJoint] (observedD S) :=
    measurable_fst.comp (comap_measurable (fun w => (observedD S w, observedX S w)))
  have hm : mJoint ≤ P.measΩ :=
    (S.toPOBackdoorSystem.measurable_factualD.prodMk
      S.toPOBackdoorSystem.measurable_factualX).comap_le
  have hf : StronglyMeasurable[S.toPOBackdoorSystem.sigmaX]
      (fun w => outcomeRegression S a (observedX S w)) := by
    first | fun_prop | exact ((S.2.1 a).comp (comap_measurable (observedX S))).stronglyMeasurable
  have hmoment := conditional_arm_moment (m₀ := P.measΩ) P.μ hX.comap_le hm
    (observedY S) (fun w => outcomeRegression S (observedD S w) (observedX S w))
    (fun w => outcomeRegression S a (observedX S w)) S.factualY_integrable
    S.2.2.2.2.1 hf {w | observedD S w = a} (hD (measurableSet_singleton a))
    (by intro w hw; dsimp; rw [hw])
  filter_upwards [hmoment, observation_arm_probability S a] with w hw hp
  exact hw.trans (congrArg (fun t => outcomeRegression S a (observedX S w) * t) hp)

/-- If [overlap holds with constant co](hyp:hoverlap), then [the conditional
probability of either treatment arm given covariates is strictly positive almost surely](goal). -/
lemma observation_arm_probability_pos (S : ObservationSystem (P := P) (X := X))
    (co : ℝ) (hoverlap : overlapAt S co) (a : Bool) :
    ∀ᵐ w ∂P.μ, 0 < P.μ[({w | observedD S w = a}).indicator (fun _ => (1 : ℝ)) |
      S.toPOBackdoorSystem.sigmaX] w := by
  have hb : ∀ᵐ w ∂P.μ, co ≤ propensity S (observedX S w) ∧
      propensity S (observedX S w) ≤ 1 - co :=
    ae_of_ae_map S.toPOBackdoorSystem.measurable_factualX.aemeasurable hoverlap.2.2
  filter_upwards [observation_arm_probability S a, hb] with w hp hw
  rw [hp]
  cases a <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · linarith [hoverlap.1, hw.2]
  · exact hoverlap.1.trans_le hw.1

/-- If [overlap holds with constant co](hyp:hoverlap), then [the conditional mean
of the observed outcome times an arm indicator, divided by the conditional
probability of that arm, equals the arm-specific outcome regression at observed
covariates almost surely](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma observation_arm_mean_version (S : ObservationSystem (P := P) (X := X))
    (co : ℝ) (hoverlap : overlapAt S co) (a : Bool) :
    (fun w => P.μ[({w | observedD S w = a}).indicator (observedY S) |
      S.toPOBackdoorSystem.sigmaX] w /
      P.μ[({w | observedD S w = a}).indicator (fun _ => (1 : ℝ)) |
        S.toPOBackdoorSystem.sigmaX] w) =ᵐ[P.μ]
      fun w => outcomeRegression S a (observedX S w) := by
  filter_upwards [observation_arm_moment S a, observation_arm_probability S a,
    observation_arm_probability_pos S co hoverlap a] with w hm hp hpos
  rw [hm, ← hp, mul_div_cancel_right₀ _ (ne_of_gt hpos)]

end Papers.CateLrNov22.Prior
