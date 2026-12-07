module
public import Papers.CateLrNov22.Prior.Helpers.ObservationMoments
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
/-! Conditional identification from indicator factorization on an arbitrary sample space. -/
public section
open MeasureTheory Filter
open scoped Topology MeasureTheory
namespace Papers.CateLrNov22

/-- If [the outcome is measurable](hyp:hY), [the selection event is measurable](hyp:hA),
and [conditional probabilities of intersections of the selection event with every
measurable outcome event factor into the two conditional probabilities](hyp:hfac),
then [the conditional mean of any simple function of the outcome multiplied by
the selection indicator equals its conditional mean times the conditional
probability of selection, almost everywhere under the finite measure](goal). -/
-- @node: conditionalFactorization_simple
lemma conditionalFactorization_simple {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y : Ω → ℝ) (hY : Measurable Y) (A : Set Ω) (hA : MeasurableSet A) (m : MeasurableSpace Ω)
    (hfac : ∀ B : Set ℝ, MeasurableSet B →
      μ[A.indicator (fun w => B.indicator (fun _ => (1 : ℝ)) (Y w)) | m] =ᵐ[μ]
        fun w => μ[fun z => B.indicator (fun _ => (1 : ℝ)) (Y z) | m] w *
          μ[A.indicator (fun _ => (1 : ℝ)) | m] w)
    (f : SimpleFunc ℝ ℝ) :
    μ[A.indicator (fun w => f (Y w)) | m] =ᵐ[μ]
      fun w => μ[fun z => f (Y z) | m] w * μ[A.indicator (fun _ => (1 : ℝ)) | m] w := by
  classical
  let : MeasurableSpace Ω := mΩ
  induction f using SimpleFunc.induction with
  | @const c B hB =>
    have hleft : A.indicator (fun w =>
        (SimpleFunc.piecewise B hB (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0)) (Y w)) =
        c • A.indicator (fun w => B.indicator (fun _ => (1 : ℝ)) (Y w)) := by
      ext w
      by_cases ha : w ∈ A <;> by_cases hb : Y w ∈ B <;> simp [ha, hb]
    have hright : (fun w =>
        (SimpleFunc.piecewise B hB (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0)) (Y w)) =
        c • (fun w => B.indicator (fun _ => (1 : ℝ)) (Y w)) := by
      ext w
      by_cases hb : Y w ∈ B <;> simp [hb]
    rw [hleft, hright]
    filter_upwards [condExp_smul (μ := μ) (m := m) c
      (A.indicator (fun w => B.indicator (fun _ => (1 : ℝ)) (Y w))),
      condExp_smul (μ := μ) (m := m) c
        (fun w => B.indicator (fun _ => (1 : ℝ)) (Y w)), hfac B hB] with w hl hr hf
    simp only [Pi.smul_apply, smul_eq_mul] at hl hr
    rw [hl, hr, hf, mul_assoc]
  | @add f g hd hf hg =>
    have hfi : Integrable (fun w => f (Y w)) μ := (f.comp Y hY).integrable_of_isFiniteMeasure
    have hgi : Integrable (fun w => g (Y w)) μ := (g.comp Y hY).integrable_of_isFiniteMeasure
    have heq : A.indicator (fun w => (f + g) (Y w)) =
        A.indicator (fun w => f (Y w)) + A.indicator (fun w => g (Y w)) := by
      ext w
      simp [Set.indicator_add]
    rw [heq]
    filter_upwards [condExp_add (hfi.indicator hA) (hgi.indicator hA) m,
      condExp_add hfi hgi m, hf, hg] with w hl hr hf hg
    change μ[A.indicator (fun w => f (Y w)) + A.indicator (fun w => g (Y w)) | m] w =
      μ[A.indicator (fun w => f (Y w)) | m] w + μ[A.indicator (fun w => g (Y w)) | m] w at hl
    simp only [SimpleFunc.coe_add, Pi.add_apply] at *
    change μ[fun w => f (Y w) + g (Y w) | m] w = _ at hr
    rw [hl, hf, hg, hr, add_mul]

/-- If [the outcome is measurable](hyp:hY) and [integrable](hyp:hYi),
[the selection event is measurable](hyp:hA), [the conditioning information is
contained in the ambient measurable information](hyp:hm), and [conditional
probabilities of intersections of the selection event with every measurable
outcome event factor into the two conditional probabilities](hyp:hfac), then
[the conditional mean of the outcome multiplied by the selection indicator
equals the conditional outcome mean times the conditional probability of
selection, almost everywhere under the finite measure](goal). -/
-- @node: conditionalFactorization_integrable
lemma conditionalFactorization_integrable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y : Ω → ℝ) (hY : Measurable Y) (hYi : Integrable Y μ)
    (A : Set Ω) (hA : MeasurableSet A) (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (hfac : ∀ B : Set ℝ, MeasurableSet B →
      μ[A.indicator (fun w => B.indicator (fun _ => (1 : ℝ)) (Y w)) | m] =ᵐ[μ]
        fun w => μ[fun z => B.indicator (fun _ => (1 : ℝ)) (Y z) | m] w *
          μ[A.indicator (fun _ => (1 : ℝ)) | m] w) :
    μ[A.indicator Y | m] =ᵐ[μ]
      fun w => μ[Y | m] w * μ[A.indicator (fun _ => (1 : ℝ)) | m] w := by
  classical
  let : MeasurableSpace Ω := mΩ
  let p := μ[A.indicator (fun _ => (1 : ℝ)) | m]
  have hp : ∀ᵐ w ∂μ, ‖p w‖ ≤ 1 := by
    apply ae_bdd_norm_condExp_of_ae_bdd_norm
    exact Filter.Eventually.of_forall (fun w => by by_cases h : w ∈ A <;> simp [h])
  have hpm : AEStronglyMeasurable p μ := (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable
  let f (n : ℕ) : SimpleFunc ℝ ℝ :=
    SimpleFunc.approxOn id measurable_id Set.univ 0 (Set.mem_univ _) n
  let fs (n : ℕ) : Ω → ℝ := fun w => f n (Y w)
  have hfi (n) : Integrable (fs n) μ := ((f n).comp Y hY).integrable_of_isFiniteMeasure
  have hfb (n) (w) : ‖fs n w‖ ≤ ‖Y w‖ + ‖Y w‖ :=
    SimpleFunc.norm_approxOn_zero_le measurable_id (Set.mem_univ _) (Y w) n
  have hlim (w) : Tendsto (fun n => fs n w) atTop (𝓝 (Y w)) :=
    SimpleFunc.tendsto_approxOn measurable_id (Set.mem_univ _) (by simp)
  have hprod (n) := (hfi n).mul_bdd hpm hp
  have hbound : Integrable (fun w => ‖Y w‖ + ‖Y w‖) μ := hYi.norm.add hYi.norm
  have heq (n) : μ[A.indicator (fs n) | m] =ᵐ[μ] μ[fun w => fs n w * p w | m] := by
    have hsimple := conditionalFactorization_simple μ Y hY A hA m hfac (f n)
    have hpull := condExp_mul_of_stronglyMeasurable_right
      (f := fs n) (g := p) stronglyMeasurable_condExp (hprod n) (hfi n)
    exact hsimple.trans hpull.symm
  have hlimit : μ[A.indicator Y | m] =ᵐ[μ] μ[fun w => Y w * p w | m] := by
    apply tendsto_condExp_unique (fun n => A.indicator (fs n))
      (fun n w => fs n w * p w) (A.indicator Y) (fun w => Y w * p w)
      (fun n => (hfi n).indicator hA) hprod
    · exact Filter.Eventually.of_forall (fun w => by
        by_cases hw : w ∈ A
        · simpa [hw] using hlim w
        · simp [hw])
    · exact Filter.Eventually.of_forall (fun w => (hlim w).mul_const (p w))
    · exact hbound
    · exact hbound
    · intro n
      exact Filter.Eventually.of_forall (fun w => by
        by_cases hw : w ∈ A
        · simpa [hw] using hfb n w
        · simp [hw])
    · intro n
      filter_upwards [hp] with w hw
      calc ‖fs n w * p w‖ = ‖fs n w‖ * ‖p w‖ := norm_mul _ _
           _ ≤ ‖fs n w‖ * 1 := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
           _ ≤ ‖Y w‖ + ‖Y w‖ := by simpa using hfb n w
    · exact heq
  exact hlimit.trans (condExp_mul_of_stronglyMeasurable_right
    stronglyMeasurable_condExp (hYi.mul_bdd hpm hp) hYi)

/-- If [the potential outcome in the chosen arm is integrable](hyp:hYi),
[the observed outcome almost surely equals the potential outcome for the observed
treatment](hyp:hcons), [the potential outcomes and treatment are conditionally
independent given covariates](hyp:hind), and [the propensity lies almost everywhere
between a positive constant below one half and one minus that constant](hyp:hov),
then [the conditional mean of that arm's potential outcome given covariates equals
its outcome regression at the observed covariates, almost surely](goal). -/
-- @node: potentialOutcome_condExp_arm
lemma potentialOutcome_condExp_arm {P : Causalean.PO.POSystem} {X : Type*} [MeasurableSpace X]
    (S : Prior.ObservationSystem (P := P) (X := X)) (a : Bool)
    (hYi : Integrable (Prior.potentialY S a) P.μ)
    (hcons : Prior.assumption_unconfoundedness_consistency S)
    (hind : Prior.assumption_unconfoundedness_independence S)
    (co : ℝ) (hov : Prior.overlapAt S co) :
    P.μ[Prior.potentialY S a | S.toPOBackdoorSystem.sigmaX] =ᵐ[P.μ]
      fun w => Prior.outcomeRegression S a (Prior.observedX S w) := by
  classical
  let A := {w | Prior.observedD S w = a}
  let π : ℝ × ℝ → ℝ := if a then Prod.fst else Prod.snd
  have hπ : Measurable π := by
    first | fun_prop | dsimp only [π]; cases a <;> dsimp <;> fun_prop
  have hA : MeasurableSet A := by
    first | fun_prop | exact S.toPOBackdoorSystem.measurable_factualD (measurableSet_singleton a)
  have hY : Measurable (Prior.potentialY S a) := by fun_prop [Prior.potentialY]
  have hfac (B : Set ℝ) (hB : MeasurableSet B) :
      P.μ[A.indicator (fun w => B.indicator (fun _ => (1 : ℝ))
        (Prior.potentialY S a w)) | S.toPOBackdoorSystem.sigmaX] =ᵐ[P.μ]
      fun w => P.μ[fun z => B.indicator (fun _ => (1 : ℝ))
        (Prior.potentialY S a z) | S.toPOBackdoorSystem.sigmaX] w *
        P.μ[A.indicator (fun _ => (1 : ℝ)) | S.toPOBackdoorSystem.sigmaX] w := by
    have h := hind (π ⁻¹' B) (hπ hB) {a} (measurableSet_singleton a)
    have hcoord : (fun w => (π ⁻¹' B).indicator (fun _ => (1 : ℝ))
        (Prior.potentialY S true w, Prior.potentialY S false w)) =
        (fun w => B.indicator (fun _ => (1 : ℝ)) (Prior.potentialY S a w)) := by
      cases a <;> rfl
    have harm : (fun w => ({a} : Set Bool).indicator (fun _ => (1 : ℝ))
        (Prior.observedD S w)) = A.indicator (fun _ => (1 : ℝ)) := by
      ext w
      simp [A, Set.indicator]
    have hprod : (fun w => (π ⁻¹' B).indicator (fun _ => (1 : ℝ))
        (Prior.potentialY S true w, Prior.potentialY S false w) *
        ({a} : Set Bool).indicator (fun _ => (1 : ℝ)) (Prior.observedD S w)) =
        A.indicator (fun w => B.indicator (fun _ => (1 : ℝ))
          (Prior.potentialY S a w)) := by
      rw [show (fun w => (π ⁻¹' B).indicator (fun _ => (1 : ℝ))
          (Prior.potentialY S true w, Prior.potentialY S false w) *
          ({a} : Set Bool).indicator (fun _ => (1 : ℝ)) (Prior.observedD S w)) =
          (fun w => B.indicator (fun _ => (1 : ℝ)) (Prior.potentialY S a w) *
            A.indicator (fun _ => (1 : ℝ)) w) from
          congrArg₂ (fun f g : P.Ω → ℝ => fun w => f w * g w) hcoord harm]
      ext w
      by_cases hw : w ∈ A <;> simp [hw]
    simpa only [hprod, hcoord, harm, Prior.observedX,
      Causalean.PO.POBackdoorSystem.sigmaX] using h
  have hpot := conditionalFactorization_integrable P.μ (Prior.potentialY S a) hY hYi
    A hA S.toPOBackdoorSystem.sigmaX S.toPOBackdoorSystem.sigmaX_le hfac
  have hselected : A.indicator (Prior.observedY S) =ᵐ[P.μ]
      A.indicator (Prior.potentialY S a) := by
    filter_upwards [hcons] with w hw
    by_cases ha : w ∈ A
    · have hd : Prior.observedD S w = a := ha
      simp only [Set.indicator_of_mem ha]
      rw [hw, hd]
      cases a <;> rfl
    · simp [ha]
  have hobs := (condExp_congr_ae hselected).symm.trans (Prior.observation_arm_moment S a)
  filter_upwards [hpot, hobs, Prior.observation_arm_probability S a,
    Prior.observation_arm_probability_pos S co hov a] with w hpot hobs hp hpos
  apply mul_right_cancel₀ (ne_of_gt hpos)
  change P.μ[Prior.potentialY S a | S.toPOBackdoorSystem.sigmaX] w *
      P.μ[A.indicator (fun _ => (1 : ℝ)) | S.toPOBackdoorSystem.sigmaX] w =
    Prior.outcomeRegression S a (Prior.observedX S w) *
      P.μ[A.indicator (fun _ => (1 : ℝ)) | S.toPOBackdoorSystem.sigmaX] w
  rw [← hpot, hobs, hp]
end Papers.CateLrNov22
