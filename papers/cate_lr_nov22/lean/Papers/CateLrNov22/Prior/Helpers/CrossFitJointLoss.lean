module
public import Papers.CateLrNov22.Prior.Helpers.RKHSLearners
public import Papers.CateLrNov22.Prior.Helpers.RKHSProcessReduction
public import Papers.CateLrNov22.Prior.Helpers.CrossFitProbability
public import Mathlib.MeasureTheory.Integral.Prod

/-! Jointly measurable uniform loss events for a fixed RKHS ball.
The training parameter is kept in the event; no sectionwise choice of events
is used. The population norm is the current paper's actual cube L2 norm.
-/

@[expose] public section

namespace Papers.CateLrNov22.Prior.CrossFitJointLoss
open MeasureTheory StatLean.NonparametricStatistics TopologicalSpace
open scoped BigOperators ENNReal Topology
noncomputable section

variable {T Z H : Type*} [MeasurableSpace T] [MeasurableSpace Z] {d : ℕ}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (Cube d) ℝ]

/-- For [an RKHS](hyp:H) on [a cube of dimension $d$](hyp:d), [a training-parameter
space](hyp:T), [an observation space](hyp:Z), [a covariate map into the cube](hyp:X), [a center in the RKHS](hyp:p),
[a pseudo-outcome depending on the training parameter and observation](hyp:S),
[a candidate in the RKHS](hyp:theta), and [a training-parameter and observation
pair](hyp:q), [the quadratic loss increment](goal) is the squared
candidate-minus-center difference plus twice that difference times the
center-minus-pseudo-outcome residual. -/
def score (X : Z → Cube d) (p : H) (S : T → Z → ℝ) (theta : H) (q : T × Z) : ℝ :=
  (theta (X q.2)-p (X q.2))^2 +
    2*(p (X q.2)-S q.1 q.2)*(theta (X q.2)-p (X q.2))

/-- For [an RKHS](hyp:H) on [a cube of dimension $d$](hyp:d), [a training-parameter
space](hyp:T), [an observation space](hyp:Z), [an observation measure](hyp:μ), [a covariate map into the cube](hyp:X),
[an RKHS center](hyp:p), [a training-dependent pseudo-outcome](hyp:S), [an RKHS
candidate](hyp:theta), [an evaluation sample size](hyp:m), and [a training
parameter paired with an evaluation sample](hyp:q), [the loss deviation](goal)
is the population quadratic loss increment minus its evaluation-sample average. -/
def deviation (μ : Measure Z) (X : Z → Cube d) (p : H) (S : T → Z → ℝ)
    (theta : H) (m : ℕ) (q : T × (Fin m → Z)) : ℝ :=
  (∫ z, score X p S theta (q.1,z) ∂μ) -
    (m : ℝ)⁻¹ * ∑ i, score X p S theta (q.1,q.2 i)

/-- For [an RKHS](hyp:H) on [a cube of dimension $d$](hyp:d), [a training-parameter
space](hyp:T), [an observation space](hyp:Z), [an observation measure](hyp:μ), [a covariate map into the cube](hyp:X),
[an RKHS center](hyp:p), [a training-dependent pseudo-outcome](hyp:S), [an RKHS
ball radius](hyp:R), [an evaluation sample size](hyp:m), and [an additive error
allowance](hyp:err), [the uniform concentration event](goal) consists of
training-parameter and evaluation-sample pairs for which every candidate in the
ball has absolute loss deviation at most one quarter of its squared population
L2 distance from the center plus the error allowance. -/
def goodEvent (μ : Measure Z) (X : Z → Cube d) (p : H) (S : T → Z → ℝ)
    (R : ℝ) (m : ℕ) (err : ℝ) : Set (T × (Fin m → Z)) :=
  {q | ∀ theta : H, ‖theta‖ ≤ R → |deviation μ X p S theta m q| ≤
    ‖kernelL2 (cubeMeasure d) theta-kernelL2 (cubeMeasure d) p‖^2/4+err}

/-- For [a separable RKHS with continuous kernel and bounded square-root
diagonal of supremum $\kappa$](hyp:hk), if [the covariate map is measurable](hyp:hX)
and [the pseudo-outcome is jointly measurable in training parameter and
observation](hyp:hS), [the quadratic loss increment for a fixed candidate and
center is jointly measurable in training parameter and observation](goal). -/
@[fun_prop] lemma measurable_score (kappa : ℝ) (hk : assumption_rkhs_setup H kappa)
    (X : Z → Cube d) (hX : Measurable X) (p : H) (S : T → Z → ℝ)
    (hS : Measurable (Function.uncurry S)) (theta : H) : Measurable (score X p S theta) := by
  have ht := (kernel_measurable_memLp H kappa hk theta 2).1
  have hp := (kernel_measurable_memLp H kappa hk p 2).1
  unfold score
  fun_prop

/-- [At any fixed training parameter and observation, the quadratic loss
increment is continuous as a function of the RKHS candidate](goal). -/
@[fun_prop] lemma continuous_score_parameter (X : Z → Cube d) (p : H)
    (S : T → Z → ℝ) (q : T × Z) :
    Continuous (fun theta : H => score X p S theta q) := by
  have hf : Continuous (fun theta : H => theta (X q.2)) := RKHS.continuous_eval (X q.2)
  unfold score
  exact ((hf.sub continuous_const).pow 2).add
    (continuous_const.mul (hf.sub continuous_const))

/-- For [a separable RKHS with continuous kernel and bounded square-root
diagonal of supremum $\kappa$](hyp:hk), assume [the
ball radius is nonnegative](hyp:hR), [the pseudo-outcome envelope is
nonnegative](hyp:hM), [the center has norm at most the radius](hyp:hp), [each
training parameter gives a pseudo-outcome almost surely bounded in absolute
value by the envelope](hyp:hS), and [the candidate has norm at most the
radius](hyp:htheta). Then [the absolute loss increment is almost surely at most
$(2\kappa R)^2+2(\kappa R+M)(2\kappa R)$ at the selected training
parameter](goal). -/
lemma score_bound (kappa : ℝ) (hk : assumption_rkhs_setup H kappa)
    (μ : Measure Z) (X : Z → Cube d) (p : H) (S : T → Z → ℝ)
    (R M : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M) (hp : ‖p‖ ≤ R)
    (hS : ∀ t, ∀ᵐ z ∂μ, |S t z| ≤ M) (t : T) (theta : H) (htheta : ‖theta‖ ≤ R) :
    ∀ᵐ z ∂μ, |score X p S theta (t,z)| ≤
      (2*kappa*R)^2+2*(kappa*R+M)*(2*kappa*R) := by
  have heval (f : H) (x : Cube d) : |f x| ≤ kappa*‖f‖ := by
    have hkn : ‖kernelFun H x‖ ≤ kappa := by
      have heq : ‖kernelFun H x‖ = Real.sqrt (scalarKernel H x x) := by
        rw [scalarKernel_eq_inner, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
      rw [heq]
      exact hk.2.2.2.1 x
    exact (norm_apply_le f x).trans (mul_le_mul_of_nonneg_right hkn (norm_nonneg f))
  have hkap := hk.2.2.1
  have hB : 0 ≤ 2*kappa*R := by positivity
  have hA : 0 ≤ kappa*R+M := by positivity
  filter_upwards [hS t] with z hz
  have htheta := (heval theta (X z)).trans (mul_le_mul_of_nonneg_left htheta hkap)
  have hpz := (heval p (X z)).trans (mul_le_mul_of_nonneg_left hp hkap)
  have hf : |theta (X z)-p (X z)| ≤ 2*kappa*R :=
    (abs_sub _ _).trans (by linarith)
  have hxi : |p (X z)-S t z| ≤ kappa*R+M :=
    (abs_sub _ _).trans (add_le_add hpz hz)
  calc
    _ ≤ |(theta (X z)-p (X z))^2| +
        |2*(p (X z)-S t z)*(theta (X z)-p (X z))| := abs_add_le _ _
    _ = |theta (X z)-p (X z)|^2 +
        2*|p (X z)-S t z| * |theta (X z)-p (X z)| := by
      rw [abs_pow, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ _ := add_le_add (pow_le_pow_left₀ (abs_nonneg _) hf 2)
      (mul_le_mul (mul_le_mul_of_nonneg_left hxi (by norm_num)) hf
        (abs_nonneg _) (by positivity))

/-- For [a separable RKHS with continuous kernel and bounded square-root
diagonal of supremum $\kappa$](hyp:hk), if [the covariate map is measurable](hyp:hX)
and [the pseudo-outcome is jointly measurable in training parameter and
observation](hyp:hS), [the population-minus-empirical loss increment for a fixed
RKHS candidate is jointly measurable in training parameter and evaluation
sample under the observation probability law](goal). -/
@[fun_prop] lemma measurable_deviation (kappa : ℝ) (hk : assumption_rkhs_setup H kappa)
    (μ : Measure Z) [IsProbabilityMeasure μ] (X : Z → Cube d) (hX : Measurable X)
    (p : H) (S : T → Z → ℝ) (hS : Measurable (Function.uncurry S)) (theta : H) (m : ℕ) :
    Measurable (deviation μ X p S theta m) := by
  have hs := measurable_score kappa hk X hX p S hS theta
  have hpop : Measurable (fun t : T => ∫ z, score X p S theta (t,z) ∂μ) :=
    hs.stronglyMeasurable.integral_prod_right'.measurable
  unfold deviation
  apply (hpop.comp measurable_fst).sub
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro i _
  exact hs.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

/-- Assume [a separable RKHS with continuous kernel and bounded square-root
diagonal of supremum $\kappa$](hyp:hk), [a measurable covariate map](hyp:hX), [a
jointly measurable pseudo-outcome](hyp:hSm), [a nonnegative ball radius](hyp:hR),
[a nonnegative pseudo-outcome envelope](hyp:hM), [a center in that ball](hyp:hp),
and [an almost-sure absolute pseudo-outcome bound by that envelope for every
training parameter](hyp:hS). Then [at each fixed training parameter the
population loss increment under the observation probability law is continuous
in the candidate restricted to the RKHS ball](goal). -/
@[fun_prop] lemma continuous_population (kappa : ℝ) (hk : assumption_rkhs_setup H kappa)
    (μ : Measure Z) [IsProbabilityMeasure μ] (X : Z → Cube d) (hX : Measurable X)
    (p : H) (S : T → Z → ℝ) (hSm : Measurable (Function.uncurry S))
    (R M : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M) (hp : ‖p‖ ≤ R)
    (hS : ∀ t, ∀ᵐ z ∂μ, |S t z| ≤ M) (t : T) :
    Continuous (fun theta : {theta : H // ‖theta‖ ≤ R} =>
      ∫ z, score X p S theta.1 (t,z) ∂μ) := by
  apply MeasureTheory.continuous_of_dominated
    (bound := fun _ => (2*kappa*R)^2+2*(kappa*R+M)*(2*kappa*R))
  · intro theta
    exact ((measurable_score kappa hk X hX p S hSm theta.1).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · intro theta
    simpa only [Real.norm_eq_abs] using
      score_bound kappa hk μ X p S R M hR hM hp hS t theta.1 theta.2
  · exact integrable_const _
  · apply Filter.Eventually.of_forall
    intro z
    exact (continuous_score_parameter X p S (t,z)).comp continuous_subtype_val

/-- Assume [a separable RKHS with continuous kernel and bounded square-root
diagonal of supremum $\kappa$](hyp:hk), [a measurable covariate map](hyp:hX), [a
jointly measurable pseudo-outcome](hyp:hSm), [a nonnegative ball radius](hyp:hR),
[a nonnegative pseudo-outcome envelope](hyp:hM), [a center in the ball](hyp:hp),
and [an almost-sure absolute pseudo-outcome bound by the envelope at every
training parameter](hyp:hS). Then [for each training parameter and evaluation
sample, the population-minus-empirical loss increment under the observation
probability law is continuous in the candidate restricted to the RKHS ball](goal). -/
@[fun_prop] lemma continuous_deviation_parameter
    (kappa : ℝ) (hk : assumption_rkhs_setup H kappa)
    (μ : Measure Z) [IsProbabilityMeasure μ] (X : Z → Cube d) (hX : Measurable X)
    (p : H) (S : T → Z → ℝ) (hSm : Measurable (Function.uncurry S))
    (R M : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M) (hp : ‖p‖ ≤ R)
    (hS : ∀ t, ∀ᵐ z ∂μ, |S t z| ≤ M) (m : ℕ) (q : T × (Fin m → Z)) :
    Continuous (fun theta : {theta : H // ‖theta‖ ≤ R} =>
      deviation μ X p S theta.1 m q) := by
  apply (continuous_population kappa hk μ X hX p S hSm R M hR hM hp hS q.1).sub
  apply Continuous.const_mul
  apply continuous_finsetSum
  intro i _
  exact (continuous_score_parameter X p S (q.1,q.2 i)).comp continuous_subtype_val

/-- Assume [a separable RKHS with continuous kernel and bounded square-root
diagonal of supremum $\kappa$](hyp:hk), [a measurable covariate map](hyp:hX), [a
jointly measurable pseudo-outcome](hyp:hSm), [a nonnegative ball radius](hyp:hR),
[a nonnegative pseudo-outcome envelope](hyp:hM), [a center in the ball](hyp:hp),
and [an almost-sure absolute pseudo-outcome bound by the envelope for every
training parameter](hyp:hS). Then [the event that all candidates in the ball
have absolute loss deviation at most one quarter of their squared population L2
distance from the center plus the error allowance is measurable in training
parameter and evaluation sample](goal). -/
lemma measurableSet_goodEvent (kappa : ℝ) (hk : assumption_rkhs_setup H kappa)
    (μ : Measure Z) [IsProbabilityMeasure μ] (X : Z → Cube d) (hX : Measurable X)
    (p : H) (S : T → Z → ℝ) (hSm : Measurable (Function.uncurry S))
    (R M : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M) (hp : ‖p‖ ≤ R)
    (hS : ∀ t, ∀ᵐ z ∂μ, |S t z| ≤ M) (m : ℕ) (err : ℝ) :
    MeasurableSet (goodEvent μ X p S R m err) := by
  let : SeparableSpace H := hk.1.some
  let : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  let W := {theta : H // ‖theta‖ ≤ R}
  let g (theta : W) (q : T × (Fin m → Z)) : EReal :=
    ((|deviation μ X p S theta.1 m q| -
      ‖kernelL2 (cubeMeasure d) theta.1-kernelL2 (cubeMeasure d) p‖^2/4-err : ℝ) : EReal)
  have hgm (theta : W) : Measurable (g theta) := by
    dsimp [g]
    fun_prop
  have hgc (q : T × (Fin m → Z)) : Continuous (fun theta : W => g theta q) := by
    have hdev := continuous_deviation_parameter kappa hk μ X hX p S hSm R M hR hM hp hS m q
    have hL2 := kernelL2_continuous kappa hk
    change Continuous (fun theta : W => ((_ : ℝ) : EReal))
    apply continuous_coe_real_ereal.comp
    exact ((hdev.abs.sub (((hL2.comp continuous_subtype_val).sub continuous_const).norm.pow 2
      |>.div_const 4)).sub continuous_const)
  obtain ⟨D, hDc, hD⟩ := exists_countable_dense W
  have hsup : Measurable (fun q => ⨆ theta : W, g theta q) := by
    let : Countable D := hDc.to_subtype
    have heq (q) : (⨆ theta : W, g theta q) = ⨆ theta : D, g theta.1 q :=
      (hD.ciSup (hgc q) (OrderTop.bddAbove _)).symm
    simp_rw [heq]
    exact Measurable.iSup (fun theta : D => hgm theta.1)
  have heq : goodEvent μ X p S R m err = {q | (⨆ theta : W, g theta q) ≤ 0} := by
    ext q
    simp only [goodEvent, Set.mem_ofPred_eq, iSup_le_iff]
    constructor
    · intro hq theta
      change (_ : EReal) ≤ ((0 : ℝ) : EReal)
      apply EReal.coe_le_coe_iff.mpr
      linarith [hq theta.1 theta.2]
    · intro hq theta htheta
      have hh := hq ⟨theta,htheta⟩
      change (_ : EReal) ≤ ((0 : ℝ) : EReal) at hh
      have hr := EReal.coe_le_coe_iff.mp hh
      dsimp [g] at hr
      linarith
  rw [heq]
  exact measurableSet_le hsup measurable_const

/-- Assume [a positive number of folds](hyp:hL), [a separable RKHS with continuous
kernel and bounded square-root diagonal of supremum $\kappa$](hyp:hk), [a
measurable covariate map](hyp:hX), [foldwise pseudo-outcomes depending only on
outside-fold training observations and one evaluation observation](hyp:S),
[joint measurability of each such pseudo-outcome](hyp:hSm), [a nonnegative ball
radius](hyp:hR), [a nonnegative pseudo-outcome envelope](hyp:hM), [a center in
the ball](hyp:hp), [an almost-sure absolute pseudo-outcome bound by the envelope
for each fold and training sample](hyp:hS), and [a nonnegative confidence
error](hyp:hdelta). If [every fixed-training fold event has probability at least
$1-\delta/L$ under independent evaluation observations](hyp:hsection), [with
probability at least $1-\delta$ under the full independent sample, all folds
and candidates in the ball have absolute population-minus-fold-average loss
increment at most one quarter of their squared population L2 distance from the
center plus the error allowance](goal). -/
lemma all_folds_good_probability {n L : ℕ} (hL : 0 < L)
    (kappa : ℝ) (hk : assumption_rkhs_setup H kappa)
    (μ : Measure Z) [IsProbabilityMeasure μ] (X : Z → Cube d) (hX : Measurable X)
    (fold : Fin L → Finset (Fin n)) (p : H)
    (S : ∀ k, CrossFitProductLaw.Outside (Z := Z) (fold k) → Z → ℝ)
    (hSm : ∀ k, Measurable (Function.uncurry (S k)))
    (R M : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M) (hp : ‖p‖ ≤ R)
    (hS : ∀ k t, ∀ᵐ z ∂μ, |S k t z| ≤ M) (err delta : ℝ) (hdelta : 0 ≤ delta)
    (hsection : ∀ k t, ENNReal.ofReal (1 - delta / (L : ℝ)) ≤
      sampleLaw μ (fold k).card
        (Prod.mk t ⁻¹' goodEvent μ X p (S k) R (fold k).card err)) :
    ENNReal.ofReal (1 - delta) ≤ sampleLaw μ n {s | ∀ k theta, ‖theta‖ ≤ R →
      |(∫ z, score X p (S k) theta ((fun i => s i.1),z) ∂μ) -
        ((fold k).card : ℝ)⁻¹ * ∑ i ∈ fold k,
          score X p (S k) theta ((fun j => s j.1),s i)| ≤
      ‖kernelL2 (cubeMeasure d) theta-kernelL2 (cubeMeasure d) p‖^2/4+err} := by
  have hm (k) := measurableSet_goodEvent kappa hk μ X hX p (S k) (hSm k)
    R M hR hM hp (hS k) (fold k).card err
  have hprob := (crossFit_all_folds_probability_of_sections hL μ fold
    (fun k => goodEvent μ X p (S k) R (fold k).card err) hm delta hdelta hsection).2
  apply hprob.trans
  apply measure_mono
  intro s hs k theta htheta
  have h := hs k theta htheta
  change |(∫ z, score X p (S k) theta ((CrossFitProductLaw.split (fold k) s).1,z) ∂μ) -
    ((fold k).card : ℝ)⁻¹ * ∑ i,
      score X p (S k) theta ((CrossFitProductLaw.split (fold k) s).1,
        (CrossFitProductLaw.split (fold k) s).2 i)| ≤ _ at h
  rw [CrossFitProductLaw.split_test_average (fold k) s
    (fun t z => score X p (S k) theta (t,z))] at h
  exact h

end
end Papers.CateLrNov22.Prior.CrossFitJointLoss
