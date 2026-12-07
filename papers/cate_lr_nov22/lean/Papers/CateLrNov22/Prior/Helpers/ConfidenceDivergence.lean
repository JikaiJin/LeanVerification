module
public import Papers.CateLrNov22.Prior.Helpers.Experiments
public import Causalean.Mathlib.Probability.Kernel.ThreeBernoulli.SelectedLawKL
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Causalean.Mathlib.InformationTheory.ProductKLLeCam
public import Causalean.Stat.Minimax.BretagnolleHuber
public import Causalean.Stat.Minimax.SharpHellinger

/-! Exact divergence bounds for the confidence two-point experiment. -/

public section

set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace Papers.CateLrNov22.Prior
open MeasureTheory InformationTheory
open scoped ENNReal BigOperators
open Causalean.Mathlib.Probability.Kernel.ThreeBernoulli
open Causalean.Mathlib.Probability.Kernel.ThreeBernoulli.SelectedLawKL

/-- [Encoding the selected Boolean outcome as the real number zero or one, while
retaining covariates and treatment, is measurable](goal). -/
@[fun_prop] lemma selectedObservation_measurable {X : Type*} [MeasurableSpace X] :
    Measurable (fun w : X × (Bool × Bool) =>
      (w.1, w.2.1, if w.2.2 then (1 : ℝ) else 0)) := by
  apply measurable_fst.prodMk
  apply Measurable.prodMk (by fun_prop)
  exact Measurable.ite ((measurable_snd.snd) (MeasurableSet.singleton true))
    measurable_const measurable_const

/-- If [the candidate's propensity and outcome regressions are measurable](hyp:hz),
[its observation law equals the selected Boolean experiment's law after the outcome
is encoded as the real number zero or one](goal). -/
lemma observationLaw_selected {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (z : Candidate X)
    (hz : measurablePair z) :
    observationLaw P z =
      (selectedLaw P (fun x => clipProbability (z.1 x))
        (fun x => clipProbability (z.2 false x))
        (fun x => clipProbability (z.2 true x))).map
          (fun w => (w.1, w.2.1, if w.2.2 then (1 : ℝ) else 0)) := by
  classical
  rcases hz with ⟨hm, hg⟩
  let e := fun x => clipProbability (z.1 x)
  let q0 := fun x => clipProbability (z.2 false x)
  let q1 := fun x => clipProbability (z.2 true x)
  have he : Measurable e := by dsimp [e, clipProbability]; fun_prop
  have hq0 : Measurable q0 := by dsimp [q0, clipProbability]; fun_prop
  have hq1 : Measurable q1 := by dsimp [q1, clipProbability]; fun_prop
  have henc : Measurable (fun w : X × (Bool × Bool) =>
      (w.1, w.2.1, if w.2.2 then (1 : ℝ) else 0)) := by
    fun_prop
  have hd : Measurable (selectedDensity e q0 q1) := by
    unfold selectedDensity cellMass
    have hb (p : X → ℝ) (hp : Measurable p)
        (b : ((Bool × Bool) × X) → Bool) (hm : Measurable b) :
        Measurable (fun w : (Bool × Bool) × X =>
          Causalean.Mathlib.Probability.Kernel.ThreeBernoulli.bitMass (p w.2) (b w)) := by
      unfold Causalean.Mathlib.Probability.Kernel.ThreeBernoulli.bitMass
      apply Measurable.ite
      · exact hm (MeasurableSet.singleton true)
      · fun_prop
      · fun_prop
    apply ENNReal.measurable_ofReal.comp
    apply Measurable.mul
    · exact hb e he (fun w => w.1.1) (by fun_prop)
    · unfold Causalean.Mathlib.Probability.Kernel.ThreeBernoulli.bitMass
      have hq : Measurable (fun w : (Bool × Bool) × X =>
          if w.1.1 then q1 w.2 else q0 w.2) :=
        Measurable.ite ((measurable_fst.fst) (MeasurableSet.singleton true))
          (hq1.comp measurable_snd) (hq0.comp measurable_snd)
      exact Measurable.ite ((measurable_fst.snd) (MeasurableSet.singleton true))
        hq (measurable_const.sub hq)
  have hmap (a y : Bool) : Measurable
      (fun x : X => (x, a, if y then (1 : ℝ) else 0)) := by fun_prop
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply henc hS, selectedLaw, Measure.map_apply (by fun_prop)
    (hS.preimage henc), withDensity_apply _ ((hS.preimage henc).preimage (by fun_prop)),
    ← lintegral_indicator ((hS.preimage henc).preimage (by fun_prop))]
  rw [lintegral_prod_symm' _ (hd.indicator ((hS.preimage henc).preimage (by fun_prop)))]
  simp only [observationLaw, Measure.finsetSum_apply,
    Measure.map_apply (hmap _ _) hS,
    withDensity_apply _ (hS.preimage (hmap _ _))]
  have hpre : MeasurableSet ((fun w : (Bool × Bool) × X =>
      (w.2, w.1.1, if w.1.2 then (1 : ℝ) else 0)) ⁻¹' S) :=
    hS.preimage (henc.comp (show Measurable
      (fun w : (Bool × Bool) × X => (w.2, w.1)) by fun_prop))
  have hsum : (∫⁻ x, (∫⁻ w : Bool × Bool,
      ((fun w : (Bool × Bool) × X =>
        (w.2, w.1.1, if w.1.2 then (1 : ℝ) else 0)) ⁻¹' S).indicator
          (selectedDensity e q0 q1) (w, x)
          ∂(Measure.count.prod Measure.count)) ∂P) =
      ∑ a : Bool, ∑ y : Bool,
        ∫⁻ x in (fun x : X => (x, a, if y then (1 : ℝ) else 0)) ⁻¹' S,
          ENNReal.ofReal (binaryMass z x a y) ∂P := by
    have hfinite (g : Bool × Bool → ℝ≥0∞) :
        (∫⁻ w, g w ∂(Measure.count.prod Measure.count)) =
          ∑ a : Bool, ∑ y : Bool, g (a, y) := by
      rw [lintegral_prod _ (measurable_of_finite g).aemeasurable]
      simp only [lintegral_count, tsum_fintype]
    simp_rw [hfinite]
    rw [lintegral_finsetSum _ (fun a _ => by fun_prop)]
    apply Finset.sum_congr rfl
    intro a ha
    rw [lintegral_finsetSum _ (fun y _ => by fun_prop)]
    apply Finset.sum_congr rfl
    intro y hy
    rw [← lintegral_indicator (hS.preimage (by fun_prop))]
    apply lintegral_congr
    intro x
    cases a <;> cases y <;>
      simp [Set.indicator, selectedDensity, cellMass, binaryMass,
        Papers.CateLrNov22.Prior.bitMass, Causalean.Mathlib.Probability.Kernel.ThreeBernoulli.bitMass,
        e, q0, q1]
  exact hsum.symm

/-- If [the absolute perturbation is at most one quarter](hyp:ht),
[the Bernoulli KL divergence from success probability one half plus the perturbation
to success probability one half is at most four times the squared perturbation](goal). -/
lemma confidence_bernoulli_kl {t : ℝ} (ht : |t| ≤ 1/4) :
    bernoulliKL (1/2+t) (1/2) ≤ 4*t^2 := by
  have h := Causalean.Mathlib.Analysis.bernoulli_kl_le_four_sq_sub_of_mem_quarter_band
    (p := 1/2+t) (q := 1/2) (by linarith [(abs_le.mp ht).1])
    (by linarith [(abs_le.mp ht).2]) (by norm_num) (by norm_num)
  simpa only [bernoulliKL, add_sub_cancel_left] using h

/-- For [a measurable perturbation](hyp:hf) whose [absolute value is at most one quarter
everywhere](hyp:hbound), [the KL divergence from the selected experiment with treatment
probability one half and treated success probability one half plus the perturbation to
the experiment with all probabilities one half is at most twice the population
mean squared perturbation](goal). -/
lemma confidence_selected_kl {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (f : X → ℝ)
    (hf : Measurable f) (hbound : ∀ x, |f x| ≤ 1/4) :
    (klDiv (selectedLaw P (fun _ => 1/2) (fun _ => 1/2) (fun x => 1/2+f x))
      (selectedLaw P (fun _ => 1/2) (fun _ => 1/2) (fun _ => 1/2))).toReal ≤
        2 * ∫ x, (f x)^2 ∂P := by
  have hhalf (x : X) : (1/2 : ℝ) ∈ Set.Icc (1/4) (1-1/4) := by norm_num
  have hplus (x : X) : 1/2+f x ∈ Set.Icc (1/4) (1-1/4) := by
    constructor <;> linarith [(abs_le.mp (hbound x)).1, (abs_le.mp (hbound x)).2]
  rw [selectedLaw_klDiv_toReal_eq_integral P _ _ _ _ _
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by norm_num : (0 : ℝ) < 1/4) hhalf hhalf hplus hhalf hhalf]
  have hint : Integrable (fun x => 2*(f x)^2) P := by
    apply Integrable.of_bound (by fun_prop) (2*(1/4)^2)
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hx := (abs_le.mp (hbound x))
    nlinarith [sq_nonneg (f x)]
  calc
    _ ≤ ∫ x, 2*(f x)^2 ∂P := by
      refine integral_mono_of_nonneg ?_ hint ?_
      · filter_upwards [] with x
        have hnonneg : 0 ≤ bernoulliKL (1/2+f x) (1/2) := by
          rw [bernoulliKL, ← Causalean.Mathlib.Probability.bernoulliLaw_klDiv_toReal
            (by linarith [(hplus x).1]) (by linarith [(hplus x).2])
            (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) < 1)]
          exact ENNReal.toReal_nonneg
        simpa only [Pi.zero_apply, show bernoulliKL (1/2) (1/2) = 0 by norm_num [bernoulliKL], mul_zero, zero_add] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) hnonneg
      · filter_upwards [] with x
        have h := confidence_bernoulli_kl (hbound x)
        rw [show bernoulliKL (1/2) (1/2) = 0 by norm_num [bernoulliKL]]
        simp only [mul_zero, zero_add]
        linarith
    _ = _ := integral_const_mul _ _

/-- For [a measurable perturbation](hyp:hf) whose [absolute value is at most one quarter
everywhere](hyp:hbound), [the observation law with propensity and control regression
one half and treated regression one half plus the perturbation is absolutely continuous
with respect to the constant-one-half reference law, has finite KL divergence from it,
and has KL divergence at most twice the population mean squared perturbation](goal). -/
lemma confidence_observation_kl_of_bound {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (f : X → ℝ)
    (hf : Measurable f) (hbound : ∀ x, |f x| ≤ 1/4) :
    let z : Candidate X := (fun _ => 1/2, fun a x => if a then 1/2+f x else 1/2)
    observationLaw P z ≪ observationLaw P (constantPair X) ∧
      klDiv (observationLaw P z) (observationLaw P (constantPair X)) ≠ ⊤ ∧
      (klDiv (observationLaw P z) (observationLaw P (constantPair X))).toReal ≤
        2 * ∫ x, (f x)^2 ∂P := by
  intro z
  have hhalf (x : X) : (1/2 : ℝ) ∈ Set.Icc (1/4) (1-1/4) := by norm_num
  have hplus (x : X) : 1/2+f x ∈ Set.Icc (1/4) (1-1/4) := by
    constructor <;> linarith [(abs_le.mp (hbound x)).1, (abs_le.mp (hbound x)).2]
  let Q := selectedLaw P (fun _ => 1/2) (fun _ => 1/2) (fun x => 1/2+f x)
  let Q0 := selectedLaw P (fun _ => 1/2) (fun _ => 1/2) (fun _ => 1/2)
  have hclip0 : clipProbability (1/2) = 1/2 := by norm_num [clipProbability]
  have hclip (x : X) : clipProbability (1/2+f x) = 1/2+f x := by
    rw [clipProbability, max_eq_left (by linarith [(hplus x).1]),
      min_eq_left (by linarith [(hplus x).2])]
  have hz : measurablePair z := by
    constructor
    · dsimp [z]; fun_prop
    · intro a; cases a <;> dsimp [z] <;> fun_prop
  have hz0 : measurablePair (constantPair X) := ⟨by fun_prop, fun _ => by fun_prop⟩
  have hobs : observationLaw P z = Q.map
      (fun w => (w.1, w.2.1, if w.2.2 then (1 : ℝ) else 0)) := by
    rw [observationLaw_selected P z hz]
    simp only [z, Bool.false_eq_true, if_false, if_true, hclip0, hclip, Q]
  have hobs0 : observationLaw P (constantPair X) = Q0.map
      (fun w => (w.1, w.2.1, if w.2.2 then (1 : ℝ) else 0)) := by
    rw [observationLaw_selected P _ hz0]
    simp only [constantPair, hclip0, Q0]
  have hac : Q ≪ Q0 := selectedLaw_ac P _ _ _ _ _
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by norm_num : (0 : ℝ) < 1/4) hhalf hhalf hhalf
  have hint : Integrable (llr Q Q0) Q := selectedLaw_llr_integrable P _ _ _ _ _
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by norm_num : (0 : ℝ) < 1/4) hhalf hhalf hplus hhalf hhalf
  let : IsProbabilityMeasure Q := selectedLaw_probability P _ _ _
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun _ => by norm_num) (fun _ => by norm_num)
    (fun x => ⟨by linarith [(hplus x).1], by linarith [(hplus x).2]⟩)
  let : IsProbabilityMeasure Q0 := selectedLaw_probability P _ _ _
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
  have hfin := klDiv_ne_top hac hint
  have hmap := klDiv_map_le Q Q0 (selectedObservation_measurable (X := X))
  rw [hobs, hobs0]
  refine ⟨hac.map (by fun_prop), ne_top_of_le_ne_top hfin hmap, ?_⟩
  exact (ENNReal.toReal_mono hfin hmap).trans (confidence_selected_kl P f hf hbound)

/-- For [a measurable perturbation](hyp:hf) whose [absolute value is at most one quarter
almost surely](hyp:hbound), [the observation law with propensity and control regression
one half and treated regression one half plus the perturbation is absolutely continuous
with respect to the constant-one-half reference law, has finite KL divergence from it,
and has KL divergence at most twice the population mean squared perturbation](goal). -/
lemma confidence_observation_kl {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (f : X → ℝ)
    (hf : Measurable f) (hbound : ∀ᵐ x ∂P, |f x| ≤ 1/4) :
    let z : Candidate X := (fun _ => 1/2, fun a x => if a then 1/2+f x else 1/2)
    observationLaw P z ≪ observationLaw P (constantPair X) ∧
      klDiv (observationLaw P z) (observationLaw P (constantPair X)) ≠ ⊤ ∧
      (klDiv (observationLaw P z) (observationLaw P (constantPair X))).toReal ≤
        2 * ∫ x, (f x)^2 ∂P := by
  intro z
  let g := fun x => max (-(1/4)) (min (f x) (1/4))
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hgBound (x : X) : |g x| ≤ 1/4 := by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have heq : f =ᵐ[P] g := by
    filter_upwards [hbound] with x hx
    dsimp [g]
    rw [min_eq_left (abs_le.mp hx).2, max_eq_right (abs_le.mp hx).1]
  have hz : measurablePair z := by
    constructor
    · dsimp [z]; fun_prop
    · intro a; cases a <;> dsimp [z] <;> fun_prop
  have hzg : measurablePair
      ((fun _ => 1/2, fun a x => if a then 1/2+g x else 1/2) : Candidate X) := by
    constructor
    · fun_prop
    · intro a; cases a <;> dsimp <;> fun_prop
  have hlaw := observationLaw_congr_ae P z _ hz hzg Filter.EventuallyEq.rfl (fun a => by
    filter_upwards [heq] with x hx
    dsimp [z]
    rw [hx])
  have hint : (∫ x, (f x)^2 ∂P) = ∫ x, (g x)^2 ∂P :=
    integral_congr_ae (heq.fun_comp (fun t : ℝ => t^2))
  rw [hlaw, hint]
  exact confidence_observation_kl_of_bound P g hg hgBound

/-- For [a measurable perturbation](hyp:hf) whose [absolute value is at most one quarter
almost surely](hyp:hbound), [the law of n independent observations with propensity and
control regression one half and treated regression one half plus the perturbation is
absolutely continuous with respect to the constant-one-half reference sample law,
has finite KL divergence from it, and has KL divergence at most twice n times the
population mean squared perturbation](goal). -/
lemma confidence_sample_kl {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (f : X → ℝ)
    (hf : Measurable f) (hbound : ∀ᵐ x ∂P, |f x| ≤ 1/4) (n : ℕ) :
    let z : Candidate X := (fun _ => 1/2, fun a x => if a then 1/2+f x else 1/2)
    sampleLaw (observationLaw P z) n ≪ sampleLaw (observationLaw P (constantPair X)) n ∧
      klDiv (sampleLaw (observationLaw P z) n)
        (sampleLaw (observationLaw P (constantPair X)) n) ≠ ⊤ ∧
      (klDiv (sampleLaw (observationLaw P z) n)
        (sampleLaw (observationLaw P (constantPair X)) n)).toReal ≤
          2*(n : ℝ)*(∫ x, (f x)^2 ∂P) := by
  intro z
  have hz : measurablePair z := by
    constructor
    · dsimp [z]; fun_prop
    · intro a; cases a <;> dsimp [z] <;> fun_prop
  let : IsProbabilityMeasure (observationLaw P z) := observationLaw_probability P z hz
  let : IsProbabilityMeasure (observationLaw P (constantPair X)) :=
    observationLaw_probability P _ ⟨by fun_prop, fun _ => by fun_prop⟩
  obtain ⟨hac, hfin, hboundKL⟩ := confidence_observation_kl P f hf hbound
  have ht := Causalean.Mathlib.InformationTheory.productKL_tensorization n _ _
    hac (klDiv_ne_top_iff.mp hfin).2
  refine ⟨Causalean.Mathlib.Probability.ProductAbsolutelyContinuous.pi_iid_absolutelyContinuous _ _ hac n,
    ht.1, ht.2.2.trans ?_⟩
  calc
    _ ≤ (n : ℝ)*(2*∫ x, (f x)^2 ∂P) :=
      mul_le_mul_of_nonneg_left hboundKL (Nat.cast_nonneg n)
    _ = _ := by ring

/-- If [the first probability law is absolutely continuous with respect to the
second](hyp:hac) and [its KL divergence from the second is finite](hyp:hfin),
[their total variation distance is at most the square root of one minus the
exponential of the negative KL divergence](goal). -/
lemma confidence_bretagnolle_huber {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hac : P ≪ Q) (hfin : klDiv P Q ≠ ⊤) :
    Causalean.Stat.tvDist P Q ≤ Real.sqrt (1-Real.exp (-(klDiv P Q).toReal)) := by
  let q : X → ℝ := fun x => (P.rnDeriv Q x).toReal
  let rho : ℝ := ∫ x, Real.sqrt (q x) ∂Q
  have hq : Integrable q Q := Measure.integrable_toReal_rnDeriv
  have hq0 (x : X) : 0 ≤ q x := ENNReal.toReal_nonneg
  have hq1 : (∫ x, q x ∂Q) = 1 := by
    rw [Measure.integral_toReal_rnDeriv hac]
    simp
  have h1 : (∫ _ : X, (1 : ℝ) ∂Q) = 1 := by simp
  have hsqrt : Integrable (fun x => Real.sqrt (q x)) Q :=
    Causalean.Stat.integrable_sqrt_rnDeriv P Q
  have hrho : 0 ≤ rho := integral_nonneg (fun _ => Real.sqrt_nonneg _)
  have henergy : Causalean.Stat.hellingerSqDensity Q q (fun _ => 1) = 2-2*rho := by
    unfold Causalean.Stat.hellingerSqDensity
    have heq : (fun x => (Real.sqrt (q x) - Real.sqrt 1)^2) =
        (fun x => q x + 1 - 2*Real.sqrt (q x)) := by
      funext x
      rw [Real.sqrt_one]
      nlinarith [Real.sq_sqrt (hq0 x)]
    have hadd : Integrable (fun x => q x + 1) Q := hq.add (integrable_const 1)
    have hmul : Integrable (fun x => 2*Real.sqrt (q x)) Q := hsqrt.const_mul 2
    rw [heq, integral_sub hadd hmul,
      integral_add hq (integrable_const 1), integral_const_mul, hq1, h1]
    ring
  have hbounds := Causalean.Stat.Minimax.hellingerSqDensity_bounds Q q (fun _ => 1)
    hq (integrable_const 1) hq0 (fun _ => zero_le_one) hq1 h1
  have hgap := Causalean.Stat.Minimax.integral_abs_sub_le_sqrt_hellinger_energy
    Q q (fun _ => 1) hq (integrable_const 1) hq0 (fun _ => zero_le_one) hq1 h1
  rw [henergy] at hgap hbounds
  have hcs := (Causalean.Stat.tvDist_le_half_integral_abs_rnDeriv P Q hac).trans
    (mul_le_mul_of_nonneg_left hgap (by norm_num : (0 : ℝ) ≤ 1/2))
  have hrad : 0 ≤ (2-2*rho)*(4-(2-2*rho)) := by
    exact mul_nonneg hbounds.1 (by linarith [hbounds.2])
  have htv0 : 0 ≤ Causalean.Stat.tvDist P Q := Causalean.Stat.tvDist_nonneg
  have htvSq : (Causalean.Stat.tvDist P Q)^2 ≤ 1-rho^2 := by
    nlinarith [Real.sq_sqrt hrad, Real.sqrt_nonneg ((2-2*rho)*(4-(2-2*rho)))]
  have hjensen := Causalean.Stat.exp_neg_half_klDiv_le_bhattacharyya
    P Q hac (klDiv_ne_top_iff.mp hfin).2
  have hexp : Real.exp (-(klDiv P Q).toReal) =
      (Real.exp (-(1/2)*(klDiv P Q).toReal))^2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hKL : Real.exp (-(klDiv P Q).toReal) ≤ rho^2 := by
    rw [hexp]
    change Real.exp (-(1/2)*(klDiv P Q).toReal) ≤ rho at hjensen
    nlinarith [Real.exp_nonneg (-(1/2)*(klDiv P Q).toReal)]
  have hradKL : 0 ≤ 1-Real.exp (-(klDiv P Q).toReal) := by nlinarith [sq_nonneg (Causalean.Stat.tvDist P Q)]
  nlinarith [Real.sq_sqrt hradKL,
    Real.sqrt_nonneg (1-Real.exp (-(klDiv P Q).toReal))]

end Papers.CateLrNov22.Prior
