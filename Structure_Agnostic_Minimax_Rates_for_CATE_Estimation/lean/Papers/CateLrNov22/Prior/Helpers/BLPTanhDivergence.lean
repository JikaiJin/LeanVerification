module
public import Causalean.Stat.Minimax.Pinsker
public import Papers.CateLrNov22.Prior.Helpers.BLPTanhModels
public import Papers.CateLrNov22.Prior.Helpers.SamplingDivergence
public import Toolkit.Foundations.Analysis.SpecialFunctions.Hyperbolic

/-! Exact treated-arm information bounds for the BLP tanh hypercube.

The common propensity is one half, so only half of the observation law
contributes to the Bernoulli KL. All bounds apply to the actual observation
and product laws, including the empty sample.
-/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory InformationTheory
open scoped ENNReal InnerProductSpace
open Causalean.Mathlib.Probability.Kernel.ThreeBernoulli
open Causalean.Mathlib.Probability.Kernel.ThreeBernoulli.SelectedLawKL
noncomputable section

/-- If [c is strictly between zero and one half](hyp:hc,hc1), [p and q are measurable](hyp:hp,hq),
and [both treated-arm Bernoulli probabilities lie between c and 1 − c everywhere](hyp:hpc,hqc),
then [the observation law with treated probability p is absolutely continuous with respect
to that with treated probability q, their KL divergence is finite and is at most the mean
squared difference between p and q divided by 2c(1 − c), when both models have treatment
probability one half and control-arm success probability one half](goal). -/
lemma blp_half_observation_kl {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] (c : ℝ) (hc : 0 < c) (hc1 : c < 1/2)
    (p q : X → ℝ) (hp : Measurable p) (hq : Measurable q)
    (hpc : ∀ x, p x ∈ Set.Icc c (1-c)) (hqc : ∀ x, q x ∈ Set.Icc c (1-c)) :
    let z1 : Candidate X := (fun _ => 1/2, fun a x => if a then p x else 1/2)
    let z2 : Candidate X := (fun _ => 1/2, fun a x => if a then q x else 1/2)
    observationLaw PX z1 ≪ observationLaw PX z2 ∧
      klDiv (observationLaw PX z1) (observationLaw PX z2) ≠ ⊤ ∧
      (klDiv (observationLaw PX z1) (observationLaw PX z2)).toReal ≤
        (1/(2*c*(1-c)))*(∫ x, (p x-q x)^2 ∂PX) := by
  intro z1 z2
  have hhalf (x : X) : (1/2 : ℝ) ∈ Set.Icc c (1-c) := by
    constructor <;> linarith
  obtain ⟨hac, hfin, _⟩ := sampling_observation_kl_global PX c hc
    (fun _ => 1/2) (fun _ => 1/2) p q measurable_const measurable_const hp hq
    hhalf hhalf hpc hqc
  refine ⟨hac, hfin, ?_⟩
  have hunit (f : X → ℝ) (hf : ∀ x, f x ∈ Set.Icc c (1-c)) (x) :
      f x ∈ Set.Icc (0 : ℝ) 1 := ⟨hc.le.trans (hf x).1, by linarith [(hf x).2]⟩
  have hclip (f : X → ℝ) (hf : ∀ x, f x ∈ Set.Icc c (1-c)) (x) :
      clipProbability (f x) = f x := by
    rw [clipProbability, max_eq_left (hunit f hf x).1, min_eq_left (hunit f hf x).2]
  have hlaw (f : X → ℝ) (hf : Measurable f) (hfc : ∀ x, f x ∈ Set.Icc c (1-c)) :
      observationLaw PX (fun _ => 1/2, fun a x => if a then f x else 1/2) =
        (selectedLaw PX (fun _ => 1/2) (fun _ => 1/2) f).map
          (fun w => (w.1, w.2.1, if w.2.2 then (1 : ℝ) else 0)) := by
    rw [observationLaw_selected PX _ ⟨measurable_const, fun a => by
      cases a <;> first | exact measurable_const | exact hf⟩]
    simp only [if_true, Bool.false_eq_true, if_false, hclip _ hfc]
    norm_num [clipProbability]
  letI := selectedLaw_probability PX (fun _ => 1/2) (fun _ => 1/2) p
    measurable_const measurable_const hp (hunit _ hhalf) (hunit _ hhalf) (hunit _ hpc)
  letI := selectedLaw_probability PX (fun _ => 1/2) (fun _ => 1/2) q
    measurable_const measurable_const hq (hunit _ hhalf) (hunit _ hhalf) (hunit _ hqc)
  have hselFin := klDiv_ne_top
    (selectedLaw_ac PX _ _ p _ q measurable_const measurable_const hp measurable_const hq
      hc hhalf hhalf hqc)
    (selectedLaw_llr_integrable PX _ _ p _ q measurable_const measurable_const hp
      measurable_const hq hc hhalf hhalf hpc hhalf hqc)
  have hmap := klDiv_map_le (selectedLaw PX (fun _ => 1/2) (fun _ => 1/2) p)
    (selectedLaw PX (fun _ => 1/2) (fun _ => 1/2) q) (selectedObservation_measurable (X := X))
  rw [hlaw p hp hpc, hlaw q hq hqc]
  apply (ENNReal.toReal_mono hselFin hmap).trans
  rw [selectedLaw_klDiv_toReal_eq_integral PX _ _ p _ q measurable_const measurable_const hp
    measurable_const hq hc hhalf hhalf hpc hhalf hqc, ← integral_const_mul]
  apply integral_mono_of_nonneg
  · filter_upwards [] with x
    norm_num [bernoulliKL]
    exact (sampling_bernoulli_kl c _ _ hc (hpc x) (hqc x)).1
  · apply Integrable.of_bound (by fun_prop) |1/(2*c*(1-c))|
    filter_upwards [] with x
    have hh : |p x-q x| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [(hunit p hpc x).1, (hunit p hpc x).2,
        (hunit q hqc x).1, (hunit q hqc x).2]
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, pow_two]
    exact mul_le_of_le_one_right (abs_nonneg _) (by nlinarith [abs_nonneg (p x-q x)])
  · filter_upwards [] with x
    have hb := (sampling_bernoulli_kl c _ _ hc (hpc x) (hqc x)).2
    have hz : bernoulliKL (1/2) (1/2) = 0 := by norm_num [bernoulliKL]
    rw [hz, mul_zero, zero_add]
    calc
      _ ≤ (1/2 : ℝ)*((p x-q x)^2/(c*(1-c))) :=
        mul_le_mul_of_nonneg_left hb (by norm_num)
      _ = _ := by field_simp

/-- If [c is strictly between zero and one half](hyp:hc,hc1), [p and q are measurable](hyp:hp,hq),
and [both treated-arm Bernoulli probabilities lie between c and 1 − c everywhere](hyp:hpc,hqc),
then [the n-observation sample law with treated probability p is absolutely continuous with
respect to that with treated probability q, their KL divergence is finite and is at most
n times the mean squared difference between p and q divided by 2c(1 − c), when both models
have treatment probability one half and control-arm success probability one half](goal). -/
lemma blp_half_sample_kl {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] (c : ℝ) (hc : 0 < c) (hc1 : c < 1/2)
    (p q : X → ℝ) (hp : Measurable p) (hq : Measurable q)
    (hpc : ∀ x, p x ∈ Set.Icc c (1-c)) (hqc : ∀ x, q x ∈ Set.Icc c (1-c)) (n : ℕ) :
    let z1 : Candidate X := (fun _ => 1/2, fun a x => if a then p x else 1/2)
    let z2 : Candidate X := (fun _ => 1/2, fun a x => if a then q x else 1/2)
    sampleLaw (observationLaw PX z1) n ≪ sampleLaw (observationLaw PX z2) n ∧
      klDiv (sampleLaw (observationLaw PX z1) n)
        (sampleLaw (observationLaw PX z2) n) ≠ ⊤ ∧
      (klDiv (sampleLaw (observationLaw PX z1) n)
        (sampleLaw (observationLaw PX z2) n)).toReal ≤
        (n : ℝ)/(2*c*(1-c))*(∫ x, (p x-q x)^2 ∂PX) := by
  intro z1 z2
  letI := observationLaw_probability PX z1 ⟨measurable_const, fun a => by
    cases a <;> first | exact measurable_const | exact hp⟩
  letI := observationLaw_probability PX z2 ⟨measurable_const, fun a => by
    cases a <;> first | exact measurable_const | exact hq⟩
  obtain ⟨hac, hfin, hb⟩ := blp_half_observation_kl PX c hc hc1 p q hp hq hpc hqc
  have ht := Causalean.Mathlib.InformationTheory.productKL_tensorization n _ _
    hac (klDiv_ne_top_iff.mp hfin).2
  refine ⟨Causalean.Mathlib.Probability.ProductAbsolutelyContinuous.pi_iid_absolutelyContinuous
    _ _ hac n, ht.1, ht.2.2.trans ?_⟩
  calc
    _ ≤ (n : ℝ)*((1/(2*c*(1-c)))*(∫ x, (p x-q x)^2 ∂PX)) :=
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n)
    _ = _ := by ring


/-- If [the features are measurable](hyp:heta), [the whitened features have identity
second-moment matrix](hyp:hiso), [c is strictly between zero and one quarter](hyp:hc,hc1),
and [rho is nonnegative](hyp:hrho) and [at most one half minus c](hyp:hcap), then
[the n-observation tanh model at beta is absolutely continuous with respect to that at beta′,
with finite KL divergence at most n rho² times the squared Euclidean distance between beta
and beta′ divided by 2c(1 − c); these models have treatment and control success probabilities
one half and treated success probability one half plus rho times the hyperbolic tangent
of the whitened linear predictor](goal). -/
lemma blp_tanh_sample_kl {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] {k : ℕ}
    (eta : X → Euclid k) (heta : Measurable eta)
    (hiso : assumption_eta_tails_isotropy PX eta)
    (c rho : ℝ) (hc : 0 < c) (hc1 : c < 1/4)
    (hrho : 0 ≤ rho) (hcap : rho ≤ 1/2-c) (beta beta' : Euclid k) (n : ℕ) :
    let z := fun b : Euclid k => (fun _ => (1/2 : ℝ), fun a x => if a then
      1/2+rho*Real.tanh (inner ℝ (whitenedFeature PX eta x) b) else 1/2)
    sampleLaw (observationLaw PX (z beta)) n ≪ sampleLaw (observationLaw PX (z beta')) n ∧
      klDiv (sampleLaw (observationLaw PX (z beta)) n)
        (sampleLaw (observationLaw PX (z beta')) n) ≠ ⊤ ∧
      klDiv (sampleLaw (observationLaw PX (z beta)) n)
        (sampleLaw (observationLaw PX (z beta')) n) ≤
        ENNReal.ofReal ((n : ℝ)*rho^2/(2*c*(1-c))*‖beta-beta'‖^2) := by
  intro z
  have hm (b : Euclid k) : Measurable (fun x =>
      1/2+rho*Real.tanh (inner ℝ (whitenedFeature PX eta x) b)) := by
    have ht := Toolkit.Foundations.Analysis.SpecialFunctions.lipschitzWith_tanh.continuous.measurable
    unfold whitenedFeature
    fun_prop
  have hb (b : Euclid k) (x : X) :
      1/2+rho*Real.tanh (inner ℝ (whitenedFeature PX eta x) b) ∈ Set.Icc c (1-c) :=
    blp_tanh_regression_margins c rho hc1 hrho hcap _
  obtain ⟨hac, hfin, hKL⟩ := blp_half_sample_kl PX c hc (by linarith)
    _ _ (hm beta) (hm beta') (hb beta) (hb beta') n
  refine ⟨hac, hfin, ?_⟩
  have hd := blp_tanh_signal_difference_sq_integral PX eta heta hiso rho beta beta'
  have hdiff : (fun x => (1/2+rho*Real.tanh (inner ℝ (whitenedFeature PX eta x) beta) -
      (1/2+rho*Real.tanh (inner ℝ (whitenedFeature PX eta x) beta')))^2) =
      (fun x => (rho*Real.tanh (inner ℝ (whitenedFeature PX eta x) beta) -
        rho*Real.tanh (inner ℝ (whitenedFeature PX eta x) beta'))^2) := by
    funext x; congr 1; ring
  rw [hdiff] at hKL
  have hbnd : (klDiv (sampleLaw (observationLaw PX (z beta)) n)
      (sampleLaw (observationLaw PX (z beta')) n)).toReal ≤
      (n : ℝ)*rho^2/(2*c*(1-c))*‖beta-beta'‖^2 := by
    calc
      _ ≤ (n : ℝ)/(2*c*(1-c))*(rho^2*‖beta-beta'‖^2) :=
        hKL.trans (mul_le_mul_of_nonneg_left hd (by
          have hcpos : 0 < 1-c := by linarith
          positivity))
      _ = _ := by ring
  exact (ENNReal.ofReal_toReal hfin).symm.trans_le (ENNReal.ofReal_le_ofReal hbnd)

/-- If [the features are measurable](hyp:heta), [the whitened features have identity
second-moment matrix](hyp:hiso), [c is strictly between zero and one quarter](hyp:hc,hc1),
[rho is nonnegative](hyp:hrho) and [at most one half minus c](hyp:hcap),
[the vertex amplitude a is nonnegative](hyp:ha), and [the two Boolean vertices differ in
exactly one coordinate](hyp:hham), then [the KL divergence between their n-observation tanh
sample laws is at most 2n rho²a² divided by c(1 − c), with coefficient coordinates ±a,
treatment and control success probabilities one half, and treated success probability
one half plus rho times the hyperbolic tangent of the whitened linear predictor](goal). -/
lemma blp_tanh_neighbor_kl {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] {k : ℕ}
    (eta : X → Euclid k) (heta : Measurable eta)
    (hiso : assumption_eta_tails_isotropy PX eta)
    (c rho a : ℝ) (hc : 0 < c) (hc1 : c < 1/4)
    (hrho : 0 ≤ rho) (hcap : rho ≤ 1/2-c) (ha : 0 ≤ a)
    (omega omega' : Fin k → Bool) (hham : hamming omega omega' = 1) (n : ℕ) :
    let z := fun w : Fin k → Bool => (fun _ => (1/2 : ℝ), fun t x => if t then
      1/2+rho*Real.tanh (inner ℝ (whitenedFeature PX eta x) (blp_tanh_vertex a w)) else 1/2)
    klDiv (sampleLaw (observationLaw PX (z omega)) n)
      (sampleLaw (observationLaw PX (z omega')) n) ≤
      ENNReal.ofReal (2*(n : ℝ)*rho^2*a^2/(c*(1-c))) := by
  intro z
  have hKL := (blp_tanh_sample_kl PX eta heta hiso c rho hc hc1 hrho hcap
    (blp_tanh_vertex a omega) (blp_tanh_vertex a omega') n).2.2
  rw [blp_tanh_vertex_distance a ha, hham, Nat.cast_one, Real.sqrt_one, mul_one] at hKL
  convert hKL using 1 <;> congr 1 <;> field_simp <;> ring

/-- If [the features are measurable](hyp:heta), [the whitened features have identity
second-moment matrix](hyp:hiso), [c is strictly between zero and one quarter](hyp:hc,hc1),
[rho is nonnegative](hyp:hrho) and [at most one half minus c](hyp:hcap),
[the vertex amplitude a is nonnegative](hyp:ha), [gamma is less than one half](hyp:hg),
[the two Boolean vertices differ in exactly one coordinate](hyp:hham), and
[n rho²a² divided by c(1 − c) is at most ((1 − 2gamma)/4)²](hyp:hbudget), then
[the total variation distance between their n-observation tanh sample laws is at most
(1 − 2gamma)/4, with coefficient coordinates ±a, treatment and control success probabilities
one half, and treated success probability one half plus rho times the hyperbolic tangent
of the whitened linear predictor](goal). -/
lemma blp_tanh_neighbor_tv {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] {k : ℕ}
    (eta : X → Euclid k) (heta : Measurable eta)
    (hiso : assumption_eta_tails_isotropy PX eta)
    (c rho a gamma : ℝ) (hc : 0 < c) (hc1 : c < 1/4)
    (hrho : 0 ≤ rho) (hcap : rho ≤ 1/2-c) (ha : 0 ≤ a) (hg : gamma < 1/2)
    (omega omega' : Fin k → Bool) (hham : hamming omega omega' = 1) (n : ℕ)
    (hbudget : (n : ℝ)*rho^2*a^2/(c*(1-c)) ≤ ((1-2*gamma)/4)^2) :
    let z := fun w : Fin k → Bool => (fun _ => (1/2 : ℝ), fun t x => if t then
      1/2+rho*Real.tanh (inner ℝ (whitenedFeature PX eta x) (blp_tanh_vertex a w)) else 1/2)
    total_variation (sampleLaw (observationLaw PX (z omega)) n)
      (sampleLaw (observationLaw PX (z omega')) n) ≤ (1-2*gamma)/4 := by
  intro z
  have hKL := blp_tanh_neighbor_kl PX eta heta hiso c rho a hc hc1 hrho hcap ha
    omega omega' hham n
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKL
  have hm (w : Fin k → Bool) : measurablePair (z w) := by
    have ht := Toolkit.Foundations.Analysis.SpecialFunctions.lipschitzWith_tanh.continuous.measurable
    constructor
    · exact measurable_const
    · intro t
      cases t <;> simp only [z, Bool.false_eq_true, if_false, if_true, whitenedFeature] <;> fun_prop
  letI := observationLaw_probability PX (z omega) (hm omega)
  letI := observationLaw_probability PX (z omega') (hm omega')
  letI : IsProbabilityMeasure (sampleLaw (observationLaw PX (z omega)) n) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => observationLaw PX (z omega))))
  letI : IsProbabilityMeasure (sampleLaw (observationLaw PX (z omega')) n) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => observationLaw PX (z omega'))))
  have hPinsker := Causalean.Stat.pinskerBound_of_ac_of_ne_top
    (sampleLaw (observationLaw PX (z omega)) n) (sampleLaw (observationLaw PX (z omega')) n)
    (klDiv_ne_top_iff.mp hfin).1 hfin
  apply hPinsker.trans
  apply (Real.sqrt_le_iff).2
  refine ⟨by linarith, ?_⟩
  have hc' : 0 < 1-c := by linarith
  have hreal := ENNReal.toReal_le_of_le_ofReal
    (by positivity : 0 ≤ 2*(n : ℝ)*rho^2*a^2/(c*(1-c))) hKL
  have heq : 2*(n : ℝ)*rho^2*a^2/(c*(1-c)) =
      2*((n : ℝ)*rho^2*a^2/(c*(1-c))) := by ring
  rw [heq] at hreal
  linarith

end
end Papers.CateLrNov22.Prior
