module
public import Papers.CateLrNov22.Prior.Helpers.SamplingSubmodel

/-! Exact Bernoulli information bound for the treated-arm sampling experiment. -/

public section

set_option linter.style.whitespace false

namespace Papers.CateLrNov22.Prior
open MeasureTheory InformationTheory
open scoped ENNReal
open Causalean.Mathlib.Probability.Kernel.ThreeBernoulli
open Causalean.Mathlib.Probability.Kernel.ThreeBernoulli.SelectedLawKL

/-- If [the margin is positive](hyp:hc) and [both Bernoulli success probabilities lie
between the margin and one minus the margin](hyp:hp,hq), then [their KL divergence is
nonnegative and at most their squared difference divided by the margin times one minus
the margin](goal). -/
lemma sampling_bernoulli_kl (c p q : ℝ) (hc : 0 < c)
    (hp : p ∈ Set.Icc c (1-c)) (hq : q ∈ Set.Icc c (1-c)) :
    0 ≤ bernoulliKL p q ∧ bernoulliKL p q ≤ (p-q)^2/(c*(1-c)) := by
  have hp0 : 0 < p := hc.trans_le hp.1
  have hp1 : 0 < 1-p := by linarith [hp.2]
  have hq0 : 0 < q := hc.trans_le hq.1
  have hq1 : 0 < 1-q := by linarith [hq.2]
  have hc1 : 0 < 1-c := by linarith [hp.1, hp.2]
  constructor
  · unfold bernoulliKL
    rw [← Causalean.Mathlib.Probability.bernoulliLaw_klDiv_toReal hp0.le
      (by linarith) hq0 (by linarith)]
    exact ENNReal.toReal_nonneg
  · have hlog1 := Real.log_le_sub_one_of_pos (div_pos hp0 hq0)
    have hlog2 := Real.log_le_sub_one_of_pos (div_pos hp1 hq1)
    have hden : c*(1-c) ≤ q*(1-q) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hq.1) (sub_nonneg.mpr hq.2)]
    unfold bernoulliKL
    calc
      _ ≤ p*(p/q-1)+(1-p)*((1-p)/(1-q)-1) :=
        add_le_add (mul_le_mul_of_nonneg_left hlog1 hp0.le)
          (mul_le_mul_of_nonneg_left hlog2 hp1.le)
      _ = (p-q)^2/(q*(1-q)) := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hc hc1) hden

/-- Suppose [the margin is positive](hyp:hc), [the propensity score is measurable](hyp:he),
[the common control response and the two treated responses are measurable](hyp:h0,h1,h2),
[the propensity score lies everywhere between the margin and one minus the margin](hyp:hec),
and [all three response probabilities satisfy these same bounds everywhere](hyp:h0c,h1c,h2c).
Then [the first observation law is absolutely continuous with respect to the second,
with finite KL divergence bounded by the integrated squared difference of the treated
responses divided by the margin times one minus the margin](goal). -/
lemma sampling_observation_kl_global {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] (c : ℝ) (hc : 0 < c)
    (e q0 q1 q2 : X → ℝ) (he : Measurable e) (h0 : Measurable q0)
    (h1 : Measurable q1) (h2 : Measurable q2)
    (hec : ∀ x, e x ∈ Set.Icc c (1-c)) (h0c : ∀ x, q0 x ∈ Set.Icc c (1-c))
    (h1c : ∀ x, q1 x ∈ Set.Icc c (1-c)) (h2c : ∀ x, q2 x ∈ Set.Icc c (1-c)) :
    let z1 : Candidate X := (e, fun a x => if a then q1 x else q0 x)
    let z2 : Candidate X := (e, fun a x => if a then q2 x else q0 x)
    observationLaw PX z1 ≪ observationLaw PX z2 ∧
      klDiv (observationLaw PX z1) (observationLaw PX z2) ≠ ⊤ ∧
      (klDiv (observationLaw PX z1) (observationLaw PX z2)).toReal ≤
        (1/(c*(1-c)))*(∫ x, (q1 x-q2 x)^2 ∂PX) := by
  intro z1 z2
  have hunit (q : X → ℝ) (hq : ∀ x, q x ∈ Set.Icc c (1-c)) (x) :
      q x ∈ Set.Icc (0 : ℝ) 1 := ⟨hc.le.trans (hq x).1, by linarith [(hq x).2]⟩
  have hz1 : measurablePair z1 := ⟨he, fun a => by cases a <;> assumption⟩
  have hz2 : measurablePair z2 := ⟨he, fun a => by cases a <;> assumption⟩
  have hclip (q : X → ℝ) (hq : ∀ x, q x ∈ Set.Icc c (1-c)) (x) :
      clipProbability (q x) = q x := by
    rw [clipProbability, max_eq_left (hunit q hq x).1, min_eq_left (hunit q hq x).2]
  have hobs1 : observationLaw PX z1 = (selectedLaw PX e q0 q1).map
      (fun w => (w.1, w.2.1, if w.2.2 then (1 : ℝ) else 0)) := by
    rw [observationLaw_selected PX z1 hz1]
    simp only [z1, if_true, Bool.false_eq_true, if_false, hclip e hec,
      hclip q0 h0c, hclip q1 h1c]
  have hobs2 : observationLaw PX z2 = (selectedLaw PX e q0 q2).map
      (fun w => (w.1, w.2.1, if w.2.2 then (1 : ℝ) else 0)) := by
    rw [observationLaw_selected PX z2 hz2]
    simp only [z2, if_true, Bool.false_eq_true, if_false, hclip e hec,
      hclip q0 h0c, hclip q2 h2c]
  letI := selectedLaw_probability PX e q0 q1 he h0 h1
    (hunit e hec) (hunit q0 h0c) (hunit q1 h1c)
  letI := selectedLaw_probability PX e q0 q2 he h0 h2
    (hunit e hec) (hunit q0 h0c) (hunit q2 h2c)
  have hac := selectedLaw_ac PX e q0 q1 q0 q2 he h0 h1 h0 h2 hc hec h0c h2c
  have hint := selectedLaw_llr_integrable PX e q0 q1 q0 q2 he h0 h1 h0 h2
    hc hec h0c h1c h0c h2c
  have hfin := klDiv_ne_top hac hint
  have hb : (klDiv (selectedLaw PX e q0 q1) (selectedLaw PX e q0 q2)).toReal ≤
      (1/(c*(1-c)))*(∫ x, (q1 x-q2 x)^2 ∂PX) := by
    rw [selectedLaw_klDiv_toReal_eq_integral PX e q0 q1 q0 q2 he h0 h1 h0 h2
      hc hec h0c h1c h0c h2c, ← integral_const_mul]
    apply integral_mono_of_nonneg
    · filter_upwards [] with x
      exact add_nonneg
        (mul_nonneg (by linarith [(hec x).2]) (sampling_bernoulli_kl c _ _ hc (h0c x) (h0c x)).1)
        (mul_nonneg (hunit e hec x).1 (sampling_bernoulli_kl c _ _ hc (h1c x) (h2c x)).1)
    · apply Integrable.of_bound (by fun_prop) (|1/(c*(1-c))|)
      filter_upwards [] with x
      have hh : |q1 x-q2 x| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [(hunit q1 h1c x).1,
          (hunit q1 h1c x).2, (hunit q2 h2c x).1, (hunit q2 h2c x).2]
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, pow_two]
      exact mul_le_of_le_one_right (abs_nonneg _) (by nlinarith [abs_nonneg (q1 x-q2 x)])
    · filter_upwards [] with x
      have hz : bernoulliKL (q0 x) (q0 x) = 0 := by
        have hq0 := hc.trans_le (h0c x).1
        have hq1 : 0 < 1-q0 x := by linarith [(h0c x).2]
        simp [bernoulliKL, div_self hq0.ne', div_self hq1.ne']
      rw [hz, mul_zero, zero_add]
      have hc1 : 0 < 1-c := by linarith [(hec x).1, (hec x).2]
      calc
        _ ≤ e x * ((q1 x-q2 x)^2/(c*(1-c))) :=
          mul_le_mul_of_nonneg_left (sampling_bernoulli_kl c _ _ hc (h1c x) (h2c x)).2
            (hunit e hec x).1
        _ ≤ (q1 x-q2 x)^2/(c*(1-c)) :=
          mul_le_of_le_one_left (by positivity) (hunit e hec x).2
        _ = _ := by ring
  have hmap := klDiv_map_le (selectedLaw PX e q0 q1) (selectedLaw PX e q0 q2)
    (selectedObservation_measurable (X := X))
  rw [hobs1, hobs2]
  exact ⟨hac.map (by fun_prop), ne_top_of_le_ne_top hfin hmap,
    (ENNReal.toReal_mono hfin hmap).trans hb⟩

/-- Suppose [the margin is positive and less than one half](hyp:hc,hc1),
[the propensity score is measurable](hyp:he), [the common control response and the two
treated responses are measurable](hyp:h0,h1,h2), [the propensity score lies almost everywhere
between the margin and one minus the margin](hyp:hec), and [all three response probabilities
satisfy these same bounds almost everywhere](hyp:h0c,h1c,h2c). Then [the first observation law
is absolutely continuous with respect to the second, with finite KL divergence bounded by
the integrated squared difference of the treated responses divided by the margin times
one minus the margin](goal). -/
lemma sampling_observation_kl {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] (c : ℝ) (hc : 0 < c) (hc1 : c < 1/2)
    (e q0 q1 q2 : X → ℝ) (he : Measurable e) (h0 : Measurable q0)
    (h1 : Measurable q1) (h2 : Measurable q2)
    (hec : ∀ᵐ x ∂PX, e x ∈ Set.Icc c (1-c))
    (h0c : ∀ᵐ x ∂PX, q0 x ∈ Set.Icc c (1-c))
    (h1c : ∀ᵐ x ∂PX, q1 x ∈ Set.Icc c (1-c))
    (h2c : ∀ᵐ x ∂PX, q2 x ∈ Set.Icc c (1-c)) :
    let z1 : Candidate X := (e, fun a x => if a then q1 x else q0 x)
    let z2 : Candidate X := (e, fun a x => if a then q2 x else q0 x)
    observationLaw PX z1 ≪ observationLaw PX z2 ∧
      klDiv (observationLaw PX z1) (observationLaw PX z2) ≠ ⊤ ∧
      (klDiv (observationLaw PX z1) (observationLaw PX z2)).toReal ≤
        (1/(c*(1-c)))*(∫ x, (q1 x-q2 x)^2 ∂PX) := by
  intro z1 z2
  let clamp := fun (q : X → ℝ) x => min (max (q x) c) (1-c)
  have hm (q : X → ℝ) (hq : Measurable q) : Measurable (clamp q) := by
    dsimp [clamp]; fun_prop
  have hb (q : X → ℝ) (x) : clamp q x ∈ Set.Icc c (1-c) := by
    exact ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩
  have ha (q : X → ℝ) (hq : ∀ᵐ x ∂PX, q x ∈ Set.Icc c (1-c)) :
      q =ᵐ[PX] clamp q := by
    filter_upwards [hq] with x hx
    dsimp [clamp]
    rw [max_eq_left hx.1, min_eq_left hx.2]
  have hlaw (q : X → ℝ) (hq : Measurable q)
      (hqc : ∀ᵐ x ∂PX, q x ∈ Set.Icc c (1-c)) :
      observationLaw PX (e, fun a x => if a then q x else q0 x) =
      observationLaw PX (clamp e, fun a x => if a then clamp q x else clamp q0 x) := by
    apply observationLaw_congr_ae PX _ _
      ⟨he, fun a => by cases a <;> assumption⟩
      ⟨hm e he, fun a => by cases a <;> exact hm _ (by assumption)⟩ (ha e hec)
    intro a
    cases a
    · exact ha q0 h0c
    · exact ha q hqc
  have hi : (∫ x, (q1 x-q2 x)^2 ∂PX) =
      ∫ x, (clamp q1 x-clamp q2 x)^2 ∂PX := by
    apply integral_congr_ae
    filter_upwards [ha q1 h1c, ha q2 h2c] with x h1 h2
    rw [h1, h2]
  dsimp only [z1, z2]
  rw [hlaw q1 h1 h1c, hlaw q2 h2 h2c, hi]
  exact sampling_observation_kl_global PX c hc (clamp e) (clamp q0) (clamp q1) (clamp q2)
    (hm e he) (hm q0 h0) (hm q1 h1) (hm q2 h2) (hb e) (hb q0) (hb q1) (hb q2)

/-- Suppose [the margin is positive and less than one half](hyp:hc,hc1),
[the propensity score is measurable](hyp:he), [the common control response and the two
treated responses are measurable](hyp:h0,h1,h2), [the propensity score lies almost everywhere
between the margin and one minus the margin](hyp:hec), and [all three response probabilities
satisfy these same bounds almost everywhere](hyp:h0c,h1c,h2c). Then [the first independent
sample law is absolutely continuous with respect to the second, with finite KL divergence
bounded by the sample size times the integrated squared difference of the treated responses
divided by the margin times one minus the margin](goal). -/
lemma sampling_treated_sample_kl {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] (c : ℝ) (hc : 0 < c) (hc1 : c < 1/2)
    (e q0 q1 q2 : X → ℝ) (he : Measurable e) (h0 : Measurable q0)
    (h1 : Measurable q1) (h2 : Measurable q2)
    (hec : ∀ᵐ x ∂PX, e x ∈ Set.Icc c (1-c))
    (h0c : ∀ᵐ x ∂PX, q0 x ∈ Set.Icc c (1-c))
    (h1c : ∀ᵐ x ∂PX, q1 x ∈ Set.Icc c (1-c))
    (h2c : ∀ᵐ x ∂PX, q2 x ∈ Set.Icc c (1-c)) (n : ℕ) :
    let z1 : Candidate X := (e, fun a x => if a then q1 x else q0 x)
    let z2 : Candidate X := (e, fun a x => if a then q2 x else q0 x)
    sampleLaw (observationLaw PX z1) n ≪ sampleLaw (observationLaw PX z2) n ∧
      klDiv (sampleLaw (observationLaw PX z1) n)
        (sampleLaw (observationLaw PX z2) n) ≠ ⊤ ∧
      (klDiv (sampleLaw (observationLaw PX z1) n)
        (sampleLaw (observationLaw PX z2) n)).toReal ≤
        (n : ℝ)/(c*(1-c))*(∫ x, (q1 x-q2 x)^2 ∂PX) := by
  intro z1 z2
  let : IsProbabilityMeasure (observationLaw PX z1) :=
    observationLaw_probability PX z1 ⟨he, fun a => by cases a <;> assumption⟩
  let : IsProbabilityMeasure (observationLaw PX z2) :=
    observationLaw_probability PX z2 ⟨he, fun a => by cases a <;> assumption⟩
  obtain ⟨hac, hfin, hb⟩ := sampling_observation_kl PX c hc hc1 e q0 q1 q2
    he h0 h1 h2 hec h0c h1c h2c
  have ht := Causalean.Mathlib.InformationTheory.productKL_tensorization n _ _
    hac (klDiv_ne_top_iff.mp hfin).2
  refine ⟨Causalean.Mathlib.Probability.ProductAbsolutelyContinuous.pi_iid_absolutelyContinuous
    _ _ hac n, ht.1, ht.2.2.trans ?_⟩
  calc
    _ ≤ (n : ℝ)*((1/(c*(1-c)))*(∫ x, (q1 x-q2 x)^2 ∂PX)) :=
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n)
    _ = _ := by ring

end Papers.CateLrNov22.Prior
