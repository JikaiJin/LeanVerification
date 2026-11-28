module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Prior.Helpers.ConfidenceDivergence
public import Papers.CateLrNov22.Helpers.BinaryModel
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
/-! Bernoulli information bound without a uniform interior margin. -/
public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

open MeasureTheory InformationTheory
open scoped ENNReal BigOperators
namespace Papers.CateLrNov22

-- @node: positiveDensityKl
/-- If [f is measurable](hyp:hf), [g is measurable](hyp:hg), [f is nonnegative everywhere](hyp:hfp), and [g is strictly positive everywhere](hyp:hgp), then, for the finite measures having these densities relative to a sigma-finite measure, [their Kullback–Leibler divergence is the integral of g times the nonnegative part of the KL generator evaluated at f divided by g](goal). -/
lemma positiveDensityKl {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SigmaFinite ν] (f g : X → ℝ)
    (hf : Measurable f) (hg : Measurable g) (hfp : ∀ x, 0 ≤ f x) (hgp : ∀ x, 0 < g x)
    [IsFiniteMeasure (ν.withDensity (fun x => ENNReal.ofReal (f x)))]
    [IsFiniteMeasure (ν.withDensity (fun x => ENNReal.ofReal (g x)))] :
    klDiv (ν.withDensity (fun x => ENNReal.ofReal (f x)))
      (ν.withDensity (fun x => ENNReal.ofReal (g x))) =
      ∫⁻ x, ENNReal.ofReal (g x) * ENNReal.ofReal (klFun (f x / g x)) ∂ν := by
  let F := fun x => ENNReal.ofReal (f x)
  let G := fun x => ENNReal.ofReal (g x)
  have hG : Measurable G := by fun_prop
  have hF : Measurable F := by fun_prop
  have hG0 : ∀ᵐ x ∂ν, G x ≠ 0 := Filter.Eventually.of_forall fun x =>
    (ENNReal.ofReal_pos.mpr (hgp x)).ne'
  have hac : ν.withDensity F ≪ ν.withDensity G :=
    (withDensity_absolutelyContinuous ν F).trans
      (withDensity_absolutelyContinuous' hG.aemeasurable hG0)
  have hr := Measure.rnDeriv_withDensity_right (ν.withDensity F) ν
    hG.aemeasurable hG0 (Filter.Eventually.of_forall fun x => ENNReal.ofReal_ne_top)
  have hl := Measure.rnDeriv_withDensity ν hF
  rw [klDiv_eq_lintegral_klFun_of_ac hac,
    lintegral_withDensity_eq_lintegral_mul _ hG]
  swap
  · fun_prop
  apply lintegral_congr_ae
  filter_upwards [hr, hl] with x hx hy
  simp only [Pi.mul_apply]
  rw [hx, hy]
  congr 2
  dsimp [F, G]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (hgp x).le]
  rw [ENNReal.toReal_ofReal (hfp x), div_eq_mul_inv, mul_comm]

-- @node: positiveCellKlBound
/-- If [p is strictly positive](hyp:hp) and [q is strictly positive](hyp:hq), then [q times the KL generator at p divided by q is at most the squared difference between p and q divided by q](goal). -/
lemma positiveCellKlBound (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    q * klFun (p/q) ≤ (p-q)^2/q := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos hp hq)
  calc
    _ ≤ q * ((p/q) * (p/q-1) + 1-p/q) := by
      unfold klFun
      gcongr
    _ = _ := by field_simp; ring

open Prior

-- @node: binaryMass_pos
/-- If [the propensity lies strictly between zero and one at every covariate value](hyp:hm) and [both outcome regressions lie strictly between zero and one everywhere](hyp:hg), then [every conditional treatment–outcome cell has strictly positive probability](goal). -/
lemma binaryMass_pos {X : Type*} (z : Candidate X)
    (hm : ∀ x, 0 < z.1 x ∧ z.1 x < 1)
    (hg : ∀ a x, 0 < z.2 a x ∧ z.2 a x < 1) (x : X) (a y : Bool) :
    0 < binaryMass z x a y := by
  have hclip (t : ℝ) (h : 0 < t ∧ t < 1) : clipProbability t = t := by
    simp only [clipProbability, max_eq_left h.1.le, min_eq_left h.2.le]
  unfold binaryMass
  rw [hclip _ (hm x), hclip _ (hg a x)]
  have hbit (t : ℝ) (h : 0 < t ∧ t < 1) (b : Bool) : 0 < bitMass t b := by
    cases b <;> simp only [bitMass, Bool.false_eq_true, if_false, if_true]
    · linarith [h.2]
    · exact h.1
  exact mul_pos (hbit _ (hm x) a) (hbit _ (hg a x) y)

-- @node: binaryCellKlSumBound
/-- Suppose [the common propensity and both regression pairs are measurable and strictly between zero and one, with equal control regressions almost everywhere](hyp:hpairs), and [the control regressions agree at the covariate value under consideration](hyp:hcontrolAt). Then [the sum of the four conditional cell KL contributions is at most the propensity times the squared treated-regression difference divided by the second treated regression times one minus itself](goal). -/
lemma binaryCellKlSumBound {d : ℕ} (m : Cube d → ℝ) (g g' : Bool → Cube d → ℝ)
    (hpairs : Assumptions.bernoulliKlPairs m g g') (x : Cube d)
    (hcontrolAt : g false x = g' false x) :
    (∑ a : Bool, ∑ y : Bool, ENNReal.ofReal (binaryMass (m,g') x a y) *
      ENNReal.ofReal (klFun (binaryMass (m,g) x a y / binaryMass (m,g') x a y))) ≤
    ENNReal.ofReal (m x * (g true x-g' true x)^2 / (g' true x*(1-g' true x))) := by
  rcases hpairs with ⟨hm, hg, hg', hmp, hgp, hgp', hcontrol⟩
  have hpos := binaryMass_pos (m,g) hmp hgp x
  have hpos' := binaryMass_pos (m,g') hmp hgp' x
  calc
    _ ≤ ∑ a : Bool, ∑ y : Bool,
        ENNReal.ofReal ((binaryMass (m,g) x a y-binaryMass (m,g') x a y)^2 /
          binaryMass (m,g') x a y) := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro y _
      rw [← ENNReal.ofReal_mul (hpos' a y).le]
      exact ENNReal.ofReal_le_ofReal (positiveCellKlBound _ _ (hpos a y) (hpos' a y))
    _ = _ := by
      simp_rw [← ENNReal.ofReal_sum_of_nonneg
        (fun y _ => div_nonneg (sq_nonneg _) (hpos' _ y).le)]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => Finset.sum_nonneg
        (fun y _ => div_nonneg (sq_nonneg _) (hpos' a y).le))]
      congr 1
      have hclip (t : ℝ) (h : 0 < t ∧ t < 1) : clipProbability t = t := by
        simp only [clipProbability, max_eq_left h.1.le, min_eq_left h.2.le]
      simp only [Fintype.sum_bool, binaryMass, hclip _ (hmp x),
        hclip _ (hgp true x),
        hclip _ (hgp' true x), hclip _ (hgp' false x),
        bitMass, if_true, Bool.false_eq_true, if_false, hcontrolAt,
        sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero]
      have hm0 := (hmp x).1.ne'
      have hq0 := (hgp' true x).1.ne'
      have hq1 : 1-g' true x ≠ 0 := by linarith [(hgp' true x).2]
      field_simp
      ring

-- @node: binaryObservationDensity
/-- If [the propensity and outcome regression pair is measurable](hyp:hz), then [its observation law is obtained by weighting the product of the covariate law and two Boolean counting measures by the conditional binary cell probabilities, then recording the covariate, treatment, and zero-or-one outcome](goal). -/
lemma binaryObservationDensity {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] (z : Candidate X) (hz : measurablePair z) :
    observationLaw PX z =
      ((((Measure.count : Measure Bool).prod (Measure.count : Measure Bool)).prod PX).withDensity
        (fun w => ENNReal.ofReal (binaryMass z w.2 w.1.1 w.1.2))).map
          (fun w => (w.2,w.1.1,if w.1.2 then (1 : ℝ) else 0)) := by
  rw [observationLaw_selected PX z hz]
  unfold Causalean.Mathlib.Probability.Kernel.ThreeBernoulli.selectedLaw
  rw [Measure.map_map (selectedObservation_measurable (X := X)) (by fun_prop)]
  congr 2
  funext w
  rcases w with ⟨⟨a,y⟩,x⟩
  cases a <;> rfl

-- @node: binaryObservationKlBound
/-- If [the common propensity and both regression pairs are measurable and strictly between zero and one, and their control regressions agree almost everywhere](hyp:hpairs), then [the one-observation Kullback–Leibler divergence is at most the uniform-cube integral of the propensity times the squared treated-regression difference divided by the second treated regression times one minus itself](goal). -/
lemma binaryObservationKlBound {d : ℕ} (m : Cube d → ℝ) (g g' : Bool → Cube d → ℝ)
    (hpairs : Assumptions.bernoulliKlPairs m g g') :
    klDiv (observationLaw (cubeMeasure d) (m,g)) (observationLaw (cubeMeasure d) (m,g')) ≤
      ∫⁻ x, ENNReal.ofReal (m x * (g true x-g' true x)^2 /
        (g' true x*(1-g' true x))) ∂cubeMeasure d := by
  let ν := ((Measure.count : Measure Bool).prod (Measure.count : Measure Bool)).prod (cubeMeasure d)
  let f := fun w : (Bool × Bool) × Cube d => binaryMass (m,g) w.2 w.1.1 w.1.2
  let q := fun w : (Bool × Bool) × Cube d => binaryMass (m,g') w.2 w.1.1 w.1.2
  let enc := fun w : (Bool × Bool) × Cube d =>
    (w.2,w.1.1,if w.1.2 then (1 : ℝ) else 0)
  have henc : Measurable enc := by
    exact (selectedObservation_measurable (X := Cube d)).comp measurable_swap
  have hz : measurablePair (m,g) := ⟨hpairs.1,hpairs.2.1⟩
  have hz' : measurablePair (m,g') := ⟨hpairs.1,hpairs.2.2.1⟩
  have hf : Measurable f := by
    apply measurable_from_prod_countable_right
    intro w
    exact binaryMass_measurable (m,g) hz w.1 w.2
  have hq : Measurable q := by
    apply measurable_from_prod_countable_right
    intro w
    exact binaryMass_measurable (m,g') hz' w.1 w.2
  have hobs := binaryObservationDensity (cubeMeasure d) (m,g) hz
  have hobs' := binaryObservationDensity (cubeMeasure d) (m,g') hz'
  change observationLaw (cubeMeasure d) (m,g) =
    (ν.withDensity (fun w => ENNReal.ofReal (f w))).map enc at hobs
  change observationLaw (cubeMeasure d) (m,g') =
    (ν.withDensity (fun w => ENNReal.ofReal (q w))).map enc at hobs'
  let := observationLaw_probability (cubeMeasure d) (m,g) hz
  let := observationLaw_probability (cubeMeasure d) (m,g') hz'
  have : IsProbabilityMeasure ((ν.withDensity (fun w => ENNReal.ofReal (f w))).map enc) :=
    hobs ▸ inferInstance
  have : IsProbabilityMeasure ((ν.withDensity (fun w => ENNReal.ofReal (q w))).map enc) :=
    hobs' ▸ inferInstance
  let := Measure.isProbabilityMeasure_of_map (μ := ν.withDensity (fun w => ENNReal.ofReal (f w))) enc
  let := Measure.isProbabilityMeasure_of_map (μ := ν.withDensity (fun w => ENNReal.ofReal (q w))) enc
  have hqp : ∀ w, 0 < q w := fun w =>
    binaryMass_pos (m,g') hpairs.2.2.2.1 hpairs.2.2.2.2.2.1 w.2 w.1.1 w.1.2
  rw [hobs,hobs']
  apply (klDiv_map_le _ _ henc).trans
  rw [positiveDensityKl ν f q hf hq (fun w => binaryMass_nonneg _ _ _ _) hqp]
  rw [lintegral_prod_symm' _ (by fun_prop)]
  apply lintegral_mono_ae
  filter_upwards [hpairs.2.2.2.2.2.2] with x hcontrolAt
  rw [lintegral_prod _ (by fun_prop)]
  simp only [lintegral_count, tsum_fintype]
  exact binaryCellKlSumBound m g g' hpairs x hcontrolAt

-- PRIOR: Papers.CateLrNov22.Prior.sampling_bernoulli_kl (uniform-margin special case);
-- the general case uses Prior observationLaw_selected and library productKL_tensorization.
-- @node: lem:bernoulli-kl
/-- For [a covariate dimension of at least one](hyp:hd) and [a positive sample size](hyp:hn), suppose [the common propensity and both regression pairs are measurable and strictly between zero and one, with equal control regressions almost everywhere](hyp:hpairs). Then [the Kullback–Leibler divergence between their independent-sample laws is at most the sample size times the uniform-cube integral of the propensity times the squared treated-regression difference divided by the second treated regression times one minus itself](goal). -/
lemma Results.bernoulliKl {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (hn : 1 ≤ n)
    (m : Cube d → ℝ) (g g' : Bool → Cube d → ℝ)
    (hpairs : Assumptions.bernoulliKlPairs m g g') :
    InformationTheory.klDiv
      (sampleLaw (Prior.observationLaw (cubeMeasure d) (m,g)) n)
      (sampleLaw (Prior.observationLaw (cubeMeasure d) (m,g')) n) ≤
    (n : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal
      (m x * (g true x - g' true x)^2 / (g' true x * (1-g' true x))) ∂cubeMeasure d := by
  let B := ∫⁻ x, ENNReal.ofReal (m x * (g true x-g' true x)^2 /
    (g' true x*(1-g' true x))) ∂cubeMeasure d
  change klDiv (sampleLaw (observationLaw (cubeMeasure d) (m,g)) n)
    (sampleLaw (observationLaw (cubeMeasure d) (m,g')) n) ≤ (n : ℝ≥0∞) * B
  by_cases hB : B = ⊤
  · rw [hB, ENNReal.mul_top (by exact_mod_cast (by omega : n ≠ 0))]
    exact le_top
  have hb := binaryObservationKlBound m g g' hpairs
  have hfin : klDiv (observationLaw (cubeMeasure d) (m,g))
      (observationLaw (cubeMeasure d) (m,g')) ≠ ⊤ := ne_top_of_le_ne_top hB hb
  have hz : measurablePair (m,g) := ⟨hpairs.1,hpairs.2.1⟩
  have hz' : measurablePair (m,g') := ⟨hpairs.1,hpairs.2.2.1⟩
  let := observationLaw_probability (cubeMeasure d) (m,g) hz
  let := observationLaw_probability (cubeMeasure d) (m,g') hz'
  obtain ⟨hac,hint⟩ := klDiv_ne_top_iff.mp hfin
  have ht := Causalean.Mathlib.InformationTheory.productKL_tensorization n
    (observationLaw (cubeMeasure d) (m,g)) (observationLaw (cubeMeasure d) (m,g')) hac hint
  apply (ENNReal.toReal_le_toReal ht.1 (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hB)).mp
  rw [ENNReal.toReal_mul]
  exact ht.2.2.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hB hb) (by positivity))
end Papers.CateLrNov22


