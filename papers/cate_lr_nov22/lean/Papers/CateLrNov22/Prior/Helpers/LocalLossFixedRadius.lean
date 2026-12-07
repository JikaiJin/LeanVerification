module
public import Papers.CateLrNov22.Prior.Helpers.LocalLossContraction

/-! Fixed-radius four-event concentration for square and multiplier classes. -/

public section

namespace Papers.CateLrNov22.Prior.LocalizedProcessConcentration
open MeasureTheory ProbabilityTheory
open Causalean.Stat.Concentration
open Toolkit.Foundations.Probability.Concentration
open scoped BigOperators ENNReal ProbabilityTheory
noncomputable section
variable {Z ι : Type*} [MeasurableSpace Z]

/-- Under a probability measure P, if [every class member is measurable](hyp:hF),
[M is nonnegative](hyp:hM), [every class member is bounded in absolute value by
M everywhere](hyp:hb), and [the sample size is positive](hyp:hn), then
[the centered empirical averages across the class are bounded above, whether
taken with their original signs or with all signs reversed](goal). -/
theorem centered_supremand_bddAbove (P : Measure Z) [IsProbabilityMeasure P]
    (F : ι → Z → ℝ) (hF : ∀ i, Measurable (F i)) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ i z, |F i z| ≤ M) {n : ℕ} (hn : 0 < n) (upper : Bool) (s : Fin n → Z) :
    BddAbove (Set.range (fun i =>
      if upper then centeredEmpiricalAverage P s (F i)
      else -centeredEmpiricalAverage P s (F i))) := by
  refine ⟨2 * M, ?_⟩
  rintro _ ⟨i, rfl⟩
  have hunit := abs_empiricalProcessSupremum_le P (fun _ : Unit => F i)
    (a := -M) (b := M) (by linarith) (fun _ => hF i)
    (fun _ z => abs_le.mp (hb i z)) hn upper s
  have hvalue : |if upper then centeredEmpiricalAverage P s (F i)
      else -centeredEmpiricalAverage P s (F i)| ≤ 2 * M := by
    simpa [empiricalProcessSupremum, two_mul] using hunit
  exact (le_abs_self _).trans hvalue

/-- Under a probability measure P, suppose [every class member is measurable](hyp:hF),
[M is nonnegative](hyp:hM), [every class member is bounded in absolute value by
M everywhere](hyp:hb), [the sample size is positive](hyp:hn), [the supremum of
the centered empirical averages is at most t](hyp:hupper), and [the supremum
of their negatives is at most t](hyp:hlower). Then [each class member has
absolute population-minus-sample mean deviation at most t](goal). -/
theorem absolute_deviation_of_two_suprema (P : Measure Z) [IsProbabilityMeasure P]
    (F : ι → Z → ℝ) (hF : ∀ i, Measurable (F i)) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ i z, |F i z| ≤ M) {n : ℕ} (hn : 0 < n) (s : Fin n → Z) (t : ℝ)
    (hupper : empiricalProcessSupremum P F n true s ≤ t)
    (hlower : empiricalProcessSupremum P F n false s ≤ t) (i : ι) :
    |(∫ z, F i z ∂P) - (n : ℝ)⁻¹ * ∑ k : Fin n, F i (s k)| ≤ t := by
  have hu := le_ciSup (centered_supremand_bddAbove P F hF M hM hb hn true s) i
  have hl := le_ciSup (centered_supremand_bddAbove P F hF M hM hb hn false s) i
  change centeredEmpiricalAverage P s (F i) ≤ empiricalProcessSupremum P F n true s at hu
  change -centeredEmpiricalAverage P s (F i) ≤ empiricalProcessSupremum P F n false s at hl
  have hval : |centeredEmpiricalAverage P s (F i)| ≤ t := by
    rw [abs_le]
    constructor
    · linarith
    · exact hu.trans hupper
  simpa only [centeredEmpiricalAverage, abs_sub_comm] using hval

/-- Under a probability measure P, suppose [every base function is measurable](hyp:hF),
[the multiplier is measurable](hyp:hξ), [the base member indexed by i0 is
identically zero](hyp:hzero), [H is at least one](hyp:hH), [all base functions
are bounded in absolute value by H everywhere](hyp:hFb), [the multiplier has
the same bound](hyp:hξb), [r is positive](hyp:hr), [every base function has
extended-valued L2 norm at most r](hyp:hrad), [n is positive](hyp:hn),
[δ is positive](hyp:hδ), and [δ is less than one](hyp:hδ1). If [the base class
has measurable canonical suprema in the negative direction](hyp:hBase),
[the selected square or multiplier class has measurable canonical suprema in
the selected direction](hyp:hcanonical), [the expected absolute Rademacher
average of the base class is at most r²/(384H)](hyp:hRad), and
[1152H² log(8/δ)/n is at most r²](hyp:hRadius), then [with probability at least
1 − δ/8 under n independent draws from P, the selected one-sided supremum of
the transformed empirical process is at most r²/8](goal).

Measurable canonical suprema means that the empirical suprema using the full
sample or omitting any one observation, every signed Rademacher supremum,
and the two-sample ghost supremum are measurable. -/
theorem transformed_one_sided_tail (P : Measure Z) [IsProbabilityMeasure P]
    (F : ι → Z → ℝ) (ξ : Z → ℝ) (hF : ∀ i, Measurable (F i)) (hξ : Measurable ξ)
    (i0 : ι) (hzero : ∀ z, F i0 z = 0) (H : ℝ) (hH : 1 ≤ H)
    (hFb : ∀ i z, |F i z| ≤ H) (hξb : ∀ z, |ξ z| ≤ H)
    (r : ℝ) (hr : 0 < r) (hrad : ∀ i, eLpNorm (F i) 2 P ≤ ENNReal.ofReal r)
    {n : ℕ} (hn : 0 < n) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hBase : CanonicalSupremaMeasurable P F n false)
    (square upper : Bool)
    (hcanonical : CanonicalSupremaMeasurable P (transformedClass F ξ square) n upper)
    (hRad : (∫ s, empiricalRademacherComplexity n F s ∂Measure.pi (fun _ : Fin n => P)) ≤
      (1 / (384 * H)) * r ^ 2)
    (hRadius : 1152 * H ^ 2 * Real.log (8 / δ) / (n : ℝ) ≤ r ^ 2) :
    1 - δ / 8 ≤ (Measure.pi (fun _ : Fin n => P)).real
      {s | empiricalProcessSupremum P (transformedClass F ξ square) n upper s ≤ r ^ 2 / 8} := by
  let Q := Measure.pi (fun _ : Fin n => P)
  let T := transformedClass F ξ square
  let x := Real.log (8 / δ)
  let R := ∫ s, empiricalRademacherComplexity n F s ∂Q
  let Rs := ∫ s, empiricalRademacherComplexity_without_abs n T s ∂Q
  have hH0 : 0 ≤ H := le_trans zero_le_one hH
  have hHpos : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hx : 0 < x := Real.log_pos ((lt_div_iff₀ hδ).2 (by linarith))
  have hTb : ∀ i z, |T i z| ≤ H ^ 2 := transformedClass_bound F ξ H hH0 hFb hξb square
  have hTm : ∀ i, Measurable (T i) := measurable_transformedClass F ξ hF hξ square
  have hTzero : ∀ z, T i0 z = 0 := transformedClass_zero F ξ i0 hzero square
  have hvar : ∀ i, variance (T i) P ≤ H ^ 2 * r ^ 2 :=
    transformedClass_variance_le P F ξ hF hξ H hH0 hFb hξb r hr.le hrad square
  have hRs0 : 0 ≤ Rs := integral_nonneg
    (fun s => signedRad_nonneg T i0 hTzero (H ^ 2) (sq_nonneg H) hTb n s)
  have hcompare : Rs ≤ 4 * H * R :=
    expected_transformed_signedRad_le P F ξ i0 hzero H hH0 hFb hξb hn
      hBase.2.1 square hcanonical.2.1
  let θ : {α : ℝ // 0 < α} → ℝ := fun α =>
    2 * (1 + α.val) * Rs + Real.sqrt (2 * (H ^ 2 * r ^ 2) * x / n) +
      (H ^ 2 - (-H ^ 2)) * (1 / 3 + 1 / α.val) * x / n
  have hθbdd : BddBelow (Set.range θ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨α, rfl⟩
    have hα : 0 < α.val := α.property
    have hwidth : 0 ≤ H ^ 2 - (-H ^ 2) := by nlinarith [sq_nonneg H]
    dsimp [θ]
    exact add_nonneg
      (add_nonneg (mul_nonneg (by positivity) hRs0) (Real.sqrt_nonneg _))
      (div_nonneg (mul_nonneg (mul_nonneg hwidth (by positivity)) hx.le) hnR.le)
  have hRadNorm : 384 * H * R ≤ r ^ 2 := by
    have hden : 0 < 384 * H := by positivity
    have hRdiv : R ≤ r ^ 2 / (384 * H) := by
      simpa only [R, Q, one_div, div_eq_mul_inv, one_mul, mul_comm] using hRad
    have h := (le_div_iff₀ hden).mp hRdiv
    nlinarith
  have hScale : 1152 * H ^ 2 * (x / n) ≤ r ^ 2 := by
    simpa only [x, div_eq_mul_inv, mul_assoc] using hRadius
  have harith := radius_arithmetic H (r ^ 2) (x / n) R (sq_nonneg r)
    (div_nonneg hx.le hnR.le) hRadNorm hScale
  have harg : 2 * (H ^ 2 * r ^ 2) * x / n = 2 * H ^ 2 * (r ^ 2) * (x / n) := by ring
  have hθone : θ ⟨1, by norm_num⟩ ≤ r ^ 2 / 8 := by
    calc
      _ = 4 * Rs + Real.sqrt (2 * H ^ 2 * (r ^ 2) * (x / n)) +
          (8 / 3 : ℝ) * H ^ 2 * (x / n) := by
        dsimp [θ]
        rw [harg]
        norm_num
        ring
      _ ≤ 16 * H * R + Real.sqrt (2 * H ^ 2 * (r ^ 2) * (x / n)) +
          (8 / 3 : ℝ) * H ^ 2 * (x / n) := by nlinarith
      _ ≤ r ^ 2 / 8 := harith
  have hinf : (⨅ α : {α : ℝ // 0 < α}, θ α) ≤ r ^ 2 / 8 :=
    (ciInf_le hθbdd ⟨1, by norm_num⟩).trans hθone
  have htail : 1 - Real.exp (-x) ≤ Q.real
      {s | empiricalProcessSupremum P T n upper s ≤ ⨅ α : {α : ℝ // 0 < α}, θ α} :=
    sup_deviation_le_rademacher_variance_tail P T hn
      (a := -H ^ 2) (b := H ^ 2) (r := H ^ 2 * r ^ 2)
      (by nlinarith [sq_nonneg H]) hTm (fun i z => abs_le.mp (hTb i z))
      (by positivity) hvar upper hcanonical hx
  have hprob : 1 - Real.exp (-x) ≤ Q.real
      {s | empiricalProcessSupremum P T n upper s ≤ r ^ 2 / 8} :=
    htail.trans (measureReal_mono (fun _ hs => hs.trans hinf) (measure_ne_top _ _))
  have hexp : Real.exp (-x) = δ / 8 := by
    dsimp [x]
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    simp only [inv_div]
  rw [hexp] at hprob
  exact hprob

/-- Under a probability measure P, assume [every base function is measurable](hyp:hF),
[the multiplier is measurable](hyp:hξ), [the base member indexed by i0 is
identically zero](hyp:hzero), [H is at least one](hyp:hH), [every base function
is bounded in absolute value by H everywhere](hyp:hFb), [the multiplier is
also bounded in absolute value by H everywhere](hyp:hξb), [r is positive](hyp:hr),
[every base function has extended-valued L2 norm at most r](hyp:hrad),
[the sample size n is positive](hyp:hn), [δ is positive](hyp:hδ), and
[δ is less than one](hyp:hδ1). If [the base class has measurable canonical
suprema in the negative direction](hyp:hBase), [both transformed classes have
measurable canonical suprema in both directions](hyp:hcanonical),
[the expected absolute Rademacher average of the base class is at most
r²/(384H)](hyp:hRad), and [1152H² log(8/δ)/n is at most r²](hyp:hRadius), then
[there exists a measurable event of probability at least 1 − δ under n
independent draws from P on which every base member has both its squared
value's and its multiplier product's absolute population-minus-sample mean
deviations bounded by r²/8](goal).

Measurable canonical suprema requires measurability of the empirical suprema
for the full sample and each sample with one observation omitted, every
signed Rademacher supremum, and the two-sample ghost supremum. -/
theorem localized_process_good_event (P : Measure Z) [IsProbabilityMeasure P]
    (F : ι → Z → ℝ) (ξ : Z → ℝ) (hF : ∀ i, Measurable (F i)) (hξ : Measurable ξ)
    (i0 : ι) (hzero : ∀ z, F i0 z = 0) (H : ℝ) (hH : 1 ≤ H)
    (hFb : ∀ i z, |F i z| ≤ H) (hξb : ∀ z, |ξ z| ≤ H)
    (r : ℝ) (hr : 0 < r) (hrad : ∀ i, eLpNorm (F i) 2 P ≤ ENNReal.ofReal r)
    {n : ℕ} (hn : 0 < n) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hBase : CanonicalSupremaMeasurable P F n false)
    (hcanonical : ∀ square upper : Bool,
      CanonicalSupremaMeasurable P (transformedClass F ξ square) n upper)
    (hRad : (∫ s, empiricalRademacherComplexity n F s ∂Measure.pi (fun _ : Fin n => P)) ≤
      (1 / (384 * H)) * r ^ 2)
    (hRadius : 1152 * H ^ 2 * Real.log (8 / δ) / (n : ℝ) ≤ r ^ 2) :
    ∃ E : Set (Fin n → Z), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi (fun _ : Fin n => P)).real E ∧
      ∀ s ∈ E, ∀ i : ι,
        |(∫ z, (F i z) ^ 2 ∂P) - (n : ℝ)⁻¹ * ∑ k : Fin n, (F i (s k)) ^ 2| ≤ r ^ 2 / 8 ∧
        |(∫ z, ξ z * F i z ∂P) - (n : ℝ)⁻¹ * ∑ k : Fin n, ξ (s k) * F i (s k)| ≤ r ^ 2 / 8 := by
  classical
  let Q := Measure.pi (fun _ : Fin n => P)
  let good : Bool × Bool → Set (Fin n → Z) := fun b =>
    {s | empiricalProcessSupremum P (transformedClass F ξ b.1) n b.2 s ≤ r ^ 2 / 8}
  have hgoodMeas (b : Bool × Bool) : MeasurableSet (good b) :=
    measurableSet_le ((hcanonical b.1 b.2).empirical hn) measurable_const
  have hgoodProb (b : Bool × Bool) : 1 - δ / 8 ≤ Q.real (good b) :=
    transformed_one_sided_tail P F ξ hF hξ i0 hzero H hH hFb hξb r hr hrad hn δ hδ hδ1
      hBase b.1 b.2 (hcanonical b.1 b.2) hRad hRadius
  let E : Set (Fin n → Z) := ⋂ b : Bool × Bool, good b
  have hE : MeasurableSet E := MeasurableSet.iInter hgoodMeas
  have hbad (b : Bool × Bool) : Q.real (good b)ᶜ ≤ δ / 8 := by
    rw [measureReal_compl (hgoodMeas b), probReal_univ]
    have h := hgoodProb b
    linarith
  have hbadUnion : Q.real Eᶜ ≤ δ / 2 := by
    rw [show Eᶜ = ⋃ b : Bool × Bool, (good b)ᶜ by simp only [E, Set.compl_iInter]]
    calc
      _ ≤ ∑ b : Bool × Bool, Q.real (good b)ᶜ := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _b : Bool × Bool, δ / 8 := Finset.sum_le_sum (fun b _ => hbad b)
      _ = δ / 2 := by
        have hcard : Fintype.card (Bool × Bool) = 4 := by decide
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
        ring
  have hmass : 1 - δ ≤ Q.real E := by
    have hsum := measureReal_add_measureReal_compl (μ := Q) hE
    rw [probReal_univ] at hsum
    linarith
  refine ⟨E, hE, hmass, ?_⟩
  intro s hs i
  have hsup (square upper : Bool) :
      empiricalProcessSupremum P (transformedClass F ξ square) n upper s ≤ r ^ 2 / 8 :=
    (Set.mem_iInter.mp hs) (square, upper)
  have hH0 : 0 ≤ H := le_trans zero_le_one hH
  have hdev (square : Bool) := absolute_deviation_of_two_suprema P (transformedClass F ξ square)
    (measurable_transformedClass F ξ hF hξ square) (H ^ 2) (sq_nonneg H)
    (transformedClass_bound F ξ H hH0 hFb hξb square) hn s (r ^ 2 / 8)
    (hsup square true) (hsup square false) i
  constructor
  · simpa [transformedClass] using hdev true
  · simpa [transformedClass] using hdev false

end

end Papers.CateLrNov22.Prior.LocalizedProcessConcentration
