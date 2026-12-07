module

public import Causalean.Stat.Concentration.Rademacher.Rademacher
public import Causalean.Stat.Concentration.VC.Separability
public import Mathlib.Probability.Independence.Integrable
public import Mathlib.Probability.Moments.Variance

/-!
# One-sided empirical and Rademacher suprema

Vocabulary for variance-sensitive empirical-process bounds over a function class indexed by an
arbitrary type: the one-sided supremum of empirical-minus-population (or population-minus-
empirical) means, and the uncentered signed Rademacher supremum for a fixed sign vector.
Independent uniform signs are represented by the existing `Signs` type; their uniform average
is the existing `empiricalRademacherComplexity_without_abs`, not the absolute Rademacher
complexity. No countability or zero-function assumption is imposed.

Real suprema over an empty class take Lean's value zero. The bounds below establish the
boundedness each supremum needs; nothing relies on the default value of an unbounded real
supremum.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Toolkit.Foundations.Probability.Concentration

/-- For [a population law](hyp:P), [a function class](hyp:F), [a sample size](hyp:n),
[a choice of deviation direction](hyp:upper), and [an observed sample](hyp:s), the
[one-sided empirical supremum](goal) is the largest empirical mean minus population mean
when the direction is upper, and the largest population mean minus empirical mean otherwise.

The sample average and population centering reuse `centeredEmpiricalAverage`.
-/
noncomputable def empiricalProcessSupremum {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) (F : ι → 𝒳 → ℝ) (n : ℕ) (upper : Bool) (s : Fin n → 𝒳) : ℝ :=
  ⨆ i, if upper then Causalean.Stat.Concentration.centeredEmpiricalAverage P s (F i)
    else -Causalean.Stat.Concentration.centeredEmpiricalAverage P s (F i)

/-- For [a function class](hyp:F), [a sample size](hyp:n), [an observed sample](hyp:s), and
[a vector of signs](hyp:σ), the [Rademacher supremum](goal) is the largest signed sample
average across the class, without taking absolute values.
-/
noncomputable def rademacherSupremum {𝒳 ι : Type*} (F : ι → 𝒳 → ℝ)
    (n : ℕ) (s : Fin n → 𝒳) (σ : Signs n) : ℝ :=
  ⨆ i, (n : ℝ)⁻¹ * ∑ j : Fin n, (σ j : ℝ) * F i (s j)

/-- If [a measurable function class](hyp:hF) takes values in
[an ordered bounded interval](hyp:hab,hbound) under [a population probability law](hyp:P),
then for [a positive sample size](hyp:hn) [either direction](hyp:upper) of its empirical
supremum on [any sample](hyp:s) [has absolute value at most the interval width](goal).
-/
theorem abs_empiricalProcessSupremum_le {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) [IsProbabilityMeasure P] (F : ι → 𝒳 → ℝ)
    {a b : ℝ} (hab : a ≤ b) (hF : ∀ i, Measurable (F i))
    (hbound : ∀ i z, F i z ∈ Set.Icc a b)
    {n : ℕ} (hn : 0 < n) (upper : Bool) (s : Fin n → 𝒳) :
    |empiricalProcessSupremum P F n upper s| ≤ b - a := by
  classical
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hint (i : ι) : Integrable (F i) P := by
    apply Integrable.of_bound (hF i).aestronglyMeasurable (|a| + |b|)
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_le]
      have hz := hbound i z
      constructor <;> linarith [hz.1, hz.2, neg_abs_le a, le_abs_self b,
        abs_nonneg a, abs_nonneg b]
  have hpop (i : ι) : a ≤ ∫ z, F i z ∂P ∧ (∫ z, F i z ∂P) ≤ b := by
    constructor
    · simpa using integral_mono (integrable_const a) (hint i) (fun z => (hbound i z).1)
    · simpa using integral_mono (hint i) (integrable_const b) (fun z => (hbound i z).2)
  have hsample (i : ι) :
      a ≤ (n : ℝ)⁻¹ * ∑ j, F i (s j) ∧ (n : ℝ)⁻¹ * ∑ j, F i (s j) ≤ b := by
    have hlo := Finset.sum_le_sum (s := Finset.univ) (fun j _ => (hbound i (s j)).1)
    have hhi := Finset.sum_le_sum (s := Finset.univ) (fun j _ => (hbound i (s j)).2)
    have hlo' := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr (Nat.cast_nonneg n : (0 : ℝ) ≤ n))
    have hhi' := mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr (Nat.cast_nonneg n : (0 : ℝ) ≤ n))
    simpa [Finset.sum_const, mul_assoc, hnR] using And.intro hlo' hhi'
  have hval (i : ι) :
      |if upper then Causalean.Stat.Concentration.centeredEmpiricalAverage P s (F i)
        else -Causalean.Stat.Concentration.centeredEmpiricalAverage P s (F i)| ≤ b - a := by
    have hp := hpop i
    have hs := hsample i
    cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte, abs_neg,
      Causalean.Stat.Concentration.centeredEmpiricalAverage]
    all_goals rw [abs_le]; constructor <;> linarith
  cases isEmpty_or_nonempty ι with
  | inl h => simpa [empiricalProcessSupremum, Real.iSup_of_isEmpty] using sub_nonneg.mpr hab
  | inr h =>
    let : Nonempty ι := h
    obtain ⟨i⟩ := h
    have hbdd : BddAbove (Set.range (fun i =>
        if upper then Causalean.Stat.Concentration.centeredEmpiricalAverage P s (F i)
        else -Causalean.Stat.Concentration.centeredEmpiricalAverage P s (F i))) :=
      ⟨b - a, by rintro _ ⟨j, rfl⟩; exact (abs_le.mp (hval j)).2⟩
    rw [abs_le]
    exact ⟨(abs_le.mp (hval i)).1.trans (le_ciSup hbdd i),
      ciSup_le fun j => (abs_le.mp (hval j)).2⟩

/-- If [a function class](hyp:F) has [a nonnegative absolute envelope](hyp:hM,hbound),
then on [any sample of the given size](hyp:n,s) and [any sign vector](hyp:σ),
[the absolute value of its Rademacher supremum is at most that envelope](goal).
-/
theorem abs_rademacherSupremum_le {𝒳 ι : Type*} (F : ι → 𝒳 → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ i z, |F i z| ≤ M)
    (n : ℕ) (s : Fin n → 𝒳) (σ : Signs n) :
    |rademacherSupremum F n s σ| ≤ M := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => simpa [rademacherSupremum, Real.iSup_of_isEmpty] using hM
  | inr h =>
    let : Nonempty ι := h
    obtain ⟨i⟩ := h
    by_cases hn : n = 0
    · subst n
      simpa [rademacherSupremum] using hM
    have hval (i : ι) : |(n : ℝ)⁻¹ * ∑ j : Fin n, (σ j : ℝ) * F i (s j)| ≤ M := by
      rw [abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      calc
        (n : ℝ)⁻¹ * |∑ j : Fin n, (σ j : ℝ) * F i (s j)|
            ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, |(σ j : ℝ) * F i (s j)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (n : ℝ)⁻¹ * ∑ _j : Fin n, M := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum
          intro j _
          simpa [abs_mul, Signs.apply_abs'] using hbound i (s j)
        _ = M := by simp [Finset.sum_const, Nat.cast_ne_zero.mpr hn]
    have hbdd : BddAbove (Set.range (fun i =>
        (n : ℝ)⁻¹ * ∑ j : Fin n, (σ j : ℝ) * F i (s j))) :=
      ⟨M, by rintro _ ⟨j, rfl⟩; exact (abs_le.mp (hval j)).2⟩
    rw [abs_le]
    exact ⟨(abs_le.mp (hval i)).1.trans (le_ciSup hbdd i),
      ciSup_le fun j => (abs_le.mp (hval j)).2⟩

/-- Under [a sampling probability law and population probability law](hyp:μ,P),
for [measurable observations with that common law](hyp:X,hX,hlaw),
[a positive sample size](hyp:hn), and [a measurable function class in an ordered
bounded interval](hyp:F,hab,hF,hbound), assume [measurability of the empirical
supremum](hyp:hSup) in [either direction](hyp:upper). Then [its expectation is
nonnegative](goal).

For a nonempty class, the centered sample average of one fixed function has mean zero and lies
beneath the supremum; the empty class is immediate. Independence is not needed for this step.
-/
theorem integral_empiricalProcessSupremum_nonneg {Ω 𝒳 ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure 𝒳) [IsProbabilityMeasure P]
    (F : ι → 𝒳 → ℝ) {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → 𝒳)
    (hX : ∀ j, Measurable (X j)) (hlaw : ∀ j, Measure.map (X j) μ = P)
    {a b : ℝ} (hab : a ≤ b) (hF : ∀ i, Measurable (F i))
    (hbound : ∀ i z, F i z ∈ Set.Icc a b) (upper : Bool)
    (hSup : Measurable (fun ω => empiricalProcessSupremum P F n upper (fun j => X j ω))) :
    0 ≤ ∫ ω, empiricalProcessSupremum P F n upper (fun j => X j ω) ∂μ := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => simp [empiricalProcessSupremum, Real.iSup_of_isEmpty]
  | inr h =>
    let : Nonempty ι := h
    obtain ⟨i⟩ := h
    let d : ι → Ω → ℝ := fun k ω =>
      if upper then Causalean.Stat.Concentration.centeredEmpiricalAverage P (fun j => X j ω) (F k)
      else -Causalean.Stat.Concentration.centeredEmpiricalAverage P (fun j => X j ω) (F k)
    have hd (k : ι) (ω : Ω) : |d k ω| ≤ b - a := by
      have hb := abs_empiricalProcessSupremum_le P (fun _ : Unit => F k) hab
        (fun _ => hF k) (fun _ => hbound k) hn upper (fun j => X j ω)
      simpa [empiricalProcessSupremum, d, ciSup_const] using hb
    have hbdd (ω : Ω) : BddAbove (Set.range (fun k => d k ω)) :=
      ⟨b - a, by rintro _ ⟨k, rfl⟩; exact (abs_le.mp (hd k ω)).2⟩
    have hSupInt : Integrable
        (fun ω => empiricalProcessSupremum P F n upper (fun j => X j ω)) μ := by
      apply Integrable.of_bound hSup.aestronglyMeasurable (b - a)
      exact Filter.Eventually.of_forall fun ω => by
        simpa only [Real.norm_eq_abs] using
          abs_empiricalProcessSupremum_le P F hab hF hbound hn upper (fun j => X j ω)
    have hobs (j : Fin n) : Integrable (fun ω => F i (X j ω)) μ := by
      apply Integrable.of_bound ((hF i).comp (hX j)).aestronglyMeasurable (|a| + |b|)
      exact Filter.Eventually.of_forall fun ω => by
        simp only [Function.comp_apply, Real.norm_eq_abs]
        rw [abs_le]
        have hz := hbound i (X j ω)
        constructor <;> linarith [hz.1, hz.2, neg_abs_le a, le_abs_self b,
          abs_nonneg a, abs_nonneg b]
    have hmean (j : Fin n) : (∫ ω, F i (X j ω) ∂μ) = ∫ z, F i z ∂P := by
      rw [← integral_map (hX j).aemeasurable (hF i).aestronglyMeasurable, hlaw j]
    have hsum : Integrable (fun ω => ∑ j : Fin n, F i (X j ω)) μ :=
      integrable_finsetSum _ (fun j _ => hobs j)
    have hcenter : Integrable
        (fun ω => Causalean.Stat.Concentration.centeredEmpiricalAverage P
          (fun j => X j ω) (F i)) μ :=
      (hsum.const_mul _).sub (integrable_const _)
    have hzero : (∫ ω, Causalean.Stat.Concentration.centeredEmpiricalAverage P
        (fun j => X j ω) (F i) ∂μ) = 0 := by
      simp only [Causalean.Stat.Concentration.centeredEmpiricalAverage]
      rw [integral_sub (hsum.const_mul _) (integrable_const _), integral_const_mul,
        integral_finsetSum _ (fun j _ => hobs j)]
      simp [hmean, Finset.sum_const, Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)]
    have hdInt : Integrable (d i) μ := by
      cases upper with
      | false => simpa [d] using hcenter.neg
      | true => simpa [d] using hcenter
    have hdZero : (∫ ω, d i ω ∂μ) = 0 := by
      cases upper <;> simp [d, integral_neg, hzero]
    rw [← hdZero]
    apply integral_mono hdInt hSupInt
    intro ω
    exact le_ciSup (hbdd ω) i

end Toolkit.Foundations.Probability.Concentration
