module

public import Batteries.Logic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.GroupWithZero.NeZero
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.NeZero
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Ring.Unbundled.Basic
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.SetLike.Basic
public import Mathlib.Logic.IsEmpty.Basic
public import Mathlib.Logic.IsEmpty.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.Order.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Lattice
public import Mathlib.Order.SetNotation
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Tactic.FieldSimp.Lemmas
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.EMetricSpace.Defs
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Separation.GDelta
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.UniformSpace.Defs
public import Mathlib.Topology.UniformSpace.Real
public import Toolkit.Foundations.Probability.Concentration.CanonicalSuprema
public import Toolkit.Foundations.Probability.Concentration.EmpiricalSupremumEntropy

/-!
# Centering and interval normalization of empirical suprema

Dividing a centered score by the positive interval width produces a centered, measurable
score bounded by one in absolute value, with variance divided by the squared width.
Positive rescaling commutes with the bounded real suprema, including the empty-class
convention, so canonical measurability transfers to the normalized processes. This module is
independent of moment generating function and tail inequalities.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Toolkit.Foundations.Probability.Concentration

/-- For [a population law](hyp:P), [a function class](hyp:F), [a deviation direction](hyp:upper),
[a scale](hyp:c), [a class member](hyp:i), and [an observation](hyp:z), the
[normalized centered score](goal) is the function minus its population mean divided by the
scale in the upper direction, and the negative of that quantity in the other direction.
-/
noncomputable def normalizedCenteredScore {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) (F : ι → 𝒳 → ℝ) (upper : Bool) (c : ℝ) (i : ι) (z : 𝒳) : ℝ :=
  (if upper then F i z - ∫ y, F i y ∂P else -(F i z - ∫ y, F i y ∂P)) / c

/-- Under [a population probability law](hyp:P), a [measurable class in a bounded interval
of positive width](hyp:F,hab,hF,hbound) with [variances bounded by a common proxy](hyp:hvar)
has, in [either direction](hyp:upper), [measurable normalized centered scores, absolute values
at most one, zero means, and second moments at most the proxy divided by the squared width](goal).

Each class member is integrable with population mean between the endpoints, so
|f − Pf| ≤ b − a; the second moment of the normalized score is the variance divided by
(b − a)². No sample process, supremum, entropy, or tail bound is involved.
-/
theorem normalizedCenteredScore_properties {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) [IsProbabilityMeasure P] (F : ι → 𝒳 → ℝ)
    {a b r : ℝ} (hab : a < b) (hF : ∀ i, Measurable (F i))
    (hbound : ∀ i z, F i z ∈ Set.Icc a b)
    (hvar : ∀ i, variance (F i) P ≤ r) (upper : Bool) :
    (∀ i, Measurable (normalizedCenteredScore P F upper (b - a) i)) ∧
    (∀ i z, |normalizedCenteredScore P F upper (b - a) i z| ≤ 1) ∧
    (∀ i, ∫ z, normalizedCenteredScore P F upper (b - a) i z ∂P = 0) ∧
    (∀ i, (∫ z, (normalizedCenteredScore P F upper (b - a) i z) ^ 2 ∂P) ≤
      r / (b - a) ^ 2) := by
  have hc : 0 < b - a := sub_pos.mpr hab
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
  have habs (i : ι) (z : 𝒳) : |F i z - ∫ y, F i y ∂P| ≤ b - a := by
    rw [abs_le]
    have hz := hbound i z
    have hp := hpop i
    constructor <;> linarith [hz.1, hz.2, hp.1, hp.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    cases upper with
    | false => exact ((hF i).sub_const _).neg.div_const _
    | true => exact ((hF i).sub_const _).div_const _
  · intro i z
    cases upper <;> simp only [normalizedCenteredScore, Bool.false_eq_true, ↓reduceIte,
      abs_div, abs_neg, abs_of_pos hc]
    all_goals exact (div_le_one hc).2 (habs i z)
  · intro i
    have hz : (∫ z, (F i z - ∫ y, F i y ∂P) ∂P) = 0 := by
      rw [integral_sub (hint i) (integrable_const _)]
      simp
    cases upper <;> simp only [normalizedCenteredScore, Bool.false_eq_true,
      ↓reduceIte, integral_div, integral_neg, hz, neg_zero, zero_div]
  · intro i
    have heq : (fun z => (normalizedCenteredScore P F upper (b - a) i z) ^ 2) =
        (fun z => (F i z - ∫ y, F i y ∂P) ^ 2 / (b - a) ^ 2) := by
      funext z
      cases upper <;> simp only [normalizedCenteredScore, Bool.false_eq_true,
        ↓reduceIte, div_pow, neg_sq]
    rw [heq, integral_div, ← variance_eq_integral (hF i).aemeasurable]
    exact div_le_div_of_nonneg_right (hvar i) (sq_nonneg _)

/-- Under [a population probability law](hyp:P), for [a measurable class in an interval of
positive width](hyp:F,hab,hF,hbound), [a positive sample size](hyp:hn), and
[either direction](hyp:upper), [the normalized sum supremum equals the masked empirical
supremum multiplied by the sample size divided by the interval width](goal), on
[every retained coordinate set and sample](hyp:J,s).

The positive scalar n/(b − a) moves through the bounded supremum, and finite sums are linear;
for the empty class both suprema are zero. The identity holds for arbitrary retained sets, so
canonical measurability transfers to the normalized processes by scalar multiplication.
-/
theorem empiricalSupremumSum_normalizedCenteredScore {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) [IsProbabilityMeasure P] (F : ι → 𝒳 → ℝ)
    {n : ℕ} (hn : 0 < n) {a b : ℝ} (hab : a < b)
    (hF : ∀ i, Measurable (F i)) (hbound : ∀ i z, F i z ∈ Set.Icc a b)
    (upper : Bool) (J : Finset (Fin n)) (s : Fin n → 𝒳) :
    empiricalSupremumSum (normalizedCenteredScore P F upper (b - a)) n J s =
      ((n : ℝ) / (b - a)) * maskedEmpiricalSupremum P F n upper J s := by
  classical
  have hc : 0 < b - a := sub_pos.mpr hab
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hk : 0 < (n : ℝ) / (b - a) := div_pos hnR hc
  cases isEmpty_or_nonempty ι with
  | inl h => simp [empiricalSupremumSum, maskedEmpiricalSupremum, Real.iSup_of_isEmpty]
  | inr h =>
    let : Nonempty ι := h
    let g := normalizedCenteredScore P F upper (b - a)
    let d : ι → ℝ := fun i => if upper then
      (n : ℝ)⁻¹ * ∑ j ∈ J, (F i (s j) - ∫ z, F i z ∂P)
      else -((n : ℝ)⁻¹ * ∑ j ∈ J, (F i (s j) - ∫ z, F i z ∂P))
    have henv (i : ι) (z : 𝒳) : |g i z| ≤ 1 := by
      exact (normalizedCenteredScore_properties P (fun _ : Unit => F i) hab
        (fun _ => hF i) (fun _ => hbound i)
        (r := variance (F i) P) (fun _ => le_rfl) upper).2.1 () z
    have hsum (i : ι) : |∑ j ∈ J, g i (s j)| ≤ (J.card : ℝ) := by
      calc
        _ ≤ ∑ j ∈ J, |g i (s j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ J, (1 : ℝ) := Finset.sum_le_sum fun j _ => henv i (s j)
        _ = _ := by simp
    have hterm (i : ι) : ∑ j ∈ J, g i (s j) = ((n : ℝ) / (b - a)) * d i := by
      cases upper <;> simp only [g, d, normalizedCenteredScore, Bool.false_eq_true,
        ↓reduceIte]
      all_goals rw [← Finset.sum_div]
      · rw [Finset.sum_neg_distrib]
        field_simp [ne_of_gt hnR]
      · field_simp [ne_of_gt hnR]
    have hbddG : BddAbove (Set.range (fun i => ∑ j ∈ J, g i (s j))) :=
      ⟨J.card, by rintro _ ⟨i, rfl⟩; exact (abs_le.mp (hsum i)).2⟩
    have hbddD : BddAbove (Set.range d) := by
      refine ⟨(J.card : ℝ) / ((n : ℝ) / (b - a)), ?_⟩
      rintro _ ⟨i, rfl⟩
      apply (le_div_iff₀ hk).2
      rw [mul_comm, ← hterm]
      exact (abs_le.mp (hsum i)).2
    change (⨆ i, ∑ j ∈ J, g i (s j)) = ((n : ℝ) / (b - a)) * ⨆ i, d i
    apply le_antisymm
    · apply ciSup_le
      intro i
      rw [hterm]
      exact mul_le_mul_of_nonneg_left (le_ciSup hbddD i) hk.le
    · have hle : (⨆ i, d i) ≤ (⨆ i, ∑ j ∈ J, g i (s j)) / ((n : ℝ) / (b - a)) := by
        apply ciSup_le
        intro i
        apply (le_div_iff₀ hk).2
        rw [mul_comm, ← hterm]
        exact le_ciSup hbddG i
      simpa only [mul_comm] using (le_div_iff₀ hk).mp hle

/-- For [a positive sample size n](hyp:hn) and [a positive interval width c](hyp:hc),
[(c/n)(nm/c + √(2(nr/c² + 2nm/c)x) + x/3) equals
m + √(2(r + 2cm)x/n) + cx/(3n)](goal).

The normalized sum has mean nm/c and second-moment proxy r/c²; the square-root term rescales
by the positive factor c/n. This identity is purely scalar.
-/
theorem bousquet_threshold_rescale {n : ℕ} (hn : 0 < n) {c r m x : ℝ}
    (hc : 0 < c) :
    (c / n) * (((n : ℝ) / c) * m +
        Real.sqrt (2 * ((n : ℝ) * (r / c ^ 2) + 2 * (((n : ℝ) / c) * m)) * x) +
        x / 3) =
      m + Real.sqrt (2 * (r + 2 * c * m) * x / n) + c * x / (3 * n) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hrad : 2 * ((n : ℝ) * (r / c ^ 2) + 2 * (((n : ℝ) / c) * m)) * x =
      ((n : ℝ) / c) ^ 2 * (2 * (r + 2 * c * m) * x / n) := by
    field_simp
  rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hnR.le hc.le)]
  field_simp

end Toolkit.Foundations.Probability.Concentration
