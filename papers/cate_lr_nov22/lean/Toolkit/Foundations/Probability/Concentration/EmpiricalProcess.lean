module

public import FoML.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ENNReal.Basic
public import Mathlib.Data.Finset.Erase
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.FunLike.Basic
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Logic.Function.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SetNotation
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Defs
public import Toolkit.Foundations.Probability.Concentration.BousquetThreshold
public import Toolkit.Foundations.Probability.Concentration.CanonicalSuprema
public import Toolkit.Foundations.Probability.Concentration.EmpiricalProcessBousquet
public import Toolkit.Foundations.Probability.Concentration.EmpiricalSupremum
public import Toolkit.Foundations.Probability.Concentration.Symmetrization
public import Toolkit.Foundations.Probability.Independence.ProductLaw

/-!
# Variance-sensitive tail bounds through expected Rademacher complexity

High-probability bounds for the supremum of an empirical process over a bounded function
class, combining Bousquet's concentration inequality with symmetrization by Rademacher signs:
Bartlett, Bousquet and Mendelson (2005), *Local Rademacher complexities*, Annals of
Statistics 33(4), Theorem 2.1, first conclusion, printed p. 1503 (the ghost-sample and
sign-swap step is their Lemma A.5, p. 1530). For a class of measurable functions with values
in an interval of endpoints a ≤ b and variances at most r, with probability at least
1 − exp(−x) the one-sided uniform deviation is at most the infimum over α > 0 of
2(1 + α) E Rₙℱ + √(2rx/n) + (b − a)(1/3 + 1/α)x/n.

The main statement is on the canonical iid product space; a corollary transfers it to
arbitrary independent observations with the common law. Following the source's standing
convention, the empirical-process suprema are assumed measurable on their canonical sample
spaces (`CanonicalSupremaMeasurable`: the full and leave-one-out centered suprema, the signed
Rademacher suprema, and the joint ghost supremum); measurability after composition with the
realized observations is not a substitute. The class is indexed by an arbitrary type, with no
countability, separability, or measurable-maximizer assumption.

The Boolean direction selects empirical minus population when true and population minus
empirical when false; each direction carries its own probability guarantee. All tuning
parameters α are handled on one Bousquet event, so the infimum costs no probability.
-/

public section

open MeasureTheory ProbabilityTheory
open Toolkit.Foundations.Probability.Independence

namespace Toolkit.Foundations.Probability.Concentration

/-- **Bartlett–Bousquet–Mendelson variance-sensitive tail bound.** Draw
[a sample of positive size n](hyp:hn) from [a population probability law](hyp:P), and let
[a class of measurable functions take values in an interval with endpoints
a ≤ b](hyp:F,hab,hF,hbound) with [every variance at most a positive bound r](hyp:hr,hvar). Assume
[the full and leave-one-out centered suprema, the signed Rademacher suprema, and the
ghost-sample supremum are measurable on their canonical sample spaces](hyp:hcanonical).
Then for [every x > 0](hyp:hx), [the supremum over the class of the empirical-minus-population
means, or of the population-minus-empirical means](hyp:upper), [is at most the infimum over
α > 0 of 2(1 + α) E Rₙℱ + √(2rx/n) + (b − a)(1/3 + 1/α)x/n with probability at least
1 − exp(−x)](goal), where E Rₙℱ is the uncentered signed Rademacher supremum averaged over
the sample and independent uniform signs.

The probability is under the canonical iid product law. Each choice of direction gives a
separate guarantee with the exact constants of the source theorem. The positive subtype
indexes the real infimum, avoiding empty proposition-indexed infima.
-/
theorem sup_deviation_le_rademacher_variance_tail {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) [IsProbabilityMeasure P] (F : ι → 𝒳 → ℝ)
    {n : ℕ} (hn : 0 < n) {a b r : ℝ} (hab : a ≤ b)
    (hF : ∀ i, Measurable (F i)) (hbound : ∀ i z, F i z ∈ Set.Icc a b)
    (hr : 0 < r) (hvar : ∀ i, variance (F i) P ≤ r) (upper : Bool)
    (hcanonical : CanonicalSupremaMeasurable P F n upper) {x : ℝ} (hx : 0 < x) :
    1 - Real.exp (-x) ≤ (Measure.pi (fun _ : Fin n => P)).real {s |
      empiricalProcessSupremum P F n upper s ≤
        ⨅ α : {α : ℝ // 0 < α},
          2 * (1 + α.val) *
              (∫ t, empiricalRademacherComplexity_without_abs n F t
                ∂Measure.pi (fun _ : Fin n => P)) +
            Real.sqrt (2 * r * x / n) +
            (b - a) * (1 / 3 + 1 / α.val) * x / n} := by
  let μ : Measure (Fin n → 𝒳) := Measure.pi (fun _ : Fin n => P)
  have hSup := hcanonical.empirical hn
  have hm := integral_empiricalProcessSupremum_nonneg μ P F hn
    (fun j s => s j) (fun j => measurable_pi_apply j)
    (fun j => (measurePreserving_eval (fun _ : Fin n => P) j).map_eq)
    hab hF hbound upper hSup
  have hmR := integral_empiricalProcessSupremum_le_pi P F hn hab hF hbound
    upper hSup hcanonical.2.1 hcanonical.2.2
  have hcompare := bousquet_threshold_le_rademacher_inf hm hmR
    (sub_nonneg.mpr hab) hr.le hn hx
  have htail := empiricalProcessSupremum_bousquet_tail_pi P F hn hab hF hbound
    hr hvar upper hcanonical.1.1 hcanonical.1.2 hx
  apply htail.trans
  apply measureReal_mono _ (by finiteness)
  intro s hs
  exact hs.trans hcompare

/-- For [sampling and population probability laws](hyp:μ,P),
[independent measurable observations with the common population law](hyp:X,hX,hindep,hlaw),
[a positive sample size](hyp:hn), and [a measurable function class in an ordered bounded
interval](hyp:F,hab,hF,hbound), assume [a positive uniform variance bound](hyp:hr,hvar) and
[canonical measurability of the full and leave-one-out centered suprema, signed Rademacher
suprema, and joint ghost supremum](hyp:hcanonical).
For [either direction](hyp:upper) and [each positive confidence parameter](hyp:hx),
[the supremum of empirical minus population means, or population minus empirical means,
is at most the infimum over α > 0 of
2(1 + α) E Rₙℱ + √(2rx/n) + (b − a)(1/3 + 1/α)x/n,
with probability at least 1 − exp(−x)](goal), where E Rₙℱ averages the uncentered signed
Rademacher supremum over both the observations and independent uniform signs.

This transfers the canonical theorem through the joint iid sample law. Measurability after
composition with the realized observations is not a substitute for the canonical assumptions.
-/
theorem sup_deviation_le_rademacher_variance_tail_iid {Ω 𝒳 ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure 𝒳) [IsProbabilityMeasure P]
    (F : ι → 𝒳 → ℝ) {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → 𝒳)
    (hX : ∀ j, Measurable (X j)) (hindep : iIndepFun X μ)
    (hlaw : ∀ j, Measure.map (X j) μ = P)
    {a b r : ℝ} (hab : a ≤ b) (hF : ∀ i, Measurable (F i))
    (hbound : ∀ i z, F i z ∈ Set.Icc a b) (hr : 0 < r)
    (hvar : ∀ i, variance (F i) P ≤ r) (upper : Bool)
    (hcanonical : CanonicalSupremaMeasurable P F n upper) {x : ℝ} (hx : 0 < x) :
    1 - Real.exp (-x) ≤ μ.real {ω |
      empiricalProcessSupremum P F n upper (fun j => X j ω) ≤
        ⨅ α : {α : ℝ // 0 < α},
          2 * (1 + α.val) *
              (∫ w, empiricalRademacherComplexity_without_abs n F (fun j => X j w) ∂μ) +
            Real.sqrt (2 * r * x / n) +
            (b - a) * (1 / 3 + 1 / α.val) * x / n} := by
  have hRad := measurable_empiricalRademacherComplexity_without_abs F n hcanonical.2.1
  simp_rw [integral_iid_eq_integral_pi hX hindep hlaw hRad]
  have htail := sup_deviation_le_rademacher_variance_tail P F hn hab hF hbound
    hr hvar upper hcanonical hx
  rw [measureReal_def] at htail
  nth_rw 1 [← iid_map_eq_pi hX hindep hlaw] at htail
  rw [Measure.map_apply (measurable_pi_lambda _ hX)
      (measurableSet_le (hcanonical.empirical hn) measurable_const)] at htail
  exact htail

end Toolkit.Foundations.Probability.Concentration
