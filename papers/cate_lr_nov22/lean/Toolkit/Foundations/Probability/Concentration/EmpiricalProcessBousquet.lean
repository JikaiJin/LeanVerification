module

public import Batteries.Logic
public import Causalean.Stat.Concentration.VC.Separability
public import FoML.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.GroupWithZero.NeZero
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.NeZero
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Nat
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
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Erase
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.FunLike.Basic
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Logic.IsEmpty.Basic
public import Mathlib.Logic.IsEmpty.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Lattice
public import Mathlib.Order.Notation
public import Mathlib.Order.SetNotation
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Tactic.FieldSimp.Lemmas
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Defs
public import Toolkit.Foundations.Probability.Concentration.BousquetInequality
public import Toolkit.Foundations.Probability.Concentration.CanonicalSuprema
public import Toolkit.Foundations.Probability.Concentration.EmpiricalSupremum
public import Toolkit.Foundations.Probability.Concentration.EmpiricalSupremumEntropy
public import Toolkit.Foundations.Probability.Concentration.NormalizedScore
public import Toolkit.Foundations.Probability.Concentration.Symmetrization
public import Toolkit.Foundations.Probability.Independence.ProductLaw

/-!
# Bousquet's inequality and symmetrization for empirical-process suprema

For a measurable class with values in an interval of endpoints a ≤ b and variances at most r,
the one-sided empirical-process supremum Z satisfies Bousquet's inequality
Z ≤ E Z + √(2(r + 2(b − a) E Z)x/n) + (b − a)x/(3n) with probability at least 1 − exp(−x),
and the symmetrization bound E Z ≤ 2 E Rₙℱ. The concentration statement is proved on the
canonical iid product law and then transferred to arbitrary independent observations with the
common law, using equality of their joint distribution with that product law; canonical
measurability is spelled out in `CanonicalSuprema`.

The concentration proof normalizes the centered scores by the interval width and applies the
sharp bound for bounded centered score classes; zero width and empty classes are handled
directly.
-/

public section

open MeasureTheory ProbabilityTheory
open Toolkit.Foundations.Probability.Independence

namespace Toolkit.Foundations.Probability.Concentration

/-- For [a population probability law](hyp:P), [a measurable function class taking values
in an interval with endpoints a ≤ b](hyp:F,hab,hF,hbound), and
[a positive uniform variance proxy r](hyp:hr,hvar), assume
[a positive sample size n](hyp:hn), [canonical measurability of the full supremum](hyp:hFull)
and [each leave-one-out supremum](hyp:hDeleted) in [the chosen deviation direction](hyp:upper).
Writing Z for the supremum of the empirical-minus-population averages in the upper direction
and of their negatives in the other direction, for [every x > 0](hyp:hx),
[Z ≤ E Z + √(2(r + 2(b − a) E Z)x/n) + (b − a)x/(3n) with probability at least
1 − exp(−x)](goal) under the canonical iid product law.

The scores ±(f − Pf) are normalized by b − a, with second moments bounded through the
variance proxy (`NormalizedScore`); the sharp bound `empiricalSupremumSum_bousquet_tail` and the
rescaling identity `bousquet_threshold_rescale` then give the good-event inequality. Empty
classes and zero interval width have direct proofs.
-/
theorem empiricalProcessSupremum_bousquet_tail_pi {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) [IsProbabilityMeasure P] (F : ι → 𝒳 → ℝ)
    {n : ℕ} (hn : 0 < n) {a b r : ℝ} (hab : a ≤ b)
    (hF : ∀ i, Measurable (F i)) (hbound : ∀ i z, F i z ∈ Set.Icc a b)
    (hr : 0 < r) (hvar : ∀ i, variance (F i) P ≤ r) (upper : Bool)
    (hFull : Measurable (maskedEmpiricalSupremum P F n upper Finset.univ))
    (hDeleted : ∀ j : Fin n,
      Measurable (maskedEmpiricalSupremum P F n upper (Finset.univ.erase j)))
    {x : ℝ} (hx : 0 < x) :
    1 - Real.exp (-x) ≤ (Measure.pi (fun _ : Fin n => P)).real {s |
      empiricalProcessSupremum P F n upper s ≤
        (∫ t, empiricalProcessSupremum P F n upper t ∂Measure.pi (fun _ : Fin n => P)) +
        Real.sqrt (2 * (r + 2 * (b - a) *
          ∫ t, empiricalProcessSupremum P F n upper t ∂Measure.pi (fun _ : Fin n => P)) *
            x / n) + (b - a) * x / (3 * n)} := by
  classical
  let μ := Measure.pi (fun _ : Fin n => P)
  let Z := empiricalProcessSupremum P F n upper
  let m : ℝ := ∫ t, Z t ∂μ
  let T : ℝ := m + Real.sqrt (2 * (r + 2 * (b - a) * m) * x / n) +
    (b - a) * x / (3 * n)
  change 1 - Real.exp (-x) ≤ μ.real {s | Z s ≤ T}
  have hzeroTail (hz : ∀ s, Z s = 0) : 1 - Real.exp (-x) ≤ μ.real {s | Z s ≤ T} := by
    have hm : m = 0 := by simp [m, hz]
    have hT : 0 ≤ T := by
      dsimp [T]
      rw [hm]
      have hc : 0 ≤ b - a := sub_nonneg.mpr hab
      positivity
    have hevent : {s | Z s ≤ T} = Set.univ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hz s]
      exact hT
    rw [hevent, probReal_univ]
    linarith [Real.exp_pos (-x)]
  cases isEmpty_or_nonempty ι with
  | inl h =>
    exact hzeroTail (fun s => by simp [Z, empiricalProcessSupremum, Real.iSup_of_isEmpty])
  | inr h =>
    let : Nonempty ι := h
    by_cases heq : a = b
    · apply hzeroTail
      intro s
      have hb := abs_empiricalProcessSupremum_le P F hab hF hbound hn upper s
      rw [heq, sub_self] at hb
      exact abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))
    have habpos : a < b := lt_of_le_of_ne hab heq
    have hc : 0 < b - a := sub_pos.mpr habpos
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    let g := normalizedCenteredScore P F upper (b - a)
    obtain ⟨hg, hgbound, hgmean, hgsecond⟩ :=
      normalizedCenteredScore_properties P F habpos hF hbound hvar upper
    have hscale (J : Finset (Fin n)) (s : Fin n → 𝒳) :
        empiricalSupremumSum g n J s =
          ((n : ℝ) / (b - a)) * maskedEmpiricalSupremum P F n upper J s :=
      empiricalSupremumSum_normalizedCenteredScore P F hn habpos hF hbound upper J s
    have hgFull : Measurable (empiricalSupremumSum g n Finset.univ) := by
      rw [funext (hscale Finset.univ)]
      exact measurable_const.mul hFull
    have hgDeleted (j : Fin n) :
        Measurable (empiricalSupremumSum g n (Finset.univ.erase j)) := by
      rw [funext (hscale (Finset.univ.erase j))]
      exact measurable_const.mul (hDeleted j)
    have hfull (s : Fin n → 𝒳) : empiricalSupremumSum g n Finset.univ s =
        ((n : ℝ) / (b - a)) * Z s := by
      rw [hscale, maskedEmpiricalSupremum_univ P F hn upper]
    have hmean : (∫ s, empiricalSupremumSum g n Finset.univ s ∂μ) =
        ((n : ℝ) / (b - a)) * m := by
      simp_rw [hfull]
      exact integral_const_mul _ _
    let U : ℝ := ((n : ℝ) / (b - a)) * m +
      Real.sqrt (2 * ((n : ℝ) * (r / (b - a) ^ 2) +
        2 * (((n : ℝ) / (b - a)) * m)) * x) + x / 3
    have htail : μ.real {s | empiricalSupremumSum g n Finset.univ s > U} ≤
        Real.exp (-x) := by
      have ht := empiricalSupremumSum_bousquet_tail P g hg (by norm_num : (0 : ℝ) ≤ 1)
        hgbound (fun i z => (le_abs_self _).trans (hgbound i z)) hgmean
        (div_pos hr (sq_pos_of_pos hc)) hgsecond hn hgFull hgDeleted hx
      change μ.real {s | empiricalSupremumSum g n Finset.univ s > _} ≤ _ at ht
      rw [hmean] at ht
      exact ht
    have hgood : 1 - Real.exp (-x) ≤
        μ.real {s | empiricalSupremumSum g n Finset.univ s ≤ U} := by
      have hcomp := measureReal_compl (μ := μ)
        (s := {s | empiricalSupremumSum g n Finset.univ s > U})
        (measurableSet_lt measurable_const hgFull)
      have hset : {s | empiricalSupremumSum g n Finset.univ s > U}ᶜ =
          {s | empiricalSupremumSum g n Finset.univ s ≤ U} := by
        ext s
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
      rw [hset, probReal_univ] at hcomp
      linarith
    apply hgood.trans
    apply measureReal_mono _ (by dsimp [μ]; finiteness)
    intro s hs
    have hs' := mul_le_mul_of_nonneg_left hs (div_pos hc hnR).le
    rw [hfull] at hs'
    have hleft : ((b - a) / n) * (((n : ℝ) / (b - a)) * Z s) = Z s := by
      field_simp
    have hright : ((b - a) / n) * U = T := bousquet_threshold_rescale hn hc
    rwa [hleft, hright] at hs'

/-- For [sampling and population probability laws](hyp:μ,P),
[independent measurable observations with the common population law](hyp:X,hX,hindep,hlaw),
[a positive sample size](hyp:hn),
[a measurable function class taking values in an interval
with endpoints a ≤ b](hyp:F,hab,hF,hbound),
and [a positive uniform variance bound r](hyp:hr,hvar), assume [canonical measurability of
the full supremum](hyp:hFull) and [each leave-one-out supremum](hyp:hDeleted) in
[the chosen deviation direction](hyp:upper). Writing Z for the supremum of the
empirical-minus-population averages in the upper direction and of their negatives in the
other direction, for [every x > 0](hyp:hx),
[Z ≤ E Z + √(2(r + 2(b − a) E Z)x/n) + (b − a)x/(3n) with probability at least
1 − exp(−x)](goal) under the observation law.
-/
theorem empiricalProcessSupremum_bousquet_tail {Ω 𝒳 ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure 𝒳) [IsProbabilityMeasure P]
    (F : ι → 𝒳 → ℝ) {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → 𝒳)
    (hX : ∀ j, Measurable (X j)) (hindep : iIndepFun X μ)
    (hlaw : ∀ j, Measure.map (X j) μ = P)
    {a b r : ℝ} (hab : a ≤ b) (hF : ∀ i, Measurable (F i))
    (hbound : ∀ i z, F i z ∈ Set.Icc a b) (hr : 0 < r)
    (hvar : ∀ i, variance (F i) P ≤ r) (upper : Bool)
    (hFull : Measurable (maskedEmpiricalSupremum P F n upper Finset.univ))
    (hDeleted : ∀ j : Fin n,
      Measurable (maskedEmpiricalSupremum P F n upper (Finset.univ.erase j)))
    {x : ℝ} (hx : 0 < x) :
    1 - Real.exp (-x) ≤ μ.real {ω |
      empiricalProcessSupremum P F n upper (fun j => X j ω) ≤
        (∫ w, empiricalProcessSupremum P F n upper (fun j => X j w) ∂μ) +
        Real.sqrt (2 * (r + 2 * (b - a) *
          ∫ w, empiricalProcessSupremum P F n upper (fun j => X j w) ∂μ) * x / n) +
        (b - a) * x / (3 * n)} := by
  have hSup := measurable_empiricalProcessSupremum_of_masked P F hn upper hFull
  rw [integral_iid_eq_integral_pi hX hindep hlaw hSup]
  have htail := empiricalProcessSupremum_bousquet_tail_pi P F hn hab hF hbound
    hr hvar upper hFull hDeleted hx
  rw [measureReal_def] at htail
  nth_rw 1 [← iid_map_eq_pi hX hindep hlaw] at htail
  rw [Measure.map_apply (measurable_pi_lambda _ hX)
      (measurableSet_le hSup measurable_const)] at htail
  exact htail

/-- For [sampling and population probability laws](hyp:μ,P),
[independent measurable observations with the common population law](hyp:X,hX,hindep,hlaw),
[a positive sample size](hyp:hn), and
[a measurable function class taking values in an interval
with endpoints a ≤ b](hyp:F,hab,hF,hbound),
assume [canonical measurability of its full, leave-one-out, signed,
and ghost processes](hyp:hcanonical)
in [the chosen direction](hyp:upper). Then [the expected empirical supremum is at most twice
its expected uncentered Rademacher supremum](goal), averaging uniformly over independent signs.
-/
theorem integral_empiricalProcessSupremum_le {Ω 𝒳 ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure 𝒳) [IsProbabilityMeasure P]
    (F : ι → 𝒳 → ℝ) {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → 𝒳)
    (hX : ∀ j, Measurable (X j)) (hindep : iIndepFun X μ)
    (hlaw : ∀ j, Measure.map (X j) μ = P)
    {a b : ℝ} (hab : a ≤ b) (hF : ∀ i, Measurable (F i))
    (hbound : ∀ i z, F i z ∈ Set.Icc a b) (upper : Bool)
    (hcanonical : CanonicalSupremaMeasurable P F n upper) :
    (∫ ω, empiricalProcessSupremum P F n upper (fun j => X j ω) ∂μ) ≤
      2 * ∫ ω, empiricalRademacherComplexity_without_abs n F (fun j => X j ω) ∂μ := by
  have hSup := hcanonical.empirical hn
  have hRad := measurable_empiricalRademacherComplexity_without_abs F n hcanonical.2.1
  rw [integral_iid_eq_integral_pi hX hindep hlaw hSup,
    integral_iid_eq_integral_pi hX hindep hlaw hRad]
  exact integral_empiricalProcessSupremum_le_pi P F hn hab hF hbound upper hSup
    hcanonical.2.1 hcanonical.2.2

end Toolkit.Foundations.Probability.Concentration
