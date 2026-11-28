module

public import Batteries.Logic
public import Causalean.Estimation.Efficiency.ExponentialTilt
public import Causalean.Stat.Concentration.EntropyMethod.Basic
public import Causalean.Stat.Concentration.EntropyMethod.Bousquet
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
public import Mathlib.Algebra.NeZero
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Analysis.Complex.Exponential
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
public import Mathlib.Data.ENNReal.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Erase
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.FunLike.Basic
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.SetLike.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Logic.Function.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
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
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Lattice
public import Mathlib.Order.Notation
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Tactic.CancelDenoms.Core
public import Mathlib.Tactic.FieldSimp.Lemmas
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.EMetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.UniformSpace.Defs
public import Toolkit.Foundations.Probability.Concentration.BousquetThreshold
public import Toolkit.Foundations.Probability.Concentration.EmpiricalSupremumEntropy
public import Toolkit.Foundations.Probability.Concentration.SharpHerbst

/-!
# Bousquet's inequality for arbitrary bounded centered score classes

Sharp Bousquet concentration for the supremum Z of score sums over a class indexed by an
arbitrary type, under the canonical iid product law: the moment generating function bound
E exp(λ(Z − E Z)) ≤ exp((nr + 2 E Z)λ²/(2(1 − λ/3))) for `0 ≤ λ < 3`, and the tail bound
P(Z > E Z + √(2(nr + 2 E Z)x) + x/3) ≤ exp(−x). The entropy input is
`entropy_exp_empiricalSupremumSum_le`; this layer supplies exponential integrability and the
nonnegative expected supremum, integrates the entropy inequality exactly, and inverts the
resulting Bernstein-type bound. The only class measurability premises concern the full and
leave-one-out canonical suprema; no countable approximation or measurable maximizer is used.
-/

public section

open MeasureTheory ProbabilityTheory
open Causalean.Stat.Concentration.EntropyMethod

namespace Toolkit.Foundations.Probability.Concentration

/-- Under [a population probability law](hyp:P), [a nonempty measurable score class](hyp:g,hg)
with [uniformly bounded absolute values](hyp:hbound) and [zero means](hyp:hmean) has
[a nonnegative expected supremum of its sums](goal), for [any sample size](hyp:n), provided
[that supremum is measurable on the canonical sample space](hyp:hFull).
-/
theorem integral_empiricalSupremumSum_nonneg {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    [Nonempty ι] (P : Measure 𝒳) [IsProbabilityMeasure P]
    (g : ι → 𝒳 → ℝ) (hg : ∀ i, Measurable (g i))
    {B : ℝ} (hbound : ∀ i z, |g i z| ≤ B)
    (hmean : ∀ i, ∫ z, g i z ∂P = 0) (n : ℕ)
    (hFull : Measurable (empiricalSupremumSum g n Finset.univ)) :
    0 ≤ ∫ s, empiricalSupremumSum g n Finset.univ s
      ∂Measure.pi (fun _ : Fin n => P) := by
  classical
  let Q := Measure.pi (fun _ : Fin n => P)
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hobs (j : Fin n) : Integrable (fun s : Fin n → 𝒳 => g i (s j)) Q := by
    apply Integrable.of_bound ((hg i).comp (measurable_pi_apply j)).aestronglyMeasurable B
    filter_upwards with s
    simpa only [Real.norm_eq_abs, Function.comp_apply] using hbound i (s j)
  have hobsMean (j : Fin n) : (∫ s : Fin n → 𝒳, g i (s j) ∂Q) = 0 := by
    rw [← integral_map (measurable_pi_apply j).aemeasurable (hg i).aestronglyMeasurable,
      (measurePreserving_eval (fun _ : Fin n => P) j).map_eq]
    exact hmean i
  have hsumInt : Integrable (fun s : Fin n → 𝒳 => ∑ j, g i (s j)) Q :=
    integrable_finsetSum _ (fun j _ => hobs j)
  have hsumMean : (∫ s : Fin n → 𝒳, ∑ j, g i (s j) ∂Q) = 0 := by
    rw [integral_finsetSum _ (fun j _ => hobs j)]
    simp [hobsMean]
  have hsupInt : Integrable (empiricalSupremumSum g n Finset.univ) Q := by
    apply Integrable.of_bound hFull.aestronglyMeasurable ((n : ℝ) * B)
    filter_upwards with s
    simpa only [Real.norm_eq_abs, Finset.card_univ, Fintype.card_fin] using
      abs_empiricalSupremumSum_le g hbound n Finset.univ s
  rw [← hsumMean]
  apply integral_mono hsumInt hsupInt
  intro s
  apply le_ciSup (f := fun k : ι => ∑ j ∈ (Finset.univ : Finset (Fin n)), g k (s j))
  refine ⟨(n : ℝ) * B, ?_⟩
  rintro _ ⟨k, rfl⟩
  calc
    _ ≤ ∑ _j : Fin n, B := Finset.sum_le_sum fun j _ =>
      (le_abs_self _).trans (hbound k (s j))
    _ = _ := by simp

/-- Under [a population probability law](hyp:P), let [a nonempty measurable score class](hyp:g,hg)
have [absolute values at most a nonnegative constant B](hyp:hB,hbound),
be [at most one](hyp:hupper),
and be [centered](hyp:hmean), with [second moments at most a nonnegative proxy r](hyp:hr,hsecond).
For [a sample size n](hyp:n), assume [canonical measurability of the full sum supremum](hyp:hFull)
and [each leave-one-out sum supremum](hyp:hDeleted). Writing Z for the full, unnormalized
sum supremum, [E exp(λ(Z − E Z)) ≤ exp((nr + 2 E Z)λ²/(2(1 − λ/3)))](goal)
at [each nonnegative tilt λ below three](hyp:hlam,hlam3), under the iid product law.

Boundedness and full-supremum measurability give exponential integrability. The entropy bound
`entropy_exp_empiricalSupremumSum_le`, its exact integration `cgf_centered_le_bennett` with
constant nr/2, and `bennett_remainder_le` give the bound; nonnegativity of the expected
supremum fixes the sign of the coefficient.
-/
theorem empiricalSupremumSum_mgf_le {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    [Nonempty ι] (P : Measure 𝒳) [IsProbabilityMeasure P]
    (g : ι → 𝒳 → ℝ) (hg : ∀ i, Measurable (g i))
    {B r : ℝ} (hB : 0 ≤ B) (hbound : ∀ i z, |g i z| ≤ B)
    (hupper : ∀ i z, g i z ≤ 1) (hmean : ∀ i, ∫ z, g i z ∂P = 0)
    (hr : 0 ≤ r) (hsecond : ∀ i, (∫ z, (g i z) ^ 2 ∂P) ≤ r)
    (n : ℕ) (hFull : Measurable (empiricalSupremumSum g n Finset.univ))
    (hDeleted : ∀ j : Fin n,
      Measurable (empiricalSupremumSum g n (Finset.univ.erase j)))
    {lam : ℝ} (hlam : 0 ≤ lam) (hlam3 : lam < 3) :
    mgf (fun s => empiricalSupremumSum g n Finset.univ s -
        ∫ t, empiricalSupremumSum g n Finset.univ t
          ∂Measure.pi (fun _ : Fin n => P))
      (Measure.pi (fun _ : Fin n => P)) lam ≤
      Real.exp (((n : ℝ) * r + 2 *
        ∫ s, empiricalSupremumSum g n Finset.univ s
          ∂Measure.pi (fun _ : Fin n => P)) * lam ^ 2 / (2 * (1 - lam / 3))) := by
  let μ : Measure (Fin n → 𝒳) := Measure.pi (fun _ : Fin n => P)
  let Z := empiricalSupremumSum g n Finset.univ
  have hExp : ∀ t : ℝ, Integrable (fun s => Real.exp (t * Z s)) μ := by
    intro t
    exact Causalean.Estimation.Efficiency.tilt_exp_integrable (P := μ)
      (t := t) hFull
      (fun s => by simpa using abs_empiricalSupremumSum_le g hbound n Finset.univ s)
  have hEnt : ∀ t : ℝ, 0 < t →
      entropy μ (fun s => Real.exp (t * Z s)) ≤
        (blmPhi (-t) / (1 - Real.exp (-t) / 2)) *
          ∫ s, Real.exp (t * Z s) * (Z s + (n : ℝ) * r / 2) ∂μ := by
    intro t ht
    exact entropy_exp_empiricalSupremumSum_le P g hg hB hbound hupper hmean
      hr hsecond n hFull hDeleted ht.le
  have hMean : 0 ≤ ∫ s, Z s ∂μ :=
    integral_empiricalSupremumSum_nonneg P g hg hbound hmean n hFull
  have hCgf := cgf_centered_le_bennett μ ((n : ℝ) * r / 2) hExp hEnt hlam
  have hBennett := mul_le_mul_of_nonneg_left (bennett_remainder_le hlam hlam3)
    (show 0 ≤ 2 * (∫ s, Z s ∂μ) + 2 * ((n : ℝ) * r / 2) by positivity)
  have hBound : cgf Z μ lam - lam * ∫ s, Z s ∂μ ≤
      ((n : ℝ) * r + 2 * ∫ s, Z s ∂μ) * lam ^ 2 / (2 * (1 - lam / 3)) := by
    calc
      _ ≤ (2 * (∫ s, Z s ∂μ) + 2 * ((n : ℝ) * r / 2)) * blmPhi lam := hCgf
      _ ≤ _ := by
        have heq : 2 * (∫ s, Z s ∂μ) + 2 * ((n : ℝ) * r / 2) =
            (n : ℝ) * r + 2 * (∫ s, Z s ∂μ) := by ring
        rw [heq] at hBennett ⊢
        simpa only [mul_div_assoc] using hBennett
  have hShift : mgf (fun s => Z s - ∫ t, Z t ∂μ) μ lam =
      Real.exp (cgf Z μ lam - lam * ∫ t, Z t ∂μ) := by
    rw [Real.exp_sub, exp_cgf (hExp lam)]
    unfold mgf
    simp_rw [mul_sub, Real.exp_sub, div_eq_mul_inv]
    rw [integral_mul_const]
  change mgf (fun s => Z s - ∫ t, Z t ∂μ) μ lam ≤ _
  rw [hShift]
  exact Real.exp_le_exp.mpr hBound

/-- Under [a population probability law](hyp:P), let [a nonempty measurable score class](hyp:g,hg)
have [absolute values at most a nonnegative constant B](hyp:hB,hbound),
be [at most one](hyp:hupper),
and be [centered](hyp:hmean), with [second moments bounded by a positive proxy r](hyp:hr,hsecond).
For [a positive sample size n](hyp:hn), assume [canonical measurability of the full sum
supremum](hyp:hFull) and [each leave-one-out sum supremum](hyp:hDeleted). Writing Z for the
full, unnormalized sum supremum, [the probability that
Z > E Z + √(2(nr + 2 E Z)x) + x/3 is at most exp(−x)](goal), under the iid product law,
for [every positive confidence parameter x](hyp:hx).

Chernoff inversion of the preceding moment generating function bound, with v = nr + 2 E Z,
q = √(2vx), d = v + q/3 and tilt q/d.
-/
theorem empiricalSupremumSum_bousquet_tail {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    [Nonempty ι] (P : Measure 𝒳) [IsProbabilityMeasure P]
    (g : ι → 𝒳 → ℝ) (hg : ∀ i, Measurable (g i))
    {B r : ℝ} (hB : 0 ≤ B) (hbound : ∀ i z, |g i z| ≤ B)
    (hupper : ∀ i z, g i z ≤ 1) (hmean : ∀ i, ∫ z, g i z ∂P = 0)
    (hr : 0 < r) (hsecond : ∀ i, (∫ z, (g i z) ^ 2 ∂P) ≤ r)
    {n : ℕ} (hn : 0 < n)
    (hFull : Measurable (empiricalSupremumSum g n Finset.univ))
    (hDeleted : ∀ j : Fin n,
      Measurable (empiricalSupremumSum g n (Finset.univ.erase j)))
    {x : ℝ} (hx : 0 < x) :
    (Measure.pi (fun _ : Fin n => P)).real {s |
      empiricalSupremumSum g n Finset.univ s >
        (∫ t, empiricalSupremumSum g n Finset.univ t
          ∂Measure.pi (fun _ : Fin n => P)) +
        Real.sqrt (2 * ((n : ℝ) * r + 2 *
          ∫ t, empiricalSupremumSum g n Finset.univ t
            ∂Measure.pi (fun _ : Fin n => P)) * x) + x / 3} ≤ Real.exp (-x) := by
  let μ : Measure (Fin n → 𝒳) := Measure.pi (fun _ : Fin n => P)
  let Z := empiricalSupremumSum g n Finset.univ
  let m : ℝ := ∫ s, Z s ∂μ
  let v : ℝ := (n : ℝ) * r + 2 * m
  have hm : 0 ≤ m := integral_empiricalSupremumSum_nonneg P g hg hbound hmean n hFull
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hv : 0 < v := by dsimp [v]; positivity
  let q : ℝ := Real.sqrt (2 * v * x)
  have hq : 0 < q := Real.sqrt_pos.2 (by positivity)
  have hq2 : q ^ 2 = 2 * v * x := Real.sq_sqrt (by positivity)
  let d : ℝ := v + q / 3
  have hd : 0 < d := by dsimp [d]; positivity
  let lam : ℝ := q / d
  have hlam : 0 ≤ lam := by dsimp [lam]; positivity
  have hlam3 : lam < 3 := by
    dsimp [lam]
    apply (div_lt_iff₀ hd).2
    dsimp [d]
    linarith
  have hExp : Integrable (fun s => Real.exp (lam * (Z s - m))) μ := by
    have hZI := Causalean.Estimation.Efficiency.tilt_exp_integrable (P := μ)
      (t := lam) hFull
      (fun s => by simpa using abs_empiricalSupremumSum_le g hbound n Finset.univ s)
    have hi := hZI.mul_const (Real.exp (-lam * m))
    convert hi using 1
    funext s
    rw [← Real.exp_add]
    congr 1
    ring
  have hMgf : mgf (fun s => Z s - m) μ lam ≤
      Real.exp (v * lam ^ 2 / (2 * (1 - lam / 3))) :=
    empiricalSupremumSum_mgf_le P g hg hB hbound hupper hmean hr.le hsecond
      n hFull hDeleted hlam hlam3
  have hExponent : -lam * (q + x / 3) +
      v * lam ^ 2 / (2 * (1 - lam / 3)) = -x := by
    have hpole : 1 - lam / 3 = v / d := by
      dsimp [lam, d]
      field_simp
      ring
    rw [hpole]
    dsimp [lam]
    field_simp [hd.ne', hv.ne']
    dsimp [d]
    nlinarith [hq2]
  change μ.real {s | Z s > m + q + x / 3} ≤ Real.exp (-x)
  calc
    _ ≤ μ.real {s | q + x / 3 ≤ Z s - m} := by
      refine measureReal_mono ?_ (by dsimp [μ]; finiteness)
      intro s hs
      dsimp at hs ⊢
      linarith
    _ ≤ Real.exp (-lam * (q + x / 3)) * mgf (fun s => Z s - m) μ lam :=
      measure_ge_le_exp_mul_mgf (q + x / 3) hlam hExp
    _ ≤ Real.exp (-lam * (q + x / 3)) *
        Real.exp (v * lam ^ 2 / (2 * (1 - lam / 3))) :=
      mul_le_mul_of_nonneg_left hMgf (Real.exp_pos _).le
    _ = Real.exp (-x) := by rw [← Real.exp_add, hExponent]

end Toolkit.Foundations.Probability.Concentration
