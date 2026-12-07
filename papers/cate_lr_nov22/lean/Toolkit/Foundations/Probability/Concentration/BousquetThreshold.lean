module

public import Batteries.Logic
public import Causalean.Stat.Concentration.EntropyMethod.Bousquet
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.GroupWithZero.NeZero
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.NeZero
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Ring.Unbundled.Basic
public import Mathlib.Algebra.Order.Sub.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Nat.Cast.Basic
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Lattice
public import Mathlib.Order.SetNotation
public import Mathlib.Tactic.CancelDenoms.Core
public import Mathlib.Tactic.FieldSimp.Lemmas
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.Linarith.Preprocessing
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.NatFactorial
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.UniformSpace.Defs

/-!
# Scalar steps for sharp empirical-process concentration

The Bennett-to-Bernstein remainder bound exp(t) − t − 1 ≤ t²/(2(1 − t/3)) for `0 ≤ t < 3`,
and the deterministic comparison that turns Bousquet's threshold into the
Bartlett–Bousquet–Mendelson form with a positive tuning parameter α, together with its
infimum over α. The infimum is indexed by the subtype of positive reals: nested real infima
over a proposition would introduce unwanted empty-index default values.
-/

public section

open Causalean.Stat.Concentration.EntropyMethod

namespace Toolkit.Foundations.Probability.Concentration

/-- At [a nonnegative tilt t](hyp:ht) [below three](hyp:ht3),
[exp(t) − t − 1 is at most t² / (2(1 − t/3))](goal).

The proof compares the exponential series with a geometric series of ratio t/3, using the
factorial bound k! ≥ 2 · 3^(k−2) for k ≥ 2.
-/
theorem bennett_remainder_le {t : ℝ} (ht : 0 ≤ t) (ht3 : t < 3) :
    blmPhi t ≤ t ^ 2 / (2 * (1 - t / 3)) := by
  have hdenpos : 0 < 1 - t / 3 := by linarith
  have hratio : |t / 3| < 1 := by
    rw [abs_of_nonneg (div_nonneg ht (by norm_num))]
    linarith
  have hgeom : Summable (fun j : ℕ => t ^ 2 / 2 * (t / 3) ^ j) :=
    (summable_geometric_of_abs_lt_one hratio).mul_left _
  have hterm (j : ℕ) :
      t ^ (j + 2) / ((j + 2).factorial : ℝ) ≤ t ^ 2 / 2 * (t / 3) ^ j := by
    have hfac : 2 * 3 ^ j ≤ (j + 2).factorial := by
      simpa [add_comm] using (Nat.factorial_mul_pow_le_factorial (m := 2) (n := j))
    have hfacR : (2 * 3 ^ j : ℝ) ≤ ((j + 2).factorial : ℝ) := by
      exact_mod_cast hfac
    have hden : (0 : ℝ) < ((j + 2).factorial : ℝ) := by positivity
    have hsmall : (0 : ℝ) < 2 * 3 ^ j := by positivity
    have heq : t ^ 2 / 2 * (t / 3) ^ j = t ^ (j + 2) / (2 * 3 ^ j) := by
      rw [div_pow]
      field_simp
      ring
    rw [heq]
    exact (div_le_div_iff₀ hden hsmall).2
      (mul_le_mul_of_nonneg_left hfacR (pow_nonneg ht _))
  have hexpSumm := Real.summable_pow_div_factorial t
  have htail := ((summable_nat_add_iff 2).2 hexpSumm).tsum_le_tsum hterm hgeom
  rw [tsum_mul_left, tsum_geometric_of_abs_lt_one hratio] at htail
  have htail' : (∑' j : ℕ, t ^ (j + 2) / ((j + 2).factorial : ℝ)) ≤
      t ^ 2 / (2 * (1 - t / 3)) := by
    calc
      _ ≤ t ^ 2 / 2 * (1 - t / 3)⁻¹ := htail
      _ = _ := by field_simp [ne_of_gt hdenpos]
  have hsplit := hexpSumm.sum_add_tsum_nat_add 2
  unfold blmPhi
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  change (∑' i : ℕ, t ^ i / (i.factorial : ℝ)) - t - 1 ≤ _
  rw [← hsplit]
  norm_num [Finset.sum_range_succ, Nat.factorial] at *
  linarith

/-- For [nonnegative mean, width, and variance proxy](hyp:hm,hc,hr),
[positive sample size and confidence parameter](hyp:hn,hx), and
[a positive tuning parameter α](hyp:hα),
[m + √(2(r + 2cm)x/n) + cx/(3n) is at most
(1 + α)m + √(2rx/n) + c(1/3 + 1/α)x/n](goal).

The square root of the sum is split, and √(4cmx/n) ≤ αm + cx/(αn) by the AM–GM inequality.
The comparison is pointwise and deterministic, so optimizing α later costs no probability.
-/
theorem bousquet_threshold_le {m c r x α : ℝ} {n : ℕ}
    (hm : 0 ≤ m) (hc : 0 ≤ c) (hr : 0 ≤ r) (hn : 0 < n)
    (hx : 0 < x) (hα : 0 < α) :
    m + Real.sqrt (2 * (r + 2 * c * m) * x / n) + c * x / (3 * n) ≤
      (1 + α) * m + Real.sqrt (2 * r * x / n) + c * (1 / 3 + 1 / α) * x / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : 0 ≤ c * x / (α * n) := by positivity
  have hs : 0 ≤ 2 * r * x / n := by positivity
  have hamgm : 4 * c * m * x / n ≤ (α * m + c * x / (α * n)) ^ 2 := by
    have hid : 4 * c * m * x / n = 4 * (α * m) * (c * x / (α * n)) := by
      field_simp
    rw [hid]
    nlinarith [sq_nonneg (α * m - c * x / (α * n))]
  have hroot : Real.sqrt (2 * (r + 2 * c * m) * x / n) ≤
      Real.sqrt (2 * r * x / n) + (α * m + c * x / (α * n)) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hsq := Real.sq_sqrt hs
    have hcross : 0 ≤ Real.sqrt (2 * r * x / n) *
        (α * m + c * x / (α * n)) := by positivity
    have hsplit : 2 * (r + 2 * c * m) * x / n =
        2 * r * x / n + 4 * c * m * x / n := by ring
    rw [hsplit]
    nlinarith
  have hid : c * (1 / 3 + 1 / α) * x / n =
      c * x / (3 * n) + c * x / (α * n) := by ring
  rw [hid]
  nlinarith

/-- If [a nonnegative mean is at most twice a complexity](hyp:hm,hmR), with
[nonnegative width and variance proxy](hyp:hc,hr) and [positive sample size and
confidence parameter](hyp:hn,hx), then
[m + √(2(r + 2cm)x/n) + cx/(3n) is at most the infimum, over α > 0, of
2(1 + α)R + √(2rx/n) + c(1/3 + 1/α)x/n](goal).

The comparison holds for each positive α separately, so it passes to the infimum on one
event; no union bound over tuning parameters is involved.
-/
theorem bousquet_threshold_le_rademacher_inf {m R c r x : ℝ} {n : ℕ}
    (hm : 0 ≤ m) (hmR : m ≤ 2 * R) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hn : 0 < n) (hx : 0 < x) :
    m + Real.sqrt (2 * (r + 2 * c * m) * x / n) + c * x / (3 * n) ≤
      ⨅ α : {α : ℝ // 0 < α},
        2 * (1 + α.val) * R + Real.sqrt (2 * r * x / n) +
          c * (1 / 3 + 1 / α.val) * x / n := by
  let α₀ : {α : ℝ // 0 < α} := ⟨1, by norm_num⟩
  let : Nonempty {α : ℝ // 0 < α} := ⟨α₀⟩
  apply le_ciInf
  intro α
  have h := bousquet_threshold_le hm hc hr hn hx α.property
  have hm' : (1 + α.val) * m ≤ 2 * (1 + α.val) * R := by
    have hmul := mul_le_mul_of_nonneg_left hmR (by linarith [α.property] :
      0 ≤ 1 + α.val)
    nlinarith
  exact h.trans (by gcongr)

end Toolkit.Foundations.Probability.Concentration
