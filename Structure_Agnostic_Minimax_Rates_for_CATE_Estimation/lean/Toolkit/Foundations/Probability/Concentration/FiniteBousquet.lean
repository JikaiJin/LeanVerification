module

public import Batteries.Logic
public import Causalean.Stat.Concentration.EntropyMethod.Basic
public import Causalean.Stat.Concentration.EntropyMethod.Bousquet
public import Causalean.Stat.Concentration.EntropyMethod.FiniteEmpiricalBousquet
public import Causalean.Stat.Concentration.EntropyMethod.FiniteEmpiricalEntropy
public import Causalean.Stat.Concentration.EntropyMethod.FiniteEmpiricalSupremum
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
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Defs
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
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ENNReal.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.FunLike.Basic
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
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
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Defs
public import Toolkit.Foundations.Probability.Concentration.BousquetThreshold
public import Toolkit.Foundations.Probability.Concentration.SharpHerbst

/-!
# Sharp Bousquet concentration for finite classes

For a finite class of bounded centered scores, Bousquet's inequality with its sharp constants,
stated for the base library's `finiteEmpiricalSupremum`. The base library supplies the finite
supremum, its exponential integrability, and the exact entropy bound (its own tail bound has
looser constants); the new steps are the exact integration of the entropy inequality and the
sharp Chernoff inversion. No measurability assumption on the supremum is needed.
-/

public section

open MeasureTheory ProbabilityTheory
open Causalean.Stat.Concentration.EntropyMethod

namespace Toolkit.Foundations.Probability.Concentration

/-- For [an iid population probability law](hyp:P) and [a finite nonempty class of
measurable scores](hyp:g,hg), suppose [the scores have absolute values at most a nonnegative
constant B](hyp:hB,hbound),
[bounded above by one](hyp:hupper), [centered](hyp:hmean), and [have second moments at most a
nonnegative variance proxy r](hyp:hr,hsecond). For [a sample size n](hyp:n), let Z be
the supremum of the unnormalized score sums. At [a nonnegative tilt λ below three](hyp:hlam,hlam3),
[E exp(λ(Z − E Z)) ≤ exp((nr + 2 E Z)λ²/(2(1 − λ/3)))](goal), with expectations
under the canonical iid product law.

Combines `entropy_exp_finiteEmpiricalSupremum_le`, `cgf_centered_le_bennett` and
`bennett_remainder_le`. The variance proxy is nr + 2 E Z; the pole is at λ = 3.
-/
theorem finiteEmpiricalSupremum_mgf_le {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    [Fintype ι] [Nonempty ι] (P : Measure 𝒳) [IsProbabilityMeasure P]
    (g : ι → 𝒳 → ℝ) (hg : ∀ i, Measurable (g i))
    {B r : ℝ} (hB : 0 ≤ B) (hbound : ∀ i z, |g i z| ≤ B)
    (hupper : ∀ i z, g i z ≤ 1) (hmean : ∀ i, ∫ z, g i z ∂P = 0)
    (hr : 0 ≤ r) (hsecond : ∀ i, (∫ z, (g i z) ^ 2 ∂P) ≤ r)
    (n : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) (hlam3 : lam < 3) :
    mgf (fun s => finiteEmpiricalSupremum ι g n (fun _ => 0) s -
        ∫ t, finiteEmpiricalSupremum ι g n (fun _ => 0) t
          ∂Measure.pi (fun _ : Fin n => P))
      (Measure.pi (fun _ : Fin n => P)) lam ≤
      Real.exp (((n : ℝ) * r + 2 *
        ∫ s, finiteEmpiricalSupremum ι g n (fun _ => 0) s
          ∂Measure.pi (fun _ : Fin n => P)) * lam ^ 2 / (2 * (1 - lam / 3))) := by
  let μ : Measure (Fin n → 𝒳) := Measure.pi (fun _ : Fin n => P)
  let Z := finiteEmpiricalSupremum ι g n (fun _ => 0)
  have hExp : ∀ t : ℝ, Integrable (fun s => Real.exp (t * Z s)) μ := by
    intro t
    exact integrable_exp_finiteEmpiricalSupremum P g hg hbound n t
  have hEnt : ∀ t : ℝ, 0 < t →
      entropy μ (fun s => Real.exp (t * Z s)) ≤
        (blmPhi (-t) / (1 - Real.exp (-t) / 2)) *
          ∫ s, Real.exp (t * Z s) * (Z s + (n : ℝ) * r / 2) ∂μ := by
    intro t ht
    exact entropy_exp_finiteEmpiricalSupremum_le P g hg hB hbound hupper hmean
      hr hsecond ht.le n
  have hMean : 0 ≤ ∫ s, Z s ∂μ :=
    integral_finiteEmpiricalSupremum_nonneg P g hg hbound hmean n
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

/-- For [an iid population probability law](hyp:P) and [a finite nonempty class of
measurable scores](hyp:g,hg), suppose [the scores have absolute values at most a nonnegative
constant B](hyp:hB,hbound),
[bounded above by one](hyp:hupper), [centered](hyp:hmean), and [have second moments at most
a positive variance proxy r](hyp:hr,hsecond). For [a positive sample size n](hyp:hn) and
[positive confidence parameter x](hyp:hx), let Z be the supremum of the unnormalized
score sums. Then [the probability that Z > E Z + √(2(nr + 2 E Z)x) + x/3 is at most
exp(−x)](goal), under the canonical iid product law.

Chernoff's inequality with the sharp moment generating function bound at tilt
λ = √(2x/v)/(1 + √(2x/v)/3), where v = nr + 2 E Z > 0.
-/
theorem finiteEmpiricalSupremum_bousquet_tail {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    [Fintype ι] [Nonempty ι] (P : Measure 𝒳) [IsProbabilityMeasure P]
    (g : ι → 𝒳 → ℝ) (hg : ∀ i, Measurable (g i))
    {B r : ℝ} (hB : 0 ≤ B) (hbound : ∀ i z, |g i z| ≤ B)
    (hupper : ∀ i z, g i z ≤ 1) (hmean : ∀ i, ∫ z, g i z ∂P = 0)
    (hr : 0 < r) (hsecond : ∀ i, (∫ z, (g i z) ^ 2 ∂P) ≤ r)
    {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    (Measure.pi (fun _ : Fin n => P)).real {s |
      finiteEmpiricalSupremum ι g n (fun _ => 0) s >
        (∫ t, finiteEmpiricalSupremum ι g n (fun _ => 0) t
          ∂Measure.pi (fun _ : Fin n => P)) +
        Real.sqrt (2 * ((n : ℝ) * r + 2 *
          ∫ t, finiteEmpiricalSupremum ι g n (fun _ => 0) t
            ∂Measure.pi (fun _ : Fin n => P)) * x) + x / 3} ≤ Real.exp (-x) := by
  let μ : Measure (Fin n → 𝒳) := Measure.pi (fun _ : Fin n => P)
  let Z := finiteEmpiricalSupremum ι g n (fun _ => 0)
  let m : ℝ := ∫ s, Z s ∂μ
  let v : ℝ := (n : ℝ) * r + 2 * m
  have hm : 0 ≤ m :=
    integral_finiteEmpiricalSupremum_nonneg P g hg hbound hmean n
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
    have hi := (integrable_exp_finiteEmpiricalSupremum P g hg hbound n lam).mul_const
      (Real.exp (-lam * m))
    convert hi using 1
    funext s
    rw [← Real.exp_add]
    congr 1
    ring
  have hMgf : mgf (fun s => Z s - m) μ lam ≤
      Real.exp (v * lam ^ 2 / (2 * (1 - lam / 3))) :=
    finiteEmpiricalSupremum_mgf_le P g hg hB hbound hupper hmean hr.le hsecond
      n hlam hlam3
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
        Real.exp (v * lam ^ 2 / (2 * (1 - lam / 3))) := by
      exact mul_le_mul_of_nonneg_left hMgf (Real.exp_pos _).le
    _ = Real.exp (-x) := by rw [← Real.exp_add, hExponent]

end Toolkit.Foundations.Probability.Concentration
