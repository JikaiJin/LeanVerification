module

public import Batteries.Logic
public import Causalean.Stat.Concentration.EntropyMethod.Bousquet
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Action.Defs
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
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Sub.Defs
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
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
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
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Lattice
public import Mathlib.Order.RelClasses
public import Mathlib.Order.SetNotation
public import Mathlib.Tactic.CancelDenoms.Core
public import Mathlib.Tactic.FieldSimp.Lemmas
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Algebra.Monoid.Defs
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
public import Mathlib.Topology.UniformSpace.Real

/-!
# Entropy comparison for one coordinate of an arbitrary supremum

Once the remaining sample coordinates are fixed, a supremum of score sums becomes a supremum of
deterministic offsets plus the scores of one observation. This module bounds the increment
of that supremum and proves the exact Boucheron–Lugosi–Massart one-coordinate comparison for
an arbitrary measurable class. The offset supremum need not be attained. Only the increment
is assumed measurable on its coordinate space; boundedness and integrability are derived.
Deterministic approximate maximizers control the quadratic moment, so no measurable maximizer
is needed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open Causalean.Stat.Concentration.EntropyMethod

namespace Toolkit.Foundations.Probability.Concentration

/-- For [a class of scores](hyp:g), [deterministic offsets](hyp:offset), and
[one observation](hyp:x), [the supremum increment](goal) is the supremum after adding
the scores minus the supremum of the offsets. -/
noncomputable def sliceSupremumIncrement {𝒳 ι : Type*}
    (g : ι → 𝒳 → ℝ) (offset : ι → ℝ) (x : 𝒳) : ℝ :=
  (⨆ i, offset i + g i x) - ⨆ i, offset i

/-- For [a nonempty score class](hyp:g), [deterministic offsets](hyp:offset), and
[an observation](hyp:x),
if [the offsets are uniformly bounded](hyp:hoffset) and
[the scores are uniformly bounded in absolute value](hyp:hbound), then
[the absolute value of the supremum increment is at most that score bound](goal). -/
theorem abs_sliceSupremumIncrement_le {𝒳 ι : Type*} [Nonempty ι]
    (g : ι → 𝒳 → ℝ) (offset : ι → ℝ) {A B : ℝ}
    (hoffset : ∀ i, |offset i| ≤ A) (hbound : ∀ i x, |g i x| ≤ B) (x : 𝒳) :
    |sliceSupremumIncrement g offset x| ≤ B := by
  have hc : BddAbove (Set.range offset) := ⟨A, by
    rintro _ ⟨i, rfl⟩
    exact (le_abs_self _).trans (hoffset i)⟩
  have hs : BddAbove (Set.range (fun i => offset i + g i x)) := ⟨A + B, by
    rintro _ ⟨i, rfl⟩
    exact add_le_add ((le_abs_self _).trans (hoffset i))
      ((le_abs_self _).trans (hbound i x))⟩
  have hu : (⨆ i, offset i + g i x) ≤ (⨆ i, offset i) + B := by
    apply ciSup_le
    intro i
    exact add_le_add (le_ciSup hc i) (le_of_abs_le (hbound i x))
  have hl : (⨆ i, offset i) ≤ (⨆ i, offset i + g i x) + B := by
    apply ciSup_le
    intro i
    have hi := le_ciSup hs i
    have hb := neg_le_of_abs_le (hbound i x)
    linarith
  rw [sliceSupremumIncrement, abs_le]
  constructor <;> linarith

/-- For [a nonempty score class](hyp:g), [deterministic offsets](hyp:offset), and
[an observation](hyp:x),
if [the offsets are uniformly bounded](hyp:hoffset) and [each score is at most one](hyp:hupper),
then [the supremum increment is at most one](goal). -/
theorem sliceSupremumIncrement_le_one {𝒳 ι : Type*} [Nonempty ι]
    (g : ι → 𝒳 → ℝ) (offset : ι → ℝ) {A : ℝ}
    (hoffset : ∀ i, |offset i| ≤ A)
    (hupper : ∀ i x, g i x ≤ 1) (x : 𝒳) :
    sliceSupremumIncrement g offset x ≤ 1 := by
  have hc : BddAbove (Set.range offset) := ⟨A, by
    rintro _ ⟨i, rfl⟩
    exact (le_abs_self _).trans (hoffset i)⟩
  have hu : (⨆ i, offset i + g i x) ≤ (⨆ i, offset i) + 1 := by
    apply ciSup_le
    intro i
    exact add_le_add (le_ciSup hc i) (hupper i x)
  dsimp [sliceSupremumIncrement]
  linarith

/-- For [a nonempty score class](hyp:g) and [deterministic offsets](hyp:offset), under
[a probability law](hyp:P), [uniformly bounded offsets](hyp:hoffset), and
[measurable bounded centered scores](hyp:hg,hbound,hmean), if
[the canonical increment is measurable](hyp:hDelta), then
[its expectation is nonnegative](goal). -/
theorem integral_sliceSupremumIncrement_nonneg {𝒳 ι : Type*}
    [MeasurableSpace 𝒳] [Nonempty ι] (P : Measure 𝒳) [IsProbabilityMeasure P]
    (g : ι → 𝒳 → ℝ) (offset : ι → ℝ) {A B : ℝ}
    (hoffset : ∀ i, |offset i| ≤ A) (hg : ∀ i, Measurable (g i))
    (hbound : ∀ i x, |g i x| ≤ B) (hmean : ∀ i, ∫ x, g i x ∂P = 0)
    (hDelta : Measurable (sliceSupremumIncrement g offset)) :
    0 ≤ ∫ x, sliceSupremumIncrement g offset x ∂P := by
  have hInt : Integrable (sliceSupremumIncrement g offset) P := by
    apply Integrable.mono' (integrable_const B) hDelta.aestronglyMeasurable
    filter_upwards with x
    simpa [Real.norm_eq_abs] using abs_sliceSupremumIncrement_le g offset hoffset hbound x
  have hi : ∀ i, offset i - (⨆ j, offset j) ≤
      ∫ x, sliceSupremumIncrement g offset x ∂P := by
    intro i
    have hgInt : Integrable (g i) P := by
      apply Integrable.mono' (integrable_const B) (hg i).aestronglyMeasurable
      filter_upwards with x
      simpa [Real.norm_eq_abs] using hbound i x
    have hle : ∀ x, offset i - (⨆ j, offset j) + g i x ≤
        sliceSupremumIncrement g offset x := by
      intro x
      have hs : BddAbove (Set.range (fun j => offset j + g j x)) := ⟨A + B, by
        rintro _ ⟨j, rfl⟩
        exact add_le_add ((le_abs_self _).trans (hoffset j))
          ((le_abs_self _).trans (hbound j x))⟩
      have hh := le_ciSup hs i
      dsimp [sliceSupremumIncrement]
      linarith
    have hh := integral_mono ((integrable_const _).add hgInt) hInt hle
    change (∫ x, (offset i - (⨆ j, offset j)) + g i x ∂P) ≤ _ at hh
    rw [integral_add (integrable_const _) hgInt, integral_const, hmean i] at hh
    simpa using hh
  have hh : (⨆ i, offset i) ≤ (⨆ i, offset i) +
      ∫ x, sliceSupremumIncrement g offset x ∂P := by
    apply ciSup_le
    intro i
    linarith [hi i]
  linarith

/-- For [a nonempty score class](hyp:g) and [deterministic offsets](hyp:offset), under
[a probability law](hyp:P), [uniformly bounded offsets](hyp:hoffset), and
[measurable centered scores](hyp:hg,hmean) that are
[bounded in absolute value](hyp:hbound), [at most one](hyp:hupper), and have
[second moments at most a nonnegative proxy r](hyp:hr,hsecond), suppose
[the canonical supremum increment is measurable](hyp:hDelta). At
[a nonnegative exponential tilt λ](hyp:hlam), writing C for the supremum of the offsets
and Δ for the supremum increment,
[E[exp(λ(C + Δ))(exp(−λΔ) + λΔ − 1)] is at most
(exp(−λ) + λ − 1) E[exp(λ(C + Δ))(Δ + r/2)]/(1 − exp(−λ)/2)](goal).

A deterministic epsilon maximizer of the offset supremum yields a score below the increment
plus epsilon. The increment's quadratic cost Δ²/2 − Δ is at most that score's cost plus a
uniform constant times epsilon; integrating and letting the error vanish gives the quadratic
moment bound used in the scalar Boucheron–Lugosi–Massart argument. The exact exponential
coefficient stays fixed; no limiting exponential integrals or measurable maximizer are needed.
-/
theorem sliceSupremum_phi_cost_le {𝒳 ι : Type*} [MeasurableSpace 𝒳] [Nonempty ι]
    (P : Measure 𝒳) [IsProbabilityMeasure P]
    (g : ι → 𝒳 → ℝ) (offset : ι → ℝ) {A B r lam : ℝ}
    (hoffset : ∀ i, |offset i| ≤ A) (hg : ∀ i, Measurable (g i))
    (hbound : ∀ i x, |g i x| ≤ B) (hupper : ∀ i x, g i x ≤ 1)
    (hmean : ∀ i, ∫ x, g i x ∂P = 0)
    (hr : 0 ≤ r) (hsecond : ∀ i, (∫ x, (g i x) ^ 2 ∂P) ≤ r)
    (hDelta : Measurable (sliceSupremumIncrement g offset)) (hlam : 0 ≤ lam) :
    (∫ x, Real.exp (lam * ((⨆ i, offset i) + sliceSupremumIncrement g offset x)) *
        blmPhi (-lam * sliceSupremumIncrement g offset x) ∂P) ≤
      (blmPhi (-lam) / (1 - Real.exp (-lam) / 2)) *
        ∫ x, Real.exp (lam * ((⨆ i, offset i) + sliceSupremumIncrement g offset x)) *
          (sliceSupremumIncrement g offset x + r / 2) ∂P := by
  classical
  rcases eq_or_lt_of_le hlam with rfl | hlam
  · simp [blmPhi]
  let zi := ⨆ i, offset i
  let Delta := sliceSupremumIncrement g offset
  let CDelta := max B 1
  let CZ := |zi| + CDelta
  have hC : 0 ≤ CDelta := by
    dsimp [CDelta]
    linarith [le_max_right B 1]
  have boundedInt {f : 𝒳 → ℝ} {C : ℝ} (hf : Measurable f)
      (hb : ∀ x, |f x| ≤ C) : Integrable f P := by
    apply Integrable.mono' (integrable_const C) hf.aestronglyMeasurable
    filter_upwards with x
    simpa [Real.norm_eq_abs] using hb x
  have hDeltaMeas : Measurable Delta := hDelta
  have hDeltaBound : ∀ x, |Delta x| ≤ CDelta := fun x =>
    (abs_sliceSupremumIncrement_le g offset hoffset hbound x).trans (le_max_left B 1)
  have hDeltaInt : Integrable Delta P := boundedInt hDeltaMeas hDeltaBound
  have hDeltaSq : Integrable (fun x => Delta x ^ 2) P := by
    apply boundedInt (C := CDelta ^ 2) (hDeltaMeas.pow_const 2)
    intro x
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hDeltaBound x) 2
  have hDeltaUpper : ∀ᵐ x ∂P, Delta x ≤ 1 :=
    ae_of_all _ (sliceSupremumIncrement_le_one g offset hoffset hupper)
  have hDeltaMean : 0 ≤ ∫ x, Delta x ∂P :=
    integral_sliceSupremumIncrement_nonneg P g offset hoffset hg hbound hmean hDelta
  let q : 𝒳 → ℝ := fun x => Delta x ^ 2 / 2 - Delta x
  have hq : Integrable q P := (hDeltaSq.div_const 2).sub hDeltaInt
  -- A deterministic approximate offset maximizer controls the quadratic moment.
  -- The error is uniform in x and vanishes before the exponential comparison.
  have hqBound : (∫ x, q x ∂P) ≤ r / 2 := by
    apply le_of_forall_pos_le_add
    intro eps heps
    let eta := eps / (CDelta + 1)
    have hCp : 0 < CDelta + 1 := by linarith
    have heta : 0 < eta := div_pos heps hCp
    obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup (f := offset)
      (show zi - eta < zi by linarith)
    have hLower (x : 𝒳) : g i x ≤ Delta x + eta := by
      have hs : BddAbove (Set.range (fun j => offset j + g j x)) := ⟨A + B, by
        rintro _ ⟨j, rfl⟩
        exact add_le_add ((le_abs_self _).trans (hoffset j))
          ((le_abs_self _).trans (hbound j x))⟩
      have hh := le_ciSup hs i
      dsimp [Delta, sliceSupremumIncrement, zi] at *
      linarith
    have hgi : Integrable (g i) P := boundedInt (hg i) (hbound i)
    have hgiSq : Integrable (fun x => (g i x) ^ 2) P := by
      apply boundedInt ((hg i).pow_const 2) (C := CDelta ^ 2)
      intro x
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((hbound i x).trans (le_max_left B 1)) 2
    have hPoint (x : 𝒳) : q x ≤ (g i x) ^ 2 / 2 - g i x + eta * (CDelta + 1) := by
      have hd := sliceSupremumIncrement_le_one g offset hoffset hupper x
      have hy := hupper i x
      have hdlo := neg_le_of_abs_le (hDeltaBound x)
      have hylo := neg_le_of_abs_le ((hbound i x).trans (le_max_left B 1))
      have hf0 : 0 ≤ 1 - (Delta x + g i x) / 2 := by linarith
      have hf1 : 1 - (Delta x + g i x) / 2 ≤ CDelta + 1 := by linarith
      have hm := mul_le_mul_of_nonneg_right (hLower x) hf0
      have hm' := mul_le_mul_of_nonneg_left hf1 heta.le
      dsimp [q]
      nlinarith
    have hgiCost : Integrable (fun x => (g i x) ^ 2 / 2 - g i x) P :=
      (hgiSq.div_const 2).sub hgi
    have hint := integral_mono hq
      (hgiCost.add (integrable_const (eta * (CDelta + 1)))) hPoint
    change (∫ x, q x ∂P) ≤
      (∫ x, (g i x) ^ 2 / 2 - g i x + eta * (CDelta + 1) ∂P) at hint
    have hright : (∫ x, (g i x) ^ 2 / 2 - g i x + eta * (CDelta + 1) ∂P) =
        (∫ x, (g i x) ^ 2 ∂P) / 2 + eps := by
      rw [integral_add hgiCost (integrable_const _),
        integral_sub (hgiSq.div_const 2) hgi, integral_div, hmean i, integral_const]
      simp only [probReal_univ, one_smul, sub_zero]
      dsimp [eta]
      rw [div_mul_cancel₀ _ hCp.ne']
    rw [hright] at hint
    linarith [hsecond i]
  have hZBound (x : 𝒳) : |zi + Delta x| ≤ CZ :=
    (abs_add_le _ _).trans (add_le_add (le_refl |zi|) (hDeltaBound x))
  have hExpMeas : Measurable (fun x => Real.exp (lam * (zi + Delta x))) := by
    fun_prop
  have hExp : Integrable (fun x => Real.exp (lam * (zi + Delta x))) P := by
    apply boundedInt (C := Real.exp (|lam| * CZ)) hExpMeas
    intro x
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc
      lam * (zi + Delta x) ≤ |lam * (zi + Delta x)| := le_abs_self _
      _ = |lam| * |zi + Delta x| := abs_mul _ _
      _ ≤ |lam| * CZ := mul_le_mul_of_nonneg_left (hZBound x) (abs_nonneg lam)
  have hExpDelta : Integrable (fun x => Real.exp (lam * (zi + Delta x)) * Delta x) P := by
    apply boundedInt
      (C := Real.exp (|lam| * CZ) * CDelta) (hExpMeas.mul hDeltaMeas)
    intro x
    change |Real.exp (lam * (zi + Delta x)) * Delta x| ≤ _
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have he : Real.exp (lam * (zi + Delta x)) ≤ Real.exp (|lam| * CZ) := by
      apply Real.exp_le_exp.mpr
      calc
        lam * (zi + Delta x) ≤ |lam * (zi + Delta x)| := le_abs_self _
        _ = |lam| * |zi + Delta x| := abs_mul _ _
        _ ≤ |lam| * CZ := mul_le_mul_of_nonneg_left (hZBound x) (abs_nonneg lam)
    exact mul_le_mul he (hDeltaBound x) (abs_nonneg _) (Real.exp_pos _).le
  have hPhiMeas : Measurable (fun x =>
      Real.exp (lam * (zi + Delta x)) * blmPhi (-lam * Delta x)) := by
    dsimp [blmPhi]
    fun_prop
  have hPhi : Integrable (fun x =>
      Real.exp (lam * (zi + Delta x)) * blmPhi (-lam * Delta x)) P := by
    apply boundedInt
      (C := Real.exp (|lam| * CZ) *
        (Real.exp (|lam| * CDelta) + |lam| * CDelta + 1)) hPhiMeas
    intro x
    let E := Real.exp (|lam| * CZ)
    let PhiBound := Real.exp (|lam| * CDelta) + |lam| * CDelta + 1
    have he : Real.exp (lam * (zi + Delta x)) ≤ E := by
      apply Real.exp_le_exp.mpr
      exact (show lam * (zi + Delta x) ≤ |lam| * CZ by
        calc
          _ ≤ |lam * (zi + Delta x)| := le_abs_self _
          _ = |lam| * |zi + Delta x| := abs_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (hZBound x) (abs_nonneg lam))
    have harg : |-lam * Delta x| ≤ |lam| * CDelta := by
      rw [abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left (hDeltaBound x) (abs_nonneg lam)
    have hphi : |blmPhi (-lam * Delta x)| ≤ PhiBound := by
      dsimp [blmPhi, PhiBound]
      calc
        |Real.exp (-lam * Delta x) - (-lam * Delta x) - 1| ≤
            |Real.exp (-lam * Delta x) - (-lam * Delta x)| + |(1 : ℝ)| :=
          abs_sub _ _
        _ ≤ (|Real.exp (-lam * Delta x)| + |-lam * Delta x|) + 1 := by
          simpa using add_le_add_right
            (abs_sub (Real.exp (-lam * Delta x)) (-lam * Delta x)) 1
        _ = Real.exp (-lam * Delta x) + |-lam * Delta x| + 1 := by
          rw [abs_of_pos (Real.exp_pos _)]
        _ ≤ Real.exp (|lam| * CDelta) + |lam| * CDelta + 1 := by
          simpa [add_comm, add_left_comm, add_assoc] using add_le_add_right (add_le_add
            (Real.exp_le_exp.mpr (le_trans (le_abs_self _) harg)) harg) 1
    change |Real.exp (lam * (zi + Delta x)) * blmPhi (-lam * Delta x)| ≤ _
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul he hphi (abs_nonneg _) (Real.exp_pos _).le
  let den := 1 - Real.exp (-lam) / 2
  let theta := blmPhi (-lam) / den
  have hden : 0 < den := by
    have he : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hlam)
    dsimp [den]
    linarith
  have hPhiLam : 0 < blmPhi (-lam) := by
    have h := Real.add_one_lt_exp (neg_ne_zero.mpr hlam.ne')
    dsimp [blmPhi]
    linarith
  have htheta : 0 ≤ theta := (div_pos hPhiLam hden).le
  have hExpOnly : MeasureTheory.Integrable
      (fun omega => Real.exp (lam * Delta omega)) P := by
    have h := hExp.const_mul (Real.exp (-lam * zi))
    convert h using 1
    funext omega
    rw [← Real.exp_add]
    congr 1
    ring
  have hExpMean : 1 ≤ ∫ omega, Real.exp (lam * Delta omega) ∂P := by
    have hLinear : MeasureTheory.Integrable
        (fun omega => 1 + lam * Delta omega) P :=
      MeasureTheory.integrable_const 1 |>.add (hDeltaInt.const_mul lam)
    have hMono := MeasureTheory.integral_mono hLinear hExpOnly
      (fun omega => by simpa [add_comm] using Real.add_one_le_exp (lam * Delta omega))
    have hLinearIntegral : (∫ omega, 1 + lam * Delta omega ∂P) =
        1 + lam * ∫ omega, Delta omega ∂P := by
      integral_linearity
      simp
    rw [hLinearIntegral] at hMono
    nlinarith [mul_nonneg hlam.le hDeltaMean]
  have hExpFactor :
      (∫ omega, Real.exp (lam * (zi + Delta omega)) ∂P) =
        Real.exp (lam * zi) * ∫ omega, Real.exp (lam * Delta omega) ∂P := by
    rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with omega
    rw [← Real.exp_add]
    congr 1
    ring
  have hZiExp : Real.exp (lam * zi) ≤
      ∫ omega, Real.exp (lam * (zi + Delta omega)) ∂P := by
    rw [hExpFactor]
    simpa using mul_le_mul_of_nonneg_left hExpMean (Real.exp_pos (lam * zi)).le
  have hPoint : (fun omega => Real.exp (lam * (zi + Delta omega)) *
      blmPhi (-lam * Delta omega)) ≤ᵐ[P] fun omega =>
        theta * (Real.exp (lam * (zi + Delta omega)) * Delta omega +
          Real.exp (lam * zi) * q omega) := by
    filter_upwards [hDeltaUpper] with omega hUpper
    have hRatio := blm_phi_signed_increment_le
      (beta := (1 / 2 : ℝ)) (lam := lam) (x := Delta omega)
      (by norm_num) hlam.le hUpper
    have hBase : blmPhi (-lam * Delta omega) ≤
        theta * (Delta omega + q omega * Real.exp (-lam * Delta omega)) := by
      have hRaw := (div_le_iff₀ hPhiLam).mp hRatio
      calc
        blmPhi (-lam * Delta omega) ≤
            ((Delta omega + ((1 / 2 : ℝ) * Delta omega ^ 2 - Delta omega) *
              Real.exp (-lam * Delta omega)) /
                (1 + ((1 / 2 : ℝ) - 1) * Real.exp (-lam))) * blmPhi (-lam) := hRaw
        _ = theta * (Delta omega + q omega * Real.exp (-lam * Delta omega)) := by
          dsimp [theta, den, q]
          field_simp [hden.ne']
          ring
    have hMul := mul_le_mul_of_nonneg_left hBase
      (Real.exp_pos (lam * (zi + Delta omega))).le
    calc
      Real.exp (lam * (zi + Delta omega)) * blmPhi (-lam * Delta omega) ≤
          Real.exp (lam * (zi + Delta omega)) *
            (theta * (Delta omega + q omega * Real.exp (-lam * Delta omega))) := hMul
      _ = theta * (Real.exp (lam * (zi + Delta omega)) * Delta omega +
          Real.exp (lam * zi) * q omega) := by
        have hcancel : Real.exp (lam * (zi + Delta omega)) *
            Real.exp (-lam * Delta omega) = Real.exp (lam * zi) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc
          Real.exp (lam * (zi + Delta omega)) *
              (theta * (Delta omega + q omega * Real.exp (-lam * Delta omega))) =
              theta * (Real.exp (lam * (zi + Delta omega)) * Delta omega +
                (Real.exp (lam * (zi + Delta omega)) *
                  Real.exp (-lam * Delta omega)) * q omega) := by ring
          _ = _ := by rw [hcancel]
  have hMidInt : MeasureTheory.Integrable (fun omega =>
      theta * (Real.exp (lam * (zi + Delta omega)) * Delta omega +
        Real.exp (lam * zi) * q omega)) P :=
    (hExpDelta.add (hq.const_mul (Real.exp (lam * zi)))).const_mul theta
  have hIntegrated := MeasureTheory.integral_mono_ae hPhi hMidInt hPoint
  have hMidIntegral :
      (∫ omega, theta * (Real.exp (lam * (zi + Delta omega)) * Delta omega +
          Real.exp (lam * zi) * q omega) ∂P) =
        theta * ((∫ omega, Real.exp (lam * (zi + Delta omega)) * Delta omega ∂P) +
          Real.exp (lam * zi) * ∫ omega, q omega ∂P) := by
    integral_linearity
  rw [hMidIntegral] at hIntegrated
  have hQTerm : Real.exp (lam * zi) * (∫ omega, q omega ∂P) ≤
      r / 2 * ∫ omega, Real.exp (lam * (zi + Delta omega)) ∂P := by
    calc
      Real.exp (lam * zi) * (∫ omega, q omega ∂P) ≤
          Real.exp (lam * zi) * (r / 2) :=
        mul_le_mul_of_nonneg_left hqBound (Real.exp_pos _).le
      _ ≤ r / 2 * ∫ omega, Real.exp (lam * (zi + Delta omega)) ∂P := by
        rw [mul_comm (Real.exp (lam * zi))]
        exact mul_le_mul_of_nonneg_left hZiExp (div_nonneg hr (by norm_num))
  have hRightIntegral :
      (∫ omega, Real.exp (lam * (zi + Delta omega)) *
          (Delta omega + r / 2) ∂P) =
        (∫ omega, Real.exp (lam * (zi + Delta omega)) * Delta omega ∂P) +
          r / 2 * ∫ omega, Real.exp (lam * (zi + Delta omega)) ∂P := by
    calc
      _ = ∫ omega, Real.exp (lam * (zi + Delta omega)) * Delta omega +
          r / 2 * Real.exp (lam * (zi + Delta omega)) ∂P := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards with omega
            ring
      _ = _ := by
        rw [MeasureTheory.integral_add hExpDelta (hExp.const_mul (r / 2)),
          MeasureTheory.integral_const_mul]
  change _ ≤ theta * _
  rw [hRightIntegral]
  apply hIntegrated.trans
  apply mul_le_mul_of_nonneg_left _ htheta
  nlinarith [hQTerm]

end Toolkit.Foundations.Probability.Concentration
