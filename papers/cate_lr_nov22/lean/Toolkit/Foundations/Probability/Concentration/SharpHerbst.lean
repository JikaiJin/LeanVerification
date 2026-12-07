module

public import Batteries.Logic
public import Causalean.Stat.Concentration.EntropyMethod.Basic
public import Causalean.Stat.Concentration.EntropyMethod.Bousquet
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
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Ring.Unbundled.Basic
public import Mathlib.Algebra.Order.Sub.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Basic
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
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.Order.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Defs
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Filter.Tendsto
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Lattice
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Order.RelClasses
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Tactic.CancelDenoms.Core
public import Mathlib.Tactic.FieldSimp.Lemmas
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Closure
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Algebra
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.NhdsWithin
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.UniformSpace.Defs

/-!
# Exact integration of the Bousquet entropy inequality

The base library's entropy inequality for empirical suprema keeps the exact
Boucheron–Lugosi–Massart coefficient (exp(−t) + t − 1)/(1 − exp(−t)/2); only its downstream
differential comparison loses constants. This module integrates that differential inequality
exactly (a sharp Herbst argument), giving the Bennett-type cumulant bound
log E exp(λZ) − λ E Z ≤ (2 E Z + 2c)(exp(λ) − λ − 1) that underlies Bousquet's sharp
constants. Entropy tensorization and deletion estimates are reused, not reproved.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
open Causalean.Stat.Concentration.EntropyMethod

namespace Toolkit.Foundations.Probability.Concentration

/-- For [a differentiable real function ψ vanishing at zero](hyp:hψ,hzero) and
[a real constant c](hyp:c), suppose
[tψ′(t) − ψ(t) ≤ (exp(−t) + t − 1)(ψ′(t) + c)/(1 − exp(−t)/2)
for every t > 0](hyp:hdiff). At [every nonnegative t](hyp:ht),
[ψ(t) − tψ′(0) ≤ 2(ψ′(0) + c)(exp(t) − t − 1)](goal).

With D(t) = 2 exp(t) − t − 2, which is positive for t > 0, the hypothesis says that
(ψ(t) + ct)/D(t) is nonincreasing on the positive half-line; its limit at zero is ψ′(0) + c.
Multiplying back gives the conclusion, avoiding the conservative replacement of the entropy
coefficient by 2t².
-/
theorem centered_le_bennett_of_differential {ψ : ℝ → ℝ} (c : ℝ)
    (hψ : Differentiable ℝ ψ) (hzero : ψ 0 = 0)
    (hdiff : ∀ t : ℝ, 0 < t →
      t * deriv ψ t - ψ t ≤
        (blmPhi (-t) / (1 - Real.exp (-t) / 2)) * (deriv ψ t + c))
    {t : ℝ} (ht : 0 ≤ t) :
    ψ t - t * deriv ψ 0 ≤ 2 * (deriv ψ 0 + c) * blmPhi t := by
  by_cases ht0 : t = 0
  · subst t
    simp [hzero, blmPhi]
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  let D : ℝ → ℝ := fun x => 2 * Real.exp x - x - 2
  have hD : ∀ x, HasDerivAt D (2 * Real.exp x - 1) x := by
    intro x
    convert (((Real.hasDerivAt_exp x).const_mul 2).sub (hasDerivAt_id x)).sub_const 2
      using 1 <;> rfl
  have hDpos : ∀ x, 0 < x → 0 < D x := by
    intro x hx
    have he := Real.add_one_le_exp x
    dsimp [D]
    linarith
  let q : ℝ → ℝ := fun x => (ψ x + c * x) / D x
  have hq : ∀ x, 0 < x → HasDerivAt q
      (((deriv ψ x + c) * D x - (ψ x + c * x) * (2 * Real.exp x - 1)) /
        (D x) ^ 2) x := by
    intro x hx
    convert (((hψ x).hasDerivAt.add ((hasDerivAt_id x).const_mul c)).div
      (hD x) (hDpos x hx).ne') using 1 <;> first | rfl | (dsimp [q]; ring)
  have hqnonpos : ∀ x, 0 < x → deriv q x ≤ 0 := by
    intro x hx
    rw [(hq x hx).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have hden : 0 < 1 - Real.exp (-x) / 2 := by
      have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hh := (hdiff x hx)
    rw [div_mul_eq_mul_div, le_div_iff₀ hden] at hh
    have hm := mul_le_mul_of_nonneg_right hh (Real.exp_pos x).le
    dsimp [blmPhi] at hm
    have hm2 : (x * deriv ψ x - ψ x) * (Real.exp x - 1 / 2) ≤
        (1 + (x - 1) * Real.exp x) * (deriv ψ x + c) := by
      convert hm using 1 <;> first | rfl | (rw [Real.exp_neg]; field_simp <;> ring)
    dsimp [D]
    nlinarith only [hm2]
  have hqdiff : DifferentiableOn ℝ q (Set.Ioi 0) := by
    intro x hx
    exact (hq x hx).differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn q (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi (𝕜 := ℝ) 0)
    · exact hqdiff.continuousOn
    · simpa using hqdiff
    · simpa using hqnonpos
  have hn : Tendsto (fun x => (ψ x + c * x) / x) (𝓝[>] (0 : ℝ))
      (𝓝 (deriv ψ 0 + c)) := by
    have hh := ((hψ 0).hasDerivAt.add ((hasDerivAt_id 0).const_mul c)).tendsto_slope_zero_right
    simpa [hzero, div_eq_inv_mul, mul_comm] using hh
  have hd : Tendsto (fun x => D x / x) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hh := (hD 0).tendsto_slope_zero_right
    simpa [D, div_eq_inv_mul, mul_comm, show (2 : ℝ) - 1 = 1 by norm_num] using hh
  have hlim : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 (deriv ψ 0 + c)) := by
    have hh := hn.div hd (by norm_num : (1 : ℝ) ≠ 0)
    simp only [div_one] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    dsimp [q]
    field_simp [ne_of_gt (show 0 < x from hx)]
  have hevent : ∀ᶠ x in 𝓝[>] (0 : ℝ), q t ≤ q x := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds htpos).filter_mono inf_le_left] with x hx hxt
    exact hanti hx htpos hxt.le
  have hle := (div_le_iff₀ (hDpos t htpos)).mp
    (show q t ≤ deriv ψ 0 + c from ge_of_tendsto hlim hevent)
  dsimp [D] at hle
  dsimp [blmPhi]
  nlinarith

/-- Under [a probability law](hyp:μ), suppose [exp(tZ) is integrable for every real t](hyp:hExp)
and, for [a real constant c](hyp:c),
[the entropy of exp(tZ) is at most
(exp(−t) + t − 1) E[exp(tZ)(Z + c)]/(1 − exp(−t)/2) for every t > 0](hyp:hEnt).
At [every nonnegative tilt λ](hyp:hlam),
[log E exp(λZ) − λ E Z ≤ (2 E Z + 2c)(exp(λ) − λ − 1)](goal).

Exponential integrability makes the cumulant generating function ψ differentiable, and the
entropy of exp(tZ) equals the moment generating function times tψ′(t) − ψ(t); the resulting
differential inequality is integrated by `centered_le_bennett_of_differential`.
-/
theorem cgf_centered_le_bennett {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Z : Ω → ℝ} (c : ℝ)
    (hExp : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * Z ω)) μ)
    (hEnt : ∀ t : ℝ, 0 < t → entropy μ (fun ω => Real.exp (t * Z ω)) ≤
      (blmPhi (-t) / (1 - Real.exp (-t) / 2)) *
        ∫ ω, Real.exp (t * Z ω) * (Z ω + c) ∂μ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    cgf Z μ lam - lam * ∫ ω, Z ω ∂μ ≤
      (2 * (∫ ω, Z ω ∂μ) + 2 * c) * blmPhi lam := by
  have hset : interior (integrableExpSet Z μ) = Set.univ := by
    rw [interior_eq_univ]
    ext t
    simpa [integrableExpSet] using hExp t
  have hdiff : Differentiable ℝ (cgf Z μ) := fun t =>
    (analyticAt_cgf (by simp [hset])).differentiableAt
  have hderiv0 : deriv (cgf Z μ) 0 = ∫ ω, Z ω ∂μ := by
    simpa using deriv_cgf_zero (X := Z) (μ := μ) (by simp [hset])
  have hdifferential : ∀ t : ℝ, 0 < t →
      t * deriv (cgf Z μ) t - cgf Z μ t ≤
        (blmPhi (-t) / (1 - Real.exp (-t) / 2)) * (deriv (cgf Z μ) t + c) := by
    intro t ht
    have hmem : t ∈ interior (integrableExpSet Z μ) := by simp [hset]
    have hMpos : 0 < mgf Z μ t := mgf_pos (hExp t)
    have hidentity : entropy μ (fun ω => Real.exp (t * Z ω)) =
        mgf Z μ t * (t * deriv (cgf Z μ) t - cgf Z μ t) := by
      rw [entropy]
      simp_rw [Real.log_exp]
      rw [show (∫ ω, Real.exp (t * Z ω) * (t * Z ω) ∂μ) =
          t * ∫ ω, Z ω * Real.exp (t * Z ω) ∂μ by
        rw [← integral_const_mul]
        congr with ω
        ring]
      rw [show (∫ ω, Real.exp (t * Z ω) ∂μ) = mgf Z μ t by rfl]
      rw [deriv_cgf hmem]
      dsimp [cgf]
      field_simp [hMpos.ne']
    have hZexp : Integrable (fun ω => Z ω * Real.exp (t * Z ω)) μ := by
      simpa using (integrable_pow_mul_exp_of_mem_interior_integrableExpSet hmem 1)
    have hweighted : (∫ ω, Real.exp (t * Z ω) * (Z ω + c) ∂μ) =
        mgf Z μ t * (deriv (cgf Z μ) t + c) := by
      calc
        _ = ∫ ω, Z ω * Real.exp (t * Z ω) + c * Real.exp (t * Z ω) ∂μ := by
          apply integral_congr_ae
          filter_upwards with ω
          ring
        _ = _ := by
          rw [integral_add hZexp ((hExp t).const_mul c), integral_const_mul,
            deriv_cgf hmem]
          dsimp [mgf] at hMpos ⊢
          field_simp [hMpos.ne']
          simp only [mul_comm]
    have hraw := hEnt t ht
    rw [hidentity, hweighted] at hraw
    exact (mul_le_mul_iff_of_pos_left hMpos).mp
      (by simpa [mul_assoc, mul_left_comm, mul_comm] using hraw)
  have hcalc := centered_le_bennett_of_differential c hdiff cgf_zero hdifferential hlam
  simpa [hderiv0, mul_add, add_mul, mul_assoc] using hcalc

end Toolkit.Foundations.Probability.Concentration
