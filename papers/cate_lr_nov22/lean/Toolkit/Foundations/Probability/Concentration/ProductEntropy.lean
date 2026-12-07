module

public import Batteries.Logic
public import Causalean.Estimation.Efficiency.ExponentialTilt
public import Causalean.Stat.Concentration.EntropyMethod.Basic
public import Causalean.Stat.Concentration.EntropyMethod.BoundedRegularity
public import Causalean.Stat.Concentration.EntropyMethod.Bousquet
public import Causalean.Stat.Concentration.EntropyMethod.DeletionLogSobolev
public import Causalean.Stat.Concentration.EntropyMethod.FiniteEmpiricalSupremum
public import Causalean.Stat.Concentration.EntropyMethod.FiniteTensorization
public import Causalean.Stat.Concentration.EntropyMethod.Tensorization
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.FunLike.Basic
public import Mathlib.Data.FunLike.Equiv
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.SetLike.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Function.Basic
public import Mathlib.Logic.IsEmpty.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Lattice
public import Mathlib.Order.RelClasses
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Continuous
public import Mathlib.Topology.EMetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.UniformSpace.Defs

/-!
# Product entropy with coordinate-independent deletion comparisons

The bounded measurable-function part of the entropy method for empirical processes: under an
iid product law, the entropy of exp(λZ) is at most the sum over coordinates of the tilted
Bennett costs E[exp(λZ) φ(−λ(Z − Dⱼ))], where each comparison Dⱼ does not depend on the j-th
coordinate. The statistic and each comparison are measurable on the complete canonical product.
No supremum or variance assumption enters this layer.

The proof applies `finiteTensorizationRegularity_of_bounded_positive` to the exponential
statistic and then `entropy_pi_le_coordinateEntropySum`; the recursive coordinate entropy sum
is bounded by induction, using `entropy_exp_le_phi_comparison` on each head section and
transporting integrals by `measurePreserving_piFinSuccAbove` and Fubini. Uniform bounds give
all exponential and Bennett-cost integrability conditions.
-/

public section

open MeasureTheory
open Causalean.Stat.Concentration.EntropyMethod

namespace Toolkit.Foundations.Probability.Concentration

/-- Under [a probability law](hyp:μ), [bounded measurable statistics](hyp:hZ,hD,hZB,hDB)
have [integrable tilted deletion costs](goal) at [any real tilt](hyp:lam).
Expand the Bennett function into three integrable terms. -/
private lemma deletion_cost_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Z D : Ω → ℝ} {B : ℝ}
    (hZ : Measurable Z) (hD : Measurable D)
    (hZB : ∀ s, |Z s| ≤ B) (hDB : ∀ s, |D s| ≤ B) (lam : ℝ) :
    Integrable (fun s => Real.exp (lam * Z s) * blmPhi (-lam * (Z s - D s))) μ := by
  have hd : ∀ s, |Z s - D s| ≤ B + B := fun s =>
    (abs_sub _ _).trans (add_le_add (hZB s) (hDB s))
  have he := Causalean.Estimation.Efficiency.tilt_exp_integrable
    (P := μ) (t := -lam) (hZ.sub hD) hd
  have hi : Integrable (fun s => -lam * (Z s - D s)) μ := by
    apply Integrable.of_bound (by fun_prop) (|lam| * (B + B))
    filter_upwards with s
    simpa [Real.norm_eq_abs, abs_mul] using
      mul_le_mul_of_nonneg_left (hd s) (abs_nonneg lam)
  have hp : Integrable (fun s => blmPhi (-lam * (Z s - D s))) μ :=
    (he.sub hi).sub (integrable_const 1)
  apply hp.bdd_mul (by fun_prop) (c := Real.exp (|lam| * B))
  filter_upwards with s
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  exact (le_abs_self _).trans ((abs_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left (hZB s) (abs_nonneg lam)))

/-- Under [the coordinate probability law](hyp:P), for [bounded measurable statistics and
comparisons](hyp:hZ,hD,hZbound,hDbound) with [coordinate-independent comparisons](hyp:hdelete),
[tensorization regularity](hyp:hT) gives [the deletion-cost bound on the entropy sum](goal).
The head comparison is constant in its coordinate; Fubini transports the tail terms. -/
private lemma coordinate_entropy_le_deletion_sum {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) [IsProbabilityMeasure P] (n : ℕ)
    (Z : (Fin n → 𝒳) → ℝ) (D : Fin n → (Fin n → 𝒳) → ℝ)
    (hZ : Measurable Z) (hD : ∀ j, Measurable (D j))
    {B : ℝ} (hZbound : ∀ s, |Z s| ≤ B) (hDbound : ∀ j s, |D j s| ≤ B)
    (hdelete : ∀ j s x, D j (Function.update s j x) = D j s) (lam : ℝ)
    (hT : FiniteTensorizationRegularity (fun _ => P) n
      (fun s => Real.exp (lam * Z s))) :
    coordinateEntropySum (fun _ => P) n (fun s => Real.exp (lam * Z s)) ≤
      ∑ j : Fin n, ∫ s, Real.exp (lam * Z s) * blmPhi (-lam * (Z s - D j s))
        ∂Measure.pi (fun _ : Fin n => P) := by
  classical
  induction n with
  | zero => simp [coordinateEntropySum]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => 𝒳) 0
    let ν := Measure.pi (fun _ : Fin n => P)
    let μ := Measure.pi (fun _ : Fin (n + 1) => P)
    let C : Fin (n + 1) → (Fin (n + 1) → 𝒳) → ℝ := fun j s =>
      Real.exp (lam * Z s) * blmPhi (-lam * (Z s - D j s))
    have hC (j) : Integrable (C j) μ :=
      deletion_cost_integrable μ hZ (hD j) hZbound (hDbound j) lam
    have hsplit : MeasurePreserving e μ (P.prod ν) := by
      simpa [e, μ, ν] using
        (measurePreserving_piFinSuccAbove (μ := fun _ : Fin (n + 1) => P) 0)
    have hCp (j) : Integrable (fun p => C j (e.symm p)) (P.prod ν) :=
      (hsplit.symm e).integrable_comp_of_integrable (hC j)
    have htransport (j) : (∫ s, C j s ∂μ) =
        ∫ x, ∫ rest, C j (e.symm (x, rest)) ∂ν ∂P := by
      rw [← integral_prod _ (hCp j)]
      exact ((hsplit.symm e).integral_comp' (C j)).symm
    have hheadInt : Integrable (fun rest => entropy P
        (fun x => Real.exp (lam * Z (e.symm (x, rest))))) ν := by
      change Integrable (fun rest =>
        (∫ x, Real.exp (lam * Z (e.symm (x, rest))) *
          Real.log (Real.exp (lam * Z (e.symm (x, rest)))) ∂P) -
        (∫ x, Real.exp (lam * Z (e.symm (x, rest))) ∂P) *
          Real.log (∫ x, Real.exp (lam * Z (e.symm (x, rest))) ∂P)) ν
      exact hT.1.hflog.integral_prod_right.sub hT.1.hAlog
    have hhead : (∫ rest, entropy P
        (fun x => Real.exp (lam * Z (e.symm (x, rest)))) ∂ν) ≤ ∫ s, C 0 s ∂μ := by
      rw [htransport, integral_integral_swap (hCp 0)]
      apply integral_mono_ae hheadInt (hCp 0).integral_prod_right
      filter_upwards with rest
      let g : 𝒳 → ℝ := fun x => lam * Z (e.symm (x, rest))
      have hzm : Measurable (fun x => Z (e.symm (x, rest))) :=
        hZ.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
      have heg : Integrable (fun x => Real.exp (g x)) P :=
        Causalean.Estimation.Efficiency.tilt_exp_integrable hzm (fun x => hZbound _)
      have hgg : Integrable (fun x => Real.exp (g x) * g x) P := by
        apply heg.mul_bdd (hzm.const_mul lam).aestronglyMeasurable (c := |lam| * B)
        filter_upwards with x
        simpa [g, Real.norm_eq_abs, abs_mul] using
          mul_le_mul_of_nonneg_left (hZbound (e.symm (x, rest))) (abs_nonneg lam)
      obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure P
      have hdc (x : 𝒳) : D 0 (e.symm (x, rest)) = D 0 (e.symm (x₀, rest)) := by
        simpa [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv] using
          hdelete 0 (e.symm (x₀, rest)) x
      have hh := entropy_exp_le_phi_comparison P g
        (lam * D 0 (e.symm (x₀, rest))) heg hgg
      refine hh.trans_eq ?_
      apply integral_congr_ae
      filter_upwards with x
      dsimp [C, g]
      rw [hdc x]
      congr 2
      ring
    have htailPoint (x : 𝒳) :
        coordinateEntropySum (fun _ => P) n
          (fun rest => Real.exp (lam * Z (e.symm (x, rest)))) ≤
        ∑ j : Fin n, ∫ rest, C j.succ (e.symm (x, rest)) ∂ν := by
      apply ih (fun rest => Z (e.symm (x, rest)))
        (fun j rest => D j.succ (e.symm (x, rest)))
      · exact hZ.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
      · intro j
        exact (hD j.succ).comp
          (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
      · exact fun rest => hZbound _
      · exact fun j rest => hDbound _ _
      · intro j rest y
        have heq : e.symm (x, Function.update rest j y) =
            Function.update (e.symm (x, rest)) j.succ y := by
          ext k
          refine Fin.cases ?_ (fun k => ?_) k <;>
            simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Function.update,
              Ne.symm (Fin.succ_ne_zero j)]
        rw [heq]
        exact hdelete _ _ _
      · exact hT.2.1 x
    have htailInt : Integrable (fun x =>
        ∑ j : Fin n, ∫ rest, C j.succ (e.symm (x, rest)) ∂ν) P := by
      exact integrable_finsetSum _ (fun j _ => (hCp j.succ).integral_prod_left)
    have ht := integral_mono hT.2.2.2 htailInt htailPoint
    have htEq : (∫ x, ∑ j : Fin n, ∫ rest, C j.succ (e.symm (x, rest)) ∂ν ∂P) =
        ∑ j : Fin n, ∫ s, C j.succ s ∂μ := by
      rw [integral_finsetSum _ (fun j _ => (hCp j.succ).integral_prod_left)]
      exact Finset.sum_congr rfl (fun j _ => (htransport j.succ).symm)
    rw [htEq] at ht
    simpa [coordinateEntropySum, e, ν, μ, C, Fin.sum_univ_succ] using add_le_add hhead ht

/-- Under [a common coordinate probability law](hyp:P), let
[a statistic of the sample](hyp:Z) and [one deletion comparison per coordinate](hyp:D)
be [measurable on the product of the given number of coordinates](hyp:n,hZ,hD) and
[uniformly bounded in absolute value](hyp:hZbound,hDbound). If
[each deletion comparison is unchanged by replacing its own coordinate](hyp:hdelete), then
at [any real exponential tilt λ](hyp:lam),
[the entropy of exp(λZ) is at most the sum over coordinates j of
E[exp(λZ)(exp(−λ(Z − Dⱼ)) + λ(Z − Dⱼ) − 1)]](goal), with expectations under the
canonical iid product law.
-/
theorem entropy_exp_pi_le_sum_deletion_cost {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) [IsProbabilityMeasure P] (n : ℕ)
    (Z : (Fin n → 𝒳) → ℝ) (D : Fin n → (Fin n → 𝒳) → ℝ)
    (hZ : Measurable Z) (hD : ∀ j, Measurable (D j))
    {B : ℝ} (hZbound : ∀ s, |Z s| ≤ B) (hDbound : ∀ j s, |D j s| ≤ B)
    (hdelete : ∀ j s x, D j (Function.update s j x) = D j s) (lam : ℝ) :
    entropy (Measure.pi (fun _ : Fin n => P)) (fun s => Real.exp (lam * Z s)) ≤
      ∑ j : Fin n, ∫ s, Real.exp (lam * Z s) * blmPhi (-lam * (Z s - D j s))
        ∂Measure.pi (fun _ : Fin n => P) := by
  have hbound (s) : |lam * Z s| ≤ |lam| * B := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hZbound s) (abs_nonneg lam)
  have hT := finiteTensorizationRegularity_of_bounded_positive (fun _ => P) n
    (fun s => Real.exp (lam * Z s)) (by fun_prop)
    (Real.exp_pos (-(|lam| * B)))
    (fun s => Real.exp_le_exp.mpr (abs_le.mp (hbound s)).1)
    (fun s => Real.exp_le_exp.mpr (abs_le.mp (hbound s)).2)
  exact (entropy_pi_le_coordinateEntropySum (fun _ => P) n _ hT).trans
    (coordinate_entropy_le_deletion_sum P n Z D hZ hD hZbound hDbound hdelete lam hT)

end Toolkit.Foundations.Probability.Concentration
