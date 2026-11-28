module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Ring.CompTypeclasses
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.FunLike.Basic
public import Mathlib.Data.FunLike.Equiv
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakBilin
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Continuous
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Algebra
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Topology.UniformSpace.Defs

/-!
# Closedness of bounded linear images of Hilbert-space closed balls

A bounded linear map from a real Hilbert space to a real normed space maps every
closed ball to a norm-closed set. No completeness or inner product is needed on
the target. The radius may be negative, in which case the ball is empty.

## References

Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations* (2011), Corollary 3.22, Theorem 3.7, and Theorem 3.10:
<https://www.math.utoronto.ca/almut/Brezis.pdf>.
These give weak compactness of closed bounded convex subsets of reflexive
spaces, equivalence of weak and norm closedness for convex sets, and weak
continuity of bounded linear maps. Here weak compactness can be obtained
directly from the Riesz representation theorem and Banach–Alaoglu.
-/

public section

namespace Toolkit.Foundations.Analysis.Normed

/-- The image of a closed ball under [a bounded real linear map A](hyp:A)
from [a real Hilbert space H](hyp:normH,innerH,completeH) to
[a real normed vector space F](hyp:normF,spaceF), with
[center x₀](hyp:x₀) and [any real radius R](hyp:R),
[is closed in the norm topology of F](goal).

In particular, this applies when the target is also a real Hilbert space.
-/
theorem isClosed_image_closedBall
    {H : Type*} {F : Type*}
    [normH : NormedAddCommGroup H] [innerH : InnerProductSpace ℝ H]
    [completeH : CompleteSpace H]
    [normF : NormedAddCommGroup F] [spaceF : NormedSpace ℝ F]
    (A : H →L[ℝ] F) (x₀ : H) (R : ℝ) :
    IsClosed (A '' Metric.closedBall x₀ R) := by
  /-
  Proof route using only base-library results:
  * Use `InnerProductSpace.toDual ℝ H` and `WeakDual.isCompact_closedBall`
    at center `InnerProductSpace.toDual ℝ H x₀` to obtain compactness of
    `toWeakSpace ℝ H '' Metric.closedBall x₀ R`. Identify the inverse Riesz
    map into `WeakSpace ℝ H` as continuous by testing each continuous linear
    functional; its Riesz representative turns this test into evaluation on
    `WeakDual ℝ H`. `WeakDual.eval_continuous` and
    `WeakBilin.continuous_of_continuous_eval` supply these continuity steps.
  * Map that compact set using the existing `WeakSpace.map A`, obtaining
    compactness and hence closedness of the image in `WeakSpace ℝ F`.
  * Pull back this closed set along `(toWeakSpaceCLM ℝ F).continuous`.
    Injectivity of `toWeakSpace ℝ F` identifies this preimage with the goal.
  No finite-dimensionality, closed-range, or injectivity assumption on A is
  available or needed. Avoid a new paper-specific weak adjoint definition.
  All-radius Banach–Alaoglu already covers negative radii, so a separate
  positivity assumption must not be added.
  -/
  let e := InnerProductSpace.toDual ℝ H
  let g : WeakDual ℝ H → WeakSpace ℝ H :=
    fun y => toWeakSpace ℝ H (e.symm y.toStrongDual)
  have hg : Continuous g := by
    apply WeakBilin.continuous_of_continuous_eval
    intro l
    have heval (y : WeakDual ℝ H) :
        l (e.symm y.toStrongDual) = y (e.symm l) := by
      rw [← InnerProductSpace.toDual_symm_apply (y := l), real_inner_comm,
        InnerProductSpace.toDual_symm_apply]
      rfl
    change Continuous fun y : WeakDual ℝ H => l (e.symm y.toStrongDual)
    simp_rw [heval]
    exact WeakDual.eval_continuous (𝕜 := ℝ) (e.symm l)
  have hball :
      g '' (WeakDual.toStrongDual ⁻¹' Metric.closedBall (e x₀) R) =
        toWeakSpace ℝ H '' Metric.closedBall x₀ R := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨e.symm y.toStrongDual, ?_, rfl⟩
      change dist (e.symm y.toStrongDual) x₀ ≤ R
      rw [← e.dist_map, e.apply_symm_apply]
      exact hy
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(e x).toWeakDual, ?_, ?_⟩
      · change dist (e x) (e x₀) ≤ R
        simpa only [e.dist_map] using (Metric.mem_closedBall.mp hx)
      · change toWeakSpace ℝ H (e.symm (e x)) = toWeakSpace ℝ H x
        rw [e.symm_apply_apply]
  have hcompact : IsCompact (toWeakSpace ℝ H '' Metric.closedBall x₀ R) := by
    rw [← hball]
    exact (WeakDual.isCompact_closedBall (e x₀) R).image hg
  have hclosed := (hcompact.image (WeakSpace.map A).continuous).isClosed
  have hpull := hclosed.preimage (toWeakSpaceCLM ℝ F).continuous
  convert hpull using 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨toWeakSpace ℝ H x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨x, hx, rfl⟩, hz⟩
    exact ⟨x, hx, (toWeakSpace ℝ F).injective hz⟩

end Toolkit.Foundations.Analysis.Normed
