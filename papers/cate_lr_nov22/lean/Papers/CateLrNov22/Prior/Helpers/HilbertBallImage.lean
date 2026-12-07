module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.WeakDual

/-! Weak-dual proof that bounded linear images of Hilbert balls are closed. -/

@[expose] public section

namespace Papers.CateLrNov22.Prior.HilbertBallImage

open scoped InnerProductSpace

noncomputable section

variable {H F : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Given [a bounded linear map A between real Hilbert spaces](hyp:A) and [a continuous
linear functional φ on its domain, viewed in the weak dual](hyp:φ), [the induced
functional on the codomain](goal) evaluates a vector by applying φ to its image under
the adjoint of A. -/
def weakAdjointMap (A : H →L[ℝ] F) (φ : WeakDual ℝ H) : WeakDual ℝ F :=
  StrongDual.toWeakDual (φ.toStrongDual.comp A.adjoint)

/-- [Composition with the adjoint of A is continuous between the weak duals](goal). -/
@[fun_prop] theorem continuous_weakAdjointMap (A : H →L[ℝ] F) : Continuous (weakAdjointMap A) := by
  apply WeakDual.continuous_of_continuous_eval
  intro y
  exact WeakDual.eval_continuous (A.adjoint y)

/-- [Composing the inner-product functional represented by x with the adjoint of A
gives the inner-product functional represented by A applied to x](goal). -/
theorem weakAdjointMap_riesz (A : H →L[ℝ] F) (x : H) :
    weakAdjointMap A (StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H x)) =
      StrongDual.toWeakDual (InnerProductSpace.toDual ℝ F (A x)) := by
  apply DFunLike.ext
  intro y
  change ⟪x, A.adjoint y⟫_ℝ = ⟪A x, y⟫_ℝ
  exact A.adjoint_inner_right x y

/-- [The map sending a Hilbert-space vector to its inner-product functional is
continuous from the norm topology to the weak-dual topology](goal). -/
@[fun_prop] theorem continuous_riesz_weak :
    Continuous (fun y : F => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ F y)) :=
  NormedSpace.Dual.toWeakDual_continuous.comp (InnerProductSpace.toDual ℝ F).continuous

/-- [The image under A of the closed ball centered at zero with radius R consists
exactly of those vectors whose inner-product functionals can be obtained by composing
the adjoint of A with a continuous linear functional of norm at most R](goal). -/
theorem image_ball_eq_preimage (A : H →L[ℝ] F) (R : ℝ) :
    A '' Metric.closedBall (0 : H) R =
      (fun y : F => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ F y)) ⁻¹'
        (weakAdjointMap A ''
          (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) R)) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H x), ?_, weakAdjointMap_riesz A x⟩
    change InnerProductSpace.toDual ℝ H x ∈ Metric.closedBall (0 : StrongDual ℝ H) R
    simpa only [Metric.mem_closedBall, dist_zero_right, (InnerProductSpace.toDual ℝ H).norm_map]
      using hx
  · rintro ⟨φ, hφ, heq⟩
    change φ.toStrongDual ∈ Metric.closedBall (0 : StrongDual ℝ H) R at hφ
    let x : H := (InnerProductSpace.toDual ℝ H).symm φ.toStrongDual
    have hx : x ∈ Metric.closedBall (0 : H) R := by
      simpa only [Metric.mem_closedBall, dist_zero_right, x,
        (InnerProductSpace.toDual ℝ H).symm.norm_map] using hφ
    have hxdual : InnerProductSpace.toDual ℝ H x = φ.toStrongDual :=
      (InnerProductSpace.toDual ℝ H).apply_symm_apply _
    have hxweak : StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H x) = φ := by
      rw [hxdual]
      exact WeakDual.toWeakDual_toStrongDual φ
    refine ⟨x, hx, ?_⟩
    apply (InnerProductSpace.toDual ℝ F).injective
    apply StrongDual.toWeakDual.injective
    rw [← weakAdjointMap_riesz A x, hxweak]
    exact heq

/-- [The image under a bounded linear map A of a Hilbert-space closed ball centered
at zero with radius R is closed in the norm topology](goal). -/
theorem isClosed_image_ball (A : H →L[ℝ] F) (R : ℝ) :
    IsClosed (A '' Metric.closedBall (0 : H) R) := by
  rw [image_ball_eq_preimage A R]
  have hc := (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) R).image
    (continuous_weakAdjointMap A)
  exact hc.isClosed.preimage continuous_riesz_weak

end

end Papers.CateLrNov22.Prior.HilbertBallImage
