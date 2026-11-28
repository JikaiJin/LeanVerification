module
public import Papers.CateLrNov22.Prior.Helpers.Kernel

/-! Pointwise RKHS isometries preserve the kernel and the supplied Mercer data.
The eigenvalue sequence and its zero padding are unchanged. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory StatLean.NonparametricStatistics
variable {X H G : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] [RKHS ℝ G X ℝ]

/-- If [the RKHS isometry preserves every function value](hyp:he), then
[a function and its image have the same population L2 representative](goal). -/
lemma kernelL2_isometry (PX : Measure X) (e : H ≃ₗᵢ[ℝ] G)
    (he : ∀ f x, (e f) x = f x) (f : H) : kernelL2 PX (e f) = kernelL2 PX f := by
  classical
  have hfun : (fun x => (e f) x) = (fun x => f x) := funext (he f)
  let F : (X → ℝ) → L2 PX := fun u => if h : MemLp u 2 PX then h.toLp u else 0
  exact congrArg F hfun

/-- If [the RKHS isometry preserves every function value](hyp:he), then
[it maps the representer of evaluation at x in the first RKHS to the representer
of evaluation at x in the second RKHS](goal). -/
lemma kernelFun_isometry (e : H ≃ₗᵢ[ℝ] G) (he : ∀ f x, (e f) x = f x) (x : X) :
    e (kernelFun H x) = kernelFun G x := by
  apply ext_inner_right ℝ
  intro g
  obtain ⟨f, rfl⟩ := e.surjective g
  rw [e.inner_map_map, inner_kernelFun, inner_kernelFun, he]

/-- If [the RKHS isometry preserves every function value](hyp:he), then
[the scalar kernels of the two RKHSs agree at every pair of points](goal). -/
lemma scalarKernel_isometry (e : H ≃ₗᵢ[ℝ] G) (he : ∀ f x, (e f) x = f x) (x y : X) :
    scalarKernel G x y = scalarKernel H x y := by
  unfold scalarKernel
  rw [← kernelFun_isometry e he y, he]

/-- If [the RKHS isometry preserves every function value](hyp:he) and
[the given eigenvalues and eigenfunctions form ordered Mercer data for the population
measure](hyp:hd), then [the same eigenvalues paired with the images of the eigenfunctions
form ordered Mercer data for that measure in the second RKHS](goal). -/
lemma orderedMercer_isometry (PX : Measure X) (e : H ≃ₗᵢ[ℝ] G)
    (he : ∀ f x, (e f) x = f x) (data : (ℕ → ℝ) × (ℕ → H))
    (hd : orderedMercer PX data) : orderedMercer PX (data.1, fun j => e (data.2 j)) := by
  rcases hd with ⟨hnonneg, hanti, hz, horth, hint, hsum, hnorm, henergy⟩
  refine ⟨hnonneg, hanti, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    change data.1 j = 0 ↔ e (data.2 j) = 0
    rw [← e.map_zero, e.injective.eq_iff]
    exact hz j
  · simpa only [kernelL2_isometry PX e he] using horth
  · intro j x
    simpa only [integralKernel, kernelL2_isometry PX e he, scalarKernel_isometry e he,
      he] using hint j x
  · intro g
    obtain ⟨f, rfl⟩ := e.surjective g
    have h := e.toContinuousLinearEquiv.toContinuousLinearMap.hasSum (hsum f)
    simpa only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      map_smul, kernelL2_isometry PX e he] using h
  · intro g
    obtain ⟨f, rfl⟩ := e.surjective g
    simpa only [kernelL2_isometry PX e he] using hnorm f
  · intro g
    obtain ⟨f, rfl⟩ := e.surjective g
    simpa only [kernelL2_isometry PX e he, e.norm_map] using henergy f

end Papers.CateLrNov22.Prior
