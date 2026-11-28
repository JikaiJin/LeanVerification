module
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic

/-! Exact radial penalty for nonnegative convex loss on a Hilbert ball.
Adapted from the checked local ConvexBallPenalty source prototype. -/

@[expose] public section

namespace Papers.CateLrNov22.Prior
noncomputable section

/-- If [R is positive](hyp:hR), [t exceeds R](hyp:hRt), [u is nonnegative](hyp:hu),
and [v is nonnegative](hyp:hv), then [the weighted average of v and u with
respective weights R divided by t and one minus R divided by t is strictly
less than v plus the product of (one plus u divided by R) and (t minus R)](goal). -/
lemma penalty_dominates_radial_convex_mix (R t u v : ℝ)
    (hR : 0 < R) (hRt : R < t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    R / t * v + (1 - R / t) * u < v + (1 + u / R) * (t - R) := by
  have ht : 0 < t := hR.trans hRt
  have hden : 0 < R * t := mul_pos hR ht
  have hgap : 0 < (t - R) * (R * t + R * v + u * (t - R)) := by
    apply mul_pos (sub_pos.mpr hRt)
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg hden (mul_nonneg hR.le hv))
      (mul_nonneg hu (sub_nonneg.mpr hRt.le))
  have hid :
      R * t * ((v + (1 + u / R) * (t - R)) -
        (R / t * v + (1 - R / t) * u)) =
        (t - R) * (R * t + R * v + u * (t - R)) := by
    field_simp [ne_of_gt hR, ne_of_gt ht]
    ring
  have hmul : 0 < R * t * ((v + (1 + u / R) * (t - R)) -
      (R / t * v + (1 - R / t) * u)) := by
    rw [hid]
    exact hgap
  by_contra h
  have hdiff : (v + (1 + u / R) * (t - R)) -
      (R / t * v + (1 - R / t) * u) ≤ 0 := by linarith
  have := mul_nonpos_of_nonneg_of_nonpos hden.le hdiff
  linarith

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For [a real-valued loss f](hyp:f) on [a real normed space E](hyp:E),
[radius R](hyp:R), and [point x](hyp:x), the [ball-penalized loss](goal) is f
at x plus a penalty equal to one plus f at zero divided by R, multiplied by
the positive part of the norm of x minus R. -/
def convexBallPenalty (f : E → ℝ) (R : ℝ) (x : E) : ℝ :=
  f x + (1 + f 0 / R) * max 0 (‖x‖ - R)

/-- If [R is nonnegative](hyp:hR) and [x has positive norm](hyp:hx), then
[rescaling x by R divided by its norm gives a point of norm exactly R](goal). -/
lemma norm_radial_rescale (R : ℝ) (x : E) (hR : 0 ≤ R) (hx : 0 < ‖x‖) :
    ‖(R / ‖x‖) • x‖ = R := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR hx.le)]
  exact div_mul_cancel₀ R (ne_of_gt hx)

/-- If [x has norm at most R](hyp:hx), then [the ball-penalized loss at x
equals the original loss at x](goal). -/
lemma convexBallPenalty_eq_on_ball (f : E → ℝ) (R : ℝ) (x : E)
    (hx : ‖x‖ ≤ R) : convexBallPenalty f R x = f x := by
  simp only [convexBallPenalty, max_eq_left (sub_nonpos.mpr hx), mul_zero, add_zero]

/-- If [the loss is convex on the whole space](hyp:hconv) and [nonnegative
everywhere](hyp:hnonneg), [R is positive](hyp:hR), and [x has norm greater
than R](hyp:houtside), then [rescaling x radially to norm R strictly decreases
the ball-penalized loss](goal). -/
lemma convexBallPenalty_radial_strict (f : E → ℝ) (R : ℝ) (x : E)
    (hconv : ConvexOn ℝ Set.univ f) (hnonneg : ∀ y, 0 ≤ f y)
    (hR : 0 < R) (houtside : R < ‖x‖) :
    convexBallPenalty f R ((R / ‖x‖) • x) < convexBallPenalty f R x := by
  have hx : 0 < ‖x‖ := hR.trans houtside
  have ha : 0 ≤ R / ‖x‖ := (div_pos hR hx).le
  have ha1 : R / ‖x‖ ≤ 1 := (div_le_iff₀ hx).2 (by simpa using houtside.le)
  have hb : 0 ≤ 1 - R / ‖x‖ := sub_nonneg.mpr ha1
  have hab : R / ‖x‖ + (1 - R / ‖x‖) = 1 := by ring
  have hmix := hconv.2 (x := x) (y := (0 : E)) (by simp) (by simp) ha hb hab
  have hmix' : f ((R / ‖x‖) • x) ≤
      R / ‖x‖ * f x + (1 - R / ‖x‖) * f 0 := by
    simpa only [smul_zero, add_zero, smul_eq_mul] using hmix
  have hstrict := penalty_dominates_radial_convex_mix R ‖x‖ (f 0) (f x)
    hR houtside (hnonneg 0) (hnonneg x)
  have hnorm := norm_radial_rescale R x hR.le hx
  rw [convexBallPenalty_eq_on_ball f R _ hnorm.le]
  simpa only [convexBallPenalty, max_eq_right (sub_nonneg.mpr houtside.le)] using
    hmix'.trans_lt hstrict

/-- If [the loss is convex on the whole space](hyp:hconv) and [nonnegative
everywhere](hyp:hnonneg), [R is positive](hyp:hR), and [x globally minimizes
the ball-penalized loss](hyp:hmin), then [x has norm at most R](goal). -/
lemma convexBallPenalty_minimizer_in_ball (f : E → ℝ) (R : ℝ) (x : E)
    (hconv : ConvexOn ℝ Set.univ f) (hnonneg : ∀ y, 0 ≤ f y) (hR : 0 < R)
    (hmin : ∀ y, convexBallPenalty f R x ≤ convexBallPenalty f R y) : ‖x‖ ≤ R := by
  by_contra h
  have hstrict := convexBallPenalty_radial_strict f R x hconv hnonneg hR (lt_of_not_ge h)
  exact (not_lt_of_ge (hmin ((R / ‖x‖) • x))) hstrict

/-- If [the loss is convex on the whole space](hyp:hconv) and [nonnegative
everywhere](hyp:hnonneg), [R is positive](hyp:hR), and [x globally minimizes
the ball-penalized loss](hyp:hmin), then [x belongs to the closed ball of
radius R and minimizes the original loss over that ball](goal). -/
lemma convexBallPenalty_minimizer_is_ball_minimizer (f : E → ℝ) (R : ℝ) (x : E)
    (hconv : ConvexOn ℝ Set.univ f) (hnonneg : ∀ y, 0 ≤ f y) (hR : 0 < R)
    (hmin : ∀ y, convexBallPenalty f R x ≤ convexBallPenalty f R y) :
    ‖x‖ ≤ R ∧ ∀ y, ‖y‖ ≤ R → f x ≤ f y := by
  have hx := convexBallPenalty_minimizer_in_ball f R x hconv hnonneg hR hmin
  refine ⟨hx, ?_⟩
  intro y hy
  simpa only [convexBallPenalty_eq_on_ball f R x hx,
    convexBallPenalty_eq_on_ball f R y hy] using hmin y

/-- If [the loss is convex on the whole space](hyp:hconv) and [nonnegative
everywhere](hyp:hnonneg), [R is positive](hyp:hR), [x has norm at most R](hyp:hx),
and [x minimizes the original loss over the closed ball of radius R](hyp:hmin),
then [x globally minimizes the ball-penalized loss](goal). -/
lemma ball_minimizer_is_convexBallPenalty_minimizer (f : E → ℝ) (R : ℝ) (x : E)
    (hconv : ConvexOn ℝ Set.univ f) (hnonneg : ∀ y, 0 ≤ f y) (hR : 0 < R)
    (hx : ‖x‖ ≤ R) (hmin : ∀ y, ‖y‖ ≤ R → f x ≤ f y) :
    ∀ y, convexBallPenalty f R x ≤ convexBallPenalty f R y := by
  intro y
  by_cases hy : ‖y‖ ≤ R
  · simpa only [convexBallPenalty_eq_on_ball f R x hx,
      convexBallPenalty_eq_on_ball f R y hy] using hmin y hy
  · have houtside : R < ‖y‖ := lt_of_not_ge hy
    have hnorm := norm_radial_rescale R y hR.le (hR.trans houtside)
    calc
      convexBallPenalty f R x = f x := convexBallPenalty_eq_on_ball f R x hx
      _ ≤ f ((R / ‖y‖) • y) := hmin _ hnorm.le
      _ = convexBallPenalty f R ((R / ‖y‖) • y) :=
        (convexBallPenalty_eq_on_ball f R _ hnorm.le).symm
      _ ≤ convexBallPenalty f R y :=
        (convexBallPenalty_radial_strict f R y hconv hnonneg hR houtside).le

end NormedSpace
end
end Papers.CateLrNov22.Prior

