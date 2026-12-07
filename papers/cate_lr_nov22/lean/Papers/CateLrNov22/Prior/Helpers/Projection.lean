module
public import Papers.CateLrNov22.Prior.Helpers.Common
public import Causalean.Mathlib.Analysis.ConvexProjection

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

@[expose] public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
noncomputable section
variable {X : Type*} [MeasurableSpace X] (PX : Measure X)
  (C : Set (L2 PX))
/-- For [a population measure](hyp:PX) and [a target class of square-integrable functions](hyp:C),
[the target-class assumption](goal) requires [closedness](step:1) and [real convexity](step:2). -/
def assumption_target_class_convex : Prop := IsClosed C ∧ Convex ℝ C
variable (hne : C.Nonempty) (hc : IsClosed C) (hconv : Convex ℝ C)
/-- For [a population measure](hyp:PX) and [a target class](hyp:C) that is
[nonempty](hyp:hne), [closed](hyp:hc), and [convex](hyp:hconv), the
[metric projection](goal) maps [a square-integrable function](hyp:f) to its nearest member of the class. -/
def projection (f : L2 PX) : L2 PX :=
  Causalean.Mathlib.Analysis.convexProj C hne hc hconv f
/-- For [a population measure](hyp:PX), [a metric-projection target](goal) is a
nonempty, closed, convex class of square-integrable real functions. -/
abbrev MetricProjection :=
  {target : Set (L2 PX) // target.Nonempty ∧ IsClosed target ∧ Convex ℝ target}
/-- For [a population measure](hyp:PX), [the function associated with a metric-projection target](goal)
is the nearest-point projection onto that target class. -/
instance : CoeFun (MetricProjection PX) (fun _ => L2 PX → L2 PX) :=
  ⟨fun target => projection PX target.1 target.2.1 target.2.2.1 target.2.2.2⟩
/-- For [a population measure](hyp:PX) and [a target class](hyp:C) that is
[nonempty](hyp:hne), [closed](hyp:hc), and [convex](hyp:hconv), the
[projected CATE](goal) is the nearest member of that class to [the population CATE](hyp:theta0). -/
def projected_cate (theta0 : L2 PX) : L2 PX := projection PX C hne hc hconv theta0
/-- For [a population measure](hyp:PX) and [a target class](hyp:C) that is
[nonempty](hyp:hne), [closed](hyp:hc), and [convex](hyp:hconv), the
[projected distance](goal) between [two square-integrable functions](hyp:f,g)
is the L2 norm of the difference between their projections. -/
def projected_distance (f g : L2 PX) : ℝ :=
  ‖projection PX C hne hc hconv f - projection PX C hne hc hconv g‖
/-- For [a population measure](hyp:PX) and [a target class](hyp:C) that is
[nonempty](hyp:hne), [closed](hyp:hc), and [convex](hyp:hconv), the
[reference projection](goal) projects the treated-minus-control contrast of
[the two reference outcome regressions](hyp:barG) onto that class. -/
def reference_projection (barG : Bool → L2 PX) : L2 PX :=
  projection PX C hne hc hconv (barG true - barG false)
/-- If the target class is nonempty, closed, and convex,
then [for any member of the class](hyp:htheta), [the inner product of the CATE's projection residual
with the displacement from its projection to that member is nonpositive](goal). -/
lemma projection_variational (theta0 : L2 PX) (theta : L2 PX) (htheta : theta ∈ C) :
    inner ℝ (theta0 - projected_cate PX C hne hc hconv theta0)
      (theta - projected_cate PX C hne hc hconv theta0) ≤ 0 := by
  exact Causalean.Mathlib.Analysis.convexProj_variational C hne hc hconv theta0 theta htheta
/-- If the target class is nonempty, closed, and convex
and [the first function belongs to it](hyp:htheta), then [the projected distance equals
the L2 distance from that function to the projected CATE](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma projected_distance_eq (theta theta0 : L2 PX) (htheta : theta ∈ C) :
    projected_distance PX C hne hc hconv theta theta0 =
      ‖theta - projected_cate PX C hne hc hconv theta0‖ := by
  unfold projected_distance projected_cate projection
  rw [Causalean.Mathlib.Analysis.convexProj_eq_self C hne hc hconv theta htheta]
/-- For a nonempty, closed, convex target class,
if [each reference outcome regression has L2 error at most the given error radius](hyp:herr),
then [the projected distance between the reference projection and the true arm contrast is at most
twice the larger arm error, which is at most twice that radius](goal). -/
lemma reference_projection_bound (g barG : Bool → L2 PX) (epsilonG : ℝ)
    (herr : ∀ a, ‖g a - barG a‖ ≤ epsilonG) :
    projected_distance PX C hne hc hconv
      (reference_projection PX C hne hc hconv barG) (g true - g false) ≤
        2 * max ‖g true - barG true‖ ‖g false - barG false‖ ∧
    2 * max ‖g true - barG true‖ ‖g false - barG false‖ ≤ 2 * epsilonG := by
  have hfix : projection PX C hne hc hconv (reference_projection PX C hne hc hconv barG) =
      reference_projection PX C hne hc hconv barG :=
    Causalean.Mathlib.Analysis.convexProj_eq_self C hne hc hconv _
      (Causalean.Mathlib.Analysis.convexProj_mem C hne hc hconv _)
  constructor
  · unfold projected_distance
    rw [hfix]
    calc
      ‖reference_projection PX C hne hc hconv barG -
          projection PX C hne hc hconv (g true - g false)‖ ≤
          ‖(barG true - barG false) - (g true - g false)‖ := by
        simpa only [reference_projection, projection, dist_eq_norm, NNReal.coe_one, one_mul] using
          (Causalean.Mathlib.Analysis.convexProj_lipschitz C hne hc hconv).dist_le_mul
            (barG true - barG false) (g true - g false)
      _ = ‖(barG true - g true) - (barG false - g false)‖ := by congr 1; abel
      _ ≤ ‖barG true - g true‖ + ‖barG false - g false‖ := norm_sub_le _ _
      _ = ‖g true - barG true‖ + ‖g false - barG false‖ := by
        rw [norm_sub_rev (barG true), norm_sub_rev (barG false)]
      _ ≤ 2 * max ‖g true - barG true‖ ‖g false - barG false‖ := by
        linarith [le_max_left ‖g true - barG true‖ ‖g false - barG false‖,
          le_max_right ‖g true - barG true‖ ‖g false - barG false‖]
  · exact mul_le_mul_of_nonneg_left (max_le (herr true) (herr false)) (by norm_num)
end
end Papers.CateLrNov22.Prior
