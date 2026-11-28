module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Prior.Helpers.Kernel
public import Papers.CateLrNov22.Prior.Helpers.Projection

/-! Current paper statements over the preserved Prior development. -/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open scoped ENNReal BigOperators Topology
noncomputable section

-- PRIOR: Papers.CateLrNov22.Prior.assumption_target_class_convex
-- @node: ass:target-closed-convex
/-- For [a population covariate measure](hyp:PX) and [a class of square-integrable
functions](hyp:C), the [target-class condition](goal) requires [the class to be
closed in the population L2 norm](step:1) and [convex over the real numbers](step:2). -/
def Assumptions.targetClosedConvex := @Papers.CateLrNov22.Prior.assumption_target_class_convex -- @realizes \gH(closed convex population L2 target class)

-- PRIOR: Papers.CateLrNov22.Prior.projected_cate
-- @node: def:projected-cate
/-- For [a population covariate measure](hyp:PX), [a target class](hyp:C) that is
[nonempty](hyp:hne), [closed](hyp:hc), and [convex](hyp:hconv), and
[a square-integrable CATE](hyp:theta0), the [projected CATE](goal) is the member
of that class nearest to the CATE in population L2 distance. -/
def projectedCate := @Papers.CateLrNov22.Prior.projected_cate -- @realizes \theta_0^\gH(actual projected CATE in population L2)

-- PRIOR: Papers.CateLrNov22.Prior.projected_distance
-- @node: def:projected-distance
/-- For [a population covariate measure](hyp:PX), [a target class](hyp:C) that is
[nonempty](hyp:hne), [closed](hyp:hc), and [convex](hyp:hconv), and
[two square-integrable functions](hyp:f,g), the [projected distance](goal) is
the population L2 norm of the difference between their projections onto the class. -/
def projectedDistance := @Papers.CateLrNov22.Prior.projected_distance -- @realizes \dist_\gH(L2 norm of the difference of the two actual projections) ; @realizes f(L2 norm of the difference of the two actual projections) ; @realizes g(L2 norm of the difference of the two actual projections)

-- PRIOR: Papers.CateLrNov22.Prior.reference_projection
-- @node: def:reference-estimator
/-- For [a population covariate measure](hyp:PX), [a target class](hyp:C) that is
[nonempty](hyp:hne), [closed](hyp:hc), and [convex](hyp:hconv), and
[two reference outcome regressions](hyp:barG), the [reference estimator](goal)
projects their treated-minus-control contrast onto that class in population L2. -/
def referenceEstimator := @Papers.CateLrNov22.Prior.reference_projection -- @realizes \theta_{\rm ref}(projection of the two-arm reference regression contrast) ; @realizes \bar g(projection of the two-arm reference regression contrast)

-- PRIOR: Papers.CateLrNov22.Prior.assumption_projection_nondegenerate
-- @node: ass:projection-nondegenerate
/-- For [a population measure](hyp:PX) on [a covariate space](hyp:X),
[an RKHS](hyp:H), [a ball radius](hyp:R), [an interior margin](hyp:rhoH), and
[two reference outcome regressions](hyp:barG), the [projection nondegeneracy
condition](goal) requires [a positive margin](step:1), [a margin no larger than
the radius](step:2), and [an RKHS function equal almost everywhere to the
treated-minus-control reference contrast, with Hilbert norm at most the radius
minus the margin](step:3). -/
def Assumptions.projectionNondegenerate := @Papers.CateLrNov22.Prior.assumption_projection_nondegenerate -- @realizes \rho_H(reference contrast in H with Hilbert norm at most R minus the positive interior margin) ; @realizes \bar\theta(reference contrast in H with Hilbert norm at most R minus the positive interior margin)

-- @node: def:projection-variational
/-- For [a population covariate measure](hyp:PX), [a target class](hyp:C) that is
[nonempty](hyp:hne), [closed](hyp:hc), and [convex](hyp:hv), and
[a square-integrable CATE](hyp:theta0), the [projection variational condition](goal)
says that the inner product of the CATE's projection residual with the displacement
from its projection to any member of the class is nonpositive. -/
def projectionVariational {X : Type*} [MeasurableSpace X] (PX : Measure X)
    (C : Set (L2 PX)) (hne : C.Nonempty) (hc : IsClosed C) (hv : Convex ℝ C)
    (theta0 : L2 PX) : Prop :=
  ∀ theta ∈ C, inner ℝ (theta0-projectedCate PX C hne hc hv theta0)
    (theta-projectedCate PX C hne hc hv theta0) ≤ 0

-- @node: def:reference-upper
/-- For [a population covariate measure](hyp:PX), [a target class](hyp:C) that is
[nonempty](hyp:hne), [closed](hyp:hc), and [convex](hyp:hv),
[true outcome regressions](hyp:g), [reference outcome regressions](hyp:barG), and
[an error bound](hyp:eg), the [reference upper-bound condition](goal) requires
[the projected distance between the reference estimator and the true regression
contrast to be at most twice the larger armwise L2 regression error](step:1), and
[twice that larger error to be at most twice the error bound](step:2). -/
def referenceUpper {X : Type*} [MeasurableSpace X] (PX : Measure X)
    (C : Set (L2 PX)) (hne : C.Nonempty) (hc : IsClosed C) (hv : Convex ℝ C)
    (g barG : Bool → L2 PX) (eg : ℝ) : Prop :=
  projectedDistance PX C hne hc hv (referenceEstimator PX C hne hc hv barG)
    (g true-g false) ≤ 2*max ‖g true-barG true‖ ‖g false-barG false‖ ∧
  2*max ‖g true-barG true‖ ‖g false-barG false‖ ≤ 2*eg

/-- For [a population covariate measure](hyp:PX), [a target class](hyp:C) that is
[nonempty](hyp:hne), [closed](hyp:hc), and [convex](hyp:hconv), and
[a square-integrable function](hyp:f), the [metric projection](goal) is the
nearest member of that class in population L2 distance. -/
abbrev projection := @Papers.CateLrNov22.Prior.projection -- @realizes \Pi_\gH(actual population L2 metric projection onto the supplied closed convex class)

end
end Papers.CateLrNov22
