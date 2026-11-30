module

public import Papers.GeneralFunctional.Helpers.Partitions
public import Papers.GeneralFunctional.TopologyComponents

/-!
# Signed-weight ham-sandwich theorem

Source: `sections/appendix/sec_technical_lemmas.tex:8–28`.
The conclusion includes zero weights and the zero-dimensional weight family.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace Papers.GeneralFunctional

-- @node: thm:ham-sandwich
/-- A [bounded measurable function family whose nonzero linear combinations have null zero sets](hyp:hfamily) yields [a nonzero coefficient vector whose nonnegative region bisects every weight integral](goal) for [integrable signed weights](hyp:hweights). The conclusion includes the case of no weights. -/
theorem HamSandwich {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (q : ℕ) (f : Fin (q + 1) → Z → ℝ) (w : Fin q → Z → ℝ)
    (hfamily : Assumptions.HamSandwichFunctionFamily μ q f)
    (hweights : Assumptions.HamSandwichIntegrableWeights μ q w) :
    ∃ a : Fin (q + 1) → ℝ, a ≠ 0 ∧ -- @realizes \alpha(a nonzero real coefficient vector)
      ∀ j, (∫ z in {z | 0 ≤ coefficientFunction f a z}, w j z ∂μ) =
        (1 / 2 : ℝ) * ∫ z, w j z ∂μ := by
  exact TopologyComponents.signed_weight_bisection μ q f w hfamily hweights

end Papers.GeneralFunctional
