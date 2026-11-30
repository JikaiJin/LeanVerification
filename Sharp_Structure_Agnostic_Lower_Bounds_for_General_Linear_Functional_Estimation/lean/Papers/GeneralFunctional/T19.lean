module

public import Papers.GeneralFunctional.T18

/-!
# Iterated signed-weight bisection

Source: `sections/appendix/sec_technical_lemmas.tex:92–99`.
The cells form a complete disjoint measurable partition of the underlying space.
-/

public section

open MeasureTheory

namespace Papers.GeneralFunctional

-- @node: thm:cor-ham-sandwich-implication
/-- For a [bounded measurable family with null zero sets for every nonzero coefficient vector](hyp:hfamily), [integrable signed weights](hyp:hweights), and a [positive partition exponent](hyp:_hm), there exists [a complete disjoint measurable partition into equally weighted cells](goal). Each of the 2^m cells carries exactly 2^(-m) of every whole-space weight integral. -/
theorem CorHamSandwichImplication {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (q : ℕ) (f : Fin (q + 1) → Z → ℝ) (w : Fin q → Z → ℝ)
    (hfamily : Assumptions.HamSandwichFunctionFamily μ q f)
    (hweights : Assumptions.HamSandwichIntegrableWeights μ q w)
    (m : ℕ) (_hm : Assumptions.IteratedPartitionInteger m) :
    ∃ B : Fin (2 ^ m) → Set Z, -- @realizes B_j(the 2^m measurable partition cells)
      (∀ j, MeasurableSet (B j)) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (⋃ j, B j) = Set.univ ∧
      ∀ j i, (∫ z in B j, w i z ∂μ) =
        (1 / (2 ^ m : ℕ) : ℝ) * ∫ z, w i z ∂μ := by
  exact TopologyComponents.iterated_signed_bisection μ q f w hfamily hweights m

end Papers.GeneralFunctional
