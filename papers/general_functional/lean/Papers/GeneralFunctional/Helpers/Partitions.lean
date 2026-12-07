module

public import Papers.GeneralFunctional.Helpers.PartitionModel
public import Papers.GeneralFunctional.TopologyComponents

/-!
# Continuity and oddness of the signed-integral map

Definitions live in PartitionModel; the independent proof components avoid
any circular dependency on these two public interface lemmas.
-/

public section

open MeasureTheory

namespace Papers.GeneralFunctional

variable {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint signedIntegralMap_continuous in Partitions; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For a [function family](hyp:f) satisfying [bounded measurability and null zero sets of nonzero combinations](hyp:hf), and [weights](hyp:w) satisfying [integrability](hyp:hw), [the signed integral vector is continuous on the unit coefficient sphere](goal). The weights may have either sign. -/
lemma signedIntegralMap_continuous {q : ℕ}
    (f : Fin (q + 1) → Z → ℝ) (w : Fin q → Z → ℝ)
    (hf : Assumptions.HamSandwichFunctionFamily μ q f)
    (hw : Assumptions.HamSandwichIntegrableWeights μ q w) :
    Continuous (signedIntegralMap μ f w) := by
  exact TopologyComponents.signed_integral_map_continuous μ f w hf hw

-- keep: Currently unused saved-checkpoint/API compatibility endpoint signedIntegralMap_odd in Partitions; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For a [function family](hyp:f) and [weight family](hyp:w), under the [function-family condition](hyp:_hf) and [weight integrability](hyp:_hw), [the signed integral vector is odd](goal). Replacing a coefficient vector by its antipode negates every coordinate of the integral vector, including when the weight family is empty. -/
lemma signedIntegralMap_odd {q : ℕ}
    (f : Fin (q + 1) → Z → ℝ) (w : Fin q → Z → ℝ)
    (_hf : Assumptions.HamSandwichFunctionFamily μ q f)
    (_hw : Assumptions.HamSandwichIntegrableWeights μ q w) :
    ∀ a, signedIntegralMap μ f w (-a) = -signedIntegralMap μ f w a := by
  exact TopologyComponents.signed_integral_map_odd μ f w

end Papers.GeneralFunctional
