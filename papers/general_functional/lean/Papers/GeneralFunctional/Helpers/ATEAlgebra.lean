module

public import Papers.GeneralFunctional.Helpers.ATEPartitions
public import Papers.GeneralFunctional.AteMixtureComponents
public import Papers.GeneralFunctional.AteSeparationComponents
public import Papers.GeneralFunctional.AteFeasibilityComponents

/-!
# Exact ATE mixture, feasibility, and target separation
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional


-- @env: S7
variable {K r : ℕ} (PX : ProbabilityMeasure (AteCube K))
  -- @realizes P_X(the fixed uniform cube covariate probability law)
  (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
  (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ)
  (hmg : Measurable mhat) (hgg : ∀ d, Measurable (ghat d))
  (c : ℝ) (hb : Assumptions.EstimatorMargin mhat ghat c)
  (hr : 0 < r) (B : Fin (2 ^ (r - 1)) × Bool → Set (AteCube K))
  (hB : Definitions.IsPairedPartition B) (εm εg : ℝ≥0)

include hU hmg hgg hb

-- @node: lem:mixture-dist-equal
/-- [Equality of the one-observation mixture of the exact Bernoulli densities](goal). -/
lemma MixtureDistEqual (o : (AteCube K × Bool) × Bool) :
    ateBinaryDensity mhat ghat o =
      ∫ signs, ateBinaryDensity
        (Definitions.AteAlternatives mhat ghat εm εg
          (Definitions.AtePairedBump r hr B hB signs)).1
        (Definitions.AteAlternatives mhat ghat εm εg
          (Definitions.AtePairedBump r hr B hB signs)).2 o
        ∂Definitions.AteMixingMeasure r hr := by
  exact AteMixtureComponents.ate_mixture_density_equal mhat ghat εm εg r hr B hB o

-- keep: Currently unused saved-checkpoint/API compatibility endpoint InsideUncertaintySet in ATEAlgebra; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [both alternative error radii at most the overlap margin (`Assumptions.AteAlternativeRadiiSmall εm εg c`)](hyp:hs). Then [Probability ranges and all three L2 constraints, including zero radii](goal).

The conclusion in notation is `have mg := Definitions.AteAlternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB signs); IsAteNuisancePair mg.1 mg.2 ∧ Assumptions.AteNuisanceEstimationError PX mg.1 mhat mg.2 ghat εm εg`. -/
lemma InsideUncertaintySet
    (hs : Assumptions.AteAlternativeRadiiSmall εm εg c)
    (signs : Fin (2 ^ (r - 1)) → Bool) :
    let mg := Definitions.AteAlternatives mhat ghat εm εg
      (Definitions.AtePairedBump r hr B hB signs)
    IsAteNuisancePair mg.1 mg.2 ∧
      Assumptions.AteNuisanceEstimationError PX mg.1 mhat mg.2 ghat εm εg := by
  exact AteFeasibilityComponents.ate_alternatives_feasible PX mhat ghat hmg hgg c hb εm εg hs
    r hr B hB signs

-- keep: Currently unused saved-checkpoint/API compatibility endpoint AteSeparation in ATEAlgebra; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [the balanced selected ATE partition (`Assumptions.AteSelectedPartition (↑PX) mhat r B`)](hyp:hpartition). Then [For the specified sign vector, the paired-bump alternative ATE target equals the fitted ATE target minus exactly 2εmεg](goal).

In notation: `have mg := Definitions.AteAlternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB signs); Definitions.AteAlternativeTarget PX mg.2 = Definitions.AteAlternativeTarget PX ghat - 2 * ↑εm * ↑εg`. -/
lemma AteSeparation
    (hpartition : Assumptions.AteSelectedPartition (PX : Measure (AteCube K)) mhat r B)
    (signs : Fin (2 ^ (r - 1)) → Bool) :
    let mg := Definitions.AteAlternatives mhat ghat εm εg
      (Definitions.AtePairedBump r hr B hB signs)
    Definitions.AteAlternativeTarget PX mg.2 =
      Definitions.AteAlternativeTarget PX ghat - 2 * (εm : ℝ) * (εg : ℝ) := by
  exact AteSeparationComponents.ate_separation_actual PX mhat ghat hgg c hb εm εg r hr B hB
    hpartition signs

end Papers.GeneralFunctional
