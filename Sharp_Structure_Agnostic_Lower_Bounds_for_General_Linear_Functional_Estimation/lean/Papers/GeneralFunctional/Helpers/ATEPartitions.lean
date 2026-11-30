module

public import Papers.GeneralFunctional.Helpers.Alternatives
public import Papers.GeneralFunctional.Helpers.ATEModel

/-!
# The fixed ATE partition and mixture-size domain
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional


variable {X : Type*} [MeasurableSpace X]
namespace Assumptions
/-- Assume [the reference measure `μX`](hyp:μX); [the function `mhat` of type `X → ℝ`](hyp:mhat); [the natural-number parameter `r`](hyp:r); [the indexed cell family `B`](hyp:B). Then [The selected-partition condition requires positive `r`, a probability reference, and cells balancing both the constant-one weight and `2 * mhat - 1`](goal).

Both weights are balanced in every cell of the same complete partition. -/
def AteSelectedPartition (μX : Measure X) (mhat : X → ℝ) (r : ℕ)
    (B : Fin (2 ^ (r - 1)) × Bool → Set X) : Prop :=
  0 < r ∧ IsProbabilityMeasure μX ∧
    BalancedCells μX B {fun _ => 1, fun x => 2 * mhat x - 1}
-- keep: Currently unused saved-checkpoint/API compatibility endpoint Pin15 in ATEPartitions; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [the natural-number parameter `K`](hyp:K); [the probability law `PX`](hyp:PX). Then [The fixed-cube reference condition identifies `PX` with the product unit-cube reference measure](goal).

The fixed uniform cube law and the same balanced, fixed-sign integrals. -/
def Pin15 (K : ℕ) (PX : ProbabilityMeasure (AteCube K)) : Prop :=
  (PX : Measure (AteCube K)) = ateCubeReference K
-- @node: ass:ate-hellinger-partition-size
/-- Assume [the natural-number parameters `M n`](hyp:M,n); [the real parameters `c δ`](hyp:c,δ). Then [The partition-size condition requires positive `δ`, `c`, and `n`, and `M` at least the maximum of `n` and `2 * (exp (2 * c⁻¹ ^ 2) / 2) * n ^ 2 / (c ^ 4 * δ)`](goal).

C(A)=exp(A)/2 at A=2/c², retaining positive tolerance and sample domain. -/
def AteHellingerPartitionSize (M n : ℕ) (c δ : ℝ) : Prop :=
  0 < δ ∧ 0 < c ∧ 0 < n ∧
    max (n : ℝ) (2 * (Real.exp (2 * c⁻¹ ^ 2) / 2) * (n : ℝ) ^ 2 / (c ^ 4 * δ)) ≤ (M : ℝ)
end Assumptions

end Papers.GeneralFunctional
