module
public import Papers.GeneralFunctional.Helpers.ATEModel
public import Papers.GeneralFunctional.Helpers.Slices
public import Papers.GeneralFunctional.UniformSymmetryComponents
public import Mathlib.Tactic.Ring

public section
open MeasureTheory
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.AteMixtureComponents

/-- With [the nonnegative parameter `εm, εg`](hyp:εm,εg); [strict positivity of `r`](hyp:hr); [measurability, pairwise disjointness and full coverage of the paired cells for `B`](hyp:hB), [The actual ATE density construction averages to the anchor density.
The polynomial identity needs no positive radius or division](goal). -/
theorem ate_mixture_density_equal
    {X : Type*} [MeasurableSpace X]
    (mhat : X → ℝ) (ghat : Bool → X → ℝ)
    (εm εg : ℝ≥0) (r : ℕ) (hr : 0 < r)
    (B : Fin (2 ^ (r - 1)) × Bool → Set X)
    (hB : Definitions.IsPairedPartition B) (o : (X × Bool) × Bool) :
    ateBinaryDensity mhat ghat o =
      ∫ signs, ateBinaryDensity
        (Definitions.AteAlternatives mhat ghat εm εg
          (Definitions.AtePairedBump r hr B hB signs)).1
        (Definitions.AteAlternatives mhat ghat εm εg
          (Definitions.AtePairedBump r hr B hB signs)).2 o
        ∂Definitions.AteMixingMeasure r hr := by
  classical
  let e : (Fin (2 ^ (r - 1)) → Bool) ≃ (Fin (2 ^ (r - 1)) → Bool) :=
    { toFun := fun signs i => !(signs i)
      invFun := fun signs i => !(signs i)
      left_inv := fun signs => by funext i; simp
      right_inv := fun signs => by funext i; simp }
  have hflip (signs : Fin (2 ^ (r - 1)) → Bool) (x : X) :
      Definitions.AtePairedBump r hr B hB (e signs) x =
        -Definitions.AtePairedBump r hr B hB signs x := by
    unfold Definitions.AtePairedBump
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases hs : signs i <;> simp [e, hs]
  unfold Definitions.AteMixingMeasure
  symm
  apply UniformSymmetryComponents.uniform_integral_of_central_symmetry e
  intro signs
  simp only [Definitions.AteAlternatives, hflip, ateBinaryDensity]
  cases hd : o.1.2 <;> cases hy : o.2 <;> simp <;> ring

end Papers.GeneralFunctional.AteMixtureComponents
