module
public import Papers.GeneralFunctional.Helpers.ATEPartitions
public import Papers.GeneralFunctional.PairedBumpComponents
public import Papers.GeneralFunctional.ProofComponents

public section
open MeasureTheory
open scoped NNReal ENNReal
namespace Papers.GeneralFunctional.AteSeparationComponents

/-- Assume [the measurability requirements `∀ d, Measurable (ghat d)`](hyp:hgg), and [one margin strictly between zero and one half bounding both fitted probabilities and both arm means away from zero and one (`Assumptions.EstimatorMargin mhat ghat c`)](hyp:hb), and [the scalar inputs `εm, εg`](hyp:εm,εg), and [positivity `0 < r`](hyp:hr), and [the measurable paired-cell partition with its prescribed disjointness and coverage (`Definitions.IsPairedPartition B`)](hyp:hB), and [positive partition size, probability covariate reference, and cells balanced for the constant function and the centered fitted propensity (`Assumptions.AteSelectedPartition (PX : Measure X) mhat r B`)](hyp:hpartition). Then [The actual alternative arm contrast has the exact source separation,
using both balanced weights of the same partition](goal).

The conclusion in notation is `have mg := Definitions.AteAlternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB signs); Definitions.AteAlternativeTarget PX mg.2 = Definitions.AteAlternativeTarget PX ghat - 2 * ↑εm * ↑εg`. -/
theorem ate_separation_actual
    {X : Type*} [MeasurableSpace X] (PX : ProbabilityMeasure X)
    (mhat : X → ℝ) (ghat : Bool → X → ℝ)
    (hgg : ∀ d, Measurable (ghat d)) (c : ℝ)
    (hb : Assumptions.EstimatorMargin mhat ghat c)
    (εm εg : ℝ≥0) (r : ℕ) (hr : 0 < r)
    (B : Fin (2 ^ (r - 1)) × Bool → Set X)
    (hB : Definitions.IsPairedPartition B)
    (hpartition : Assumptions.AteSelectedPartition (PX : Measure X) mhat r B)
    (signs : Fin (2 ^ (r - 1)) → Bool) :
    let mg := Definitions.AteAlternatives mhat ghat εm εg
      (Definitions.AtePairedBump r hr B hB signs)
    Definitions.AteAlternativeTarget PX mg.2 =
      Definitions.AteAlternativeTarget PX ghat - 2 * (εm : ℝ) * (εg : ℝ) := by
  have hm : 0 < 2 ^ (r - 1) := by positivity
  let Δ := Definitions.AtePairedBump r hr B hB signs
  have hsquare : ∀ x, Δ x ^ 2 = 1 := by
    intro x
    exact PairedBumpComponents.bump_square_one hm B hB signs x
  have hw := hpartition.2.2.2 (fun x => 2 * mhat x - 1) (by simp)
  have hcenter : Integrable (fun x => Δ x * (2 * mhat x - 1)) (PX : Measure X) ∧
      (∫ x, Δ x * (2 * mhat x - 1) ∂(PX : Measure X)) = 0 :=
    PairedBumpComponents.weighted_bump_integrable_centered (PX : Measure X)
      hm B hB signs (fun x => 2 * mhat x - 1) hw.1
      (fun i => (hw.2 (i, true)).trans (hw.2 (i, false)).symm)
  have hgI : ∀ d, Integrable (ghat d) (PX : Measure X) := by
    intro d
    apply (integrable_const (1 : ℝ)).mono' (hgg d).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      have hg := hb.2.2.2 d x
      rw [Real.norm_eq_abs, abs_of_nonneg (hb.1.le.trans hg.1)]
      linarith [hb.1, hg.2]
  simpa [Definitions.AteAlternativeTarget, Definitions.AteAlternatives, Δ] using
    (ate_separation_integral (PX : Measure X) mhat (ghat false) (ghat true)
      Δ (εm : ℝ) (εg : ℝ) ((hgI true).sub (hgI false)) hcenter.1 hcenter.2
        (Filter.Eventually.of_forall hsquare))

end Papers.GeneralFunctional.AteSeparationComponents
