module
public import Papers.GeneralFunctional.Helpers.Slices
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Ring

public section
open MeasureTheory
namespace Papers.GeneralFunctional.PairedBumpComponents
variable {X : Type*} [MeasurableSpace X] {m : ℕ}

/-- Assume [`m` is positive](hyp:hm); [the cells form the specified complete disjoint measurable paired partition (`Definitions.IsPairedPartition B`)](hyp:hB); [`x` belongs to `B (j, d)`](hyp:hx). Then [On the specified paired cell, the bump equals the coordinate-sign value times the cell-sign value](goal). -/
lemma bump_at_cell (hm : 0 < m) (B : Fin m × Bool → Set X)
    (hB : Definitions.IsPairedPartition B) (signs : Fin m → Bool)
    (j : Fin m) (d : Bool) (x : X) (hx : x ∈ B (j, d)) :
    Definitions.GeneralPairedBump m hm B hB signs x =
      (if signs j then (1 : ℝ) else -1) * (if d then (1 : ℝ) else -1) := by
  classical
  have hout (u : Fin m × Bool) (hu : u ≠ (j, d)) : x ∉ B u :=
    fun hu_mem => Set.disjoint_left.mp (hB.2.1 u (j, d) hu) hu_mem hx
  unfold Definitions.GeneralPairedBump
  rw [Finset.sum_eq_single j]
  · cases d
    · simp [Set.indicator_of_mem hx,
        Set.indicator_of_notMem (hout (j, true) (by simp))]
    · simp [Set.indicator_of_mem hx,
        Set.indicator_of_notMem (hout (j, false) (by simp))]
  · intro i _ hij
    have htrue : (i, true) ≠ (j, d) := fun h => hij (congrArg Prod.fst h)
    have hfalse : (i, false) ≠ (j, d) := fun h => hij (congrArg Prod.fst h)
    simp [Set.indicator_of_notMem (hout (i, true) htrue),
      Set.indicator_of_notMem (hout (i, false) hfalse)]
  · simp

/-- Assume [positivity `0 < m`](hyp:hm), and [the measurable paired-cell partition with its prescribed disjointness and coverage (`Definitions.IsPairedPartition B`)](hyp:hB). Then [The paired sign bump has square one at every point](goal).

The conclusion in notation is `Definitions.GeneralPairedBump m hm B hB signs x ^ 2 = 1`. -/
lemma bump_square_one (hm : 0 < m) (B : Fin m × Bool → Set X)
    (hB : Definitions.IsPairedPartition B) (signs : Fin m → Bool) (x : X) :
    Definitions.GeneralPairedBump m hm B hB signs x ^ 2 = 1 := by
  have hx : x ∈ ⋃ u, B u := by rw [hB.2.2]; trivial
  obtain ⟨⟨j, d⟩, hcell⟩ := Set.mem_iUnion.mp hx
  rw [bump_at_cell hm B hB signs j d x hcell]
  cases signs j <;> cases d <;> norm_num

/-- Assume [positivity of `m`](hyp:hm); [measurable, pairwise disjoint paired cells covering the covariate space (`Definitions.IsPairedPartition B`)](hyp:hB). Then [The finite paired partition bump is measurable](goal).

In notation: `Measurable (Definitions.GeneralPairedBump m hm B hB signs)`. -/
lemma bump_measurable (hm : 0 < m) (B : Fin m × Bool → Set X)
    (hB : Definitions.IsPairedPartition B) (signs : Fin m → Bool) :
    Measurable (Definitions.GeneralPairedBump m hm B hB signs) := by
  classical
  unfold Definitions.GeneralPairedBump
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul
    ((measurable_const.indicator (hB.1 (i, true))).sub
      (measurable_const.indicator (hB.1 (i, false))))

/-- With [strict positivity of `m`](hyp:hm); [measurability, pairwise disjointness and full coverage of the paired cells for `B`](hyp:hB); [absolute integrability of `w` under `μ`](hyp:hw); [for every `(i : Fin m)`, the equality `∫ (x : X) in B (i, true), w x ∂μ = ∫ (x : X) in B (i, false), w x ∂μ`](hyp:hbalance), [Equal weighted masses in each paired cell center the actual bump](goal). -/
theorem weighted_bump_integrable_centered (μ : Measure X)
    (hm : 0 < m) (B : Fin m × Bool → Set X)
    (hB : Definitions.IsPairedPartition B) (signs : Fin m → Bool)
    (w : X → ℝ) (hw : Integrable w μ)
    (hbalance : ∀ i, (∫ x in B (i, true), w x ∂μ) = ∫ x in B (i, false), w x ∂μ) :
    Integrable (fun x => Definitions.GeneralPairedBump m hm B hB signs x * w x) μ ∧
      (∫ x, Definitions.GeneralPairedBump m hm B hB signs x * w x ∂μ) = 0 := by
  classical
  let F : Fin m → X → ℝ := fun i x => (if signs i then (1 : ℝ) else -1) *
    ((B (i, true)).indicator w x - (B (i, false)).indicator w x)
  have hF : ∀ i, Integrable (F i) μ := fun i =>
    ((hw.indicator (hB.1 (i, true))).sub (hw.indicator (hB.1 (i, false)))).const_mul _
  have heq (x : X) : Definitions.GeneralPairedBump m hm B hB signs x * w x = ∑ i, F i x := by
    unfold Definitions.GeneralPairedBump
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [F]
    by_cases ht : x ∈ B (i, true) <;> by_cases hf : x ∈ B (i, false) <;>
      simp [ht, hf]
  have hi : Integrable (fun x => ∑ i, F i x) μ := integrable_finsetSum _ fun i _ => hF i
  refine ⟨hi.congr (Filter.Eventually.of_forall fun x => (heq x).symm), ?_⟩
  calc
    _ = ∫ x, ∑ i, F i x ∂μ := integral_congr_ae (Filter.Eventually.of_forall heq)
    _ = ∑ i, ∫ x, F i x ∂μ := integral_finsetSum _ fun i _ => hF i
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      dsimp only [F]
      rw [integral_const_mul, integral_sub (hw.indicator (hB.1 (i, true)))
        (hw.indicator (hB.1 (i, false))), integral_indicator (hB.1 (i, true)),
        integral_indicator (hB.1 (i, false)), hbalance i]
      simp

end Papers.GeneralFunctional.PairedBumpComponents
