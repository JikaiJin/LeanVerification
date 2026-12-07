module
public import Papers.CateLrNov22.Prior.Helpers.Common

/-! Exact outside/held-out product law for the paper's finite-set folds.
Adapted from the preserved CrossFitProductLaw proof, using only Mathlib and
the current paper's sample law. Empty folds and empty training samples are allowed.
-/

@[expose] public section

namespace Papers.CateLrNov22.Prior.CrossFitProductLaw
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

variable {Z : Type*} [MeasurableSpace Z]

/-- For [observations taking values in Z](hyp:Z) and [a held-out index set I](hyp:I),
the [outside-data space](goal) consists of observations indexed by the sample
indices not belonging to I. -/
abbrev Outside {n : ℕ} (I : Finset (Fin n)) := {i : Fin n // i ∉ I} → Z

/-- For [observations taking values in Z](hyp:Z) and [a held-out index set I](hyp:I),
the [held-out reindexing map](goal) relabels observations indexed by I with
consecutive indices from zero to the size of I minus one. -/
def testReindex {n : ℕ} (I : Finset (Fin n)) : (I → Z) → (Fin I.card → Z) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin I.card => Z) I.equivFin

/-- For [observations taking values in Z](hyp:Z) and [a held-out index set I](hyp:I),
the [sample split](goal) maps a full sample to its observations outside I paired
with its observations inside I, reindexed consecutively. -/
def split {n : ℕ} (I : Finset (Fin n)) :
    (Fin n → Z) → Outside (Z := Z) I × (Fin I.card → Z) :=
  fun s => Prod.map id (testReindex I)
    (Prod.swap (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => Z) (fun i => i ∈ I) s))

/-- [The outside-data component of the sample split at any index outside the
held-out set equals the original sample observation at that index](goal). -/
lemma split_outside_apply {n : ℕ} (I : Finset (Fin n)) (s : Fin n → Z)
    (i : {i : Fin n // i ∉ I}) : (split I s).1 i = s i.1 := rfl

/-- [The held-out component of the sample split at a consecutive index equals
the original observation at the corresponding index in the held-out set](goal). -/
lemma split_test_apply {n : ℕ} (I : Finset (Fin n)) (s : Fin n → Z) (j : Fin I.card) :
    (split I s).2 j = s (I.equivFin.symm j).1 := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin I.card => Z)
    I.equivFin (fun i : I => s i.1) (I.equivFin.symm j)
  change ((MeasurableEquiv.piCongrLeft (fun _ : Fin I.card => Z) I.equivFin)
    (fun i : I => s i.1)) j = s (I.equivFin.symm j).1
  simpa only [Equiv.apply_symm_apply] using h

/-- [Summing values over the consecutively reindexed held-out observations gives
the same sum as summing over the original held-out index set](goal). -/
lemma sum_test_indices {n : ℕ} (I : Finset (Fin n)) (v : Fin n → ℝ) :
    (∑ j : Fin I.card, v (I.equivFin.symm j).1) = ∑ i ∈ I, v i := by
  calc
    _ = ∑ i : I, v i.1 := I.equivFin.symm.sum_comp (fun i : I => v i.1)
    _ = _ := by rw [Finset.univ_eq_attach, Finset.sum_attach]

/-- [Averaging a function of the outside data and each held-out observation over
the reindexed held-out sample equals averaging it over the original held-out index
set, with the outside data held fixed](goal). -/
lemma split_test_average {n : ℕ} (I : Finset (Fin n)) (s : Fin n → Z)
    (v : Outside (Z := Z) I → Z → ℝ) :
    (I.card : ℝ)⁻¹ * ∑ j : Fin I.card, v (split I s).1 ((split I s).2 j) =
      (I.card : ℝ)⁻¹ * ∑ i ∈ I, v (fun j => s j.1) (s i) := by
  simp_rw [split_test_apply]
  rw [sum_test_indices I (fun i => v (split I s).1 (s i))]
  rfl

/-- [Splitting an independent sample into outside observations and reindexed
held-out observations preserves its probability law, yielding the product of the
independent outside sample law and the independent held-out sample law](goal). -/
lemma measurePreserving_split {n : ℕ} (μ : Measure Z) [IsProbabilityMeasure μ]
    (I : Finset (Fin n)) :
    MeasurePreserving (split (Z := Z) I) (sampleLaw μ n)
      ((Measure.pi (fun _ : {i : Fin n // i ∉ I} => μ)).prod (sampleLaw μ I.card)) := by
  let : Fintype I := Subtype.fintype (fun i : Fin n => i ∈ I)
  have hbase := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => μ) (fun i => i ∈ I)
  have hswap := Measure.measurePreserving_swap
    (μ := Measure.pi (fun _ : I => μ)) (ν := Measure.pi (fun _ : {i : Fin n // i ∉ I} => μ))
  have htest : MeasurePreserving (testReindex (Z := Z) I)
      (Measure.pi (fun _ : I => μ)) (sampleLaw μ I.card) :=
    measurePreserving_piCongrLeft (fun _ : Fin I.card => μ) I.equivFin
  exact ((MeasurePreserving.id (Measure.pi (fun _ : {i : Fin n // i ∉ I} => μ))).prod htest).comp
    (hswap.comp hbase)

/-- [The map splitting a full sample into outside observations and consecutively
reindexed held-out observations is measurable](goal). -/
@[fun_prop] lemma measurable_split {n : ℕ} (μ : Measure Z) [IsProbabilityMeasure μ]
    (I : Finset (Fin n)) : Measurable (split (Z := Z) I) :=
  (measurePreserving_split μ I).measurable

/-- For [a measurable event in the outside-data and held-out-data coordinates](hyp:hE),
[the probability that the split original sample belongs to the event equals its
probability under the product of the outside and held-out sample laws](goal). -/
lemma measure_split_preimage {n : ℕ} (μ : Measure Z) [IsProbabilityMeasure μ]
    (I : Finset (Fin n)) (E : Set (Outside (Z := Z) I × (Fin I.card → Z)))
    (hE : MeasurableSet E) :
    sampleLaw μ n (split I ⁻¹' E) =
      ((Measure.pi (fun _ : {i : Fin n // i ∉ I} => μ)).prod (sampleLaw μ I.card)) E := by
  have h := measurePreserving_split μ I
  rw [← h.map_eq, Measure.map_apply h.measurable hE]

end
end Papers.CateLrNov22.Prior.CrossFitProductLaw
