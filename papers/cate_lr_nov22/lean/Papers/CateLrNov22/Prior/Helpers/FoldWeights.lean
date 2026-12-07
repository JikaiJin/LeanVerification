module
public import Papers.CateLrNov22.Prior.Helpers.Observation

/-! Cardinality and normalized weights of the balanced cross-fitting partition. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped BigOperators
noncomputable section

/-- If [the folds form a balanced partition of the n observations](hyp:hfold),
then [their cardinalities sum to n](goal). -/
lemma balancedFolds_sum_card {n L : ℕ} (fold : Fin L → Finset (Fin n))
    (hfold : balancedFolds fold) : ∑ k, (fold k).card = n := by
  classical
  have hdisj : (↑(Finset.univ : Finset (Fin L)) : Set (Fin L)).PairwiseDisjoint fold := by
    intro j hj k hk hjk
    apply Finset.disjoint_left.mpr
    intro i hij hik
    obtain ⟨a, ha, hu⟩ := hfold.2.2.1 i
    exact hjk ((hu j hij).trans (hu k hik).symm)
  have hcover : Finset.univ.biUnion fold = (Finset.univ : Finset (Fin n)) := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact (hfold.2.2.1 i).exists
  have hcard := Finset.card_biUnion hdisj
  rw [hcover] at hcard
  simpa using hcard.symm

/-- If [the L folds form a balanced partition of n observations](hyp:hfold) and
[n is at least twice L](hyp:hn), then [every fold contains at least n/(2L) observations](goal). -/
lemma balancedFolds_card_lower {n L : ℕ} (fold : Fin L → Finset (Fin n))
    (hfold : balancedFolds fold) (hn : 2*L ≤ n) :
    ∀ k, (n : ℝ)/(2*L) ≤ (fold k).card := by
  intro k
  have hsum := balancedFolds_sum_card fold hfold
  have hupper : n ≤ L * ((fold k).card + 1) := by
    calc
      n = ∑ j, (fold j).card := hsum.symm
      _ ≤ ∑ j : Fin L, ((fold k).card + 1) :=
        Finset.sum_le_sum (fun j _ => hfold.2.2.2 j k)
      _ = L * ((fold k).card + 1) := by simp
  have hm : 1 ≤ (fold k).card := by
    by_contra h
    have hz : (fold k).card = 0 := by omega
    simp only [hz, zero_add, mul_one] at hupper
    have hL := hfold.1
    omega
  have hbound : n ≤ 2*L*(fold k).card := by
    calc
      n ≤ L * ((fold k).card + 1) := hupper
      _ ≤ L * (2*(fold k).card) := Nat.mul_le_mul_left L (by omega)
      _ = 2*L*(fold k).card := by ring
  have hL : 0 < (L : ℝ) := by exact_mod_cast (by have := hfold.1; omega : 0 < L)
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2*L)).mpr
  have hboundR : (n : ℝ) ≤ 2*(L : ℝ)*((fold k).card : ℝ) := by exact_mod_cast hbound
  nlinarith

variable {P : Causalean.PO.POSystem} {X : Type*} [MeasurableSpace X]
/-- If [the L folds form a balanced partition of n observations](hyp:hfold) and
[n is at least twice L](hyp:hn), then [the cross-fitting weights sum to one and
every fold contains at least n/(2L) observations](goal), for any observation system,
fold regression and propensity estimates, clipping thresholds and sample. -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma cross_fitting_weights (S : ObservationSystem (P := P) (X := X)) {n L : ℕ}
    (fold : Fin L → Finset (Fin n)) (hfold : balancedFolds fold) (hn : 2*L ≤ n)
    (rawG : FoldRegression (X := X) fold) (rawM : FoldPropensity (X := X) fold)
    (co Ymin Ymax : ℝ) (sample : Sample X n) :
    (∑ k, (crossFittingErrorValues S fold rawG rawM co Ymin Ymax sample).1 k) = 1 ∧
    ∀ k, (n : ℝ)/(2*L) ≤ (fold k).card  := by
  have hsum := balancedFolds_sum_card fold hfold
  have hnpos : 0 < n := lt_of_lt_of_le (by have := hfold.1; omega : 0 < L) hfold.2.1
  constructor
  · change (∑ k, ((fold k).card : ℝ) / n) = 1
    rw [← Finset.sum_div]
    have hsumR : (∑ k, ((fold k).card : ℝ)) = (n : ℝ) := by exact_mod_cast hsum
    rw [hsumR, div_self (by exact_mod_cast (Nat.ne_of_gt hnpos))]
  · exact balancedFolds_card_lower fold hfold hn
end
end Papers.CateLrNov22.Prior
