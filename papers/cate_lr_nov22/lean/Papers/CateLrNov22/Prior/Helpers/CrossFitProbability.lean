module
public import Papers.CateLrNov22.Prior.Helpers.CrossFitProductLaw

/-! Transfer of measurable training/test events to the actual sample law and
the simultaneous finite-fold probability bound used by the master inequality.
Sectionwise concentration and joint measurability are explicit obligations:
no arbitrary choice of sectionwise good sets is treated as jointly measurable.
-/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

variable {T Z : Type*} [MeasurableSpace T] [MeasurableSpace Z]

/-- For [a probability lower bound a](hyp:a), if [a training/test event is jointly measurable](hyp:hE) and [every section
obtained by fixing the training data has test probability at least a](hyp:hsection),
then [its probability under the product of the training and test laws is at least a](goal). -/
lemma crossFit_product_event_lower (ν : Measure T) [IsProbabilityMeasure ν]
    (μ : Measure Z) [IsProbabilityMeasure μ] (E : Set (T × Z)) (hE : MeasurableSet E)
    (a : ℝ≥0∞) (hsection : ∀ t, a ≤ μ (Prod.mk t ⁻¹' E)) : a ≤ (ν.prod μ) E := by
  rw [Measure.prod_apply hE]
  calc
    a = ∫⁻ _t, a ∂ν := by simp
    _ ≤ _ := lintegral_mono hsection

/-- For [a probability lower bound a](hyp:a), if [an event in the outside-data and held-out-data coordinates is measurable](hyp:hE)
and [every section at fixed outside data has held-out sample probability at least
a](hyp:hsection), then [its preimage under the sample split is measurable and has
probability at least a under the original independent sample law](goal). -/
lemma crossFit_fold_probability_of_sections {n : ℕ} (μ : Measure Z)
    [IsProbabilityMeasure μ] (I : Finset (Fin n))
    (E : Set (CrossFitProductLaw.Outside (Z := Z) I × (Fin I.card → Z)))
    (hE : MeasurableSet E) (a : ℝ≥0∞)
    (hsection : ∀ t, a ≤ sampleLaw μ I.card (Prod.mk t ⁻¹' E)) :
    MeasurableSet (CrossFitProductLaw.split I ⁻¹' E) ∧
      a ≤ sampleLaw μ n (CrossFitProductLaw.split I ⁻¹' E) := by
  let : IsProbabilityMeasure (sampleLaw μ I.card) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin I.card => μ))
  constructor
  · exact hE.preimage (CrossFitProductLaw.measurable_split μ I)
  · rw [CrossFitProductLaw.measure_split_preimage μ I E hE]
    exact crossFit_product_event_lower _ _ E hE a hsection

/-- With [a positive number L of folds](hyp:hL) and [a nonnegative error budget
delta](hyp:hdelta), if [each fold event is measurable](hyp:hm) and [each has
probability at least one minus delta divided by L](hyp:hp), then [their intersection
is measurable and has probability at least one minus delta](goal). -/
lemma crossFit_finite_fold_event_probability {L : ℕ} (hL : 0 < L)
    (μ : Measure Z) [IsProbabilityMeasure μ] (delta : ℝ) (hdelta : 0 ≤ delta)
    (F : Fin L → Set Z) (hm : ∀ k, MeasurableSet (F k))
    (hp : ∀ k, 1 - ENNReal.ofReal (delta / (L : ℝ)) ≤ μ (F k)) :
    MeasurableSet (⋂ k, F k) ∧ 1 - ENNReal.ofReal delta ≤ μ (⋂ k, F k) := by
  classical
  have hc (k : Fin L) : μ (F k)ᶜ ≤ ENNReal.ofReal (delta / (L : ℝ)) := by
    rw [prob_compl_eq_one_sub (hm k)]
    exact (tsub_le_tsub_left (hp k) 1).trans tsub_tsub_le
  have hs : ∑ k : Fin L, ENNReal.ofReal (delta / (L : ℝ)) = ENNReal.ofReal delta := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => div_nonneg hdelta (Nat.cast_nonneg L))]
    congr 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ delta (by exact_mod_cast hL.ne')
  have hcomp : μ (⋂ k, F k)ᶜ ≤ ENNReal.ofReal delta := by
    rw [Set.compl_iInter]
    calc
      _ ≤ ∑ k : Fin L, μ (F k)ᶜ := measure_iUnion_fintype_le μ _
      _ ≤ ∑ _k : Fin L, ENNReal.ofReal (delta / (L : ℝ)) :=
        Finset.sum_le_sum (fun k _ => hc k)
      _ = _ := hs
  have hmF : MeasurableSet (⋂ k, F k) := MeasurableSet.iInter hm
  refine ⟨hmF, (tsub_le_tsub_left hcomp 1).trans_eq ?_⟩
  rw [prob_compl_eq_one_sub hmF, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]

/-- With [a positive number L of folds](hyp:hL), consider [one outside-data and
held-out-data event for each fold](hyp:E) such that [each event is jointly
measurable](hyp:hE). If [delta is nonnegative](hyp:hdelta) and [every section at
fixed outside data has held-out sample probability at least one minus delta
divided by L](hyp:hsection), then [the event that all split samples satisfy their
fold events is measurable under the original sample law and has probability at
least one minus delta](goal). -/
lemma crossFit_all_folds_probability_of_sections {n L : ℕ} (hL : 0 < L)
    (μ : Measure Z) [IsProbabilityMeasure μ] (fold : Fin L → Finset (Fin n))
    (E : ∀ k, Set (CrossFitProductLaw.Outside (Z := Z) (fold k) ×
      (Fin (fold k).card → Z))) (hE : ∀ k, MeasurableSet (E k))
    (delta : ℝ) (hdelta : 0 ≤ delta)
    (hsection : ∀ k t, ENNReal.ofReal (1 - delta / (L : ℝ)) ≤
      sampleLaw μ (fold k).card (Prod.mk t ⁻¹' E k)) :
    MeasurableSet {s | ∀ k, CrossFitProductLaw.split (fold k) s ∈ E k} ∧
      ENNReal.ofReal (1 - delta) ≤
        sampleLaw μ n {s | ∀ k, CrossFitProductLaw.split (fold k) s ∈ E k} := by
  let : IsProbabilityMeasure (sampleLaw μ n) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin n => μ))
  have hfold (k) := crossFit_fold_probability_of_sections μ (fold k) (E k) (hE k)
    (ENNReal.ofReal (1 - delta / (L : ℝ))) (hsection k)
  have hp (k) : 1 - ENNReal.ofReal (delta / (L : ℝ)) ≤
      sampleLaw μ n (CrossFitProductLaw.split (fold k) ⁻¹' E k) := by
    simpa only [ENNReal.ofReal_sub 1 (div_nonneg hdelta (Nat.cast_nonneg L)),
      ENNReal.ofReal_one] using (hfold k).2
  have h := crossFit_finite_fold_event_probability hL (sampleLaw μ n) delta hdelta
    (fun k => CrossFitProductLaw.split (fold k) ⁻¹' E k) (fun k => (hfold k).1) hp
  have heq : {s | ∀ k, CrossFitProductLaw.split (fold k) s ∈ E k} =
      ⋂ k, CrossFitProductLaw.split (fold k) ⁻¹' E k := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
  rw [heq, ENNReal.ofReal_sub 1 hdelta, ENNReal.ofReal_one]
  exact h

end
end Papers.CateLrNov22.Prior
