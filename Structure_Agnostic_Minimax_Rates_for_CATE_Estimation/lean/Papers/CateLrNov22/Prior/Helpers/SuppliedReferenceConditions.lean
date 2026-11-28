module
public import Papers.CateLrNov22.Prior.Helpers.CrossFitDRLoss

/-! One-fold nuisance conditions for a fixed supplied reference. -/

@[expose] public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

/-- For [a sample of size n](hyp:n), the [single-fold partition](goal) assigns
all observations to its only fold. -/
def suppliedReferenceFold (n : ℕ) : Fin 1 → Finset (Fin n) := fun _ => Finset.univ

/-- If [the sample contains at least one observation](hyp:hn),
[the single fold containing all observations is balanced](goal). -/
lemma suppliedReferenceFold_balanced (n : ℕ) (hn : 1 ≤ n) :
    balancedFolds (suppliedReferenceFold n) := by
  refine ⟨le_rfl, hn, ?_, ?_⟩
  · intro i
    exact ⟨0, Finset.mem_univ _, fun k _ => Subsingleton.elim _ _⟩
  · intro j k
    simp [suppliedReferenceFold]

/-- [The cross-fitted loss with one fold, the supplied reference nuisances,
overlap constant c, and outcome bounds zero and one equals the reference loss
for the same sample and treatment-effect function](goal). -/
lemma suppliedReference_crossFitLoss {d n : ℕ} (c : ℝ) (ref : Candidate (Cube d))
    (s : Sample (Cube d) n) (theta : Cube d → ℝ) :
    crossFitLoss (suppliedReferenceFold n)
      (nuisanceRegression _ (.inl (ref.2, ref.1)))
      (nuisancePropensity _ (.inl (ref.2, ref.1))) c 0 1 s theta =
      referenceLoss c ref s theta := by
  simp only [crossFitLoss, Fin.sum_univ_one, suppliedReferenceFold]
  rfl

set_option maxHeartbeats 800000 in
/-- For [a nuisance norm exponent r](hyp:r), suppose [the sample size is positive](hyp:n1), [r is at least two](hyp:hr),
[c is positive](hyp:hc), [c is less than one quarter](hyp:_hc1),
[delta is positive](hyp:hdelt), and [delta is less than one](hyp:hdelt1).
If [the reference nuisances are measurable](hyp:href) and
[satisfy the estimator boundedness conditions with margin c](hyp:hmarg),
[the design law is the uniform cube measure](hyp:hdesign),
[the outcome regressions agree almost everywhere with those of the chosen local alternative](hyp:hreg),
[the propensity agrees almost everywhere with that alternative's propensity](hyp:hprop),
[consistency holds](hyp:hcons), [treatment is conditionally independent of potential outcomes](hyp:hind),
[overlap holds at c](hyp:hover), and [the observed outcome lies between zero and one with bound one](hyp:hy),
then [the upper observation conditions hold for the single fold and supplied
reference nuisances, with errors eg and em, confidence delta, and nuisance
failure probability zero on the entire sample space](goal). -/
lemma suppliedReference_conditions {d n : ℕ} (n1 : 1 ≤ n)
    (r : ℝ≥0∞) (hr : 2 ≤ r) (c eg em delta : ℝ)
    (hc : 0 < c) (_hc1 : c < 1/4) (hdelt : 0 < delta) (hdelt1 : delta < 1)
    (ref : Candidate (Cube d)) (href : measurablePair ref)
    (hmarg : assumption_estimator_bounded (cubeMeasure d) c ref)
    (z : local_set_2 r c eg em ref)
    (P : Causalean.PO.POSystem.{0,0,0}) (S : ObservationSystem (P := P) (X := Cube d))
    (hdesign : designLaw S = cubeMeasure d)
    (hreg : ∀ a, outcomeRegression S a =ᵐ[cubeMeasure d] z.pair.1.2 a)
    (hprop : propensity S =ᵐ[cubeMeasure d] z.pair.1.1)
    (hcons : assumption_unconfoundedness_consistency S)
    (hind : assumption_unconfoundedness_independence S)
    (hover : overlapAt S c) (hy : intervalOutcome S 0 1 1) :
    upperObservationConditions S r (suppliedReferenceFold n) (.inl (ref.2, ref.1))
      c 0 1 1 eg em delta 0 Set.univ := by
  have hgclip (s : Sample (Cube d) n) (k : Fin 1) (a : Bool) :
      clippedRegression (suppliedReferenceFold n)
        (nuisanceRegression _ (.inl (ref.2, ref.1))) 0 1 s k a =ᵐ[cubeMeasure d] ref.2 a := by
    filter_upwards [hmarg.2.2.2 a] with x hx
    change min (max (ref.2 a x) 0) 1 = ref.2 a x
    rw [max_eq_left (by linarith), min_eq_left (by linarith)]
  have hmclip (s : Sample (Cube d) n) (k : Fin 1) :
      clippedPropensity (suppliedReferenceFold n)
        (nuisancePropensity _ (.inl (ref.2, ref.1))) c s k =ᵐ[cubeMeasure d] ref.1 := by
    filter_upwards [hmarg.2.2.1] with x hx
    change min (max (ref.1 x) c) (1-c) = ref.1 x
    rw [max_eq_left (by linarith), min_eq_left (by linarith)]
  let : IsProbabilityMeasure S.P_Z := (observation_loss_law S 0 1 1 hy).1
  let : IsProbabilityMeasure (sampleLaw S.P_Z n) := by unfold sampleLaw; infer_instance
  refine ⟨hr, suppliedReferenceFold_balanced n n1, ?_, ?_, hcons, hind, hover,
    (by exact (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hr), ?_,
    ⟨z.pair.2.2.2.2.1, z.pair.2.2.2.2.2.1⟩, ?_, hy, hcons, hdelt, hdelt1⟩
  · intro k
    dsimp [nuisanceRegression]
    have h : Measurable (fun p : Bool × Cube d => ref.2 p.1 p.2) :=
      measurable_from_prod_countable_right (fun a => href.2 a)
    exact h.comp measurable_snd
  · intro k
    dsimp [nuisancePropensity]
    exact href.1.comp measurable_snd
  · refine ⟨MeasurableSet.univ, le_rfl, zero_le_one, ?_, ?_⟩
    · simp only [sub_zero, ENNReal.ofReal_one, measure_univ, le_refl]
    · intro s hs
      constructor
      · intro k a
        rw [hdesign]
        have heq : (fun x => clippedRegression (suppliedReferenceFold n)
            (nuisanceRegression _ (.inl (ref.2, ref.1))) 0 1 s k a x - outcomeRegression S a x)
            =ᵐ[cubeMeasure d] (fun x => ref.2 a x-z.pair.1.2 a x) :=
          (hgclip s k a).sub (hreg a)
        rw [eLpNorm_congr_ae heq]
        change eLpNorm (ref.2 a - z.pair.1.2 a) r (cubeMeasure d) ≤ _
        rw [eLpNorm_sub_comm]
        exact z.pair.2.2.2.2.2.2.2.1 a
      · intro k
        rw [hdesign]
        have heq : (fun x => clippedPropensity (suppliedReferenceFold n)
            (nuisancePropensity _ (.inl (ref.2, ref.1))) c s k x - propensity S x)
            =ᵐ[cubeMeasure d] (fun x => ref.1 x-z.pair.1.1 x) :=
          (hmclip s k).sub hprop
        rw [eLpNorm_congr_ae heq]
        change eLpNorm (ref.1 - z.pair.1.1) r (cubeMeasure d) ≤ _
        rw [eLpNorm_sub_comm]
        exact z.pair.2.2.2.2.2.2.2.2.1
  · exact ⟨fun _ => rfl, rfl, rfl⟩

end
end Papers.CateLrNov22.Prior
