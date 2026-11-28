module
public import Papers.CateLrNov22.Prior.Helpers.CrossFitObservationLoss

/-! Concentration for the actual clipped, outside-fold DR pseudo-outcomes. -/

@[expose] public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

variable {X : Type*} [MeasurableSpace X] {n L : ℕ}

/-- For [a covariate space](hyp:X), [a sample size](hyp:n), [a number of
folds](hyp:L), [evaluation folds](hyp:fold), [foldwise outcome-regression training
rules](hyp:rawG), [foldwise propensity training rules](hyp:rawM), [a propensity
clipping threshold](hyp:co), [lower](hyp:Ymin) and [upper outcome clipping
endpoints](hyp:Ymax), [a selected fold](hyp:k), [its outside-fold training
observations](hyp:t), and [a fresh observation](hyp:z), [the outside-fold doubly
robust pseudo-outcome](goal) is the fitted treatment contrast plus the
inverse-propensity-weighted outcome residual, using the clipped nuisance fits. -/
def outsideDR (fold : Fin L → Finset (Fin n))
    (rawG : FoldRegression (X := X) fold) (rawM : FoldPropensity (X := X) fold)
    (co Ymin Ymax : ℝ) (k : Fin L)
    (t : CrossFitProductLaw.Outside (Z := Observation X) (fold k))
    (z : Observation X) : ℝ :=
  dr_pseudo_outcome z
    (fun a x => min (max (rawG k (t,(a,x))) Ymin) Ymax)
    (inducedWeight (fun x => min (max (rawM k (t,x)) co) (1-co)))

/-- [Evaluating the outside-fold pseudo-outcome at the training observations
extracted from the full sample gives exactly the doubly robust pseudo-outcome
formed from that sample's clipped regression and propensity estimates](goal). -/
lemma outsideDR_eq_clipped (fold : Fin L → Finset (Fin n))
    (rawG : FoldRegression (X := X) fold) (rawM : FoldPropensity (X := X) fold)
    (co Ymin Ymax : ℝ) (s : Sample X n) (k : Fin L) (z : Observation X) :
    outsideDR fold rawG rawM co Ymin Ymax k (fun i => s i.1) z =
      dr_pseudo_outcome z (clippedRegression fold rawG Ymin Ymax s k)
        (inducedWeight (clippedPropensity fold rawM co s k)) := rfl

/-- If [every fold's regression training rule is measurable](hyp:hG) and
[every fold's propensity training rule is measurable](hyp:hM), [the clipped
outside-fold doubly robust pseudo-outcome is jointly measurable in its training
observations and fresh observation](goal). -/
@[fun_prop] lemma measurable_outsideDR (fold : Fin L → Finset (Fin n))
    (rawG : FoldRegression (X := X) fold) (rawM : FoldPropensity (X := X) fold)
    (hG : ∀ k, Measurable (rawG k)) (hM : ∀ k, Measurable (rawM k))
    (co Ymin Ymax : ℝ) (k : Fin L) :
    Measurable (Function.uncurry (outsideDR fold rawG rawM co Ymin Ymax k)) := by
  have hcode₁ : Measurable (fun a : Bool => if a then (1 : ℝ) else 0) := measurable_of_finite _
  have hcode₀ : Measurable (fun a : Bool => if a then (0 : ℝ) else 1) := measurable_of_finite _
  have h₁ : Measurable (fun q : CrossFitProductLaw.Outside (Z := Observation X) (fold k) ×
      Observation X => if q.2.2.1 then (1 : ℝ) else 0) :=
    hcode₁.comp measurable_snd.snd.fst
  have h₀ : Measurable (fun q : CrossFitProductLaw.Outside (Z := Observation X) (fold k) ×
      Observation X => if q.2.2.1 then (0 : ℝ) else 1) :=
    hcode₀.comp measurable_snd.snd.fst
  unfold outsideDR dr_pseudo_outcome inducedWeight Function.uncurry
  fun_prop

/-- If [the propensity clipping threshold is positive](hyp:hc), [it is no
larger than one minus itself](hyp:hc1), [the outcome clipping endpoints are
ordered](hyp:hi), and [the fresh outcome lies between them](hyp:hz), [the absolute
outside-fold doubly robust pseudo-outcome is at most the outcome interval width
times one plus the reciprocal propensity clipping threshold](goal). -/
lemma outsideDR_bound (fold : Fin L → Finset (Fin n))
    (rawG : FoldRegression (X := X) fold) (rawM : FoldPropensity (X := X) fold)
    (co Ymin Ymax : ℝ) (hc : 0 < co) (hc1 : co ≤ 1-co) (hi : Ymin ≤ Ymax)
    (k : Fin L) (t : CrossFitProductLaw.Outside (Z := Observation X) (fold k))
    (z : Observation X) (hz : Ymin ≤ z.2.2 ∧ z.2.2 ≤ Ymax) :
    |outsideDR fold rawG rawM co Ymin Ymax k t z| ≤ (Ymax-Ymin)*(1+1/co) := by
  apply dr_pseudo_outcome_interval_bound _ _ co Ymin Ymax hc _ _ z hz
  · intro x
    exact ⟨le_min (le_max_right _ _) hc1, min_le_right _ _⟩
  · intro a x
    exact ⟨le_min (le_max_right _ _) hi, min_le_right _ _⟩

/-- If [the observation system satisfies the bounded-outcome interval
assumption](hyp:hy), [its observation law is a probability measure, its covariate
marginal is the design law, and its outcomes lie in the specified interval almost
surely](goal). -/
lemma observation_loss_law {P : Causalean.PO.POSystem}
    (S : ObservationSystem (P := P) (X := X)) (Ymin Ymax MY : ℝ)
    (hy : intervalOutcome S Ymin Ymax MY) :
    IsProbabilityMeasure S.P_Z ∧ S.P_Z.map Prod.fst = designLaw S ∧
      ∀ᵐ z ∂S.P_Z, Ymin ≤ z.2.2 ∧ z.2.2 ≤ Ymax := by
  have hZ : Measurable S.factualZ := by
    fun_prop [ObservationSystem.factualZ]
  refine ⟨Measure.isProbabilityMeasure_map hZ.aemeasurable, ?_, ?_⟩
  · exact (Measure.map_map measurable_fst hZ)
  · apply (ae_map_iff hZ.aemeasurable
      ((measurableSet_le measurable_const measurable_snd.snd).inter
        (measurableSet_le measurable_snd.snd measurable_const))).mpr
    exact hy.2.2

/-- For [a nonnegative kernel bound](hyp:hkappa), [a positive RKHS ball
radius](hyp:hR), [a positive overlap constant](hyp:hc), [a nonnegative outcome
interval width](hyp:hMY), and [a positive number of folds](hyp:hL), [there are
positive constants, chosen before the outcome endpoints, RKHS, observation law,
training rules, sample size, and confidence level, such that the clipped doubly
robust loss increments concentrate simultaneously over folds and candidates in
the ball with probability at least $1-\delta$](goal). The absolute
population-minus-fold-average increment is bounded by one quarter of the squared
population L2 distance to the center plus a constant times the squared confidence
critical radius, for balanced folds with $n\geq 2L$, measurable nuisance training
rules, uniform cube design, overlap, the specified outcome interval, and
$0<\delta<1$. -/
lemma master_clipped_observation_loss (kappa R co MY : ℝ)
    (hkappa : 0 ≤ kappa) (hR : 0 < R) (hc : 0 < co) (hMY : 0 ≤ MY)
    (L : ℕ) (hL : 0 < L) :
    ∃ C0 C : ℝ, 0 < C0 ∧ 0 < C ∧
    ∀ Ymin Ymax : ℝ,
    ∀ (d : ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ] (hk : assumption_rkhs_setup H kappa),
    ∀ (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
      (center : rkhs_ball H R),
    ∀ (P : Causalean.PO.POSystem.{0,0,0})
      (S : ObservationSystem (P := P) (X := Cube d)),
      designLaw S = cubeMeasure d → overlapAt S co → intervalOutcome S Ymin Ymax MY →
    ∀ (n : ℕ) (fold : Fin L → Finset (Fin n)), balancedFolds fold → 2*L ≤ n →
    ∀ (rawG : FoldRegression (X := Cube d) fold) (rawM : FoldPropensity (X := Cube d) fold),
      (∀ k, Measurable (rawG k)) → (∀ k, Measurable (rawM k)) →
    ∀ delta : ℝ, 0 < delta → delta < 1 →
      ENNReal.ofReal (1-delta) ≤ sampleLaw S.P_Z n {s | ∀ k (theta : H), ‖theta‖ ≤ R →
        let inc := fun z => (theta z.1-center.element.1 z.1)^2 +
          2*(center.element.1 z.1-dr_pseudo_outcome z
            (clippedRegression fold rawG Ymin Ymax s k)
            (inducedWeight (clippedPropensity fold rawM co s k))) *
            (theta z.1-center.element.1 z.1)
        |(∫ z, inc z ∂S.P_Z) - ((fold k).card : ℝ)⁻¹ * ∑ i ∈ fold k, inc (s i)| ≤
          ‖kernelL2 (cubeMeasure d) theta-kernelL2 (cubeMeasure d) center.element.1‖^2/4 +
            C*(critical_radius eigen.1.1 R C0 L n delta).2^2} := by
  obtain ⟨C0,C,hC0,hC,hprob⟩ := master_all_folds_observation_loss
    kappa R (MY*(1+1/co)) hkappa hR (by positivity) L hL
  refine ⟨C0,C,hC0,hC,?_⟩
  intro Ymin Ymax d H _ _ _ _ hk eigen center P S hPX hov hy n fold hfold hn rawG rawM hG hM delta hd hd1
  obtain ⟨hμ, hmarginal, hinterval⟩ := observation_loss_law S Ymin Ymax MY hy
  letI : IsProbabilityMeasure S.P_Z := hμ
  have hb (k) (t) : ∀ᵐ z ∂S.P_Z,
      |outsideDR fold rawG rawM co Ymin Ymax k t z| ≤ MY*(1+1/co) := by
    filter_upwards [hinterval] with z hz
    rw [hy.2.1]
    exact outsideDR_bound fold rawG rawM co Ymin Ymax hc (by linarith [hov.2.1]) hy.1 k t z hz
  have h := hprob d H hk eigen center n fold hfold hn delta hd hd1
    (Observation (Cube d)) S.P_Z Prod.fst measurable_fst (hmarginal.trans hPX)
    (outsideDR fold rawG rawM co Ymin Ymax)
    (measurable_outsideDR fold rawG rawM hG hM co Ymin Ymax) hb
  exact h

end
end Papers.CateLrNov22.Prior
