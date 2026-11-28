module
public import Papers.CateLrNov22.Prior.Helpers.RKHSLearners
public import Papers.CateLrNov22.Prior.Helpers.ObservationBias
public import Papers.CateLrNov22.Prior.Helpers.LocalLossProcess
public import Papers.CateLrNov22.Prior.Helpers.RKHSMeasurability
public import Papers.CateLrNov22.Prior.Helpers.CrossFitFixedLoss
public import Papers.CateLrNov22.Prior.Helpers.CrossFitBasicInequality
public import Papers.CateLrNov22.Prior.Helpers.CrossFitJointLoss
public import Papers.CateLrNov22.Prior.Helpers.CrossFitDRLoss
public import Papers.CateLrNov22.Prior.Helpers.CrossFitPopulation

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators Topology
noncomputable section
universe uH
variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

/-- For [a positive RKHS ball radius](hyp:hR) and [at least one evaluation
fold](hyp:hL), [there are positive constants, chosen before the outcome interval
endpoints, RKHS, observation law, nuisance training rules, sample size, and
confidence, such that the cross-fitted doubly robust empirical loss minimizer
obeys the master inequality with probability at least $1-\delta$](goal). Under
the RKHS setup on a positive-dimensional cube, uniform cube design, overlap,
consistency and unconfoundedness, an outcome interval of width $M_Y$, balanced folds with $n\geq 2L$,
measurable nuisance training rules, and $0<\delta<1$, its squared population L2
distance from the projected CATE is bounded by a constant times the squared
confidence critical radius plus the same constant times the sample-share-weighted
absolute mixed-bias integrals. Each mixed-bias integral is the product of the
clipped inverse-propensity weight error, the clipped outcome-regression error,
and the estimator-minus-projected-CATE difference, integrated against the
treatment-design law. -/
lemma master (R kappa co MY : ℝ) (hR : 0 < R)
    (L : ℕ) (hL : 1 ≤ L) :
    ∃ C0 C : ℝ, 0 < C0 ∧ 0 < C ∧
    ∀ Ymin Ymax : ℝ,
    ∀ (d : ℕ) (H : Type uH) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ] (hd : 1 ≤ d) (hk : assumption_rkhs_setup H kappa),
    ∀ eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data},
    ∀ (P : Causalean.PO.POSystem.{0,0,0})
      (S : ObservationSystem (P := P) (X := Cube d)), designLaw S = cubeMeasure d →
      overlapAt S co → assumption_unconfoundedness_consistency S →
      assumption_unconfoundedness_independence S → assumption_pin_7 S →
      intervalOutcome S Ymin Ymax MY →
    ∀ (n : ℕ), 2*L ≤ n → ∀ fold : Fin L → Finset (Fin n), balancedFolds fold →
    ∀ (rawG : FoldRegression (X := Cube d) fold) (rawM : FoldPropensity (X := Cube d) fold),
      (∀ k, Measurable (rawG k)) → (∀ k, Measurable (rawM k)) →
    ∀ T : rkhsDrChoice (H := H) R fold rawG rawM co Ymin Ymax,
    ∀ delta : ℝ, 0 < delta → delta < 1 →
      let data := mercer_system (cubeMeasure d) eigen
      let center := ballProjection H kappa R hk hR (candidateTarget (propensity S,outcomeRegression S))
      ENNReal.ofReal (1-delta) ≤ sampleLaw S.P_Z n {s |
        let f := kernelL2 (cubeMeasure d) (T.1 s)-center
        ‖f‖^2 ≤ C*(critical_radius data.1 R C0 L n delta).2^2 +
          C*∑ k, ((fold k).card : ℝ)/n * |∫ dx,
            (inducedWeight (clippedPropensity fold rawM co s k) dx.1 dx.2 - trueWeight S dx.1 dx.2) *
            (clippedRegression fold rawG Ymin Ymax s k dx.1 dx.2-outcomeRegression S dx.1 dx.2)*f dx.2
            ∂treatmentDesignLaw S|} := by
  classical
  by_cases hparams : 0 ≤ kappa ∧ 0 < co ∧ 0 ≤ MY
  · obtain ⟨C0,C,hC0,hC,hconcentration⟩ := master_clipped_observation_loss
      kappa R co MY hparams.1 hR hparams.2.1 hparams.2.2 L (by omega)
    let C' := (4/3 : ℝ)*C+8/3
    refine ⟨C0,C',hC0,by dsimp [C']; positivity,?_⟩
    intro Ymin Ymax d H _ _ _ _ hd hk eigen P S hPX ho hc hi hpin hy n hn fold hfold
      rawG rawM hG hM T delta hdelta hdelta1
    let u := candidateTarget (propensity S,outcomeRegression S)
    have hmem : ballProjection H kappa R hk hR u ∈
        kernelL2 (cubeMeasure d) '' {p : H | ‖p‖ ≤ R} :=
      Causalean.Mathlib.Analysis.convexProj_mem _
        (ballImage_nonempty H R hR) (ballImage_closed H kappa R hk hR)
        (ballImage_convex H kappa R hk hR) u
    obtain ⟨p,hp,hproj⟩ := hmem
    simp only [Set.mem_setOf_eq] at hp
    let center : rkhs_ball H R := ⟨⟨p,by simpa only [Metric.mem_closedBall,dist_zero_right] using hp⟩⟩
    have hprob := hconcentration Ymin Ymax d H hk eigen center P S hPX ho hy
      n fold hfold hn rawG rawM hG hM delta hdelta hdelta1
    apply hprob.trans (measure_mono ?_)
    intro s hs
    dsimp only [mercer_system]
    rw [← hproj]
    let theta := T.1 s
    let f := kernelL2 (cubeMeasure d) theta-kernelL2 (cubeMeasure d) p
    let population : Fin L → ℝ := fun k => ∫ z,
      (theta z.1-p z.1)^2+
        2*(p z.1-dr_pseudo_outcome z (clippedRegression fold rawG Ymin Ymax s k)
          (inducedWeight (clippedPropensity fold rawM co s k)))*(theta z.1-p z.1) ∂S.P_Z
    let bias : Fin L → ℝ := fun k => ∫ dx,
      (inducedWeight (clippedPropensity fold rawM co s k) dx.1 dx.2-trueWeight S dx.1 dx.2)*
        (clippedRegression fold rawG Ymin Ymax s k dx.1 dx.2-outcomeRegression S dx.1 dx.2)*f dx.2
          ∂treatmentDesignLaw S
    have hpop (k) : ‖f‖^2-2*|bias k| ≤ population k := by
      apply master_observation_population_lower S hPX kappa R co Ymin Ymax hk hR
        ho hc hi hpin (by rwa [← hy.2.1]) _ _ _ theta p (T.2.2 s).1 hp hproj
      refine ⟨?_,?_,?_,?_⟩
      · intro a
        change Measurable (fun x => min (max (rawG k ((fun i => s i.1),(a,x))) Ymin) Ymax)
        fun_prop
      · change Measurable (fun x => min (max (rawM k ((fun i => s i.1),x)) co) (1-co))
        fun_prop
      · intro x
        exact ⟨le_min (le_max_right _ _) (by linarith [ho.2.1]),min_le_right _ _⟩
      · intro a x
        exact ⟨le_min (le_max_right _ _) hy.1,min_le_right _ _⟩
    have hdev (k) : population k-
        ((fold k).card : ℝ)⁻¹ * ∑ i ∈ fold k,
          ((theta (s i).1-p (s i).1)^2+
            2*(p (s i).1-dr_pseudo_outcome (s i) (clippedRegression fold rawG Ymin Ymax s k)
              (inducedWeight (clippedPropensity fold rawM co s k)))*(theta (s i).1-p (s i).1)) ≤
          ‖f‖^2/4+C*(critical_radius eigen.1.1 R C0 L n delta).2^2 :=
      (le_abs_self _).trans (hs k theta (T.2.2 s).1)
    have hbound := rkhsDrChoice_master_of_fold_bounds R fold hfold hn rawG rawM co Ymin Ymax
      T s p hp population bias ‖f‖ (C*(critical_radius eigen.1.1 R C0 L n delta).2^2) hpop hdev
    change ‖f‖^2 ≤ C'*(critical_radius eigen.1.1 R C0 L n delta).2^2+
      C'*∑ k, ((fold k).card : ℝ)/n*|bias k|
    apply hbound.trans
    have hsum : 0 ≤ ∑ k, ((fold k).card : ℝ)/n*|bias k| :=
      Finset.sum_nonneg (fun k _ => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (abs_nonneg _))
    have hC1 : (4/3 : ℝ)*C ≤ C' := by dsimp [C']; linarith
    have hC2 : (8/3 : ℝ) ≤ C' := by dsimp [C']; linarith
    rw [← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right hC1 (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hC2 hsum)
  · refine ⟨1,1,by norm_num,by norm_num,?_⟩
    intro Ymin Ymax d H _ _ _ _ hd hk eigen P S hPX ho hc hi hpin hy
    exact (hparams ⟨hk.2.2.1,ho.1,by rw [hy.2.1]; linarith [hy.1]⟩).elim

end
end Papers.CateLrNov22.Prior
