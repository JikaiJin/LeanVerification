module
public import Papers.CateLrNov22.Prior.Helpers.BLPFoldScore
public import Papers.CateLrNov22.Prior.Helpers.BLPProjectionMoments
public import Papers.CateLrNov22.Prior.Helpers.CrossFitDRLoss

/-! Fold-score concentration for the paper's actual clipped observation experiment. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory ProbabilityTheory StatLean.ConcentrationInequalities
open scoped ENNReal NNReal BigOperators InnerProductSpace
noncomputable section

/-- If [K is at least one and bounds the sub-Gaussian norm of every unit-direction projection of the whitened features](hyp:htail),
then [their sub-Gaussian vector norm under PX is at most K](goal). -/
lemma blp_whitened_vector_subGaussian {X : Type*} [MeasurableSpace X]
    (PX : Measure X) {k : ℕ} (eta : X → Euclid k) (K : ℝ)
    (htail : assumption_eta_tails_subgaussian PX eta K) :
    subGaussianVecNorm (whitenedFeature PX eta) PX ≤ ENNReal.ofReal K := by
  apply iSup_le
  intro u
  apply iSup_le
  intro hu
  have hn : ‖u‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hu
  simpa only [real_inner_comm] using htail.2 u hn

/-- If [eta is measurable](hyp:heta), [the covariate marginal of Q is PX](hyp:hlaw), and
[K is at least one and bounds the sub-Gaussian norm under PX of every unit-direction projection of the whitened features](hyp:htail),
then [the whitened feature vector evaluated on observations has sub-Gaussian vector norm at most K under Q](goal). -/
lemma blp_observed_vector_subGaussian {X : Type*} [MeasurableSpace X]
    (PX : Measure X) (Q : Measure (Observation X)) {k : ℕ}
    (eta : X → Euclid k) (heta : Measurable eta) (K : ℝ)
    (hlaw : Q.map Prod.fst = PX) (htail : assumption_eta_tails_subgaussian PX eta K) :
    subGaussianVecNorm (fun z : Observation X => whitenedFeature PX eta z.1) Q ≤
      ENNReal.ofReal K := by
  have hW : Measurable (whitenedFeature PX eta) := by
    unfold whitenedFeature
    fun_prop
  rw [blp_subGaussianVecNorm_pullback Q PX Prod.fst measurable_fst hlaw _ hW]
  exact blp_whitened_vector_subGaussian PX eta K htail

/-- If [the feature covariance is positive definite](hyp:hcov), then [the regression score using whitened features and the corresponding
transformed coefficient v equals the original prediction residual, Y minus the inner product of v with eta,
multiplied by the whitened feature vector, at every observation](goal). -/
lemma blp_observed_score_eq {X : Type*} [MeasurableSpace X]
    (PX : Measure X) {k : ℕ} (eta : X → Euclid k)
    (hcov : assumption_lr_blp_feature_covariance PX eta)
    (Y : Observation X → ℝ) (v : Euclid k) (z : Observation X) :
    blp_score (fun z : Observation X => whitenedFeature PX eta z.1) Y
      (Matrix.toEuclideanLin (inverseSqrt (featureCovariance PX eta))⁻¹ v) z =
      (Y z-inner ℝ v (eta z.1)) • whitenedFeature PX eta z.1 := by
  unfold blp_score
  have hp := blp_prediction_whitening (featureCovariance PX eta) hcov (eta z.1) v
  simpa only [whitenedFeature, ← Matrix.toLpLin_apply 2 2, hp, real_inner_comm] using
    congrArg (fun a => (Y z-a) • whitenedFeature PX eta z.1) hp

/-- Suppose [eta is measurable](hyp:heta), [the feature covariance is positive definite](hyp:hcov),
[K is at least one and bounds the sub-Gaussian norm of every unit-direction projection of the whitened features](hyp:htail), [overlap holds at co](hyp:ho),
[outcomes lie between Ymin and Ymax with interval length MY](hyp:hy), and [MY is positive](hyp:hMY).
If [the folds are balanced](hyp:hfold), [n is at least twice the number of folds](hyp:hn),
[each raw regression learner is measurable](hyp:hG), [each raw propensity learner is measurable](hyp:hM),
and [δ is positive](hyp:hδ) and [less than one](hyp:hδ1), then [the event bounding all fold averages of the centered
whitened scores for the clipped doubly robust responses at the population BLP coefficient is measurable and has probability
at least 1 − δ; each bound is 32B times the sum of the square-root and linear terms in (k + log(2L/δ)) divided by the fold size,
where B = A + 2A/log 2 and A = K(MY(1 + 1/co)/√(log 2) + K MY)](goal). -/
lemma blp_observation_fold_score_probability {P : Causalean.PO.POSystem.{0,0,0}}
    {X : Type} [MeasurableSpace X] (S : ObservationSystem (P := P) (X := X))
    {n L k : ℕ} (eta : X → Euclid k) (heta : Measurable eta)
    (hcov : assumption_lr_blp_feature_covariance (designLaw S) eta)
    (K co Ymin Ymax MY : ℝ)
    (htail : assumption_eta_tails_subgaussian (designLaw S) eta K)
    (ho : overlapAt S co) (hy : intervalOutcome S Ymin Ymax MY) (hMY : 0 < MY)
    (fold : Fin L → Finset (Fin n)) (hfold : balancedFolds fold) (hn : 2*L ≤ n)
    (rawG : FoldRegression (X := X) fold) (rawM : FoldPropensity (X := X) fold)
    (hG : ∀ j, Measurable (rawG j)) (hM : ∀ j, Measurable (rawM j))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    let W := fun z : Observation X => whitenedFeature (designLaw S) eta z.1
    let β := Matrix.toEuclideanLin (inverseSqrt (featureCovariance (designLaw S) eta))⁻¹
      (blp (designLaw S) eta
        (candidateTargetGeneral (designLaw S) (outcomeRegression S))).1
    let A := K*(MY*(1+1/co)/Real.sqrt (Real.log 2)+K*MY)
    let B := A+2*A/Real.log 2
    let E := {s : Sample X n | ∀ j,
      ‖((fold j).card : ℝ)⁻¹ • ∑ i ∈ fold j,
        blp_centeredScore S.P_Z W
          (fun z => dr_pseudo_outcome z (clippedRegression fold rawG Ymin Ymax s j)
            (inducedWeight (clippedPropensity fold rawM co s j))) β (s i)‖ ≤
        32*B*(Real.sqrt ((k+Real.log (2/(δ/L)))/(fold j).card)+
          (k+Real.log (2/(δ/L)))/(fold j).card)}
    MeasurableSet E ∧ ENNReal.ofReal (1-δ) ≤ sampleLaw S.P_Z n E := by
  obtain ⟨hQ, hlaw, hinterval⟩ := observation_loss_law S Ymin Ymax MY hy
  letI : IsProbabilityMeasure S.P_Z := hQ
  letI : IsProbabilityMeasure (designLaw S) := Measure.isProbabilityMeasure_map
    S.toPOBackdoorSystem.measurable_factualX.aemeasurable
  let W := fun z : Observation X => whitenedFeature (designLaw S) eta z.1
  let β := Matrix.toEuclideanLin (inverseSqrt (featureCovariance (designLaw S) eta))⁻¹
    (blp (designLaw S) eta
      (candidateTargetGeneral (designLaw S) (outcomeRegression S))).1
  have hW : Measurable W := by
    dsimp [W]
    unfold whitenedFeature
    fun_prop
  have hβ : ‖β‖ ≤ MY := blp_observation_reference_coefficient_bound S eta heta hcov
    co Ymin Ymax MY ho hy
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one htail.1
  have hco : 0 < co := ho.1
  have hbound (j) (t) : ∀ᵐ z ∂S.P_Z,
      |outsideDR fold rawG rawM co Ymin Ymax j t z| ≤ MY*(1+1/co) := by
    filter_upwards [hinterval] with z hz
    rw [hy.2.1]
    exact outsideDR_bound fold rawG rawM co Ymin Ymax ho.1 (by linarith [ho.2.1])
      hy.1 j t z hz
  have hcard (j : Fin L) : 0 < (fold j).card := by
    have hlower := balancedFolds_card_lower fold hfold hn j
    have hnR : (0 : ℝ) < n := by exact_mod_cast (by have := hfold.1; omega : 0 < n)
    have hLR : (0 : ℝ) < L := by exact_mod_cast (by have := hfold.1; omega : 0 < L)
    exact_mod_cast (div_pos hnR (by positivity : (0 : ℝ) < 2*L)).trans_le hlower
  have h := blp_all_fold_score_probability S.P_Z W hW β K (MY*(1+1/co)) MY hK
    (by positivity) (blp_observed_vector_subGaussian _ _ eta heta K hlaw htail) hβ
    fold (by have := hfold.1; omega) hcard (outsideDR fold rawG rawM co Ymin Ymax)
    (measurable_outsideDR fold rawG rawM hG hM co Ymin Ymax) hbound δ hδ hδ1
  have heq (s : Sample X n) (j : Fin L) :
      outsideDR fold rawG rawM co Ymin Ymax j (fun a => s a.1) =
      (fun z => dr_pseudo_outcome z (clippedRegression fold rawG Ymin Ymax s j)
        (inducedWeight (clippedPropensity fold rawM co s j))) := by
    funext z
    exact outsideDR_eq_clipped fold rawG rawM co Ymin Ymax s j z
  simp_rw [heq] at h
  exact h

end
end Papers.CateLrNov22.Prior
