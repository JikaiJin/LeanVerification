module
public import Papers.CateLrNov22.Prior.Helpers.BLPScoreMean
public import Papers.CateLrNov22.Prior.Helpers.BLPScoreCalibration
public import Papers.CateLrNov22.Prior.Helpers.BLPWhitenedNormal

/-! Assembly of the actual fold scores and covariance-norm error. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators InnerProductSpace
noncomputable section

/-- If [the folds form a balanced partition](hyp:hfold) and [observation i belongs
to fold j](hyp:hi), then [its cross-fitted pseudo-outcome equals the doubly robust
pseudo-outcome evaluated with fold j's clipped regression and clipped propensity
weight](goal). -/
lemma blp_foldPseudoOutcomes_on_fold {X : Type*} [MeasurableSpace X]
    {n L : ℕ} (fold : Fin L → Finset (Fin n)) (hfold : balancedFolds fold)
    (rawG : FoldRegression (X := X) fold) (rawM : FoldPropensity (X := X) fold)
    (co Ymin Ymax : ℝ) (s : Sample X n) (j : Fin L) (i : Fin n) (hi : i ∈ fold j) :
    foldPseudoOutcomes fold rawG rawM co Ymin Ymax s i =
      dr_pseudo_outcome (s i) (clippedRegression fold rawG Ymin Ymax s j)
        (inducedWeight (clippedPropensity fold rawM co s j)) := by
  classical
  unfold foldPseudoOutcomes
  rw [Finset.sum_eq_single j]
  · simp only [if_pos hi]
  · intro a _ haj
    have ha : i ∉ fold a := by
      intro ha
      obtain ⟨b, hb, hu⟩ := hfold.2.2.1 i
      exact haj ((hu a ha).trans (hu j hi).symm)
    simp only [if_neg ha]
  · simp

/-- If [the folds form a balanced partition of the observations](hyp:hfold), then
[summing any observation-level values over all observations equals summing them
within each fold and then over folds](goal). -/
lemma blp_sum_over_folds {E : Type*} [AddCommMonoid E] {n L : ℕ}
    (fold : Fin L → Finset (Fin n)) (hfold : balancedFolds fold) (v : Fin n → E) :
    (∑ i, v i) = ∑ j, ∑ i ∈ fold j, v i := by
  classical
  have hdisj : (↑(Finset.univ : Finset (Fin L)) : Set (Fin L)).PairwiseDisjoint fold := by
    intro j _ k _ hjk
    apply Finset.disjoint_left.mpr
    intro i hij hik
    obtain ⟨a, ha, hu⟩ := hfold.2.2.1 i
    exact hjk ((hu j hij).trans (hu k hik).symm)
  have hcover : Finset.univ.biUnion fold = (Finset.univ : Finset (Fin n)) := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact (hfold.2.2.1 i).exists
  simpa only [hcover] using (Finset.sum_biUnion hdisj :
    (∑ i ∈ Finset.univ.biUnion fold, v i) = ∑ j ∈ Finset.univ, ∑ i ∈ fold j, v i)

/-- If [the folds form a balanced partition](hyp:hfold), [the norm of the average
centered fold score is at most R](hyp:hc), and [each fold score's population mean
has norm at most B](hyp:hm), then [the norm of the average uncentered fold score
is at most R plus B](goal). -/
lemma blp_fold_score_norm_le {Z : Type*} [MeasurableSpace Z] {n L k : ℕ}
    (Q : Measure Z) (fold : Fin L → Finset (Fin n)) (hfold : balancedFolds fold)
    (W : Z → Euclid k) (Y : Fin L → Z → ℝ) (β : Euclid k) (s : Fin n → Z)
    (R B : ℝ)
    (hc : ‖(n : ℝ)⁻¹ • ∑ j, ∑ i ∈ fold j,
      blp_centeredScore Q W (Y j) β (s i)‖ ≤ R)
    (hm : ∀ j, ‖∫ z, blp_score W (Y j) β z ∂Q‖ ≤ B) :
    ‖(n : ℝ)⁻¹ • ∑ j, ∑ i ∈ fold j, blp_score W (Y j) β (s i)‖ ≤ R+B := by
  classical
  let m := fun j => ∫ z, blp_score W (Y j) β z ∂Q
  have he : (n : ℝ)⁻¹ • ∑ j, ∑ i ∈ fold j, blp_score W (Y j) β (s i) =
      ((n : ℝ)⁻¹ • ∑ j, ∑ i ∈ fold j, blp_centeredScore Q W (Y j) β (s i)) +
      ((n : ℝ)⁻¹ • ∑ j, ∑ _i ∈ fold j, m j) := by
    simp only [blp_centeredScore, Finset.sum_sub_distrib, smul_sub, sub_add_cancel, m]
  have hb : ‖(n : ℝ)⁻¹ • ∑ j, ∑ _i ∈ fold j, m j‖ ≤ B := by
    apply blp_norm_fold_average_le fold hfold
    intro j
    by_cases hz : (fold j).card = 0
    · have hn' : ((fold j).card : ℝ)⁻¹ • ∑ _i ∈ fold j, m j = 0 := by simp [hz]
      rw [hn', norm_zero]
      exact (norm_nonneg _).trans (hm j)
    · simpa [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hz, m] using hm j
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add hc hb)

/-- If [the population feature covariance is positive definite](hyp:hcov) and
[the folds form a balanced partition](hyp:hfold), then [the sum of the cross-fitted
pseudo-outcome residuals at coefficient v multiplied by the whitened features
equals the sum over folds of the whitened regression scores, using each fold's
clipped nuisance estimates and the coefficient obtained by applying the inverse
of the whitening map to v](goal). -/
lemma blp_fold_residual_score {X : Type*} [MeasurableSpace X]
    (PX : Measure X) {n L k : ℕ} (eta : X → Euclid k)
    (hcov : assumption_lr_blp_feature_covariance PX eta)
    (fold : Fin L → Finset (Fin n)) (hfold : balancedFolds fold)
    (rawG : FoldRegression (X := X) fold) (rawM : FoldPropensity (X := X) fold)
    (co Ymin Ymax : ℝ) (s : Sample X n) (v : Euclid k) :
    let W := fun z : Observation X => whitenedFeature PX eta z.1
    let β := Matrix.toEuclideanLin (inverseSqrt (featureCovariance PX eta))⁻¹ v
    (∑ i, (foldPseudoOutcomes fold rawG rawM co Ymin Ymax s i -
      inner ℝ v (eta (s i).1)) • whitenedFeature PX eta (s i).1) =
    ∑ j, ∑ i ∈ fold j, blp_score W
      (fun z => dr_pseudo_outcome z (clippedRegression fold rawG Ymin Ymax s j)
        (inducedWeight (clippedPropensity fold rawM co s j))) β (s i) := by
  classical
  dsimp only
  rw [blp_sum_over_folds fold hfold]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i hi
  rw [blp_foldPseudoOutcomes_on_fold fold hfold rawG rawM co Ymin Ymax s j i hi]
  exact (blp_observed_score_eq PX eta hcov
    (fun z => dr_pseudo_outcome z (clippedRegression fold rawG Ymin Ymax s j)
      (inducedWeight (clippedPropensity fold rawM co s j))) v (s i)).symm

/-- Suppose [the features are measurable](hyp:heta), [their population covariance
is positive definite](hyp:hcov), and, for [the nuisance norm order r](hyp:r),
[the observation system, folds and nuisance estimates satisfy the upper-bound
conditions on event E](hyp:hcond). If [the sample belongs to E](hyp:hs),
[v minimizes the cross-fitted least-squares loss](hyp:hmin), [the whitened empirical
Gram matrix is within operator norm one half of the identity](hyp:hgram), and
[the average centered fold score at the population BLP coefficient has norm at
most R](hyp:hc), then [the covariance norm of v's error relative to that coefficient
is at most twice the sum of R and the population product modulus with order r,
radii em and 2eg/co, and supremum caps 1 and 2MY/co](goal). -/
lemma blp_upper_error_on_events {P : Causalean.PO.POSystem} {X : Type*}
    [MeasurableSpace X] (S : ObservationSystem (P := P) (X := X))
    {k n L : ℕ} (eta : X → Euclid k) (heta : Measurable eta)
    (hcov : assumption_lr_blp_feature_covariance (designLaw S) eta)
    (r : ℝ≥0∞) (fold : Fin L → Finset (Fin n))
    (input : NuisanceInput (X := X) fold)
    (co Ymin Ymax MY eg em delta deltaNuis : ℝ) (E : Set (Sample X n))
    (hcond : upperObservationConditions S r fold input co Ymin Ymax MY eg em delta deltaNuis E)
    (s : Sample X n) (hs : s ∈ E) (v : Euclid k)
    (hmin : ∀ beta, leastSquaresLoss eta
      (foldPseudoOutcomes fold (nuisanceRegression fold input) (nuisancePropensity fold input)
        co Ymin Ymax) s v ≤ leastSquaresLoss eta
      (foldPseudoOutcomes fold (nuisanceRegression fold input) (nuisancePropensity fold input)
        co Ymin Ymax) s beta)
    (hgram : ‖blpEmpiricalGram (fun i => whitenedFeature (designLaw S) eta (s i).1) -
      ContinuousLinearMap.id ℝ (Euclid k)‖ ≤ (1/2 : ℝ)) (R : ℝ)
    (hc :
      let W := fun z : Observation X => whitenedFeature (designLaw S) eta z.1
      let β := Matrix.toEuclideanLin (inverseSqrt (featureCovariance (designLaw S) eta))⁻¹
        (blp (designLaw S) eta
          (candidateTargetGeneral (designLaw S) (outcomeRegression S))).1
      ‖(n : ℝ)⁻¹ • ∑ j, ∑ i ∈ fold j,
        blp_centeredScore S.P_Z W
          (fun z => dr_pseudo_outcome z
            (clippedRegression fold (nuisanceRegression fold input) Ymin Ymax s j)
            (inducedWeight (clippedPropensity fold (nuisancePropensity fold input) co s j)))
          β (s i)‖ ≤ R) :
    ENNReal.ofReal (coefficientNorm (designLaw S) eta
      (v-(blp (designLaw S) eta
        (candidateTargetGeneral (designLaw S) (outcomeRegression S))).1)) ≤
      2*(ENNReal.ofReal R + blp_product (designLaw S) eta r em (2*eg/co) 1 (2*MY/co)) := by
  letI : IsProbabilityMeasure (designLaw S) := Measure.isProbabilityMeasure_map
    S.toPOBackdoorSystem.measurable_factualX.aemeasurable
  let M := blp_product (designLaw S) eta r em (2*eg/co) 1 (2*MY/co)
  have hM : M ≠ ⊤ := (blp_product_finite (designLaw S) eta heta
    (feature_memLp_of_posDef _ eta heta hcov) r (2*eg/co) em 1 (2*MY/co)).ne
  have hm := blp_fold_score_mean_bound S eta heta hcov r fold input co Ymin Ymax MY
    eg em delta deltaNuis E hcond s hs
  have hm' (j : Fin L) := (ENNReal.ofReal_le_iff_le_toReal hM).mp (hm j).2
  have hb := blp_fold_score_norm_le S.P_Z fold hcond.2.1
    (fun z : Observation X => whitenedFeature (designLaw S) eta z.1) _ _ s R M.toReal hc hm'
  have he := blp_whitened_leastSquares_error_of_gram (designLaw S) eta _ s v
    (blp (designLaw S) eta
      (candidateTargetGeneral (designLaw S) (outcomeRegression S))).1 hcov hmin hgram
  rw [blp_fold_residual_score (designLaw S) eta hcov fold hcond.2.1] at he
  have hbound := he.trans (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2))
  calc
    _ ≤ ENNReal.ofReal (2*(R+M.toReal)) := ENNReal.ofReal_le_ofReal hbound
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_add_le.trans
        (add_le_add le_rfl (le_of_eq (ENNReal.ofReal_toReal hM))))

/-- Suppose [A is measurable](hyp:hA), [F is measurable](hyp:hF), [E is
measurable](hyp:hE), [δ is nonnegative](hyp:hδ), and [δN is nonnegative](hyp:hδN).
If [A has probability at most δ/2](hyp:hpA), [F has probability at least
1 minus δ/2](hyp:hpF), [E has probability at least 1 minus δN](hyp:hpE), and
[the intersection of the complement of A with F and E is contained in T](hyp:hsub),
then [T has probability at least 1 minus δ minus δN](goal). -/
lemma blp_upper_probability_of_events {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] (A F E T : Set Z)
    (hA : MeasurableSet A) (hF : MeasurableSet F) (hE : MeasurableSet E)
    (δ δN : ℝ) (hδ : 0 ≤ δ) (hδN : 0 ≤ δN)
    (hpA : μ A ≤ ENNReal.ofReal (δ/2))
    (hpF : ENNReal.ofReal (1-δ/2) ≤ μ F)
    (hpE : ENNReal.ofReal (1-δN) ≤ μ E)
    (hsub : (Aᶜ ∩ F) ∩ E ⊆ T) :
    ENNReal.ofReal (1-δ-δN) ≤ μ T := by
  let H := (Aᶜ ∩ F) ∩ E
  have hH : MeasurableSet H := (hA.compl.inter hF).inter hE
  have hcomp (B : Set Z) (hB : MeasurableSet B) :
      (μ B).toReal + (μ Bᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_add_measure_compl hB, measure_univ, ENNReal.toReal_one]
  have hAr : (μ A).toReal ≤ δ/2 := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpA
    simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ δ/2)] using hh
  have hFr := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ F)).mp hpF
  have hEr := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ E)).mp hpE
  have hbad : μ Hᶜ ≤ μ A + μ Fᶜ + μ Eᶜ := by
    dsimp [H]
    rw [Set.compl_inter, Set.compl_inter, compl_compl]
    exact (measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) le_rfl)
  have hbadr := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨measure_ne_top _ _, measure_ne_top _ _⟩, measure_ne_top _ _⟩) hbad
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)] at hbadr
  have hHr : 1-δ-δN ≤ (μ H).toReal := by
    have := hcomp F hF
    have := hcomp E hE
    have := hcomp H hH
    linarith
  exact ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ H)).mpr hHr).trans
    (measure_mono hsub)

end
end Papers.CateLrNov22.Prior
