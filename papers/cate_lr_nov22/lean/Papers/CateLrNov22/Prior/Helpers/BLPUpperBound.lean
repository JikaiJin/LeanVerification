module
public import Papers.CateLrNov22.Prior.Helpers.BLPUpperAssembly

/-! The source BLP upper bound for the actual cross-fitted least-squares estimator. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators InnerProductSpace
noncomputable section

/-- For [at least one cross-fitting fold](hyp:hL), [there is a positive constant C,
uniform over observation systems, feature dimensions and nuisance radii, such that
every measurable cross-fitted least-squares minimizer has covariance-norm error
at most C times the sum of √((k + log(8L/δ))/n) and the population product modulus
with order r, radii em and 2eg/co, and supremum caps 1 and 2MY/co, with probability
at least 1 minus δ minus the nuisance failure probability, whenever the measurable
features have positive definite covariance, isotropic whitened features and
sub-Gaussian bound K2 with directional norms characterized by exponential square
moments, r is
at least two, the observation and nuisance conditions hold, MY is positive, and
the sample size is at least C times (k + log(8L/δ))](goal). -/
lemma blp_upper_bound (L : ℕ) (hL : 1 ≤ L) (K2 co MY : ℝ) :
    (∃ C : ℝ, 0 < C ∧
      ∀ (P : Causalean.PO.POSystem.{0,0,0})
        (X : Type) [MeasurableSpace X] (S : ObservationSystem (P := P) (X := X))
        (k : ℕ) (eta : X → Euclid k) (Ymin Ymax : ℝ) (r : ℝ≥0∞),
        Measurable eta → 2 ≤ r → assumption_lr_blp_feature_covariance (designLaw S) eta →
        assumption_eta_tails_isotropy (designLaw S) eta →
        assumption_eta_tails_subgaussian (designLaw S) eta K2 →
        assumption_pin_16 (designLaw S) eta →
      ∀ (n : ℕ) (fold : Fin L → Finset (Fin n)) (input : NuisanceInput (X := X) fold),
      let rawG := nuisanceRegression fold input
      let rawM := nuisancePropensity fold input
      ∀ choice : {v : Sample X n → Euclid k // Measurable v ∧ ∀ s beta,
        leastSquaresLoss eta (foldPseudoOutcomes fold rawG rawM co Ymin Ymax) s (v s) ≤
        leastSquaresLoss eta (foldPseudoOutcomes fold rawG rawM co Ymin Ymax) s beta},
      ∀ (eg em delta deltaNuis : ℝ) (E : Set (Sample X n)),
        upperObservationConditions S r fold input co Ymin Ymax MY eg em delta deltaNuis E →
        assumption_bk_1 MY → C*(k+Real.log (8*(L : ℝ)/delta)) ≤ n →
        ENNReal.ofReal (1-delta-deltaNuis) ≤ sampleLaw S.P_Z n {s |
          ENNReal.ofReal (coefficientNorm (designLaw S) eta
            (choice.1 s-(blp (designLaw S) eta (candidateTargetGeneral (designLaw S) (outcomeRegression S))).1)) ≤
          ENNReal.ofReal C*(ENNReal.ofReal (Real.sqrt ((k+Real.log (8*(L : ℝ)/delta))/n)) +
            blp_product (designLaw S) eta r em (2*eg/co) 1 (2*MY/co))}) := by
  classical
  obtain ⟨Cg, hCg, hgram⟩ := blp_observed_gram_half_probability K2
  let a := K2*(MY*(1+1/co)/Real.sqrt (Real.log 2)+K2*MY)
  let b := a+2*a/Real.log 2
  let D := 32*b*(Real.sqrt (2*(L : ℝ))+2*(L : ℝ))
  let N := max 1 (2*(L : ℝ)/Real.log 2)
  let C := max (max Cg N) (max (2*|D|) 2)
  have hCCg : Cg ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCN : N ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCD : 2*|D| ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC2 : 2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) hC2
  refine ⟨C, hC, ?_⟩
  intro P X _ S k eta Ymin Ymax r heta hr hcov hiso htail hpin n fold input
  dsimp only
  intro choice eg em delta deltaNuis E hcond hMY hn
  have hcond' := hcond
  rcases hcond with ⟨hr', hfold, hreg, hprop, hc, hi, ho, hr1, hnuis, hradii,
    hinput, hy, hpin7, hd, hd1⟩
  obtain ⟨hQ, hlaw, hinterval⟩ := observation_loss_law S Ymin Ymax MY hy
  letI : IsProbabilityMeasure S.P_Z := hQ
  letI : IsProbabilityMeasure (designLaw S) := Measure.isProbabilityMeasure_map
    S.toPOBackdoorSystem.measurable_factualX.aemeasurable
  letI : IsProbabilityMeasure (sampleLaw S.P_Z n) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => S.P_Z)))
  have ha0 : 0 ≤ (k : ℝ)+Real.log (8*(L : ℝ)/delta) :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le.trans
      (blp_fold_log_budget L k hL delta hd hd1).1
  have hnN : N*((k : ℝ)+Real.log (8*(L : ℝ)/delta)) ≤ n :=
    (mul_le_mul_of_nonneg_right hCN ha0).trans hn
  have hlog : Real.log (4/delta) ≤ Real.log (8*(L : ℝ)/delta) := by
    apply Real.log_le_log (by positivity)
    have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
    gcongr
    linarith
  have hnG : Cg*((k : ℝ)+Real.log (4/delta)) ≤ n := by
    calc
      _ ≤ Cg*((k : ℝ)+Real.log (8*(L : ℝ)/delta)) := by gcongr
      _ ≤ C*((k : ℝ)+Real.log (8*(L : ℝ)/delta)) :=
        mul_le_mul_of_nonneg_right hCCg ha0
      _ ≤ _ := hn
  let A : Set (Sample X n) := {s | (1/2 : ℝ) <
    ‖blpEmpiricalGram (fun i => whitenedFeature (designLaw S) eta (s i).1) -
      ContinuousLinearMap.id ℝ (Euclid k)‖}
  have hA : MeasurableSet A := by
    apply measurableSet_lt measurable_const
    have hw (i : Fin n) : Measurable (fun s : Sample X n =>
        whitenedFeature (designLaw S) eta (s i).1) := by
      unfold whitenedFeature
      fun_prop
    fun_prop
  have hpA : sampleLaw S.P_Z n A ≤ ENNReal.ofReal (delta/2) :=
    hgram X (designLaw S) S.P_Z k eta hlaw heta hiso htail hpin delta hd hd1 n hnG
  have hscore := blp_observation_score_sqrt_probability S eta heta hcov
    K2 co Ymin Ymax MY htail ho hy hMY fold hfold
    (nuisanceRegression fold input) (nuisancePropensity fold input) hreg hprop
    delta hd hd1 hnN
  apply blp_upper_probability_of_events (sampleLaw S.P_Z n) A _ E _
    hA hscore.1 hnuis.1 delta deltaNuis hd.le hnuis.2.1 hpA hscore.2 hnuis.2.2.2.1
  intro s hs
  have hgr : ‖blpEmpiricalGram (fun i => whitenedFeature (designLaw S) eta (s i).1) -
      ContinuousLinearMap.id ℝ (Euclid k)‖ ≤ (1/2 : ℝ) := le_of_not_gt hs.1.1
  have he := blp_upper_error_on_events S eta heta hcov r fold input
    co Ymin Ymax MY eg em delta deltaNuis E hcond' s hs.2 (choice.1 s)
    (choice.2.2 s) hgr
    (D*Real.sqrt (((k : ℝ)+Real.log (8*(L : ℝ)/delta))/(n : ℝ))) hs.1.2
  apply he.trans
  rw [ENNReal.ofReal_mul]
  · rw [mul_add, mul_add, ← mul_assoc]
    apply add_le_add
    · apply mul_le_mul' _ le_rfl
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (le_abs_self D)
        (by norm_num : (0 : ℝ) ≤ 2)).trans hCD)
    · exact mul_le_mul' (by simpa only [ENNReal.ofReal_ofNat] using
        ENNReal.ofReal_le_ofReal hC2) le_rfl
  · have hMYpos : 0 < MY := hMY
    have hK : 0 < K2 := lt_of_lt_of_le zero_lt_one htail.1
    have hco := ho.1
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [D, b, a]
    positivity

end
end Papers.CateLrNov22.Prior
