module
public import Papers.CateLrNov22.Prior.Helpers.BLPObservationScore
public import Papers.CateLrNov22.Prior.Helpers.FoldWeights

/-! Balanced-fold calibration and weighted assembly of the actual centered BLP scores. -/

public section

set_option linter.style.whitespace false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators InnerProductSpace
noncomputable section

/-- For [at least one fold](hyp:hL) and [a confidence parameter δ strictly between zero and
one](hyp:hδ,hδ1), [k + log(8L/δ) is at least log 2, while the per-fold quantity
k + log(4L/δ) is nonnegative and no larger than k + log(8L/δ)](goal). -/
lemma blp_fold_log_budget (L k : ℕ) (hL : 1 ≤ L) (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    Real.log 2 ≤ (k : ℝ)+Real.log (8*(L : ℝ)/δ) ∧
    0 ≤ (k : ℝ)+Real.log (2/((δ/2)/L)) ∧
    (k : ℝ)+Real.log (2/((δ/2)/L)) ≤ (k : ℝ)+Real.log (8*(L : ℝ)/δ) := by
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLp : (0 : ℝ) < L := by linarith
  have heq : 2/((δ/2)/(L : ℝ)) = 4*(L : ℝ)/δ := by field_simp; norm_num
  rw [heq]
  have htwo : (2 : ℝ) ≤ 8*(L : ℝ)/δ :=
    (le_div_iff₀ hδ).mpr (by nlinarith)
  have hone : (1 : ℝ) ≤ 4*(L : ℝ)/δ :=
    (le_div_iff₀ hδ).mpr (by linarith)
  refine ⟨?_, add_nonneg (Nat.cast_nonneg k) (Real.log_nonneg hone), ?_⟩
  · exact (Real.log_le_log (by norm_num) htwo).trans (le_add_of_nonneg_left (Nat.cast_nonneg k))
  · apply add_le_add_right
    apply Real.log_le_log (by positivity)
    gcongr; norm_num

/-- With [at least one fold](hyp:hL) and [δ strictly between zero and one](hyp:hδ,hδ1),
if [n is at least max{1, 2L/log 2} times k + log(8L/δ)](hyp:hn), then
[n is at least twice the number of folds and is positive, and the ratio of k + log(8L/δ)
to n is at most one](goal). -/
lemma blp_fold_sample_budget (n L k : ℕ) (hL : 1 ≤ L) (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (hn : max 1 (2*(L : ℝ)/Real.log 2)*
      ((k : ℝ)+Real.log (8*(L : ℝ)/δ)) ≤ n) :
    2*L ≤ n ∧ 0 < (n : ℝ) ∧
    ((k : ℝ)+Real.log (8*(L : ℝ)/δ))/(n : ℝ) ≤ 1 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha := (blp_fold_log_budget L k hL δ hδ hδ1).1
  have ha0 : 0 ≤ (k : ℝ)+Real.log (8*(L : ℝ)/δ) := hl.le.trans ha
  have hnA : (k : ℝ)+Real.log (8*(L : ℝ)/δ) ≤ n := by
    calc
      _ = 1*((k : ℝ)+Real.log (8*(L : ℝ)/δ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) ha0
      _ ≤ _ := hn
  have hnL : 2*(L : ℝ) ≤ n := by
    calc
      _ = (2*(L : ℝ)/Real.log 2)*Real.log 2 := by field_simp
      _ ≤ (2*(L : ℝ)/Real.log 2)*((k : ℝ)+Real.log (8*(L : ℝ)/δ)) :=
        mul_le_mul_of_nonneg_left ha (by positivity)
      _ ≤ _ := (mul_le_mul_of_nonneg_right (le_max_right _ _) ha0).trans hn
  have hnN : 2*L ≤ n := by exact_mod_cast hnL
  have hnp : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  exact ⟨hnN, hnp, (div_le_one hnp).mpr hnA⟩

/-- For [a balanced partition into folds](hyp:hfold), [δ strictly between zero and
one](hyp:hδ,hδ1), and [a nonnegative scale B](hyp:hB), if [n is at least
max{1, 2L/log 2} times k + log(8L/δ)](hyp:hn), then [each fold's Bernstein bound,
32B times the sum of the square root and the value of (k + log(4L/δ)) divided by its
size, is at most 32B(√(2L) + 2L) times √((k + log(8L/δ))/n)](goal). -/
lemma blp_fold_bernstein_sqrt_bound {n L k : ℕ}
    (fold : Fin L → Finset (Fin n)) (hfold : balancedFolds fold)
    (δ B : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (hB : 0 ≤ B)
    (hn : max 1 (2*(L : ℝ)/Real.log 2)*
      ((k : ℝ)+Real.log (8*(L : ℝ)/δ)) ≤ n) (j : Fin L) :
    32*B*(Real.sqrt (((k : ℝ)+Real.log (2/((δ/2)/L)))/(fold j).card)+
        ((k : ℝ)+Real.log (2/((δ/2)/L)))/(fold j).card) ≤
      (32*B*(Real.sqrt (2*(L : ℝ))+2*(L : ℝ)))*
        Real.sqrt (((k : ℝ)+Real.log (8*(L : ℝ)/δ))/(n : ℝ)) := by
  obtain ⟨hnL, hnp, hsmall⟩ := blp_fold_sample_budget n L k hfold.1 δ hδ hδ1 hn
  obtain ⟨_, hb, hba⟩ := blp_fold_log_budget L k hfold.1 δ hδ hδ1
  have hLp : (0 : ℝ) < L := by exact_mod_cast (by have := hfold.1; omega : 0 < L)
  have hsize := balancedFolds_card_lower fold hfold hnL j
  have hmp : (0 : ℝ) < (fold j).card := (div_pos hnp (by positivity)).trans_le hsize
  have hi : 1/((fold j).card : ℝ) ≤ (2*(L : ℝ))/(n : ℝ) := by
    apply (div_le_div_iff₀ hmp hnp).mpr
    have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 2*L)).mp hsize
    nlinarith
  have hratio : ((k : ℝ)+Real.log (2/((δ/2)/L)))/(fold j).card ≤
      (2*(L : ℝ))*(((k : ℝ)+Real.log (8*(L : ℝ)/δ))/(n : ℝ)) := by
    calc
      _ ≤ ((k : ℝ)+Real.log (2/((δ/2)/L)))*((2*(L : ℝ))/(n : ℝ)) := by
        convert mul_le_mul_of_nonneg_left hi hb using 1 <;> first | rfl | ring
      _ ≤ ((k : ℝ)+Real.log (8*(L : ℝ)/δ))*((2*(L : ℝ))/(n : ℝ)) :=
        mul_le_mul_of_nonneg_right hba (by positivity)
      _ = _ := by ring
  have hsqrt := (Real.sqrt_le_sqrt hratio).trans_eq
    (Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2*L) _)
  have hlinear := hratio.trans (mul_le_mul_of_nonneg_left
    (Real.le_sqrt_self_iff.mpr hsmall) (by positivity : (0 : ℝ) ≤ 2*L))
  calc
    _ ≤ 32*B*(Real.sqrt (2*(L : ℝ))*
          Real.sqrt (((k : ℝ)+Real.log (8*(L : ℝ)/δ))/(n : ℝ))+
        2*(L : ℝ)*Real.sqrt (((k : ℝ)+Real.log (8*(L : ℝ)/δ))/(n : ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add hsqrt hlinear) (by positivity)
    _ = _ := by ring


/-- [Multiplying a fold's average vector by its share of the full sample gives its vector
sum divided by the full sample size, including when the fold is empty](goal). -/
lemma blp_weighted_fold_average {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {n L : ℕ} (fold : Fin L → Finset (Fin n)) (v : Fin L → Fin n → E) (j : Fin L) :
    (((fold j).card : ℝ)/(n : ℝ)) •
      (((fold j).card : ℝ)⁻¹ • ∑ i ∈ fold j, v j i) =
      (n : ℝ)⁻¹ • ∑ i ∈ fold j, v j i := by
  classical
  by_cases hc : (fold j).card = 0
  · simp [Finset.card_eq_zero.mp hc]
  · rw [smul_smul]
    congr 1
    field_simp

/-- For [a balanced partition into folds](hyp:hfold), if [every fold's average vector has
norm at most R](hyp:hb), then [the sum of all fold vectors divided by the full sample size
also has norm at most R](goal). -/
lemma blp_norm_fold_average_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n L : ℕ} (fold : Fin L → Finset (Fin n)) (hfold : balancedFolds fold)
    (v : Fin L → Fin n → E) (R : ℝ)
    (hb : ∀ j, ‖((fold j).card : ℝ)⁻¹ • ∑ i ∈ fold j, v j i‖ ≤ R) :
    ‖(n : ℝ)⁻¹ • ∑ j, ∑ i ∈ fold j, v j i‖ ≤ R := by
  classical
  have hn : (n : ℝ) ≠ 0 := by
    exact_mod_cast (by have := hfold.1; have := hfold.2.1; omega : n ≠ 0)
  have hweights : (∑ j, ((fold j).card : ℝ)/(n : ℝ)) = 1 := by
    rw [← Finset.sum_div, ← Nat.cast_sum, balancedFolds_sum_card fold hfold, div_self hn]
  have heq : (n : ℝ)⁻¹ • ∑ j, ∑ i ∈ fold j, v j i =
      ∑ j, (((fold j).card : ℝ)/(n : ℝ)) •
        (((fold j).card : ℝ)⁻¹ • ∑ i ∈ fold j, v j i) := by
    simp_rw [blp_weighted_fold_average, Finset.smul_sum]
  rw [heq]
  calc
    _ ≤ ∑ j, ‖(((fold j).card : ℝ)/(n : ℝ)) •
        (((fold j).card : ℝ)⁻¹ • ∑ i ∈ fold j, v j i)‖ := norm_sum_le _ _
    _ ≤ ∑ j, (((fold j).card : ℝ)/(n : ℝ))*R := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hb j) (by positivity)
    _ = R := by rw [← Finset.sum_mul, hweights, one_mul]

/-- Suppose [the features are measurable](hyp:heta), [their second-moment matrix is positive
definite](hyp:hcov), [every unit direction of the whitened features has sub-Gaussian norm
at most K, with K at least one](hyp:htail), [overlap holds with constant co](hyp:ho),
[outcomes lie between Ymin and Ymax with interval length MY](hyp:hy), and [MY is positive](hyp:hMY).
For [a balanced partition into folds](hyp:hfold) and [measurable outside-fold regression and
propensity procedures](hyp:hG,hM), with [δ strictly between zero and one](hyp:hδ,hδ1) and
[n at least max{1, 2L/log 2} times k + log(8L/δ)](hyp:hn), [the event that the average
centered cross-fitted BLP score has norm at most 32B(√(2L) + 2L)√((k + log(8L/δ))/n)
is measurable and has probability at least 1 − δ/2, where
B = A + 2A/log 2 and A = K{MY(1 + 1/co)/√(log 2) + K MY}](goal). -/
lemma blp_observation_score_sqrt_probability {P : Causalean.PO.POSystem.{0,0,0}}
    {X : Type} [MeasurableSpace X] (S : ObservationSystem (P := P) (X := X))
    {n L k : ℕ} (eta : X → Euclid k) (heta : Measurable eta)
    (hcov : assumption_lr_blp_feature_covariance (designLaw S) eta)
    (K co Ymin Ymax MY : ℝ)
    (htail : assumption_eta_tails_subgaussian (designLaw S) eta K)
    (ho : overlapAt S co) (hy : intervalOutcome S Ymin Ymax MY) (hMY : 0 < MY)
    (fold : Fin L → Finset (Fin n)) (hfold : balancedFolds fold)
    (rawG : FoldRegression (X := X) fold) (rawM : FoldPropensity (X := X) fold)
    (hG : ∀ j, Measurable (rawG j)) (hM : ∀ j, Measurable (rawM j))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hn : max 1 (2*(L : ℝ)/Real.log 2)*
      ((k : ℝ)+Real.log (8*(L : ℝ)/δ)) ≤ n) :
    let W := fun z : Observation X => whitenedFeature (designLaw S) eta z.1
    let β := Matrix.toEuclideanLin (inverseSqrt (featureCovariance (designLaw S) eta))⁻¹
      (blp (designLaw S) eta
        (candidateTargetGeneral (designLaw S) (outcomeRegression S))).1
    let A := K*(MY*(1+1/co)/Real.sqrt (Real.log 2)+K*MY)
    let B := A+2*A/Real.log 2
    let E := {s : Sample X n |
      ‖(n : ℝ)⁻¹ • ∑ j, ∑ i ∈ fold j,
        blp_centeredScore S.P_Z W
          (fun z => dr_pseudo_outcome z (clippedRegression fold rawG Ymin Ymax s j)
            (inducedWeight (clippedPropensity fold rawM co s j))) β (s i)‖ ≤
        (32*B*(Real.sqrt (2*(L : ℝ))+2*(L : ℝ)))*
          Real.sqrt (((k : ℝ)+Real.log (8*(L : ℝ)/δ))/(n : ℝ))}
    MeasurableSet E ∧ ENNReal.ofReal (1-δ/2) ≤ sampleLaw S.P_Z n E := by
  classical
  dsimp only
  let W := fun z : Observation X => whitenedFeature (designLaw S) eta z.1
  let β := Matrix.toEuclideanLin (inverseSqrt (featureCovariance (designLaw S) eta))⁻¹
    (blp (designLaw S) eta
      (candidateTargetGeneral (designLaw S) (outcomeRegression S))).1
  let A := K*(MY*(1+1/co)/Real.sqrt (Real.log 2)+K*MY)
  let B := A+2*A/Real.log 2
  have hnL := (blp_fold_sample_budget n L k hfold.1 δ hδ hδ1 hn).1
  have h := blp_observation_fold_score_probability S eta heta hcov K co Ymin Ymax MY
    htail ho hy hMY fold hfold hnL rawG rawM hG hM (δ/2) (by positivity) (by linarith)
  have hB : 0 ≤ B := by
    have hK : 0 < K := lt_of_lt_of_le zero_lt_one htail.1
    have hco := ho.1
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [B, A]
    positivity
  let : IsProbabilityMeasure S.P_Z := (observation_loss_law S Ymin Ymax MY hy).1
  have hW : Measurable W := by
    dsimp [W]
    unfold whitenedFeature
    fun_prop
  have hc (j : Fin L) (i : Fin n) : Measurable (fun s : Sample X n =>
      blp_centeredScore S.P_Z W
        (fun z => dr_pseudo_outcome z (clippedRegression fold rawG Ymin Ymax s j)
          (inducedWeight (clippedPropensity fold rawM co s j))) β (s i)) := by
    have hs := blp_centered_family_measurable S.P_Z W hW
      (outsideDR fold rawG rawM co Ymin Ymax j)
      (measurable_outsideDR fold rawG rawM hG hM co Ymin Ymax j) β
    have hp : Measurable (fun s : Sample X n =>
        ((fun a : {a : Fin n // a ∉ fold j} => s a.1), s i)) := by fun_prop
    have heq (s : Sample X n) :
        outsideDR fold rawG rawM co Ymin Ymax j (fun a => s a.1) =
          (fun z => dr_pseudo_outcome z (clippedRegression fold rawG Ymin Ymax s j)
            (inducedWeight (clippedPropensity fold rawM co s j))) := by
      funext z
      exact outsideDR_eq_clipped fold rawG rawM co Ymin Ymax s j z
    simpa only [Function.comp_def, Function.uncurry, heq] using hs.comp hp
  constructor
  · apply measurableSet_le _ measurable_const
    change Measurable (fun s : Sample X n => ‖(n : ℝ)⁻¹ • ∑ j, ∑ i ∈ fold j,
      blp_centeredScore S.P_Z W
        (fun z => dr_pseudo_outcome z (clippedRegression fold rawG Ymin Ymax s j)
          (inducedWeight (clippedPropensity fold rawM co s j))) β (s i)‖)
    fun_prop
  · apply h.2.trans
    apply measure_mono
    intro s hs
    apply blp_norm_fold_average_le fold hfold
    intro j
    exact (hs j).trans (blp_fold_bernstein_sqrt_bound fold hfold δ B hδ hδ1 hB hn j)

end
end Papers.CateLrNov22.Prior
