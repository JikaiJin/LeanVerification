module
public import Papers.CateLrNov22.Prior.Helpers.FeatureGeometry
public import Papers.CateLrNov22.Prior.Helpers.BLPGramConcentration

/-! Exact whitening of the actual least-squares normal equations.

The coefficient transform uses the inverse of the chosen `inverseSqrt`,
so it agrees with the feature transform without choosing a second root.
-/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators InnerProductSpace
noncomputable section

/-- If [a matrix is positive definite](hyp:hS), [its chosen inverse square root
is positive definite](goal). -/
lemma blp_inverseSqrt_posDef {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ)
    (hS : S.PosDef) : (inverseSqrt S).PosDef := by
  unfold inverseSqrt
  rw [dif_pos hS]
  exact (Classical.choose_spec (inverseSqrt_exists S hS)).1

/-- If [a matrix is positive definite](hyp:hS), [its chosen inverse square root
equals its transpose](goal). -/
lemma blp_inverseSqrt_transpose {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ)
    (hS : S.PosDef) : (inverseSqrt S).transpose = inverseSqrt S := by
  exact (Matrix.isHermitian_iff_isSymm.mp
    (blp_inverseSqrt_posDef S hS).isHermitian).eq

/-- If [a matrix is positive definite](hyp:hS), [the square of the inverse of
its chosen inverse square root equals the original matrix](goal). -/
lemma blp_inverseSqrt_inverse_square {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ)
    (hS : S.PosDef) : (inverseSqrt S)⁻¹ * (inverseSqrt S)⁻¹ = S := by
  rw [← Matrix.mul_inv_rev, inverseSqrt_square S hS]
  exact Matrix.nonsing_inv_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (ne_of_gt hS.det_pos))

/-- If [the matrix used for whitening is positive definite](hyp:hS),
[transforming a feature vector by its inverse square root and a coefficient vector
by the inverse transformation preserves their inner product exactly](goal). -/
lemma blp_prediction_whitening {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ)
    (hS : S.PosDef) (x v : Euclid k) :
    inner ℝ (Matrix.toEuclideanLin (inverseSqrt S) x)
      (Matrix.toEuclideanLin (inverseSqrt S)⁻¹ v) = inner ℝ x v := by
  classical
  let B := inverseSqrt S
  have hB : B.transpose = B := blp_inverseSqrt_transpose S hS
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr
    (ne_of_gt (blp_inverseSqrt_posDef S hS).det_pos)
  simp only [Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  change (B⁻¹.mulVec (fun i => v i)) ⬝ᵥ (B.mulVec (fun i => x i)) =
    (fun i => v i) ⬝ᵥ (fun i => x i)
  rw [← Matrix.dotProduct_transpose_mulVec B,
    Matrix.mulVec_mulVec, hB, Matrix.mul_nonsing_inv B hu, Matrix.one_mulVec,
    dotProduct_comm]

/-- If [the population feature second-moment matrix is positive definite](hyp:hcov),
[the covariance norm of a coefficient vector equals the Euclidean norm of that
vector transformed by the inverse of the chosen inverse square root of the
second-moment matrix](goal). -/
lemma blp_coefficientNorm_whitening {X : Type*} [MeasurableSpace X]
    (PX : Measure X) {k : ℕ} (eta : X → Euclid k)
    (hcov : assumption_lr_blp_feature_covariance PX eta) (v : Euclid k) :
    coefficientNorm PX eta v =
      ‖Matrix.toEuclideanLin (inverseSqrt (featureCovariance PX eta))⁻¹ v‖ := by
  classical
  let S := featureCovariance PX eta
  let B := inverseSqrt S
  have hB : B.transpose = B := blp_inverseSqrt_transpose S hcov
  have hgram : B⁻¹.transpose * B⁻¹ = S := by
    rw [Matrix.transpose_nonsing_inv, hB]
    exact blp_inverseSqrt_inverse_square S hcov
  have hn : ‖Matrix.toEuclideanLin B⁻¹ v‖^2 =
      ∑ i, ∑ j, v i * S i j * v j := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial]
    change (B⁻¹.mulVec (fun i => v i)) ⬝ᵥ (B⁻¹.mulVec (fun i => v i)) = _
    rw [← Matrix.dotProduct_transpose_mulVec B⁻¹, Matrix.mulVec_mulVec, hgram]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  unfold coefficientNorm
  rw [← hn, Real.sqrt_sq (norm_nonneg _)]

/-- If [a coefficient vector minimizes the empirical sum of squared residuals
over all coefficient vectors](hyp:hmin), [the sample average of each residual
times its feature vector is zero](goal), including for an empty sample. -/
lemma blp_leastSquares_score_zero {X : Type*} [MeasurableSpace X]
    {k n : ℕ} (eta : X → Euclid k) (scores : Sample X n → Fin n → ℝ)
    (s : Sample X n) (v : Euclid k)
    (hmin : ∀ beta, leastSquaresLoss eta scores s v ≤ leastSquaresLoss eta scores s beta) :
    (n : ℝ)⁻¹ • ∑ i, (scores s i - inner ℝ v (eta (s i).1)) • eta (s i).1 = 0 := by
  have he := blp_leastSquares_normal_equation eta scores s v hmin
  rw [blpEmpiricalGram_apply] at he
  simp only [sub_smul, Finset.sum_sub_distrib, smul_sub]
  simpa only [real_inner_comm] using sub_eq_zero.mpr he.symm

/-- If [the population feature second-moment matrix is positive definite](hyp:hcov)
and [a coefficient vector minimizes the empirical sum of squared residuals](hyp:hmin),
[the average residual times the whitened feature vector is zero when predictions
use the coefficient vector transformed by the inverse whitening matrix](goal). -/
lemma blp_whitened_leastSquares_score_zero {X : Type*} [MeasurableSpace X]
    (PX : Measure X) {k n : ℕ} (eta : X → Euclid k)
    (scores : Sample X n → Fin n → ℝ) (s : Sample X n) (v : Euclid k)
    (hcov : assumption_lr_blp_feature_covariance PX eta)
    (hmin : ∀ beta, leastSquaresLoss eta scores s v ≤ leastSquaresLoss eta scores s beta) :
    let b := Matrix.toEuclideanLin (inverseSqrt (featureCovariance PX eta))⁻¹ v
    (n : ℝ)⁻¹ • ∑ i, (scores s i - inner ℝ b (whitenedFeature PX eta (s i).1)) •
      whitenedFeature PX eta (s i).1 = 0 := by
  have he := congrArg (Matrix.toEuclideanLin (inverseSqrt (featureCovariance PX eta)))
    (blp_leastSquares_score_zero eta scores s v hmin)
  simp only [map_smul, map_sum, map_zero] at he
  dsimp only
  simpa only [whitenedFeature, ← Matrix.toLpLin_apply 2 2, real_inner_comm,
    blp_prediction_whitening _ hcov] using he

/-- For any two coefficient vectors and any observed features and outcomes,
[the empirical Gram operator applied to their difference equals the average
residual times the feature vector at the second coefficient vector minus the
same average at the first coefficient vector](goal). -/
lemma blp_gram_score_difference {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (Z : Fin n → E) (y : Fin n → ℝ) (b b0 : E) :
    blpEmpiricalGram Z (b-b0) =
      ((n : ℝ)⁻¹ • ∑ i, (y i-inner ℝ b0 (Z i)) • Z i) -
      ((n : ℝ)⁻¹ • ∑ i, (y i-inner ℝ b (Z i)) • Z i) := by
  rw [blpEmpiricalGram_apply, ← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← sub_smul, inner_sub_right, real_inner_comm (Z i)]
  congr 1
  rw [real_inner_comm (Z i)]
  ring

/-- If [the population feature second-moment matrix is positive definite](hyp:hcov)
and [the fitted coefficient vector minimizes the empirical sum of squared
residuals](hyp:hmin), [the empirical Gram operator of the whitened features applied
to the fitted-minus-reference coefficient difference transformed by the inverse
whitening matrix equals the sample average of the reference residual times the
whitened feature vector](goal). -/
lemma blp_whitened_error_normal_equation {X : Type*} [MeasurableSpace X]
    (PX : Measure X) {k n : ℕ} (eta : X → Euclid k)
    (scores : Sample X n → Fin n → ℝ) (s : Sample X n) (v v0 : Euclid k)
    (hcov : assumption_lr_blp_feature_covariance PX eta)
    (hmin : ∀ beta, leastSquaresLoss eta scores s v ≤ leastSquaresLoss eta scores s beta) :
    blpEmpiricalGram (fun i => whitenedFeature PX eta (s i).1)
        (Matrix.toEuclideanLin (inverseSqrt (featureCovariance PX eta))⁻¹ (v-v0)) =
      (n : ℝ)⁻¹ • ∑ i, (scores s i-inner ℝ v0 (eta (s i).1)) •
        whitenedFeature PX eta (s i).1 := by
  have hz := blp_whitened_leastSquares_score_zero PX eta scores s v hcov hmin
  have he := blp_gram_score_difference (fun i => whitenedFeature PX eta (s i).1)
    (scores s) (Matrix.toEuclideanLin (inverseSqrt (featureCovariance PX eta))⁻¹ v)
    (Matrix.toEuclideanLin (inverseSqrt (featureCovariance PX eta))⁻¹ v0)
  rw [hz, sub_zero, ← map_sub] at he
  simpa only [whitenedFeature, ← Matrix.toLpLin_apply 2 2, real_inner_comm,
    blp_prediction_whitening _ hcov] using he

/-- If [the population feature second-moment matrix is positive definite](hyp:hcov),
[the fitted coefficient vector minimizes the empirical sum of squared residuals](hyp:hmin),
and [the empirical Gram operator of the whitened features is within one half of
the identity in operator norm](hyp:hgram), [the covariance norm of the
fitted-minus-reference coefficient difference is at most twice the norm of the
sample average of the reference residual times the whitened feature vector](goal). -/
lemma blp_whitened_leastSquares_error_of_gram {X : Type*} [MeasurableSpace X]
    (PX : Measure X) {k n : ℕ} (eta : X → Euclid k)
    (scores : Sample X n → Fin n → ℝ) (s : Sample X n) (v v0 : Euclid k)
    (hcov : assumption_lr_blp_feature_covariance PX eta)
    (hmin : ∀ beta, leastSquaresLoss eta scores s v ≤ leastSquaresLoss eta scores s beta)
    (hgram : ‖blpEmpiricalGram (fun i => whitenedFeature PX eta (s i).1) -
      ContinuousLinearMap.id ℝ (Euclid k)‖ ≤ (1 / 2 : ℝ)) :
    coefficientNorm PX eta (v-v0) ≤
      2*‖(n : ℝ)⁻¹ • ∑ i, (scores s i-inner ℝ v0 (eta (s i).1)) •
        whitenedFeature PX eta (s i).1‖ := by
  let e := Matrix.toEuclideanLin (inverseSqrt (featureCovariance PX eta))⁻¹ (v-v0)
  let z := (n : ℝ)⁻¹ • ∑ i, (scores s i-inner ℝ v0 (eta (s i).1)) •
    whitenedFeature PX eta (s i).1
  have he : blpEmpiricalGram (fun i => whitenedFeature PX eta (s i).1) e = z :=
    blp_whitened_error_normal_equation PX eta scores s v v0 hcov hmin
  have hc := blp_gram_coercive_of_norm _ hgram e
  rw [he] at hc
  have hi := (le_abs_self (inner ℝ e z)).trans (abs_real_inner_le_norm e z)
  rw [blp_coefficientNorm_whitening PX eta hcov]
  change ‖e‖ ≤ 2*‖z‖
  by_cases hzero : ‖e‖ = 0
  · rw [hzero]
    positivity
  · have hp : 0 < ‖e‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith

/-- For any directional sub-Gaussian bound K2, [there is a positive constant C
such that, for measurable features with positive definite population second-moment
matrix, isotropic whitened features satisfying that bound and the exponential-moment
characterization of their sub-Gaussian norm, observations with the specified
covariate marginal, confidence level delta strictly between zero and one, and
sample size at least C times the sum of the feature dimension and log(4/delta),
every empirical least-squares minimizer and reference coefficient vector satisfy
the following bound for every real t: the probability that their covariance-norm
distance exceeds 2t is at most delta/2 plus the probability that the norm of the
average reference residual times the whitened feature vector exceeds t](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma blp_coefficient_error_probability_of_score (K2 : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type) [MeasurableSpace X] (PX : Measure X) [IsProbabilityMeasure PX]
      (Q : Measure (Observation X)) [IsProbabilityMeasure Q]
      (k : ℕ) (eta : X → Euclid k),
      Q.map Prod.fst = PX → Measurable eta →
      assumption_lr_blp_feature_covariance PX eta →
      assumption_eta_tails_isotropy PX eta →
      assumption_eta_tails_subgaussian PX eta K2 → assumption_pin_16 PX eta →
    ∀ delta : ℝ, 0 < delta → delta < 1 → ∀ n : ℕ,
      C*(k+Real.log (4/delta)) ≤ n →
    ∀ (scores : Sample X n → Fin n → ℝ) (v : Sample X n → Euclid k) (v0 : Euclid k),
      (∀ s beta, leastSquaresLoss eta scores s (v s) ≤ leastSquaresLoss eta scores s beta) →
    ∀ t : ℝ,
      sampleLaw Q n {s | 2*t < coefficientNorm PX eta (v s-v0)} ≤
        ENNReal.ofReal (delta/2) +
          sampleLaw Q n {s | t < ‖(n : ℝ)⁻¹ • ∑ i,
            (scores s i-inner ℝ v0 (eta (s i).1)) • whitenedFeature PX eta (s i).1‖} := by
  classical
  obtain ⟨C, hC, hprob⟩ := blp_observed_gram_half_probability K2
  refine ⟨C, hC, ?_⟩
  intro X _ PX _ Q _ k eta hlaw heta hcov hiso htail hpin delta hd hd1 n hn
    scores v v0 hmin t
  let A : Set (Sample X n) := {s | (1 / 2 : ℝ) <
    ‖blpEmpiricalGram (fun i => whitenedFeature PX eta (s i).1) -
      ContinuousLinearMap.id ℝ (Euclid k)‖}
  let B : Set (Sample X n) := {s | t < ‖(n : ℝ)⁻¹ • ∑ i,
    (scores s i-inner ℝ v0 (eta (s i).1)) • whitenedFeature PX eta (s i).1‖}
  have hsub : {s | 2*t < coefficientNorm PX eta (v s-v0)} ⊆ A ∪ B := by
    intro s hs
    by_cases hA : s ∈ A
    · exact Or.inl hA
    · right
      have hgram : ‖blpEmpiricalGram (fun i => whitenedFeature PX eta (s i).1) -
          ContinuousLinearMap.id ℝ (Euclid k)‖ ≤ (1 / 2 : ℝ) := le_of_not_gt hA
      have he := blp_whitened_leastSquares_error_of_gram PX eta scores s (v s) v0
        hcov (hmin s) hgram
      change t < _
      change 2*t < _ at hs
      linarith
  calc
    _ ≤ sampleLaw Q n (A ∪ B) := measure_mono hsub
    _ ≤ sampleLaw Q n A + sampleLaw Q n B := measure_union_le A B
    _ ≤ _ := add_le_add
      (hprob X PX Q k eta hlaw heta hiso htail hpin delta hd hd1 n hn) le_rfl

end
end Papers.CateLrNov22.Prior
