module
public import Papers.CateLrNov22.Prior.Helpers.Features
public import Causalean.Mathlib.LinearAlgebra.NormalEquations

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
variable {X : Type*} [MeasurableSpace X] (PX : Measure X) [IsProbabilityMeasure PX] {k : ℕ}
/-- If [the feature map is measurable](hyp:heta) and [its population second-moment
matrix is positive definite](hyp:hcov), then [each feature coordinate is square
integrable](goal). -/
lemma feature_coordinate_memLp (eta : X → Euclid k) (heta : Measurable eta)
    (hcov : assumption_lr_blp_feature_covariance PX eta) (j : Fin k) :
    MemLp (fun x => eta x j) 2 PX := by
  exact feature_memLp_of_posDef PX eta heta hcov j

/-- If [the feature map is measurable](hyp:heta) and [its population second-moment
matrix is positive definite](hyp:hcov), then [every linear prediction formed from
these features is square integrable](goal). -/
lemma feature_prediction_memLp (eta : X → Euclid k) (heta : Measurable eta)
    (hcov : assumption_lr_blp_feature_covariance PX eta) (v : Euclid k) :
    MemLp (fun x => inner ℝ v (eta x)) 2 PX := by
  have hsum : MemLp (fun x => ∑ j, v j * eta x j) 2 PX :=
    memLp_finsetSum _ (fun j _ => (feature_coordinate_memLp PX eta heta hcov j).const_mul (v j))
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using hsum

/-- If [the feature map is measurable](hyp:heta) and [its population second-moment
matrix is positive definite](hyp:hcov), then [the second moment of a linear
prediction equals the quadratic form of its coefficient vector with that
matrix](goal). -/
lemma feature_prediction_second_moment (eta : X → Euclid k) (heta : Measurable eta)
    (hcov : assumption_lr_blp_feature_covariance PX eta) (v : Euclid k) :
    (∫ x, (inner ℝ v (eta x))^2 ∂PX) =
      ∑ i, ∑ j, v i * featureCovariance PX eta i j * v j := by
  have hi (i j : Fin k) : Integrable
      (fun x => (v i * eta x i) * (v j * eta x j)) PX :=
    ((feature_coordinate_memLp PX eta heta hcov i).const_mul (v i)).integrable_mul
      ((feature_coordinate_memLp PX eta heta hcov j).const_mul (v j))
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, pow_two]
  simp_rw [Fintype.sum_mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j _
      calc
        _ = (v i * v j) * ∫ x, eta x i * eta x j ∂PX := by
          rw [← integral_const_mul]
          congr 1
          funext x
          ring
        _ = _ := by unfold featureCovariance; ring
    · intro j _
      simpa only [mul_comm] using hi i j
  · intro i _
    exact integrable_finsetSum _ (fun j _ => by simpa only [mul_comm] using hi i j)

/-- If [the feature map is measurable](hyp:heta) and [its population second-moment
matrix is positive definite](hyp:hcov), then [a linear prediction has finite
population L2 norm, equal to the square root of the quadratic form of its
coefficient vector with that matrix](goal). -/
lemma feature_prediction_norm (eta : X → Euclid k) (heta : Measurable eta)
    (hcov : assumption_lr_blp_feature_covariance PX eta) (v : Euclid k) :
    eLpNorm (fun x => inner ℝ v (eta x)) 2 PX < ⊤ ∧
      populationNorm PX 2 (fun x => inner ℝ v (eta x)) = coefficientNorm PX eta v := by
  have hf := feature_prediction_memLp PX eta heta hcov v
  refine ⟨hf.eLpNorm_lt_top, ?_⟩
  have hsquare : populationNorm PX 2 (fun x => inner ℝ v (eta x)) ^ 2 =
      ∑ i, ∑ j, v i * featureCovariance PX eta i j * v j := by
    rw [populationNorm, ← Lp.norm_toLp _ hf, ← real_inner_self_eq_norm_sq, L2.inner_def]
    calc
      _ = ∫ x, (inner ℝ v (eta x))^2 ∂PX := by
        apply integral_congr_ae
        filter_upwards [hf.coeFn_toLp] with x hx
        simp only [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      _ = _ := feature_prediction_second_moment PX eta heta hcov v
  unfold coefficientNorm
  rw [← hsquare]
  exact (Real.sqrt_sq (show 0 ≤ populationNorm PX 2 (fun x => inner ℝ v (eta x)) from ENNReal.toReal_nonneg)).symm
/-- If [the feature map is measurable](hyp:heta) and [its population second-moment
matrix is positive definite](hyp:hcov), then [the L2 inner product of a feature
coordinate with any square-integrable function equals the population integral
of their product](goal). -/
lemma featureL2_inner (eta : X → Euclid k) (heta : Measurable eta)
    (hcov : assumption_lr_blp_feature_covariance PX eta) (j : Fin k) (f : L2 PX) :
    inner ℝ (featureL2 PX eta j) f = ∫ x, eta x j * f x ∂PX := by
  have hj := feature_memLp_of_posDef PX eta heta hcov j
  rw [featureL2, dif_pos hj, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hj.coeFn_toLp] with x hx
  simp only [hx, RCLike.inner_apply, conj_trivial, mul_comm]

/-- If [the feature map is measurable](hyp:heta) and [its population second-moment
matrix is positive definite](hyp:hcov), then [the L2 inner product of any two
feature coordinates equals the corresponding entry of that matrix](goal). -/
lemma featureL2_inner_featureL2 (eta : X → Euclid k) (heta : Measurable eta)
    (hcov : assumption_lr_blp_feature_covariance PX eta) (i j : Fin k) :
    inner ℝ (featureL2 PX eta i) (featureL2 PX eta j) = featureCovariance PX eta i j := by
  rw [featureL2_inner PX eta heta hcov]
  have hj := feature_memLp_of_posDef PX eta heta hcov j
  have hae : (featureL2 PX eta j : X → ℝ) =ᵐ[PX] fun x => eta x j := by
    simpa only [featureL2, dif_pos hj] using hj.coeFn_toLp
  exact integral_congr_ae (hae.mono fun x hx => by exact congrArg (fun t => eta x i * t) hx)

/-- If [the feature map is measurable](hyp:heta) and [its population second-moment
matrix is positive definite](hyp:hcov), then [the L2 projection of a
square-integrable target onto the feature span equals the linear combination
of feature coordinates given by its best linear predictor coefficients](goal). -/
lemma blp_projection_identity (eta : X → Euclid k) (heta : Measurable eta)
    (hcov : assumption_lr_blp_feature_covariance PX eta) (theta0 : L2 PX) :
    featureProjection PX eta theta0 = ∑ j, (blp PX eta theta0).1 j • featureL2 PX eta j := by
  classical
  let v := (blp PX eta theta0).1
  let q : L2 PX := ∑ j, v j • featureL2 PX eta j
  let K := featureSpan PX eta
  have hq : q ∈ K := Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  have hn : (featureCovariance PX eta).mulVec (fun j => v j) =
      fun j => ∫ x, eta x j * theta0 x ∂PX := by
    dsimp only [v, blp]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (ne_of_gt hcov.det_pos)), Matrix.one_mulVec]
  have horth : ∀ w ∈ K, inner ℝ (theta0-q) w = 0 := by
    intro w hw
    apply Submodule.span_induction
      (p := fun w _ => inner ℝ (theta0-q) w = 0) ?_ ?_ ?_ ?_ hw
    · intro w hw
      obtain ⟨j, rfl⟩ := hw
      rw [real_inner_comm, inner_sub_right]
      change inner ℝ (featureL2 PX eta j) theta0 -
        inner ℝ (featureL2 PX eta j) (∑ i, v i • featureL2 PX eta i) = 0
      rw [inner_sum]
      simp_rw [inner_smul_right, featureL2_inner_featureL2 PX eta heta hcov]
      rw [featureL2_inner PX eta heta hcov]
      have hj := congrFun hn j
      change (∑ i, featureCovariance PX eta j i * v i) = _ at hj
      simpa only [mul_comm] using (sub_eq_zero.mpr hj.symm)
    · simp
    · intro x y hx hy hix hiy
      rw [inner_add_right, hix, hiy, add_zero]
    · intro c x hx hix
      rw [inner_smul_right, hix, mul_zero]
  have hp := Causalean.Mathlib.Analysis.convexProj_spec
    (K : Set (L2 PX)) (featureSpan_nonempty PX eta)
    (featureSpan_closed PX eta) (featureSpan_convex PX eta) theta0
  let p := featureProjection PX eta theta0
  have hpm : p ∈ K := hp.1
  have hpo : ∀ w ∈ K, inner ℝ (theta0-p) w = 0 :=
    (K.norm_eq_iInf_iff_real_inner_eq_zero hpm).mp hp.2
  have hdiff := K.sub_mem hpm hq
  have hz : inner ℝ (p-q) (p-q) = 0 := by
    have ha := horth (p-q) hdiff
    have hb := hpo (p-q) hdiff
    have he : p-q = (theta0-q)-(theta0-p) := by abel
    calc
      _ = inner ℝ ((theta0-q)-(theta0-p)) (p-q) := congrArg (fun z => inner ℝ z (p-q)) he
      _ = 0 := by rw [inner_sub_left, ha, hb, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)
/-- If [a real square matrix is positive definite](hyp:hS), then [multiplying its
inverse square root by itself gives its inverse](goal). -/
lemma inverseSqrt_square (S : Matrix (Fin k) (Fin k) ℝ) (hS : S.PosDef) :
    inverseSqrt S * inverseSqrt S = S⁻¹ := by
  classical
  have hB := Classical.choose_spec (inverseSqrt_exists S hS)
  unfold inverseSqrt
  rw [dif_pos hS]
  change (Classical.choose (inverseSqrt_exists S hS)) *
    (Classical.choose (inverseSqrt_exists S hS)) = S⁻¹
  let B := Classical.choose (inverseSqrt_exists S hS)
  have hi : B⁻¹ = B * S := Matrix.inv_eq_left_inv hB.2
  apply Eq.symm
  apply Matrix.inv_eq_left_inv
  rw [Matrix.mul_assoc, ← hi]
  exact Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr (ne_of_gt hB.1.det_pos))

/-- If [the feature map is measurable](hyp:heta), [its population second-moment
matrix is positive definite](hyp:hcov), and [a scalar function is square
integrable](hyp:hf), then [the population integral of that function times the
whitened feature vector equals the inverse square root of the second-moment
matrix applied to the vector of integrals of feature coordinates times the
function](goal). -/
lemma whitenedFeature_product_integral (eta : X → Euclid k) (heta : Measurable eta)
    (hcov : assumption_lr_blp_feature_covariance PX eta) (f : X → ℝ) (hf : MemLp f 2 PX) :
    (∫ x, f x • whitenedFeature PX eta x ∂PX) =
      WithLp.toLp 2 ((inverseSqrt (featureCovariance PX eta)).mulVec
        (fun j => ∫ x, eta x j * f x ∂PX)) := by
  let B := inverseSqrt (featureCovariance PX eta)
  have hi (j : Fin k) : Integrable (fun x => eta x j * f x) PX :=
    (feature_memLp_of_posDef PX eta heta hcov j).integrable_mul hf
  have hterm (i j : Fin k) : Integrable (fun x => f x * (B i j * eta x j)) PX := by
    apply ((hi j).const_mul (B i j)).congr
    exact Filter.Eventually.of_forall fun x => by ring
  have hcoord (i : Fin k) : Integrable (fun x => (f x • whitenedFeature PX eta x) i) PX := by
    change Integrable (fun x => f x * ∑ j, B i j * eta x j) PX
    simp_rw [Finset.mul_sum]
    exact integrable_finsetSum _ (fun j _ => hterm i j)
  apply PiLp.ext
  intro i
  rw [eval_integral_piLp hcoord]
  change (∫ x, f x * ∑ j, B i j * eta x j ∂PX) =
    ∑ j, B i j * ∫ x, eta x j * f x ∂PX
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by ring
  · intro j _
    exact hterm i j

/-- If [the feature map is measurable](hyp:heta), [its population second-moment
matrix is positive definite](hyp:hcov), and [a scalar function is square
integrable](hyp:hf), then [the Euclidean norm of the population integral of the
function times the whitened features equals the L2 norm of its projection onto
the feature span](goal). -/
lemma feature_product_projection (eta : X → Euclid k) (heta : Measurable eta)
    (hcov : assumption_lr_blp_feature_covariance PX eta) (f : X → ℝ) (hf : MemLp f 2 PX) :
    featureProductNorm PX eta f = ‖featureProjection PX eta (hf.toLp f)‖ := by
  classical
  let S := featureCovariance PX eta
  let B := inverseSqrt S
  let c : Fin k → ℝ := fun j => ∫ x, eta x j * f x ∂PX
  let v : Euclid k := WithLp.toLp 2 (S⁻¹.mulVec c)
  have hS : S.PosDef := hcov
  have hB : B.transpose = B := by
    dsimp only [B, inverseSqrt]
    rw [dif_pos hS]
    exact (Matrix.isHermitian_iff_isSymm.mp
      (Classical.choose_spec (inverseSqrt_exists S hS)).1.isHermitian).eq
  have hBB : B * B = S⁻¹ := inverseSqrt_square S hcov
  have hv : (blp PX eta (hf.toLp f)).1 = v := by
    change WithLp.toLp 2 (S⁻¹.mulVec _) = WithLp.toLp 2 (S⁻¹.mulVec c)
    apply congrArg (WithLp.toLp 2)
    apply congrArg (S⁻¹.mulVec)
    funext j
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
  have hnormal : S.mulVec (fun j => v j) = c := by
    change S.mulVec (S⁻¹.mulVec c) = c
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (ne_of_gt hcov.det_pos)), Matrix.one_mulVec]
  have hp : ‖featureProjection PX eta (hf.toLp f)‖^2 =
      (S⁻¹.mulVec c) ⬝ᵥ c := by
    rw [← real_inner_self_eq_norm_sq, blp_projection_identity PX eta heta hcov, hv]
    rw [sum_inner]
    simp_rw [inner_smul_left, inner_sum, inner_smul_right,
      featureL2_inner_featureL2 PX eta heta hcov]
    change (∑ i, v i * ∑ j, v j * S i j) = _
    simp_rw [mul_comm (v _) (S _ _)]
    change (fun i => v i) ⬝ᵥ (S.mulVec (fun j => v j)) = _
    rw [hnormal]
  have hw : featureProductNorm PX eta f ^ 2 = (S⁻¹.mulVec c) ⬝ᵥ c := by
    unfold featureProductNorm
    rw [whitenedFeature_product_integral PX eta heta hcov f hf,
      EuclideanSpace.real_norm_sq_eq]
    change (∑ i, (B.mulVec c i)^2) = _
    simp_rw [pow_two]
    change (B.mulVec c) ⬝ᵥ (B.mulVec c) = _
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hB, hBB]
    rw [← Matrix.dotProduct_mulVec]
    exact dotProduct_comm _ _
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hw.trans hp.symm)
/-- If [the sample contains at least one observation](hyp:hn) and [a coefficient
vector minimizes the sum of squared residuals for the sample scores](hyp:hmin),
then [whenever the empirical feature second-moment matrix has nonzero determinant,
that vector equals the inverse of this matrix applied to the empirical mean of
the scores times the feature vector](goal). -/
lemma leastSquares_inverse_formula {n : ℕ} (hn : 1 ≤ n) (eta : X → Euclid k)
    (scores : Sample X n → Fin n → ℝ) (sample : Sample X n)
    (v : Euclid k) (hmin : ∀ beta, leastSquaresLoss eta scores sample v ≤ leastSquaresLoss eta scores sample beta) :
    let Gram : Matrix (Fin k) (Fin k) ℝ := fun i j => (n : ℝ)⁻¹*∑ l, eta (sample l).1 i*eta (sample l).1 j
    Gram.det ≠ 0 → v = WithLp.toLp 2 (Gram⁻¹.mulVec (fun j => (n : ℝ)⁻¹*∑ i, scores sample i*eta (sample i).1 j)) := by
  classical
  dsimp only
  intro hdet
  let Gram : Matrix (Fin k) (Fin k) ℝ :=
    fun i j => (n : ℝ)⁻¹*∑ l, eta (sample l).1 i*eta (sample l).1 j
  have hnormal := Causalean.Mathlib.LinearAlgebra.NormalEquations.lstsq_normal_equations
    (Φ := fun i j => eta (sample i).1 j) (w := fun _ => (1 : ℝ))
    (Y := scores sample) (c := fun j => v j) (fun _ => by norm_num) (by
      intro beta
      simpa only [Causalean.Mathlib.LinearAlgebra.NormalEquations.lstsqObjective,
        Causalean.Mathlib.LinearAlgebra.NormalEquations.lstsqResidual,
        leastSquaresLoss, one_mul, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, mul_comm] using hmin (WithLp.toLp 2 beta))
  have hne : Gram.mulVec (fun j => v j) =
      fun j => (n : ℝ)⁻¹*∑ i, scores sample i*eta (sample i).1 j := by
    funext j
    have hj := hnormal j
    simp only [Causalean.Mathlib.LinearAlgebra.NormalEquations.lstsqResidual,
      one_mul, sub_mul, Finset.sum_sub_distrib] at hj
    have hs : (∑ l, (∑ i, v i * eta (sample l).1 i) * eta (sample l).1 j) =
        ∑ i, (∑ l, eta (sample l).1 j * eta (sample l).1 i) * v i := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro l _
      ring
    change (∑ i, ((n : ℝ)⁻¹*∑ l, eta (sample l).1 j*eta (sample l).1 i)*v i) = _
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    rw [← hs, ← sub_eq_zero.mp hj]
  have hsol : (fun j => v j) = Gram⁻¹.mulVec
      (fun j => (n : ℝ)⁻¹*∑ i, scores sample i*eta (sample i).1 j) := by
    rw [← hne, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  exact congrArg (WithLp.toLp 2) hsol
end
end Papers.CateLrNov22.Prior
