module
public import Papers.CateLrNov22.Prior.Helpers.BLPUpperTools
public import Papers.CateLrNov22.Prior.Helpers.BLPWhitenedNormal
public import Papers.CateLrNov22.Prior.Helpers.ObservationBias

/-! Population normal equations and the actual BLP reference coefficient bound. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators InnerProductSpace
noncomputable section

variable {X : Type*} [MeasurableSpace X] (PX : Measure X)
  [IsProbabilityMeasure PX] {k : ℕ}

/-- If [the features are measurable](hyp:heta) and [their second-moment matrix is positive
definite](hyp:hcov), [the BLP coefficient norm measured by that matrix is at most the L2 norm
of the target](goal). -/
lemma blp_coefficientNorm_le_target (eta : X → Euclid k) (heta : Measurable eta)
    (hcov : assumption_lr_blp_feature_covariance PX eta) (f : L2 PX) :
    coefficientNorm PX eta (blp PX eta f).1 ≤ ‖f‖ := by
  rw [← feature_sum_norm PX eta heta hcov, ← blp_projection_identity PX eta heta hcov]
  have h := Causalean.Mathlib.Analysis.convexProj_le_of_mem
    (featureSpan PX eta : Set (L2 PX)) (featureSpan_nonempty PX eta)
    (featureSpan_closed PX eta) (featureSpan_convex PX eta) f 0
    (featureSpan PX eta).zero_mem
  simpa only [featureProjection, projection, sub_zero] using h

/-- If [the features are measurable](hyp:heta) and [their second-moment matrix is positive
definite](hyp:hcov), [the population mean of each feature coordinate times the BLP residual
is zero](goal). -/
lemma blp_population_coordinate_normal (eta : X → Euclid k) (heta : Measurable eta)
    (hcov : assumption_lr_blp_feature_covariance PX eta) (f : L2 PX) (j : Fin k) :
    ∫ x, eta x j * (f x-inner ℝ (blp PX eta f).1 (eta x)) ∂PX = 0 := by
  classical
  let v := (blp PX eta f).1
  have hi := (feature_coordinate_memLp PX eta heta hcov j).integrable_mul
    (Lp.memLp f)
  have hp := (feature_coordinate_memLp PX eta heta hcov j).integrable_mul
    (feature_prediction_memLp PX eta heta hcov v)
  have hn : (featureCovariance PX eta).mulVec (fun i => v i) =
      fun i => ∫ x, eta x i * f x ∂PX := by
    dsimp only [v, blp]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (ne_of_gt hcov.det_pos)), Matrix.one_mulVec]
  have hpred : (∫ x, eta x j * inner ℝ v (eta x) ∂PX) =
      (featureCovariance PX eta).mulVec (fun i => v i) j := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      calc
        _ = v i * ∫ x, eta x j * eta x i ∂PX := by
          rw [← integral_const_mul]
          congr 1
          funext x
          ring
        _ = _ := by simp only [featureCovariance]; ring
    · intro i _
      simpa only [Pi.mul_apply, mul_assoc, mul_comm, mul_left_comm] using
        ((feature_coordinate_memLp PX eta heta hcov j).integrable_mul
          (feature_coordinate_memLp PX eta heta hcov i)).const_mul (v i)
  change (∫ x, eta x j * (f x-inner ℝ v (eta x)) ∂PX) = 0
  simp_rw [mul_sub]
  rw [show (∫ x, eta x j * f x - eta x j * inner ℝ v (eta x) ∂PX) =
    (∫ x, eta x j * f x ∂PX) - ∫ x, eta x j * inner ℝ v (eta x) ∂PX from integral_sub hi hp]
  rw [hpred, congrFun hn j, sub_self]

/-- If [the features are measurable](hyp:heta) and [their second-moment matrix is positive
definite](hyp:hcov), [the BLP residual times the whitened feature vector is integrable and
has population mean zero](goal). -/
lemma blp_population_whitened_residual (eta : X → Euclid k) (heta : Measurable eta)
    (hcov : assumption_lr_blp_feature_covariance PX eta) (f : L2 PX) :
    Integrable (fun x => (f x-inner ℝ (blp PX eta f).1 (eta x)) •
      whitenedFeature PX eta x) PX ∧
    (∫ x, (f x-inner ℝ (blp PX eta f).1 (eta x)) •
      whitenedFeature PX eta x ∂PX) = 0 := by
  classical
  let e := fun x => f x-inner ℝ (blp PX eta f).1 (eta x)
  have he : MemLp e 2 PX := (Lp.memLp f).sub
    (feature_prediction_memLp PX eta heta hcov _)
  have hi (j : Fin k) : Integrable (fun x => e x * whitenedFeature PX eta x j) PX := by
    have hZ : MemLp (fun x => whitenedFeature PX eta x j) 2 PX := by
      change MemLp (fun x => ∑ i, inverseSqrt (featureCovariance PX eta) j i * eta x i) 2 PX
      exact memLp_finsetSum _ (fun i _ =>
        (feature_coordinate_memLp PX eta heta hcov i).const_mul _)
    exact he.integrable_mul hZ
  refine ⟨integrable_piLp_iff.mpr (fun j => by simpa using hi j), ?_⟩
  apply PiLp.ext
  intro j
  rw [eval_integral_piLp (fun i => by simpa using hi i)]
  change (∫ x, e x * (∑ i, inverseSqrt (featureCovariance PX eta) j i * eta x i) ∂PX) = 0
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro i _
    calc
      _ = inverseSqrt (featureCovariance PX eta) j i *
          ∫ x, eta x i * e x ∂PX := by
        rw [← integral_const_mul]
        congr 1
        funext x
        ring
      _ = 0 := by rw [blp_population_coordinate_normal PX eta heta hcov f i, mul_zero]
  · intro i _
    simpa only [Pi.mul_apply, mul_assoc, mul_comm, mul_left_comm] using
      (he.integrable_mul (feature_coordinate_memLp PX eta heta hcov i)).const_mul
        (inverseSqrt (featureCovariance PX eta) j i)

/-- Under [overlap with constant co](hyp:ho) and [outcomes in the interval from Ymin to Ymax
of length MY](hyp:hy), [the absolute CATE is at most MY almost surely under the covariate law](goal). -/
lemma blp_observation_cate_bound {P : Causalean.PO.POSystem}
    (S : ObservationSystem (P := P) (X := X)) (co Ymin Ymax MY : ℝ)
    (ho : overlapAt S co) (hy : intervalOutcome S Ymin Ymax MY) :
    ∀ᵐ x ∂designLaw S, ‖cate S x‖ ≤ MY := by
  have hy' : intervalOutcome S Ymin Ymax (Ymax-Ymin) := by rwa [← hy.2.1]
  have hX : Measurable (observedX S) := by fun_prop [observedX]
  have hq (a : Bool) : ∀ᵐ x ∂designLaw S,
      outcomeRegression S a x ∈ Set.Icc Ymin Ymax := by
    apply (ae_map_iff hX.aemeasurable
      (measurableSet_Icc.preimage (S.2.1 a))).mpr
    exact observation_regression_range S co Ymin Ymax ho hy' a
  filter_upwards [hq true, hq false] with x ht hf
  rw [cate, Real.norm_eq_abs, abs_le, hy.2.1]
  constructor <;> linarith [ht.1, ht.2, hf.1, hf.2]

/-- Under [overlap with constant co](hyp:ho) and [outcomes in the interval from Ymin to Ymax
of length MY](hyp:hy), [the L2 target formed from the arm regressions equals the CATE almost
surely under the covariate law and has L2 norm at most MY](goal). -/
lemma blp_observation_target_norm {P : Causalean.PO.POSystem}
    (S : ObservationSystem (P := P) (X := X)) (co Ymin Ymax MY : ℝ)
    (ho : overlapAt S co) (hy : intervalOutcome S Ymin Ymax MY) :
    ((candidateTargetGeneral (designLaw S) (outcomeRegression S) : L2 (designLaw S)) : X → ℝ)
      =ᵐ[designLaw S] cate S ∧
    ‖candidateTargetGeneral (designLaw S) (outcomeRegression S)‖ ≤ MY := by
  classical
  let : IsProbabilityMeasure (designLaw S) := Measure.isProbabilityMeasure_map
    S.toPOBackdoorSystem.measurable_factualX.aemeasurable
  have hbound := blp_observation_cate_bound S co Ymin Ymax MY ho hy
  have hmeas : Measurable (cate S) := by
    unfold cate
    first | fun_prop | exact (S.2.1 true).sub (S.2.1 false)
  have hmem : MemLp (cate S) 2 (designLaw S) :=
    MemLp.of_bound hmeas.aestronglyMeasurable MY hbound
  have htarget : candidateTargetGeneral (designLaw S) (outcomeRegression S) =
      hmem.toLp (cate S) := by
    change (if h : MemLp (cate S) 2 (designLaw S) then h.toLp (cate S) else 0) = _
    rw [dif_pos hmem]
  rw [htarget]
  refine ⟨hmem.coeFn_toLp, ?_⟩
  rw [Lp.norm_toLp]
  apply ENNReal.toReal_le_of_le_ofReal (by linarith [hy.1, hy.2.1])
  simpa only [measure_univ, ENNReal.one_rpow, one_mul] using
    (eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) hbound)

/-- If [the features are measurable](hyp:heta), [their second-moment matrix under the covariate
law is positive definite](hyp:hcov), [overlap holds with constant co](hyp:ho), and [outcomes lie
between Ymin and Ymax with interval length MY](hyp:hy), [the BLP coefficient transformed to
the whitened feature coordinates has Euclidean norm at most MY](goal). -/
lemma blp_observation_reference_coefficient_bound {P : Causalean.PO.POSystem}
    (S : ObservationSystem (P := P) (X := X)) (eta : X → Euclid k)
    (heta : Measurable eta) (hcov : assumption_lr_blp_feature_covariance (designLaw S) eta)
    (co Ymin Ymax MY : ℝ) (ho : overlapAt S co) (hy : intervalOutcome S Ymin Ymax MY) :
    ‖Matrix.toEuclideanLin (inverseSqrt (featureCovariance (designLaw S) eta))⁻¹
      (blp (designLaw S) eta
        (candidateTargetGeneral (designLaw S) (outcomeRegression S))).1‖ ≤ MY := by
  let : IsProbabilityMeasure (designLaw S) := Measure.isProbabilityMeasure_map
    S.toPOBackdoorSystem.measurable_factualX.aemeasurable
  rw [← blp_coefficientNorm_whitening (designLaw S) eta hcov]
  exact (blp_coefficientNorm_le_target (designLaw S) eta heta hcov _).trans
    (blp_observation_target_norm S co Ymin Ymax MY ho hy).2

/-- If [the features are measurable](hyp:heta), [their second-moment matrix under the covariate
law is positive definite](hyp:hcov), [overlap holds with constant co](hyp:ho), and [outcomes lie
between Ymin and Ymax with interval length MY](hyp:hy), [the CATE minus its population BLP,
multiplied by the whitened feature vector, is integrable and has population mean zero](goal). -/
lemma blp_observation_projection_residual {P : Causalean.PO.POSystem}
    (S : ObservationSystem (P := P) (X := X)) (eta : X → Euclid k)
    (heta : Measurable eta) (hcov : assumption_lr_blp_feature_covariance (designLaw S) eta)
    (co Ymin Ymax MY : ℝ) (ho : overlapAt S co) (hy : intervalOutcome S Ymin Ymax MY) :
    let v := (blp (designLaw S) eta
      (candidateTargetGeneral (designLaw S) (outcomeRegression S))).1
    Integrable (fun x => (cate S x-inner ℝ v (eta x)) •
      whitenedFeature (designLaw S) eta x) (designLaw S) ∧
    (∫ x, (cate S x-inner ℝ v (eta x)) •
      whitenedFeature (designLaw S) eta x ∂designLaw S) = 0 := by
  let : IsProbabilityMeasure (designLaw S) := Measure.isProbabilityMeasure_map
    S.toPOBackdoorSystem.measurable_factualX.aemeasurable
  let f := candidateTargetGeneral (designLaw S) (outcomeRegression S)
  have h := blp_population_whitened_residual (designLaw S) eta heta hcov f
  have heq : (fun x => (f x-inner ℝ (blp (designLaw S) eta f).1 (eta x)) •
      whitenedFeature (designLaw S) eta x) =ᵐ[designLaw S]
      (fun x => (cate S x-inner ℝ (blp (designLaw S) eta f).1 (eta x)) •
      whitenedFeature (designLaw S) eta x) := by
    filter_upwards [(blp_observation_target_norm S co Ymin Ymax MY ho hy).1] with x hx
    rw [hx]
  exact ⟨h.1.congr heq, (integral_congr_ae heq).symm.trans h.2⟩

end
end Papers.CateLrNov22.Prior
