module
public import Papers.CateLrNov22.Prior.Helpers.BLPTanhSampling
public import Papers.CateLrNov22.Prior.Helpers.BLPUpperTools
public import Toolkit.Foundations.Analysis.SpecialFunctions.Hyperbolic

/-! Identification of the tanh moment separation with the actual BLP loss. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators InnerProductSpace
noncomputable section

/-- If [the features are measurable](hyp:heta) and [their population covariance
is positive definite](hyp:hcov), then [the BLP coefficient of the difference
between two square-integrable responses equals the difference between their
BLP coefficients](goal). -/
lemma blp_coefficient_sub {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] {k : ℕ}
    (eta : X → Euclid k) (heta : Measurable eta)
    (hcov : assumption_lr_blp_feature_covariance PX eta) (f g : L2 PX) :
    (blp PX eta (f-g)).1 = (blp PX eta f).1 - (blp PX eta g).1 := by
  simp only [blp]
  simp_rw [← featureL2_inner PX eta heta hcov, inner_sub_right]
  apply PiLp.ext
  intro i
  simp [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]

/-- If [the features are measurable](hyp:heta) and [their population covariance
is positive definite](hyp:hcov), then [the feature projection of the difference
between two square-integrable responses equals the difference between their
feature projections](goal). -/
lemma blp_projection_sub {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] {k : ℕ}
    (eta : X → Euclid k) (heta : Measurable eta)
    (hcov : assumption_lr_blp_feature_covariance PX eta) (f g : L2 PX) :
    featureProjection PX eta (f-g) = featureProjection PX eta f - featureProjection PX eta g := by
  rw [blp_projection_identity PX eta heta hcov, blp_coefficient_sub PX eta heta hcov]
  simp only [PiLp.sub_apply, sub_smul, Finset.sum_sub_distrib]
  rw [blp_projection_identity PX eta heta hcov, blp_projection_identity PX eta heta hcov]

/-- If [the features are measurable](hyp:heta), [their population covariance is
positive definite](hyp:hcov), [f is square-integrable](hyp:hf), and [g is
square-integrable](hyp:hg), then [the L2 distance between their feature projections
equals the Euclidean norm of the population mean of their difference multiplied
by the whitened feature vector](goal). -/
lemma blp_projected_distance_eq_moment {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] {k : ℕ}
    (eta : X → Euclid k) (heta : Measurable eta)
    (hcov : assumption_lr_blp_feature_covariance PX eta)
    (f g : X → ℝ) (hf : MemLp f 2 PX) (hg : MemLp g 2 PX) :
    ‖featureProjection PX eta (hf.toLp f) - featureProjection PX eta (hg.toLp g)‖ =
      ‖∫ x, (f x-g x) • whitenedFeature PX eta x ∂PX‖ := by
  have hLp : (hf.sub hg).toLp (f-g) = hf.toLp f - hg.toLp g := by
    exact MemLp.toLp_sub hf hg
  rw [← blp_projection_sub PX eta heta hcov, ← hLp]
  exact (feature_product_projection PX eta heta hcov (f-g) (hf.sub hg)).symm

/-- If [the features are measurable](hyp:heta), then [rho times the hyperbolic
tangent of the whitened linear index in any direction beta is square-integrable
under the covariate probability law](goal). -/
lemma blp_tanh_signal_memLp {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] {k : ℕ}
    (eta : X → Euclid k) (heta : Measurable eta) (rho : ℝ) (beta : Euclid k) :
    MemLp (fun x => rho*Real.tanh (inner ℝ (whitenedFeature PX eta x) beta)) 2 PX := by
  have hm : Measurable (fun x => rho*Real.tanh (inner ℝ (whitenedFeature PX eta x) beta)) := by
    have ht := Toolkit.Foundations.Analysis.SpecialFunctions.lipschitzWith_tanh.continuous.measurable
    unfold whitenedFeature
    fun_prop
  apply MemLp.of_bound hm.aestronglyMeasurable |rho|
  exact ae_of_all _ (fun x => by
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (BLPTanhScalar.abs_tanh_le_one _) (abs_nonneg rho)).trans_eq
      (mul_one _))

/-- If [the features are measurable](hyp:heta), [their population covariance is
positive definite](hyp:hcov), and [the whitened features are isotropic](hyp:hiso),
then [the L2 distance between the projected CATE targets with control regression
one half and treated regressions one half plus rho times the tanh indices at beta
and beta′ equals the Euclidean distance between their rho-scaled tanh-weighted
whitened feature means](goal). -/
lemma blp_tanh_target_loss {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] {k : ℕ}
    (eta : X → Euclid k) (heta : Measurable eta)
    (hcov : assumption_lr_blp_feature_covariance PX eta)
    (hiso : assumption_eta_tails_isotropy PX eta)
    (rho : ℝ) (beta beta' : Euclid k) :
    ‖featureProjection PX eta (candidateTargetGeneral PX (fun a x =>
        if a then 1/2+rho*Real.tanh (inner ℝ (whitenedFeature PX eta x) beta) else 1/2)) -
      featureProjection PX eta (candidateTargetGeneral PX (fun a x =>
        if a then 1/2+rho*Real.tanh (inner ℝ (whitenedFeature PX eta x) beta') else 1/2))‖ =
    ‖rho • (∫ x, Real.tanh (inner ℝ (whitenedFeature PX eta x) beta) • whitenedFeature PX eta x ∂PX) -
      rho • (∫ x, Real.tanh (inner ℝ (whitenedFeature PX eta x) beta') • whitenedFeature PX eta x ∂PX)‖ := by
  let f := fun x => rho*Real.tanh (inner ℝ (whitenedFeature PX eta x) beta)
  let g := fun x => rho*Real.tanh (inner ℝ (whitenedFeature PX eta x) beta')
  have hf := blp_tanh_signal_memLp PX eta heta rho beta
  have hg := blp_tanh_signal_memLp PX eta heta rho beta'
  have ht (b : Euclid k) : candidateTargetGeneral PX (fun a x =>
      if a then 1/2+rho*Real.tanh (inner ℝ (whitenedFeature PX eta x) b) else 1/2) =
      (blp_tanh_signal_memLp PX eta heta rho b).toLp
        (fun x => rho*Real.tanh (inner ℝ (whitenedFeature PX eta x) b)) := by
    have heq : (fun x => (1/2+rho*Real.tanh (inner ℝ (whitenedFeature PX eta x) b)) - 1/2) =
        (fun x => rho*Real.tanh (inner ℝ (whitenedFeature PX eta x) b)) := by
      funext x
      ring
    simp [candidateTargetGeneral, heq, blp_tanh_signal_memLp PX eta heta rho b]
  rw [ht beta, ht beta', blp_projected_distance_eq_moment PX eta heta hcov _ _ hf hg]
  congr 1
  have hJ := (blp_whitened_tanh_integrable PX eta heta hiso beta).fun_smul rho
  have hJ' := (blp_whitened_tanh_integrable PX eta heta hiso beta').fun_smul rho
  calc
    _ = ∫ x, rho • (Real.tanh (inner ℝ (whitenedFeature PX eta x) beta) • whitenedFeature PX eta x) -
        rho • (Real.tanh (inner ℝ (whitenedFeature PX eta x) beta') • whitenedFeature PX eta x) ∂PX := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by simp only [smul_smul, sub_smul])
    _ = _ := by rw [integral_sub hJ hJ', integral_smul, integral_smul]

/-- [There is a positive radius depending only on K2 such that, for any measurable
features with positive definite population covariance, isotropic whitened features
and sub-Gaussian bound K2, any positive rho and any two coefficient vectors within
this radius give projected tanh CATE targets whose L2 distance is at least rho/2
times the Euclidean distance between the coefficients](goal). -/
lemma blp_tanh_projected_separation_uniform (K2 : ℝ) :
    ∃ b0 : ℝ, 0 < b0 ∧ ∀ (X : Type*) [MeasurableSpace X]
      (PX : Measure X) [IsProbabilityMeasure PX] (k : ℕ) (eta : X → Euclid k),
      Measurable eta → assumption_lr_blp_feature_covariance PX eta →
      assumption_eta_tails_isotropy PX eta → assumption_eta_tails_subgaussian PX eta K2 →
      ∀ rho : ℝ, 0 < rho → ∀ beta beta' : Euclid k, ‖beta‖ ≤ b0 → ‖beta'‖ ≤ b0 →
        (rho/2)*‖beta-beta'‖ ≤
          ‖featureProjection PX eta (candidateTargetGeneral PX (fun a x =>
            if a then 1/2+rho*Real.tanh (inner ℝ (whitenedFeature PX eta x) beta) else 1/2)) -
            featureProjection PX eta (candidateTargetGeneral PX (fun a x =>
            if a then 1/2+rho*Real.tanh (inner ℝ (whitenedFeature PX eta x) beta') else 1/2))‖ := by
  obtain ⟨b0, hb0, hsep⟩ := blp_tanh_moment_separation_uniform K2
  refine ⟨b0, hb0, ?_⟩
  intro X _ PX _ k eta heta hcov hiso htail rho hrho beta beta' hb hb'
  rw [blp_tanh_target_loss PX eta heta hcov hiso]
  exact hsep X PX k eta heta hiso htail rho hrho beta beta' hb hb'

end
end Papers.CateLrNov22.Prior
