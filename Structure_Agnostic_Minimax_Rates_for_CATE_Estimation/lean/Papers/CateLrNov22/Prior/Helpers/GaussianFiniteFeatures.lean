module
public import Papers.CateLrNov22.Prior.Helpers.GaussianHilbertGram
public import Papers.CateLrNov22.Prior.Helpers.MercerLower

/-! Finite Gaussian feature synthesis in the actual native space, with its
coefficient norm bound and population Gram identity. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory Matrix StatLean.NonparametricStatistics
open scoped BigOperators
noncomputable section

/-- If [the retained Gaussian feature indices are distinct](hyp:he),
[there is a linear map from coefficients into the Gaussian native space whose
values equal the corresponding feature sums and whose squared native norms
are at most the sums of squared coefficients](goal). -/
lemma gaussian_finite_feature_realization (d : ℕ) (sigma : ℝ)
    {ι : Type*} [Fintype ι] (e : ι → (Fin d → ℕ)) (he : Function.Injective e) :
    ∃ A : (ι → ℝ) →ₗ[ℝ] GaussianH d sigma,
      (∀ v x, RKHS.coeCLM ℝ (A v) x = ∑ i, v i * gaussianFeature d sigma (e i) x) ∧
      (∀ v, ‖A v‖ ^ 2 ≤ ∑ i, (v i) ^ 2) := by
  classical
  have hreal (v : ι → ℝ) : ∃ f : GaussianH d sigma,
      (∀ x, RKHS.coeCLM ℝ f x = ∑ i, v i * gaussianFeature d sigma (e i) x) ∧
      ‖f‖ ^ 2 ≤ ∑ i, (v i) ^ 2 := by
    let g : (Fin d → ℕ) → ℝ := Function.extend e v 0
    let S : Finset (Fin d → ℕ) := Finset.univ.image e
    have hg0 (alpha : Fin d → ℕ) (ha : alpha ∉ S) : g alpha = 0 := by
      apply Function.extend_apply'
      simpa [S] using ha
    have hge (i : ι) : g (e i) = v i := he.extend_apply v 0 i
    have hg : MemLp g 2 (Measure.count : Measure (Fin d → ℕ)) := by
      apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
      apply integrable_count_iff.mpr
      apply summable_of_ne_finset_zero (s := S)
      intro alpha ha
      simp [hg0 alpha ha]
    have hnorm : ‖hg.toLp g‖ ^ 2 = ∑ i, (v i) ^ 2 := by
      calc
        _ = inner ℝ (hg.toLp g) (hg.toLp g) := (real_inner_self_eq_norm_sq _).symm
        _ = ∫ alpha, (g alpha) ^ 2 ∂Measure.count := by
          rw [L2.inner_def]
          apply integral_congr_ae
          filter_upwards [hg.coeFn_toLp] with alpha ha
          simp [ha, pow_two]
        _ = ∑' alpha, (g alpha) ^ 2 := by
          simpa [pow_two] using integral_countable (hg.integrable_mul hg)
        _ = ∑ alpha ∈ S, (g alpha) ^ 2 :=
          tsum_eq_sum (fun alpha ha => by simp [hg0 alpha ha])
        _ = ∑ i, (v i) ^ 2 := by
          rw [Finset.sum_image (fun i _ j _ hij => he hij)]
          simp only [hge]
    obtain ⟨f, hf⟩ := Set.mem_range.mp
      (range_integralOp_eq_range_coe
        (fun x alpha => gaussianFeature d sigma alpha x) (gaussianFeature_l2 d sigma) ▸
        Set.mem_range_self (hg.toLp g))
    have hpoint (x : Cube d) :
        RKHS.coeCLM ℝ f x = ∑ i, v i * gaussianFeature d sigma (e i) x := by
      calc
        _ = integralOp Measure.count (fun x alpha => gaussianFeature d sigma alpha x)
            (hg.toLp g) x := congrFun hf x
        _ = ∫ alpha, gaussianFeature d sigma alpha x * g alpha ∂Measure.count := by
          apply integral_congr_ae
          filter_upwards [hg.coeFn_toLp] with alpha ha
          rw [ha]
        _ = ∑' alpha, gaussianFeature d sigma alpha x * g alpha := by
          simpa using integral_countable ((gaussianFeature_l2 d sigma x).integrable_mul hg)
        _ = ∑ alpha ∈ S, gaussianFeature d sigma alpha x * g alpha :=
          tsum_eq_sum (fun alpha ha => by rw [hg0 alpha ha, mul_zero])
        _ = _ := by
          rw [Finset.sum_image (fun i _ j _ hij => he hij)]
          simp only [hge, mul_comm]
    refine ⟨f, hpoint, ?_⟩
    have hn : ‖f‖ ≤ ‖hg.toLp g‖ := by
      rw [rangeSpace_norm_eq_sInf (fun x alpha => gaussianFeature d sigma alpha x)
        (gaussianFeature_l2 d sigma) f]
      apply csInf_le
      · exact ⟨0, by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg _⟩
      · exact ⟨hg.toLp g, hf.symm, rfl⟩
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq hnorm
  choose f hf hn using hreal
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_ }, hf, hn⟩
  · intro v w
    apply RKHS.coeCLM_injective (𝕜 := ℝ)
    ext x
    simp only [map_add, Pi.add_apply, hf, add_mul, Finset.sum_add_distrib]
  · intro c v
    apply RKHS.coeCLM_injective (𝕜 := ℝ)
    ext x
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, hf, Finset.mul_sum,
      mul_assoc, RingHom.id_apply]

/-- For [a positive Gaussian bandwidth](hyp:hsigma), [the squared population
L2 norm of a native-space function equals the integral of its squared values
over the cube](goal). -/
lemma gaussian_population_norm_sq (d : ℕ) (sigma : ℝ) (hsigma : 0 < sigma)
    (f : GaussianH d sigma) :
    ‖kernelL2 (cubeMeasure d) f‖ ^ 2 =
      ∫ x : Cube d, (RKHS.coeCLM ℝ f x) ^ 2 ∂cubeMeasure d := by
  obtain ⟨hmeas, hfinite⟩ :=
    kernel_measurable_memLp (GaussianH d sigma) 1 (gaussian_setup d sigma hsigma) f 2
  have hm : MemLp (fun x => f x) 2 (cubeMeasure d) :=
    ⟨hmeas.aestronglyMeasurable, hfinite⟩
  rw [kernelL2, dif_pos hm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with x hx
  simp [hx, pow_two]

/-- For [a positive Gaussian bandwidth](hyp:hsigma), [the first m+1 scalar
Gaussian features admit a linear native-space realization with squared native
norm bounded by the sum of squared coefficients and squared population L2 norm
equal to the quadratic form of their population Gram matrix](goal). -/
lemma gaussian_scalar_feature_realization (sigma : ℝ) (hsigma : 0 < sigma) (m : ℕ) :
    ∃ A : (Fin (m + 1) → ℝ) →ₗ[ℝ] GaussianH 1 sigma,
      (∀ v x, RKHS.coeCLM ℝ (A v) x =
        ∑ i, v i * gaussianScalarFeature sigma i (x 0)) ∧
      (∀ v, ‖A v‖ ^ 2 ≤ ∑ i, (v i) ^ 2) ∧
      (∀ v, ‖kernelL2 (cubeMeasure 1) (A v)‖ ^ 2 =
        v ⬝ᵥ (gaussianScalarGram sigma m *ᵥ v)) := by
  have he : Function.Injective (fun i : Fin (m + 1) => (fun _ : Fin 1 => (i : ℕ))) := by
    intro i j hij
    exact Fin.ext (congrFun hij 0)
  obtain ⟨A, hA, hnorm⟩ := gaussian_finite_feature_realization 1 sigma _ he
  have hpoint (v : Fin (m + 1) → ℝ) (x : Cube 1) :
      RKHS.coeCLM ℝ (A v) x = ∑ i, v i * gaussianScalarFeature sigma i (x 0) := by
    simpa only [gaussianFeature_one_coordinate] using hA v x
  refine ⟨A, hpoint, hnorm, fun v => ?_⟩
  rw [gaussian_population_norm_sq 1 sigma hsigma, gaussianScalarGram_quad]
  simp_rw [hpoint]
  exact cube_one_integral (fun x => (∑ i, v i * gaussianScalarFeature sigma i x) ^ 2)

/-- If [the Gaussian bandwidth is positive](hyp:hsigma), [b is positive](hyp:hb),
and [the Gram quadratic form of the first m+1 scalar Gaussian features is at
least b times the sum of squared coefficients for every coefficient vector](hyp:hgram),
then [the eigenvalue at index m in the given ordered Mercer spectrum is at
least b](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma gaussian_scalar_mercer_gram_lower (sigma : ℝ) (hsigma : 0 < sigma)
    (eigen : {data : (ℕ → ℝ) × (ℕ → GaussianH 1 sigma) //
      orderedMercer (cubeMeasure 1) data}) (m : ℕ) (b : ℝ) (hb : 0 < b)
    (hgram : ∀ v : Fin (m + 1) → ℝ,
      b * (∑ i, (v i) ^ 2) ≤ v ⬝ᵥ (gaussianScalarGram sigma m *ᵥ v)) :
    b ≤ eigen.1.1 m := by
  obtain ⟨A, hpoint, hnorm, henergy⟩ := gaussian_scalar_feature_realization sigma hsigma m
  apply mercer_finite_feature_lower 1 (gaussian_setup 1 sigma hsigma) eigen m A b hb hnorm
  intro v
  rw [henergy]
  exact hgram v

/-- For [a positive Gaussian bandwidth](hyp:hsigma), [every eigenvalue in the
given ordered scalar Gaussian Mercer spectrum is strictly positive](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma gaussian_scalar_mercer_positive (sigma : ℝ) (hsigma : 0 < sigma)
    (eigen : {data : (ℕ → ℝ) × (ℕ → GaussianH 1 sigma) //
      orderedMercer (cubeMeasure 1) data}) (m : ℕ) : 0 < eigen.1.1 m := by
  classical
  obtain ⟨A, hpoint, hnorm, hgram⟩ := gaussian_scalar_feature_realization sigma hsigma m
  have hpos (v : Fin (m + 1) → ℝ) (hv : v ≠ 0) :
      0 < ‖kernelL2 (cubeMeasure 1) (A v)‖ ^ 2 := by
    rw [hgram]
    exact (gaussianScalarGram_posDef sigma hsigma m).dotProduct_mulVec_pos hv
  have hzero : kernelL2 (cubeMeasure 1) (0 : GaussianH 1 sigma) = 0 := by
    simp [kernelL2, RKHS.coe_zero]
  have hinj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro v hv
    by_contra hv0
    have hp := hpos v hv0
    rw [hv, hzero] at hp
    simp at hp
  let V := LinearMap.range A
  have hdim : Module.finrank ℝ V = m + 1 := by
    rw [LinearMap.finrank_range_of_inj hinj]
    simp
  obtain ⟨f, ⟨v, rfl⟩, hf0, htail⟩ := mercer_subspace_tail_vector 1
    (gaussian_setup 1 sigma hsigma) eigen m V (by omega)
  have hv : v ≠ 0 := by
    intro hv
    exact hf0 (hv ▸ A.map_zero)
  have hp := hpos v hv
  have hu := mercer_tail_norm_comparison eigen m (A v) htail
  have hn : 0 < ‖A v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf0)
  exact (mul_pos_iff_of_pos_right hn).mp (hp.trans_le hu)

end
end Papers.CateLrNov22.Prior
