module
public import Papers.CateLrNov22.Prior.Helpers.GaussianFeatureTail
public import Papers.CateLrNov22.Prior.Helpers.MercerFiniteRank

/-! Upper spectral comparison using rectangular Gaussian feature observations.
The observation dimension and the approximation error are proved for the actual
feature coefficients of the full Gaussian RKHS.
-/

@[expose] public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory Module StatLean.NonparametricStatistics
open scoped BigOperators ENNReal
noncomputable section

/-- For [dimension d](hyp:d), [Gaussian bandwidth sigma](hyp:sigma), and
[feature multi-index alpha](hyp:alpha), [the coefficient evaluation map](goal)
is the linear map taking a Gaussian RKHS function to its coefficient at alpha. -/
def gaussianCoefficientLinear (d : ℕ) (sigma : ℝ) (alpha : Fin d → ℕ) :
    GaussianH d sigma →ₗ[ℝ] ℝ where
  toFun f := gauss_feature_expansion d sigma f alpha
  map_add' f g := by
    exact (Measure.ae_count_iff.mp (Lp.coeFn_add f.1 g.1)) alpha
  map_smul' a f := by
    exact (Measure.ae_count_iff.mp (Lp.coeFn_smul a f.1)) alpha

/-- For [dimension d](hyp:d), [Gaussian bandwidth sigma](hyp:sigma), and
[coordinate cutoff m](hyp:m), [the rectangular feature observation](goal)
is the linear map collecting all feature coefficients whose multi-index
coordinates are at most m. -/
def gaussianRectangularObservation (d : ℕ) (sigma : ℝ) (m : ℕ) :
    GaussianH d sigma →ₗ[ℝ] ({alpha // alpha ∈ rectangularIndices d m} → ℝ) :=
  LinearMap.pi (fun alpha => gaussianCoefficientLinear d sigma alpha.1)

/-- [The real vector space of rectangular feature observations in dimension d
with coordinate cutoff m has dimension (m+1)^d](goal). -/
lemma gaussianRectangularObservation_finrank (d m : ℕ) :
    finrank ℝ ({alpha // alpha ∈ rectangularIndices d m} → ℝ) = (m+1)^d := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  simp [rectangularIndices, Fintype.card_piFinset]

/-- If [all rectangular feature observations of a Gaussian RKHS function
vanish](hyp:hf), [its feature truncation is zero at every point](goal). -/
lemma gaussian_truncation_zero_of_observation_zero (d : ℕ) (sigma : ℝ) (m : ℕ)
    (f : GaussianH d sigma) (hf : gaussianRectangularObservation d sigma m f = 0)
    (x : Cube d) : featureTruncation d sigma f m x = 0 := by
  rw [show featureTruncation d sigma f m x = featureTruncationFunction d sigma f m x from
    Classical.choose_spec (featureTruncation_mem d sigma f m) x]
  apply Finset.sum_eq_zero
  intro alpha ha
  have h := congrFun hf ⟨alpha, ha⟩
  change gauss_feature_expansion d sigma f alpha = 0 at h
  rw [h, zero_mul]

/-- If [the Gaussian bandwidth is positive](hyp:hsigma), [there is a positive
constant C such that every Gaussian RKHS function with zero rectangular
observations at cutoff m has population L2 norm at most C times
exp of minus m log(e+m)/8 times its RKHS norm, uniformly over m](goal). -/
lemma gaussian_observation_kernel_error (d : ℕ) (sigma : ℝ) (hsigma : 0 < sigma) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∀ f : GaussianH d sigma,
      gaussianRectangularObservation d sigma m f = 0 →
      ‖kernelL2 (cubeMeasure d) f‖ ≤
        (C*Real.exp (-(1/8 : ℝ)*m*Real.log (Real.exp 1+m))) * ‖f‖ := by
  obtain ⟨C, hC, herr⟩ := gaussian_truncation_pointwise d sigma hsigma
  refine ⟨C, hC, fun m f hf => ?_⟩
  by_cases hz : f = 0
  · subst f
    simp [kernelL2, RKHS.coe_zero]
  have hn : 0 < ‖f‖ := norm_pos_iff.mpr hz
  have hbound (x : Cube d) : ‖f x‖ ≤
      (C*Real.exp (-(1/8 : ℝ)*m*Real.log (Real.exp 1+m))) * ‖f‖ := by
    have h := herr ‖f‖ hn f le_rfl m x
    change |f x - featureTruncation d sigma f m x| ≤ _ at h
    rw [gaussian_truncation_zero_of_observation_zero d sigma m f hf x] at h
    simpa only [sub_zero, Real.norm_eq_abs, mul_assoc, mul_left_comm, mul_comm] using h
  have hreg := kernel_measurable_memLp (GaussianH d sigma) 1 (gaussian_setup d sigma hsigma) f 2
  have hm : MemLp (fun x => f x) 2 (cubeMeasure d) :=
    ⟨hreg.1.aestronglyMeasurable, hreg.2⟩
  have hb := Lp.norm_le_of_ae_bound (by positivity :
      0 ≤ (C*Real.exp (-(1/8 : ℝ)*m*Real.log (Real.exp 1+m))) * ‖f‖)
    (show ∀ᵐ x ∂cubeMeasure d, ‖hm.toLp (fun x => f x) x‖ ≤
        (C*Real.exp (-(1/8 : ℝ)*m*Real.log (Real.exp 1+m))) * ‖f‖ from by
      filter_upwards [hm.coeFn_toLp] with x hx
      rw [hx]
      exact hbound x)
  simpa [kernelL2, dif_pos hm, measureUnivNNReal, measure_univ] using hb

/-- If [the Gaussian bandwidth is positive](hyp:hsigma), [there is a positive
constant C such that, for every ordered Gaussian Mercer system and all cutoffs
m and zero-based indices n with (m+1)^d at most n, the n-th eigenvalue is at
most C times exp of minus m log(e+m)/4](goal). -/
lemma gaussian_mercer_rectangular_upper (d : ℕ) (sigma : ℝ) (hsigma : 0 < sigma) :
    ∃ C : ℝ, 0 < C ∧
      ∀ eigen : {data : (ℕ → ℝ) × (ℕ → GaussianH d sigma) //
        orderedMercer (cubeMeasure d) data}, ∀ m n : ℕ, (m+1)^d ≤ n →
        eigen.1.1 n ≤ C * Real.exp (-(1/4 : ℝ)*m*Real.log (Real.exp 1+m)) := by
  obtain ⟨C, hC, herr⟩ := gaussian_observation_kernel_error d sigma hsigma
  refine ⟨C^2, sq_pos_of_pos hC, fun eigen m n hmn => ?_⟩
  have h := mercer_finite_rank_upper 1 (gaussian_setup d sigma hsigma) eigen n
    (gaussianRectangularObservation d sigma m)
    (by rw [gaussianRectangularObservation_finrank]; exact hmn)
    (C*Real.exp (-(1/8 : ℝ)*m*Real.log (Real.exp 1+m))) (herr m)
  convert h using 1
  rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
  congr 2
  ring

end
end Papers.CateLrNov22.Prior
