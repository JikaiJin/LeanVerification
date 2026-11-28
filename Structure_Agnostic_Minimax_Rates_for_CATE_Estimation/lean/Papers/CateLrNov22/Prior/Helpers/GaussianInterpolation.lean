module
public import Papers.CateLrNov22.Prior.Helpers.GaussianFeatureTail
public import Papers.CateLrNov22.Prior.Helpers.WeightedPolynomial
public import Papers.CateLrNov22.Prior.Helpers.GaussianLogScale

/-! Gaussian interpolation: actual cube L2 norms and polynomial truncations. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory StatLean.NonparametricStatistics
open scoped ENNReal
noncomputable section
variable (d : ℕ) (sigma : ℝ) (hsigma : 0 < sigma)
include hsigma

/-- If σ is positive, then [every member f of the Gaussian RKHS
is square-integrable under the uniform measure on the d-dimensional unit cube](goal). -/
lemma gaussian_kernel_memLp (f : GaussianH d sigma) :
    MemLp (fun x => f x) 2 (cubeMeasure d) := by
  obtain ⟨hm, hf⟩ := kernel_measurable_memLp (GaussianH d sigma) 1
    (gaussian_setup d sigma hsigma) f 2
  exact ⟨hm.aestronglyMeasurable, hf⟩

/-- If σ is positive, then [the L² representation of a Gaussian
RKHS member f agrees with f almost everywhere on the unit cube](goal). -/
lemma gaussian_kernelL2_coe (f : GaussianH d sigma) :
    kernelL2 (cubeMeasure d) f =ᵐ[cubeMeasure d] (fun x => f x) := by
  simp only [kernelL2, dif_pos (gaussian_kernel_memLp d sigma hsigma f)]
  exact (gaussian_kernel_memLp d sigma hsigma f).coeFn_toLp

/-- If σ is positive, then [the norm of the L² representation of
a Gaussian RKHS member f equals its population L² norm on the unit cube](goal). -/
lemma gaussian_kernelL2_norm (f : GaussianH d sigma) :
    ‖kernelL2 (cubeMeasure d) f‖ = kernelNorm (cubeMeasure d) 2 f := by
  simp only [kernelL2, dif_pos (gaussian_kernel_memLp d sigma hsigma f),
    Lp.norm_toLp, kernelNorm, populationNorm]

/-- If σ is positive and [the Gaussian RKHS member f is
nonzero](hyp:hf), then [its L² norm on the unit cube is strictly positive](goal). -/
lemma gaussian_kernelL2_pos (f : GaussianH d sigma) (hf : f ≠ 0) :
    0 < ‖kernelL2 (cubeMeasure d) f‖ := by
  apply norm_pos_iff.mpr
  intro hz
  have hae : (fun x => f x) =ᵐ[cubeMeasure d] (0 : Cube d → ℝ) := by
    have h := gaussian_kernelL2_coe d sigma hsigma f
    rw [hz] at h
    exact h.symm.trans (Lp.coeFn_zero _ _ _)
  have hc : Continuous (fun x => f x) := by
    exact continuous_coe_of_continuous_scalarKernel (gaussian_setup d sigma hsigma).2.1 f
  have heq := Measure.eq_of_ae_eq hae hc continuous_const
  apply hf
  apply RKHS.ext
  intro x
  simpa using congrFun heq x

/-- If σ is positive, then [the weighted-polynomial L²
representation of the degree-m truncation polynomial of f equals the L²
representation of its Gaussian feature truncation at cutoff m](goal). -/
lemma gaussian_truncation_polyL2 (f : GaussianH d sigma) (m : ℕ) :
    LegendreBounds.WeightedPolynomial.weightedPolyL2 d sigma
        (truncationPolynomial d sigma f m) =
      kernelL2 (cubeMeasure d) (featureTruncation d sigma f m) := by
  apply Lp.ext
  have hp := (LegendreBounds.WeightedPolynomial.continuous_cube_memLp d _
    (LegendreBounds.WeightedPolynomial.continuous_weightedEval d sigma
      (truncationPolynomial d sigma f m)) 2).coeFn_toLp
  have he := gaussian_kernelL2_coe d sigma hsigma (featureTruncation d sigma f m)
  filter_upwards [hp, he] with x hx hy
  rw [hy]
  change _ = RKHS.coeCLM ℝ (featureTruncation d sigma f m) x
  rw [featureTruncation_polynomial]
  change LegendreBounds.WeightedPolynomial.weightedPolyL2 d sigma
    (truncationPolynomial d sigma f m) x = _ at hx ⊢
  rw [hx]
  unfold LegendreBounds.WeightedPolynomial.weightedEval
    LegendreBounds.WeightedPolynomial.evalCube
    LegendreBounds.WeightedPolynomial.weight gaussianWeight
  congr 2
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

/-- If σ is positive, then [at every point x of the
d-dimensional unit cube, the absolute value of the Gaussian feature truncation
of f at cutoff m is at most exp(d/(2σ²))(m + 1) to the power d times its
L² norm](goal). -/
lemma gaussian_truncation_poly_bound (f : GaussianH d sigma) (m : ℕ) (x : Cube d) :
    |featureTruncation d sigma f m x| ≤
      Real.exp ((d : ℝ) / (2 * sigma ^ 2)) * ((m : ℝ)+1)^d *
        ‖kernelL2 (cubeMeasure d) (featureTruncation d sigma f m)‖ := by
  have h := LegendreBounds.WeightedPolynomial.weighted_poly_pointwise d m sigma hsigma
    (truncationPolynomial d sigma f m) (truncationPolynomial_degree d sigma f m) x
  rw [gaussian_truncation_polyL2 d sigma hsigma] at h
  have hw : LegendreBounds.WeightedPolynomial.weight d sigma x = gaussianWeight d sigma x := by
    unfold LegendreBounds.WeightedPolynomial.weight gaussianWeight
    congr 1
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  change |RKHS.coeCLM ℝ (featureTruncation d sigma f m) x| ≤ _
  rw [featureTruncation_polynomial]
  simpa only [LegendreBounds.WeightedPolynomial.weightedEval,
    LegendreBounds.WeightedPolynomial.evalCube, hw, featureTruncation_polynomial] using h

/-- If σ is positive, [e is nonnegative](hyp:he), and [the
absolute difference between f and its Gaussian feature truncation at cutoff m
is at most e everywhere](hyp:hb), then [the truncation's L² norm is at most
the L² norm of f plus e](goal). -/
lemma gaussian_truncation_l2_bound (f : GaussianH d sigma) (m : ℕ)
    {e : ℝ} (he : 0 ≤ e) (hb : ∀ x, |f x - featureTruncation d sigma f m x| ≤ e) :
    ‖kernelL2 (cubeMeasure d) (featureTruncation d sigma f m)‖ ≤
      ‖kernelL2 (cubeMeasure d) f‖ + e := by
  have hlin := kernelL2_linear (GaussianH d sigma) 1 (gaussian_setup d sigma hsigma)
  have hsub : kernelL2 (cubeMeasure d) (f - featureTruncation d sigma f m) =
      kernelL2 (cubeMeasure d) f - kernelL2 (cubeMeasure d) (featureTruncation d sigma f m) :=
    hlin.map_sub _ _
  have hae : ∀ᵐ x ∂cubeMeasure d,
      ‖kernelL2 (cubeMeasure d) (f - featureTruncation d sigma f m) x‖ ≤ e := by
    filter_upwards [gaussian_kernelL2_coe d sigma hsigma (f - featureTruncation d sigma f m)] with x hx
    rw [hx]
    simpa only [RKHS.coe_sub, Pi.sub_apply, Real.norm_eq_abs] using hb x
  have h := Lp.norm_le_of_ae_bound he hae
  simp [measureUnivNNReal, measure_univ] at h
  rw [hsub] at h
  calc
    _ = ‖kernelL2 (cubeMeasure d) f - (kernelL2 (cubeMeasure d) f -
        kernelL2 (cubeMeasure d) (featureTruncation d sigma f m))‖ := by congr 1; abel
    _ ≤ _ := (norm_sub_le _ _).trans (by linarith)

open GaussianLogScale

/-- If σ is positive, then [there is a positive constant C such
that, for every nonzero Gaussian RKHS member f with RKHS norm at most R and
every point x of the d-dimensional unit cube, |f(x)| is at most C times its
L² norm times ℓ(R divided by that L² norm) to the power d](goal). -/
theorem gaussian_interpolation_pointwise :
    ∃ C > 0, ∀ (R : ℝ) (f : GaussianH d sigma), ‖f‖ ≤ R → f ≠ 0 →
      ∀ x : Cube d, |f x| ≤ C * ‖kernelL2 (cubeMeasure d) f‖ *
        (gauss_scale (R / ‖kernelL2 (cubeMeasure d) f‖))^d := by
  obtain ⟨T, hT, htail⟩ := gaussian_truncation_pointwise d sigma hsigma
  let c : ℝ := 1/8
  have hc : 0 < c := by norm_num [c]
  obtain ⟨A, hA, K, hK, habsorb⟩ := exists_truncation_scale d hc
  let B : ℝ := Real.exp ((d : ℝ) / (2 * sigma ^ 2))
  have hB : 0 < B := Real.exp_pos _
  let C : ℝ := B*(A+2)^d + (B+1)*T*K
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro R f hfR hf x
  let t : ℝ := ‖kernelL2 (cubeMeasure d) f‖
  have ht : 0 < t := gaussian_kernelL2_pos d sigma hsigma f hf
  have htN : t ≤ ‖f‖ := by
    simpa only [one_mul] using kernelL2_norm_le (GaussianH d sigma) 1 (gaussian_setup d sigma hsigma) f
  have htR : t ≤ R := htN.trans hfR
  have hR : 0 < R := ht.trans_le htR
  let z : ℝ := R/t
  have hz : 1 ≤ z := (one_le_div ht).2 htR
  have hz0 : 0 ≤ z := by linarith
  let m : ℕ := ⌈A * gauss_scale z⌉₊
  let p : ℝ := ((m : ℝ)+1)^d
  let L : ℝ := (gauss_scale z)^d
  let E : ℝ := Real.exp (-c * (m : ℝ) * Real.log (Real.exp 1 + (m : ℝ)))
  let ε : ℝ := T*R*E
  have hp : 1 ≤ p := one_le_pow₀ (by have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)
  have hL : 1 ≤ L := one_le_pow₀ (one_le_ell hz0)
  have hε : 0 ≤ ε := by dsimp [ε, E]; positivity
  have hbound : ∀ y : Cube d, |f y - featureTruncation d sigma f m y| ≤ ε :=
    htail R hR f hfR m
  have hpoly := gaussian_truncation_poly_bound d sigma hsigma f m x
  change |featureTruncation d sigma f m x| ≤ B*p*‖kernelL2 (cubeMeasure d) (featureTruncation d sigma f m)‖ at hpoly
  have htrunc : ‖kernelL2 (cubeMeasure d) (featureTruncation d sigma f m)‖ ≤ t+ε :=
    gaussian_truncation_l2_bound d sigma hsigma f m hε hbound
  have hpoint : |f x| ≤ B*p*(t+ε)+ε := by
    calc
      |f x| = |featureTruncation d sigma f m x + (f x - featureTruncation d sigma f m x)| := by congr 1; ring
      _ ≤ |featureTruncation d sigma f m x| + |f x - featureTruncation d sigma f m x| := abs_add_le _ _
      _ ≤ B*p*‖kernelL2 (cubeMeasure d) (featureTruncation d sigma f m)‖ + ε := add_le_add hpoly (hbound x)
      _ ≤ B*p*(t+ε)+ε := by gcongr
  have hpL : p ≤ (A+2)^d*L := ceil_scale_pow_le d hA hz0
  have habs : z*p*E ≤ K := habsorb z hz
  have hzR : t*z = R := by dsimp [z]; field_simp
  have hpε : p*ε ≤ T*K*t := by
    calc
      p*ε = T*t*(z*p*E) := by dsimp [ε]; rw [← hzR]; ring
      _ ≤ T*t*K := mul_le_mul_of_nonneg_left habs (by positivity)
      _ = T*K*t := by ring
  have hfirst : B*p*t ≤ (B*(A+2)^d*t)*L := by
    have h := mul_le_mul_of_nonneg_left hpL (show 0 ≤ B*t by positivity)
    nlinarith
  have hsecond : (B+1)*(p*ε) ≤ ((B+1)*T*K*t)*L := by
    have h1 := mul_le_mul_of_nonneg_left hpε (show 0 ≤ B+1 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hL (show 0 ≤ (B+1)*T*K*t by positivity)
    nlinarith
  change |f x| ≤ C*t*L
  calc
    |f x| ≤ B*p*(t+ε)+ε := hpoint
    _ ≤ B*p*t + (B+1)*(p*ε) := by nlinarith [mul_nonneg (sub_nonneg.mpr hp) hε]
    _ ≤ (B*(A+2)^d*t)*L + ((B+1)*T*K*t)*L := add_le_add hfirst hsecond
    _ = C*t*L := by dsimp [C]; ring


end
end Papers.CateLrNov22.Prior
