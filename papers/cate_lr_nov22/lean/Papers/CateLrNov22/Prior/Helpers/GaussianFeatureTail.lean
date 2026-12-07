module
public import Papers.CateLrNov22.Prior.Helpers.GaussianFeatures
public import Papers.CateLrNov22.Prior.Helpers.GaussianScalarTail

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

@[expose] public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory StatLean.NonparametricStatistics
open GaussianScalarTail
open scoped ENNReal BigOperators Topology
noncomputable section
/-- For [a bandwidth σ](hyp:sigma), [a scalar coordinate t](hyp:t), and
[a nonnegative integer index n](hyp:n), [the squared scalar Gaussian feature](goal)
is exp(−t²/σ²) times (t²/σ²) to the power n divided by n factorial. -/
def gaussianScalarSquare (sigma t : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-t^2/sigma^2) * ((t^2/sigma^2)^n / (n.factorial : ℝ))

/-- For any bandwidth, scalar coordinate and nonnegative integer index,
[the squared scalar Gaussian feature is nonnegative](goal). -/
lemma gaussianScalarSquare_nonneg (sigma t : ℝ) (n : ℕ) :
    0 ≤ gaussianScalarSquare sigma t n := by
  unfold gaussianScalarSquare
  positivity

/-- For any bandwidth and scalar coordinate, [the squared scalar Gaussian features
sum to one over all nonnegative integer indices](goal). -/
lemma gaussianScalarSquare_hasSum (sigma t : ℝ) :
    HasSum (gaussianScalarSquare sigma t) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (t^2/sigma^2)).mul_left
    (Real.exp (-t^2/sigma^2))
  have he : Real.exp (-t^2/sigma^2) * Real.exp (t^2/sigma^2) = 1 := by
    rw [← Real.exp_add]
    convert Real.exp_zero using 2; ring
  unfold gaussianScalarSquare
  simpa only [← Real.exp_eq_exp_ℝ, he] using h

/-- For [a bandwidth σ](hyp:sigma), [a scalar coordinate t](hyp:t), and
[a truncation order m](hyp:m), [the retained scalar Gaussian feature energy](goal)
is the sum of squared scalar features with indices from zero through m. -/
def gaussianScalarRetained (sigma t : ℝ) (m : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (m+1), gaussianScalarSquare sigma t n

/-- For any bandwidth, scalar coordinate and truncation order,
[the retained scalar Gaussian feature energy lies between zero and one](goal). -/
lemma gaussianScalarRetained_bounds (sigma t : ℝ) (m : ℕ) :
    0 ≤ gaussianScalarRetained sigma t m ∧ gaussianScalarRetained sigma t m ≤ 1 := by
  refine ⟨Finset.sum_nonneg (fun n _ => gaussianScalarSquare_nonneg sigma t n), ?_⟩
  have h := (gaussianScalarSquare_hasSum sigma t).summable.sum_le_tsum
    (Finset.range (m+1)) (fun n _ => gaussianScalarSquare_nonneg sigma t n)
  simpa only [(gaussianScalarSquare_hasSum sigma t).tsum_eq, gaussianScalarRetained] using h

/-- If [the scalar coordinate t is nonnegative](hyp:ht0) and [at most one](hyp:ht1),
then [one minus the retained scalar Gaussian feature energy through order m is
at most the exponential-series tail beyond m evaluated at 1/σ²](goal). -/
lemma gaussianScalarRetained_tail (sigma t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (m : ℕ) :
    1 - gaussianScalarRetained sigma t m ≤ scalarTail ((sigma^2)⁻¹) m := by
  let z : ℝ := t^2/sigma^2
  let w : ℝ := Real.exp (-t^2/sigma^2)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hza : z ≤ (sigma^2)⁻¹ := by
    calc
      z ≤ 1/sigma^2 := div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg sigma)
      _ = _ := one_div _
  have hw : w ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) (sq_nonneg sigma))
  have he : w * Real.exp z = 1 := by
    dsimp [w, z]
    rw [← Real.exp_add]
    convert Real.exp_zero using 2; ring
  have hret : gaussianScalarRetained sigma t m = w *
      ∑ n ∈ Finset.range (m+1), z^n/(n.factorial : ℝ) := by
    simp only [gaussianScalarRetained, gaussianScalarSquare, w, z, Finset.mul_sum]
  have hid : 1-gaussianScalarRetained sigma t m = w*scalarTail z m := by
    rw [scalarTail_eq_exp_sub, hret, ← he]
    ring
  rw [hid]
  calc
    _ ≤ scalarTail z m := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (scalarTail_nonneg z hz m)
    _ ≤ scalarTail ((sigma^2)⁻¹) m := scalarTail_mono hz hza m

/-- If [each of d real factors lies between zero and one](hyp:hr), then
[one minus their product is at most the sum of one minus each factor](goal). -/
lemma gaussian_one_sub_prod_le (d : ℕ) (r : Fin d → ℝ)
    (hr : ∀ j, 0 ≤ r j ∧ r j ≤ 1) :
    1 - ∏ j, r j ≤ ∑ j, (1-r j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := ih (fun j => r j.succ) (fun j => hr j.succ)
    have hp : (∏ j : Fin d, r j.succ) ≤ 1 :=
      Finset.prod_le_one (fun j _ => (hr j.succ).1) (fun j _ => (hr j.succ).2)
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr (hr 0).2) (sub_nonneg.mpr hp)]

/-- For any dimension, bandwidth, multi-index and point in the unit cube,
[the squared multivariate Gaussian feature equals the product of the squared
scalar Gaussian features for the corresponding coordinates and indices](goal). -/
lemma gaussianFeature_square_tensor (d : ℕ) (sigma : ℝ) (alpha : Fin d → ℕ) (x : Cube d) :
    gaussianFeature d sigma alpha x ^ 2 =
      ∏ j, gaussianScalarSquare sigma (x j : ℝ) (alpha j) := by
  have hw : gaussianWeight d sigma x ^ 2 =
      ∏ j, Real.exp (-(x j : ℝ)^2/sigma^2) := by
    unfold gaussianWeight
    rw [pow_two, ← Real.exp_add, ← Real.exp_sum]
    congr 1
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [cubeEuclid, Finset.sum_div, ← Finset.sum_neg_distrib]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [gaussianFeature_square, hw, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  unfold gaussianScalarSquare
  rw [div_pow]

/-- For any dimension, bandwidth, truncation order m and point in the unit cube,
[the sum of squared Gaussian features whose coordinate indices are all at most m
equals the product of the retained scalar feature energies through order m](goal). -/
lemma gaussianFeature_retained_square (d : ℕ) (sigma : ℝ) (m : ℕ) (x : Cube d) :
    (∑ alpha ∈ rectangularIndices d m, gaussianFeature d sigma alpha x ^ 2) =
      ∏ j, gaussianScalarRetained sigma (x j : ℝ) m := by
  simp_rw [gaussianFeature_square_tensor]
  exact (Finset.prod_univ_sum (fun _ : Fin d => Finset.range (m+1))
    (fun j n => gaussianScalarSquare sigma (x j : ℝ) n)).symm

/-- At any point in the d-dimensional unit cube and for any bandwidth σ and order m,
[one minus the sum of squared Gaussian features with all coordinate indices at
most m is at most d times the exponential-series tail beyond m at 1/σ²](goal). -/
lemma gaussianFeature_square_tail_bound (d : ℕ) (sigma : ℝ) (m : ℕ) (x : Cube d) :
    1 - (∑ alpha ∈ rectangularIndices d m, gaussianFeature d sigma alpha x ^ 2) ≤
      (d : ℝ) * scalarTail ((sigma^2)⁻¹) m := by
  rw [gaussianFeature_retained_square]
  calc
    _ ≤ ∑ j, (1-gaussianScalarRetained sigma (x j : ℝ) m) :=
      gaussian_one_sub_prod_le d _ (fun j => gaussianScalarRetained_bounds sigma _ m)
    _ ≤ ∑ _j : Fin d, scalarTail ((sigma^2)⁻¹) m := by
      apply Finset.sum_le_sum
      intro j _
      exact gaussianScalarRetained_tail sigma _ (x j).property.1 (x j).property.2 m
    _ = _ := by simp

/-- For [a positive bandwidth σ](hyp:hsigma), any function f in the Gaussian RKHS,
truncation order m and point in the unit cube, [the squared pointwise error of
rectangular feature truncation is at most the squared RKHS norm of f times one
minus the sum of squared retained features](goal). -/
lemma gaussian_truncation_error_sq (d : ℕ) (sigma : ℝ) (hsigma : 0 < sigma)
    (f : GaussianH d sigma) (m : ℕ) (x : Cube d) :
    (RKHS.coeCLM ℝ f x - RKHS.coeCLM ℝ (featureTruncation d sigma f m) x)^2 ≤
      ‖f‖^2 * (1-∑ alpha ∈ rectangularIndices d m, gaussianFeature d sigma alpha x ^ 2) := by
  classical
  let a := gauss_feature_expansion d sigma f
  let b := fun alpha => gaussianFeature d sigma alpha x
  let s := rectangularIndices d m
  have ha : Summable (fun alpha => a alpha ^ 2) := by
    have hi := (Lp.memLp f.1).integrable_mul (Lp.memLp f.1)
    have hs := (integrable_count_iff.mp hi).of_norm
    change Summable (fun alpha => f.1 alpha * f.1 alpha) at hs
    simpa only [a, gauss_feature_expansion, pow_two] using hs
  have hbn : HasSum (fun alpha => b alpha ^ 2) 1 := by
    simpa only [b, pow_two, gaussian_kernel, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
      neg_zero, zero_div, Real.exp_zero] using gaussianFeature_hasSum_kernel d sigma hsigma x x
  have hab : Summable (fun alpha => a alpha * b alpha) :=
    (gaussian_coefficients_hasSum d sigma f x).summable
  have hid : RKHS.coeCLM ℝ f x - RKHS.coeCLM ℝ (featureTruncation d sigma f m) x =
      ∑' alpha : {alpha // alpha ∉ s}, a alpha * b alpha := by
    have h := hab.sum_add_tsum_subtype_compl s
    rw [(gaussian_coefficients_hasSum d sigma f x).tsum_eq] at h
    have hfm := Classical.choose_spec (featureTruncation_mem d sigma f m) x
    change RKHS.coeCLM ℝ (featureTruncation d sigma f m) x =
      ∑ alpha ∈ s, a alpha * b alpha at hfm
    rw [hfm]
    linarith
  have htail : (∑' alpha : {alpha // alpha ∉ s}, b alpha ^ 2) =
      1-∑ alpha ∈ s, b alpha ^ 2 := by
    have h := hbn.summable.sum_add_tsum_subtype_compl s
    rw [hbn.tsum_eq] at h
    linarith
  have hc : ∀ t : Finset {alpha // alpha ∉ s},
      (∑ alpha ∈ t, a alpha * b alpha)^2 ≤ ‖f‖^2 * ∑ alpha ∈ t, b alpha ^ 2 := by
    intro t
    have hc1 := (ha.subtype (fun alpha => alpha ∉ s)).sum_le_tsum t
      (fun _ _ => sq_nonneg _)
    have hc2 := Summable.tsum_subtype_le (fun alpha => a alpha^2) {alpha | alpha ∉ s}
      (fun _ => sq_nonneg _) ha
    have hc3 : (∑ alpha ∈ t, a alpha^2) ≤ ‖f‖^2 := by
      simpa only [a, gaussian_coefficients_norm_sq] using hc1.trans hc2
    exact (Finset.sum_mul_sq_le_sq_mul_sq t (fun alpha => a alpha) (fun alpha => b alpha)).trans
      (mul_le_mul_of_nonneg_right hc3 (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have hlimit := le_of_tendsto_of_tendsto'
    ((hab.subtype (fun alpha => alpha ∉ s)).hasSum.pow 2)
    (tendsto_const_nhds.mul (hbn.summable.subtype (fun alpha => alpha ∉ s)).hasSum) hc
  rw [hid]
  simpa only [Function.comp_def, htail, s, b] using hlimit

/-- For [a positive bandwidth σ](hyp:hsigma), [there is a positive constant C such
that, for every positive radius R, every Gaussian RKHS function of norm at most R,
every truncation order m and every point in the unit cube, the absolute truncation
error is at most CR exp(−m log(e+m)/8)](goal). -/
lemma gaussian_truncation_pointwise (d : ℕ) (sigma : ℝ) (hsigma : 0 < sigma) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ), 0 < R → ∀ (f : GaussianH d sigma), ‖f‖ ≤ R →
      ∀ (m : ℕ) (x : Cube d),
        |RKHS.coeCLM ℝ f x - RKHS.coeCLM ℝ (featureTruncation d sigma f m) x| ≤
          C*R*Real.exp (-(1/8 : ℝ)*m*Real.log (Real.exp 1+m)) := by
  obtain ⟨K, hK, htail⟩ := scalarTail_le_fixed_decay ((sigma^2)⁻¹) (by positivity)
  let C := Real.sqrt ((d : ℝ)*K)+1
  have hC : 0 < C := by dsimp [C]; positivity
  have hCK : (d : ℝ)*K ≤ C^2 := by
    dsimp [C]
    nlinarith [Real.sq_sqrt (show 0 ≤ (d : ℝ)*K by positivity),
      Real.sqrt_nonneg ((d : ℝ)*K)]
  refine ⟨C, hC, fun R hR f hf m x => ?_⟩
  have he : Real.exp (-(1/8 : ℝ)*m*Real.log (Real.exp 1+m))^2 =
      Real.exp (-growth m/4) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    unfold growth
    ring
  have hsq := gaussian_truncation_error_sq d sigma hsigma f m x
  have hsquare :
      (RKHS.coeCLM ℝ f x - RKHS.coeCLM ℝ (featureTruncation d sigma f m) x)^2 ≤
        (C*R*Real.exp (-(1/8 : ℝ)*m*Real.log (Real.exp 1+m)))^2 := by
    calc
      _ ≤ ‖f‖^2 * ((d : ℝ)*scalarTail ((sigma^2)⁻¹) m) :=
        hsq.trans (mul_le_mul_of_nonneg_left (gaussianFeature_square_tail_bound d sigma m x)
          (sq_nonneg ‖f‖))
      _ ≤ R^2 * ((d : ℝ)*(K*Real.exp (-growth m/4))) := by
        apply mul_le_mul
        · exact pow_le_pow_left₀ (norm_nonneg _) hf 2
        · exact mul_le_mul_of_nonneg_left (htail m) (Nat.cast_nonneg d)
        · exact mul_nonneg (Nat.cast_nonneg d) (scalarTail_nonneg _ (by positivity) m)
        · positivity
      _ ≤ R^2 * (C^2*Real.exp (-growth m/4)) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg R)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hCK (Real.exp_pos _).le
      _ = _ := by rw [mul_pow, mul_pow, he]; ring
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by simpa only [sq_abs] using hsquare)

variable (d : ℕ) (hd : 1 ≤ d) (sigma : ℝ) (hsigma : 0 < sigma)
include hd hsigma

/-- Suppose the dimension is at least one, the bandwidth is positive,
and [feature truncations converge to every Gaussian RKHS function in RKHS norm](hyp:hconv).
Then [there are positive constants C and c such that, for every positive radius R
and every Gaussian RKHS function satisfying both norm bounds by R, every truncation
of order m equals the Gaussian weight times its truncation polynomial, that polynomial
has degree at most m in each coordinate, and the population essential supremum of
the truncation error is at most CR exp(−cm log(e+m))](goal). -/
lemma gauss_feature_tail (hconv : assumption_pin_22 d sigma) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ R : ℝ, 0 < R → ∀ f : GaussianH d sigma,
      assumption_gauss_feature_tail_norm d sigma f R → assumption_pin_18 d sigma f R →
      ∀ m : ℕ, (∀ x, RKHS.coeCLM ℝ (featureTruncation d sigma f m) x =
        gaussianWeight d sigma x * MvPolynomial.eval (fun j => (x j : ℝ)) (truncationPolynomial d sigma f m)) ∧
      assumption_weighted_poly_degree d (truncationPolynomial d sigma f m) m ∧
      normBound (cubeMeasure d) ⊤ (fun x => RKHS.coeCLM ℝ f x -
        RKHS.coeCLM ℝ (featureTruncation d sigma f m) x)
        (C*R*Real.exp (-c*m*Real.log (Real.exp 1+m))) := by
  obtain ⟨C, hC, hpoint⟩ := gaussian_truncation_pointwise d sigma hsigma
  refine ⟨C, 1/8, hC, by norm_num, fun R hR f hf _ m => ?_⟩
  refine ⟨featureTruncation_polynomial d sigma f m, truncationPolynomial_degree d sigma f m, ?_⟩
  unfold normBound
  rw [eLpNorm_exponent_top]
  exact eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall (fun x => by
    simpa only [Real.norm_eq_abs] using hpoint R hR f hf m x))

end
end Papers.CateLrNov22.Prior
