module
public import Papers.CateLrNov22.Prior.Helpers.Kernel
public import Papers.CateLrNov22.Prior.Helpers.Rates
public import StatLean.NonparametricStatistics.RKHS.RangeSpace
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

@[expose] public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory StatLean.NonparametricStatistics
open scoped ENNReal BigOperators Topology ComplexConjugate
noncomputable section
attribute [local instance] Classical.propDecidable
variable (d : ℕ) (sigma : ℝ)
/-- For [dimension d](hyp:d), [bandwidth sigma](hyp:sigma), and [cube points x](hyp:x)
and [y](hyp:y), the [Gaussian kernel](goal) is the exponential of minus their squared
Euclidean distance divided by twice the squared bandwidth. -/
def gaussian_kernel (x y : Cube d) : ℝ := Real.exp (-‖cubeEuclid d x-cubeEuclid d y‖^2/(2*sigma^2))
/-- For [dimension d](hyp:d), [bandwidth sigma](hyp:sigma), and [a cube point x](hyp:x),
the [Gaussian spatial weight](goal) is the exponential of minus the squared Euclidean
norm of x divided by twice the squared bandwidth. -/
def gaussianWeight (x : Cube d) : ℝ := Real.exp (-‖cubeEuclid d x‖^2/(2*sigma^2))
/-- For [dimension d](hyp:d), [bandwidth sigma](hyp:sigma), [a natural multi-index alpha](hyp:alpha),
and [a cube point x](hyp:x), the [Gaussian feature](goal) is the Gaussian spatial weight
times the monomial with exponents alpha, divided by the bandwidth to the total degree
and the square root of the product of the coordinate factorials. -/
def gaussianFeature (alpha : Fin d → ℕ) (x : Cube d) : ℝ :=
  gaussianWeight d sigma x * (∏ j, (x j : ℝ)^(alpha j)) /
    (sigma^(∑ j, alpha j) * Real.sqrt (∏ j, ((alpha j).factorial : ℝ)))
/-- If [each coordinate sequence is summable](hyp:ha) and [all its terms are nonnegative](hyp:hn),
then [the products of coordinate terms are summable over all natural multi-indices](goal). -/
lemma gaussian_summable_coordinate_product (d : ℕ) (a : Fin d → ℕ → ℝ)
    (ha : ∀ j, Summable (a j)) (hn : ∀ j k, 0 ≤ a j k) :
    Summable (fun alpha : Fin d → ℕ => ∏ j, a j (alpha j)) := by
  induction d with
  | zero => exact .of_finite
  | succ d ih =>
    have ht := ih (fun j => a j.succ) (fun j => ha j.succ) (fun j => hn j.succ)
    have hp := (ha 0).mul_of_nonneg ht (hn 0)
      (fun alpha => Finset.prod_nonneg (fun j _ => hn j.succ (alpha j)))
    apply (Fin.insertNthEquiv (fun _ : Fin (d+1) => ℕ) 0).summable_iff.mp
    simpa [Function.comp_def, Fin.prod_univ_succ, Fin.insertNthEquiv] using hp

/-- [The square of a Gaussian feature equals the squared Gaussian spatial weight times
the product, over coordinates, of the squared bandwidth-scaled coordinate raised to
its multi-index exponent and divided by that exponent's factorial](goal). -/
lemma gaussianFeature_square (d : ℕ) (sigma : ℝ) (alpha : Fin d → ℕ) (x : Cube d) :
    gaussianFeature d sigma alpha x ^ 2 = gaussianWeight d sigma x ^ 2 *
      ∏ j, (((x j : ℝ) / sigma) ^ 2) ^ (alpha j) / ((alpha j).factorial : ℝ) := by
  have hfac : 0 ≤ ∏ j, ((alpha j).factorial : ℝ) := by positivity
  rw [gaussianFeature, div_pow, mul_pow, mul_pow, Real.sq_sqrt hfac,
    ← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib, mul_div_assoc, ← Finset.prod_div_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  simp only [div_pow, mul_comm]
  ring

/-- [At every cube point, the Gaussian features form a square-summable sequence over
all natural multi-indices](goal). -/
lemma gaussianFeature_l2 : IsL2Symbol (Measure.count : Measure (Fin d → ℕ))
    (fun x alpha => gaussianFeature d sigma alpha x) := by
  intro x
  apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
  apply integrable_count_iff.mpr
  have hs := gaussian_summable_coordinate_product d
    (fun j n => (((x j : ℝ) / sigma) ^ 2) ^ n / (n.factorial : ℝ))
    (fun j => Real.summable_pow_div_factorial _) (by intros; positivity)
  have hh := hs.mul_left (gaussianWeight d sigma x ^ 2)
  simpa only [← gaussianFeature_square, Real.norm_eq_abs, abs_sq] using hh

/-- For [dimension d](hyp:d) and [bandwidth sigma](hyp:sigma), the [Gaussian feature-range
space](goal) is the closed coefficient subspace representing the range of the Gaussian
feature map on square-summable sequences, equipped with its inherited norm. -/
abbrev GaussianH := rangeSpaceCarrier (Measure.count : Measure (Fin d → ℕ))
    (fun x alpha => gaussianFeature d sigma alpha x) (gaussianFeature_l2 d sigma)
/-- For [dimension d](hyp:d) and [bandwidth sigma](hyp:sigma), the Gaussian feature-range
space [is complete in its inherited norm](goal). -/
instance : CompleteSpace (GaussianH d sigma) :=
  rangeSpaceCompleteSpace _ _ (gaussianFeature_l2 d sigma)
/-- For [dimension d](hyp:d) and [bandwidth sigma](hyp:sigma), the Gaussian feature-range
space [is a real reproducing kernel Hilbert space of real-valued functions on the cube](goal). -/
instance : RKHS ℝ (GaussianH d sigma) (Cube d) ℝ :=
  rangeSpaceRKHS _ _ (gaussianFeature_l2 d sigma)
/-- For [dimension d](hyp:d), [bandwidth sigma](hyp:sigma), and [a member f of the Gaussian
feature-range space](hyp:f), its [Gaussian feature expansion coefficients](goal) are its
representing square-summable sequence, indexed by natural multi-indices. -/
def gauss_feature_expansion (f : GaussianH d sigma) : (Fin d → ℕ) → ℝ :=
  fun alpha => (f.1 : (Fin d → ℕ) → ℝ) alpha
/-- For [dimension d](hyp:d) and [a cutoff m](hyp:m), the [rectangular index set](goal)
contains exactly the natural multi-indices whose coordinates all lie between zero and m. -/
def rectangularIndices (m : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset (fun _ => Finset.range (m+1))
/-- For [dimension d](hyp:d), [bandwidth sigma](hyp:sigma), [a Gaussian RKHS member f](hyp:f),
[a cutoff m](hyp:m), and [a cube point x](hyp:x), the [truncated feature expansion at x](goal)
is the sum of f's coefficients times their Gaussian features over multi-indices with every
coordinate at most m. -/
def featureTruncationFunction (f : GaussianH d sigma) (m : ℕ) (x : Cube d) : ℝ :=
  ∑ alpha ∈ rectangularIndices d m, gauss_feature_expansion d sigma f alpha * gaussianFeature d sigma alpha x
/-- [The rectangular feature truncation of any Gaussian RKHS member is represented
by a member of the same RKHS, with equality at every cube point](goal). -/
lemma featureTruncation_mem (f : GaussianH d sigma) (m : ℕ) :
    ∃ fm : GaussianH d sigma, ∀ x, RKHS.coeCLM ℝ fm x = featureTruncationFunction d sigma f m x := by
  classical
  let g : (Fin d → ℕ) → ℝ := fun alpha =>
    if alpha ∈ rectangularIndices d m then gauss_feature_expansion d sigma f alpha else 0
  have hg : MemLp g 2 (Measure.count : Measure (Fin d → ℕ)) := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    apply integrable_count_iff.mpr
    apply summable_of_ne_finset_zero (s := rectangularIndices d m)
    intro alpha ha
    simp [g, ha]
  have hr := range_integralOp_eq_range_coe
    (fun x alpha => gaussianFeature d sigma alpha x) (gaussianFeature_l2 d sigma)
  obtain ⟨fm, hfm⟩ := Set.mem_range.mp (hr ▸ Set.mem_range_self (hg.toLp g))
  refine ⟨fm, fun x => ?_⟩
  have hprod : Integrable (fun alpha => gaussianFeature d sigma alpha x * g alpha)
      Measure.count := (gaussianFeature_l2 d sigma x).integrable_mul hg
  calc
    RKHS.coeCLM ℝ fm x = integralOp Measure.count
        (fun x alpha => gaussianFeature d sigma alpha x) (hg.toLp g) x := congrFun hfm x
    _ = ∫ alpha, gaussianFeature d sigma alpha x * g alpha ∂Measure.count := by
      apply integral_congr_ae
      filter_upwards [hg.coeFn_toLp] with alpha ha
      rw [ha]
    _ = ∑' alpha, gaussianFeature d sigma alpha x * g alpha := by
      simpa using integral_countable hprod
    _ = featureTruncationFunction d sigma f m x := by
      rw [tsum_eq_sum (s := rectangularIndices d m)]
      · apply Finset.sum_congr rfl
        intro alpha ha
        simp [g, ha, mul_comm]
      · intro alpha ha
        simp [g, ha]

/-- For [dimension d](hyp:d), [bandwidth sigma](hyp:sigma), [a Gaussian RKHS member f](hyp:f),
and [a cutoff m](hyp:m), the [RKHS feature truncation](goal) is a member of the same space
whose values equal f's rectangular feature expansion with coordinate exponents at most m. -/
def featureTruncation (f : GaussianH d sigma) (m : ℕ) : GaussianH d sigma :=
  Classical.choose (featureTruncation_mem d sigma f m)
/-- For [dimension d](hyp:d), [bandwidth sigma](hyp:sigma), [a Gaussian RKHS member f](hyp:f),
and [a cutoff m](hyp:m), the [truncation polynomial](goal) sums the monomials with coordinate
exponents at most m, weighting each by f's feature coefficient divided by the bandwidth
to the total degree and the square root of the product of the exponent factorials. -/
def truncationPolynomial (f : GaussianH d sigma) (m : ℕ) : MvPolynomial (Fin d) ℝ :=
  ∑ alpha ∈ rectangularIndices d m,
    MvPolynomial.C (gauss_feature_expansion d sigma f alpha /
      (sigma^(∑ j, alpha j) * Real.sqrt (∏ j, ((alpha j).factorial : ℝ)))) *
      ∏ j, (MvPolynomial.X j)^(alpha j)
/-- If [all coordinate-sequence terms are nonnegative](hyp:ha) and [each coordinate sequence
sums to its prescribed value](hyp:hb), then [the sum over all natural multi-indices of
the products of coordinate terms equals the product of those prescribed values](goal). -/
lemma gaussian_hasSum_coordinate_product (d : ℕ) (a : Fin d → ℕ → ℝ)
    (b : Fin d → ℝ) (ha : ∀ j n, 0 ≤ a j n) (hb : ∀ j, HasSum (a j) (b j)) :
    HasSum (fun alpha : Fin d → ℕ => ∏ j, a j (alpha j)) (∏ j, b j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have ht := ih (fun j => a j.succ) (fun j => b j.succ)
      (fun j n => ha j.succ n) (fun j => hb j.succ)
    have hp := (hb 0).summable.mul_of_nonneg ht.summable (ha 0)
      (fun alpha => Finset.prod_nonneg (fun j _ => ha j.succ (alpha j)))
    apply (Fin.insertNthEquiv (fun _ : Fin (d+1) => ℕ) 0).hasSum_iff.mp
    simpa [Function.comp_def, Fin.prod_univ_succ, Fin.insertNthEquiv] using (hb 0).mul ht hp

/-- [The product of the same Gaussian feature at two cube points equals the product of
their Gaussian spatial weights times the coordinatewise product of the coordinate-pair
product divided by squared bandwidth, raised to the multi-index exponent and divided
by its factorial](goal). -/
lemma gaussianFeature_mul (alpha : Fin d → ℕ) (x y : Cube d) :
    gaussianFeature d sigma alpha x * gaussianFeature d sigma alpha y =
      (gaussianWeight d sigma x * gaussianWeight d sigma y) *
        ∏ j, (((x j : ℝ) * (y j : ℝ) / sigma^2) ^ alpha j /
          ((alpha j).factorial : ℝ)) := by
  have hfac : 0 ≤ ∏ j, ((alpha j).factorial : ℝ) := by positivity
  unfold gaussianFeature
  rw [div_mul_div_comm]
  rw [mul_mul_mul_comm (gaussianWeight d sigma x),
    mul_mul_mul_comm (sigma ^ _), ← pow_two, ← pow_two, Real.sq_sqrt hfac,
    ← Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum,
    mul_div_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [div_pow, mul_pow, ← pow_mul, ← pow_mul]
  ring

/-- If [the bandwidth is positive](hyp:hsigma), then [the products of matching Gaussian
features at two cube points sum to the Gaussian kernel at those points](goal). -/
lemma gaussianFeature_hasSum_kernel (hsigma : 0 < sigma) (x y : Cube d) :
    HasSum (fun alpha => gaussianFeature d sigma alpha x * gaussianFeature d sigma alpha y)
      (gaussian_kernel d sigma x y) := by
  have ht := gaussian_hasSum_coordinate_product d
    (fun j n => ((x j : ℝ) * (y j : ℝ) / sigma^2)^n / (n.factorial : ℝ))
    (fun j => Real.exp ((x j : ℝ) * (y j : ℝ) / sigma^2))
    (by
      intro j n
      have hx := (x j).property.1
      have hy := (y j).property.1
      positivity)
    (fun j => by simpa only [← Real.exp_eq_exp_ℝ] using
      NormedSpace.expSeries_div_hasSum_exp ((x j : ℝ) * (y j : ℝ) / sigma^2))
  have he : (gaussianWeight d sigma x * gaussianWeight d sigma y) *
      (∏ j, Real.exp ((x j : ℝ) * (y j : ℝ) / sigma^2)) =
      gaussian_kernel d sigma x y := by
    rw [← Real.exp_sum]
    unfold gaussianWeight gaussian_kernel
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [EuclideanSpace.real_norm_sq_eq, cubeEuclid, PiLp.sub_apply]
    simp only [Finset.sum_div, ← Finset.sum_neg_distrib]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simpa only [← gaussianFeature_mul, he] using
    ht.mul_left (gaussianWeight d sigma x * gaussianWeight d sigma y)

/-- [For every Gaussian RKHS member and cube point, the sum of its feature coefficients
times the corresponding Gaussian features converges to the member's value at that point](goal). -/
lemma gaussian_coefficients_hasSum (f : GaussianH d sigma) (x : Cube d) :
    HasSum (fun alpha => gauss_feature_expansion d sigma f alpha *
      gaussianFeature d sigma alpha x) (RKHS.coeCLM ℝ f x) := by
  have hi := (gaussianFeature_l2 d sigma x).integrable_mul (Lp.memLp f.1)
  have hs := (integrable_count_iff.mp hi).of_norm.hasSum
  change HasSum (fun alpha => gaussianFeature d sigma alpha x * f.1 alpha) _ at hs
  have he := rangeSpace_apply (fun x alpha => gaussianFeature d sigma alpha x)
    (gaussianFeature_l2 d sigma) f x
  have hei : (∫ alpha, gaussianFeature d sigma alpha x * f.1 alpha ∂Measure.count) =
      ∑' alpha, gaussianFeature d sigma alpha x * f.1 alpha := by
    simpa using integral_countable hi
  rw [integralOp, hei] at he
  change RKHS.coeCLM ℝ f x = _ at he
  rw [he]
  simpa only [gauss_feature_expansion, Pi.mul_apply, mul_comm] using hs

/-- [The sum of the squared Gaussian feature coefficients of an RKHS member equals
its squared RKHS norm](goal). -/
lemma gaussian_coefficients_norm_sq (f : GaussianH d sigma) :
    ∑' alpha, (gauss_feature_expansion d sigma f alpha)^2 = ‖f‖^2 := by
  have hi := (Lp.memLp f.1).integrable_mul (Lp.memLp f.1)
  calc
    _ = ∫ alpha, (f.1 alpha)^2 ∂Measure.count := by
      symm
      simpa [gauss_feature_expansion, pow_two] using integral_countable hi
    _ = inner ℝ f.1 f.1 := by
      rw [L2.inner_def]
      simp only [RCLike.inner_apply, conj_trivial, pow_two]
    _ = ‖f‖^2 := real_inner_self_eq_norm_sq f.1

/-- If [the bandwidth is positive](hyp:hsigma), then [every Gaussian RKHS member has a
pointwise convergent Gaussian feature expansion, its squared coefficient sum equals its
squared RKHS norm, and the Gaussian kernel equals the sum of matching feature products](goal). -/
lemma gaussian_full_coefficients (hsigma : 0 < sigma) :
    (∀ f : GaussianH d sigma, HasSum (fun alpha =>
      (fun x : Cube d => gauss_feature_expansion d sigma f alpha * gaussianFeature d sigma alpha x)) (fun x => RKHS.coeCLM ℝ f x)) ∧
    (∀ f : GaussianH d sigma, ∑' alpha, (gauss_feature_expansion d sigma f alpha)^2 = ‖f‖^2) ∧
    (∀ x y, gaussian_kernel d sigma x y = ∑' alpha,
      gaussianFeature d sigma alpha x * gaussianFeature d sigma alpha y) := by
  refine ⟨fun f => ?_, gaussian_coefficients_norm_sq d sigma, fun x y => ?_⟩
  · exact Pi.hasSum.mpr (gaussian_coefficients_hasSum d sigma f)
  · exact (gaussianFeature_hasSum_kernel d sigma hsigma x y).tsum_eq.symm
/-- If [the bandwidth is positive](hyp:hsigma), then [the reproducing kernel of the
Gaussian feature-range space is the Gaussian kernel](goal). -/
lemma gaussian_scalarKernel (hsigma : 0 < sigma) :
    scalarKernel (GaussianH d sigma) = gaussian_kernel d sigma := by
  funext x y
  change rangeSpaceScalarKernel Measure.count
    (fun x alpha => gaussianFeature d sigma alpha x) (gaussianFeature_l2 d sigma) x y = _
  rw [rangeSpace_scalarKernel]
  have hi := (gaussianFeature_l2 d sigma x).integrable_mul (gaussianFeature_l2 d sigma y)
  calc
    _ = ∫ alpha, gaussianFeature d sigma alpha x * gaussianFeature d sigma alpha y
        ∂Measure.count := by simp only [boxProd, symbolAdjoint, conj_trivial]
    _ = ∑' alpha, gaussianFeature d sigma alpha x * gaussianFeature d sigma alpha y := by
      simpa using integral_countable hi
    _ = gaussian_kernel d sigma x y := (gaussianFeature_hasSum_kernel d sigma hsigma x y).tsum_eq

/-- [The Gaussian kernel is jointly continuous in its two cube arguments](goal). -/
@[fun_prop] lemma gaussian_kernel_continuous :
    Continuous (fun xy : Cube d × Cube d => gaussian_kernel d sigma xy.1 xy.2) := by
  unfold gaussian_kernel cubeEuclid
  fun_prop

/-- If [the bandwidth is positive](hyp:hsigma), then [the Gaussian RKHS is separable,
its kernel is jointly continuous, and the exact supremum of the square root of the
kernel diagonal is the nonnegative constant one](goal). -/
lemma gaussian_setup (hsigma : 0 < sigma) : assumption_rkhs_setup (GaussianH d sigma) 1 := by
  have hkernel := gaussian_scalarKernel d sigma hsigma
  have hcont := gaussian_kernel_continuous d sigma
  have hmercer : IsMercerKernel ℝ (gaussian_kernel d sigma) :=
    ⟨hcont, hkernel ▸ isKernelFun_scalarKernel (GaussianH d sigma)⟩
  have hdiag (x : Cube d) : scalarKernel (GaussianH d sigma) x x = 1 := by
    rw [hkernel]
    simp only [gaussian_kernel, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero]
  refine ⟨⟨separableSpace_of_mercer hmercer hkernel⟩, ?_, zero_le_one, ?_, ?_⟩
  · simpa only [hkernel] using hcont
  · intro x
    rw [hdiag, Real.sqrt_one]
  · simp only [hdiag, Real.sqrt_one]
    exact (ciSup_const (ι := Cube d)).symm
/-- For [dimension d](hyp:d) and [bandwidth sigma](hyp:sigma), the [Gaussian-case
assumption](goal) requires [positive bandwidth](step:1) and [a linear isometry from the
given real RKHS onto the Gaussian feature-range space that preserves every function
value on the cube](step:2). -/
def assumption_lr_minimax_gaussian_case {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H (Cube d) ℝ] : Prop :=
  0 < sigma ∧ ∃ e : H ≃ₗᵢ[ℝ] GaussianH d sigma, ∀ f x, RKHS.coeCLM ℝ (e f) x = f x
/-- For [dimension d](hyp:d), [bandwidth sigma](hyp:sigma), [a Gaussian RKHS member f](hyp:f),
and [a radius R](hyp:R), the [Gaussian feature norm assumption](goal) requires that f's
RKHS norm be at most R. -/
def assumption_gauss_feature_tail_norm (f : GaussianH d sigma) (R : ℝ) : Prop := ‖f‖ ≤ R
/-- For [dimension d](hyp:d), [bandwidth sigma](hyp:sigma), [a Gaussian RKHS member f](hyp:f),
and [a radius R](hyp:R), [assumption pin 18](goal) says that f's RKHS norm is at most R. -/
def assumption_pin_18 (f : GaussianH d sigma) (R : ℝ) : Prop := ‖f‖ ≤ R
/-- For [dimension d](hyp:d) and [bandwidth sigma](hyp:sigma), [assumption pin 22](goal)
requires that, for every Gaussian RKHS member, the RKHS norm of its difference from
its rectangular feature truncation tends to zero as the cutoff tends to infinity. -/
def assumption_pin_22 : Prop :=
  ∀ f : GaussianH d sigma, Filter.Tendsto
    (fun m => ‖f-featureTruncation d sigma f m‖) Filter.atTop (nhds 0)
/-- For [dimension d](hyp:d), [a real multivariate polynomial P](hyp:P), and [a natural
degree bound m](hyp:m), the [coordinatewise degree condition](goal) requires that the
degree of P in each coordinate be at most m. -/
def assumption_weighted_poly_degree (P : MvPolynomial (Fin d) ℝ) (m : ℕ) : Prop :=
  ∀ j : Fin d, P.degreeOf j ≤ m
/-- [At every cube point, an RKHS feature truncation equals the Gaussian spatial
weight times the value of its truncation polynomial](goal). -/
lemma featureTruncation_polynomial (f : GaussianH d sigma) (m : ℕ) (x : Cube d) :
    RKHS.coeCLM ℝ (featureTruncation d sigma f m) x =
      gaussianWeight d sigma x *
        MvPolynomial.eval (fun j => (x j : ℝ)) (truncationPolynomial d sigma f m) := by
  rw [featureTruncation, Classical.choose_spec (featureTruncation_mem d sigma f m)]
  simp only [featureTruncationFunction, truncationPolynomial, map_sum, map_mul,
    MvPolynomial.eval_C, map_prod, map_pow, MvPolynomial.eval_X, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro alpha _
  unfold gaussianFeature
  ring

/-- [The truncation polynomial with cutoff m has degree at most m in every coordinate](goal). -/
lemma truncationPolynomial_degree (f : GaussianH d sigma) (m : ℕ) :
    assumption_weighted_poly_degree d (truncationPolynomial d sigma f m) m := by
  classical
  intro j
  unfold truncationPolynomial
  apply (MvPolynomial.degreeOf_sum_le j _ _).trans
  apply Finset.sup_le
  intro alpha ha
  apply (MvPolynomial.degreeOf_C_mul_le _ j _).trans
  apply (MvPolynomial.degreeOf_prod_le j _ _).trans
  have hj : alpha j ≤ m := Nat.le_of_lt_succ
    (Finset.mem_range.mp (Fintype.mem_piFinset.mp ha j))
  calc
    ∑ k : Fin d, ((MvPolynomial.X k : MvPolynomial (Fin d) ℝ) ^ alpha k).degreeOf j
        ≤ ∑ k : Fin d, if j = k then alpha k else 0 := by
      apply Finset.sum_le_sum
      intro k _
      split_ifs with h
      · subst k
        simp
      · simp [MvPolynomial.degreeOf_X_pow_of_ne _ h]
    _ = alpha j := by simp
    _ ≤ m := hj

/-- For [dimension d](hyp:d) and [a real sequence lambda indexed from zero](hyp:lambda),
[assumption pin 13](goal) requires four constants with [c1 positive](step:1), [C1 positive](step:2),
[C2 positive](step:3), and [c2 positive](step:4), such that [at every index j the sequence is
bounded below by c1 times the exponential of minus C1 times the product of the
one-over-d power of j plus one and the logarithm of e plus j plus one, and
bounded above by the same expression with C2 as prefactor and c2 as exponential
constant](step:5). -/
def assumption_pin_13 (lambda : ℕ → ℝ) : Prop :=
  ∃ c1 C1 C2 c2 : ℝ, 0 < c1 ∧ 0 < C1 ∧ 0 < C2 ∧ 0 < c2 ∧ ∀ j : ℕ,
    c1*Real.exp (-C1*((j+1 : ℕ) : ℝ)^(1/(d : ℝ))*Real.log (Real.exp 1+(j+1))) ≤ lambda j ∧
    lambda j ≤ C2*Real.exp (-c2*((j+1 : ℕ) : ℝ)^(1/(d : ℝ))*Real.log (Real.exp 1+(j+1)))
/-- For [dimension d](hyp:d) and [bandwidth sigma](hyp:sigma), [assumption pin 14](goal)
requires a constant C that is [positive](step:1) and [uniformly bounds the essential
supremum of every nonzero Gaussian RKHS member of norm at most any positive R by C
times its cube L2 norm times the d-th power of the Gaussian logarithmic scale evaluated
at R divided by that L2 norm](step:2). -/
def assumption_pin_14 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ f : GaussianH d sigma,
    f ≠ 0 → ‖f‖ ≤ R → normBound (cubeMeasure d) ⊤ (fun x => RKHS.coeCLM ℝ f x)
      (C*kernelNorm (cubeMeasure d) 2 f*gauss_scale (R/kernelNorm (cubeMeasure d) 2 f)^(d : ℝ))
/-- For [a natural packet size m](hyp:m) with [m at least two](hyp:hm) and [a real argument s](hyp:s),
the [fourth-power Fejer packet](goal) is the fourth power of the modulus of the sum of
the complex exponentials at frequencies zero through m minus one, divided by m to
the fourth power. -/
def gaussianAngularPacket (m : ℕ) (hm : 2 ≤ m) (s : ℝ) : ℝ :=
  ‖∑ j : Fin m, Complex.exp (Complex.I*((j : ℕ) : ℝ)*s)‖^4/(m : ℝ)^4
/-- If [the packet size m is at least two](hyp:hm) and [the sine of half the real
argument s is nonzero](hyp:hs), then [the angular packet equals the fourth power of
the sine of m times s over two divided by m times the sine of s over two](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma gaussianAngularPacket_sine (m : ℕ) (hm : 2 ≤ m) (s : ℝ)
    (hs : Real.sin (s/2) ≠ 0) :
    gaussianAngularPacket m hm s = (Real.sin (m*s/2)/((m : ℝ)*Real.sin (s/2)))^4 := by
  have hgeom :
      (∑ j : Fin m, Complex.exp (Complex.I*((j : ℕ) : ℝ)*s)) *
        (Complex.exp (Complex.I*s)-1) =
      Complex.exp (Complex.I*((m : ℝ)*s))-1 := by
    convert geom_sum_mul (Complex.exp (Complex.I*s)) m using 1
    · congr 1
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    · rw [← Complex.exp_nat_mul]
      congr 2
      push_cast
      ring
  have hnorm := congrArg norm hgeom
  push_cast at hnorm
  have hnorm_m := Complex.norm_exp_I_mul_ofReal_sub_one ((m : ℝ)*s)
  push_cast at hnorm_m
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal_sub_one, hnorm_m] at hnorm
  have habs (x : ℝ) : |x|^4 = x^4 := by
    rw [show 4 = 2*2 by rfl, pow_mul, sq_abs, ← pow_mul]
  have hfour := congrArg (fun t : ℝ => t^4) hnorm
  simp only [mul_pow, Real.norm_eq_abs, habs] at hfour
  have hs4 : Real.sin (s/2)^4 ≠ 0 := pow_ne_zero _ hs
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  unfold gaussianAngularPacket
  rw [div_pow, mul_pow]
  field_simp
  push_cast
  linear_combination hfour / 16

/-- [The squared modulus of the sum of complex exponentials at frequencies zero
through m minus one equals the double sum of the cosines of all frequency differences
times the real argument s](goal). -/
lemma gaussianAngularPacket_norm_sq (m : ℕ) (s : ℝ) :
    ‖∑ j : Fin m, Complex.exp (Complex.I*((j : ℕ) : ℝ)*s)‖^2 =
      ∑ i : Fin m, ∑ j : Fin m, Real.cos (((i : ℝ)-(j : ℝ))*s) := by
  have hc :
      ((‖∑ j : Fin m, Complex.exp (Complex.I*((j : ℕ) : ℝ)*s)‖^2 : ℝ) : ℂ) =
        ∑ i : Fin m, ∑ j : Fin m,
          Complex.exp (Complex.I * (((i : ℝ)-(j : ℝ))*s)) := by
    rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp
    ring
  have hr := congrArg Complex.re hc
  simp only [Complex.ofReal_re] at hr
  simpa [Complex.exp_re] using hr

/-- If [the packet size m is at least two](hyp:hm), then [there is a real polynomial
of degree at most twice m minus two whose value at one plus the cosine of s, divided
by two, equals the angular packet for every real s](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma gaussianAngularPacket_polynomial (m : ℕ) (hm : 2 ≤ m) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ 2*m-2 ∧
      ∀ s : ℝ, gaussianAngularPacket m hm s = q.eval ((1+Real.cos s)/2) := by
  let P : Polynomial ℝ := ∑ i : Fin m, ∑ j : Fin m,
    Polynomial.Chebyshev.T ℝ ((i : ℤ)-(j : ℤ))
  have hdeg : P.natDegree ≤ m-1 := by
    dsimp only [P]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    rw [Polynomial.Chebyshev.natDegree_T]
    omega
  have heval (s : ℝ) : P.eval (Real.cos s) =
      ‖∑ j : Fin m, Complex.exp (Complex.I*((j : ℕ) : ℝ)*s)‖^2 := by
    rw [gaussianAngularPacket_norm_sq]
    simp only [P, Polynomial.eval_finsetSum, Polynomial.Chebyshev.T_real_cos]
    push_cast
    rfl
  let Q := P.comp (Polynomial.C 2 * Polynomial.X - 1)
  refine ⟨Polynomial.C ((m : ℝ)^4)⁻¹ * Q^2, ?_, ?_⟩
  · apply (Polynomial.natDegree_C_mul_le _ _).trans
    apply Polynomial.natDegree_pow_le.trans
    have hQ : Q.natDegree ≤ m-1 := by
      apply Polynomial.natDegree_comp_le.trans
      have hlinear : (Polynomial.C 2 * Polynomial.X - 1 : Polynomial ℝ).natDegree ≤ 1 := by
        apply (Polynomial.natDegree_sub_le _ _).trans
        exact max_le ((Polynomial.natDegree_C_mul_le 2 Polynomial.X).trans (by simp))
          (by simp)
      exact (Nat.mul_le_mul hdeg hlinear).trans (by simp)
    omega
  · intro s
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Q, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    rw [show 2*((1+Real.cos s)/2)-1 = Real.cos s by ring, heval]
    unfold gaussianAngularPacket
    ring

end
end Papers.CateLrNov22.Prior
