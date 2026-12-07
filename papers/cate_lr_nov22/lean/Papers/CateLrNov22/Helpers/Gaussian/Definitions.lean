module
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Prior.Helpers.GaussianFeatures
public import Papers.CateLrNov22.Prior.Helpers.LocalizedPolynomial

/-! Current paper statements over the preserved Prior development. -/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open StatLean.NonparametricStatistics
open scoped ENNReal BigOperators Topology
noncomputable section

-- @env: S5
variable (d : ℕ) (sigma : ℝ)

-- PRIOR: Papers.CateLrNov22.Prior.assumption_gauss_feature_tail_norm
-- @node: ass:gauss-feature-function
/-- The [Gaussian feature norm condition](goal) requires that a Gaussian RKHS function's
norm be at most the specified radius. -/
def Assumptions.gaussFeatureFunction := @Papers.CateLrNov22.Prior.assumption_gauss_feature_tail_norm

-- PRIOR: Papers.CateLrNov22.Prior.assumption_weighted_poly_degree
-- @node: ass:weighted-poly-degree
/-- The [coordinatewise polynomial degree condition](goal) requires that the degree in
each coordinate be at most the specified natural-number bound. -/
def Assumptions.weightedPolyDegree := @Papers.CateLrNov22.Prior.assumption_weighted_poly_degree

-- @node: ass:gauss-interpolation-function
/-- For [dimension d](hyp:d), [bandwidth sigma](hyp:sigma), [radius R](hyp:R), and
[a Gaussian RKHS function f](hyp:f), the [Gaussian interpolation condition](goal)
requires [f's RKHS norm to be at most R](step:1) and [f to be nonzero](step:2). -/
def Assumptions.gaussInterpolationFunction (d : ℕ) (sigma R : ℝ) (f : Prior.GaussianH d sigma) : Prop :=
  Prior.assumption_gauss_feature_tail_norm d sigma f R ∧ f ≠ 0

-- PRIOR: Papers.CateLrNov22.Prior.gaussianAngularPacket
-- @node: def:fejer-kernel
/-- For [an integer order m](hyp:m) [at least two](hyp:hm) and [an angle t](hyp:t),
the [Fejér kernel value](goal) is one when sin(t/2) is zero, and otherwise is
the fourth power of the ratio sin(mt/2) to m sin(t/2). -/
def fejerKernel (m : ℕ) (hm : 2 ≤ m) (t : ℝ) : ℝ := -- @realizes \Phi_m(fourth-power sine ratio with value one at the removable zeros)
  if Real.sin (t/2) = 0 then 1 else (Real.sin (m*t/2)/(m*Real.sin (t/2)))^4

-- PRIOR: Papers.CateLrNov22.Prior.GaussianH
-- @node: def:gaussian-setup
/-- For [dimension d](hyp:d) [at least one](hyp:hd) and [bandwidth sigma](hyp:sigma)
[strictly positive](hyp:hsigma), the [Gaussian RKHS on the cube](goal) is the
Hilbert space obtained as the range of the Gaussian feature map. -/
abbrev gaussianSetup (d : ℕ) (hd : 1 ≤ d) (sigma : ℝ) (hsigma : 0 < sigma) := -- @realizes H_\sigma(actual Prior Gaussian feature-range RKHS on the uniform cube) ; @realizes H(real RKHS of the fixed Gaussian kernel restricted to the cube)
  Prior.GaussianH d sigma

-- PRIOR: Papers.CateLrNov22.Prior.gaussianFeature
/-- For [dimension d](hyp:d) [at least one](hyp:hd) and [bandwidth sigma](hyp:sigma)
[strictly positive](hyp:hsigma), the [Gaussian features](goal) assign to each natural
multi-index and cube point the Gaussian weight times the corresponding monomial,
divided by sigma to the total degree and the square root of the product of factorials. -/
def gaussFeatures (d : ℕ) (hd : 1 ≤ d) (sigma : ℝ) (hsigma : 0 < sigma) -- @realizes b_\alpha(exact multi-index Gaussian feature formula with factorial denominator) ; @realizes \alpha(exact multi-index Gaussian feature formula with factorial denominator)
    : (Fin d → ℕ) → Cube d → ℝ := fun alpha x => Prior.gaussianFeature d sigma alpha x

-- PRIOR: Papers.CateLrNov22.Prior.gaussianFeature_hasSum_kernel
-- @node: gaussFeatures_kernel
/-- If [the dimension is at least one](hyp:hd) and [the bandwidth is positive](hyp:hsigma),
[the sum over all multi-indices of the products of Gaussian features at any two cube
points equals the Gaussian kernel at those points](goal). -/
lemma gaussFeatures_kernel (d : ℕ) (hd : 1 ≤ d) (sigma : ℝ) (hsigma : 0 < sigma)
    (x y : Cube d) :
    HasSum (fun alpha => gaussFeatures d hd sigma hsigma alpha x *
      gaussFeatures d hd sigma hsigma alpha y) (Prior.gaussian_kernel d sigma x y) := by
  exact Prior.gaussianFeature_hasSum_kernel d sigma hsigma x y

-- PRIOR: Papers.CateLrNov22.Prior.gaussian_full_coefficients
-- @node: gaussFeatures_attained
/-- If [the dimension is at least one](hyp:hd) and [the bandwidth is positive](hyp:hsigma),
[every Gaussian RKHS function has a square-summable coefficient sequence whose
feature series equals the function at every cube point and whose sum of squared
coefficients equals the squared RKHS norm](goal). -/
lemma gaussFeatures_attained (d : ℕ) (hd : 1 ≤ d) (sigma : ℝ) (hsigma : 0 < sigma)
    (f : Prior.GaussianH d sigma) :
    ∃ a : (Fin d → ℕ) → ℝ, Summable (fun alpha => (a alpha)^2) ∧
      (∀ x, HasSum (fun alpha => a alpha * gaussFeatures d hd sigma hsigma alpha x) (f x)) ∧
      (∑' alpha, (a alpha)^2) = ‖f‖^2 := by
  refine ⟨Prior.gauss_feature_expansion d sigma f, ?_, ?_,
    (Prior.gaussian_full_coefficients d sigma hsigma).2.1 f⟩
  · have hi := (Lp.memLp f.1).integrable_mul (Lp.memLp f.1)
    have hs := (integrable_count_iff.mp hi).of_norm
    change Summable (fun alpha => f.1 alpha * f.1 alpha) at hs
    simpa only [Prior.gauss_feature_expansion, pow_two] using hs
  · exact Prior.gaussian_coefficients_hasSum d sigma f

-- @node: gaussFeatures_realization
/-- If [the dimension is at least one](hyp:hd), [the bandwidth is positive](hyp:hsigma),
and [the coefficients have a finite sum of squares](hyp:ha), [there is a Gaussian RKHS
function equal to their feature series at every cube point, with squared RKHS norm
at most the sum of squared coefficients](goal). -/
lemma gaussFeatures_realization (d : ℕ) (hd : 1 ≤ d) (sigma : ℝ) (hsigma : 0 < sigma)
    (a : (Fin d → ℕ) → ℝ) (ha : Summable (fun alpha => (a alpha)^2)) :
    ∃ F : Prior.GaussianH d sigma,
      (∀ x, HasSum (fun alpha => a alpha * gaussFeatures d hd sigma hsigma alpha x) (F x)) ∧
      ‖F‖^2 ≤ ∑' alpha, (a alpha)^2 := by
  have hmem : MemLp a 2 (Measure.count : Measure (Fin d → ℕ)) := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    apply integrable_count_iff.mpr
    simpa only [Real.norm_eq_abs, abs_sq] using ha
  obtain ⟨F, hF⟩ := Set.mem_range.mp
    (range_integralOp_eq_range_coe
      (fun x alpha => Prior.gaussianFeature d sigma alpha x)
      (Prior.gaussianFeature_l2 d sigma) ▸ Set.mem_range_self (hmem.toLp a))
  have hpoint (x : Cube d) :
      HasSum (fun alpha => a alpha * gaussFeatures d hd sigma hsigma alpha x) (F x) := by
    have hi := (Prior.gaussianFeature_l2 d sigma x).integrable_mul hmem
    have he := congrFun hF x
    change F x = integralOp Measure.count
      (fun x alpha => Prior.gaussianFeature d sigma alpha x) (hmem.toLp a) x at he
    rw [he]
    have heq : integralOp Measure.count
        (fun x alpha => Prior.gaussianFeature d sigma alpha x) (hmem.toLp a) x =
        ∑' alpha, Prior.gaussianFeature d sigma alpha x * a alpha := by
      change (∫ alpha, Prior.gaussianFeature d sigma alpha x * (hmem.toLp a) alpha
        ∂Measure.count) = _
      calc
        _ = ∫ alpha, Prior.gaussianFeature d sigma alpha x * a alpha ∂Measure.count := by
          apply integral_congr_ae
          filter_upwards [hmem.coeFn_toLp] with alpha h
          rw [h]
        _ = _ := by simpa using integral_countable hi
    rw [heq]
    have hs := (integrable_count_iff.mp hi).of_norm.hasSum
    change HasSum (fun alpha => Prior.gaussianFeature d sigma alpha x * a alpha) _ at hs
    simpa only [gaussFeatures, Pi.mul_apply, mul_comm] using hs
  refine ⟨F, hpoint, ?_⟩
  have hn : ‖F‖ ≤ ‖hmem.toLp a‖ := by
    rw [rangeSpace_norm_eq_sInf
      (fun x alpha => Prior.gaussianFeature d sigma alpha x)
      (Prior.gaussianFeature_l2 d sigma) F]
    apply csInf_le
    · exact ⟨0, by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg _⟩
    · exact ⟨hmem.toLp a, hF.symm, rfl⟩
  have hnorm : ‖hmem.toLp a‖^2 = ∑' alpha, (a alpha)^2 := by
    calc
      _ = inner ℝ (hmem.toLp a) (hmem.toLp a) := (real_inner_self_eq_norm_sq _).symm
      _ = ∫ alpha, (a alpha)^2 ∂Measure.count := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hmem.coeFn_toLp] with alpha h
        simp [h, pow_two]
      _ = _ := by simpa [pow_two] using integral_countable (hmem.integrable_mul hmem)
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq hnorm

-- PRIOR: StatLean.NonparametricStatistics.range_integralOp_eq_range_coe
-- @node: gaussFeatures_characterization
/-- If [the dimension is at least one](hyp:hd) and [the bandwidth is positive](hyp:hsigma),
[a real function on the cube is represented by a Gaussian RKHS member if and only if
it is the pointwise sum of a Gaussian feature series with square-summable coefficients](goal). -/
lemma gaussFeatures_characterization (d : ℕ) (hd : 1 ≤ d) (sigma : ℝ)
    (hsigma : 0 < sigma) (f : Cube d → ℝ) :
    (∃ F : Prior.GaussianH d sigma, ∀ x, F x = f x) ↔
    ∃ a : (Fin d → ℕ) → ℝ, Summable (fun alpha => (a alpha)^2) ∧
      ∀ x, HasSum (fun alpha => a alpha * gaussFeatures d hd sigma hsigma alpha x) (f x) := by
  constructor
  · rintro ⟨F, hF⟩
    obtain ⟨a, ha, hs, hn⟩ := gaussFeatures_attained d hd sigma hsigma F
    exact ⟨a, ha, fun x => hF x ▸ hs x⟩
  · rintro ⟨a, ha, hs⟩
    obtain ⟨F, hF, hn⟩ := gaussFeatures_realization d hd sigma hsigma a ha
    exact ⟨F, fun x => (hF x).unique (hs x)⟩

-- PRIOR: StatLean.NonparametricStatistics.rangeSpace_norm_eq_sInf
-- @node: gaussFeatures_norm_le
/-- If [the dimension is at least one](hyp:hd), [the bandwidth is positive](hyp:hsigma),
[the coefficients have a finite sum of squares](hyp:ha), and [their Gaussian feature
series equals f at every cube point](hyp:hf), [the squared RKHS norm of f is at most
the sum of squared coefficients](goal). -/
lemma gaussFeatures_norm_le (d : ℕ) (hd : 1 ≤ d) (sigma : ℝ) (hsigma : 0 < sigma)
    (f : Prior.GaussianH d sigma) (a : (Fin d → ℕ) → ℝ)
    (ha : Summable (fun alpha => (a alpha)^2))
    (hf : ∀ x, HasSum (fun alpha => a alpha * gaussFeatures d hd sigma hsigma alpha x) (f x)) :
    ‖f‖^2 ≤ ∑' alpha, (a alpha)^2 := by
  obtain ⟨F, hF, hn⟩ := gaussFeatures_realization d hd sigma hsigma a ha
  have he : F = f := by
    apply RKHS.coeCLM_injective (𝕜 := ℝ)
    funext x
    exact (hF x).unique (hf x)
  exact he ▸ hn

-- PRIOR: StatLean.NonparametricStatistics.rangeSpace_norm_eq_sInf
-- @node: gaussFeatures_norm
/-- If [the dimension is at least one](hyp:hd) and [the bandwidth is positive](hyp:hsigma),
[the squared norm of any Gaussian RKHS function equals the infimum of the sums of
squared coefficients over all square-summable feature representations of that function
valid at every cube point](goal). -/
lemma gaussFeatures_norm (d : ℕ) (hd : 1 ≤ d) (sigma : ℝ) (hsigma : 0 < sigma)
    (f : Prior.GaussianH d sigma) :
    ‖f‖^2 = sInf {q : ℝ | ∃ a : (Fin d → ℕ) → ℝ,
      Summable (fun alpha => (a alpha)^2) ∧
      (∀ x, HasSum (fun alpha => a alpha * gaussFeatures d hd sigma hsigma alpha x) (f x)) ∧
      q = ∑' alpha, (a alpha)^2} := by
  obtain ⟨a, ha, hs, hn⟩ := gaussFeatures_attained d hd sigma hsigma f
  apply le_antisymm
  · apply le_csInf
    · exact ⟨‖f‖^2, a, ha, hs, hn.symm⟩
    · rintro q ⟨b, hb, ht, rfl⟩
      exact gaussFeatures_norm_le d hd sigma hsigma f b hb ht
  · apply csInf_le
    · exact ⟨0, by rintro q ⟨b, hb, ht, rfl⟩; exact tsum_nonneg (fun _ => sq_nonneg _)⟩
    · exact ⟨a, ha, hs, hn.symm⟩

-- PRIOR: Papers.CateLrNov22.Prior.gaussianFeature
-- @node: def:gauss-features
/-- For [dimension d](hyp:d) [at least one](hyp:hd) and [bandwidth sigma](hyp:sigma)
[strictly positive](hyp:hsigma), the [Gaussian feature bundle](goal) pairs the Gaussian
features with their kernel expansion, the characterization of RKHS membership by
square-summable feature series, the infimum formula for the squared norm, attainment
of that infimum, and the norm bound for every square-summable representation. -/
def gaussFeaturesBundle (d : ℕ) (hd : 1 ≤ d) (sigma : ℝ) (hsigma : 0 < sigma) :=
  PProd.mk (gaussFeatures d hd sigma hsigma)
    (And.intro (gaussFeatures_kernel d hd sigma hsigma)
      (And.intro (gaussFeatures_characterization d hd sigma hsigma)
        (And.intro (gaussFeatures_norm d hd sigma hsigma)
          (And.intro (gaussFeatures_attained d hd sigma hsigma)
            (gaussFeatures_norm_le d hd sigma hsigma)))))
-- clause: b_alpha is the Gaussian weight times the normalized monomial — realized by gaussFeatures
-- clause: K_sigma(x,y) is the sum of b_alpha(x)b_alpha(y) — realized by gaussFeatures_kernel
-- clause: H_sigma consists exactly of square-summable feature representations — realized by gaussFeatures_characterization
-- clause: the squared RKHS norm is the infimum of squared coefficient sums — realized by gaussFeatures_norm
-- clause: the infimum is attained by one coefficient sequence — realized by gaussFeatures_attained
-- clause: every representation bounds the squared RKHS norm — realized by gaussFeatures_norm_le

-- PRIOR: Papers.CateLrNov22.Prior.featureTruncation
-- @node: def:gauss-feature-truncation
/-- For [dimension d](hyp:d) [at least one](hyp:hd), [bandwidth sigma](hyp:sigma)
[strictly positive](hyp:hsigma), [a Gaussian RKHS function f](hyp:f), and [a natural
cutoff m](hyp:m), the [rectangular feature truncation](goal) is the RKHS member obtained
by retaining f's chosen feature coefficients with every multi-index coordinate at most m. -/
def gaussFeatureTruncation (d : ℕ) (hd : 1 ≤ d) (sigma : ℝ) (hsigma : 0 < sigma) -- @realizes f_m(rectangular truncation of that same coefficient representation)
    (f : Prior.GaussianH d sigma) (m : ℕ) := Prior.featureTruncation d sigma f m

-- @node: def:chebyshev
/-- For [a natural degree j](hyp:j), the [Chebyshev polynomial](goal) is the real
Chebyshev polynomial of the first kind of degree j. -/
def chebyshev (j : ℕ) : Polynomial ℝ := Polynomial.Chebyshev.T ℝ (j : ℤ) -- @realizes T_j(the standard degree-j Chebyshev polynomial)

/-- The [Gaussian spatial weight](goal) at a cube point is the exponential of minus
its squared Euclidean norm divided by twice the squared bandwidth. -/
abbrev gaussianWeight := @Papers.CateLrNov22.Prior.gaussianWeight -- @realizes w_\sigma(actual positive Gaussian spatial weight)

/-- The [Gaussian coefficient sequence](goal) of a Gaussian RKHS function is its
chosen norm-attaining sequence indexed by natural multi-indices. -/
abbrev gaussianCoefficients := @Papers.CateLrNov22.Prior.gauss_feature_expansion -- @realizes a_\alpha(one norm-attaining coefficient representation of the Gaussian function)

/-- The [truncation polynomial](goal) sums, over multi-indices with each coordinate at
most the cutoff, the corresponding monomial times the function's Gaussian coefficient
divided by the bandwidth to the total degree and the square root of the product of factorials. -/
abbrev truncationPolynomial := @Papers.CateLrNov22.Prior.truncationPolynomial -- @realizes P_m(actual coordinatewise-degree polynomial in the Gaussian feature truncation)

/-- The [endpoint packet polynomial](goal) is the square of the Fejér numerator indexed
by one less than its order, normalized by the reciprocal of the order squared;
natural-number subtraction is truncated at zero and the reciprocal of zero is zero. -/
abbrev packetPolynomial := Prior.LocalizedPolynomial.q -- @realizes q_m(actual normalized Chebyshev polynomial of the endpoint packet)

end
end Papers.CateLrNov22
