module
public import Papers.CateLrNov22.Prior.Helpers.Common
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Real.Sign

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

@[expose] public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal
noncomputable section
variable (r : ℝ≥0∞) (epsilonG epsilonM : ℝ)
/-- For [a possibly infinite norm exponent](hyp:r), the [truncated exponent](goal) is [four when the exponent is infinite](step:1) and [the smaller of the exponent and four otherwise](step:2). -/
def truncatedExponent (r : ℝ≥0∞) : ℝ := if r = ⊤ then 4 else min r.toReal 4
/-- For [a norm exponent](hyp:r) [at least two](hyp:hr), [an outcome-regression error radius](hyp:epsilonG) [that is nonnegative](hyp:hG), and [a propensity error radius](hyp:epsilonM) [that is nonnegative](hyp:hM), the [five rate quantities](goal) are the truncated exponent, four divided by that exponent minus one, the product of the two radii, their minimum, and their maximum, in that order. -/
def lr_exponents (hr : 2 ≤ r) (hG : 0 ≤ epsilonG) (hM : 0 ≤ epsilonM) :
    ℝ × ℝ × ℝ × ℝ × ℝ :=
  (truncatedExponent r, 4 / truncatedExponent r - 1,
    epsilonG * epsilonM, min epsilonG epsilonM, max epsilonG epsilonM)
/-- At [a real argument t](hyp:t), the [Gaussian logarithmic scale](goal) is $1 + \log(e+t)/\log(e+\log(e+t))$, using natural logarithms. -/
def gauss_scale (t : ℝ) : ℝ :=
  1 + Real.log (Real.exp 1 + t) / Real.log (Real.exp 1 + Real.log (Real.exp 1 + t))
/-- For [a norm exponent r](hyp:r), [an outcome-regression error radius](hyp:epsilonG), [a propensity error radius](hyp:epsilonM), [a Hilbert-ball radius R](hyp:R), [a polynomial exponent p](hyp:p), [a sample size n](hyp:n), and [a covariate dimension d](hyp:d), the [four rate scales](goal) are computed by [truncating r at four, with infinity mapped to four](step:1), [setting the interpolation exponent to four divided by the truncated exponent minus one](step:2), [taking the product q of the nuisance radii](step:3), and [forming the cap as their minimum times their maximum raised to half the truncated exponent minus one](step:4). The [returned scales](step:5) are, in order, $R^{p/(1+p)}n^{-1/(2(1+p))}$; zero if q is zero and otherwise the minimum of the cap and $R^{p\alpha/(1+p\alpha)}q^{1/(1+p\alpha)}$; $n^{-1/2}\ell(nR^2)^{d/2}$; and zero if q is zero and otherwise the minimum of the cap and $q\ell(R/q)^{d\alpha}$, where alpha is the interpolation exponent and ell is the Gaussian logarithmic scale. -/
def lr_scales (R p : ℝ) (n d : ℕ) : ℝ × ℝ × ℝ × ℝ :=
  let br := truncatedExponent r
  let alpha := 4 / br - 1
  let q := epsilonG * epsilonM
  let cap := min epsilonG epsilonM * (max epsilonG epsilonM) ^ (br / 2 - 1)
  (R ^ (p / (1 + p)) * (n : ℝ) ^ (-(1 / (2 * (1 + p)))),
   if q = 0 then 0 else min cap
     (R ^ (p * alpha / (1 + p * alpha)) * q ^ (1 / (1 + p * alpha))),
   (n : ℝ) ^ (-(1 / 2 : ℝ)) * gauss_scale ((n : ℝ) * R ^ 2) ^ ((d : ℝ) / 2),
   if q = 0 then 0 else min cap (q * gauss_scale (R / q) ^ ((d : ℝ) * alpha)))
/-- For [a norm exponent](hyp:r), [an outcome-regression error radius](hyp:epsilonG), [a propensity error radius](hyp:epsilonM), [a Hilbert-ball radius R](hyp:R), [a polynomial exponent p](hyp:p), and [a sample size n](hyp:n), the [polynomial sampling scale](goal) is $R^{p/(1+p)}n^{-1/(2(1+p))}$. -/
def polynomialSampling (R p : ℝ) (n : ℕ) : ℝ := (lr_scales r epsilonG epsilonM R p n 0).1
/-- For [a norm exponent](hyp:r), [an outcome-regression error radius](hyp:epsilonG), [a propensity error radius](hyp:epsilonM), [a Hilbert-ball radius R](hyp:R), and [a polynomial exponent p](hyp:p), the [polynomial nuisance scale](goal) is zero when the product q of the nuisance radii is zero, and otherwise is the minimum of the cap and $R^{p\alpha/(1+p\alpha)}q^{1/(1+p\alpha)}$, where alpha is four divided by the truncated exponent minus one and the cap is the smaller radius times the larger radius raised to half the truncated exponent minus one. -/
def polynomialNuisance (R p : ℝ) : ℝ :=
  (lr_scales r epsilonG epsilonM R p 1 0).2.1
/-- For [a norm exponent](hyp:r), [an outcome-regression error radius](hyp:epsilonG), [a propensity error radius](hyp:epsilonM), [a Hilbert-ball radius R](hyp:R), [a sample size n](hyp:n), and [a covariate dimension d](hyp:d), the [Gaussian sampling scale](goal) is $n^{-1/2}\ell(nR^2)^{d/2}$, where ell is the Gaussian logarithmic scale. -/
def gaussianSampling (R : ℝ) (n d : ℕ) : ℝ := (lr_scales r epsilonG epsilonM R 0 n d).2.2.1
/-- For [a norm exponent](hyp:r), [an outcome-regression error radius](hyp:epsilonG), [a propensity error radius](hyp:epsilonM), [a Hilbert-ball radius R](hyp:R), and [a covariate dimension d](hyp:d), the [Gaussian nuisance scale](goal) is zero when the product q of the nuisance radii is zero, and otherwise is the minimum of the cap and $q\ell(R/q)^{d\alpha}$, where ell is the Gaussian logarithmic scale, alpha is four divided by the truncated exponent minus one, and the cap is the smaller radius times the larger radius raised to half the truncated exponent minus one. -/
def gaussianNuisance (R : ℝ) (d : ℕ) : ℝ :=
  (lr_scales r epsilonG epsilonM R 0 1 d).2.2.2
/-- For [a norm exponent](hyp:r) [at least two](hyp:hr), [an outcome-regression error radius](hyp:epsilonG) [that is nonnegative](hyp:hG), [a propensity error radius](hyp:epsilonM) [that is nonnegative](hyp:hM), [a Hilbert-ball radius](hyp:R) [that is positive](hyp:hR), and [a polynomial exponent](hyp:p) [greater than zero](hyp:hp) and [less than one](hyp:hp1), the [polynomial nuisance scale on its source domain](goal) is the polynomial nuisance formula evaluated at these values, including zero nuisance radii. -/
def sourcePolynomialNuisance (hr : 2 ≤ r) (hG : 0 ≤ epsilonG) (hM : 0 ≤ epsilonM)
    (R p : ℝ) (hR : 0 < R) (hp : 0 < p) (hp1 : p < 1) : ℝ :=
  polynomialNuisance r epsilonG epsilonM R p
/-- If [the norm exponent is at least two](hyp:hr), [the outcome-regression error radius is nonnegative](hyp:hG), [the propensity error radius is nonnegative](hyp:hM), [the Hilbert-ball radius is positive](hyp:hR), and the polynomial exponent is [greater than zero](hyp:hp) and [less than one](hyp:hp1), then [the polynomial nuisance scale on its source domain is nonnegative](goal). -/
lemma sourcePolynomialNuisance_nonneg (hr : 2 ≤ r) (hG : 0 ≤ epsilonG) (hM : 0 ≤ epsilonM)
    (R p : ℝ) (hR : 0 < R) (hp : 0 < p) (hp1 : p < 1) :
    0 ≤ sourcePolynomialNuisance r epsilonG epsilonM hr hG hM R p hR hp hp1 := by
  unfold sourcePolynomialNuisance polynomialNuisance lr_scales
  dsimp only
  split_ifs with hq
  · exact le_rfl
  · exact le_min (mul_nonneg (le_min hG hM)
      (Real.rpow_nonneg (le_max_of_le_left hG) _))
      (mul_nonneg (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg (mul_nonneg hG hM) _))
/-- If [the argument is nonnegative](hyp:ht), then [the Gaussian logarithmic scale at that argument is strictly positive](goal). -/
lemma gauss_scale_pos (t : ℝ) (ht : 0 ≤ t) : 0 < gauss_scale t := by
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hlog : 0 < Real.log (Real.exp 1+t) := Real.log_pos (by linarith)
  have hden : 0 < Real.log (Real.exp 1+Real.log (Real.exp 1+t)) :=
    Real.log_pos (by linarith)
  exact add_pos zero_lt_one (div_pos hlog hden)

/-- For [a norm exponent](hyp:r) [at least two](hyp:hr), [an outcome-regression error radius](hyp:epsilonG) [that is nonnegative](hyp:hG), [a propensity error radius](hyp:epsilonM) [that is nonnegative](hyp:hM), [a Hilbert-ball radius](hyp:R) [that is positive](hyp:hR), and [a covariate dimension](hyp:d), the [Gaussian nuisance scale on its source domain](goal) is the Gaussian nuisance formula evaluated at these values, including zero nuisance radii. -/
def sourceGaussianNuisance (hr : 2 ≤ r) (hG : 0 ≤ epsilonG) (hM : 0 ≤ epsilonM)
    (R : ℝ) (hR : 0 < R) (d : ℕ) : ℝ :=
  gaussianNuisance r epsilonG epsilonM R d
/-- If [the norm exponent is at least two](hyp:hr), [the outcome-regression error radius is nonnegative](hyp:hG), [the propensity error radius is nonnegative](hyp:hM), and [the Hilbert-ball radius is positive](hyp:hR), then [the Gaussian nuisance scale on its source domain is nonnegative in every covariate dimension](goal). -/
lemma sourceGaussianNuisance_nonneg (hr : 2 ≤ r) (hG : 0 ≤ epsilonG) (hM : 0 ≤ epsilonM)
    (R : ℝ) (hR : 0 < R) (d : ℕ) :
    0 ≤ sourceGaussianNuisance r epsilonG epsilonM hr hG hM R hR d := by
  unfold sourceGaussianNuisance gaussianNuisance lr_scales
  dsimp only
  split_ifs with hq
  · exact le_rfl
  · exact le_min (mul_nonneg (le_min hG hM)
      (Real.rpow_nonneg (le_max_of_le_left hG) _))
      (mul_nonneg (mul_nonneg hG hM)
        (Real.rpow_nonneg (gauss_scale_pos (R/(epsilonG*epsilonM))
          (div_nonneg hR.le (mul_nonneg hG hM))).le _))
/-- For [a norm exponent](hyp:r), [an outcome-regression error radius](hyp:epsilonG), [a propensity error radius](hyp:epsilonM), [a Hilbert-ball radius R](hyp:R) [that is positive](hyp:hR), [a sample size n](hyp:n) [at least one](hyp:hn), and [a polynomial exponent p](hyp:p) [greater than zero](hyp:hp) and [less than one](hyp:hp1), the [polynomial sampling scale on its source domain](goal) is $R^{p/(1+p)}n^{-1/(2(1+p))}$. -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
def positivePolynomialSampling (R p : ℝ) (hR : 0 < R) (n : ℕ) (hn : 1 ≤ n)
    (hp : 0 < p) (hp1 : p < 1) : ℝ :=
  polynomialSampling r epsilonG epsilonM R p n
/-- For [a norm exponent](hyp:r), [an outcome-regression error radius](hyp:epsilonG), [a propensity error radius](hyp:epsilonM), [a Hilbert-ball radius R](hyp:R) [that is positive](hyp:hR), [a sample size n](hyp:n) [at least one](hyp:hn), and [a covariate dimension d](hyp:d), the [Gaussian sampling scale on its source domain](goal) is $n^{-1/2}\ell(nR^2)^{d/2}$, where ell is the Gaussian logarithmic scale. -/
def positiveGaussianSampling (R : ℝ) (hR : 0 < R) (n d : ℕ) (hn : 1 ≤ n) : ℝ :=
  gaussianSampling r epsilonG epsilonM R n d
/-- If [the Hilbert-ball radius is positive](hyp:hR) and [the sample size is at least one](hyp:hn), then [the Gaussian sampling scale on its source domain is strictly positive in every covariate dimension](goal). -/
lemma positiveGaussianSampling_pos (R : ℝ) (hR : 0 < R) (n d : ℕ) (hn : 1 ≤ n) :
    0 < positiveGaussianSampling r epsilonG epsilonM R hR n d hn := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  change 0 < (n : ℝ)^(-(1/2 : ℝ)) *
    gauss_scale ((n : ℝ)*R^2)^((d : ℝ)/2)
  exact mul_pos (Real.rpow_pos_of_pos hnR _)
    (Real.rpow_pos_of_pos (gauss_scale_pos _ (by positivity)) _)
/-- For [a radius depending on sample size and confidence](hyp:radius), [a rate depending on sample size](hyp:rate), and [a number L of simultaneous bounds](hyp:L), the [uniform squared-radius bound](goal) requires a constant that [is strictly positive](step:1) and [bounds the squared radius by the constant times the sum of the rate and the natural logarithm of eight L divided by the confidence parameter, divided by sample size, for every sufficiently large sample size at least one and every confidence parameter strictly between zero and one](step:2). -/
def assumption_pin_10 (radius : ℕ → ℝ → ℝ) (rate : ℕ → ℝ) (L : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → 1 ≤ n →
    ∀ delta : ℝ, 0 < delta → delta < 1 →
      radius n delta ^ 2 ≤ C * (rate n + Real.log (8 * (L : ℝ) / delta) / n)
/-- For [a population probability law](hyp:PX), [a function h](hyp:h) [that is measurable](hyp:hh), [a norm exponent](hyp:r) [at least two](hyp:hr), [an outcome-regression error radius](hyp:epsilonG), and [a propensity error radius](hyp:epsilonM), with [h essentially bounded](hyp:hbounded) and [its population $L^{r/2}$ norm strictly positive](hyp:hnonzero), the [square-root factorization pair](goal) is obtained by [taking the pointwise square root of the absolute value of h](step:1), [computing its population $L^r$ norm](step:2), and [dividing that square root by this norm, scaling the first factor by half the propensity error radius and the second by half the outcome-regression error radius times the sign of h](step:3). -/
def sqrt_factorization {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] (h : X → ℝ) (hr : 2 ≤ r) (hh : Measurable h)
    (hbounded : eLpNorm h ⊤ PX < ⊤) (hnonzero : 0 < eLpNorm h (r/2) PX) :
    (X → ℝ) × (X → ℝ) :=
  let w := fun x => Real.sqrt |h x|
  let denom := populationNorm PX r w
  (fun x => (epsilonM / 2) * w x / denom,
   fun x => (epsilonG / 2) * Real.sign (h x) * w x / denom)
/-- For [a population measure](hyp:PX), [a function h](hyp:h), and [an interpolation exponent vartheta](hyp:vartheta) [at least one](hyp:h1) and [at most two](hyp:h2), the [L-norm sandwich inequalities](goal) require [the L-vartheta norm to be at least the ratio of the squared L² norm to the L-infinity norm raised to two minus vartheta, all raised to the reciprocal of vartheta](step:1), and [the L-vartheta norm to be at most the L¹ norm raised to the ratio of two minus vartheta to vartheta, times the L² norm raised to twice the ratio of vartheta minus one to vartheta](step:2). -/
def ltSandwichInequalities {X : Type*} [MeasurableSpace X]
    (PX : Measure X) (h : X → ℝ)
    (vartheta : ℝ) (h1 : 1 ≤ vartheta) (h2 : vartheta ≤ 2) : Prop :=
  (populationNorm PX 2 h ^ 2 / populationNorm PX ⊤ h ^ (2 - vartheta)) ^
      (1 / vartheta) ≤ populationNorm PX (ENNReal.ofReal vartheta) h ∧
  populationNorm PX (ENNReal.ofReal vartheta) h ≤
    populationNorm PX 1 h ^ ((2 - vartheta) / vartheta) *
      populationNorm PX 2 h ^ (2 * (vartheta - 1) / vartheta)
/-- For [a population probability law](hyp:PX), [a function](hyp:h) [that is measurable](hyp:hh), [essentially bounded](hyp:hbounded), and [nonzero in population L² norm](hyp:hnonzero), and [an interpolation exponent vartheta](hyp:vartheta) [at least one](hyp:h1) and [at most two](hyp:h2), the [L-norm sandwich condition on its source domain](goal) requires the L-vartheta norm to lie between $(\|h\|_2^2/\|h\|_\infty^{2-\vartheta})^{1/\vartheta}$ and $\|h\|_1^{(2-\vartheta)/\vartheta}\|h\|_2^{2(\vartheta-1)/\vartheta}$, with all norms taken under the population law. -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
def lt_sandwich {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] (h : X → ℝ)
    (hh : Measurable h) (hbounded : eLpNorm h ⊤ PX < ⊤)
    (hnonzero : 0 < eLpNorm h 2 PX)
    (vartheta : ℝ) (h1 : 1 ≤ vartheta) (h2 : vartheta ≤ 2) : Prop :=
  ltSandwichInequalities PX h vartheta h1 h2
end
end Papers.CateLrNov22.Prior
