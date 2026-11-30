module
public import Causalean.Stat.Minimax.HellingerAffinity
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section
open MeasureTheory
namespace Papers.GeneralFunctional.HellingerMomentComponents
variable {Ω : Type*} [MeasurableSpace Ω]

/-- [The square root of x is at least (3*c^2*x-x^2)/(2*c^3)](goal) for [a nonnegative argument](hyp:x,hx) and [a positive scale](hyp:c,hc). -/
lemma sqrt_lower_quadratic (x c : ℝ) (hx : 0 ≤ x) (hc : 0 < c) :
    (3 * c ^ 2 * x - x ^ 2) / (2 * c ^ 3) ≤ Real.sqrt x := by
  have hsq := Real.sq_sqrt hx
  have hfour : (Real.sqrt x) ^ 4 = x ^ 2 := by
    calc
      (Real.sqrt x) ^ 4 = ((Real.sqrt x) ^ 2) ^ 2 := by ring
      _ = x ^ 2 := by rw [hsq]
  have hp : 0 ≤ Real.sqrt x * (Real.sqrt x - c) ^ 2 * (Real.sqrt x + 2 * c) := by
    positivity
  have heq : Real.sqrt x * (Real.sqrt x - c) ^ 2 * (Real.sqrt x + 2 * c) =
      x ^ 2 - 3 * c ^ 2 * x + 2 * c ^ 3 * Real.sqrt x := by
    calc
      _ = (Real.sqrt x) ^ 4 - 3 * c ^ 2 * (Real.sqrt x) ^ 2 +
          2 * c ^ 3 * Real.sqrt x := by ring
      _ = _ := by rw [hfour, hsq]
  rw [heq] at hp
  apply (div_le_iff₀ (by positivity : 0 < 2 * c ^ 3)).mpr
  nlinarith

/-- [The square root of a nonnegative integrable function is integrable under a probability law](goal). Use [the probability law](hyp:μ), [the measurable nonnegative real function](hyp:r,hr,hr0), and [its absolute integrability](hyp:hi). -/
lemma integrable_sqrt_density (μ : ProbabilityMeasure Ω) (r : Ω → ℝ)
    (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x)
    (hi : Integrable r (μ : Measure Ω)) :
    Integrable (fun x => Real.sqrt (r x)) (μ : Measure Ω) := by
  apply ((integrable_const (1 : ℝ)).add hi).mono'
    (Real.continuous_sqrt.measurable.comp hr).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    change ‖Real.sqrt (r x)‖ ≤ 1 + r x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hs := Real.sq_sqrt (hr0 x)
    nlinarith [sq_nonneg (Real.sqrt (r x) - 1), hr0 x]

/-- [The mean square root is at least 1/c](goal). Use [a probability law](hyp:μ), [a measurable nonnegative function](hyp:r,hr,hr0), [integrability of the function and its square](hyp:hi,hi2), [mean one](hyp:hmean), and [a positive scale whose square bounds the second moment](hyp:c,hc,hsecond). -/
theorem integral_sqrt_ge_inv_of_second_moment
    (μ : ProbabilityMeasure Ω) (r : Ω → ℝ) (hr : Measurable r)
    (hr0 : ∀ x, 0 ≤ r x) (hi : Integrable r (μ : Measure Ω))
    (hi2 : Integrable (fun x => r x ^ 2) (μ : Measure Ω))
    (hmean : (∫ x, r x ∂(μ : Measure Ω)) = 1)
    (c : ℝ) (hc : 0 < c)
    (hsecond : (∫ x, r x ^ 2 ∂(μ : Measure Ω)) ≤ c ^ 2) :
    1 / c ≤ ∫ x, Real.sqrt (r x) ∂(μ : Measure Ω) := by
  have hsqrt := integrable_sqrt_density μ r hr hr0 hi
  have hpoly : Integrable (fun x =>
      (3 * c ^ 2 * r x - r x ^ 2) / (2 * c ^ 3)) (μ : Measure Ω) :=
    ((hi.const_mul (3 * c ^ 2)).sub hi2).div_const (2 * c ^ 3)
  have hl := integral_mono hpoly hsqrt (fun x => sqrt_lower_quadratic (r x) c (hr0 x) hc)
  rw [integral_div, integral_sub (hi.const_mul (3 * c ^ 2)) hi2,
    integral_const_mul, hmean] at hl
  have hscaled : c ^ 2 ≤ (∫ x, Real.sqrt (r x) ∂(μ : Measure Ω)) * c ^ 3 := by
    have hmul := (div_le_iff₀ (by positivity : 0 < 2 * c ^ 3)).mp hl
    nlinarith
  have hmul : c ^ 2 * 1 ≤ c ^ 2 * ((∫ x, Real.sqrt (r x) ∂(μ : Measure Ω)) * c) := by
    nlinarith [hscaled]
  have hone : 1 ≤ (∫ x, Real.sqrt (r x) ∂(μ : Measure Ω)) * c := by
    by_contra hn
    have ht := mul_lt_mul_of_pos_left (lt_of_not_ge hn) (sq_pos_of_pos hc)
    exact (not_lt_of_ge hmul) ht
  exact (div_le_iff₀ hc).mpr hone

/-- [The unhalved squared Hellinger density discrepancy from density one equals two minus twice the mean square root](goal). Use [a probability law](hyp:μ), [a measurable nonnegative density function](hyp:r,hr,hr0), [its integrability](hyp:hi), and [its mean-one normalization](hyp:hmean). -/
lemma hellinger_density_one_eq (μ : ProbabilityMeasure Ω) (r : Ω → ℝ)
    (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x)
    (hi : Integrable r (μ : Measure Ω))
    (hmean : (∫ x, r x ∂(μ : Measure Ω)) = 1) :
    Causalean.Stat.hellingerSqDensity (μ : Measure Ω) (fun _ => 1) r =
      2 - 2 * ∫ x, Real.sqrt (r x) ∂(μ : Measure Ω) := by
  have hsqrt := integrable_sqrt_density μ r hr hr0 hi
  have hpoint (x : Ω) : (Real.sqrt (1 : ℝ) - Real.sqrt (r x)) ^ 2 =
      (1 + r x) - 2 * Real.sqrt (r x) := by
    simp only [Real.sqrt_one]
    nlinarith [Real.sq_sqrt (hr0 x)]
  unfold Causalean.Stat.hellingerSqDensity
  simp_rw [hpoint]
  have hsum : Integrable (fun x => 1 + r x) (μ : Measure Ω) :=
    (integrable_const (1 : ℝ)).add hi
  have htwo : Integrable (fun x => 2 * Real.sqrt (r x)) (μ : Measure Ω) :=
    hsqrt.const_mul 2
  have hadd : (∫ x, 1 + r x ∂(μ : Measure Ω)) =
      (∫ _x : Ω, (1 : ℝ) ∂(μ : Measure Ω)) + ∫ x, r x ∂(μ : Measure Ω) := by
    simpa only [Pi.add_apply] using integral_add (integrable_const (1 : ℝ)) hi
  rw [integral_sub hsum htwo, hadd, integral_const_mul, hmean]
  norm_num

/-- [The unhalved squared Hellinger density discrepancy is at most the exponent bound B](goal). Use [a probability law](hyp:μ), [a measurable nonnegative density](hyp:r,hr,hr0), [integrability of its first and second powers](hyp:hi,hi2), [mean-one normalization](hyp:hmean), and [a real exponent with second moment at most exp(B)](hyp:B,hsecond). -/
theorem hellinger_density_le_of_second_moment_exp
    (μ : ProbabilityMeasure Ω) (r : Ω → ℝ) (hr : Measurable r)
    (hr0 : ∀ x, 0 ≤ r x) (hi : Integrable r (μ : Measure Ω))
    (hi2 : Integrable (fun x => r x ^ 2) (μ : Measure Ω))
    (hmean : (∫ x, r x ∂(μ : Measure Ω)) = 1) (B : ℝ)
    (hsecond : (∫ x, r x ^ 2 ∂(μ : Measure Ω)) ≤ Real.exp B) :
    Causalean.Stat.hellingerSqDensity (μ : Measure Ω) (fun _ => 1) r ≤ B := by
  have hc : 0 < Real.exp (B / 2) := Real.exp_pos _
  have hc2 : Real.exp (B / 2) ^ 2 = Real.exp B := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hm : (∫ x, r x ^ 2 ∂(μ : Measure Ω)) ≤ Real.exp (B / 2) ^ 2 := by
    rw [hc2]
    exact hsecond
  have ha := integral_sqrt_ge_inv_of_second_moment μ r hr hr0 hi hi2 hmean
    (Real.exp (B / 2)) hc hm
  have he : Real.exp (-B / 2) = 1 / Real.exp (B / 2) := by
    rw [show -B / 2 = -(B / 2) by ring, Real.exp_neg, one_div]
  have haff : Real.exp (-B / 2) ≤ ∫ x, Real.sqrt (r x) ∂(μ : Measure Ω) := by
    rw [he]
    exact ha
  rw [hellinger_density_one_eq μ r hr hr0 hi hmean]
  have hexp := Real.add_one_le_exp (-B / 2)
  nlinarith

end Papers.GeneralFunctional.HellingerMomentComponents
