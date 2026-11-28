module
public import Papers.CateLrNov22.Prior.Helpers.ProcessDefinitions
public import Causalean.Stat.EmpiricalProcess.Countable.ScalarSigns
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-! Exact Boolean sign moments and Jensen's inequality for spectral scores. -/

@[expose] public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
noncomputable section

/-- For [a sample size N](hyp:N), the [sign law](goal) is the uniform probability
distribution over all Boolean sign vectors of length N. -/
def spectralSignLaw (N : ℕ) : Measure (Fin N → Bool) :=
  (PMF.uniformOfFintype (Fin N → Bool)).toMeasure

/-- For [a sample size N](hyp:N), [the uniform law on Boolean sign vectors of
length N is a probability measure](goal). -/
instance spectralSignLaw_probability (N : ℕ) : IsProbabilityMeasure (spectralSignLaw N) := by
  unfold spectralSignLaw
  infer_instance

/-- [Every Boolean sign vector of length N has probability one divided by two
to the power N under the uniform sign law](goal). -/
lemma spectralSignLaw_singleton (N : ℕ) (eps : Fin N → Bool) :
    spectralSignLaw N {eps} = ((2 : ℝ≥0∞)^N)⁻¹ := by
  rw [spectralSignLaw, PMF.toMeasure_apply_singleton _ eps (measurableSet_singleton eps)]
  simp [PMF.uniformOfFintype_apply, Fintype.card_fun]

/-- For [an extended nonnegative function of Boolean sign vectors of length N](hyp:F),
[its expectation under the uniform sign law equals the sum of its values over all
sign vectors divided by two to the power N](goal). -/
lemma spectralSignLaw_lintegral (N : ℕ) (F : (Fin N → Bool) → ℝ≥0∞) :
    (∫⁻ eps, F eps ∂spectralSignLaw N) = ∑ eps, F eps / (2 : ℝ≥0∞)^N := by
  rw [lintegral_fintype]
  simp only [spectralSignLaw_singleton, div_eq_mul_inv, mul_comm]

/-- For any N real coefficients, [the uniform average over Boolean sign vectors
of the squared normalized signed sum equals the sum of squared coefficients
divided by N squared](goal). Inverse powers of zero are interpreted as zero. -/
lemma spectral_sign_second_moment (N : ℕ) (a : Fin N → ℝ) :
    (∑ eps : Fin N → Bool, ((N : ℝ)⁻¹ * ∑ i, sign (eps i)*a i)^2) /
      (2 : ℝ)^N = ((N : ℝ)⁻¹)^2 * ∑ i, a i^2 := by
  simp_rw [mul_pow]
  rw [← Finset.mul_sum]
  have h := (Causalean.Stat.EmpiricalProcess.Countable.signSum_moments N a).1
  change (N : ℝ)⁻¹^2 * (∑ eps : Fin N → Bool,
    (∑ i, (if eps i then (1 : ℝ) else -1)*a i)^2) / (2 : ℝ)^N = _
  rw [h]
  field_simp

/-- For any N real coefficients, [the expected square of their normalized signed
sum under the uniform sign law equals the sum of squared coefficients divided
by N squared, as an extended nonnegative value](goal). Inverse powers of zero are interpreted as zero. -/
lemma spectral_sign_lintegral_second_moment (N : ℕ) (a : Fin N → ℝ) :
    (∫⁻ eps, ENNReal.ofReal (((N : ℝ)⁻¹ * ∑ i, sign (eps i)*a i)^2)
      ∂spectralSignLaw N) = ENNReal.ofReal (((N : ℝ)⁻¹)^2 * ∑ i, a i^2) := by
  rw [spectralSignLaw_lintegral]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
    show (2 : ℝ≥0∞)^N = ENNReal.ofReal ((2 : ℝ)^N) by simp,
    ← ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < 2^N),
    ← ENNReal.ofReal_mul (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  exact congrArg ENNReal.ofReal (by simpa [div_eq_mul_inv] using spectral_sign_second_moment N a)

variable {X : Type*} [MeasurableSpace X]

/-- Under a probability law, if [a real function is measurable](hyp:hm) and
[square-integrable](hyp:hphi), then [the expected squared normalized signed average
over N independent observations and uniform Boolean signs equals its population
second moment divided by N](goal). At sample size zero, both sides are zero. -/
lemma spectral_iid_second_moment (P : Measure X) [IsProbabilityMeasure P]
    (phi : X → ℝ) (hm : Measurable phi) (hphi : MemLp phi 2 P) (N : ℕ) :
    (∫⁻ s : Fin N → X, ∫⁻ eps,
      ENNReal.ofReal (((N : ℝ)⁻¹ * ∑ i, sign (eps i)*phi (s i))^2)
        ∂spectralSignLaw N ∂sampleLaw P N) =
      ENNReal.ofReal ((N : ℝ)⁻¹ * ∫ x, phi x^2 ∂P) := by
  simp_rw [spectral_sign_lintegral_second_moment]
  have hi (i : Fin N) : Integrable (fun s : Fin N → X => phi (s i)^2)
      (sampleLaw P N) := integrable_comp_eval (μ := fun _ : Fin N => P)
        (i := i) hphi.integrable_sq
  have hint := ofReal_integral_eq_lintegral_ofReal
    ((integrable_finsetSum Finset.univ (fun i _ => hi i)).const_mul ((N : ℝ)⁻¹^2))
    (Filter.Eventually.of_forall (fun s =>
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun i _ => sq_nonneg _))))
  rw [← hint, integral_const_mul,
    integral_finsetSum Finset.univ (fun i _ => hi i)]
  have he (i : Fin N) : (∫ s : Fin N → X, phi (s i)^2 ∂sampleLaw P N) =
      ∫ x, phi x^2 ∂P := integral_comp_eval (μ := fun _ : Fin N => P)
        (i := i) (hm.pow_const 2).aestronglyMeasurable
  simp_rw [he]
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases hz : N = 0
  · simp [hz]
  · have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hz
    field_simp

/-- Given [a covariate space](hyp:X), [spectral weights](hyp:a), [functions on that space](hyp:phi),
[a sample size N](hyp:N), [N observations](hyp:s), and [N Boolean signs](hyp:eps),
the [spectral score](goal) is the infinite sum of the nonnegative parts of the weights
times the squared normalized signed sample averages of the corresponding functions,
with values in the extended nonnegative reals. -/
def spectralScore (a : ℕ → ℝ) (phi : ℕ → X → ℝ) (N : ℕ)
    (s : Fin N → X) (eps : Fin N → Bool) : ℝ≥0∞ :=
  ∑' j, ENNReal.ofReal (a j * ((N : ℝ)⁻¹ * ∑ i, sign (eps i)*phi j (s i))^2)

/-- If [each function in the spectral family is measurable](hyp:hm), then
[the spectral score is jointly measurable in the observations and Boolean signs](goal). -/
@[fun_prop] lemma spectralScore_measurable (a : ℕ → ℝ) (phi : ℕ → X → ℝ)
    (hm : ∀ j, Measurable (phi j)) (N : ℕ) :
    Measurable (fun z : (Fin N → X) × (Fin N → Bool) => spectralScore a phi N z.1 z.2) := by
  unfold spectralScore
  fun_prop

/-- Under a probability law, if [the spectral weights are nonnegative](hyp:ha),
[each function is measurable](hyp:hm), [each is square-integrable](hyp:hp), and
[each has population second moment at most one](hyp:hu), then [the expected spectral
score over N independent observations and uniform Boolean signs is at most the
sum of the weights divided by N, in the extended nonnegative reals](goal).
The reciprocal of zero is interpreted as zero. -/
lemma spectralScore_moment_le (P : Measure X) [IsProbabilityMeasure P]
    (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (phi : ℕ → X → ℝ)
    (hm : ∀ j, Measurable (phi j)) (hp : ∀ j, MemLp (phi j) 2 P)
    (hu : ∀ j, (∫ x, phi j x^2 ∂P) ≤ 1) (N : ℕ) :
    (∫⁻ s : Fin N → X, ∫⁻ eps, spectralScore a phi N s eps
      ∂spectralSignLaw N ∂sampleLaw P N) ≤
      ENNReal.ofReal ((N : ℝ)⁻¹) * ∑' j, ENNReal.ofReal (a j) := by
  have hterm (j : ℕ) : Measurable
      (fun z : (Fin N → X) × (Fin N → Bool) => ENNReal.ofReal
        (a j * ((N : ℝ)⁻¹ * ∑ i, sign (z.2 i)*phi j (z.1 i))^2)) := by
    fun_prop
  unfold spectralScore
  have hinner (s : Fin N → X) := lintegral_tsum (μ := spectralSignLaw N)
    (fun j => ((hterm j).comp ((measurable_const (a := s)).prodMk measurable_id)).aemeasurable)
  dsimp only [Function.comp_def, id_eq] at hinner
  simp_rw [hinner]
  rw [lintegral_tsum (fun j => (hterm j).lintegral_prod_right'.aemeasurable)]
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro j
  simp_rw [ENNReal.ofReal_mul (ha j),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [spectral_iid_second_moment P (phi j) (hm j) (hp j)]
  calc
    _ ≤ ENNReal.ofReal (a j) * ENNReal.ofReal ((N : ℝ)⁻¹ * 1) := by
      gcongr
      exact hu j
    _ = _ := by simp [mul_comm]

/-- Under a probability law, for [an extended nonnegative function](hyp:F)
[that is measurable](hyp:hF),
[the expectation of its square root is at most the square root of its expectation](goal). -/
lemma spectral_lintegral_sqrt_le {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] (F : Z → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z^(1/2 : ℝ) ∂P) ≤ (∫⁻ z, F z ∂P)^(1/2 : ℝ) := by
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := P)
    (f := F) (g := fun _ => (1 : ℝ≥0∞)) hF.aemeasurable measurable_const.aemeasurable
    (p := (1/2 : ℝ)) (q := (1/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  simpa using h

/-- Under a probability law, if [the spectral weights are nonnegative](hyp:ha),
[each function is measurable](hyp:hm), [each is square-integrable](hyp:hp), and
[each has population second moment at most one](hyp:hu), then [the expectation of
the square root of twice the spectral score over N independent observations and
uniform Boolean signs is at most the square root of twice the sum of the weights
divided by N, in the extended nonnegative reals](goal). The reciprocal of zero is interpreted as zero. -/
lemma spectralScore_root_moment_le (P : Measure X) [IsProbabilityMeasure P]
    (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (phi : ℕ → X → ℝ)
    (hm : ∀ j, Measurable (phi j)) (hp : ∀ j, MemLp (phi j) 2 P)
    (hu : ∀ j, (∫ x, phi j x^2 ∂P) ≤ 1) (N : ℕ) :
    (∫⁻ s : Fin N → X, ∫⁻ eps, (ENNReal.ofReal 2 * spectralScore a phi N s eps)^(1/2 : ℝ)
      ∂spectralSignLaw N ∂sampleLaw P N) ≤
      (ENNReal.ofReal 2 * ENNReal.ofReal ((N : ℝ)⁻¹) *
        ∑' j, ENNReal.ofReal (a j))^(1/2 : ℝ) := by
  let mu := (sampleLaw P N).prod (spectralSignLaw N)
  haveI : IsProbabilityMeasure (sampleLaw P N) := by unfold sampleLaw; infer_instance
  have hF : Measurable (fun z : (Fin N → X) × (Fin N → Bool) =>
      ENNReal.ofReal 2 * spectralScore a phi N z.1 z.2) := by
    fun_prop
  have h := spectral_lintegral_sqrt_le mu _ hF
  rw [lintegral_prod _ (hF.pow_const (1/2 : ℝ)).aemeasurable,
    lintegral_prod _ hF.aemeasurable] at h
  apply h.trans
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [mul_assoc]
  exact mul_le_mul_right (spectralScore_moment_le P a ha phi hm hp hu N) _

end
end Papers.CateLrNov22.Prior
