module
public import Papers.GeneralFunctional.Helpers.TestingModel
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

public section
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.DensityLikelihoodComponents
variable {Ω : Type*} [MeasurableSpace Ω]

/-- With [measurability of `p`](hyp:hp); [measurability of `q`](hyp:hq); [finiteness of `∫⁻ (x : Ω), extendedChiSquareIntegrand (p x) (q x) ∂μ`](hyp:hf), [Finite extended chi-square excludes alternative mass where the baseline
density vanishes. This also applies with the reference measure restricted to a cell](goal). -/
lemma finite_chi_square_zero_support (μ : Measure Ω) (p q : Ω → ℝ)
    (hp : Measurable p) (hq : Measurable q)
    (hf : (∫⁻ x, extendedChiSquareIntegrand (p x) (q x) ∂μ) ≠ ∞) :
    ∀ᵐ x ∂μ, p x = 0 → q x = 0 := by
  have hm : Measurable (fun x => extendedChiSquareIntegrand (p x) (q x)) := by
    unfold extendedChiSquareIntegrand
    exact _root_.Measurable.ite (by simpa only [Set.preimage, Set.mem_singleton_iff] using hp (measurableSet_singleton 0))
      (_root_.Measurable.ite (by simpa only [Set.preimage, Set.mem_singleton_iff] using hq (measurableSet_singleton 0))
        measurable_const measurable_const)
      (((hq.sub hp).pow_const 2).div hp).ennreal_ofReal
  filter_upwards [ae_lt_top hm hf] with x hx hz
  by_contra hqz
  simp [extendedChiSquareIntegrand, hz, hqz] at hx

/-- Assume [`r` is measurable](hyp:hr); [for every `x`, `r x` is nonnegative](hyp:hr0); [`(Q : Measure Ω)` equals `(P : Measure Ω).withDensity (fun x => ENNReal.ofReal (r x))`](hyp:hQ). Then [A nonnegative measurable density relating probability measures has unit integral and is integrable; normalization is derived from the actual laws](goal). -/
lemma likelihood_integrable_normalized
    (P Q : ProbabilityMeasure Ω) (r : Ω → ℝ)
    (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x)
    (hQ : (Q : Measure Ω) = (P : Measure Ω).withDensity (fun x => ENNReal.ofReal (r x))) :
    Integrable r (P : Measure Ω) ∧ (∫ x, r x ∂(P : Measure Ω)) = 1 := by
  have hmass : (∫⁻ x, ENNReal.ofReal (r x) ∂(P : Measure Ω)) = 1 := by
    have h := congrArg (fun ν : Measure Ω => ν Set.univ) hQ
    simpa [withDensity_apply _ MeasurableSet.univ] using h.symm
  have hnonneg : 0 ≤ᵐ[(P : Measure Ω)] r := Filter.Eventually.of_forall hr0
  refine ⟨⟨hr.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnonneg).mpr ?_⟩, ?_⟩
  · rw [hmass]
    exact ENNReal.one_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnonneg hr.aestronglyMeasurable, hmass]
    simp

/-- Assume [a nonnegative measurable density representing the probability law (`DensityRepresentative μ P p`)](hyp:hp), and [a nonnegative measurable density representing the probability law (`DensityRepresentative μ Q q`)](hyp:hq), and [the almost-everywhere identities `∀ᵐ x ∂μ, p x = 0 → q x = 0`](hyp:hzero). Then [The ordinary ratio is a likelihood even when the baseline density has
zeros, provided the alternative also vanishes there almost everywhere](goal).

The conclusion in notation is `↑Q = (↑P).withDensity fun x => ENNReal.ofReal (q x / p x)`. -/
lemma density_ratio_represents_law
    (μ : Measure Ω) (P Q : ProbabilityMeasure Ω) (p q : Ω → ℝ)
    (hp : DensityRepresentative μ P p) (hq : DensityRepresentative μ Q q)
    (hzero : ∀ᵐ x ∂μ, p x = 0 → q x = 0) :
    (Q : Measure Ω) = (P : Measure Ω).withDensity
      (fun x => ENNReal.ofReal (q x / p x)) := by
  have hratio : Measurable (fun x => q x / p x) := hq.1.div hp.1
  rw [← hp.2.2, ← hq.2.2,
    ← withDensity_mul μ hp.1.ennreal_ofReal hratio.ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [hzero] with x hx
  change ENNReal.ofReal (q x) = ENNReal.ofReal (p x) * ENNReal.ofReal (q x / p x)
  rw [← ENNReal.ofReal_mul (hp.2.1 x)]
  congr 1
  by_cases hz : p x = 0
  · simp [hz, hx hz]
  · field_simp

/-- Assume [measurable nonnegative density representation of the probability law (`DensityRepresentative μ P p`)](hyp:hp); [measurable nonnegative density representation of the probability law (`DensityRepresentative μ Q q`)](hyp:hq); [nonvanishing `∫⁻ (x : Ω), extendedChiSquareIntegrand (p x) (q x) ∂μ ≠ ⊤`](hyp:hf). Then [Finite extended divergence produces the actual normalized likelihood;
no positivity assumption on the baseline density is needed](goal).

In notation: `(Measurable fun x => q x / p x) ∧ (∀ (x : Ω), 0 ≤ q x / p x) ∧ Integrable (fun x => q x / p x) ↑P ∧ ∫ (x : Ω), q x / p x ∂↑P = 1 ∧ ↑Q = (↑P).withDensity fun x => ENNReal.ofReal (q x / p x)`. -/
theorem density_ratio_of_finite_chi_square
    (μ : Measure Ω) (P Q : ProbabilityMeasure Ω) (p q : Ω → ℝ)
    (hp : DensityRepresentative μ P p) (hq : DensityRepresentative μ Q q)
    (hf : (∫⁻ x, extendedChiSquareIntegrand (p x) (q x) ∂μ) ≠ ∞) :
    Measurable (fun x => q x / p x) ∧
    (∀ x, 0 ≤ q x / p x) ∧
    Integrable (fun x => q x / p x) (P : Measure Ω) ∧
    (∫ x, q x / p x ∂(P : Measure Ω)) = 1 ∧
    (Q : Measure Ω) = (P : Measure Ω).withDensity
      (fun x => ENNReal.ofReal (q x / p x)) := by
  have hr := hq.1.div hp.1
  have hr0 : ∀ x, 0 ≤ q x / p x := fun x => div_nonneg (hq.2.1 x) (hp.2.1 x)
  have hrep := density_ratio_represents_law μ P Q p q hp hq
    (finite_chi_square_zero_support μ p q hp.1 hq.1 hf)
  have hn := likelihood_integrable_normalized P Q (fun x => q x / p x) hr hr0 hrep
  exact ⟨hr, hr0, hn.1, hn.2, hrep⟩

/-- Assume [`p` is a density representative of `P` relative to `μ`](hyp:hp); [`q` is a density representative of `Q` relative to `μ`](hyp:hq); [for almost every `x ∂μ`, `p x` equals `0` implies `q x` equals `0`](hyp:hzero). Then [The extended density divergence is the likelihood-ratio chi-square integral, including the baseline-zero case](goal). -/
lemma chi_square_likelihood_identity
    (μ : Measure Ω) (P Q : ProbabilityMeasure Ω) (p q : Ω → ℝ)
    (hp : DensityRepresentative μ P p) (hq : DensityRepresentative μ Q q)
    (hzero : ∀ᵐ x ∂μ, p x = 0 → q x = 0) :
    (∫⁻ x, ENNReal.ofReal ((q x / p x - 1) ^ 2) ∂(P : Measure Ω)) =
      ∫⁻ x, extendedChiSquareIntegrand (p x) (q x) ∂μ := by
  have hr : Measurable (fun x => ENNReal.ofReal ((q x / p x - 1) ^ 2)) :=
    (((hq.1.div hp.1).sub measurable_const).pow_const 2).ennreal_ofReal
  rw [← hp.2.2, lintegral_withDensity_eq_lintegral_mul μ hp.1.ennreal_ofReal hr]
  apply lintegral_congr_ae
  filter_upwards [hzero] with x hx
  dsimp only [Pi.mul_apply]
  by_cases hz : p x = 0
  · simp [extendedChiSquareIntegrand, hz, hx hz]
  · rw [extendedChiSquareIntegrand, if_neg hz, ← ENNReal.ofReal_mul (hp.2.1 x)]
    congr 1
    field_simp

/-- Assume [measurable nonnegative density representation of the probability law (`DensityRepresentative μ P p`)](hyp:hp); [measurable nonnegative density representation of the probability law (`DensityRepresentative μ Q q`)](hyp:hq); [nonvanishing `∫⁻ (x : Ω), extendedChiSquareIntegrand (p x) (q x) ∂μ ≠ ⊤`](hyp:hf). Then [Finite extended chi-square gives the actual likelihood a finite second
moment](goal). The bound uses the centered ratio and a constant envelope.

In notation: `Integrable (fun x => (q x / p x) ^ 2) ↑P`. -/
theorem likelihood_square_integrable_of_finite_chi_square
    (μ : Measure Ω) (P Q : ProbabilityMeasure Ω) (p q : Ω → ℝ)
    (hp : DensityRepresentative μ P p) (hq : DensityRepresentative μ Q q)
    (hf : (∫⁻ x, extendedChiSquareIntegrand (p x) (q x) ∂μ) ≠ ∞) :
    Integrable (fun x => (q x / p x) ^ 2) (P : Measure Ω) := by
  have hr : Measurable (fun x => q x / p x) := hq.1.div hp.1
  have hid := chi_square_likelihood_identity μ P Q p q hp hq
    (finite_chi_square_zero_support μ p q hp.1 hq.1 hf)
  have hc : Integrable (fun x => (q x / p x - 1) ^ 2) (P : Measure Ω) := by
    refine ⟨(hr.sub measurable_const).pow_const 2 |>.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => sq_nonneg _)).mpr ?_⟩
    rw [hid]
    exact lt_top_iff_ne_top.mpr hf
  apply ((hc.add (integrable_const (1 : ℝ))).const_mul 2).mono'
    (hr.pow_const 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change (q x / p x) ^ 2 ≤ 2 * ((q x / p x - 1) ^ 2 + 1)
    nlinarith [sq_nonneg (q x / p x - 2)]

end Papers.GeneralFunctional.DensityLikelihoodComponents
