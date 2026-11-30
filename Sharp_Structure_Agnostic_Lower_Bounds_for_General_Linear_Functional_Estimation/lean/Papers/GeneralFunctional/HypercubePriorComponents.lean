module
public import Papers.GeneralFunctional.HypercubeGramComponents

public section
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.HypercubePriorComponents
variable {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]

/-- Assume [`p` is a density representative of `P` relative to `μ`](hyp:hp). Then [The baseline density is positive almost everywhere under its own probability law](goal). -/
lemma baseline_density_positive_ae (μ : Measure Ω) (P : ProbabilityMeasure Ω)
    (p : Ω → ℝ) (hp : DensityRepresentative μ P p) :
    ∀ᵐ x ∂(P : Measure Ω), 0 < p x := by
  rw [← hp.2.2, ae_withDensity_iff hp.1.ennreal_ofReal]
  exact Filter.Eventually.of_forall fun x hx =>
    lt_of_le_of_ne (hp.2.1 x) (fun hz => hx (by simp [← hz]))

/-- Assume [a nonnegative measurable density representing the probability law (`DensityRepresentative μ P p`)](hyp:hp), and [the almost-everywhere identities `∀ᵐ x ∂μ, p x = ∫ a, q a x ∂(ρ : Measure Θ)`](hyp:hcenter). Then [The prior average likelihood ratio equals one almost everywhere under the base law](goal).

The conclusion in notation is `∀ᵐ (x : Ω) ∂↑P, ∫ (a : Θ), q a x / p x ∂↑ρ = 1`. -/
lemma prior_likelihood_mean_one (μ : Measure Ω) (P : ProbabilityMeasure Ω)
    (ρ : ProbabilityMeasure Θ) (p : Ω → ℝ) (q : Θ → Ω → ℝ)
    (hp : DensityRepresentative μ P p)
    (hcenter : ∀ᵐ x ∂μ, p x = ∫ a, q a x ∂(ρ : Measure Θ)) :
    ∀ᵐ x ∂(P : Measure Ω),
      (∫ a, q a x / p x ∂(ρ : Measure Θ)) = 1 := by
  have hac : (P : Measure Ω) ≪ μ := by
    rw [← hp.2.2]
    exact withDensity_absolutelyContinuous _ _
  filter_upwards [hac.ae_le hcenter, baseline_density_positive_ae μ P p hp] with x hx hpx
  rw [integral_div, ← hx, div_self (ne_of_gt hpx)]

/-- Assume [measurable nonnegative density representation of the probability law (`DensityRepresentative μ P p`)](hyp:hp); [the almost-everywhere identities `∀ᵐ (x : Ω) ∂μ, p x = ∫ (a : Θ), q a x ∂↑ρ`](hyp:hcenter). Then [The prior average of the centered likelihood is zero almost everywhere under the baseline law](goal).

In notation: `∀ᵐ (x : Ω) ∂↑P, ∫ (a : Θ), q a x / p x - 1 ∂↑ρ = 0`. -/
lemma prior_centered_likelihood_mean_zero (μ : Measure Ω) (P : ProbabilityMeasure Ω)
    (ρ : ProbabilityMeasure Θ) (p : Ω → ℝ) (q : Θ → Ω → ℝ)
    (hp : DensityRepresentative μ P p)
    (hcenter : ∀ᵐ x ∂μ, p x = ∫ a, q a x ∂(ρ : Measure Θ)) :
    ∀ᵐ x ∂(P : Measure Ω),
      (∫ a, (q a x / p x - 1) ∂(ρ : Measure Θ)) = 0 := by
  filter_upwards [prior_likelihood_mean_one μ P ρ p q hp hcenter] with x hx
  have hi : Integrable (fun a => q a x / p x) (ρ : Measure Θ) := by
    by_contra hn
    rw [integral_undef hn] at hx
    norm_num at hx
  rw [integral_sub hi (integrable_const (1 : ℝ)), hx]
  simp

end Papers.GeneralFunctional.HypercubePriorComponents
