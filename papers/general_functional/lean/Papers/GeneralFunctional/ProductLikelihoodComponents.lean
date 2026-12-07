module
public import Papers.GeneralFunctional.DensityLikelihoodComponents
public import Papers.GeneralFunctional.MixtureDensityComponents
public import Mathlib.MeasureTheory.Integral.Pi

public section
open MeasureTheory
open scoped ENNReal BigOperators
namespace Papers.GeneralFunctional.ProductLikelihoodComponents
variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, MeasurableSpace (E i)]

/-- With [the function `P, Q` with input and output type `(i : ι) → ProbabilityMeasure (E i)`](hyp:P,Q); [the function `r` with input and output type `(i : ι) → E i → ℝ`](hyp:r); [for every `(i : ι)`, measurability of `(r i)`](hyp:hr); [for every `(i : ι) (x : E i)`, nonnegativity of `r i x`](hyp:hr0); [for every `(i : ι)`, the equality `↑(Q i) = (↑(P i)).withDensity fun x => ENNReal.ofReal (r i x)`](hyp:hQ), [Likelihoods multiply for finite dependent products, including an empty
index set. Each factor is the likelihood of its actual probability law](goal). -/
theorem product_likelihood_density
    (P Q : ∀ i, ProbabilityMeasure (E i))
    (r : ∀ i, E i → ℝ) (hr : ∀ i, Measurable (r i))
    (hr0 : ∀ i x, 0 ≤ r i x)
    (hQ : ∀ i, (Q i : Measure (E i)) =
      (P i : Measure (E i)).withDensity (fun x => ENNReal.ofReal (r i x))) :
    Measure.pi (fun i => (Q i : Measure (E i))) =
      (Measure.pi (fun i => (P i : Measure (E i)))).withDensity
        (fun x => ENNReal.ofReal (∏ i, r i (x i))) := by
  classical
  have hi : ∀ i, Integrable (r i) (P i : Measure (E i)) := fun i =>
    (DensityLikelihoodComponents.likelihood_integrable_normalized
      (P i) (Q i) (r i) (hr i) (hr0 i) (hQ i)).1
  have hip : Integrable (fun x : ∀ i, E i => ∏ i, r i (x i))
      (Measure.pi (fun i => (P i : Measure (E i)))) := Integrable.fintype_prod_dep hi
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hip.restrict
      (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => hr0 i (x i)),
    Measure.restrict_pi_pi, integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hr0 i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [hQ i, withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal (hi i).restrict
    (Filter.Eventually.of_forall (hr0 i))

/-- Assume [a probability-law family indexed by the population](hyp:P,Q); [a real-valued density family indexed by the population](hyp:r); [for every `s`, `(r s)` is measurable](hyp:hr); [for every `s x`, `r s x` is nonnegative](hyp:hr0); [for every `s`, `(Q s : Measure (Ω s))` equals `(P s : Measure (Ω s)).withDensity (fun x => ENNReal.ofReal (r s x))`](hyp:hQ). Then [The full heterogeneous experiment multiplies likelihoods over every observation before the parameter is mixed. All sample counts may be zero](goal). -/
theorem independent_samples_likelihood_density
    {S : ℕ} {Ω : Fin S → Type*} [∀ s, MeasurableSpace (Ω s)]
    (P Q : ∀ s, ProbabilityMeasure (Ω s))
    (r : ∀ s, Ω s → ℝ) (hr : ∀ s, Measurable (r s))
    (hr0 : ∀ s x, 0 ≤ r s x)
    (hQ : ∀ s, (Q s : Measure (Ω s)) =
      (P s : Measure (Ω s)).withDensity (fun x => ENNReal.ofReal (r s x)))
    (n : Fin S → ℕ) :
    independentSamples n (fun s => (Q s : Measure (Ω s))) =
      (independentSamples n (fun s => (P s : Measure (Ω s)))).withDensity
        (fun x => ENNReal.ofReal (∏ s, ∏ i : Fin (n s), r s (x s i))) := by
  classical
  let Pn : ∀ s, ProbabilityMeasure (Fin (n s) → Ω s) := fun s =>
    ⟨Measure.pi (fun _ : Fin (n s) => (P s : Measure (Ω s))), inferInstance⟩
  let Qn : ∀ s, ProbabilityMeasure (Fin (n s) → Ω s) := fun s =>
    ⟨Measure.pi (fun _ : Fin (n s) => (Q s : Measure (Ω s))), inferInstance⟩
  let Rn : ∀ s, (Fin (n s) → Ω s) → ℝ := fun s x => ∏ i, r s (x i)
  have hmeas : ∀ s, Measurable (Rn s) := fun s =>
    Finset.measurable_prod _ fun i _ => (hr s).comp (measurable_pi_apply i)
  have hnonneg : ∀ s x, 0 ≤ Rn s x := fun s x =>
    Finset.prod_nonneg fun i _ => hr0 s (x i)
  have hrep : ∀ s, (Qn s : Measure (Fin (n s) → Ω s)) =
      (Pn s : Measure (Fin (n s) → Ω s)).withDensity
        (fun x => ENNReal.ofReal (Rn s x)) := fun s =>
    product_likelihood_density (fun _ => P s) (fun _ => Q s)
      (fun _ => r s) (fun _ => hr s) (fun _ => hr0 s) (fun _ => hQ s)
  exact product_likelihood_density Pn Qn Rn hmeas hnonneg hrep

/-- Assume [the function `r` with domain and codomain `Θ → (s : Fin S) → Ω s → ℝ`](hyp:r); [the quantified measurability requirements `∀ (s : Fin S), Measurable fun ax => r ax.1 s ax.2`](hyp:hr). Then [The finite product likelihood is jointly measurable in its parameter and full sample](goal).

In notation: `Measurable fun ax => ∏ s, ∏ i, r ax.1 s (ax.2 s i)`. -/
lemma joint_sample_likelihood_measurable
    {Θ : Type*} [MeasurableSpace Θ]
    {S : ℕ} {Ω : Fin S → Type*} [∀ s, MeasurableSpace (Ω s)]
    (r : Θ → ∀ s, Ω s → ℝ)
    (hr : ∀ s, Measurable (fun ax : Θ × Ω s => r ax.1 s ax.2))
    (n : Fin S → ℕ) :
    Measurable (fun ax : Θ × (∀ s, Fin (n s) → Ω s) =>
      ∏ s, ∏ i : Fin (n s), r ax.1 s (ax.2 s i)) := by
  classical
  apply Finset.measurable_prod
  intro s _
  apply Finset.measurable_prod
  intro i _
  exact (hr s).comp (measurable_fst.prodMk
    ((measurable_pi_apply i).comp ((measurable_pi_apply s).comp measurable_snd)))

/-- Assume [the indexed family `P : ∀ s, ProbabilityMeasure (Ω s)`](hyp:P), and [the function `Q` with type `Θ → ∀ s, ProbabilityMeasure (Ω s)`](hyp:Q), and [the function `r` with type `Θ → ∀ s, Ω s → ℝ`](hyp:r), and [the quantified identities and implications `∀ s, Measurable (fun ax : Θ × Ω s => r ax.1 s ax.2)`](hyp:hr), and [the quantified bounds and implications `∀ a s x, 0 ≤ r a s x`](hyp:hr0), and [the indexed family `hQ : ∀ a s, (Q a s : Measure (Ω s)) = (P s : Measure (Ω s)).withDensity (fun x => ENNReal.ofReal (r a s x))`](hyp:hQ). Then [The actual prior mixture of the full independent experiment has the
prior-averaged full-sample likelihood](goal).

The conclusion in notation is `(π.bind fun a => independentSamples n fun s => ↑(Q a s)) = (independentSamples n fun s => ↑(P s)).withDensity fun x => ∫⁻ (a : Θ), ENNReal.ofReal (∏ s, ∏ i, r a s (x s i)) ∂π`. -/
theorem mixture_independent_samples_density
    {Θ : Type*} [MeasurableSpace Θ] (π : Measure Θ) [SFinite π]
    {S : ℕ} {Ω : Fin S → Type*} [∀ s, MeasurableSpace (Ω s)]
    (P : ∀ s, ProbabilityMeasure (Ω s))
    (Q : Θ → ∀ s, ProbabilityMeasure (Ω s))
    (r : Θ → ∀ s, Ω s → ℝ)
    (hr : ∀ s, Measurable (fun ax : Θ × Ω s => r ax.1 s ax.2))
    (hr0 : ∀ a s x, 0 ≤ r a s x)
    (hQ : ∀ a s, (Q a s : Measure (Ω s)) =
      (P s : Measure (Ω s)).withDensity (fun x => ENNReal.ofReal (r a s x)))
    (n : Fin S → ℕ) :
    π.bind (fun a => independentSamples n (fun s => (Q a s : Measure (Ω s)))) =
      (independentSamples n (fun s => (P s : Measure (Ω s)))).withDensity
        (fun x => ∫⁻ a, ENNReal.ofReal (∏ s, ∏ i : Fin (n s), r a s (x s i)) ∂π) := by
  have heq : (fun a => independentSamples n (fun s => (Q a s : Measure (Ω s)))) =
      (fun a => (independentSamples n (fun s => (P s : Measure (Ω s)))).withDensity
        (fun x => ENNReal.ofReal (∏ s, ∏ i : Fin (n s), r a s (x s i)))) := by
    funext a
    apply independent_samples_likelihood_density P (Q a) (r a) _ (hr0 a) (hQ a) n
    intro s
    exact (hr s).comp (measurable_const.prodMk measurable_id)
  let : IsProbabilityMeasure (independentSamples n (fun s => (P s : Measure (Ω s)))) := by
    unfold independentSamples
    infer_instance
  rw [heq]
  exact MixtureDensityComponents.mixture_withDensity_eq π _ _
    (joint_sample_likelihood_measurable r hr n).ennreal_ofReal

end Papers.GeneralFunctional.ProductLikelihoodComponents
