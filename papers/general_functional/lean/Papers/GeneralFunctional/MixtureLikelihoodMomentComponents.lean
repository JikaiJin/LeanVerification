module
public import Papers.GeneralFunctional.FullSampleGramComponents
public import Papers.GeneralFunctional.MixtureMomentComponents

public section
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.MixtureLikelihoodMomentComponents
variable {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]

/-- Assume [measurability (`Measurable (Function.uncurry r)`)](hyp:hr); [the quantified bounds `∀ (a : Θ) (x : Ω), 0 ≤ r a x`](hyp:hr0); [the pointwise identities or nonvanishing requirements `∀ (a : Θ), ∫ (x : Ω), r a x ∂↑P = 1`](hyp:hmean). Then [Integrating the mixture density over the baseline probability law gives total mass one](goal).

In notation: `∫⁻ (x : Ω), ∫⁻ (a : Θ), ENNReal.ofReal (r a x) ∂↑ρ ∂↑P = 1`. -/
lemma mixture_density_mass_one (ρ : ProbabilityMeasure Θ) (P : ProbabilityMeasure Ω)
    (r : Θ → Ω → ℝ) (hr : Measurable (Function.uncurry r))
    (hr0 : ∀ a x, 0 ≤ r a x)
    (hmean : ∀ a, (∫ x, r a x ∂(P : Measure Ω)) = 1) :
    (∫⁻ x, (∫⁻ a, ENNReal.ofReal (r a x) ∂(ρ : Measure Θ)) ∂(P : Measure Ω)) = 1 := by
  have hi (a : Θ) : Integrable (r a) (P : Measure Ω) := by
    by_contra hn
    have h := hmean a
    rw [integral_undef hn] at h
    norm_num at h
  calc
    _ = ∫⁻ a, ∫⁻ x, ENNReal.ofReal (r a x) ∂(P : Measure Ω) ∂(ρ : Measure Θ) :=
      lintegral_lintegral_swap (hr.ennreal_ofReal.comp measurable_swap).aemeasurable
    _ = ∫⁻ _a : Θ, 1 ∂(ρ : Measure Θ) := by
      apply lintegral_congr
      intro a
      rw [← ofReal_integral_eq_lintegral_ofReal (hi a)
        (Filter.Eventually.of_forall (hr0 a)), hmean a, ENNReal.ofReal_one]
    _ = 1 := by simp

/-- Assume [measurability of `(Function.uncurry r)`](hyp:hr), and [the quantified bounds and implications `∀ a x, 0 ≤ r a x`](hyp:hr0), and [the quantified identities and implications `∀ a b, Integrable (fun x => r a x * r b x) (P : Measure Ω)`](hyp:hgram), and [integrability expressed by `Integrable (fun ab : Θ × Θ => ∫ x, r ab.1 x * r ab.2 x ∂(P : Measure Ω)) ((ρ : Measure Θ).prod (ρ : Measure Θ))`](hyp:hprior). Then [The extended-real second moment of the prior mixture likelihood equals the real prior-pair average of likelihood Gram integrals, embedded into the extended nonnegative reals](goal).

The conclusion in notation is `∫⁻ (x : Ω), (∫⁻ (a : Θ), ENNReal.ofReal (r a x) ∂↑ρ) ^ 2 ∂↑P = ENNReal.ofReal (∫ (ab : Θ × Θ), ∫ (x : Ω), r ab.1 x * r ab.2 x ∂↑P ∂(↑ρ).prod ↑ρ)`. -/
lemma mixture_second_moment_identity
    (ρ : ProbabilityMeasure Θ) (P : ProbabilityMeasure Ω)
    (r : Θ → Ω → ℝ) (hr : Measurable (Function.uncurry r))
    (hr0 : ∀ a x, 0 ≤ r a x)
    (hgram : ∀ a b, Integrable (fun x => r a x * r b x) (P : Measure Ω))
    (hprior : Integrable (fun ab : Θ × Θ => ∫ x, r ab.1 x * r ab.2 x ∂(P : Measure Ω))
      ((ρ : Measure Θ).prod (ρ : Measure Θ))) :
    (∫⁻ x, (∫⁻ a, ENNReal.ofReal (r a x) ∂(ρ : Measure Θ)) ^ 2 ∂(P : Measure Ω)) =
      ENNReal.ofReal (∫ ab : Θ × Θ, (∫ x, r ab.1 x * r ab.2 x ∂(P : Measure Ω))
        ∂(ρ : Measure Θ).prod (ρ : Measure Θ)) := by
  rw [MixtureMomentComponents.mixture_second_moment_lintegral
    (ρ : Measure Θ) (P : Measure Ω) (fun a x => ENNReal.ofReal (r a x)) hr.ennreal_ofReal]
  calc
    _ = ∫⁻ ab : Θ × Θ, ENNReal.ofReal (∫ x, r ab.1 x * r ab.2 x ∂(P : Measure Ω))
        ∂(ρ : Measure Θ).prod (ρ : Measure Θ) := by
      apply lintegral_congr
      intro ab
      calc
        _ = ∫⁻ x, ENNReal.ofReal (r ab.1 x * r ab.2 x) ∂(P : Measure Ω) := by
          apply lintegral_congr
          intro x
          exact (ENNReal.ofReal_mul (hr0 ab.1 x)).symm
        _ = _ := (ofReal_integral_eq_lintegral_ofReal (hgram ab.1 ab.2)
          (Filter.Eventually.of_forall fun x => mul_nonneg (hr0 ab.1 x) (hr0 ab.2 x))).symm
    _ = _ := (ofReal_integral_eq_lintegral_ofReal hprior
      (Filter.Eventually.of_forall fun ab => integral_nonneg fun x =>
        mul_nonneg (hr0 ab.1 x) (hr0 ab.2 x))).symm

/-- Assume [a family of reference measures indexed by the population](hyp:μ); [a probability-law family indexed by the population](hyp:P); [the parameter-indexed family of population probability laws `Q`](hyp:Q); [a family of coordinate prior probability laws](hyp:π); [a real-valued density family indexed by the population](hyp:p); [a vector of coordinate parameters implies a real-valued density family indexed by the population](hyp:q); [a family of cell sets indexed by population and coordinate](hyp:B); [`S` is positive](hyp:hS); [`m` is positive](hyp:hm); [for every `s`, `(p s)` is a density representative of `(P s)` relative to `(μ s)`](hyp:hP); [for every `a s`, `(q a s)` is a density representative of `(Q a s)` relative to `(μ s)`](hyp:hQ); [each population has measurable pairwise disjoint cells whose union is the whole sample space (`Assumptions.HypercubePartition B`)](hyp:hpartition); [each baseline cell probability lies strictly between zero and one and every alternative has exactly that same cell probability (`Assumptions.HypercubeCellProbabilities P Q B`)](hyp:hcell); [the alternative density is jointly measurable in the full parameter vector and observation for each population (`Assumptions.Bk6 q`)](hyp:hjoint); [on each cell the alternative density depends on the parameter vector only through that cell coordinate (`Assumptions.HypercubeCoordinateLocality q B`)](hyp:hlocal); [the reference-almost-everywhere product-prior mean of the alternative density equals the baseline density for every population (`Assumptions.HypercubeCentering μ p q π`)](hyp:hcenter); [`(Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1` differs from `∞`](hyp:hb). Then [The actual mixture likelihood density has baseline integral one and second moment bounded by the exponential of half the squared total sample count times the maximal cell probability times the squared hypercube divergence size](goal). -/
lemma actual_mixture_second_moment
    {S m : ℕ} {Ω : Fin S → Type*} {Λ : Fin m → Type*}
    [∀ s, MeasurableSpace (Ω s)] [∀ j, MeasurableSpace (Λ j)]
    (μ : ∀ s, Measure (Ω s)) (P : ∀ s, ProbabilityMeasure (Ω s))
    (Q : (∀ j, Λ j) → ∀ s, ProbabilityMeasure (Ω s))
    (π : ∀ j, ProbabilityMeasure (Λ j))
    (p : ∀ s, Ω s → ℝ) (q : (∀ j, Λ j) → ∀ s, Ω s → ℝ)
    (B : ∀ s, Fin m → Set (Ω s)) (n : Fin S → ℕ) (hS : 0 < S) (hm : 0 < m)
    (hP : ∀ s, DensityRepresentative (μ s) (P s) (p s))
    (hQ : ∀ a s, DensityRepresentative (μ s) (Q a s) (q a s))
    (hpartition : Assumptions.HypercubePartition B)
    (hcell : Assumptions.HypercubeCellProbabilities P Q B)
    (hjoint : Assumptions.Bk6 q)
    (hlocal : Assumptions.HypercubeCoordinateLocality q B)
    (hcenter : Assumptions.HypercubeCentering μ p q π)
    (hb : (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ≠ ∞) :
    let r : (∀ j, Λ j) → (∀ s, Fin (n s) → Ω s) → ℝ := fun a x =>
      ∏ s, ∏ i : Fin (n s), q a s (x s i) / p s (x s i)
    let density := fun x => ∫⁻ a, ENNReal.ofReal (r a x)
      ∂Measure.pi (fun j => (π j : Measure (Λ j)))
    (∫⁻ x, density x ∂independentSamples n (fun s => (P s : Measure (Ω s)))) = 1 ∧
      (∫⁻ x, density x ^ 2 ∂independentSamples n (fun s => (P s : Measure (Ω s)))) ≤
        ENNReal.ofReal (Real.exp ((∑ s, (n s : ℝ)) ^ 2 *
          (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).2.1 *
          (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1.toReal ^ 2 / 2)) := by
  classical
  dsimp only
  let r : (∀ j, Λ j) → (∀ s, Fin (n s) → Ω s) → ℝ := fun a x =>
    ∏ s, ∏ i : Fin (n s), q a s (x s i) / p s (x s i)
  let ρ : ProbabilityMeasure (∀ j, Λ j) :=
    ⟨Measure.pi (fun j => (π j : Measure (Λ j))), by infer_instance⟩
  let P₀ : ProbabilityMeasure (∀ s, Fin (n s) → Ω s) :=
    ⟨independentSamples n (fun s => (P s : Measure (Ω s))),
      FullSampleGramComponents.independent_samples_isProbability P n⟩
  have hrSingle : ∀ s, Measurable (fun ax : (∀ j, Λ j) × Ω s => q ax.1 s ax.2 / p s ax.2) :=
    fun s => (hjoint s).div ((hP s).1.comp measurable_snd)
  have hr : Measurable (Function.uncurry r) :=
    ProductLikelihoodComponents.joint_sample_likelihood_measurable
      (fun a s z => q a s z / p s z) hrSingle n
  have hr0 (a : ∀ j, Λ j) (x : ∀ s, Fin (n s) → Ω s) : 0 ≤ r a x :=
    Finset.prod_nonneg fun s _ => Finset.prod_nonneg fun i _ =>
      div_nonneg ((hQ a s).2.1 (x s i)) ((hP s).2.1 (x s i))
  have hmean (a : ∀ j, Λ j) : (∫ x, r a x ∂(P₀ : Measure _)) = 1 := by
    change (∫ x : ∀ s, Fin (n s) → Ω s, ∏ s, ∏ i : Fin (n s),
      q a s (x s i) / p s (x s i)
      ∂Measure.pi (fun s => Measure.pi (fun _ : Fin (n s) => (P s : Measure (Ω s))))) = 1
    rw [integral_fintype_prod_eq_prod (fun s (x : Fin (n s) → Ω s) =>
      ∏ i : Fin (n s), q a s (x i) / p s (x i))]
    have hs (s : Fin S) : (∫ x : Fin (n s) → Ω s, ∏ i : Fin (n s), q a s (x i) / p s (x i)
        ∂Measure.pi (fun _ : Fin (n s) => (P s : Measure (Ω s)))) = 1 := by
      rw [integral_fintype_prod_eq_prod (fun _ : Fin (n s) => fun z : Ω s => q a s z / p s z)]
      have hunit := (HypercubeDivergenceComponents.likelihood_density
        μ P Q p q B n hS hm hP hQ hpartition hcell hb a s).2.2.2.1
      simp only [hunit, Finset.prod_const_one]
    simp only [hs, Finset.prod_const_one]
  have hgram (a b : ∀ j, Λ j) : Integrable (fun x => r a x * r b x) (P₀ : Measure _) :=
    FullSampleGramComponents.full_sample_gram_integrable P n
      (fun s z => q a s z / p s z) (fun s z => q b s z / p s z)
      (fun s => HypercubeGramComponents.likelihood_memLp
        μ P Q p q B n hS hm hP hQ hpartition hcell hb a s)
      (fun s => HypercubeGramComponents.likelihood_memLp
        μ P Q p q B n hS hm hP hQ hpartition hcell hb b s)
  have hprior : Integrable (fun ab : (∀ j, Λ j) × (∀ j, Λ j) =>
      ∫ x, r ab.1 x * r ab.2 x ∂(P₀ : Measure _)) ((ρ : Measure _).prod (ρ : Measure _)) :=
    FullSampleGramComponents.actual_pair_prior_gram_integrable
      μ P Q π p q B n hS hm hP hQ hpartition hcell hjoint hb
  refine ⟨mixture_density_mass_one ρ P₀ r hr hr0 hmean, ?_⟩
  calc
    _ = ENNReal.ofReal (∫ ab : (∀ j, Λ j) × (∀ j, Λ j),
        (∫ x, r ab.1 x * r ab.2 x ∂(P₀ : Measure _)) ∂(ρ : Measure _).prod (ρ : Measure _)) :=
      mixture_second_moment_identity ρ P₀ r hr hr0 hgram hprior
    _ ≤ _ := ENNReal.ofReal_le_ofReal (FullSampleGramComponents.actual_pair_prior_gram_bound
      μ P Q π p q B n hS hm hP hQ hpartition hcell hjoint hlocal hcenter hb)

end Papers.GeneralFunctional.MixtureLikelihoodMomentComponents
