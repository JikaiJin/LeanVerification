module
public import Papers.GeneralFunctional.HypercubeMGFComponents

public section
open MeasureTheory
open scoped ENNReal BigOperators
namespace Papers.GeneralFunctional.FullSampleGramComponents

/-- Assume [the indexed family of probability laws `P` of type `(s : Fin S) → ProbabilityMeasure (Ω s)`](hyp:P); [the function `r` with domain and codomain `(s : Fin S) → Ω s → ℝ`](hyp:r,r'). Then [The full independent-sample product-likelihood Gram integral factors as the product of the single-observation Gram integrals raised to their respective sample counts](goal).

In notation: `(∫ (x : (s : Fin S) → Fin (n s) → Ω s), (∏ s, ∏ i, r s (x s i)) * ∏ s, ∏ i, r' s (x s i) ∂independentSamples n fun s => ↑(P s)) = ∏ s, (∫ (z : Ω s), r s z * r' s z ∂↑(P s)) ^ n s`. -/
lemma full_sample_gram_factorization
    {S : ℕ} {Ω : Fin S → Type*} [∀ s, MeasurableSpace (Ω s)]
    (P : ∀ s, ProbabilityMeasure (Ω s)) (n : Fin S → ℕ)
    (r r' : ∀ s, Ω s → ℝ) :
    (∫ x, (∏ s, ∏ i : Fin (n s), r s (x s i)) *
      (∏ s, ∏ i : Fin (n s), r' s (x s i))
      ∂independentSamples n (fun s => (P s : Measure (Ω s)))) =
    ∏ s, (∫ z, r s z * r' s z ∂(P s : Measure (Ω s))) ^ n s := by
  calc
    _ = ∫ x : ∀ s, Fin (n s) → Ω s, ∏ s, ∏ i : Fin (n s),
        r s (x s i) * r' s (x s i)
        ∂Measure.pi (fun s => Measure.pi (fun _ : Fin (n s) => (P s : Measure (Ω s)))) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by simp only [Finset.prod_mul_distrib]
    _ = ∏ s, ∫ x : Fin (n s) → Ω s, ∏ i : Fin (n s), r s (x i) * r' s (x i)
        ∂Measure.pi (fun _ : Fin (n s) => (P s : Measure (Ω s))) :=
      integral_fintype_prod_eq_prod (fun s (x : Fin (n s) → Ω s) =>
        ∏ i : Fin (n s), r s (x i) * r' s (x i))
    _ = _ := by
      apply Finset.prod_congr rfl
      intro s _
      rw [integral_fintype_prod_eq_prod (fun _ : Fin (n s) =>
        fun z : Ω s => r s z * r' s z)]
      simp

/-- Assume [the indexed family `P : ∀ s, ProbabilityMeasure (Ω s)`](hyp:P), and [the indexed family `r, r' : ∀ s, Ω s → ℝ`](hyp:r,r'), and [the family of finite Lp memberships `∀ s, MemLp (r s) 2 (P s : Measure (Ω s))`](hyp:hr), and [the family of finite Lp memberships `∀ s, MemLp (r' s) 2 (P s : Measure (Ω s))`](hyp:hr'). Then [The product of the two full-sample likelihoods is integrable under the independent-samples law](goal).

The conclusion in notation is `Integrable (fun x => (∏ s, ∏ i, r s (x s i)) * ∏ s, ∏ i, r' s (x s i)) (independentSamples n fun s => ↑(P s))`. -/
lemma full_sample_gram_integrable
    {S : ℕ} {Ω : Fin S → Type*} [∀ s, MeasurableSpace (Ω s)]
    (P : ∀ s, ProbabilityMeasure (Ω s)) (n : Fin S → ℕ)
    (r r' : ∀ s, Ω s → ℝ)
    (hr : ∀ s, MemLp (r s) 2 (P s : Measure (Ω s)))
    (hr' : ∀ s, MemLp (r' s) 2 (P s : Measure (Ω s))) :
    Integrable (fun x => (∏ s, ∏ i : Fin (n s), r s (x s i)) *
      (∏ s, ∏ i : Fin (n s), r' s (x s i)))
      (independentSamples n (fun s => (P s : Measure (Ω s)))) := by
  have hi : Integrable (fun x : (∀ s, Fin (n s) → Ω s) => ∏ s, ∏ i : Fin (n s),
      r s (x s i) * r' s (x s i))
      (Measure.pi (fun s => Measure.pi (fun _ : Fin (n s) => (P s : Measure (Ω s))))) :=
    Integrable.fintype_prod_dep fun s =>
      Integrable.fintype_prod_dep fun _ => (hr s).integrable_mul (hr' s)
  exact hi.congr (Filter.Eventually.of_forall fun x => by simp only [Finset.prod_mul_distrib])

/-- Assume [a probability-law family indexed by the population](hyp:P). Then [The independent sample law is a probability measure](goal). -/
lemma independent_samples_isProbability
    {S : ℕ} {Ω : Fin S → Type*} [∀ s, MeasurableSpace (Ω s)]
    (P : ∀ s, ProbabilityMeasure (Ω s)) (n : Fin S → ℕ) :
    IsProbabilityMeasure (independentSamples n (fun s => (P s : Measure (Ω s)))) := by
  unfold independentSamples
  infer_instance

/-- With [the function `P` with input and output type `(s : Fin S) → ProbabilityMeasure (Ω s)`](hyp:P); [the function `r` with input and output type `Θ → (s : Fin S) → Ω s → ℝ`](hyp:r); [for every `(s : Fin S)`, measurability of `fun ax => r ax.1 s ax.2`](hyp:hr), [The function `fun ab => ∫ (x : (s : Fin S) → Fin (n s) → Ω s), (∏ s, ∏ i, r ab.1 s (x s i)) * ∏ s, ∏ i, r ab.2 s (x s i) ∂independentSamples n fun s => ↑(P s)` is measurable](goal). -/
lemma full_sample_gram_measurable
    {Θ : Type*} [MeasurableSpace Θ]
    {S : ℕ} {Ω : Fin S → Type*} [∀ s, MeasurableSpace (Ω s)]
    (P : ∀ s, ProbabilityMeasure (Ω s)) (n : Fin S → ℕ)
    (r : Θ → ∀ s, Ω s → ℝ)
    (hr : ∀ s, Measurable (fun ax : Θ × Ω s => r ax.1 s ax.2)) :
    Measurable (fun ab : Θ × Θ => ∫ x,
      (∏ s, ∏ i : Fin (n s), r ab.1 s (x s i)) *
      (∏ s, ∏ i : Fin (n s), r ab.2 s (x s i))
      ∂independentSamples n (fun s => (P s : Measure (Ω s)))) := by
  have := independent_samples_isProbability P n
  have hL := ProductLikelihoodComponents.joint_sample_likelihood_measurable r hr n
  have hG : Measurable (fun ax : (Θ × Θ) × (∀ s, Fin (n s) → Ω s) =>
      (∏ s, ∏ i : Fin (n s), r ax.1.1 s (ax.2 s i)) *
      (∏ s, ∏ i : Fin (n s), r ax.1.2 s (ax.2 s i))) :=
    (hL.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hL.comp (measurable_fst.snd.prodMk measurable_snd))
  exact (hG.stronglyMeasurable.integral_prod_right'
    (ν := independentSamples n (fun s => (P s : Measure (Ω s))))).measurable

/-- Assume [the indexed family `μ : ∀ s, Measure (Ω s)`](hyp:μ), and [the indexed family `P : ∀ s, ProbabilityMeasure (Ω s)`](hyp:P), and [the function `Q` with type `(∀ j, Λ j) → ∀ s, ProbabilityMeasure (Ω s)`](hyp:Q), and [the indexed family `π : ∀ j, ProbabilityMeasure (Λ j)`](hyp:π), and [the indexed family `p : ∀ s, Ω s → ℝ`](hyp:p), and [the function `q` with type `(∀ j, Λ j) → ∀ s, Ω s → ℝ`](hyp:q), and [the indexed family `B : ∀ s, Fin m → Set (Ω s)`](hyp:B), and [positivity `0 < S`](hyp:hS), and [positivity `0 < m`](hyp:hm), and [the family of probability density representations `∀ s, DensityRepresentative (μ s) (P s) (p s)`](hyp:hP), and [the family of probability density representations `∀ a s, DensityRepresentative (μ s) (Q a s) (q a s)`](hyp:hQ), and [measurable pairwise disjoint cells covering every sample space (`Assumptions.HypercubePartition B`)](hyp:hpartition), and [each base cell probability strictly between zero and one, and every alternative having exactly the same cell mass (`Assumptions.HypercubeCellProbabilities P Q B`)](hyp:hcell), and [joint measurability of the alternative density in the complete parameter vector and observation for each population (`Assumptions.Bk6 q`)](hyp:hjoint), and [the alternative density on each cell depending only on that cell coordinate of the parameter vector (`Assumptions.HypercubeCoordinateLocality q B`)](hyp:hlocal), and [the baseline density equaling the product-prior average alternative density almost everywhere under each population reference (`Assumptions.HypercubeCentering μ p q π`)](hyp:hcenter), and [nonvanishing or inequality `(Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ≠ ∞`](hyp:hb). Then [The prior-pair average full-sample likelihood Gram integral is at most exp(nTotal² times the source cell-mass cap times the squared real source divergence parameter divided by two), where nTotal is the sum of population sample sizes](goal).

The conclusion in notation is `∫ (ab : ((j : Fin m) → Λ j) × ((j : Fin m) → Λ j)), ∫ (x : (s : Fin S) → Fin (n s) → Ω s), (∏ s, ∏ i, q ab.1 s (x s i) / p s (x s i)) * ∏ s, ∏ i, q ab.2 s (x s i) / p s (x s i) ∂independentSamples n fun s => ↑(P s) ∂(Measure.pi fun j => ↑(π j)).prod (Measure.pi fun j => ↑(π j)) ≤ Real.exp ((∑ s, ↑(n s)) ^ 2 * (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).2.1 * (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1.toReal ^ 2 / 2)`. -/
lemma actual_pair_prior_gram_bound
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
    (∫ ab : (∀ j, Λ j) × (∀ j, Λ j),
      (∫ x, (∏ s, ∏ i : Fin (n s), q ab.1 s (x s i) / p s (x s i)) *
        (∏ s, ∏ i : Fin (n s), q ab.2 s (x s i) / p s (x s i))
        ∂independentSamples n (fun s => (P s : Measure (Ω s))))
      ∂(Measure.pi (fun j => (π j : Measure (Λ j)))).prod
        (Measure.pi (fun j => (π j : Measure (Λ j))))) ≤
    Real.exp ((∑ s, (n s : ℝ)) ^ 2 *
      (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).2.1 *
      (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1.toReal ^ 2 / 2) := by
  have hr : ∀ s, Measurable (fun ax : (∀ j, Λ j) × Ω s => q ax.1 s ax.2 / p s ax.2) :=
    fun s => (hjoint s).div ((hP s).1.comp measurable_snd)
  have hmG := full_sample_gram_measurable P n (fun a s z => q a s z / p s z) hr
  have ht := CoordinateGramComponents.integral_comp_of_measurePreserving
    (PairPriorComponents.coordinate_pair_prior_transport π π) _ hmG
  calc
    _ = ∫ y : ∀ j, Λ j × Λ j,
        (∫ x, (∏ s, ∏ i : Fin (n s), q (fun j => (y j).1) s (x s i) / p s (x s i)) *
          (∏ s, ∏ i : Fin (n s), q (fun j => (y j).2) s (x s i) / p s (x s i))
          ∂independentSamples n (fun s => (P s : Measure (Ω s))))
        ∂Measure.pi (fun j => (π j : Measure (Λ j)).prod (π j : Measure (Λ j))) := ht.symm
    _ = ∫ y : ∀ j, Λ j × Λ j,
        (∏ s, (∫ z, (q (fun j => (y j).1) s z / p s z) *
          (q (fun j => (y j).2) s z / p s z) ∂(P s : Measure (Ω s))) ^ n s)
        ∂Measure.pi (fun j => (π j : Measure (Λ j)).prod (π j : Measure (Λ j))) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => full_sample_gram_factorization P n
        (fun s z => q (fun j => (y j).1) s z / p s z)
        (fun s z => q (fun j => (y j).2) s z / p s z)
    _ ≤ _ := HypercubeMGFComponents.actual_gram_product_exponential_bound
      μ P Q π p q B n hS hm hP hQ hpartition hcell hjoint hlocal hcenter hb

/-- Assume [a family of reference measures indexed by the population](hyp:μ); [a probability-law family indexed by the population](hyp:P); [the parameter-indexed family of population probability laws `Q`](hyp:Q); [a family of coordinate prior probability laws](hyp:π); [a real-valued density family indexed by the population](hyp:p); [a vector of coordinate parameters implies a real-valued density family indexed by the population](hyp:q); [a family of cell sets indexed by population and coordinate](hyp:B); [`S` is positive](hyp:hS); [`m` is positive](hyp:hm); [for every `s`, `(p s)` is a density representative of `(P s)` relative to `(μ s)`](hyp:hP); [for every `a s`, `(q a s)` is a density representative of `(Q a s)` relative to `(μ s)`](hyp:hQ); [each population has measurable pairwise disjoint cells whose union is the whole sample space (`Assumptions.HypercubePartition B`)](hyp:hpartition); [each baseline cell probability lies strictly between zero and one and every alternative has exactly that same cell probability (`Assumptions.HypercubeCellProbabilities P Q B`)](hyp:hcell); [the alternative density is jointly measurable in the full parameter vector and observation for each population (`Assumptions.Bk6 q`)](hyp:hjoint); [`(Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1` differs from `∞`](hyp:hb). Then [The full-sample likelihood-ratio Gram integral is integrable over the independent pair of product-prior parameter vectors](goal). -/
lemma actual_pair_prior_gram_integrable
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
    (hb : (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ≠ ∞) :
    Integrable (fun ab : (∀ j, Λ j) × (∀ j, Λ j) =>
      (∫ x, (∏ s, ∏ i : Fin (n s), q ab.1 s (x s i) / p s (x s i)) *
        (∏ s, ∏ i : Fin (n s), q ab.2 s (x s i) / p s (x s i))
        ∂independentSamples n (fun s => (P s : Measure (Ω s)))))
      ((Measure.pi (fun j => (π j : Measure (Λ j)))).prod
        (Measure.pi (fun j => (π j : Measure (Λ j))))) := by
  have hr : ∀ s, Measurable (fun ax : (∀ j, Λ j) × Ω s => q ax.1 s ax.2 / p s ax.2) :=
    fun s => (hjoint s).div ((hP s).1.comp measurable_snd)
  have hmG := full_sample_gram_measurable P n (fun a s z => q a s z / p s z) hr
  have hsq (a : ∀ j, Λ j) (s : Fin S) :
      (∫ z, (q a s z / p s z) ^ 2 ∂(P s : Measure (Ω s))) ≤
        1 + (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1.toReal := by
    have hmem := HypercubeGramComponents.likelihood_memLp
      μ P Q p q B n hS hm hP hQ hpartition hcell hb a s
    have hd := HypercubeDivergenceComponents.likelihood_density
      μ P Q p q B n hS hm hP hQ hpartition hcell hb a s
    have he := HypercubeGramComponents.gram_centering_identity (P s)
      (fun z => q a s z / p s z) (fun z => q a s z / p s z)
      hmem hmem hd.2.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.1
    have heq : (∫ z, (q a s z / p s z) ^ 2 ∂(P s : Measure (Ω s))) =
        1 + ∫ z, (q a s z / p s z - 1) ^ 2 ∂(P s : Measure (Ω s)) := by
      simpa only [pow_two] using he
    rw [heq]
    simpa only [add_comm] using add_le_add_left
      (HypercubeJointL2Components.total_squared_error_budget
        μ P Q p q B n hS hm hP hQ hpartition hcell hb a s) 1
  have hgbound (a a' : ∀ j, Λ j) (s : Fin S) :
      |∫ z, (q a s z / p s z) * (q a' s z / p s z) ∂(P s : Measure (Ω s))| ≤
        1 + (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1.toReal := by
    exact CellGramComponents.abs_integral_mul_le_of_square_bounds _ _
      (HypercubeGramComponents.likelihood_memLp μ P Q p q B n hS hm hP hQ hpartition hcell hb a s)
      (HypercubeGramComponents.likelihood_memLp μ P Q p q B n hS hm hP hQ hpartition hcell hb a' s)
      _ (add_nonneg zero_le_one ENNReal.toReal_nonneg) (hsq a s) (hsq a' s)
  apply (integrable_const (∏ s, (1 +
    (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1.toReal) ^ n s)).mono'
    hmG.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ab => by
    rw [Real.norm_eq_abs, full_sample_gram_factorization P n
      (fun s z => q ab.1 s z / p s z) (fun s z => q ab.2 s z / p s z), Finset.abs_prod]
    simp only [abs_pow]
    apply Finset.prod_le_prod
    · intro s _
      exact pow_nonneg (abs_nonneg _) _
    · intro s _
      exact pow_le_pow_left₀ (abs_nonneg _) (hgbound ab.1 ab.2 s) _

end Papers.GeneralFunctional.FullSampleGramComponents
