module
public import Papers.GeneralFunctional.ExtendedHellingerComponents

public section
open MeasureTheory
open scoped ENNReal BigOperators
namespace Papers.GeneralFunctional.HypercubeHellingerComponents

/-- Assume [the indexed family `μ : ∀ s, Measure (Ω s)`](hyp:μ), and [the indexed family `P : ∀ s, ProbabilityMeasure (Ω s)`](hyp:P), and [the function `Q` with type `(∀ j, Λ j) → ∀ s, ProbabilityMeasure (Ω s)`](hyp:Q), and [the indexed family `π : ∀ j, ProbabilityMeasure (Λ j)`](hyp:π), and [the indexed family `p : ∀ s, Ω s → ℝ`](hyp:p), and [the function `q` with type `(∀ j, Λ j) → ∀ s, Ω s → ℝ`](hyp:q), and [the indexed family `B : ∀ s, Fin m → Set (Ω s)`](hyp:B), and [positivity `0 < S`](hyp:hS), and [positivity `0 < m`](hyp:hm), and [the family of probability density representations `∀ s, DensityRepresentative (μ s) (P s) (p s)`](hyp:hP), and [the family of probability density representations `∀ a s, DensityRepresentative (μ s) (Q a s) (q a s)`](hyp:hQ), and [measurable pairwise disjoint cells covering every sample space (`Assumptions.HypercubePartition B`)](hyp:hpartition), and [each base cell probability strictly between zero and one, and every alternative having exactly the same cell mass (`Assumptions.HypercubeCellProbabilities P Q B`)](hyp:hcell), and [joint measurability of the alternative density in the complete parameter vector and observation for each population (`Assumptions.Bk6 q`)](hyp:hjoint), and [the alternative density on each cell depending only on that cell coordinate of the parameter vector (`Assumptions.HypercubeCoordinateLocality q B`)](hyp:hlocal), and [the baseline density equaling the product-prior average alternative density almost everywhere under each population reference (`Assumptions.HypercubeCentering μ p q π`)](hyp:hcenter), and [nonvanishing or inequality `(Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ≠ ∞`](hyp:hb). Then [The squared Hellinger distance from the null independent-samples law to the prior mixture of alternatives is at most the squared total sample size times the source cell-mass cap times the squared real source divergence parameter divided by two](goal).

The conclusion in notation is `Causalean.Stat.Minimax.hellingerSqMeasure (Definitions.HypercubeJointLaws P Q π n).1 (Definitions.HypercubeJointLaws P Q π n).2.2 ≤ (∑ s, ↑(n s)) ^ 2 * (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).2.1 * (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1.toReal ^ 2 / 2`. -/
lemma actual_hypercube_hellinger_finite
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
    Causalean.Stat.Minimax.hellingerSqMeasure
      (Definitions.HypercubeJointLaws P Q π n).1
      (Definitions.HypercubeJointLaws P Q π n).2.2 ≤
    (∑ s, (n s : ℝ)) ^ 2 *
      (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).2.1 *
      (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1.toReal ^ 2 / 2 := by
  let r : (∀ j, Λ j) → (∀ s, Fin (n s) → Ω s) → ℝ := fun a x =>
    ∏ s, ∏ i : Fin (n s), q a s (x s i) / p s (x s i)
  let M : (∀ s, Fin (n s) → Ω s) → ℝ≥0∞ := fun x =>
    ∫⁻ a, ENNReal.ofReal (r a x) ∂Measure.pi (fun j => (π j : Measure (Λ j)))
  let P₀ : ProbabilityMeasure (∀ s, Fin (n s) → Ω s) :=
    ⟨independentSamples n (fun s => (P s : Measure (Ω s))),
      FullSampleGramComponents.independent_samples_isProbability P n⟩
  have hrSingle : ∀ s, Measurable (fun ax : (∀ j, Λ j) × Ω s => q ax.1 s ax.2 / p s ax.2) :=
    fun s => (hjoint s).div ((hP s).1.comp measurable_snd)
  have hr : Measurable (Function.uncurry r) :=
    ProductLikelihoodComponents.joint_sample_likelihood_measurable
      (fun a s z => q a s z / p s z) hrSingle n
  have hM : Measurable M := hr.ennreal_ofReal.lintegral_prod_left'
    (μ := Measure.pi (fun j => (π j : Measure (Λ j))))
  have hmom := MixtureLikelihoodMomentComponents.actual_mixture_second_moment
    μ P Q π p q B n hS hm hP hQ hpartition hcell hjoint hlocal hcenter hb
  have hrep := HypercubeDivergenceComponents.joint_mixture_density
    μ P Q p q B n hS hm π hP hQ hpartition hcell hjoint hb
  rw [hrep]
  exact ExtendedHellingerComponents.hellinger_le_of_ennreal_second_moment
    P₀ M hM hmom.1 _ hmom.2

/-- Assume [the extended nonnegative parameter `b`](hyp:b); [`p` is nonnegative](hyp:hp); [`A` is nonnegative](hyp:hA); [`b` differs from `∞`](hyp:hb); [`x` is at most `(n : ℝ) ^ 2 * p * b.toReal ^ 2 / 2`](hyp:hx). Then [The finite real bound embeds into the extended-nonnegative Hellinger budget with factor `exp A / 2`, squared sample count, cell probability, and squared divergence size](goal). -/
lemma finite_ennreal_hellinger_bound (x : ℝ) (n : ℕ) (p A : ℝ) (b : ℝ≥0∞)
    (hp : 0 ≤ p) (hA : 0 ≤ A) (hb : b ≠ ∞)
    (hx : x ≤ (n : ℝ) ^ 2 * p * b.toReal ^ 2 / 2) :
    ENNReal.ofReal x ≤ ENNReal.ofReal (Real.exp A / 2) * (n : ℝ≥0∞) ^ 2 *
      ENNReal.ofReal p * b ^ 2 := by
  have hC : 0 ≤ (n : ℝ) ^ 2 * p * b.toReal ^ 2 :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hp) (sq_nonneg _)
  have he : 1 ≤ Real.exp A := Real.one_le_exp_iff.mpr hA
  have hle : (n : ℝ) ^ 2 * p * b.toReal ^ 2 / 2 ≤
      (Real.exp A / 2) * (n : ℝ) ^ 2 * p * b.toReal ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right he hC]
  calc
    ENNReal.ofReal x ≤ ENNReal.ofReal ((n : ℝ) ^ 2 * p * b.toReal ^ 2 / 2) :=
      ENNReal.ofReal_le_ofReal hx
    _ ≤ ENNReal.ofReal ((Real.exp A / 2) * (n : ℝ) ^ 2 * p * b.toReal ^ 2) :=
      ENNReal.ofReal_le_ofReal hle
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (Real.exp A / 2) * (n : ℝ) ^ 2 * p),
        ENNReal.ofReal_mul (by positivity : 0 ≤ (Real.exp A / 2) * (n : ℝ) ^ 2),
        ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp A / 2),
        ENNReal.ofReal_pow (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hb]

end Papers.GeneralFunctional.HypercubeHellingerComponents
