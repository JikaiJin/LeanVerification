module
public import Papers.GeneralFunctional.MixtureMGFComponents

public section
open MeasureTheory
open scoped BigOperators
namespace Papers.GeneralFunctional.MixtureGramComponents

/-- With [for every `(s : Fin S)`, nonnegativity of `1 + y s`](hyp:hpos), [The bound `∏ s, (1 + y s) ^ n s ≤ Real.exp (∑ s, ↑(n s) * y s)` holds](goal). -/
lemma product_powers_le_exp_sum {S : ℕ} (n : Fin S → ℕ)
    (y : Fin S → ℝ) (hpos : ∀ s, 0 ≤ 1 + y s) :
    (∏ s, (1 + y s) ^ n s) ≤ Real.exp (∑ s, (n s : ℝ) * y s) := by
  calc
    _ ≤ ∏ s, (Real.exp (y s)) ^ n s := by
      apply Finset.prod_le_prod
      · intro s _
        exact pow_nonneg (hpos s) _
      · intro s _
        exact pow_le_pow_left₀ (hpos s) (by linarith [Real.add_one_le_exp (y s)]) _
    _ = ∏ s, Real.exp ((n s : ℝ) * y s) := by
      congr 1
      funext s
      exact (Real.exp_nat_mul (y s) (n s)).symm
    _ = _ := by rw [Real.exp_sum]

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, MeasurableSpace (E i)]

-- keep: Currently unused saved-checkpoint/API compatibility endpoint integrable_product_gram in MixtureGramComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [the indexed family of probability laws `μ` of type `(i : ι) → ProbabilityMeasure (E i)`](hyp:μ); [the function `X` with domain and codomain `(i : ι) → E i → ℝ`](hyp:X); [the quantified bounds `∀ (i : ι) (x : E i), |X i x| ≤ c i`](hyp:hbound); [the function `y` with domain and codomain `Fin S → ((i : ι) → E i) → ℝ`](hyp:y); [the quantified measurability requirements `∀ (s : Fin S), Measurable (y s)`](hyp:hy); [the quantified bounds `∀ (x : (i : ι) → E i) (s : Fin S), 0 ≤ 1 + y s x`](hyp:hpos); [the pointwise identities or nonvanishing requirements `∀ (x : (i : ι) → E i), ∑ s, ↑(n s) * y s x = ∑ i, X i (x i)`](hyp:hlink). Then [The product of the population Gram factors raised to their sample counts is integrable under the product prior](goal).

In notation: `Integrable (fun x => ∏ s, (1 + y s x) ^ n s) (Measure.pi fun i => ↑(μ i))`. -/
lemma integrable_product_gram {S : ℕ} (n : Fin S → ℕ)
    (μ : ∀ i, ProbabilityMeasure (E i))
    (X : ∀ i, E i → ℝ) (c : ι → ℝ)
    (hbound : ∀ i x, |X i x| ≤ c i)
    (y : Fin S → (∀ i, E i) → ℝ) (hy : ∀ s, Measurable (y s))
    (hpos : ∀ x s, 0 ≤ 1 + y s x)
    (hlink : ∀ x, (∑ s, (n s : ℝ) * y s x) = ∑ i, X i (x i)) :
    Integrable (fun x : ∀ i, E i => ∏ s, (1 + y s x) ^ n s)
      (Measure.pi (fun i => (μ i : Measure (E i)))) := by
  classical
  have hm : Measurable (fun x : ∀ i, E i => ∏ s, (1 + y s x) ^ n s) := by
    exact Finset.measurable_prod _ fun s _ => (measurable_const.add (hy s)).pow_const _
  apply (integrable_const (Real.exp (∑ i, c i))).mono' hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun s _ => pow_nonneg (hpos x s) _)]
    calc
      _ ≤ Real.exp (∑ s, (n s : ℝ) * y s x) :=
        product_powers_le_exp_sum n (fun s => y s x) (hpos x)
      _ = Real.exp (∑ i, X i (x i)) := by rw [hlink x]
      _ ≤ Real.exp (∑ i, c i) := Real.exp_le_exp.mpr
        (Finset.sum_le_sum fun i _ => (le_abs_self _).trans (hbound i (x i)))

/-- Assume [the indexed family `μ : ∀ i, ProbabilityMeasure (E i)`](hyp:μ), and [the indexed family `X : ∀ i, E i → ℝ`](hyp:X), and [the measurability requirements `∀ i, Measurable (X i)`](hyp:hX), and [the quantified bounds and implications `∀ i, 0 ≤ c i`](hyp:hc), and [the quantified bounds and implications `∀ i x, |X i x| ≤ c i`](hyp:hbound), and [the indexed family `hmean : ∀ i, (∫ x, X i x ∂(μ i : Measure (E i))) = 0`](hyp:hmean), and [the function `y` with type `Fin S → (∀ i, E i) → ℝ`](hyp:y), and [the quantified bounds and implications `∀ x s, 0 ≤ 1 + y s x`](hyp:hpos), and [the quantified identities and implications `∀ x, (∑ s, (n s : ℝ) * y s x) = ∑ i, X i (x i)`](hyp:hlink). Then [Factorizing cell correlations control a product Gram integral. The
correlation representation is a premise of this reusable reduction; its
derivation for the paper's actual likelihoods remains a separate obligation](goal).

The conclusion in notation is `(∫ (x : (i : ι) → E i), ∏ s, (1 + y s x) ^ n s ∂Measure.pi fun i => ↑(μ i)) ≤ Real.exp (∑ i, c i ^ 2 / 2)`. -/
theorem integral_product_gram_le
    {S : ℕ} (n : Fin S → ℕ)
    (μ : ∀ i, ProbabilityMeasure (E i))
    (X : ∀ i, E i → ℝ) (hX : ∀ i, Measurable (X i))
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hbound : ∀ i x, |X i x| ≤ c i)
    (hmean : ∀ i, (∫ x, X i x ∂(μ i : Measure (E i))) = 0)
    (y : Fin S → (∀ i, E i) → ℝ)
    (hpos : ∀ x s, 0 ≤ 1 + y s x)
    (hlink : ∀ x, (∑ s, (n s : ℝ) * y s x) = ∑ i, X i (x i)) :
    (∫ x : ∀ i, E i, ∏ s, (1 + y s x) ^ n s
      ∂Measure.pi (fun i => (μ i : Measure (E i)))) ≤
      Real.exp (∑ i, c i ^ 2 / 2) := by
  classical
  let ν := Measure.pi (fun i => (μ i : Measure (E i)))
  have hmeas : Measurable (fun x : ∀ i, E i => Real.exp (∑ i, X i (x i))) := by
    apply Real.continuous_exp.measurable.comp
    exact Finset.measurable_sum _ fun i _ => (hX i).comp (measurable_pi_apply i)
  have hi : Integrable (fun x : ∀ i, E i => Real.exp (∑ i, X i (x i))) ν := by
    apply (integrable_const (Real.exp (∑ i, c i))).mono' hmeas.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      exact Finset.sum_le_sum fun i _ => (le_abs_self _).trans (hbound i (x i))
  calc
    _ ≤ ∫ x : ∀ i, E i, Real.exp (∑ i, X i (x i)) ∂ν := by
      refine integral_mono_of_nonneg ?_ hi ?_
      · exact Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun s _ =>
          pow_nonneg (hpos x s) _
      · exact Filter.Eventually.of_forall fun x => by
          dsimp only
          rw [← hlink x]
          exact product_powers_le_exp_sum n (fun s => y s x) (hpos x)
    _ ≤ _ := MixtureMGFComponents.product_integral_exp_sum_le μ X hX c hc hbound hmean

end Papers.GeneralFunctional.MixtureGramComponents
