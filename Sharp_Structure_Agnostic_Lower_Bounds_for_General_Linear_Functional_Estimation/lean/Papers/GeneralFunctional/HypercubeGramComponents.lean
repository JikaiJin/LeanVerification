module
public import Papers.GeneralFunctional.HypercubeCellComponents
public import Mathlib.MeasureTheory.Integral.Bochner.Set

public section
open MeasureTheory
open scoped ENNReal BigOperators
namespace Papers.GeneralFunctional.HypercubeGramComponents

/-- Assume [`f` belongs to L`2` under `(P : Measure Ω)`](hyp:hf); [`g` belongs to L`2` under `(P : Measure Ω)`](hyp:hg); [`f` is integrable under `(P : Measure Ω)`](hyp:hfi); [`g` is integrable under `(P : Measure Ω)`](hyp:hgi); [`(∫ x, f x ∂(P : Measure Ω))` equals `1`](hyp:hfn); [`(∫ x, g x ∂(P : Measure Ω))` equals `1`](hyp:hgn). Then [The integral of the product of two unit-mean functions is one plus the integral of their centered product](goal). -/
lemma gram_centering_identity {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (f g : Ω → ℝ)
    (hf : MemLp f 2 (P : Measure Ω)) (hg : MemLp g 2 (P : Measure Ω))
    (hfi : Integrable f (P : Measure Ω)) (hgi : Integrable g (P : Measure Ω))
    (hfn : (∫ x, f x ∂(P : Measure Ω)) = 1)
    (hgn : (∫ x, g x ∂(P : Measure Ω)) = 1) :
    (∫ x, f x * g x ∂(P : Measure Ω)) =
      1 + ∫ x, (f x - 1) * (g x - 1) ∂(P : Measure Ω) := by
  have hfg : Integrable (fun x => f x * g x) (P : Measure Ω) := hf.integrable_mul hg
  have hs1 : Integrable (fun x => f x * g x - f x) (P : Measure Ω) := hfg.sub hfi
  have hs2 : Integrable (fun x => f x * g x - f x - g x) (P : Measure Ω) := hs1.sub hgi
  have heq : (fun x => (f x - 1) * (g x - 1)) =
      (fun x => (f x * g x - f x - g x) + 1) := by
    funext x; ring
  rw [heq, integral_add hs2 (integrable_const (1 : ℝ)),
    integral_sub hs1 hgi, integral_sub hfg hfi, hfn, hgn]
  simp

/-- Assume [finite Lp membership `MemLp f 2 (P : Measure Ω)`](hyp:hf), and [finite Lp membership `MemLp g 2 (P : Measure Ω)`](hyp:hg), and [nonvanishing or inequality `(∀ j, MeasurableSet (B j)) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧ (⋃ j, B j) = Set.univ`](hyp:hpart). Then [The centered Gram integral decomposes as the sum over the partition cells](goal).

The conclusion in notation is `∫ (x : Ω), (f x - 1) * (g x - 1) ∂↑P = ∑ j, ∫ (x : Ω) in B j, (f x - 1) * (g x - 1) ∂↑P`. -/
lemma partition_centered_gram {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (f g : Ω → ℝ) (B : Fin m → Set Ω)
    (hf : MemLp f 2 (P : Measure Ω)) (hg : MemLp g 2 (P : Measure Ω))
    (hpart : (∀ j, MeasurableSet (B j)) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧ (⋃ j, B j) = Set.univ) :
    (∫ x, (f x - 1) * (g x - 1) ∂(P : Measure Ω)) =
      ∑ j, ∫ x in B j, (f x - 1) * (g x - 1) ∂(P : Measure Ω) := by
  have hi : Integrable (fun x => (f x - 1) * (g x - 1)) (P : Measure Ω) :=
    (hf.sub (memLp_const (1 : ℝ))).integrable_mul (hg.sub (memLp_const (1 : ℝ)))
  simpa only [hpart.2.2, Measure.restrict_univ] using
    integral_iUnion_fintype hpart.1 (fun i j hij => hpart.2.1 i j hij)
      (fun j => hi.integrableOn)

variable {S m : ℕ} {Ω : Fin S → Type*} {Λ : Fin m → Type*}
  [∀ s, MeasurableSpace (Ω s)] [∀ j, MeasurableSpace (Λ j)]
  (μ : ∀ s, Measure (Ω s)) (P : ∀ s, ProbabilityMeasure (Ω s))
  (Q : (∀ j, Λ j) → ∀ s, ProbabilityMeasure (Ω s))
  (p : ∀ s, Ω s → ℝ) (q : (∀ j, Λ j) → ∀ s, Ω s → ℝ)
  (B : ∀ s, Fin m → Set (Ω s)) (n : Fin S → ℕ) (hS : 0 < S) (hm : 0 < m)

/-- Assume [law-by-law density representation (`∀ (s : Fin S), DensityRepresentative (μ s) (P s) (p s)`)](hyp:hP); [law-by-law density representation (`∀ (a : (j : Fin m) → Λ j) (s : Fin S), DensityRepresentative (μ s) (Q a s) (q a s)`)](hyp:hQ); [a measurable disjoint cell partition for each population (`Assumptions.HypercubePartition B`)](hyp:hpartition); [parameter-independent baseline and alternative cell probabilities (`Assumptions.HypercubeCellProbabilities P Q B`)](hyp:hcell); [nonvanishing `(Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ≠ ⊤`](hyp:hb); [the function `a` with domain and codomain `(j : Fin m) → Λ j`](hyp:a). Then [The actual likelihood ratio belongs to L2 under the baseline probability law](goal).

In notation: `MemLp (fun x => q a s x / p s x) 2 ↑(P s)`. -/
lemma likelihood_memLp
    (hP : ∀ s, DensityRepresentative (μ s) (P s) (p s))
    (hQ : ∀ a s, DensityRepresentative (μ s) (Q a s) (q a s))
    (hpartition : Assumptions.HypercubePartition B)
    (hcell : Assumptions.HypercubeCellProbabilities P Q B)
    (hb : (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ≠ ∞)
    (a : ∀ j, Λ j) (s : Fin S) :
    MemLp (fun x => q a s x / p s x) 2 (P s : Measure (Ω s)) := by
  apply (memLp_two_iff_integrable_sq ((hQ a s).1.div (hP s).1).aestronglyMeasurable).mpr
  exact HypercubeDivergenceComponents.likelihood_square_integrable
    μ P Q p q B n hS hm hP hQ hpartition hcell hb a s

/-- Assume [the family of probability density representations `∀ s, DensityRepresentative (μ s) (P s) (p s)`](hyp:hP), and [the family of probability density representations `∀ a s, DensityRepresentative (μ s) (Q a s) (q a s)`](hyp:hQ), and [measurable pairwise disjoint cells covering every sample space (`Assumptions.HypercubePartition B`)](hyp:hpartition), and [each base cell probability strictly between zero and one, and every alternative having exactly the same cell mass (`Assumptions.HypercubeCellProbabilities P Q B`)](hyp:hcell), and [nonvanishing or inequality `(Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ≠ ∞`](hyp:hb), and [the indexed family `a, a' : ∀ j, Λ j`](hyp:a,a'). Then [The likelihood-ratio Gram integral equals one plus the sum of its centered cell Gram integrals](goal).

The conclusion in notation is `∫ (x : Ω s), q a s x / p s x * (q a' s x / p s x) ∂↑(P s) = 1 + ∑ j, ∫ (x : Ω s) in B s j, (q a s x / p s x - 1) * (q a' s x / p s x - 1) ∂↑(P s)`. -/
lemma actual_gram_identity
    (hP : ∀ s, DensityRepresentative (μ s) (P s) (p s))
    (hQ : ∀ a s, DensityRepresentative (μ s) (Q a s) (q a s))
    (hpartition : Assumptions.HypercubePartition B)
    (hcell : Assumptions.HypercubeCellProbabilities P Q B)
    (hb : (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ≠ ∞)
    (a a' : ∀ j, Λ j) (s : Fin S) :
    (∫ x, (q a s x / p s x) * (q a' s x / p s x) ∂(P s : Measure (Ω s))) =
      1 + ∑ j, ∫ x in B s j, (q a s x / p s x - 1) * (q a' s x / p s x - 1)
        ∂(P s : Measure (Ω s)) := by
  have hf := likelihood_memLp μ P Q p q B n hS hm hP hQ hpartition hcell hb a s
  have hg := likelihood_memLp μ P Q p q B n hS hm hP hQ hpartition hcell hb a' s
  have hd := HypercubeDivergenceComponents.likelihood_density
    μ P Q p q B n hS hm hP hQ hpartition hcell hb a s
  have hd' := HypercubeDivergenceComponents.likelihood_density
    μ P Q p q B n hS hm hP hQ hpartition hcell hb a' s
  rw [gram_centering_identity (P s) _ _ hf hg hd.2.2.1 hd'.2.2.1 hd.2.2.2.1 hd'.2.2.2.1,
    partition_centered_gram (P s) _ _ (B s) hf hg (hpartition s)]

-- keep: Currently unused saved-checkpoint/API compatibility endpoint actual_gram_nonnegative in HypercubeGramComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- With [for every `(s : Fin S)`, measurability, pointwise nonnegativity and equality of the law with the reference weighted by that density for `(μ s) (P s) (p s)`](hyp:hP); [for every `(a : (j : Fin m) → Λ j) (s : Fin S)`, measurability, pointwise nonnegativity and equality of the law with the reference weighted by that density for `(μ s) (Q a s) (q a s)`](hyp:hQ); [measurable, pairwise disjoint cells covering each population observation space for `B`](hyp:hpartition); [baseline cell probabilities strictly between zero and one and equality of each alternative cell mass with its baseline mass for `P Q B`](hyp:hcell); [finiteness of `(Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1`](hyp:hb); [the function `a, a'` with input and output type `(j : Fin m) → Λ j`](hyp:a,a'), [The bound `0 ≤ 1 + ∑ j, ∫ (x : Ω s) in B s j, (q a s x / p s x - 1) * (q a' s x / p s x - 1) ∂↑(P s)` holds](goal). -/
lemma actual_gram_nonnegative
    (hP : ∀ s, DensityRepresentative (μ s) (P s) (p s))
    (hQ : ∀ a s, DensityRepresentative (μ s) (Q a s) (q a s))
    (hpartition : Assumptions.HypercubePartition B)
    (hcell : Assumptions.HypercubeCellProbabilities P Q B)
    (hb : (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ≠ ∞)
    (a a' : ∀ j, Λ j) (s : Fin S) :
    0 ≤ 1 + ∑ j, ∫ x in B s j, (q a s x / p s x - 1) * (q a' s x / p s x - 1)
        ∂(P s : Measure (Ω s)) := by
  rw [← actual_gram_identity μ P Q p q B n hS hm hP hQ hpartition hcell hb a a' s]
  exact integral_nonneg fun x => mul_nonneg
    (div_nonneg ((hQ a s).2.1 x) ((hP s).2.1 x))
    (div_nonneg ((hQ a' s).2.1 x) ((hP s).2.1 x))

end Papers.GeneralFunctional.HypercubeGramComponents
