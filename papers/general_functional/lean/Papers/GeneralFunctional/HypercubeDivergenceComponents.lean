module
public import Papers.GeneralFunctional.DensityLikelihoodComponents
public import Papers.GeneralFunctional.ProductLikelihoodComponents
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

public section
open MeasureTheory
open scoped ENNReal BigOperators
namespace Papers.GeneralFunctional.HypercubeDivergenceComponents
variable {S m : ℕ} {Ω : Fin S → Type*} {Λ : Fin m → Type*}
  [∀ s, MeasurableSpace (Ω s)] [∀ j, MeasurableSpace (Λ j)]
  (μ : ∀ s, Measure (Ω s)) (P : ∀ s, ProbabilityMeasure (Ω s))
  (Q : (∀ j, Λ j) → ∀ s, ProbabilityMeasure (Ω s))
  (p : ∀ s, Ω s → ℝ) (q : (∀ j, Λ j) → ∀ s, Ω s → ℝ)
  (B : ∀ s, Fin m → Set (Ω s)) (n : Fin S → ℕ) (hS : 0 < S) (hm : 0 < m)

/-- With [baseline cell probabilities strictly between zero and one and equality of each alternative cell mass with its baseline mass for `P Q B`](hyp:hcell); [the function `a` with input and output type `(j : Fin m) → Λ j`](hyp:a), [The bound `∫⁻ (x : Ω s) in B s j, extendedChiSquareIntegrand (p s x) (q a s x) ∂μ s ≤ ENNReal.ofReal ((↑(P s)).real (B s j)) * (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1` holds](goal). -/
lemma cell_divergence_le
    (hcell : Assumptions.HypercubeCellProbabilities P Q B)
    (a : ∀ j, Λ j) (s : Fin S) (j : Fin m) :
    (∫⁻ x in B s j, extendedChiSquareIntegrand (p s x) (q a s x) ∂μ s) ≤
      ENNReal.ofReal ((P s : Measure (Ω s)).real (B s j)) *
        (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 := by
  let mass := ENNReal.ofReal ((P s : Measure (Ω s)).real (B s j))
  have h0 : mass ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (hcell s j).1)
  have ht : mass ≠ ∞ := ENNReal.ofReal_ne_top
  have hs : mass⁻¹ *
      (∫⁻ x in B s j, extendedChiSquareIntegrand (p s x) (q a s x) ∂μ s) ≤
        (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 :=
    by
      have hbase : ENNReal.ofReal (((P s : Measure (Ω s)).real (B s j))⁻¹) *
          (∫⁻ x in B s j, extendedChiSquareIntegrand (p s x) (q a s x) ∂μ s) ≤
            (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 :=
        le_iSup_of_le s (le_iSup_of_le j (le_iSup_of_le a le_rfl))
      simpa only [mass, ENNReal.ofReal_inv_of_pos (hcell s j).1] using hbase
  have h := mul_le_mul_of_nonneg_left hs (show 0 ≤ mass from bot_le)
  simpa only [← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul] using h

/-- Assume [each baseline cell probability lies strictly between zero and one and every alternative has exactly that same cell probability (`Assumptions.HypercubeCellProbabilities P Q B`)](hyp:hcell); [`(Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1` differs from `∞`](hyp:hb); [a vector of coordinate parameters](hyp:a). Then [The cellwise extended chi-square integral is finite](goal). -/
lemma cell_divergence_ne_top
    (hcell : Assumptions.HypercubeCellProbabilities P Q B)
    (hb : (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ≠ ∞)
    (a : ∀ j, Λ j) (s : Fin S) (j : Fin m) :
    (∫⁻ x in B s j, extendedChiSquareIntegrand (p s x) (q a s x) ∂μ s) ≠ ∞ := by
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb)
    (cell_divergence_le μ P Q p q B n hS hm hcell a s j)

/-- Assume [each population has measurable pairwise disjoint cells whose union is the whole sample space (`Assumptions.HypercubePartition B`)](hyp:hpartition); [each baseline cell probability lies strictly between zero and one and every alternative has exactly that same cell probability (`Assumptions.HypercubeCellProbabilities P Q B`)](hyp:hcell); [`(Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1` differs from `∞`](hyp:hb); [a vector of coordinate parameters](hyp:a). Then [The full reference extended chi-square integral is finite](goal). -/
lemma total_divergence_ne_top
    (hpartition : Assumptions.HypercubePartition B)
    (hcell : Assumptions.HypercubeCellProbabilities P Q B)
    (hb : (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ≠ ∞)
    (a : ∀ j, Λ j) (s : Fin S) :
    (∫⁻ x, extendedChiSquareIntegrand (p s x) (q a s x) ∂μ s) ≠ ∞ := by
  classical
  have hsplit : (∫⁻ x, extendedChiSquareIntegrand (p s x) (q a s x) ∂μ s) =
      ∑ j, ∫⁻ x in B s j, extendedChiSquareIntegrand (p s x) (q a s x) ∂μ s := by
    simpa only [(hpartition s).2.2, Measure.restrict_univ, tsum_fintype] using
      lintegral_iUnion (hpartition s).1 (fun i j hij => (hpartition s).2.1 i j hij)
        (fun x => extendedChiSquareIntegrand (p s x) (q a s x))
  rw [hsplit]
  exact ENNReal.sum_ne_top.mpr fun j _ =>
    cell_divergence_ne_top μ P Q p q B n hS hm hcell hb a s j

/-- With [for every `(s : Fin S)`, measurability, pointwise nonnegativity and equality of the law with the reference weighted by that density for `(μ s) (P s) (p s)`](hyp:hP); [for every `(a : (j : Fin m) → Λ j) (s : Fin S)`, measurability, pointwise nonnegativity and equality of the law with the reference weighted by that density for `(μ s) (Q a s) (q a s)`](hyp:hQ); [measurable, pairwise disjoint cells covering each population observation space for `B`](hyp:hpartition); [baseline cell probabilities strictly between zero and one and equality of each alternative cell mass with its baseline mass for `P Q B`](hyp:hcell); [finiteness of `(Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1`](hyp:hb); [the function `a` with input and output type `(j : Fin m) → Λ j`](hyp:a), [The actual source b, rather than a new moment assumption, supplies a
square-integrable likelihood in every population and parameter](goal). -/
theorem likelihood_square_integrable
    (hP : ∀ s, DensityRepresentative (μ s) (P s) (p s))
    (hQ : ∀ a s, DensityRepresentative (μ s) (Q a s) (q a s))
    (hpartition : Assumptions.HypercubePartition B)
    (hcell : Assumptions.HypercubeCellProbabilities P Q B)
    (hb : (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ≠ ∞)
    (a : ∀ j, Λ j) (s : Fin S) :
    Integrable (fun x => (q a s x / p s x) ^ 2) (P s : Measure (Ω s)) := by
  exact DensityLikelihoodComponents.likelihood_square_integrable_of_finite_chi_square
    (μ s) (P s) (Q a s) (p s) (q a s) (hP s) (hQ a s)
    (total_divergence_ne_top μ P Q p q B n hS hm hpartition hcell hb a s)

/-- Assume [the family of probability density representations `∀ s, DensityRepresentative (μ s) (P s) (p s)`](hyp:hP), and [the family of probability density representations `∀ a s, DensityRepresentative (μ s) (Q a s) (q a s)`](hyp:hQ), and [measurable pairwise disjoint cells covering every sample space (`Assumptions.HypercubePartition B`)](hyp:hpartition), and [each base cell probability strictly between zero and one, and every alternative having exactly the same cell mass (`Assumptions.HypercubeCellProbabilities P Q B`)](hyp:hcell), and [nonvanishing or inequality `(Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ≠ ∞`](hyp:hb), and [the indexed family `a : ∀ j, Λ j`](hyp:a). Then [The likelihood ratio is measurable, nonnegative, integrable with integral one, and represents the alternative law as a density with respect to the base law](goal).

The conclusion in notation is `(Measurable fun x => q a s x / p s x) ∧ (∀ (x : Ω s), 0 ≤ q a s x / p s x) ∧ Integrable (fun x => q a s x / p s x) ↑(P s) ∧ ∫ (x : Ω s), q a s x / p s x ∂↑(P s) = 1 ∧ ↑(Q a s) = (↑(P s)).withDensity fun x => ENNReal.ofReal (q a s x / p s x)`. -/
theorem likelihood_density
    (hP : ∀ s, DensityRepresentative (μ s) (P s) (p s))
    (hQ : ∀ a s, DensityRepresentative (μ s) (Q a s) (q a s))
    (hpartition : Assumptions.HypercubePartition B)
    (hcell : Assumptions.HypercubeCellProbabilities P Q B)
    (hb : (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ≠ ∞)
    (a : ∀ j, Λ j) (s : Fin S) :
    Measurable (fun x => q a s x / p s x) ∧
      (∀ x, 0 ≤ q a s x / p s x) ∧
      Integrable (fun x => q a s x / p s x) (P s : Measure (Ω s)) ∧
      (∫ x, q a s x / p s x ∂(P s : Measure (Ω s))) = 1 ∧
      (Q a s : Measure (Ω s)) = (P s : Measure (Ω s)).withDensity
        (fun x => ENNReal.ofReal (q a s x / p s x)) := by
  exact DensityLikelihoodComponents.density_ratio_of_finite_chi_square
    (μ s) (P s) (Q a s) (p s) (q a s) (hP s) (hQ a s)
    (total_divergence_ne_top μ P Q p q B n hS hm hpartition hcell hb a s)

/-- Assume [the indexed family of probability laws `π` of type `(j : Fin m) → ProbabilityMeasure (Λ j)`](hyp:π); [law-by-law density representation (`∀ (s : Fin S), DensityRepresentative (μ s) (P s) (p s)`)](hyp:hP); [law-by-law density representation (`∀ (a : (j : Fin m) → Λ j) (s : Fin S), DensityRepresentative (μ s) (Q a s) (q a s)`)](hyp:hQ); [a measurable disjoint cell partition for each population (`Assumptions.HypercubePartition B`)](hyp:hpartition); [parameter-independent baseline and alternative cell probabilities (`Assumptions.HypercubeCellProbabilities P Q B`)](hyp:hcell); [joint measurability of the parameter-indexed density separately for each population (`Assumptions.Bk6 q`)](hyp:hjoint); [nonvanishing `(Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ≠ ⊤`](hyp:hb). Then [The entire actual mixture has its product-prior averaged full-experiment
likelihood](goal). This derives the density identity from source hypotheses.

In notation: `(Definitions.HypercubeJointLaws P Q π n).2.2 = (Definitions.HypercubeJointLaws P Q π n).1.withDensity fun x => ∫⁻ (a : (i : Fin m) → Λ i), ENNReal.ofReal (∏ s, ∏ i, q a s (x s i) / p s (x s i)) ∂Measure.pi fun j => ↑(π j)`. -/
theorem joint_mixture_density (π : ∀ j, ProbabilityMeasure (Λ j))
    (hP : ∀ s, DensityRepresentative (μ s) (P s) (p s))
    (hQ : ∀ a s, DensityRepresentative (μ s) (Q a s) (q a s))
    (hpartition : Assumptions.HypercubePartition B)
    (hcell : Assumptions.HypercubeCellProbabilities P Q B)
    (hjoint : Assumptions.Bk6 q)
    (hb : (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ≠ ∞) :
    (Definitions.HypercubeJointLaws P Q π n).2.2 =
      (Definitions.HypercubeJointLaws P Q π n).1.withDensity
        (fun x => ∫⁻ a, ENNReal.ofReal
          (∏ s, ∏ i : Fin (n s), q a s (x s i) / p s (x s i))
            ∂Measure.pi (fun j => (π j : Measure (Λ j)))) := by
  have hr : ∀ s, Measurable (fun ax : (∀ j, Λ j) × Ω s => q ax.1 s ax.2 / p s ax.2) :=
    fun s => (hjoint s).div ((hP s).1.comp measurable_snd)
  have hdata := likelihood_density μ P Q p q B n hS hm hP hQ hpartition hcell hb
  exact ProductLikelihoodComponents.mixture_independent_samples_density
    (Measure.pi (fun j => (π j : Measure (Λ j)))) P Q
    (fun a s x => q a s x / p s x) hr
    (fun a s => (hdata a s).2.1) (fun a s => (hdata a s).2.2.2.2) n

end Papers.GeneralFunctional.HypercubeDivergenceComponents
