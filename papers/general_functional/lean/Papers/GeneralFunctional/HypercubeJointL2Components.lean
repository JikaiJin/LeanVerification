module
public import Papers.GeneralFunctional.HypercubePriorComponents
public import Mathlib.MeasureTheory.Integral.Prod

public section
open MeasureTheory
open scoped ENNReal BigOperators
namespace Papers.GeneralFunctional.HypercubeJointL2Components

/-- Assume [nonvanishing or inequality `(∀ j, MeasurableSet (B j)) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧ (⋃ j, B j) = Set.univ`](hyp:hpart). Then [The probabilities of the partition cells sum to one](goal).

The conclusion in notation is `∑ j, (↑P).real (B j) = 1`. -/
lemma partition_mass_sum {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (B : Fin m → Set Ω)
    (hpart : (∀ j, MeasurableSet (B j)) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧ (⋃ j, B j) = Set.univ) :
    (∑ j, (P : Measure Ω).real (B j)) = 1 := by
  have heq := integral_iUnion_fintype (μ := (P : Measure Ω)) (f := fun _ => (1 : ℝ))
    hpart.1 (fun i j hij => hpart.2.1 i j hij) (fun _ => integrable_const 1)
  simpa [hpart.2.2, integral_const, measureReal_def,
    Measure.restrict_apply MeasurableSet.univ] using heq.symm

variable {S m : ℕ} {Ω : Fin S → Type*} {Λ : Fin m → Type*}
  [∀ s, MeasurableSpace (Ω s)] [∀ j, MeasurableSpace (Λ j)]
  (μ : ∀ s, Measure (Ω s)) (P : ∀ s, ProbabilityMeasure (Ω s))
  (Q : (∀ j, Λ j) → ∀ s, ProbabilityMeasure (Ω s))
  (p : ∀ s, Ω s → ℝ) (q : (∀ j, Λ j) → ∀ s, Ω s → ℝ)
  (B : ∀ s, Fin m → Set (Ω s)) (n : Fin S → ℕ) (hS : 0 < S) (hm : 0 < m)

/-- With [for every `(s : Fin S)`, measurability, pointwise nonnegativity and equality of the law with the reference weighted by that density for `(μ s) (P s) (p s)`](hyp:hP); [for every `(a : (j : Fin m) → Λ j) (s : Fin S)`, measurability, pointwise nonnegativity and equality of the law with the reference weighted by that density for `(μ s) (Q a s) (q a s)`](hyp:hQ); [measurable, pairwise disjoint cells covering each population observation space for `B`](hyp:hpartition); [baseline cell probabilities strictly between zero and one and equality of each alternative cell mass with its baseline mass for `P Q B`](hyp:hcell); [finiteness of `(Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1`](hyp:hb); [the function `a` with input and output type `(j : Fin m) → Λ j`](hyp:a), [The bound `∫ (x : Ω s), (q a s x / p s x - 1) ^ 2 ∂↑(P s) ≤ (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1.toReal` holds](goal). -/
lemma total_squared_error_budget
    (hP : ∀ s, DensityRepresentative (μ s) (P s) (p s))
    (hQ : ∀ a s, DensityRepresentative (μ s) (Q a s) (q a s))
    (hpartition : Assumptions.HypercubePartition B)
    (hcell : Assumptions.HypercubeCellProbabilities P Q B)
    (hb : (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ≠ ∞)
    (a : ∀ j, Λ j) (s : Fin S) :
    (∫ x, (q a s x / p s x - 1) ^ 2 ∂(P s : Measure (Ω s))) ≤
      (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1.toReal := by
  have hf := HypercubeGramComponents.likelihood_memLp
    μ P Q p q B n hS hm hP hQ hpartition hcell hb a s
  calc
    _ = ∑ j, ∫ x in B s j, (q a s x / p s x - 1) ^ 2 ∂(P s : Measure (Ω s)) := by
      simpa only [pow_two] using HypercubeGramComponents.partition_centered_gram
        (P s) _ _ (B s) hf hf (hpartition s)
    _ ≤ ∑ j, (P s : Measure (Ω s)).real (B s j) *
        (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1.toReal := by
      exact Finset.sum_le_sum fun j _ => HypercubeCellComponents.squared_error_budget
        μ P Q p q B n hS hm hP hQ hpartition hcell hb a s j
    _ = _ := by rw [← Finset.sum_mul, partition_mass_sum (P s) (B s) (hpartition s), one_mul]

-- keep: Currently unused saved-checkpoint/API compatibility endpoint joint_centered_square_integrable in HypercubeJointL2Components; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [the single joint probability law `ρ` on the complete coordinate parameter vector](hyp:ρ); [law-by-law density representation (`∀ (s : Fin S), DensityRepresentative (μ s) (P s) (p s)`)](hyp:hP); [law-by-law density representation (`∀ (a : (j : Fin m) → Λ j) (s : Fin S), DensityRepresentative (μ s) (Q a s) (q a s)`)](hyp:hQ); [a measurable disjoint cell partition for each population (`Assumptions.HypercubePartition B`)](hyp:hpartition); [parameter-independent baseline and alternative cell probabilities (`Assumptions.HypercubeCellProbabilities P Q B`)](hyp:hcell); [joint measurability of the parameter-indexed density separately for each population (`Assumptions.Bk6 q`)](hyp:hjoint); [nonvanishing `(Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ≠ ⊤`](hyp:hb). Then [The centered likelihood square is jointly integrable under the prior and baseline product law](goal).

In notation: `Integrable (fun ax => (q ax.1 s ax.2 / p s ax.2 - 1) ^ 2) ((↑ρ).prod ↑(P s))`. -/
lemma joint_centered_square_integrable
    (ρ : ProbabilityMeasure (∀ j, Λ j))
    (hP : ∀ s, DensityRepresentative (μ s) (P s) (p s))
    (hQ : ∀ a s, DensityRepresentative (μ s) (Q a s) (q a s))
    (hpartition : Assumptions.HypercubePartition B)
    (hcell : Assumptions.HypercubeCellProbabilities P Q B)
    (hjoint : Assumptions.Bk6 q)
    (hb : (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ≠ ∞)
    (s : Fin S) :
    Integrable (fun ax : (∀ j, Λ j) × Ω s => (q ax.1 s ax.2 / p s ax.2 - 1) ^ 2)
      ((ρ : Measure _).prod (P s : Measure (Ω s))) := by
  let F : (∀ j, Λ j) × Ω s → ℝ := fun ax => (q ax.1 s ax.2 / p s ax.2 - 1) ^ 2
  have hF : Measurable F :=
    (((hjoint s).div ((hP s).1.comp measurable_snd)).sub measurable_const).pow_const 2
  apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
  constructor
  · exact Filter.Eventually.of_forall fun a => by
      have h := HypercubeGramComponents.likelihood_memLp
        μ P Q p q B n hS hm hP hQ hpartition hcell hb a s
      exact (memLp_two_iff_integrable_sq (h.sub (memLp_const (1 : ℝ))).1).mp
        (h.sub (memLp_const (1 : ℝ)))
  · have hmI := hF.norm.stronglyMeasurable.integral_prod_right' (ν := (P s : Measure (Ω s)))
    apply (integrable_const (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1.toReal).mono'
      hmI.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun a => by
      change ‖∫ x, ‖(q a s x / p s x - 1) ^ 2‖ ∂(P s : Measure (Ω s))‖ ≤ _
      simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (q a s _ / p s _ - 1))]
      rw [abs_of_nonneg (integral_nonneg fun x => sq_nonneg (q a s x / p s x - 1))]
      exact total_squared_error_budget μ P Q p q B n hS hm hP hQ hpartition hcell hb a s

end Papers.GeneralFunctional.HypercubeJointL2Components
