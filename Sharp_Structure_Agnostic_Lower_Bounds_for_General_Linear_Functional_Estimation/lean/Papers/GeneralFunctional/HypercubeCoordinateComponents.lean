module
public import Papers.GeneralFunctional.CoordinateGramComponents

public section
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.HypercubeCoordinateComponents
variable {S m : ℕ} {Ω : Fin S → Type*} {Λ : Fin m → Type*}
  [∀ s, MeasurableSpace (Ω s)] [∀ j, MeasurableSpace (Λ j)]

/-- Assume [the indexed family `π : ∀ j, ProbabilityMeasure (Λ j)`](hyp:π). Then [Every coordinate parameter space is simultaneously inhabited](goal).

The conclusion in notation is `Nonempty ((j : Fin m) → Λ j)`. -/
lemma parameter_base_exists (π : ∀ j, ProbabilityMeasure (Λ j)) :
    Nonempty (∀ j, Λ j) := by
  classical
  exact ⟨fun j => Classical.choice (nonempty_of_isProbabilityMeasure (π j : Measure (Λ j)))⟩

/-- Assume [the function `μ` with domain and codomain `(s : Fin S) → Measure (Ω s)`](hyp:μ); [the indexed family of probability laws `P` of type `(s : Fin S) → ProbabilityMeasure (Ω s)`](hyp:P); [the indexed family of probability laws `Q` of type `((j : Fin m) → Λ j) → (s : Fin S) → ProbabilityMeasure (Ω s)`](hyp:Q); [the indexed family of probability laws `π` of type `(j : Fin m) → ProbabilityMeasure (Λ j)`](hyp:π); [the function `p` with domain and codomain `(s : Fin S) → Ω s → ℝ`](hyp:p); [the function `q` with domain and codomain `((j : Fin m) → Λ j) → (s : Fin S) → Ω s → ℝ`](hyp:q); [the function `B` with domain and codomain `(s : Fin S) → Fin m → Set (Ω s)`](hyp:B); [positivity of `S`](hyp:hS); [positivity of `m`](hyp:hm); [law-by-law density representation (`∀ (s : Fin S), DensityRepresentative (μ s) (P s) (p s)`)](hyp:hP); [law-by-law density representation (`∀ (a : (j : Fin m) → Λ j) (s : Fin S), DensityRepresentative (μ s) (Q a s) (q a s)`)](hyp:hQ); [a measurable disjoint cell partition for each population (`Assumptions.HypercubePartition B`)](hyp:hpartition); [parameter-independent baseline and alternative cell probabilities (`Assumptions.HypercubeCellProbabilities P Q B`)](hyp:hcell); [joint measurability of the parameter-indexed density separately for each population (`Assumptions.Bk6 q`)](hyp:hjoint); [dependence of each cell density only on its corresponding parameter coordinate (`Assumptions.HypercubeCoordinateLocality q B`)](hyp:hlocal); [prior averaging of each alternative density to its baseline density (`Assumptions.HypercubeCentering μ p q π`)](hyp:hcenter); [nonvanishing `(Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ≠ ⊤`](hyp:hb); [the function `a₀` with domain and codomain `(j : Fin m) → Λ j`](hyp:a₀). Then [The normalized cell Gram has a measurable coordinate representation, uniformly bounded by the actual divergence budget, with zero product-prior mean and exact representation for every full parameter pair](goal).

In notation: `have G := CoordinateGramComponents.normalizedCellGram (P s) (p s) (fun a => q a s) (B s j); have g := fun u => G (Function.update a₀ j u.1, Function.update a₀ j u.2); Measurable g ∧ (∀ (u : Λ j × Λ j), |g u| ≤ (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1.toReal) ∧ ∫ (u : Λ j × Λ j), g u ∂(↑(π j)).prod ↑(π j) = 0 ∧ ∀ (a b : (j : Fin m) → Λ j), G (a, b) = g (a j, b j)`. -/
lemma actual_coordinate_gram_properties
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
    (hb : (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ≠ ∞)
    (a₀ : ∀ j, Λ j) (s : Fin S) (j : Fin m) :
    let G := CoordinateGramComponents.normalizedCellGram (P s) (p s) (fun a => q a s) (B s j)
    let g : Λ j × Λ j → ℝ := fun u => G
      (Function.update a₀ j u.1, Function.update a₀ j u.2)
    Measurable g ∧
      (∀ u, |g u| ≤ (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1.toReal) ∧
      (∫ u, g u ∂(π j : Measure (Λ j)).prod (π j : Measure (Λ j))) = 0 ∧
      ∀ a b, G (a,b) = g (a j,b j) := by
  classical
  dsimp only
  have hG := CoordinateGramComponents.measurable_normalizedCellGram
    (P s) (p s) (fun a => q a s) (B s j) (hP s).1 (hjoint s)
  have hf := fun a b => CoordinateGramComponents.normalizedCellGram_coordinate
    (P s) (p s) (fun a => q a s) (B s j) ((hpartition s).1 j) j
    (hlocal s j) a₀ a b
  refine ⟨CoordinateGramComponents.measurable_coordinate_gram
    (P s) (p s) (fun a => q a s) (B s j) (hP s).1 (hjoint s) a₀ j, ?_, ?_, hf⟩
  · intro u
    exact HypercubeCellComponents.normalized_actual_cell_gram_bound
      μ P Q p q B n hS hm hP hQ hpartition hcell hb
      (Function.update a₀ j u.1) (Function.update a₀ j u.2) s j
  · rw [CoordinateGramComponents.coordinate_integral_transport π _ hG a₀ j hf]
    let ρ : ProbabilityMeasure (∀ j, Λ j) :=
      ⟨Measure.pi (fun k => (π k : Measure (Λ k))), by infer_instance⟩
    exact HypercubeGramAverageComponents.normalized_actual_cell_gram_prior_mean_zero
      μ P Q p q B n hS hm ρ hP hQ hpartition hcell hjoint hcenter hb s j

end Papers.GeneralFunctional.HypercubeCoordinateComponents
