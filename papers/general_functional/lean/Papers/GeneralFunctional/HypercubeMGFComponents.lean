module
public import Papers.GeneralFunctional.HypercubeCoordinateComponents
public import Papers.GeneralFunctional.MixtureGramComponents

public section
open MeasureTheory
open scoped ENNReal BigOperators
namespace Papers.GeneralFunctional.HypercubeMGFComponents

/-- With [for every `(s : Fin S)`, nonnegativity of `w s`](hyp:hw); [for every `(s : Fin S)`, measurability of `(g s)`](hyp:hg); [for every `(s : Fin S) (x : E)`, the bound `|g s x| ≤ b`](hyp:hbound); [for every `(s : Fin S)`, the equality `∫ (x : E), g s x ∂↑ν = 0`](hyp:hmean), [The conclusion gives measurability of `fun x => ∑ s, w s * g s x` and the equality `∫ (x : E), ∑ s, w s * g s x ∂↑ν = 0` and for every `(x : E)`, the bound `|∑ s, w s * g s x| ≤ (∑ s, w s) * b`](goal). -/
lemma weighted_centered_bounds {S : ℕ} {E : Type*} [MeasurableSpace E]
    (ν : ProbabilityMeasure E) (g : Fin S → E → ℝ) (w : Fin S → ℝ)
    (hw : ∀ s, 0 ≤ w s) (b : ℝ)
    (hg : ∀ s, Measurable (g s)) (hbound : ∀ s x, |g s x| ≤ b)
    (hmean : ∀ s, (∫ x, g s x ∂(ν : Measure E)) = 0) :
    Measurable (fun x => ∑ s, w s * g s x) ∧
      (∫ x, (∑ s, w s * g s x) ∂(ν : Measure E)) = 0 ∧
      ∀ x, |∑ s, w s * g s x| ≤ (∑ s, w s) * b := by
  have hi (s : Fin S) : Integrable (g s) (ν : Measure E) :=
    (integrable_const b).mono' (hg s).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hbound s x)
  refine ⟨Finset.measurable_sum _ (fun s _ => (hg s).const_mul (w s)), ?_, ?_⟩
  · rw [integral_finsetSum _ (fun s _ => (hi s).const_mul (w s))]
    simp only [integral_const_mul, hmean, mul_zero, Finset.sum_const_zero]
  · intro x
    calc
      _ ≤ ∑ s, |w s * g s x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s, w s * |g s x| := by simp only [abs_mul, abs_of_nonneg (hw _)]
      _ ≤ ∑ s, w s * b := Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (hbound s x) (hw s)
      _ = _ := (Finset.sum_mul _ _ _).symm

/-- Assume [the indexed family of probability laws `ν` of type `(j : Fin m) → ProbabilityMeasure (E j)`](hyp:ν); [nonnegativity of `pmax`](hyp:hpmax); [nonnegativity of `b`](hyp:hb); [the quantified bounds `∀ (s : Fin S) (j : Fin m), 0 ≤ mass s j`](hyp:hmass); [the quantified bounds `∀ (s : Fin S) (j : Fin m), mass s j ≤ pmax`](hyp:hmax); [the quantified bounds `∀ (s : Fin S), ∑ j, mass s j ≤ 1`](hyp:hrow); [the function `g` with domain and codomain `(j : Fin m) → Fin S → E j → ℝ`](hyp:g); [the quantified measurability requirements `∀ (j : Fin m) (s : Fin S), Measurable (g j s)`](hyp:hg); [the quantified bounds `∀ (j : Fin m) (s : Fin S) (u : E j), |g j s u| ≤ b`](hyp:hbound); [the pointwise identities or nonvanishing requirements `∀ (j : Fin m) (s : Fin S), ∫ (u : E j), g j s u ∂↑(ν j) = 0`](hyp:hmean); [the quantified bounds `∀ (x : (j : Fin m) → E j) (s : Fin S), 0 ≤ 1 + ∑ j, mass s j * g j s (x j)`](hyp:hpos). Then [The integrated coordinate Gram product is bounded by the exponential of half the squared total sample count times the maximum cell mass and squared Gram bound](goal).

In notation: `(∫ (x : (j : Fin m) → E j), ∏ s, (1 + ∑ j, mass s j * g j s (x j)) ^ n s ∂Measure.pi fun j => ↑(ν j)) ≤ Real.exp ((∑ s, ↑(n s)) ^ 2 * pmax * b ^ 2 / 2)`. -/
lemma coordinate_gram_product_bound {S m : ℕ} {E : Fin m → Type*}
    [∀ j, MeasurableSpace (E j)]
    (ν : ∀ j, ProbabilityMeasure (E j)) (n : Fin S → ℕ)
    (mass : Fin S → Fin m → ℝ) (pmax b : ℝ)
    (hpmax : 0 ≤ pmax) (hb : 0 ≤ b)
    (hmass : ∀ s j, 0 ≤ mass s j) (hmax : ∀ s j, mass s j ≤ pmax)
    (hrow : ∀ s, ∑ j, mass s j ≤ 1)
    (g : ∀ j, Fin S → E j → ℝ)
    (hg : ∀ j s, Measurable (g j s))
    (hbound : ∀ j s u, |g j s u| ≤ b)
    (hmean : ∀ j s, (∫ u, g j s u ∂(ν j : Measure (E j))) = 0)
    (hpos : ∀ x : ∀ j, E j, ∀ s, 0 ≤ 1 + ∑ j, mass s j * g j s (x j)) :
    (∫ x : ∀ j, E j, ∏ s, (1 + ∑ j, mass s j * g j s (x j)) ^ n s
      ∂Measure.pi (fun j => (ν j : Measure (E j)))) ≤
      Real.exp ((∑ s, (n s : ℝ)) ^ 2 * pmax * b ^ 2 / 2) := by
  let w : Fin m → Fin S → ℝ := fun j s => (n s : ℝ) * mass s j
  let X : ∀ j, E j → ℝ := fun j x => ∑ s, w j s * g j s x
  let c : Fin m → ℝ := fun j => (∑ s, w j s) * b
  have hw (j : Fin m) (s : Fin S) : 0 ≤ w j s := mul_nonneg (Nat.cast_nonneg _) (hmass s j)
  have hprops (j : Fin m) := weighted_centered_bounds (ν j) (g j) (w j) (hw j)
    b (hg j) (hbound j) (hmean j)
  have hc (j : Fin m) : 0 ≤ c j := mul_nonneg (Finset.sum_nonneg fun s _ => hw j s) hb
  have hlink (x : ∀ j, E j) :
      (∑ s, (n s : ℝ) * (∑ j, mass s j * g j s (x j))) = ∑ j, X j (x j) := by
    dsimp only [X, w]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro s _
    ring
  calc
    _ ≤ Real.exp (∑ j, c j ^ 2 / 2) :=
      MixtureGramComponents.integral_product_gram_le n ν X (fun j => (hprops j).1)
        c hc (fun j => (hprops j).2.2) (fun j => (hprops j).2.1)
        (fun s x => ∑ j, mass s j * g j s (x j)) hpos hlink
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hmass2 := MixtureMGFComponents.sum_sq_column_mass_le n mass pmax hpmax hmass hmax hrow
      calc
        (∑ j, c j ^ 2 / 2) = (∑ j, (∑ s, (n s : ℝ) * mass s j) ^ 2) * b ^ 2 / 2 := by
          dsimp only [c, w]
          simp only [mul_pow]
          rw [← Finset.sum_div, ← Finset.sum_mul]
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hmass2 (sq_nonneg b)) (by norm_num)

variable {S m : ℕ} {Ω : Fin S → Type*} {Λ : Fin m → Type*}
  [∀ s, MeasurableSpace (Ω s)] [∀ j, MeasurableSpace (Λ j)]

/-- Assume [the indexed family `μ : ∀ s, Measure (Ω s)`](hyp:μ), and [the indexed family `P : ∀ s, ProbabilityMeasure (Ω s)`](hyp:P), and [the function `Q` with type `(∀ j, Λ j) → ∀ s, ProbabilityMeasure (Ω s)`](hyp:Q), and [the indexed family `p : ∀ s, Ω s → ℝ`](hyp:p), and [the function `q` with type `(∀ j, Λ j) → ∀ s, Ω s → ℝ`](hyp:q), and [the indexed family `B : ∀ s, Fin m → Set (Ω s)`](hyp:B), and [positivity `0 < S`](hyp:hS), and [positivity `0 < m`](hyp:hm), and [each base cell probability strictly between zero and one, and every alternative having exactly the same cell mass (`Assumptions.HypercubeCellProbabilities P Q B`)](hyp:hcell). Then [The source-derived cell-mass cap is nonnegative and bounds every source cell probability](goal).

The conclusion in notation is `0 ≤ (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).2.1 ∧ ∀ (s : Fin S) (j : Fin m), (↑(P s)).real (B s j) ≤ (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).2.1`. -/
lemma source_cell_mass_bounds
    (μ : ∀ s, Measure (Ω s)) (P : ∀ s, ProbabilityMeasure (Ω s))
    (Q : (∀ j, Λ j) → ∀ s, ProbabilityMeasure (Ω s))
    (p : ∀ s, Ω s → ℝ) (q : (∀ j, Λ j) → ∀ s, Ω s → ℝ)
    (B : ∀ s, Fin m → Set (Ω s)) (n : Fin S → ℕ) (hS : 0 < S) (hm : 0 < m)
    (hcell : Assumptions.HypercubeCellProbabilities P Q B) :
    0 ≤ (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).2.1 ∧
      ∀ s j, (P s : Measure (Ω s)).real (B s j) ≤
        (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).2.1 := by
  have hle (s : Fin S) (j : Fin m) : (P s : Measure (Ω s)).real (B s j) ≤
      (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).2.1 := by
    change _ ≤ ⨆ s, ⨆ j, (P s : Measure (Ω s)).real (B s j)
    have hi : (P s : Measure (Ω s)).real (B s j) ≤
        ⨆ j, (P s : Measure (Ω s)).real (B s j) :=
      le_ciSup (Finite.bddAbove_range (fun k : Fin m => (P s : Measure (Ω s)).real (B s k))) j
    exact hi.trans (le_ciSup (Finite.bddAbove_range
      (fun u : Fin S => ⨆ k : Fin m, (P u : Measure (Ω u)).real (B u k))) s)
  exact ⟨((hcell ⟨0,hS⟩ ⟨0,hm⟩).1.le).trans (hle _ _), hle⟩

/-- Assume [a family of reference measures indexed by the population](hyp:μ); [a probability-law family indexed by the population](hyp:P); [the parameter-indexed family of population probability laws `Q`](hyp:Q); [a family of coordinate prior probability laws](hyp:π); [a real-valued density family indexed by the population](hyp:p); [a vector of coordinate parameters implies a real-valued density family indexed by the population](hyp:q); [a family of cell sets indexed by population and coordinate](hyp:B); [`S` is positive](hyp:hS); [`m` is positive](hyp:hm); [for every `s`, `(p s)` is a density representative of `(P s)` relative to `(μ s)`](hyp:hP); [for every `a s`, `(q a s)` is a density representative of `(Q a s)` relative to `(μ s)`](hyp:hQ); [each population has measurable pairwise disjoint cells whose union is the whole sample space (`Assumptions.HypercubePartition B`)](hyp:hpartition); [each baseline cell probability lies strictly between zero and one and every alternative has exactly that same cell probability (`Assumptions.HypercubeCellProbabilities P Q B`)](hyp:hcell); [the alternative density is jointly measurable in the full parameter vector and observation for each population (`Assumptions.Bk6 q`)](hyp:hjoint); [on each cell the alternative density depends on the parameter vector only through that cell coordinate (`Assumptions.HypercubeCoordinateLocality q B`)](hyp:hlocal); [the reference-almost-everywhere product-prior mean of the alternative density equals the baseline density for every population (`Assumptions.HypercubeCentering μ p q π`)](hyp:hcenter); [`(Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1` differs from `∞`](hyp:hb). Then [The prior average of the product of the full population Gram powers is bounded by the exponential of half the squared total sample count times the maximal cell probability times the squared hypercube divergence size](goal). -/
lemma actual_gram_product_exponential_bound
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
    (∫ x : ∀ j, Λ j × Λ j,
      (∏ s, (∫ z, (q (fun j => (x j).1) s z / p s z) *
        (q (fun j => (x j).2) s z / p s z) ∂(P s : Measure (Ω s))) ^ n s)
      ∂Measure.pi (fun j => (π j : Measure (Λ j)).prod (π j : Measure (Λ j)))) ≤
      Real.exp ((∑ s, (n s : ℝ)) ^ 2 *
        (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).2.1 *
        (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1.toReal ^ 2 / 2) := by
  classical
  let a₀ : ∀ j, Λ j := Classical.choice (HypercubeCoordinateComponents.parameter_base_exists π)
  let ν : ∀ j, ProbabilityMeasure (Λ j × Λ j) := fun j =>
    ⟨(π j : Measure (Λ j)).prod (π j : Measure (Λ j)), by infer_instance⟩
  let mass : Fin S → Fin m → ℝ := fun s j => (P s : Measure (Ω s)).real (B s j)
  let g : ∀ j, Fin S → Λ j × Λ j → ℝ := fun j s u =>
    CoordinateGramComponents.normalizedCellGram (P s) (p s) (fun a => q a s) (B s j)
      (Function.update a₀ j u.1, Function.update a₀ j u.2)
  have hprops (j : Fin m) (s : Fin S) :=
    HypercubeCoordinateComponents.actual_coordinate_gram_properties
      μ P Q π p q B n hS hm hP hQ hpartition hcell hjoint hlocal hcenter hb a₀ s j
  have hcellrep (x : ∀ j, Λ j × Λ j) (s : Fin S) (j : Fin m) :
      mass s j * g j s (x j) =
        ∫ z in B s j, (q (fun j => (x j).1) s z / p s z - 1) *
          (q (fun j => (x j).2) s z / p s z - 1) ∂(P s : Measure (Ω s)) := by
    have he := (hprops j s).2.2.2 (fun j => (x j).1) (fun j => (x j).2)
    change CoordinateGramComponents.normalizedCellGram (P s) (p s) (fun a => q a s)
      (B s j) ((fun j => (x j).1), (fun j => (x j).2)) = g j s (x j) at he
    rw [← he]
    change mass s j * (_ / mass s j) = _
    exact mul_div_cancel₀ _ (ne_of_gt (hcell s j).1)
  have hrep (x : ∀ j, Λ j × Λ j) (s : Fin S) :
      (∫ z, (q (fun j => (x j).1) s z / p s z) *
        (q (fun j => (x j).2) s z / p s z) ∂(P s : Measure (Ω s))) =
      1 + ∑ j, mass s j * g j s (x j) := by
    rw [HypercubeGramComponents.actual_gram_identity μ P Q p q B n hS hm
      hP hQ hpartition hcell hb]
    congr 1
    exact Finset.sum_congr rfl fun j _ => (hcellrep x s j).symm
  have hpos (x : ∀ j, Λ j × Λ j) (s : Fin S) : 0 ≤ 1 + ∑ j, mass s j * g j s (x j) := by
    rw [← hrep x s]
    exact integral_nonneg fun z => mul_nonneg
      (div_nonneg ((hQ _ s).2.1 z) ((hP s).2.1 z))
      (div_nonneg ((hQ _ s).2.1 z) ((hP s).2.1 z))
  have hmass := source_cell_mass_bounds μ P Q p q B n hS hm hcell
  calc
    _ = ∫ x : ∀ j, Λ j × Λ j, ∏ s, (1 + ∑ j, mass s j * g j s (x j)) ^ n s
        ∂Measure.pi (fun j => (ν j : Measure (Λ j × Λ j))) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by simp only [hrep x]
    _ ≤ _ := coordinate_gram_product_bound ν n mass _ _ hmass.1 ENNReal.toReal_nonneg
      (fun s j => (hcell s j).1.le) hmass.2
      (fun s => (HypercubeJointL2Components.partition_mass_sum (P s) (B s) (hpartition s)).le)
      g (fun j s => (hprops j s).1) (fun j s => (hprops j s).2.1)
      (fun j s => (hprops j s).2.2.1) hpos

end Papers.GeneralFunctional.HypercubeMGFComponents
