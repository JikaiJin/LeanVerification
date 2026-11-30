module
public import Papers.GeneralFunctional.T19
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Logic.Function.Basic
public section
open MeasureTheory
open scoped BigOperators
namespace Papers.GeneralFunctional.SimultaneousBalanceComponents

/-- Assume [absolute integrability (`Integrable f (μ.prod ν)`)](hyp:hf). Then [The integral over a first-coordinate cylinder equals the iterated integral over its base and second coordinate](goal).

In notation: `∫ (z : E × F) in {z | z.1 ∈ B}, f z ∂μ.prod ν = ∫ (x : E) in B, ∫ (y : F), f (x, y) ∂ν ∂μ`. -/
lemma cylinder_integral {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) (ν : Measure F) [SigmaFinite μ] [SigmaFinite ν]
    (f : E × F → ℝ) (hf : Integrable f (μ.prod ν)) (B : Set E) :
    (∫ z in {z : E × F | z.1 ∈ B}, f z ∂μ.prod ν) =
      ∫ x in B, ∫ y, f (x, y) ∂ν ∂μ := by
  have heq : {z : E × F | z.1 ∈ B} = B ×ˢ Set.univ := by
    ext z
    simp
  rw [heq, setIntegral_prod f hf.integrableOn]
  simp only [Measure.restrict_univ]

/-- Assume [integrability expressed by `Integrable f ((μ.prod ν).prod κ)`](hyp:hf). Then [Integration on a double cylinder under the triple product measure equals the displayed iterated integral over its base set](goal).

The conclusion in notation is `∫ (z : (E × F) × G) in {z | z.1.1 ∈ B}, f z ∂(μ.prod ν).prod κ = ∫ (x : E) in B, ∫ (y : F), ∫ (w : G), f ((x, y), w) ∂κ ∂ν ∂μ`. -/
lemma double_cylinder_integral {E F G : Type*}
    [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace G]
    (μ : Measure E) (ν : Measure F) (κ : Measure G)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite κ]
    (f : (E × F) × G → ℝ) (hf : Integrable f ((μ.prod ν).prod κ)) (B : Set E) :
    (∫ z in {z : (E × F) × G | z.1.1 ∈ B}, f z ∂(μ.prod ν).prod κ) =
      ∫ x in B, ∫ y, ∫ w, f ((x, y), w) ∂κ ∂ν ∂μ := by
  calc
    _ = ∫ z in {z : E × F | z.1 ∈ B}, ∫ w, f (z, w) ∂κ ∂μ.prod ν :=
      cylinder_integral (μ.prod ν) κ f hf {z | z.1 ∈ B}
    _ = _ := cylinder_integral μ ν (fun z => ∫ w, f (z, w) ∂κ) hf.integral_prod_left B

/-- Assume [the specified measure nondegeneracy structure at the canonical nondegeneracy index (`Assumptions.CondSpaceNontrivial μ`)](hyp:hnondeg), and [the integrability requirements `∀ i, Integrable (w i) μ`](hyp:hw), and [the quantitative bound `Fintype.card I ≤ 9`](hyp:hcard). Then [There is a measurable partition into 2^r pairwise disjoint cells covering the whole space such that each cell carries exactly 1/2^r of the integral of every function in the finite indexed weight family](goal).

The conclusion in notation is `∃ B, (∀ (j : Fin (2 ^ r)), MeasurableSet (B j)) ∧ (∀ (i j : Fin (2 ^ r)), i ≠ j → Disjoint (B i) (B j)) ∧ ⋃ j, B j = Set.univ ∧ ∀ (j : Fin (2 ^ r)) (i : I), ∫ (x : Z) in B j, w i x ∂μ = (↑(2 ^ r))⁻¹ * ∫ (x : Z), w i x ∂μ`. -/
lemma finite_family_balance {Z I : Type*} [MeasurableSpace Z] [Fintype I]
    (μ : Measure Z) (hnondeg : Assumptions.CondSpaceNontrivial μ)
    (w : I → Z → ℝ) (hw : ∀ i, Integrable (w i) μ)
    (hcard : Fintype.card I ≤ 9) (r : ℕ) :
    ∃ B : Fin (2 ^ r) → Set Z,
      (∀ j, MeasurableSet (B j)) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (⋃ j, B j) = Set.univ ∧
      ∀ j i, (∫ x in B j, w i x ∂μ) =
        ((2 ^ r : ℕ) : ℝ)⁻¹ * ∫ x, w i x ∂μ := by
  classical
  let e : I ↪ Fin 9 := (Fintype.equivFin I).toEmbedding.trans (Fin.castLEEmb hcard)
  let padded : Fin 9 → Z → ℝ := Function.extend e w (fun _ => 0)
  have hpadded (i : I) : padded (e i) = w i := e.injective.extend_apply _ _ i
  have hi (j : Fin 9) : Integrable (padded j) μ := by
    by_cases h : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := h
      rw [hpadded]
      exact hw i
    · simp only [padded, Function.extend_apply' _ _ _ h]
      exact integrable_zero _ _ _
  obtain ⟨f, hf⟩ := hnondeg.family
  have hf' : Assumptions.HamSandwichFunctionFamily μ 9 f := hf
  obtain ⟨B, hB, hd, hc, hb⟩ :=
    TopologyComponents.iterated_signed_bisection μ 9 f padded hf' hi r
  refine ⟨B, hB, hd, hc, ?_⟩
  intro j i
  simpa only [hpadded, one_div] using hb j (e i)

end Papers.GeneralFunctional.SimultaneousBalanceComponents
