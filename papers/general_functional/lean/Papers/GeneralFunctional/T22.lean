module

public import Papers.GeneralFunctional.T19
public import Papers.GeneralFunctional.Helpers.GeneralReadings
public import Papers.GeneralFunctional.SimultaneousBalanceComponents

/-!
# Simultaneous training, target, and slicing balance
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional


-- keep: Currently unused saved-checkpoint/API compatibility endpoint CorHamSandwich in T22; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- With [a bounded measurable order-ten family whose nonzero linear combinations have null zero sets for `μ₁`](hyp:hnondeg); [the partition exponent r being strictly positive](hyp:hr); [absolute integrability of all training, target and slicing weights under their respective references and a combined weight count at most nine](hyp:hweights), [There is a measurable partition into 2^r cells, disjoint and covering the whole covariate space, such that each cell receives exactly 2^(-r) of every training-cylinder integral, target-cylinder integral and slicing-weight integral](goal).

The full partition and all three families of balanced integrals. -/
theorem CorHamSandwich {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (hnondeg : Assumptions.CondSpaceNontrivial μ₁)
    (L K J r : ℕ) (hr : Assumptions.Pin50 r)
    (training : Fin L → ((Z₁ × Z₂) × W) → ℝ)
    (target : Fin K → (Z₁ × Z₂) → ℝ) (slicing : Fin J → Z₁ → ℝ)
    (hweights : Assumptions.HamSandwichWeightCount μ₁ ((μ₁.prod μ₂).prod μW)
      (μ₁.prod μ₂) L K J training target slicing) :
    ∃ B : Fin (2 ^ r) → Set Z₁,
      (∀ j, MeasurableSet (B j)) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (⋃ j, B j) = Set.univ ∧
      (∀ j i, (∫ o in {o | o.1.1 ∈ B j}, training i o ∂(μ₁.prod μ₂).prod μW) =
        ((2 ^ r : ℕ) : ℝ)⁻¹ * ∫ o, training i o ∂(μ₁.prod μ₂).prod μW) ∧
      (∀ j i, (∫ z in {z | z.1 ∈ B j}, target i z ∂μ₁.prod μ₂) =
        ((2 ^ r : ℕ) : ℝ)⁻¹ * ∫ z, target i z ∂μ₁.prod μ₂) ∧
      (∀ j i, (∫ x in B j, slicing i x ∂μ₁) =
        ((2 ^ r : ℕ) : ℝ)⁻¹ * ∫ x, slicing i x ∂μ₁) := by
  classical
  have _ := hr
  let tw : Fin L → Z₁ → ℝ := fun i x => ∫ y, ∫ w, training i ((x, y), w) ∂μW ∂μ₂
  let qw : Fin K → Z₁ → ℝ := fun i x => ∫ y, target i (x, y) ∂μ₂
  let weights : ((Fin L ⊕ Fin K) ⊕ Fin J) → Z₁ → ℝ :=
    Sum.elim (Sum.elim tw qw) slicing
  have hint : ∀ i, Integrable (weights i) μ₁ := by
    intro i
    rcases i with (i | i) | i
    · exact (hweights.1 i).integral_prod_left.integral_prod_left
    · exact (hweights.2.1 i).integral_prod_left
    · exact hweights.2.2.1 i
  have hcard : Fintype.card ((Fin L ⊕ Fin K) ⊕ Fin J) ≤ 9 := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using hweights.2.2.2
  obtain ⟨B, hB, hd, hc, hb⟩ :=
    SimultaneousBalanceComponents.finite_family_balance μ₁ hnondeg weights hint hcard r
  refine ⟨B, hB, hd, hc, ?_, ?_, ?_⟩
  · intro j i
    calc
      _ = ∫ x in B j, tw i x ∂μ₁ :=
        SimultaneousBalanceComponents.double_cylinder_integral μ₁ μ₂ μW
          (training i) (hweights.1 i) (B j)
      _ = ((2 ^ r : ℕ) : ℝ)⁻¹ * ∫ x, tw i x ∂μ₁ := hb j (Sum.inl (Sum.inl i))
      _ = _ := by
        rw [integral_prod (training i) (hweights.1 i),
          integral_prod (fun z => ∫ w, training i (z, w) ∂μW) (hweights.1 i).integral_prod_left]
  · intro j i
    calc
      _ = ∫ x in B j, qw i x ∂μ₁ :=
        SimultaneousBalanceComponents.cylinder_integral μ₁ μ₂ (target i) (hweights.2.1 i) (B j)
      _ = ((2 ^ r : ℕ) : ℝ)⁻¹ * ∫ x, qw i x ∂μ₁ := hb j (Sum.inl (Sum.inr i))
      _ = _ := by rw [integral_prod (target i) (hweights.2.1 i)]
  · intro j i
    exact hb j (Sum.inr i)


end Papers.GeneralFunctional
