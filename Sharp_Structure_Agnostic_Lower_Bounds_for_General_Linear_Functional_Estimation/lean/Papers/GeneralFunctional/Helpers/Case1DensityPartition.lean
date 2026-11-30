module

public import Papers.GeneralFunctional.Helpers.Alternatives

/-!
# Density balances used by the Case 1 Hellinger calculation

Only the three training and three target density balances enter this calculation.
The target-slice derivative balances remain part of the separate gap argument.
-/

@[expose] public section

open MeasureTheory

namespace Papers.GeneralFunctional.Assumptions

/-- For [the three reference measures](hyp:μ₁,μ₂,μW), [the anchor densities](hyp:p,q), [two perturbation pairs](hyp:d₀,d₁), and [paired covariate cells](hyp:B), [the density-partition condition](goal) requires [each of the three training weights](step:1) and [each of the three target weights](step:2) to be integrable and have equal integrals across all cells. -/
def Case1DensityPartition {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W) {m : ℕ}
    (B : Fin m × Bool → Set Z₁) : Prop :=
  (∀ f ∈ ({p, d₀.1, d₁.1} : Set (((Z₁ × Z₂) × W) → ℝ)),
    Integrable f ((μ₁.prod μ₂).prod μW) ∧ ∀ j,
      (∫ o in {o | o.1.1 ∈ B j}, f o ∂(μ₁.prod μ₂).prod μW) =
        ((2 * m : ℕ) : ℝ)⁻¹ * ∫ o, f o ∂(μ₁.prod μ₂).prod μW) ∧
  (∀ f ∈ ({q, d₀.2, d₁.2} : Set ((Z₁ × Z₂) → ℝ)),
    Integrable f (μ₁.prod μ₂) ∧ ∀ j,
      (∫ z in {z | z.1 ∈ B j}, f z ∂μ₁.prod μ₂) =
        ((2 * m : ℕ) : ℝ)⁻¹ * ∫ z, f z ∂μ₁.prod μ₂)

end Papers.GeneralFunctional.Assumptions
