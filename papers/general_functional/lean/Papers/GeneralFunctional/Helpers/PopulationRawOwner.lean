module
public import Papers.GeneralFunctional.Helpers.AENuisanceVersions
public import Papers.GeneralFunctional.Helpers.Regression

/-! Law-indexed population auxiliary ownership and same-law version agreements. -/

@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.PopulationNuisanceVersions
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
    ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P)
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)

/-- For [references and the full model](hyp:μ₁,μ₂,μW,M,model),
[regression, population auxiliary and fibre classes](hyp:γClass,αClass,Γγ,Γα),
and [fixed slice output maps](hyp:valueγ,valueα), [ownership](goal) identifies
regression under the reference, auxiliary under its candidate marginal, and
raw slice outputs with their fibre classes. It imposes no global reference-L2 auxiliary condition. -/
def RawOwner : Prop :=
  ∀ P Q p q, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q p q →
    Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (γClass P)
      (Definitions.selectedGamma valueγ p) ∧
    Assumptions.IsSelectedL2Version (trainingMarginal P : Measure (Z₁ × Z₂)) (αClass P Q)
      (Definitions.selectedAlpha valueα p q) ∧
    ∀ᵐ z₁ ∂μ₁,
      let slices := Definitions.ConditionalDensitySlices p q z₁
      Assumptions.IsSelectedL2Version μ₂ (Γγ z₁ slices.1) (valueγ z₁ slices.1) ∧
      Assumptions.IsSelectedL2Version μ₂ (Γα z₁ slices.1 slices.2)
        (valueα z₁ slices.1 slices.2)

/-- From [population ownership](hyp:hOwner) and [two admissible presentations of the same laws](hyp:hA,hB),
[the selected regressions agree under the reference and the selected auxiliaries agree under the actual candidate marginal](goal),
for [the laws and supplied densities](hyp:P,Q,pA,qA,pB,qB).
No reference integrability for the auxiliary is inferred. -/
-- keep: Public same-law version-equivalence theorem retained under its original
-- reference/population hypotheses.
lemma versions_agree
    (hOwner : RawOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (pA pB : (Z₁ × Z₂) × W → ℝ) (qA qB : Z₁ × Z₂ → ℝ)
    (hA : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q pA qA)
    (hB : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q pB qB) :
    Definitions.selectedGamma valueγ pA =ᵐ[μ₁.prod μ₂] Definitions.selectedGamma valueγ pB ∧
    Definitions.selectedAlpha valueα pA qA =ᵐ[(trainingMarginal P : Measure (Z₁ × Z₂))]
      Definitions.selectedAlpha valueα pB qB := by
  obtain ⟨hgA, haA, _⟩ := hOwner P Q pA qA hA
  obtain ⟨hgB, haB, _⟩ := hOwner P Q pB qB hB
  exact ⟨selectedVersions_ae_eq (γClass P) _ _ hgA hgB,
    selectedVersions_ae_eq (αClass P Q) _ _ haA haB⟩

end Papers.GeneralFunctional.PopulationNuisanceVersions
