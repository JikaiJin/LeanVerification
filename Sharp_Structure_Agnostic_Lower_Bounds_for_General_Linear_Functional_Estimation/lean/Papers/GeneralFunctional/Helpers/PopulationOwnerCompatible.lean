module
public import Papers.GeneralFunctional.Helpers.PopulationRawOwner

/-! Population auxiliary versions on complete original and centered-modulation presentation families. -/

@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.PopulationNuisanceVersions
open Papers.GeneralFunctional.Assumptions
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- For [the reference measures and raw slice class](hyp:μ₁,μ₂,μW,M),
[the full model, reference regression, population auxiliary and fibre classes](hyp:model,γClass,αClass,Γγ,Γα),
[the fixed slice maps and specified density representatives](hyp:valueγ,valueα,pStat,qStat),
and [the anchor laws](hyp:Phat,Qhat),
[record law-indexed nuisance versions and one common presentation on each entire
original and centered bounded-modulation family](goal).
The common-presentation promise requires model membership and density representation,
without requiring the specified raw anchor to belong to the slice class. -/
-- @node: ass:bk-owner-1
def CompatibleOwner (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P)
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (pStat : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (qStat : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (Qhat : ProbabilityMeasure (Z₁ × Z₂)) : Prop :=
  (∀ P Q p q, AdmissiblePresentation μ₁ μ₂ μW M model P Q p q →
    IsSelectedL2Version (μ₁.prod μ₂) (γClass P) (Definitions.selectedGamma valueγ p) ∧
    IsSelectedL2Version (trainingMarginal P : Measure (Z₁ × Z₂)) (αClass P Q) (Definitions.selectedAlpha valueα p q) ∧
    ∀ᵐ z₁ ∂μ₁,
      let slices := Definitions.ConditionalDensitySlices p q z₁
      IsSelectedL2Version μ₂ (Γγ z₁ slices.1) (valueγ z₁ slices.1) ∧
      IsSelectedL2Version μ₂ (Γα z₁ slices.1 slices.2) (valueα z₁ slices.1 slices.2)) ∧
    ∀ (g : (Z₁ × Z₂) × W → ℝ) (k : Z₁ × Z₂ → ℝ) (a rmod : ℝ),
      (Phat,Qhat) ∈ model →
      RepresentsDensity ((μ₁.prod μ₂).prod μW) Phat (pStat Phat) →
      RepresentsDensity (μ₁.prod μ₂) Qhat (qStat Qhat) →
      Measurable g → Integrable g ((μ₁.prod μ₂).prod μW) →
      Measurable k → Integrable k (μ₁.prod μ₂) →
      eLpNorm g ⊤ ((μ₁.prod μ₂).prod μW) < ⊤ →
      eLpNorm k ⊤ (μ₁.prod μ₂) < ⊤ →
      0 < a → 0 ≤ rmod →
      (∀ t : ℝ, |t| ≤ a →
        (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ g) t : Measure _).toSignedMeasure =
          (Phat : Measure _).toSignedMeasure + t • ((μ₁.prod μ₂).prod μW).withDensityᵥ g ∧
        (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ k) t : Measure _).toSignedMeasure =
          (Qhat : Measure _).toSignedMeasure + t • (μ₁.prod μ₂).withDensityᵥ k ∧
        (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ g) t,
          signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ k) t) ∈ model) →
      (∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → 0 < C → (∀ z, |ψ z| ≤ C) →
        let Gψ := ((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1 * g o)
        let Kψ := (μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)
        Gψ Set.univ = 0 → Kψ Set.univ = 0 → ∀ s : ℝ, |s| ≤ C⁻¹ * rmod →
          (signedPathLaw Phat Gψ s : Measure _).toSignedMeasure =
            (Phat : Measure _).toSignedMeasure + s • Gψ ∧
          (signedPathLaw Qhat Kψ s : Measure _).toSignedMeasure =
            (Qhat : Measure _).toSignedMeasure + s • Kψ ∧
          (signedPathLaw Phat Gψ s, signedPathLaw Qhat Kψ s) ∈ model) →
      ∃ (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)
        (g0 : (Z₁ × Z₂) × W → ℝ) (k0 : Z₁ × Z₂ → ℝ),
        p0 =ᵐ[((μ₁.prod μ₂).prod μW)] pStat Phat ∧
        q0 =ᵐ[μ₁.prod μ₂] qStat Qhat ∧
        g0 =ᵐ[((μ₁.prod μ₂).prod μW)] g ∧ k0 =ᵐ[μ₁.prod μ₂] k ∧
        (∀ t : ℝ, |t| ≤ a →
          let P := signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ g) t
          let Q := signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ k) t
          let p := Definitions.affineDensity p0 g0 t
          let q := Definitions.affineDensity q0 k0 t
          AdmissiblePresentation μ₁ μ₂ μW M model P Q p q ∧
          RepresentsDensity ((μ₁.prod μ₂).prod μW) P
            (Definitions.affineDensity (pStat Phat) g t) ∧
          RepresentsDensity (μ₁.prod μ₂) Q (Definitions.affineDensity (qStat Qhat) k t) ∧
          IsSelectedL2Version (μ₁.prod μ₂) (γClass P) (Definitions.selectedGamma valueγ p) ∧
          IsSelectedL2Version (trainingMarginal P : Measure (Z₁ × Z₂)) (αClass P Q)
              (Definitions.selectedAlpha valueα p q)) ∧
        (∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → 0 < C → (∀ z, |ψ z| ≤ C) →
          let Gψ := ((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1 * g o)
          let Kψ := (μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)
          Gψ Set.univ = 0 → Kψ Set.univ = 0 → ∀ s : ℝ, |s| ≤ C⁻¹ * rmod →
            let P := signedPathLaw Phat Gψ s
            let Q := signedPathLaw Qhat Kψ s
            let p := Definitions.affineDensity p0 (fun o => ψ o.1.1 * g0 o) s
            let q := Definitions.affineDensity q0 (fun z => ψ z.1 * k0 z) s
            AdmissiblePresentation μ₁ μ₂ μW M model P Q p q ∧
            RepresentsDensity ((μ₁.prod μ₂).prod μW) P
              (Definitions.affineDensity (pStat Phat) (fun o => ψ o.1.1 * g o) s) ∧
            RepresentsDensity (μ₁.prod μ₂) Q
              (Definitions.affineDensity (qStat Qhat) (fun z => ψ z.1 * k z) s) ∧
            IsSelectedL2Version (μ₁.prod μ₂) (γClass P)
              (Definitions.selectedGamma valueγ p) ∧
            IsSelectedL2Version (trainingMarginal P : Measure (Z₁ × Z₂)) (αClass P Q)
              (Definitions.selectedAlpha valueα p q))

/-- For [the references, raw slice class and law model](hyp:μ₁,μ₂,μW,M,model), [reference-domain regression and population-domain auxiliary classes](hyp:γClass,αClass), [the fibre classes](hyp:Γγ,Γα), [fixed slice maps and density representatives](hyp:valueγ,valueα,pStat,qStat), and [anchor laws](hyp:Phat,Qhat), [the compatible owner](hyp:h) [supplies the same regression-reference, auxiliary-population and fibre version agreements](goal). Its complete common-presentation intervals remain available in the second clause. -/
-- keep: Public compatible-owner to raw-owner projection retained as an intentional
-- interface endpoint.
lemma compatible_raw (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P)
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (pStat : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (qStat : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (h : CompatibleOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα pStat qStat Phat Qhat) :
    RawOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα := h.1

end Papers.GeneralFunctional.PopulationNuisanceVersions
