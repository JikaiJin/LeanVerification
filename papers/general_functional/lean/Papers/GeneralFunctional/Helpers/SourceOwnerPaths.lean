module

public import Papers.GeneralFunctional.Helpers.Slices

/-!
# Common nuisance versions on single law paths

At a specified anchor, one compatible density presentation covers a complete
original path and all its centered bounded modulations. Selected slice outputs
represent the actual law-indexed nuisance classes throughout these intervals.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Papers.GeneralFunctional.Assumptions

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- For [the reference measures, raw slice class and model](hyp:μ₁,μ₂,μW,M,model),
[the law-indexed classes and fixed slice maps](hyp:γClass,αClass,Γγ,Γα)
and [the value maps and operational density selectors](hyp:valueγ,valueα,pStat,qStat)
retain their global and fibre selected-L2 compatibility. Exact measurability is
required only for chosen statistical outputs at admitted operational selectors;
raw presentations retain their almost-everywhere L2 certificates. This follows
the selected measurable-version convention of ass:bk-owner-2 and the
Z-measurability used in `sections/main/first-order-debiasing-general.tex:221`.
At [the specified anchor](hyp:Phat,Qhat),
[one compatible anchor and direction presentation is fixed before varying multiplier or time](goal).
Every admitted original single path and all its stated centered bounded modulations use
that same presentation on their complete intervals. The original literal affine densities
represent the same actual laws. Selected outputs represent the actual law-indexed L2 curves
at each fixed time, and their pointwise time-rescaling formulas use this same family;
pointwise derivatives, when they exist, therefore refer to these functions.
No certificate for paths at unrelated anchors or for arbitrary raw
two-direction squares is required. -/
def SourceBkOwner1AtAnchor (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (pStat : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (qStat : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (Qhat : ProbabilityMeasure (Z₁ × Z₂)) : Prop :=
  BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα pStat qStat ∧
    ∀ (g : (Z₁ × Z₂) × W → ℝ) (k : Z₁ × Z₂ → ℝ) (a rmod : ℝ),
      AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (pStat Phat) (qStat Qhat) →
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
          IsSelectedL2Version (μ₁.prod μ₂) (αClass P Q)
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
            IsSelectedL2Version (μ₁.prod μ₂) (αClass P Q)
              (Definitions.selectedAlpha valueα p q))

/-- For [the references, model and fixed nuisance classes](hyp:μ₁,μ₂,μW,M,model,γClass,αClass),
 [the same slice and value maps](hyp:Γγ,Γα,valueγ,valueα),
 [statistical density selectors and anchor](hyp:pStat,qStat,Phat,Qhat),
 [raw outputs represent the same classes](goal), with one common presentation
 covering all stated intervals.
 IsSelectedL2Version already supplies AEStronglyMeasurable; no exact measurability
 of the selected raw outputs is required. All original and centered modulation
 intervals and literal density identities are retained. -/
def SourceBkOwner1AtAnchorAE (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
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
    IsSelectedL2Version (μ₁.prod μ₂) (αClass P Q) (Definitions.selectedAlpha valueα p q) ∧
    ∀ᵐ z₁ ∂μ₁,
      let slices := Definitions.ConditionalDensitySlices p q z₁
      IsSelectedL2Version μ₂ (Γγ z₁ slices.1) (valueγ z₁ slices.1) ∧
      IsSelectedL2Version μ₂ (Γα z₁ slices.1 slices.2) (valueα z₁ slices.1 slices.2)) ∧
    ∀ (g : (Z₁ × Z₂) × W → ℝ) (k : Z₁ × Z₂ → ℝ) (a rmod : ℝ),
      AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (pStat Phat) (qStat Qhat) →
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
          IsSelectedL2Version (μ₁.prod μ₂) (αClass P Q)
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
            IsSelectedL2Version (μ₁.prod μ₂) (αClass P Q)
              (Definitions.selectedAlpha valueα p q))

-- keep: Saved source-carrier bridge retained for explicit introduction/elimination and provenance audit of the existing interface; no current production caller is claimed.
/-- [The saved exact-measurability owner](hyp:h) supplies
 [the source a.e. owner with the identical common interval presentations](goal). -/
lemma sourceBkOwner1AtAnchor_to_ae (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (pStat : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (qStat : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (h : SourceBkOwner1AtAnchor μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα pStat qStat Phat Qhat) :
    SourceBkOwner1AtAnchorAE μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα pStat qStat Phat Qhat :=
  ⟨h.1.raw, h.2⟩

end Papers.GeneralFunctional.Assumptions
