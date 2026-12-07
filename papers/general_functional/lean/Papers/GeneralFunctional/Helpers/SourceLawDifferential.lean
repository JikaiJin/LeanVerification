module
public import Papers.GeneralFunctional.Helpers.SourceRawDifferential
public import Papers.GeneralFunctional.Helpers.AdmissibleDensityChoices

/-!
Full-law first, mixed and diagonal target formulas with the accepted nuisance owner.
-/

public section
namespace Papers.GeneralFunctional.SourceLawDifferential
set_option autoImplicit false
open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal Topology
open RieszExtensionSourceComputeRepair RieszExtensionCalculusRepair RieszExtensionTargetBackend
open NaturalDifferentialProposal TargetDifferentialComponents
-- @env: S3
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ))

    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Kernel (Z₁ × Z₂) W)
    (m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ)
    (ρ : ((Z₁ × Z₂) × W) → ℝ → ℝ)
    (νm : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (νρ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
    (H : Set (Z₁ × Z₂ → ℝ))
    (Γ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (Α : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (r : ℝ)
open Papers.GeneralFunctional.SourceRawDifferential
local notation "pChosen" => AdmissibleDensityChoices.training μ₁ μ₂ μW M
local notation "qChosen" => AdmissibleDensityChoices.target μ₁ μ₂
local notation "model" => FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling
local notation "γ" => (fun A => Definitions.selectedGamma valueγ (pChosen A))
local notation "α" => (fun A B => Definitions.selectedAlpha valueα (pChosen A) (qChosen B))

/-- Assume [the anchor belongs to the full feasible-law model](hyp:hAnchor), [the training and target gauges satisfy the direction-norm axioms](hyp:hG,hK), [the canonical anchor densities are bounded](hyp:hDensity), [the nuisances are twice L2 differentiable](hyp:hC2), [weak fixed-kernel Riesz representation holds](hyp:hWeak), [all domain moments are integrable](hyp:hMom), [the target equals its continuous extension on available classes](hyp:hValues), [the pointwise versions agree with the nuisance L2 classes](hyp:hOwner), [the regularity radius is positive](hyp:hr), [the slice class is convex](hyp:hConvex), and [the invariance time cap is positive](hyp:hct). Then [every finite feasible law direction has the first and diagonal target formulas under its support condition, every feasible pair has the mixed formula under its pair support condition, and regression-class invariance throughout the original time interval forces zero diagonal target curvature](goal). -/
-- keep: Public law-owner extended-target differential variant retained with its
-- distinct typed interface.
theorem SourceCompute2ndOrderDifferentialExtendedLawOwner
    (hAnchor : (P,Q) ∈ model)
    (hG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (hDensity : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) P Q (pChosen P) (qChosen Q))
    (hC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (pChosen P) (qChosen Q)
      normG normK r valueγ valueα)
    (hWeak : WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ H)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ H, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ H hWeak hMom χ)
    (hOwner : AENuisanceVersions.RawOwner μ₁ μ₂ μW M model Γ Α Γγ Γα valueγ valueα)
    (hr : 0 < r) (hConvex : Convex ℝ M) (ct : ℝ) (hct : 0 < ct) :
    let S := {d | FiniteLawDirection μ₁ μ₂ μW model P Q normG normK d}
    (∀ d ∈ S,
      Assumptions.TargetDerivativeSupport μ₁ μ₂ Q (marginalDensity μW (pChosen P)) {d} →
      NaturalExtendedFirstFormula μ₁ μ₂ μW P Q χ Γ m₁ H d) ∧
    (∀ d ∈ S, ∀ e ∈ S, FeasibleLawPair μ₁ μ₂ μW model P Q d e →
      Assumptions.TargetDerivativeSupport μ₁ μ₂ Q (marginalDensity μW (pChosen P)) {d,e} →
      NaturalMixedFormula μ₁ μ₂ μW P Q χ Γ m₁ H d e) ∧
    (∀ d ∈ S,
      Assumptions.TargetDerivativeSupport μ₁ μ₂ Q (marginalDensity μW (pChosen P)) {d} →
      NaturalDiagonalFormula μ₁ μ₂ μW P Q χ Γ m₁ H d) ∧
    (∀ d ∈ S,
      (∀ t : ℝ, |t| ≤ ct → Γ (signedPathLaw P
        (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t) = Γ P) →
      targetSecondRaw μ₁ μ₂ μW P Q χ d d = 0) := by
  have hModel := AdmissibleDensityChoices.selected_model_eq_law_model μ₁ μ₂ μW M coupling
  have hMember : (P,Q) ∈ feasibleModel μ₁ μ₂ μW M pChosen qChosen coupling := by
    simpa only [hModel] using hAnchor
  have hSelected := Case1FeasibilityComponents.feasibleModel_selected_admissible
    μ₁ μ₂ μW M pChosen qChosen coupling P Q hMember
  have hResult := Papers.GeneralFunctional.SourceRawDifferential.SourceCompute2ndOrderDifferentialExtendedRawOwner
    (p := pChosen) (q := qChosen)
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling)
    (P := P) (Q := Q) (normG := normG) (normK := normK) (κ := κ)
    (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (H := H)
    (Γ := Γ) (Α := Α) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ)
    (valueα := valueα) (χ := χ) (r := r)
    (hAnchor := hSelected)
    (hG := (by simpa only [hModel] using hG))
    (hK := (by simpa only [hModel] using hK))
    (hDensity := (by simpa only [hModel] using hDensity))
    (hC2 := (by simpa only [hModel] using hC2))
    (hWeak := (by simpa only [hModel] using hWeak))
    (hMom := (by simpa only [hModel] using hMom))
    (hValues := (by simpa only [hModel] using hValues))
    (hOwner := (by simpa only [hModel] using hOwner))
    (hr := (by simpa only [hModel] using hr))
    (hConvex := (by simpa only [hModel] using hConvex))
    (ct := (by simpa only [hModel] using ct))
    (hct := (by simpa only [hModel] using hct))
  simpa only [hModel] using hResult

end Papers.GeneralFunctional.SourceLawDifferential
