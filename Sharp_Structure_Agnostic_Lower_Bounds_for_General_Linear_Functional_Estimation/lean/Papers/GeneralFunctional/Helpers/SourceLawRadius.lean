module
public import Papers.GeneralFunctional.Helpers.SourceRawRadius
public import Papers.GeneralFunctional.Helpers.AdmissibleDensityChoices

/-!
Full-law selected-radius invariance with the accepted law-indexed nuisance owner.
-/

public section
namespace Papers.GeneralFunctional.SourceLawRadius
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
open BumpCommonRadiusComponents BumpSafeWitnessComponents
-- @env: S3
variable {X V W : Type*} [MeasurableSpace X] [MeasurableSpace V] [MeasurableSpace W]
  (μX : Measure X) (μV : Measure V) (μW : Measure W)
  [SigmaFinite μX] [SigmaFinite μV] [SigmaFinite μW]
  (M : Set (V × W → ℝ))

  (coupling : ProbabilityMeasure ((X × V) × W) → ProbabilityMeasure (X × V) → Prop)
  (P : ProbabilityMeasure ((X × V) × W)) (Q : ProbabilityMeasure (X × V))
  (normG : SignedMeasure ((X × V) × W) → ℝ≥0∞)
  (normK : SignedMeasure (X × V) → ℝ≥0∞)
  (γClass : ProbabilityMeasure ((X × V) × W) → Lp ℝ 2 (μX.prod μV))
  (αClass : ProbabilityMeasure ((X × V) × W) → ProbabilityMeasure (X × V) → Lp ℝ 2 (μX.prod μV))
  (Γγ : X → (V × W → ℝ) → Lp ℝ 2 μV)
  (Γα : X → (V × W → ℝ) → (V → ℝ) → Lp ℝ 2 μV)
  (valueγ : X → (V × W → ℝ) → V → ℝ)
  (valueα : X → (V × W → ℝ) → (V → ℝ) → V → ℝ)
  (χ : ProbabilityMeasure ((X × V) × W) → ProbabilityMeasure (X × V) → ℝ)
  (d₀ d₁ e₀ e₁ dc : RawDirection (X × V) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ rmod : ℝ)
open Papers.GeneralFunctional.SourceRawRadius
local notation "pChosen" => AdmissibleDensityChoices.training μX μV μW M
local notation "qChosen" => AdmissibleDensityChoices.target μX μV
local notation "model" => FullLawInvariantComponents.lawFeasibleModel μX μV μW M coupling

/-- Assume [the anchor lies in the full feasible-law model](hyp:hAnchor), [the training and target gauges satisfy the direction-norm axioms](hyp:hNormG,hNormK), [their bounded-modulation inequalities hold](hyp:hModG,hModK), [the canonical anchor densities are bounded above and away from zero](hyp:hDensity), [the slice class is convex and integrable](hyp:hConvex), and [pointwise versions agree with the law-indexed nuisance L2 classes](hyp:hOwner).
Given [the finite feasible direction tuple](hyp:hDirs), [both nuisance-class invariances](hyp:hInv), [both centered-modulation feasibility rectangles](hyp:hRect), [nonzero mixed target curvatures](hyp:hCurv), [a feasible direction with nonzero first target derivative](hyp:hParam), [centered modulation feasibility at the original radius](hyp:hMod), [a positive regularity radius and nonnegative first derivative bound](hyp:hr,hL₁), [twice L2 differentiability and bounded nuisance derivatives](hyp:hC2,hBounds), [positive regularity constants](hyp:hNeighborhood), [nuisance Taylor and derivative-change bounds](hyp:hTaylor,hChange), and [target Hessian bounds](hyp:hHessian), [one positive radius no larger than the original time and modulation caps preserves the directions, invariances, rectangles and regularity bounds; the regression class is invariant at every time for the zero multiplier and on the inverse-supremum-scaled minimum radius for every nonzero centered bounded measurable multiplier](goal). -/
theorem CorBumpInvarianceSelectedRadiusLaw
    (hAnchor : (P,Q) ∈ model)
    (hNormG : IsDirectionNorm ((μX.prod μV).prod μW) normG)
    (hNormK : IsDirectionNorm (μX.prod μV) normK)
    (hModG : BumpPresentationComponents.Family.NormModulation
      ((μX.prod μV).prod μW) (fun o => o.1.1) normG)
    (hModK : BumpPresentationComponents.Family.NormModulation (μX.prod μV) Prod.fst normK)
    (hDensity : Assumptions.AnchorDensityBounds ((μX.prod μV).prod μW) (μX.prod μV)
      P Q (pChosen P) (qChosen Q) b₀ b₁)
    (hConvex : Assumptions.SliceClassConvex μV μW M)
    (hOwner : AENuisanceVersions.RawOwner μX μV μW M model γClass αClass Γγ Γα valueγ valueα)
    (hDirs : Assumptions.MainDirectionsAt μX μV μW model P Q pChosen qChosen normG normK d₀ d₁ e₀ e₁ ct)
    (hInv : LawInvariantComponents.LawInvariantDirections μX μV μW P Q γClass αClass d₀ e₀ ct)
    (hRect : Assumptions.TwoStepFeasibility μX μV μW M model P Q (pChosen P) (qChosen Q) d₀ d₁ e₀ e₁ ct)
    (hCurv : Assumptions.MixedCurvatureNonzero μX μV μW P Q χ d₀ d₁ e₀ e₁)
    (hParam : Assumptions.ParametricDirectionAt μX μV μW model P Q pChosen qChosen normG normK χ dc)
    (hMod : ModulationAtRadius μX μV μW model P Q d₀ rmod)
    (hr : 0 < r) (hL₁ : 0 ≤ L₁)
    (hC2 : Assumptions.NuisanceTwiceDifferentiable μX μV μW M model (pChosen P) (qChosen Q)
      normG normK r valueγ valueα)
    (hBounds : Assumptions.NuisanceDerivativesBounded μX μV μW M model P (pChosen P) (qChosen Q)
      normG normK r valueγ valueα L₁ L₂)
    (hNeighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (hTaylor : Assumptions.NuisanceTaylorRemainders μX μV μW M model P (pChosen P) (qChosen Q)
      normG normK r ct valueγ valueα L₂)
    (hChange : Assumptions.FirstDerivativeChanges μX μV μW M model P (pChosen P) (qChosen Q)
      normG normK r ct valueγ valueα L₁)
    (hHessian : Assumptions.TargetHessianBounds μX μV μW M model (pChosen P) (qChosen Q)
      normG normK χ r ct Lχ₂ Lχ₃) :
    ∃ b : ℝ, 0 < b ∧ b ≤ ct ∧ b ≤ rmod ∧
      Assumptions.MainDirectionsAt μX μV μW model P Q pChosen qChosen normG normK d₀ d₁ e₀ e₁ b ∧
      LawInvariantComponents.LawInvariantDirections μX μV μW P Q γClass αClass d₀ e₀ b ∧
      Assumptions.TwoStepFeasibility μX μV μW M model P Q (pChosen P) (qChosen Q) d₀ d₁ e₀ e₁ b ∧
      Assumptions.RegularityNeighborhood r b L₁ L₂ Lχ₂ Lχ₃ ∧
      Assumptions.NuisanceTaylorRemainders μX μV μW M model P (pChosen P) (qChosen Q)
        normG normK r b valueγ valueα L₂ ∧
      Assumptions.FirstDerivativeChanges μX μV μW M model P (pChosen P) (qChosen Q)
        normG normK r b valueγ valueα L₁ ∧
      Assumptions.TargetHessianBounds μX μV μW M model (pChosen P) (qChosen Q)
        normG normK χ r b Lχ₂ Lχ₃ ∧
      Assumptions.MainDirectionsWithLaw μX μV μW M model P Q pChosen qChosen (pChosen P) (qChosen Q)
        normG normK χ γClass αClass false false ∧
      ∀ ψ : X → ℝ, Assumptions.BumpInvariantFunction ψ →
        ((∀ x, ψ x = 0) → ∀ s : ℝ,
          γClass (signedPathLaw P (((μX.prod μV).prod μW).withDensityᵥ (modulateRaw ψ d₀).1) s) = γClass P) ∧
        ((∃ x, ψ x ≠ 0) → RawCentered μX μV μW (modulateRaw ψ d₀) →
          ∀ s : ℝ, |s| ≤ (sSup (Set.range (fun x => |ψ x|)))⁻¹ * min b rmod →
            γClass (signedPathLaw P (((μX.prod μV).prod μW).withDensityᵥ (modulateRaw ψ d₀).1) s) = γClass P)  := by
  have hModel := AdmissibleDensityChoices.selected_model_eq_law_model μX μV μW M coupling
  have hMember : (P,Q) ∈ feasibleModel μX μV μW M pChosen qChosen coupling := by
    simpa only [hModel] using hAnchor
  have hSelected := Case1FeasibilityComponents.feasibleModel_selected_admissible
    μX μV μW M pChosen qChosen coupling P Q hMember
  have hResult := Papers.GeneralFunctional.SourceRawRadius.CorBumpInvarianceSelectedRadiusRaw
    (p := pChosen) (q := qChosen)
    (μX := μX) (μV := μV) (μW := μW) (M := M) (coupling := coupling)
    (P := P) (Q := Q) (normG := normG) (normK := normK) (γClass := γClass)
    (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα)
    (χ := χ) (d₀ := d₀) (d₁ := d₁) (e₀ := e₀) (e₁ := e₁)
    (dc := dc) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂)
    (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (b₀ := b₀) (b₁ := b₁) (rmod := rmod)
    (hAnchor := hSelected)
    (hNormG := (by simpa only [hModel] using hNormG))
    (hNormK := (by simpa only [hModel] using hNormK))
    (hModG := (by simpa only [hModel] using hModG))
    (hModK := (by simpa only [hModel] using hModK))
    (hDensity := (by simpa only [hModel] using hDensity))
    (hConvex := (by simpa only [hModel] using hConvex))
    (hOwner := (by simpa only [hModel] using hOwner))
    (hDirs := (by simpa only [hModel] using hDirs))
    (hInv := (by simpa only [hModel] using hInv))
    (hRect := (by simpa only [hModel] using hRect))
    (hCurv := (by simpa only [hModel] using hCurv))
    (hParam := (by simpa only [hModel] using hParam))
    (hMod := (by simpa only [hModel] using hMod))
    (hr := (by simpa only [hModel] using hr))
    (hL₁ := (by simpa only [hModel] using hL₁))
    (hC2 := (by simpa only [hModel] using hC2))
    (hBounds := (by simpa only [hModel] using hBounds))
    (hNeighborhood := (by simpa only [hModel] using hNeighborhood))
    (hTaylor := (by simpa only [hModel] using hTaylor))
    (hChange := (by simpa only [hModel] using hChange))
    (hHessian := (by simpa only [hModel] using hHessian))
  simpa only [hModel] using hResult

end Papers.GeneralFunctional.SourceLawRadius
