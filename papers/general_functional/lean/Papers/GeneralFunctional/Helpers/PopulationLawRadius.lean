module
public import Papers.GeneralFunctional.Helpers.PopulationRadiusPackage
public import Papers.GeneralFunctional.Helpers.AdmissibleDensityChoices

/-!
Full-law selected-radius invariance with the accepted law-indexed nuisance owner.
-/

@[expose] public section
namespace Papers.GeneralFunctional.PopulationLawRadius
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
  (αClass : (A : ProbabilityMeasure ((X × V) × W)) → ProbabilityMeasure (X × V) → PopulationL2 A)
  (Γγ : X → (V × W → ℝ) → Lp ℝ 2 μV)
  (Γα : X → (V × W → ℝ) → (V → ℝ) → Lp ℝ 2 μV)
  (valueγ : X → (V × W → ℝ) → V → ℝ)
  (valueα : X → (V × W → ℝ) → (V → ℝ) → V → ℝ)
  (χ : ProbabilityMeasure ((X × V) × W) → ProbabilityMeasure (X × V) → ℝ)
  (d₀ d₁ e₀ e₁ dc : RawDirection (X × V) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ rmod : ℝ)
open Papers.GeneralFunctional.PopulationRawRadius PopulationModelRestriction
local notation "pChosen" => AdmissibleDensityChoices.training μX μV μW M
local notation "qChosen" => AdmissibleDensityChoices.target μX μV
local notation "model" => FullLawInvariantComponents.lawFeasibleModel μX μV μW M coupling

/-- Assume [the anchor lies in the full feasible-law model](hyp:hAnchor), [the training and target direction gauges and their axioms](hyp:hNormG,hNormK), [their bounded-modulation inequalities](hyp:hModG,hModK), [bounded canonical anchor densities](hyp:hDensity), [convex integrable slices](hyp:hConvex), [raw agreement with the law-indexed nuisance L2 classes](hyp:hOwner), [the finite feasible direction tuple](hyp:hDirs), [both nuisance-class invariances](hyp:hInv), [both centered-modulation feasibility rectangles](hyp:hRect), [nonzero mixed target curvatures](hyp:hCurv), [a feasible nonzero parametric direction](hyp:hParam), [centered modulation feasibility at the original radius](hyp:hMod), [a positive regularity radius and nonnegative first derivative bound](hyp:hr,hL₁), [nuisance L2 differentiability and derivative bounds](hyp:hC2,hBounds), [positive regularity constants](hyp:hNeighborhood), [nuisance Taylor and derivative-change controls](hyp:hTaylor,hChange), and [target Hessian controls](hyp:hHessian). Then [one positive radius no larger than the original time and modulation caps retains the same directions, invariances, rectangles and regularity bounds; the regression class is invariant at every time for the zero multiplier, and throughout the inverse-supremum-scaled minimum radius for every nonzero centered bounded measurable multiplier](goal). -/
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
    (hOwner : PopulationNuisanceVersions.RawOwner μX μV μW M model γClass αClass Γγ Γα valueγ valueα)
    (hDirs : Assumptions.MainDirectionsAt μX μV μW model P Q pChosen qChosen normG normK d₀ d₁ e₀ e₁ ct)
    (hInv : PopulationLawInvariantDirections μX μV μW P Q γClass αClass d₀ e₀ ct)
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
      PopulationLawInvariantDirections μX μV μW P Q γClass αClass d₀ e₀ b ∧
      Assumptions.TwoStepFeasibility μX μV μW M model P Q (pChosen P) (qChosen Q) d₀ d₁ e₀ e₁ b ∧
      Assumptions.RegularityNeighborhood r b L₁ L₂ Lχ₂ Lχ₃ ∧
      Assumptions.NuisanceTaylorRemainders μX μV μW M model P (pChosen P) (qChosen Q)
        normG normK r b valueγ valueα L₂ ∧
      Assumptions.FirstDerivativeChanges μX μV μW M model P (pChosen P) (qChosen Q)
        normG normK r b valueγ valueα L₁ ∧
      Assumptions.TargetHessianBounds μX μV μW M model (pChosen P) (qChosen Q)
        normG normK χ r b Lχ₂ Lχ₃ ∧
      PopulationMainDirectionsWithRaw μX μV μW M model P Q pChosen qChosen (pChosen P) (qChosen Q)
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
  have hResult := Papers.GeneralFunctional.PopulationRawRadius.CorBumpInvarianceSelectedRadiusRaw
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


/-- Assume [the anchor is in the full feasible-law model](hyp:hAnchor), [valid training and target direction norms](hyp:hNormG,hNormK), [bounded-modulation inequalities for both norms](hyp:hModG,hModK), [upper and positive lower bounds on canonical anchor densities](hyp:hDensity), [convex integrable conditional slices](hyp:hConvex), [a compatible nuisance owner](hyp:hOwner), [finite feasible main directions](hyp:hDirs), [compatible source anchor invariance](hyp:hInv), [the two-step feasibility rectangles](hyp:hRect), [nonzero mixed target curvatures](hyp:hCurv), [a feasible nonzero parametric direction](hyp:hParam), and [centered modulation feasibility at the original radius](hyp:hMod). Under [a positive regularity radius](hyp:hr), [a nonnegative first-derivative bound](hyp:hL₁), [twice differentiable nuisance maps with operator certificates](hyp:hC2), [bounded nuisance derivatives](hyp:hBounds), [positive neighborhood constants](hyp:hNeighborhood), [nuisance Taylor remainder bounds](hyp:hTaylor), [first-derivative change bounds](hyp:hChange), and [target Hessian bounds](hyp:hHessian), [there is a positive radius no larger than the original time and modulation caps retaining the same directions, source anchor invariance, rectangles, regularity and unflagged population direction package; regression invariance holds for all times under the zero multiplier and up to the minimum radius divided by the multiplier's supremum norm for every nonzero centered bounded measurable multiplier](goal). -/
theorem SourceCorBumpInvarianceSelectedRadiusLaw
    (hAnchor : (P,Q) ∈ model)
    (hNormG : IsDirectionNorm ((μX.prod μV).prod μW) normG)
    (hNormK : IsDirectionNorm (μX.prod μV) normK)
    (hModG : BumpPresentationComponents.Family.NormModulation
      ((μX.prod μV).prod μW) (fun o => o.1.1) normG)
    (hModK : BumpPresentationComponents.Family.NormModulation (μX.prod μV) Prod.fst normK)
    (hDensity : Assumptions.AnchorDensityBounds ((μX.prod μV).prod μW) (μX.prod μV)
      P Q (pChosen P) (qChosen Q) b₀ b₁)
    (hConvex : Assumptions.SliceClassConvex μV μW M)
    (hOwner : PopulationNuisanceVersions.CompatibleOwner μX μV μW M model γClass αClass Γγ Γα valueγ valueα pChosen qChosen P Q)
    (hDirs : Assumptions.MainDirectionsAt μX μV μW model P Q pChosen qChosen normG normK d₀ d₁ e₀ e₁ ct)
    (hInv : SourceAnchorInvariantDirections μX μV μW M model P Q (pChosen P) (qChosen Q) γClass αClass valueγ valueα d₀ e₀ ct)
    (hRect : Assumptions.TwoStepFeasibility μX μV μW M model P Q (pChosen P) (qChosen Q) d₀ d₁ e₀ e₁ ct)
    (hCurv : Assumptions.MixedCurvatureNonzero μX μV μW P Q χ d₀ d₁ e₀ e₁)
    (hParam : Assumptions.ParametricDirectionAt μX μV μW model P Q pChosen qChosen normG normK χ dc)
    (hMod : ModulationAtRadius μX μV μW model P Q d₀ rmod)
    (hr : 0 < r) (hL₁ : 0 ≤ L₁)
    (hC2 : Assumptions.NuisanceTwiceDifferentiableWithOperators μX μV μW M model (pChosen P) (qChosen Q)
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
      SourceAnchorInvariantDirections μX μV μW M model P Q (pChosen P) (qChosen Q) γClass αClass valueγ valueα d₀ e₀ b ∧
      Assumptions.TwoStepFeasibility μX μV μW M model P Q (pChosen P) (qChosen Q) d₀ d₁ e₀ e₁ b ∧
      Assumptions.RegularityNeighborhood r b L₁ L₂ Lχ₂ Lχ₃ ∧
      Assumptions.NuisanceTaylorRemainders μX μV μW M model P (pChosen P) (qChosen Q)
        normG normK r b valueγ valueα L₂ ∧
      Assumptions.FirstDerivativeChanges μX μV μW M model P (pChosen P) (qChosen Q)
        normG normK r b valueγ valueα L₁ ∧
      Assumptions.TargetHessianBounds μX μV μW M model (pChosen P) (qChosen Q)
        normG normK χ r b Lχ₂ Lχ₃ ∧
      PopulationMainDirectionsWithRaw μX μV μW M model P Q pChosen qChosen (pChosen P) (qChosen Q)
        normG normK χ γClass αClass false false ∧
      ∀ ψ : X → ℝ, Assumptions.BumpInvariantFunction ψ →
        ((∀ x, ψ x = 0) → ∀ s : ℝ,
          γClass (signedPathLaw P (((μX.prod μV).prod μW).withDensityᵥ (modulateRaw ψ d₀).1) s) = γClass P) ∧
        ((∃ x, ψ x ≠ 0) → RawCentered μX μV μW (modulateRaw ψ d₀) →
          ∀ s : ℝ, |s| ≤ (sSup (Set.range (fun x => |ψ x|)))⁻¹ * min b rmod →
            γClass (signedPathLaw P (((μX.prod μV).prod μW).withDensityᵥ (modulateRaw ψ d₀).1) s) = γClass P)  := by
  have hμν := BumpReferenceComponents.positive_joint_marginal_reference_ac
    (μX.prod μV) μW P (pChosen P) hDensity.1
    (hDensity.2.2.2.2.1.mono fun _ h => lt_of_lt_of_le hDensity.2.2.1 h.1)
  have hPopulation := sourceAnchorInvariantDirections_to_population μX μV μW M model
    P Q (pChosen P) (qChosen Q) γClass αClass valueγ valueα d₀ e₀ ct hμν hInv
  have hResult := CorBumpInvarianceSelectedRadiusLaw
    (μX := μX) (μV := μV) (μW := μW) (M := M) (coupling := coupling) (P := P) (Q := Q) (normG := normG) (normK := normK) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (χ := χ) (d₀ := d₀) (d₁ := d₁) (e₀ := e₀) (e₁ := e₁) (dc := dc) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (b₀ := b₀) (b₁ := b₁) (rmod := rmod)
    hAnchor hNormG hNormK hModG hModK hDensity hConvex hOwner.1 hDirs hPopulation hRect hCurv hParam hMod hr hL₁ hC2.1 hBounds hNeighborhood hTaylor hChange hHessian
  obtain ⟨b,hb,hbct,hbmod,hDirs',_hInv',hRest⟩ := hResult
  exact ⟨b,hb,hbct,hbmod,hDirs',
    sourceAnchorInvariantDirections_mono μX μV μW M model P Q (pChosen P) (qChosen Q)
      γClass αClass valueγ valueα d₀ e₀ ct b hbct hInv,hRest⟩

namespace Physical
/-- For [reference measures](hyp:μX,μV,μW), [anchor training and target laws](hyp:P,Q), [regression reference classes](hyp:γClass), [auxiliary population classes](hyp:αClass), [the regression and auxiliary directions](hyp:d₀,e₀), and [a time cap](hyp:a), [statistical anchor invariance](goal) requires [one square-integrable anchor regression version representing every perturbed regression class throughout the closed interval](step:1) and [at each time a square-integrable anchor version of the perturbed auxiliary equal to the anchor auxiliary class](step:2). -/
def StatisticalAnchorInvariantDirections (a : ℝ) : Prop :=
  (∃ γAnchor : PopulationL2 P, -- @realizes \gamma(anchor L2 class)
    Assumptions.IsSelectedL2Version (μX.prod μV) (γClass P)
      (γAnchor : X × V → ℝ) ∧
    ∀ t : ℝ, |t| ≤ a →
      ∃ γTime : PopulationL2 P,
        Assumptions.IsSelectedL2Version (μX.prod μV)
          (γClass (signedPathLaw P (((μX.prod μV).prod μW).withDensityᵥ d₀.1) t))
          (γTime : X × V → ℝ) ∧ γTime = γAnchor) ∧
  (∀ t : ℝ, |t| ≤ a →
    ∃ αTime : PopulationL2 P, -- @realizes \alpha(anchor L2 version)
      Assumptions.IsSelectedL2Version
        (trainingMarginal
          (signedPathLaw P (((μX.prod μV).prod μW).withDensityᵥ e₀.1) t) : Measure (X × V))
        (αClass (signedPathLaw P (((μX.prod μV).prod μW).withDensityᵥ e₀.1) t)
          (signedPathLaw Q ((μX.prod μV).withDensityᵥ e₀.2) t))
        (αTime : X × V → ℝ) ∧ αTime = αClass P Q)

/-- Suppose [the anchor belongs to the full feasible-law model](hyp:hAnchor), [the training and target direction norms satisfy their axioms](hyp:hNormG,hNormK) and [bounded-modulation inequalities](hyp:hModG,hModK), [canonical anchor densities have positive lower and finite upper bounds](hyp:hDensity), [conditional slices are convex and integrable](hyp:hConvex), [the nuisance owner is compatible](hyp:hOwner), [the main directions are finite and feasible](hyp:hDirs), [both nuisance paths have invariant square-integrable anchor versions](hyp:hInv), [the two-step law rectangles are feasible](hyp:hRect), [mixed target curvatures are nonzero](hyp:hCurv), [a feasible nonzero parametric direction exists](hyp:hParam), and [centered modulation is feasible at the original radius](hyp:hMod). Given [a positive regularity radius](hyp:hr), [a nonnegative first-derivative bound](hyp:hL₁), [twice differentiable nuisance maps with operator certificates](hyp:hC2), [bounded nuisance derivatives](hyp:hBounds), [positive neighborhood constants](hyp:hNeighborhood), [nuisance Taylor bounds](hyp:hTaylor), [first-derivative change bounds](hyp:hChange), and [target Hessian bounds](hyp:hHessian), [one positive radius within both original caps retains the directions, statistical anchor invariance, law rectangles, regularity bounds and unflagged population direction package, and gives regression invariance for the zero multiplier at all times and for nonzero centered bounded measurable multipliers up to the minimum radius divided by their supremum norm](goal). -/
-- @node: thm:cor-bump-invariance
theorem SourceCorBumpInvarianceSelectedRadiusLaw
    (hAnchor : (P, Q) ∈ model)
    (hNormG : IsDirectionNorm ((μX.prod μV).prod μW) normG)
    (hNormK : IsDirectionNorm (μX.prod μV) normK)
    (hModG : BumpPresentationComponents.Family.NormModulation
      ((μX.prod μV).prod μW) (fun o => o.1.1) normG)
    (hModK : BumpPresentationComponents.Family.NormModulation (μX.prod μV) Prod.fst normK)
    (hDensity : Assumptions.AnchorDensityBounds ((μX.prod μV).prod μW) (μX.prod μV)
      P Q (pChosen P) (qChosen Q) b₀ b₁)
    (hConvex : Assumptions.SliceClassConvex μV μW M)
    (hOwner : PopulationNuisanceVersions.CompatibleOwner μX μV μW M model γClass αClass Γγ Γα
      valueγ valueα pChosen qChosen P Q)
    (hDirs : Assumptions.MainDirectionsAt μX μV μW model P Q pChosen qChosen normG normK d₀ d₁ e₀
      e₁ ct)
    (hInv : StatisticalAnchorInvariantDirections μX μV μW P Q γClass αClass d₀ e₀ ct)
    (hRect : RawCommonVersionsProposal.LawTwoStepFeasibility μX μV μW model P Q d₀ d₁ e₀ e₁ ct)
    (hCurv : Assumptions.MixedCurvatureNonzero μX μV μW P Q χ d₀ d₁ e₀ e₁)
    (hParam : Assumptions.ParametricDirectionAt μX μV μW model P Q pChosen qChosen normG normK χ dc)
    (hMod : ModulationAtRadius μX μV μW model P Q d₀ rmod)
    (hr : 0 < r) (hL₁ : 0 ≤ L₁)
    (hC2 : Assumptions.NuisanceTwiceDifferentiableWithOperators μX μV μW M model (pChosen P)
      (qChosen Q)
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
      StatisticalAnchorInvariantDirections μX μV μW P Q γClass αClass d₀ e₀ b ∧
      RawCommonVersionsProposal.LawTwoStepFeasibility μX μV μW model P Q d₀ d₁ e₀ e₁ b ∧
      Assumptions.RegularityNeighborhood r b L₁ L₂ Lχ₂ Lχ₃ ∧
      Assumptions.NuisanceTaylorRemainders μX μV μW M model P (pChosen P) (qChosen Q)
        normG normK r b valueγ valueα L₂ ∧
      Assumptions.FirstDerivativeChanges μX μV μW M model P (pChosen P) (qChosen Q)
        normG normK r b valueγ valueα L₁ ∧
      Assumptions.TargetHessianBounds μX μV μW M model (pChosen P) (qChosen Q)
        normG normK χ r b Lχ₂ Lχ₃ ∧
      PopulationMainDirectionsWithLaw μX μV μW model P Q pChosen qChosen
        normG normK χ γClass αClass false false ∧
      ∀ ψ : X → ℝ, Assumptions.BumpInvariantFunction ψ →
        ((∀ x, ψ x = 0) → ∀ s : ℝ,
          γClass (signedPathLaw P (((μX.prod μV).prod μW).withDensityᵥ (modulateRaw ψ d₀).1) s) =
            γClass P) ∧
        ((∃ x, ψ x ≠ 0) → RawCentered μX μV μW (modulateRaw ψ d₀) →
          ∀ s : ℝ, |s| ≤ (sSup (Set.range (fun x => |ψ x|)))⁻¹ * min b rmod →
            γClass (signedPathLaw P (((μX.prod μV).prod μW).withDensityᵥ (modulateRaw ψ d₀).1) s)
              = γClass P)  := by
  have hPopulation : PopulationLawInvariantDirections μX μV μW P Q γClass αClass d₀ e₀ ct := by
    obtain ⟨γAnchor, hγAnchor, hγTimes⟩ := hInv.1
    intro t ht
    obtain ⟨γTime, hγTime, hγEq⟩ := hγTimes t ht
    obtain ⟨αTime, hαTime, hαEq⟩ := hInv.2 t ht
    constructor
    · apply Lp.ext
      rw [hγEq] at hγTime
      exact (selectedVersion_ae_eq _ _ hγTime).symm.trans
        (selectedVersion_ae_eq _ _ hγAnchor)
    · rw [hαEq] at hαTime
      exact (selectedVersion_ae_eq _ _ hαTime).symm
  have hModel := AdmissibleDensityChoices.selected_model_eq_law_model μX μV μW M coupling
  have hMember : (P, Q) ∈ feasibleModel μX μV μW M pChosen qChosen coupling := by
    simpa only [hModel] using hAnchor
  have hSelected := Case1FeasibilityComponents.feasibleModel_selected_admissible
    μX μV μW M pChosen qChosen coupling P Q hMember
  rw [hModel] at hSelected
  have hRadius := PopulationRawRadius.source_arbitrary_bump_common_radius_raw
    (μ₁ := μX) (μ₂ := μV) (μW := μW) (M := M) (p := pChosen) (q := qChosen)
    (coupling := coupling) (P := P) (Q := Q) (normG := normG) (normK := normK)
    (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα)
    (valueγ := valueγ) (valueα := valueα) (d := d₀) (r := r) (ct := ct)
    (L₁ := L₁) (L₂ := L₂) (b₀ := b₀) (b₁ := b₁) (rmod := rmod)
  rw [hModel] at hRadius
  have hD₀ := hDirs.2 d₀ (by simp)
  obtain ⟨b, hb, hbct, hbmod, hBump⟩ := hRadius
    hSelected hNormG hNormK hModG hModK hDensity hConvex hOwner.1
    hD₀.1 hD₀.2 hMod hr hDirs.1 hL₁ hC2.1 hBounds (fun t ht => (hPopulation t ht).1)
  have hDb : Assumptions.MainDirectionsAt μX μV μW model P Q pChosen qChosen
      normG normK d₀ d₁ e₀ e₁ b := ⟨hb, hDirs.2⟩
  have hIb : StatisticalAnchorInvariantDirections μX μV μW P Q γClass αClass d₀ e₀ b := by
    refine ⟨?_, fun t ht => hInv.2 t (ht.trans hbct)⟩
    obtain ⟨γAnchor, hγAnchor, hTimes⟩ := hInv.1
    exact ⟨γAnchor, hγAnchor, fun t ht => hTimes t (ht.trans hbct)⟩
  have hRb : RawCommonVersionsProposal.LawTwoStepFeasibility μX μV μW model P Q
      d₀ d₁ e₀ e₁ b := by
    intro ψ hψ hBound
    obtain ⟨hG, hE⟩ := hRect ψ hψ hBound
    constructor
    · intro hc₀ hc₁ s t hs ht
      exact hG hc₀ hc₁ s t (hs.trans hbct) (ht.trans hbct)
    · intro hc₀ hc₁ s t hs ht
      exact hE hc₀ hc₁ s t (hs.trans hbct) (ht.trans hbct)
  have hNb : Assumptions.RegularityNeighborhood r b L₁ L₂ Lχ₂ Lχ₃ :=
    ⟨hNeighborhood.1, hb, hNeighborhood.2.2⟩
  have hTb := MainRateComponents.nuisance_taylor_shrink_ct μX μV μW M model
    (pChosen P) (qChosen Q) normG normK r b ct P valueγ valueα L₂ hbct hTaylor
  have hCb := MainRateComponents.first_change_shrink_ct μX μV μW M model
    (pChosen P) (qChosen Q) normG normK r b ct P valueγ valueα L₁ hbct hChange
  have hHb := MainRateComponents.target_hessian_shrink_ct μX μV μW M model
    (pChosen P) (qChosen Q) normG normK r b ct χ Lχ₂ Lχ₃ hbct hHessian
  refine ⟨b, hb, hbct, hbmod, hDb, hIb, hRb, hNb, hTb, hCb, hHb, ?_, hBump⟩
  exact ⟨d₀, d₁, e₀, e₁, dc, b, hDb, (fun t ht => hPopulation t (ht.trans hbct)),
    hRb, hCurv, hParam, (by intro h; cases h), (by intro h; cases h)⟩
end Physical

end Papers.GeneralFunctional.PopulationLawRadius
