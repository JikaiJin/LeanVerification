module

public import Papers.GeneralFunctional.Helpers.SourceQuadraticGap
public import Papers.GeneralFunctional.Helpers.LawClassFrames

/-! The full five-balance quadratic gap on the entire feasible-law model. -/

@[expose] public section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.LawClassQuadraticGap
open RieszExtensionTargetBackend RawCommonVersionsProposal



open Filter ProbabilityTheory
open scoped NNReal Topology
open RawCommonVersionsProposal
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityTheory.Kernel (Z₁ × Z₂) W)
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ)
  (ρ : ((Z₁ × Z₂) × W) → ℝ → ℝ)
  (νm : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (νρ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
  (domain : Set (Z₁ × Z₂ → ℝ))
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod
    μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

local notation "pChosen" => AdmissibleDensityChoices.training μ₁ μ₂ μW M
local notation "qChosen" => AdmissibleDensityChoices.target μ₁ μ₂
local notation "model" => FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (pChosen P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (pChosen P) (qChosen Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)



variable (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- From [the admitted anchor and bounded density](hyp:h_anchor,h_density),
[the signed-direction norms and modulation bounds](hyp:h_normG,h_normK,h_normModG,h_normModK),
[the regularity neighborhood and nuisance derivative, Taylor and change bounds](hyp:h_neighborhood,h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change),
[the target derivatives and Hessian bounds](hyp:h_targetC2,h_hessian),
[convex slices and nuisance slice dependence](hyp:h_convex,h_slice),
[the target slice identity and dominated differentiation](hyp:h_representation,h_dominated),
[the finite directions, rectangles and mixed curvature](hyp:h_directions,h_rectangle,h_mixed),
[the risk quantile and positive floor](hyp:h_quantile,h_floorConstant),
[modulation of the four original directions](hyp:h_modulation), and
[nonzero diagonal curvature](hyp:hpure),
[one positive threshold gives the signed quadratic gap for every supplied partition
with the five balances, all allowed caller caps, radii and signs](goal).
The bound is the absolute diagonal curvature times the squared step divided by four. -/
-- keep: Earlier supplied-partition quadratic-gap law-model theorem retained under its
-- original hypotheses.
lemma source_quadratic_gap_from_partition_forχ_law_model
    (h_anchor : (Phat,Qhat) ∈ model)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (pChosen
      Phat) (qChosen Qhat) b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen
      Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat)
      normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat pChosen qChosen normG normK d₀
      d₁ e₀ e₁ ct)
    (h_rectangle : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : ∀ d ∈ ({d₀, d₁, e₀, e₁} : Set (RawDirection (Z₁ × Z₂) W)),
      Assumptions.Z1ModulationPath μ₁ μ₂ μW model Phat Qhat d.1 d.2)
    (hpure : Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀)
 :
    let C := LawClassFrames.lawCommonMainLawPresentation μ₁ μ₂ μW M coupling Phat Qhat normG normK
      d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor h_directions h_rectangle
    let d := normalizedRawDirection μ₁ μ₂ μW normG normK (C.e 2)
    let sourceD := normalizedRawDirection μ₁ μ₂ μW normG normK e₀
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ sourceD sourceD
    ∃ threshold : ℝ, 0 < threshold ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ threshold →
    ∀ m : ℕ, ∀ hm : 0 < m, ∀ B : Fin m × Bool → Set Z₁, ∀ hB : Definitions.IsPairedPartition B,
    (∀ f ∈ ({C.p0,d.1} : Set (((Z₁ × Z₂) × W) → ℝ)), ∀ j,
      (∫ o in {o | o.1.1 ∈ B j}, f o ∂(μ₁.prod μ₂).prod μW) = ((2*m : ℕ) : ℝ)⁻¹*∫ o, f o ∂(μ₁.prod
        μ₂).prod μW) →
    (∀ f ∈ ({C.q0,d.2} : Set ((Z₁ × Z₂) → ℝ)), ∀ j,
      (∫ z in {z | z.1 ∈ B j}, f z ∂μ₁.prod μ₂) = ((2*m : ℕ) : ℝ)⁻¹*∫ z, f z ∂μ₁.prod μ₂) →
    (∀ j, (∫ z₁ in B j, sliceTargetFirst Φ C.p0 C.q0 d z₁ ∂μ₁) = ((2*m : ℕ) : ℝ)⁻¹*∫ z₁,
      sliceTargetFirst Φ C.p0 C.q0 d z₁ ∂μ₁) →
    ∀ εγ : ℝ≥0, ∀ signs : Fin m → Bool,
      let ψ := Definitions.GeneralPairedBump m hm B hB signs
      let t := min ((εγ : ℝ)/(8*(L₁+L₂+1))) τ
      let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat sourceD sourceD ψ t 0
      Real.sign I*(χ PQ.1 PQ.2-χ Phat Qhat) ≥ |I| *t^2/4 := by
  have hModel := AdmissibleDensityChoices.selected_model_eq_law_model μ₁ μ₂ μW M coupling
  have hSelectedMember : (Phat,Qhat) ∈ feasibleModel μ₁ μ₂ μW M pChosen qChosen coupling := by
    simpa only [hModel] using h_anchor
  have hSelectedAnchor := Case1FeasibilityComponents.feasibleModel_selected_admissible
    μ₁ μ₂ μW M pChosen qChosen coupling Phat Qhat hSelectedMember
  have hAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat
      (pChosen Phat) (qChosen Qhat) := by
    simpa only [hModel] using hSelectedAnchor
  have hGap := SourceQuadraticGap.source_quadratic_gap_from_partition_forχ
    (p := pChosen) (q := qChosen) (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW)
    (M := M) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG)
    (normK := normK) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα)
    (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (d₀ := d₀) (d₁ := d₁)
    (e₀ := e₀) (e₁ := e₁) (r := r) (ct := ct) (L₁ := L₁)
    (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (b₀ := b₀) (b₁ := b₁)
    (cmin := cmin) (ξ := ξ) (χ := χ)
  have hBound := hGap
    hSelectedAnchor h_normG h_normK h_normModG h_normModK h_density
    h_neighborhood (by simpa only [hModel] using h_nuisanceC2) (by simpa only [hModel] using h_nuisanceBounds) (by simpa only [hModel] using h_remainder) (by simpa only [hModel] using h_change) (by simpa only [hModel] using h_targetC2)
    (by simpa only [hModel] using h_hessian) h_convex (by simpa only [hModel] using h_slice) (by simpa only [hModel] using h_representation) (by simpa only [hModel] using h_dominated) (by simpa only [hModel] using h_directions)
    (by simpa only [hModel] using h_rectangle) h_mixed h_quantile h_floorConstant (by simpa only [hModel] using h_modulation) hpure
  simpa only [LawClassFrames.lawCommonMainLawPresentation] using hBound

end Papers.GeneralFunctional.LawClassQuadraticGap
