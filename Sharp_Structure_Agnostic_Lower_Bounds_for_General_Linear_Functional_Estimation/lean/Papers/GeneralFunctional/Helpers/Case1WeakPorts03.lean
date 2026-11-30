module
public import Papers.GeneralFunctional.Helpers.Case1WeakPorts02
public import Papers.GeneralFunctional.AlignmentV2NaturalCase1Aux
public import Papers.GeneralFunctional.Helpers.AECase1Membership
public import Papers.GeneralFunctional.Helpers.AECase1Product
public import Papers.GeneralFunctional.Helpers.AERawInvariance
public import Papers.GeneralFunctional.Helpers.LawClassFrames
public import Papers.GeneralFunctional.Helpers.LawClassCaseRates

/-!
Full-law Case 1 feasibility, target separation and Hellinger bounds with weak nuisance
ownership.
-/

public section
set_option autoImplicit false
namespace Papers.GeneralFunctional.Case1WeakLawPorts

section Port_SourceCase1BumpPerturbationsFeasible_law_class_forχ
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
open Papers.GeneralFunctional.Case1FeasibilityComponents
open Papers.GeneralFunctional.Case1GapComponents
-- @env: S3
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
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
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)
open Papers.GeneralFunctional.RawCommonVersionsProposal
open RawCommonVersionsProposal Case1FeasibilityComponents Case1GapComponents
open RieszExtensionTargetBackend RieszExtensionCalculusRepair
local notation "pChosen" => AdmissibleDensityChoices.training μ₁ μ₂ μW M
local notation "qChosen" => AdmissibleDensityChoices.target μ₁ μ₂
local notation "model" => FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (pChosen P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (pChosen P) (qChosen Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)

/-- Assume [the anchor belongs to the full feasible-law model](hyp:h_anchor), [direction gauges, their axioms and bounded-modulation inequalities](hyp:h_normG,h_normK,h_normModG,h_normModK), [bounded canonical anchor densities](hyp:h_density), [positive regularity constants](hyp:h_neighborhood), [nuisance differentiability, derivative and Taylor bounds](hyp:h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change), [target differentiability and Hessian bounds](hyp:h_targetC2,h_hessian), [nontrivial slicing and convex integrable nuisance slices](hyp:h_nontrivial,h_convex,h_slice), [the same target's slice identity and valid integral differentiation](hyp:h_representation,h_dominated), [the four source directions, statistical invariance and law rectangles](hyp:h_directions,h_invariant,h_rectangle), [nonzero mixed and parametric derivatives](hyp:h_mixed,h_parametric), [raw statistical-class compatibility](hyp:h_owner), [the fixed quantile and positive floor](hyp:h_quantile,h_floorConstant), and [the original modulation closure](hyp:h_modulation). For [a positive cap within the original bounds](hyp:ha₀,hcap), [vanishing ordered radii](hyp:εγ,εα,hvanish,horder), [positive paired measurable partitions](hyp:hm,hB), [the complete selected balances on one common four-direction presentation](hyp:hpartition), and [the curvature-dependent cap](hyp:hbalance), [eventually every sign alternative lies in the intrinsic nuisance-class uncertainty set over all feasible laws, and its two literal density distances are at most half the neighborhood radius](goal). -/
-- keep: Earlier arbitrary-target law-class Case1 feasibility theorem retained as a
-- public construction interface.
lemma SourceCase1BumpPerturbationsFeasible_law_class_forχ
    (h_anchor : (Phat,Qhat) ∈ model)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (pChosen Phat) (qChosen Qhat) b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat pChosen qChosen normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : LawInvariantComponents.LawInvariantDirections μ₁ μ₂ μW Phat Qhat γClass αClass d₀ e₀ ct)
    (h_rectangle : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat pChosen qChosen normG
      normK χ dc)
    (h_owner : AENuisanceVersions.RawOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)))
    (horder : Assumptions.Case1RadiusOrder εγ εα)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition :
      let C := LawClassFrames.lawCommonMainLawPresentation μ₁ μ₂ μW M coupling Phat Qhat normG normK
        d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor h_directions h_rectangle
      ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ (C.e 0) (C.e 1)
        Assumptions.Case1SelectedPartition μ₁ μ₂ μW C.p0 C.q0 Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ signs : Fin (m N) → Bool,
      let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
      let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
      let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2
      PQ ∈ LateOwnerSpaceCandidate.classFittedClass (μ₁.prod μ₂) model γClass αClass
        (γClass Phat) (αClass Phat Qhat) (εγ N) (εα N) ∧
        densityDistance ((μ₁.prod μ₂).prod μW)
          (Definitions.Case1Alternatives (pChosen Phat) (qChosen Qhat) dd.1 dd.2 ψ ab.1 ab.2).1
          (pChosen Phat) ≤ ENNReal.ofReal (r / 2) ∧
        densityDistance (μ₁.prod μ₂)
          (Definitions.Case1Alternatives (pChosen Phat) (qChosen Qhat) dd.1 dd.2 ψ ab.1 ab.2).2
          (qChosen Qhat) ≤ ENNReal.ofReal (r / 2) := by
  have hModel := AdmissibleDensityChoices.selected_model_eq_law_model μ₁ μ₂ μW M coupling
  have hSelected (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
      (hPQ : (P,Q) ∈ model) :
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q (pChosen P) (qChosen Q) := by
    have hm : (P,Q) ∈ feasibleModel μ₁ μ₂ μW M pChosen qChosen coupling := by
      simpa only [hModel] using hPQ
    simpa only [hModel] using Case1FeasibilityComponents.feasibleModel_selected_admissible
      μ₁ μ₂ μW M pChosen qChosen coupling P Q hm
  have hSelectedAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M
      (feasibleModel μ₁ μ₂ μW M pChosen qChosen coupling) Phat Qhat
      (pChosen Phat) (qChosen Qhat) := by
    simpa only [hModel] using hSelected Phat Qhat h_anchor
  have hAC (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
      (hPQ : (P,Q) ∈ model) : (trainingMarginal P : Measure _) ≪ μ₁.prod μ₂ := by
    have hMarg := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW P (pChosen P)
      (hSelected P Q hPQ).2.1
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hClassEq (εg εa : ℝ≥0) := AENuisanceVersions.intrinsic_eq_norm_of_raw_owner
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) («model» := model)
    (p := pChosen) (q := qChosen) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα)
    h_owner Phat Qhat (hSelected Phat Qhat h_anchor) hSelected hAC εg εa
  have hResult := Papers.GeneralFunctional.Case1WeakLawPorts.SourceLawCase1BumpPerturbationsFeasibleAE_forχ_weak
    (p := pChosen) (q := qChosen) 
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling) 
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (γClass := γClass) 
    (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) 
    (Φ := Φ) (d₀ := d₀) (d₁ := d₁) (e₀ := e₀) (e₁ := e₁) 
    (dc := dc) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) 
    (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (b₀ := b₀) (b₁ := b₁) (cmin := cmin) 
    (ξ := ξ) (χ := χ)
    (h_anchor := hSelectedAnchor)
    (h_normG := (by simpa only [hModel] using h_normG))
    (h_normK := (by simpa only [hModel] using h_normK))
    (h_normModG := (by simpa only [hModel] using h_normModG))
    (h_normModK := (by simpa only [hModel] using h_normModK))
    (h_density := (by simpa only [hModel] using h_density))
    (h_neighborhood := (by simpa only [hModel] using h_neighborhood))
    (h_nuisanceC2 := (by simpa only [hModel] using h_nuisanceC2))
    (h_nuisanceBounds := (by simpa only [hModel] using h_nuisanceBounds))
    (h_remainder := (by simpa only [hModel] using h_remainder))
    (h_change := (by simpa only [hModel] using h_change))
    (h_targetC2 := (by simpa only [hModel] using h_targetC2))
    (h_hessian := (by simpa only [hModel] using h_hessian))
    (h_nontrivial := (by simpa only [hModel] using h_nontrivial))
    (h_convex := (by simpa only [hModel] using h_convex))
    (h_slice := (by simpa only [hModel] using h_slice))
    (_h_representation := (by simpa only [hModel] using h_representation))
    (h_dominated := (by simpa only [hModel] using h_dominated))
    (h_directions := (by simpa only [hModel] using h_directions))
    (h_invariant := (by simpa only [hModel] using h_invariant))
    (h_rectangle := (by simpa only [hModel] using h_rectangle))
    (h_mixed := (by simpa only [hModel] using h_mixed))
    (h_parametric := (by simpa only [hModel] using h_parametric))
    (h_owner := (by simpa only [hModel] using h_owner))
    (h_quantile := (by simpa only [hModel] using h_quantile))
    (h_floorConstant := (by simpa only [hModel] using h_floorConstant))
    (h_modulation := (by simpa only [hModel] using h_modulation))
    (a₀ := (by simpa only [hModel] using a₀))
    (ha₀ := (by simpa only [hModel] using ha₀))
    (hcap := (by simpa only [hModel] using hcap))
    (εγ := (by simpa only [hModel] using εγ))
    (εα := (by simpa only [hModel] using εα))
    (hvanish := (by simpa only [hModel] using hvanish))
    (horder := (by simpa only [hModel] using horder))
    (m := (by simpa only [hModel] using m))
    (hm := (by simpa only [hModel] using hm))
    (B := (by simpa only [hModel] using B))
    (hB := (by simpa only [hModel] using hB))
    (hpartition := (by simpa only [LawClassFrames.lawCommonMainLawPresentation,hModel] using hpartition))
    (hbalance := (by simpa only [hModel] using hbalance))
  simpa only [hModel,← hClassEq] using hResult

end Port_SourceCase1BumpPerturbationsFeasible_law_class_forχ

section Port_SourceCase1GapFourOnly_law_model_forχ
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
open Papers.GeneralFunctional Papers.GeneralFunctional.RawCommonVersionsProposal
open Papers.GeneralFunctional.Case1FeasibilityComponents
open Papers.GeneralFunctional.Case1GapComponents
-- @env: S3
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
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
  (d₀ d₁ e₀ e₁ : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)
open Papers.GeneralFunctional.Current13Case1Review
open RawCommonVersionsProposal Case1FeasibilityComponents Case1GapComponents
open RieszExtensionTargetBackend RieszExtensionCalculusRepair
local notation "pChosen" => AdmissibleDensityChoices.training μ₁ μ₂ μW M
local notation "qChosen" => AdmissibleDensityChoices.target μ₁ μ₂
local notation "model" => FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (pChosen P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (pChosen P) (qChosen Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
variable (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityTheory.Kernel (Z₁ × Z₂) W)

/-- Assume [full feasible-law anchor membership](hyp:h_anchor), [direction gauges, their axioms and bounded-modulation inequalities](hyp:h_normG,h_normK,h_normModG,h_normModK), [bounded canonical anchor densities](hyp:h_density), [positive regularity constants](hyp:h_neighborhood), [nuisance differentiability, derivative and Taylor controls](hyp:h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change), [target differentiability and Hessian bounds](hyp:h_targetC2,h_hessian), [nontrivial slicing and convex integrable nuisance slices](hyp:h_nontrivial,h_convex,h_slice), [weak fixed-kernel Riesz representation](hyp:hWeak), [finite on-domain target moments](hyp:hMom), [the same target's continuous-extension values on available nuisance classes](hyp:hValues), [its slice representation and valid differentiation under the integral](hyp:h_representation,h_dominated), [the four source directions, statistical invariance and law rectangles](hyp:h_directions,h_invariant,h_rectangle), [nonzero mixed curvature](hyp:h_mixed), [raw statistical-class compatibility](hyp:h_owner), and [the source quantile and positive floor](hyp:h_quantile,h_floorConstant). For [a positive amplitude cap within the original bounds](hyp:ha₀,hcap), [vanishing ordered radii](hyp:εγ,εα,hvanish,horder), [positive paired measurable partitions](hyp:hm,hB), [all eight balances on the common full-law presentation](hyp:hpartition), and [the curvature-dependent cap](hyp:hbalance), [eventually every sign alternative has target increase at least one quarter of the oriented mixed curvature times its two original Case1 scales](goal). -/
-- keep: Earlier arbitrary-target law-model Case1 target-gap theorem retained with its
-- original four-direction interface.
lemma SourceCase1GapFourOnly_law_model_forχ
    (h_anchor : (Phat,Qhat) ∈ model)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (pChosen Phat) (qChosen Qhat) b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (hWeak : WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ domain, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ domain hWeak hMom χ)
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat pChosen qChosen normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : LawInvariantComponents.LawInvariantDirections μ₁ μ₂ μW Phat Qhat γClass αClass d₀ e₀ ct)
    (h_rectangle : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_owner : AENuisanceVersions.RawOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)))
    (horder : Assumptions.Case1RadiusOrder εγ εα)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition :
      let C := LawClassFrames.lawCommonMainLawPresentation μ₁ μ₂ μW M coupling Phat Qhat normG normK
        d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor h_directions h_rectangle
      ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ (C.e 0) (C.e 1)
        Assumptions.Case1SelectedPartition μ₁ μ₂ μW C.p0 C.q0 Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ signs : Fin (m N) → Bool,
      let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
      let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
      let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2
      χ PQ.1 PQ.2 - χ Phat Qhat ≥ I * ab.1 * ab.2 / 4 := by
  have hModel := AdmissibleDensityChoices.selected_model_eq_law_model μ₁ μ₂ μW M coupling
  have hSelected (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
      (hPQ : (P,Q) ∈ model) :
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q (pChosen P) (qChosen Q) := by
    have hm : (P,Q) ∈ feasibleModel μ₁ μ₂ μW M pChosen qChosen coupling := by
      simpa only [hModel] using hPQ
    simpa only [hModel] using Case1FeasibilityComponents.feasibleModel_selected_admissible
      μ₁ μ₂ μW M pChosen qChosen coupling P Q hm
  have hSelectedAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M
      (feasibleModel μ₁ μ₂ μW M pChosen qChosen coupling) Phat Qhat
      (pChosen Phat) (qChosen Qhat) := by
    simpa only [hModel] using hSelected Phat Qhat h_anchor
  have hResult := Papers.GeneralFunctional.Case1WeakLawPorts.SourceLawCase1GapFourOnly_forχ_weak
    (p := pChosen) (q := qChosen) 
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling) 
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) 
    (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) 
    (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) 
    (Φ := Φ) (d₀ := d₀) (d₁ := d₁) (e₀ := e₀) (e₁ := e₁) 
    (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) 
    (Lχ₃ := Lχ₃) (b₀ := b₀) (b₁ := b₁) (cmin := cmin) (ξ := ξ) 
    (χ := χ) (κ := κ)
    (h_anchor := hSelectedAnchor)
    (h_normG := (by simpa only [hModel] using h_normG))
    (h_normK := (by simpa only [hModel] using h_normK))
    (h_normModG := (by simpa only [hModel] using h_normModG))
    (h_normModK := (by simpa only [hModel] using h_normModK))
    (h_density := (by simpa only [hModel] using h_density))
    (h_neighborhood := (by simpa only [hModel] using h_neighborhood))
    (h_nuisanceC2 := (by simpa only [hModel] using h_nuisanceC2))
    (h_nuisanceBounds := (by simpa only [hModel] using h_nuisanceBounds))
    (h_remainder := (by simpa only [hModel] using h_remainder))
    (h_change := (by simpa only [hModel] using h_change))
    (h_targetC2 := (by simpa only [hModel] using h_targetC2))
    (h_hessian := (by simpa only [hModel] using h_hessian))
    (h_nontrivial := (by simpa only [hModel] using h_nontrivial))
    (h_convex := (by simpa only [hModel] using h_convex))
    (h_slice := (by simpa only [hModel] using h_slice))
    (hWeak := (by simpa only [hModel] using hWeak))
    (hMom := (by simpa only [hModel] using hMom))
    (hValues := (by simpa only [hModel] using hValues))
    (h_representation := (by simpa only [hModel] using h_representation))
    (h_dominated := (by simpa only [hModel] using h_dominated))
    (h_directions := (by simpa only [hModel] using h_directions))
    (h_invariant := (by simpa only [hModel] using h_invariant))
    (h_rectangle := (by simpa only [hModel] using h_rectangle))
    (h_mixed := (by simpa only [hModel] using h_mixed))
    (h_owner := (by simpa only [hModel] using h_owner))
    (h_quantile := (by simpa only [hModel] using h_quantile))
    (h_floorConstant := (by simpa only [hModel] using h_floorConstant))
    (a₀ := (by simpa only [hModel] using a₀))
    (ha₀ := (by simpa only [hModel] using ha₀))
    (hcap := (by simpa only [hModel] using hcap))
    (εγ := (by simpa only [hModel] using εγ))
    (εα := (by simpa only [hModel] using εα))
    (hvanish := (by simpa only [hModel] using hvanish))
    (horder := (by simpa only [hModel] using horder))
    (m := (by simpa only [hModel] using m))
    (hm := (by simpa only [hModel] using hm))
    (B := (by simpa only [hModel] using B))
    (hB := (by simpa only [hModel] using hB))
    (hpartition := (by simpa only [LawClassFrames.lawCommonMainLawPresentation,hModel] using hpartition))
    (hbalance := (by simpa only [hModel] using hbalance))
  simpa only [hModel] using hResult

end Port_SourceCase1GapFourOnly_law_model_forχ

section Port_SourceCase1HellingerFourOnly_law_model_forχ
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
open Papers.GeneralFunctional Papers.GeneralFunctional.RawCommonVersionsProposal
open Case1FeasibilityComponents Case1HellingerComponents
-- @env: S3
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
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
  (d₀ d₁ e₀ e₁ : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)
open Papers.GeneralFunctional.Current13Case1Review
open RawCommonVersionsProposal Case1FeasibilityComponents Case1GapComponents
open RieszExtensionTargetBackend RieszExtensionCalculusRepair
local notation "pChosen" => AdmissibleDensityChoices.training μ₁ μ₂ μW M
local notation "qChosen" => AdmissibleDensityChoices.target μ₁ μ₂
local notation "model" => FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (pChosen P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (pChosen P) (qChosen Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)

/-- Assume [full feasible-law anchor membership](hyp:h_anchor), [direction gauges, their axioms and bounded-modulation inequalities](hyp:h_normG,h_normK,h_normModG,h_normModK), [bounded canonical anchor densities](hyp:h_density), [positive regularity constants](hyp:h_neighborhood), [nuisance differentiability, derivative and Taylor controls](hyp:h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change), [target differentiability and Hessian bounds](hyp:h_targetC2,h_hessian), [nontrivial slicing and convex integrable nuisance slices](hyp:h_nontrivial,h_convex,h_slice), [the same target's slice identity and integral differentiation](hyp:h_representation,h_dominated), [the four source directions, statistical invariance and actual-law rectangles](hyp:h_directions,h_invariant,h_rectangle), [nonzero mixed curvature and raw nuisance-class compatibility](hyp:h_mixed,h_owner), and [the source quantile and positive floor](hyp:h_quantile,h_floorConstant). Given [a positive amplitude cap within the original bounds](hyp:ha₀,hcap), [vanishing ordered radii](hyp:εγ,εα,hvanish,horder), [positive paired partitions](hyp:hm,hB), [the density-only four-direction balances](hyp:hpartition), [the curvature-dependent cap](hyp:hbalance), and [the prescribed testing partition size](hyp:hsize), [the full-law sign-mixture experiment satisfies the original squared Hellinger bound at every positive sample count](goal). -/
-- keep: Earlier arbitrary-target law-model Case1 mixture-Hellinger theorem retained
-- for public API compatibility.
lemma SourceCase1HellingerFourOnly_law_model_forχ
    (h_anchor : (Phat,Qhat) ∈ model)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (pChosen Phat) (qChosen Qhat) b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat pChosen qChosen normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : LawInvariantComponents.LawInvariantDirections μ₁ μ₂ μW Phat Qhat γClass αClass d₀ e₀ ct)
    (h_rectangle : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_owner : AENuisanceVersions.RawOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)))
    (horder : Assumptions.Case1RadiusOrder εγ εα)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      Assumptions.Case1DensityPartition μ₁ μ₂ μW (pChosen Phat) (qChosen Qhat) dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    (hsize : ∀ N, ∀ hN : 0 < N, m N = (Definitions.TestingParameters N hN ξ h_quantile).2.1)
    :
    let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∀ N : ℕ, 0 < N →
      let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
      let alternatives := fun signs =>
        let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
        rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2
      
      let prior := (PMF.uniformOfFintype (Fin (m N) → Bool)).toMeasure
      let μ := jointSampleLaw Phat Qhat N
      let mix := Measure.bind prior (fun signs =>
        jointSampleLaw (alternatives signs).1 (alternatives signs).2 N)
      Causalean.Stat.hellingerSqDensity (μ + mix)
        (fun x => (μ.rnDeriv (μ + mix) x).toReal)
        (fun x => (mix.rnDeriv (μ + mix) x).toReal) ≤ (2 * ξ - 1) ^ 2 / 4 := by
  have hModel := AdmissibleDensityChoices.selected_model_eq_law_model μ₁ μ₂ μW M coupling
  have hSelected (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
      (hPQ : (P,Q) ∈ model) :
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q (pChosen P) (qChosen Q) := by
    have hm : (P,Q) ∈ feasibleModel μ₁ μ₂ μW M pChosen qChosen coupling := by
      simpa only [hModel] using hPQ
    simpa only [hModel] using Case1FeasibilityComponents.feasibleModel_selected_admissible
      μ₁ μ₂ μW M pChosen qChosen coupling P Q hm
  have hSelectedAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M
      (feasibleModel μ₁ μ₂ μW M pChosen qChosen coupling) Phat Qhat
      (pChosen Phat) (qChosen Qhat) := by
    simpa only [hModel] using hSelected Phat Qhat h_anchor
  have hResult := Papers.GeneralFunctional.Case1WeakLawPorts.SourceLawCase1HellingerFourOnly_forχ_weak
    (p := pChosen) (q := qChosen) 
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling) 
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (γClass := γClass) 
    (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) 
    (Φ := Φ) (d₀ := d₀) (d₁ := d₁) (e₀ := e₀) (e₁ := e₁) 
    (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) 
    (Lχ₃ := Lχ₃) (b₀ := b₀) (b₁ := b₁) (cmin := cmin) (ξ := ξ) 
    (χ := χ)
    (_h_anchor := hSelectedAnchor)
    (h_normG := (by simpa only [hModel] using h_normG))
    (h_normK := (by simpa only [hModel] using h_normK))
    (h_normModG := (by simpa only [hModel] using h_normModG))
    (h_normModK := (by simpa only [hModel] using h_normModK))
    (h_density := (by simpa only [hModel] using h_density))
    (h_neighborhood := (by simpa only [hModel] using h_neighborhood))
    (_h_nuisanceC2 := (by simpa only [hModel] using h_nuisanceC2))
    (_h_nuisanceBounds := (by simpa only [hModel] using h_nuisanceBounds))
    (_h_remainder := (by simpa only [hModel] using h_remainder))
    (_h_change := (by simpa only [hModel] using h_change))
    (_h_targetC2 := (by simpa only [hModel] using h_targetC2))
    (_h_hessian := (by simpa only [hModel] using h_hessian))
    (_h_nontrivial := (by simpa only [hModel] using h_nontrivial))
    (_h_convex := (by simpa only [hModel] using h_convex))
    (_h_slice := (by simpa only [hModel] using h_slice))
    (_h_representation := (by simpa only [hModel] using h_representation))
    (_h_dominated := (by simpa only [hModel] using h_dominated))
    (h_directions := (by simpa only [hModel] using h_directions))
    (_h_invariant := (by simpa only [hModel] using h_invariant))
    (h_rectangle := (by simpa only [hModel] using h_rectangle))
    (_h_mixed := (by simpa only [hModel] using h_mixed))
    (_h_owner := (by simpa only [hModel] using h_owner))
    (h_quantile := (by simpa only [hModel] using h_quantile))
    (_h_floorConstant := (by simpa only [hModel] using h_floorConstant))
    (a₀ := (by simpa only [hModel] using a₀))
    (ha₀ := (by simpa only [hModel] using ha₀))
    (hcap := (by simpa only [hModel] using hcap))
    (εγ := (by simpa only [hModel] using εγ))
    (εα := (by simpa only [hModel] using εα))
    (_hvanish := (by simpa only [hModel] using hvanish))
    (_horder := (by simpa only [hModel] using horder))
    (m := (by simpa only [hModel] using m))
    (hm := (by simpa only [hModel] using hm))
    (B := (by simpa only [hModel] using B))
    (hB := (by simpa only [hModel] using hB))
    (hpartition := (by simpa only [LawClassFrames.lawCommonMainLawPresentation,hModel] using hpartition))
    (hbalance := (by simpa only [hModel] using hbalance))
    (hsize := (by simpa only [hModel] using hsize))
  simpa only [hModel] using hResult

end Port_SourceCase1HellingerFourOnly_law_model_forχ

end Papers.GeneralFunctional.Case1WeakLawPorts
