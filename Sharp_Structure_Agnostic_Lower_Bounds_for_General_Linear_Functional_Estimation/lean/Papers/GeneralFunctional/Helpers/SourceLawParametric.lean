module

public import Papers.GeneralFunctional.Helpers.AEParametricRate
public import Papers.GeneralFunctional.Helpers.AdmissibleDensityChoices

/-! The parametric lower rate uses the entire feasible-law model and intrinsic nuisance budgets. -/

public section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.SourceLawParametric
open RieszExtensionTargetBackend



open Filter ProbabilityTheory
open scoped NNReal Topology
open RawCommonVersionsProposal
-- @env: S3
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
/-- Given [an anchor in the full feasible-law model](hyp:h_anchor), [gauges satisfying the direction-norm axioms](hyp:h_normG,h_normK),
[convex integrable slices and bounded anchor density](hyp:h_convex,h_density),
[positive local radii and derivative constants](hyp:h_neighborhood),
[nuisance differentiability and derivative bounds](hyp:h_nuisanceC2,h_nuisanceBounds),
[the Taylor and derivative-change bounds](hyp:h_remainder,h_change),
[the actual target's differentiability and Hessian controls](hyp:h_targetC2,h_hessian),
[one finite locally feasible direction with nonzero first target derivative](hyp:h_parametric),
[an interior testing quantile](hyp:h_quantile), [a positive radius-floor constant](hyp:h_floorConstant)
and [the a.e. owner of the selected nuisance classes](hyp:h_owner),
[the intrinsic nuisance-class uncertainty sets over all feasible laws have the original eventual inverse-square-root
sample-size minimax lower rate for the explicit target χ](goal).
The retained proof constructs the parametric direction's own local radius;
no Riesz-domain membership or target equality outside that proof family is assumed. -/
-- keep: Earlier arbitrary-target law-class root-n lower-bound endpoint retained
-- alongside later operational-target assemblies.
lemma source_parametric_rootn_law_class_forχ
    (h_anchor : (Phat,Qhat) ∈ model)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (pChosen
      Phat) (qChosen Qhat))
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
    (h_parametric : Assumptions.ParametricDirectionNonzero μ₁ μ₂ μW model Phat Qhat pChosen qChosen normG
      normK χ)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)

    (h_owner : AENuisanceVersions.RawOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα)
    : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.MainMixedBiasToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C / Real.sqrt N) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (LateOwnerSpaceCandidate.classFittedClass (μ₁.prod μ₂) model γClass αClass
              (γClass Phat) (αClass Phat Qhat) (εγ N) (εα N)) := by
  have hModel := AdmissibleDensityChoices.selected_model_eq_law_model μ₁ μ₂ μW M coupling
  have hSelected (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
      (hPQ : (P,Q) ∈ model) :
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q (pChosen P) (qChosen Q) := by
    have hm : (P,Q) ∈ feasibleModel μ₁ μ₂ μW M pChosen qChosen coupling := by
      simpa only [hModel] using hPQ
    simpa only [hModel] using Case1FeasibilityComponents.feasibleModel_selected_admissible
      μ₁ μ₂ μW M pChosen qChosen coupling P Q hm
  have hAC (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
      (hPQ : (P,Q) ∈ model) : (trainingMarginal P : Measure _) ≪ μ₁.prod μ₂ := by
    have hMarg := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW P (pChosen P)
      (hSelected P Q hPQ).2.1
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hClassEq (εγ εα : ℝ≥0) := AENuisanceVersions.intrinsic_eq_norm_of_raw_owner
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) («model» := model)
    (p := pChosen) (q := qChosen) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα)
    h_owner Phat Qhat (hSelected Phat Qhat h_anchor) hSelected hAC εγ εα
  have hRate := AEParametricRate.parametric_rootn_forχ
    (p := pChosen) (q := qChosen) (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW)
    (M := M) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG)
    (normK := normK) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα)
    (valueγ := valueγ) (valueα := valueα) (r := r) (ct := ct) (L₁ := L₁)
    (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ)
    (χ := χ)
  rw [hModel] at hRate
  have hBound := hRate
    (hSelected Phat Qhat h_anchor) h_normG h_normK h_convex h_density h_neighborhood
    h_nuisanceC2 h_nuisanceBounds h_remainder h_change h_targetC2 h_hessian
    h_parametric h_quantile h_floorConstant h_owner
  simpa only [← hClassEq] using hBound

end Papers.GeneralFunctional.SourceLawParametric
