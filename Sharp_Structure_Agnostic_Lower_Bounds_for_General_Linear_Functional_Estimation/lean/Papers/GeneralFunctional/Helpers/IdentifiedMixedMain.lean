module

public import Papers.GeneralFunctional.AlignmentV2NaturalOverviewComponents
public import Papers.GeneralFunctional.Helpers.SelectedNuisanceCompatibility

/-!
# Mixed-main source interface with identified nuisance families

The all-law compatibility certificate binds the same operational nuisances to their
statistical L2 classes. The existing mixed-main endpoint and its proof remain intact.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Papers.GeneralFunctional.RieszExtensionTargetBackend
section IdentifiedMixedMain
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
  (r ct L₁ L₂ Lχ₂ Lχ₃ cmin ξ : ℝ)

local notation "pChosen" => AdmissibleDensityChoices.training μ₁ μ₂ μW M
local notation "qChosen" => AdmissibleDensityChoices.target μ₁ μ₂
local notation "model" => FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (pChosen P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (pChosen P) (qChosen Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)



/-- From [anchor membership](hyp:h_anchor), [training direction norms](hyp:h_normG), [target
direction norms](hyp:h_normK), [training modulation control](hyp:h_normModG), [target
modulation control](hyp:h_normModK), [bounded anchor densities](hyp:h_density), [nontrivial
slicing](hyp:h_nontrivial), [convex integrable slices](hyp:h_convex), and [conditional slice
representations](hyp:h_slice), retain [the target slice integral](hyp:h_representation) and
[its dominated derivatives](hyp:h_dominated). Use [positive regularity
constants](hyp:h_neighborhood), [nuisance differentiability](hyp:h_nuisanceC2), [nuisance
derivative bounds](hyp:h_nuisanceBounds), [Taylor remainders](hyp:h_remainder), [first
derivative variation](hyp:h_change), [target differentiability](hyp:h_targetC2), and [Hessian
bounds](hyp:h_hessian). With [the law-level direction family](hyp:h_directions), [the complete
common-version owner](hyp:h_owner), [the risk quantile](hyp:h_quantile), and [the positive
floor constant](hyp:h_floorConstant), use [weak fixed-kernel Riesz identities](hyp:hWeak),
[on-domain moment integrability](hyp:hMom), [the same target extension values](hyp:hValues),
[an affine score](hyp:hAffine), [actual kernel moment equations](hyp:hKernelMoment), and [the
displayed same-law moment conditions](hyp:hExpected). Then [the original
product-plus-parametric minimax lower bound holds for the unchanged fitted class](goal). A
closed all-law certificate identifies the operational nuisance families before reusing the
saved proof; all common original and modulation intervals remain unchanged. -/
-- keep: Legacy source_mixed_main_with_identified_nuisances API; preserve its signature and proof.
-- Canonical Mixed uses AELawMain.source_mixed_main_from_displayed_moments_ae with the AE owner.
theorem source_mixed_main_with_identified_nuisances
    (h_anchor : (Phat, Qhat) ∈ model)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (pChosen
      Phat) (qChosen Qhat))
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (pChosen
      Phat) (qChosen
      Qhat) normG normK r Φ)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (pChosen Phat)
      (qChosen Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (pChosen
      Phat) (qChosen
      Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (pChosen Phat)
      (qChosen Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (pChosen Phat)
      (qChosen Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (pChosen Phat)
      (qChosen Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (pChosen Phat) (qChosen
      Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_directions : SourceMainDirectionsWithLaw μ₁ μ₂ μW model Phat Qhat pChosen qChosen
      normG normK χ γClass αClass true false)
    (h_owner : Assumptions.SourceBkOwner1AtAnchor μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα pChosen qChosen Phat Qhat)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (hWeak : RieszExtensionCalculusRepair.WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ domain, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ domain hWeak hMom χ)
    (hAffine : Assumptions.MixedBiasAffineScore ρ)
    (hKernelMoment : ∀ PQ ∈ model,
      ConditionalFamilySourceDraft.KernelScoreMoment PQ.1 (κ PQ.1) ρ (γ PQ.1))
    (hExpected : RieszExtensionSourceBindings.SourceDisplayedMomentConditions
      model κ γ α νm m₁ ρ domain (fun _ => (∅ : Set (Z₁ × Z₂ → ℝ))))
    : ∃ δ : ℝ, 0 < δ ∧
      ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainMixedBiasToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  have hCompatibility := Assumptions.selected_nuisance_classes_on_law_model
    μ₁ μ₂ μW M coupling γClass αClass Γγ Γα valueγ valueα h_owner.1
  have hStatisticalOwner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass
      Γγ Γα valueγ valueα pChosen qChosen :=
    { raw := h_owner.1.raw
      selected_measurable := fun P Q hAdmitted => (hCompatibility P Q hAdmitted.1).2.2 }
  exact source_mixed_main_from_displayed_moments
    (κ := κ) (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK)
    (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain)
    (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα)
    (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (χ := χ)
    (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (cmin := cmin) (ξ := ξ)
    h_anchor h_normG h_normK h_normModG h_normModK h_density h_nontrivial h_convex h_slice
    h_representation h_dominated h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder
    h_change h_targetC2 h_hessian h_directions ⟨hStatisticalOwner, h_owner.2⟩
    h_quantile h_floorConstant hWeak hMom hValues hAffine hKernelMoment hExpected

end IdentifiedMixedMain
end Papers.GeneralFunctional.RieszExtensionTargetBackend
