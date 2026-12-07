module
public import Papers.GeneralFunctional.Helpers.AEMixedRate
public import Papers.GeneralFunctional.Helpers.PopulationDirectionPackage
public import Papers.GeneralFunctional.Helpers.PopulationRegularityBoundsRestriction
public import Papers.GeneralFunctional.Helpers.PopulationSliceRestriction
public import Papers.GeneralFunctional.Helpers.PopulationRieszRestriction
public import Papers.GeneralFunctional.Helpers.PopulationLocalOwner
public import Papers.GeneralFunctional.Helpers.PopulationAlphaClasses

/-! The full population-auxiliary mixed-bias Main lower rate, using an internal local testing model. -/
@[expose] public section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.PopulationModelRestriction
open RieszExtensionTargetBackend RawCommonVersionsProposal
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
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
  (αClass : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P)
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)

variable (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Kernel (Z₁ × Z₂) W)


set_option maxHeartbeats 12000000 in
/-- Assume [an admissible fixed anchor with bounded densities](hyp:h_anchor,h_density),
[direction-norm axioms and bounded-modulation inequalities](hyp:h_normG,h_normK,h_normModG,h_normModK),
[nontrivial slicing and convex integrable slices](hyp:h_nontrivial,h_convex),
[the target's slice formula and valid integral differentiation](hyp:h_representation,h_dominated),
[positive neighborhood constants](hyp:h_neighborhood),
[nuisance differentiability and derivative, Taylor and change bounds](hyp:h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change),
[target differentiability and Hessian controls](hyp:h_targetC2,h_hessian),
[the complete modulated population direction package](hyp:h_directions),
[agreement of the reference regression, population auxiliary and raw fibre versions](hyp:h_owner),
[a quantile strictly between one half and one and a positive floor constant](hyp:h_quantile,h_floorConstant),
[weak conditional-kernel Riesz data and finite on-domain moments](hyp:hWeak,hMom),
[the actual target's available-class extension values](hyp:hValues), [an affine score](hyp:hAffine),
[finite conditional score sections with zero kernel means](hyp:hKernelMoment), and
[finite auxiliary-weighted score-intercept moments under each law whenever its regression is population-square-integrable](hyp:hWeighted).
Then [there are fixed positive constants such that, for every pair of vanishing tolerance sequences
obeying the eventual inverse-square-root floors, the eventual minimax quantile risk over the entire
model's anchor-centered population fitted class is at least a positive constant times the tolerance
product plus the inverse square root of sample size](goal). -/
theorem population_mixed_main_forχ
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat))
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p Phat) (q
      Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p Phat) (q Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_directions : PopulationMainDirectionsWithLaw μ₁ μ₂ μW model Phat Qhat p q
      normG normK χ γClass αClass true false)
    (h_owner : PopulationNuisanceVersions.RawOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (hWeak : RieszExtensionCalculusRepair.WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ domain, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ domain hWeak hMom χ)
    (hAffine : Assumptions.MixedBiasAffineScore ρ)
    (hKernelMoment : ∀ PQ ∈ model,
      ConditionalFamilySourceDraft.KernelScoreMoment PQ.1 (κ PQ.1) ρ (γ PQ.1))
    (hWeighted : ∀ PQ ∈ model,
      MemLp (γ PQ.1) 2 (trainingMarginal PQ.1 : Measure _) →
      Integrable (fun o => ρ o 0 * α PQ.1 PQ.2 o.1) (PQ.1 : Measure _))
    : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainMixedBiasToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (PopulationAlphaClasses.FittedClass (μ₁.prod μ₂) model γClass αClass Phat
              (γClass Phat) (αClass Phat Qhat) (εγ N) (εα N)) := by
  classical
  obtain ⟨b₀,b₁,hBounds⟩ := h_density
  let η := min r (b₀ / 2)
  have hη : 0 < η := lt_min h_neighborhood.1 (half_pos hBounds.2.2.1)
  have hηr : η ≤ r := min_le_left _ _
  have hηb : η ≤ b₀ / 2 := min_le_right _ _
  have hpLower : ∀ᵐ o ∂(μ₁.prod μ₂).prod μW, b₀ ≤ p Phat o :=
    hBounds.2.2.2.2.1.mono fun _ h => h.1
  have hqLower : ∀ᵐ z ∂μ₁.prod μ₂, b₀ ≤ q Qhat z :=
    hBounds.2.2.2.2.2.mono fun _ h => h.1
  let smallCoupling := fun P Q => coupling P Q ∧
    (P,Q) ∈ LawTube ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) (p Phat) (q Qhat) η
  let small := feasibleModel μ₁ μ₂ μW M p q smallCoupling
  have hEq : small = LocalModel ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
      model (p Phat) (q Qhat) η := by
    ext PQ
    constructor
    · rintro ⟨hp,hq,hF,hC,hTube⟩
      exact ⟨⟨hp,hq,hF,hC⟩,hTube⟩
    · rintro ⟨⟨hp,hq,hF,hC⟩,hTube⟩
      exact ⟨hp,hq,hF,hC,hTube⟩
  have hSub : small ⊆ model := by
    rw [hEq]
    exact localModel_subset _ _ _ _ _ _
  have hSelected := Case1FeasibilityComponents.feasibleModel_selected_admissible
    μ₁ μ₂ μW M p q coupling
  have hAC (P : ProbabilityMeasure ((Z₁ × Z₂) × W))
      (Q : ProbabilityMeasure (Z₁ × Z₂)) (hPQ : (P,Q) ∈ model) :
      (trainingMarginal P : Measure _) ≪ μ₁.prod μ₂ := by
    have hm := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW P (p P)
      (hSelected P Q hPQ).2.1
    rw [← hm.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hAnchorMem : (Phat,Qhat) ∈ small := by
    rw [hEq]
    exact localModel_anchor _ _ _ _ _ _ _ _ h_anchor.1 hBounds.1 hBounds.2.1
  have hAnchorSmall : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M small
      Phat Qhat (p Phat) (q Qhat) := ⟨hAnchorMem,h_anchor.2⟩
  let αRef := referenceAlphaShadow μ₁ μ₂ valueα p q
  have hOwnerSmall : AENuisanceVersions.RawOwner μ₁ μ₂ μW M small
      γClass αRef Γγ Γα valueγ valueα := by
    rw [hEq]
    exact population_owner_local_reference μ₁ μ₂ μW M model (p Phat) (q Qhat)
      η r b₀ normG normK γClass αClass Γγ Γα valueγ valueα p q
      hηr hBounds.2.2.1 hη.le hηb hpLower h_nuisanceC2 h_owner hSelected
  have hReverse (P : ProbabilityMeasure ((Z₁ × Z₂) × W))
      (Q : ProbabilityMeasure (Z₁ × Z₂)) (hPQ : (P,Q) ∈ small) :
      μ₁.prod μ₂ ≪ (trainingMarginal P : Measure _) := by
    have hAD : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M
        (LocalModel ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) model (p Phat) (q Qhat) η)
        P Q (p P) (q Q) := ⟨hEq ▸ hPQ,(hSelected P Q (hSub hPQ)).2⟩
    exact reference_ac_of_local_admissible μ₁ μ₂ μW M model (p Phat) (q Qhat)
      b₀ η hBounds.2.2.1 hη.le hηb hpLower P Q (p P) (q Q) hAD
  have hDirectionsSmall : SourceMainDirectionsWithLaw μ₁ μ₂ μW small Phat Qhat p q
      normG normK χ γClass αRef true false := by
    rw [hEq]
    exact population_main_directions_local_reference μ₁ μ₂ μW M model Phat Qhat p q
      normG normK h_normG h_normK χ γClass αClass αRef Γγ Γα valueγ valueα
      (p Phat) (q Qhat) hBounds.1 hBounds.2.1 b₀ η hBounds.2.2.1 hη hηb hpLower hqLower
      h_owner (hEq ▸ hOwnerSmall) hSelected hAC
      (fun P Q hPQ => hReverse P Q (hEq.symm ▸ hPQ)) (hEq ▸ hAnchorMem) true false h_directions
  have hWeakSmall := weakRiesz_restrict small model κ γ α νm νρ m₁ ρ domain hSub hWeak
  have hMomSmall := moments_restrict small model m₁ domain hSub hMom
  have hValuesSmall := availableValues_restrict small model κ γ α νm νρ m₁ ρ domain
    hSub hWeak hMom χ hValues
  obtain ⟨δ,hδ,C,hC,hRate⟩ := AEMixedRate.source_mixed_main_forχ
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := smallCoupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αRef)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ)
    hAnchorSmall h_normG h_normK h_normModG h_normModK ⟨b₀,b₁,hBounds⟩ h_nontrivial h_convex
    (reference_slice_dependence_of_raw_owner μ₁ μ₂ μW M small γClass αRef Γγ Γα valueγ valueα hOwnerSmall)
    (targetSlice_restrict μ₁ μ₂ μW M small model χ Φ hSub h_representation)
    (sliceDominated_restrict μ₁ μ₂ μW M small model (p Phat) (q Qhat) normG normK r Φ hSub h_dominated)
    h_neighborhood
    (nuisanceC2_restrict μ₁ μ₂ μW M small model (p Phat) (q Qhat) normG normK r valueγ valueα hSub h_nuisanceC2)
    (nuisanceBounds_restrict μ₁ μ₂ μW M small model (p Phat) (q Qhat) normG normK r valueγ valueα Phat L₁ L₂ hSub h_nuisanceBounds)
    (nuisanceTaylor_restrict μ₁ μ₂ μW M small model (p Phat) (q Qhat) normG normK r ct valueγ valueα Phat L₂ hSub h_remainder)
    (firstChange_restrict μ₁ μ₂ μW M small model (p Phat) (q Qhat) normG normK r ct valueγ valueα Phat L₁ hSub h_change)
    (targetC2_restrict μ₁ μ₂ μW M small model (p Phat) (q Qhat) normG normK r χ hSub h_targetC2)
    (targetHessian_restrict μ₁ μ₂ μW M small model (p Phat) (q Qhat) normG normK r ct χ Lχ₂ Lχ₃ hSub h_hessian)
    hDirectionsSmall hOwnerSmall h_quantile h_floorConstant hWeakSmall hMomSmall hValuesSmall
    hAffine (fun PQ hPQ => hKernelMoment PQ (hSub hPQ))
    (fun PQ hPQ hγ => hWeighted PQ (hSub hPQ) hγ)
  refine ⟨δ,hδ,C,hC,?_⟩
  intro εγ εα hV hF
  obtain ⟨N₀,hN₀⟩ := hRate εγ εα hV hF
  refine ⟨N₀,?_⟩
  intro N hNN hN
  have hVersions := h_owner Phat Qhat (p Phat) (q Qhat) h_anchor
  rw [PopulationAlphaClasses.fittedClass_eq_norm (μ₁.prod μ₂) model γClass αClass Phat
    (γClass Phat) (αClass Phat Qhat) γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)
    hAC (hReverse Phat Qhat hAnchorMem) hVersions.1 hVersions.2.1
    (fun P Q hPQ => (h_owner P Q (p P) (q Q) (hSelected P Q hPQ)).1)
    (fun P Q hPQ => (h_owner P Q (p P) (q Q) (hSelected P Q hPQ)).2.1)]
  exact (hN₀ N hNN hN).trans (MainRateComponents.cs_minimax_mono_class χ N hN ξ
    ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩ _ _
    (normFittedClass_mono_model small model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N) hSub))
end Papers.GeneralFunctional.PopulationModelRestriction
