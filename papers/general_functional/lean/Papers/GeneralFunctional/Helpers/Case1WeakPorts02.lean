/- UNCOMPILED additive Case1 proposal; no source registration or native claim. -/
module
public import Papers.GeneralFunctional.Helpers.Case1WeakPorts01
public import Papers.GeneralFunctional.AlignmentV2NaturalCase1Aux
public import Papers.GeneralFunctional.Helpers.AECase1Membership
public import Papers.GeneralFunctional.Helpers.AECase1Product
public import Papers.GeneralFunctional.Helpers.AERawInvariance
public import Papers.GeneralFunctional.Helpers.LawClassFrames
public import Papers.GeneralFunctional.Helpers.LawClassCaseRates
@[expose] public section
set_option autoImplicit false
namespace Papers.GeneralFunctional.Case1WeakLawPorts

section Port_SourceLawCase1GapFourOnly_forχ_weak
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
open Papers.GeneralFunctional Papers.GeneralFunctional.RawCommonVersionsProposal
open Papers.GeneralFunctional.Case1FeasibilityComponents
open Papers.GeneralFunctional.Case1GapComponents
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
local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
variable (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityTheory.Kernel (Z₁ × Z₂) W)

/-- Assume [an admissible anchor and bounded densities](hyp:h_anchor,h_density), [direction gauges, their axioms and bounded-modulation inequalities](hyp:h_normG,h_normK,h_normModG,h_normModK), [positive regularity constants](hyp:h_neighborhood), [nuisance differentiability, derivative and Taylor bounds](hyp:h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change), [target differentiability and Hessian controls](hyp:h_targetC2,h_hessian), [nontrivial slicing and convex integrable nuisance slices](hyp:h_nontrivial,h_convex,h_slice), [weak fixed-kernel Riesz representation](hyp:hWeak), [finite target moments on the moment domain](hyp:hMom), [evaluation of this same target by the continuous extension on available classes](hyp:hValues), [its slice representation and valid differentiation under the integral](hyp:h_representation,h_dominated), [the four source directions, statistical invariance and feasible rectangles](hyp:h_directions,h_invariant,h_rectangle), [nonzero mixed curvature](hyp:h_mixed), [raw nuisance-class compatibility](hyp:h_owner), and [the quantile and positive floor](hyp:h_quantile,h_floorConstant). Given [a positive amplitude cap within the original density, neighborhood and time bounds](hyp:ha₀,hcap), [vanishing ordered radii](hyp:εγ,εα,hvanish,horder), [positive paired measurable partitions](hyp:hm,hB), [all eight selected balances on the common presentation](hyp:hpartition), and [the curvature-dependent cap](hyp:hbalance), [eventually every sign alternative has the original quarter-product target gap, with invariant-axis affinity derived from these source conditions](goal). -/
lemma SourceLawCase1GapFourOnly_forχ_weak
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p Phat) (q Qhat) b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p Phat) (q Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (hWeak : WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ domain, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ domain hWeak hMom χ)
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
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
      let C := commonMainLawPresentation μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
        d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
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
  classical
  let C := commonMainLawPresentation μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
  let c := ct/4
  let aSmall := min a₀ (ct/16)
  let ddOld := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
  let ddNew := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ (C.e 0) (C.e 1)
  let Iold := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ ddOld.1 ddOld.2
  let Inew := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ ddNew.1 ddNew.2
  have hct : 0 < ct := h_directions.1
  have hc : 0 < c := by dsimp [c]; positivity
  have hcc : c ≤ ct := by dsimp [c]; linarith
  have haSmall : 0 < aSmall := lt_min ha₀ (div_pos hct (by norm_num))
  have haSmallOld : aSmall ≤ a₀ := min_le_left _ _
  have hcaps : a₀ ≤ 1 ∧ a₀ ≤ r/4 ∧ a₀ ≤ b₀/4 ∧ a₀ ≤ ct/4 := by
    simpa only [le_min_iff] using hcap
  have haSmallCt : aSmall ≤ c/4 := by
    dsimp [aSmall,c]
    nlinarith [min_le_right a₀ (ct/16)]
  have hcapSmall : aSmall ≤ min 1 (min (r/4) (min (b₀/4) (c/4))) :=
    le_min (haSmallOld.trans hcaps.1)
      (le_min (haSmallOld.trans hcaps.2.1)
        (le_min (haSmallOld.trans hcaps.2.2.1) haSmallCt))
  have hAE₀ : (C.e 0).1 =ᵐ[((μ₁.prod μ₂).prod μW)] d₀.1 ∧
      (C.e 0).2 =ᵐ[μ₁.prod μ₂] d₀.2 := by simpa [mainFourDirections] using C.e_ae 0
  have hAE₁ : (C.e 1).1 =ᵐ[((μ₁.prod μ₂).prod μW)] d₁.1 ∧
      (C.e 1).2 =ᵐ[μ₁.prod μ₂] d₁.2 := by simpa [mainFourDirections] using C.e_ae 1
  have hOriented := orientedCase1Directions_congr_ae μ₁ μ₂ μW normG normK Phat Qhat χ
    d₀ d₁ (C.e 0) (C.e 1) hAE₀.1 hAE₀.2 hAE₁.1 hAE₁.2
  have hIeq : Inew = Iold :=
    targetSecondRaw_congr_ae μ₁ μ₂ μW Phat Qhat χ ddOld.1 ddOld.2 ddNew.1 ddNew.2
      hOriented.1 hOriented.2.1 hOriented.2.2.1 hOriented.2.2.2
  have hbalanceNew : aSmall ≤ Inew/(16*(Lχ₃+1)) := by
    rw [hIeq]
    exact haSmallOld.trans hbalance
  have hDensityNew := anchorDensityBounds_of_ae ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    Phat Qhat (p Phat) C.p0 (q Qhat) C.q0 b₀ b₁ h_density
    C.anchor_admissible.2.1 C.anchor_admissible.2.2.1 C.p0_ae C.q0_ae
  have hNeighborhoodNew : Assumptions.RegularityNeighborhood r c L₁ L₂ Lχ₂ Lχ₃ :=
    ⟨h_neighborhood.1,hc,h_neighborhood.2.2⟩
  have hC2New := Eq.mpr (nuisanceTwiceDifferentiable_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK valueγ valueα) h_nuisanceC2
  have hBoundsNew := Eq.mpr (nuisanceDerivativesBounded_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK Phat valueγ valueα L₁ L₂) h_nuisanceBounds
  have hTaylorAnchor := Eq.mpr (nuisanceTaylorRemainders_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK Phat valueγ valueα ct L₂) h_remainder
  have hTaylorNew := MainRateComponents.nuisance_taylor_shrink_ct μ₁ μ₂ μW M model
    C.p0 C.q0 normG normK r c ct Phat valueγ valueα L₂ hcc hTaylorAnchor
  have hChangeAnchor := Eq.mpr (firstDerivativeChanges_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK Phat valueγ valueα ct L₁) h_change
  have hChangeNew := MainRateComponents.first_change_shrink_ct μ₁ μ₂ μW M model
    C.p0 C.q0 normG normK r c ct Phat valueγ valueα L₁ hcc hChangeAnchor
  have hTargetNew := Eq.mpr (targetTwiceDifferentiable_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK χ) h_targetC2
  have hHessianAnchor := Eq.mpr (targetHessianBounds_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK χ ct Lχ₂ Lχ₃) h_hessian
  have hHessianNew := MainRateComponents.target_hessian_shrink_ct μ₁ μ₂ μW M model
    C.p0 C.q0 normG normK r c ct χ Lχ₂ Lχ₃ hcc hHessianAnchor
  have hDominatedNew := Eq.mpr (sliceDifferentiationUnderIntegral_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK Φ) h_dominated
  have hDirectionsNew := commonMain_directions μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
  have hInvariantNew := AERawInvariance.commonMain_raw_invariance μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
    γClass αClass Γγ Γα valueγ valueα h_owner h_invariant
  have hRectangleNew := commonMain_rectangles μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
  have hMixedNew := commonMain_mixed_curvature μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle χ h_mixed
  have hGap := Papers.GeneralFunctional.Case1WeakLawPorts.anchor_case1_gap_four_only_of_axis_affine_forχ
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (χ := χ) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (d₀ := C.e 0) (d₁ := C.e 1) (e₀ := C.e 2) (e₁ := C.e 3)
    (r := r) (ct := c) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (b₀ := b₀) (b₁ := b₁) (cmin := cmin) (ξ := ξ) (p0 := C.p0) (q0 := C.q0)
    C.anchor_admissible h_normG h_normK h_normModG h_normModK hDensityNew hNeighborhoodNew
    hC2New hBoundsNew hTaylorNew hChangeNew hTargetNew hHessianNew h_nontrivial h_convex
    h_slice h_representation hDominatedNew hDirectionsNew hInvariantNew
    hRectangleNew hMixedNew h_owner h_quantile h_floorConstant
    aSmall haSmall hcapSmall εγ εα hvanish horder m hm B hB hpartition hbalanceNew
    (fun N signs => by
      obtain ⟨A,D,hAffine⟩ := AERawInvariance.source_gamma_axis_affine_for_partitions
        (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
        (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK)
        (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα)
        (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
        (d₀ := C.e 0) (d₁ := C.e 1) (e₀ := C.e 2) (e₁ := C.e 3)
        (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain)
        (ct := c) (b₀ := b₀) (b₁ := b₁) (χ := χ) (p0 := C.p0) (q0 := C.q0) (κ := κ)
        (hAnchor := C.anchor_admissible) (hDensity := hDensityNew)
        (hG := h_normG) (hK := h_normK) (hModG := h_normModG) (hModK := h_normModK)
        (hDirections := hDirectionsNew) (hRectangle := hRectangleNew) (hInvariant := hInvariantNew)
        (hMixed := hMixedNew) (hOwner := h_owner) (hWeak := hWeak) (hMom := hMom) (hValues := hValues)
        (m := m N) (hm := hm N) (B := B N) (hB := hB N) (hPart := hpartition N) signs
      refine ⟨A,D,?_⟩
      intro t ht
      exact hAffine t (ht.trans (by linarith [haSmallCt,hc])))
  obtain ⟨NGap,hGap⟩ := hGap
  have hCapEqual := case1Scales_eventually_cap_eq εγ εα L₁ L₂ Lχ₂ Iold aSmall a₀
    haSmall ha₀ hvanish.2
  obtain ⟨NCap,hCapEqual⟩ := Filter.eventually_atTop.mp hCapEqual
  refine ⟨max NGap NCap,?_⟩
  intro N hN signs
  have hGN := hGap N ((le_max_left _ _).trans hN) signs
  have hAB := hCapEqual N ((le_max_right _ _).trans hN)
  dsimp only at hGN ⊢
  dsimp only [Inew,Iold,ddNew,ddOld] at hIeq hAB
  rw [hIeq,hAB] at hGN
  let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
  let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ Iold a₀
  have hLaws := rawAlternativeLaws_congr_ae μ₁ μ₂ μW Phat Qhat ddOld.1 ddOld.2 ddNew.1 ddNew.2
    hOriented.1 hOriented.2.1 hOriented.2.2.1 hOriented.2.2.2 ψ ab.1 ab.2
  change χ (rawAlternativeLaws μ₁ μ₂ μW Phat Qhat ddNew.1 ddNew.2 ψ ab.1 ab.2).1
      (rawAlternativeLaws μ₁ μ₂ μW Phat Qhat ddNew.1 ddNew.2 ψ ab.1 ab.2).2 -
      χ Phat Qhat ≥ Iold*ab.1*ab.2/4 at hGN
  rw [hLaws] at hGN
  exact hGN
end Port_SourceLawCase1GapFourOnly_forχ_weak

section Port_SourceLawCase1HellingerFourOnly_forχ_weak
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
open Papers.GeneralFunctional Papers.GeneralFunctional.RawCommonVersionsProposal
open Case1FeasibilityComponents Case1HellingerComponents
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
local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)

/-- Assume [anchor admissibility](hyp:_h_anchor), [both direction gauges and their axioms and bounded-modulation inequalities](hyp:h_normG,h_normK,h_normModG,h_normModK), [bounded anchor densities](hyp:h_density), [positive regularity constants](hyp:h_neighborhood), [the nuisance differentiability and Taylor conditions](hyp:_h_nuisanceC2,_h_nuisanceBounds,_h_remainder,_h_change), [target differentiability and Hessian bounds](hyp:_h_targetC2,_h_hessian), [nontrivial slicing and convex integrable nuisance slices](hyp:_h_nontrivial,_h_convex,_h_slice), [the target slice representation and valid integral differentiation](hyp:_h_representation,_h_dominated), [the four finite source directions and actual-law rectangles](hyp:h_directions,h_rectangle), [the statistical invariance, mixed curvature and raw-class owner conditions](hyp:_h_invariant,_h_mixed,_h_owner), and [the source quantile and positive floor](hyp:h_quantile,_h_floorConstant). For [a positive amplitude cap within the original bounds](hyp:ha₀,hcap), [vanishing ordered radii](hyp:εγ,εα,_hvanish,_horder), [positive paired partitions](hyp:hm,hB), [the density-only four-direction balances](hyp:hpartition), [the curvature-dependent cap](hyp:hbalance), and [the prescribed testing partition size at every positive sample count](hyp:hsize), [the original uniform-sign mixture has squared Hellinger distance at most one quarter of the squared quantile margin for every positive sample count](goal). -/
lemma SourceLawCase1HellingerFourOnly_forχ_weak
    (_h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p Phat) (q Qhat) b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (_h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat)
      normG normK r valueγ valueα)
    (_h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r valueγ valueα L₁ L₂)
    (_h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p Phat) (q Qhat)
      normG normK r ct valueγ valueα L₂)
    (_h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG
      normK r ct valueγ valueα L₁)
    (_h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG
      normK χ r)
    (_h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (_h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (_h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (_h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (_h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (_h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (_h_invariant : LawInvariantComponents.LawInvariantDirections μ₁ μ₂ μW Phat Qhat γClass αClass d₀ e₀ ct)
    (h_rectangle : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct)
    (_h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (_h_owner : AENuisanceVersions.RawOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (_h_floorConstant : 0 < cmin)
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (_hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)))
    (_horder : Assumptions.Case1RadiusOrder εγ εα)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      Assumptions.Case1DensityPartition μ₁ μ₂ μW (p Phat) (q Qhat) dd.1 dd.2 (B N))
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
  classical
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hLχ₂ : 0 < Lχ₂ := h_neighborhood.2.2.2.2.1
  have hLχ₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  have hcaps : a₀ ≤ 1 ∧ a₀ ≤ r/4 ∧ a₀ ≤ b₀/4 ∧ a₀ ≤ ct/4 := by simpa only [le_min_iff] using hcap
  have hfd₀ := (h_directions.2 d₀ (by simp)).1
  have hfd₁ := (h_directions.2 d₁ (by simp)).1
  have hdd := oriented_finite_and_norm μ₁ μ₂ μW normG normK h_normG h_normK Phat Qhat χ d₀ d₁ hfd₀ hfd₁
  have hdn₀ := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.1 hdd.1 hdd.2.2.1
  have hdn₁ := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.2 hdd.2.1 hdd.2.2.2
  have hI : 0 < I := by
    have hden : 0 < 16*(Lχ₃+1) := by positivity
    have hh := (lt_div_iff₀ hden).mp (lt_of_lt_of_le ha₀ hbalance)
    simpa only [zero_mul] using hh
  dsimp only
  intro N hN
  let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
  let a := ab.1
  let b := ab.2
  let d : (Z₁ × Z₂) × W → ℝ := fun x => a*dd.1.1 x+b*dd.2.1 x
  let e : Z₁ × Z₂ → ℝ := fun x => a*dd.1.2 x+b*dd.2.2 x
  let alternatives := fun signs => rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2
    (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b
  have hSc := scale_bounds (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀ hL₁ hL₂ hLχ₂ hI ha₀
  have ha : 0 ≤ a := hSc.1
  have hb : 0 ≤ b := hSc.2.1
  have haa : a ≤ a₀ := hSc.2.2.2.1
  have hbb : b ≤ a₀ := hSc.2.2.1.trans haa
  have hd : Integrable d ((μ₁.prod μ₂).prod μW) := (hdd.1.2.1.const_mul a).add (hdd.2.1.2.1.const_mul b)
  have he : Integrable e (μ₁.prod μ₂) := (hdd.1.2.2.2.1.const_mul a).add (hdd.2.1.2.2.2.1.const_mul b)
  have hdN : eLpNorm d ⊤ ((μ₁.prod μ₂).prod μW) ≤ ENNReal.ofReal (b₀/2) := by
    have ht := two_parameter_distance ((μ₁.prod μ₂).prod μW) (fun _ => 0) dd.1.1 dd.2.1 hdd.1.1 hdd.2.1.1 hdn₀.1 hdn₁.1 a b
    have heq : (fun x => Definitions.twoParameterDensity (fun _ => 0) dd.1.1 dd.2.1 a b x - 0) = d := by funext x; simp [Definitions.twoParameterDensity,d]
    change eLpNorm _ ⊤ _ ≤ _ at ht
    rw [heq] at ht
    apply ht.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.2.1]
  have heN : eLpNorm e ⊤ (μ₁.prod μ₂) ≤ ENNReal.ofReal (b₀/2) := by
    have ht := two_parameter_distance (μ₁.prod μ₂) (fun _ => 0) dd.1.2 dd.2.2 hdd.1.2.2.1 hdd.2.1.2.2.1 hdn₀.2 hdn₁.2 a b
    have heq : (fun x => Definitions.twoParameterDensity (fun _ => 0) dd.1.2 dd.2.2 a b x - 0) = e := by funext x; simp [Definitions.twoParameterDensity,e]
    change eLpNorm _ ⊤ _ ≤ _ at ht
    rw [heq] at ht
    apply ht.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.2.1]
  have hpart : Assumptions.Case1DensityPartition μ₁ μ₂ μW (p Phat) (q Qhat) dd.1 dd.2 (B N) := hpartition N
  have hpB := (hpart.1 (p Phat) (by simp)).2
  have hqB := (hpart.2 (q Qhat) (by simp)).2
  have hdB (i : Fin (m N)) : (∫ x in {x | x.1.1 ∈ B N (i,true)}, d x ∂(μ₁.prod μ₂).prod μW) =
      ∫ x in {x | x.1.1 ∈ B N (i,false)}, d x ∂(μ₁.prod μ₂).prod μW := by
    apply balanced_linear_combination _ _ _ dd.1.1 dd.2.1 hdd.1.2.1 hdd.2.1.2.1
    · exact ((hpart.1 dd.1.1 (by simp)).2 (i,true)).trans ((hpart.1 dd.1.1 (by simp)).2 (i,false)).symm
    · exact ((hpart.1 dd.2.1 (by simp)).2 (i,true)).trans ((hpart.1 dd.2.1 (by simp)).2 (i,false)).symm
  have heB (i : Fin (m N)) : (∫ x in {x | x.1 ∈ B N (i,true)}, e x ∂μ₁.prod μ₂) =
      ∫ x in {x | x.1 ∈ B N (i,false)}, e x ∂μ₁.prod μ₂ := by
    apply balanced_linear_combination _ _ _ dd.1.2 dd.2.2 hdd.1.2.2.2.1 hdd.2.1.2.2.2.1
    · exact ((hpart.2 dd.1.2 (by simp)).2 (i,true)).trans ((hpart.2 dd.1.2 (by simp)).2 (i,false)).symm
    · exact ((hpart.2 dd.2.2 (by simp)).2 (i,true)).trans ((hpart.2 dd.2.2 (by simp)).2 (i,false)).symm
  have hReps (signs : Fin (m N) → Bool) :
      RepresentsDensity ((μ₁.prod μ₂).prod μW) (alternatives signs).1
        (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2
          (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).1 ∧
      RepresentsDensity (μ₁.prod μ₂) (alternatives signs).2
        (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2
          (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).2 := by
    let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
    have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable (hm N) (B N) (hB N) signs
    have hbψ (x : Z₁) : |ψ x| ≤ 1 := by
      have h := PairedBumpComponents.bump_square_one (hm N) (B N) (hB N) signs x
      change ψ x^2=1 at h
      nlinarith [sq_abs (ψ x),abs_nonneg (ψ x)]
    have hCenter : RawCentered μ₁ μ₂ μW (modulateRaw ψ dd.1) ∧
        RawCentered μ₁ μ₂ μW (modulateRaw ψ dd.2) := by
      constructor
      · exact partition_direction_centered μ₁ μ₂ μW dd.1 (hm N) (B N) (hB N) signs
          hdd.1.2.1 hdd.1.2.2.2.1
          (hpart.1 dd.1.1 (by simp)).2 (hpart.2 dd.1.2 (by simp)).2
      · exact partition_direction_centered μ₁ μ₂ μW dd.2 (hm N) (B N) (hB N) signs
          hdd.2.1.2.1 hdd.2.1.2.2.2.1
          (hpart.1 dd.2.1 (by simp)).2 (hpart.2 dd.2.2 (by simp)).2
    have hRect := natural_case1_oriented_law_rectangle μ₁ μ₂ μW model Phat Qhat normG normK χ
      d₀ d₁ ψ ct (h_rectangle ψ hmψ hbψ).1 hCenter hI
    have hs : |a| ≤ ct := by rw [abs_of_nonneg ha]; linarith [hcaps.2.2.2]
    have ht : |b| ≤ ct := by rw [abs_of_nonneg hb]; linarith [hcaps.2.2.2]
    obtain ⟨R,S,hR,hS,hMem⟩ := hRect a b hs ht
    have hLawP := signedTwoParameterLaw_realizes Phat
      (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ dd.1).1)
      (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ dd.2).1) ct
      (fun u v hu hv => by obtain ⟨R,S,hR,_hS,_hMem⟩ := hRect u v hu hv; exact ⟨R,hR⟩) a b hs ht
    have hLawQ := signedTwoParameterLaw_realizes Qhat
      ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ dd.1).2)
      ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ dd.2).2) ct
      (fun u v hu hv => by obtain ⟨R,S,_hR,hS,_hMem⟩ := hRect u v hu hv; exact ⟨S,hS⟩) a b hs ht
    have hEqP : (alternatives signs).1 = R := probability_eq_of_signed _ _ (hLawP.trans hR.symm)
    have hEqQ : (alternatives signs).2 = S := probability_eq_of_signed _ _ (hLawQ.trans hS.symm)
    have hSelected := feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling
      (alternatives signs).1 (alternatives signs).2 (by simpa only [hEqP,hEqQ] using hMem)
    have hu₀ := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK
      dd.1 hdd.1 hdd.2.2.1 ψ hmψ hbψ
    have hu₁ := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK
      dd.2 hdd.2.1 hdd.2.2.2 ψ hmψ hbψ
    exact ⟨natural_case1_two_parameter_density_represents _ Phat (alternatives signs).1
      (p Phat) (p (alternatives signs).1) _ _ h_density.1 hSelected.2.1
      hu₀.1.1 hu₁.1.1 hu₀.1.2.1 hu₁.1.2.1 a b hLawP,
      natural_case1_two_parameter_density_represents _ Qhat (alternatives signs).2
      (q Qhat) (q (alternatives signs).2) _ _ h_density.2.1 hSelected.2.2.1
      hu₀.1.2.2.1 hu₁.1.2.2.1 hu₀.1.2.2.2.1 hu₁.1.2.2.2.1 a b hLawQ⟩
  have hPRep (signs : Fin (m N) → Bool) : RepresentsDensity ((μ₁.prod μ₂).prod μW) (alternatives signs).1
      (fun x => (p Phat) x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1.1*d x) := by
    have heq : (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2
      (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).1 =
      (fun x => (p Phat) x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1.1*d x) := by
      funext x
      simp only [Definitions.Case1Alternatives,Definitions.twoParameterDensity,modulateRaw,d]
      ring
    exact heq ▸ (hReps signs).1
  have hQRep (signs : Fin (m N) → Bool) : RepresentsDensity (μ₁.prod μ₂) (alternatives signs).2
      (fun x => (q Qhat) x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1*e x) := by
    have heq : (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2
      (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).2 =
      (fun x => (q Qhat) x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1*e x) := by
      funext x
      simp only [Definitions.Case1Alternatives,Definitions.twoParameterDensity,modulateRaw,e]
      ring
    exact heq ▸ (hReps signs).2
  have hsz := testing_size_bounds N hN ξ h_quantile
  rw [← hsize N hN] at hsz
  have hbound := Case1HellingerComponents.heterogeneous_paired_bound ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    Phat Qhat (fun signs => (alternatives signs).1) (fun signs => (alternatives signs).2)
    (p Phat) d (q Qhat) e (fun x => x.1.1) Prod.fst (B N) (hB N) N (hm N) hsz.2.1 hsz.1
    h_density.1 h_density.2.1 (measurable_fst.comp measurable_fst) measurable_fst hd he hpB hqB hdB heB hPRep hQRep
    b₀ h_density.2.2.1 (h_density.2.2.2.2.1.mono fun _ hx => hx.1) (h_density.2.2.2.2.2.mono fun _ hx => hx.1) hdN heN
  have hδ : 0 ≤ (2*ξ-1)^2/4 := by positivity
  have hfinal := hbound.trans (ENNReal.ofReal_le_ofReal hsz.2.2.2)
  apply (ENNReal.ofReal_le_ofReal_iff hδ).mp
  exact hfinal
end Port_SourceLawCase1HellingerFourOnly_forχ_weak

end Papers.GeneralFunctional.Case1WeakLawPorts
