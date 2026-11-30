module
public import Papers.GeneralFunctional.Helpers.SourcePopulationDifferential
public import Papers.GeneralFunctional.Helpers.AdmissibleDensityChoices
public import Papers.GeneralFunctional.Helpers.PopulationInvariance

/-! Full-law target formulas with regression-version agreement and the existing population Riesz data. -/

public section
namespace Papers.GeneralFunctional.SourcePopulationLawDifferential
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
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (r : ℝ)
open Papers.GeneralFunctional.SourcePopulationDifferential
local notation "pChosen" => AdmissibleDensityChoices.training μ₁ μ₂ μW M
local notation "qChosen" => AdmissibleDensityChoices.target μ₁ μ₂
local notation "model" => FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling
local notation "γ" => (fun A => Definitions.selectedGamma valueγ (pChosen A))
local notation "α" => (fun A B => Definitions.selectedAlpha valueα (pChosen A) (qChosen B))

/-- Assume [the anchor belongs to the feasible-law model](hyp:hAnchor), [the gauges satisfy the direction-norm axioms](hyp:hG,hK), [the canonical anchor densities are bounded](hyp:hDensity), [the nuisances are twice L2 differentiable](hyp:hC2), [weak kernel and Riesz representation holds](hyp:hWeak), [the domain moments are integrable](hyp:hMom), [the target equals its continuous extension on available classes](hyp:hValues), [the regression versions agree in the reference L2 space](hyp:hGammaVersions), [the regularity radius is positive](hyp:hr), [the slice class is convex](hyp:hConvex), and [the invariance time cap is positive](hyp:hct). Then [finite feasible directions have the first and diagonal target formulas under their support conditions, feasible pairs have the mixed formula under their pair support condition, and regression-class invariance throughout the time interval implies zero diagonal target curvature](goal). -/
theorem SourceCompute2ndOrderDifferentialExtendedLawGammaVersions
    (hAnchor : (P,Q) ∈ model)
    (hG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (hDensity : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) P Q (pChosen P) (qChosen Q))
    (hC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (pChosen P) (qChosen Q)
      normG normK r valueγ valueα)
    (hWeak : WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ H)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ H, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ H hWeak hMom χ)
    (hGammaVersions : ∀ A B f g,
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model A B f g →
        Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (Γ A)
          (Definitions.selectedGamma valueγ f))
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
  have hResult := Papers.GeneralFunctional.SourcePopulationDifferential.SourceCompute2ndOrderDifferentialExtendedGammaVersions
    (p := pChosen) (q := qChosen)
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling)
    (P := P) (Q := Q) (normG := normG) (normK := normK) (κ := κ)
    (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (H := H)
    (Γ := Γ) (valueγ := valueγ)
    (valueα := valueα) (χ := χ) (r := r)
    (hAnchor := hSelected)
    (hG := (by simpa only [hModel] using hG))
    (hK := (by simpa only [hModel] using hK))
    (hDensity := (by simpa only [hModel] using hDensity))
    (hC2 := (by simpa only [hModel] using hC2))
    (hWeak := (by simpa only [hModel] using hWeak))
    (hMom := (by simpa only [hModel] using hMom))
    (hValues := (by simpa only [hModel] using hValues))
    (hGammaVersions := (by simpa only [hModel] using hGammaVersions))
    (hr := (by simpa only [hModel] using hr))
    (hConvex := (by simpa only [hModel] using hConvex))
    (ct := (by simpa only [hModel] using ct))
    (hct := (by simpa only [hModel] using hct))
  simpa only [hModel] using hResult

/-- Assume [the anchor belongs to the feasible-law model](hyp:hAnchor),
[the gauges satisfy the direction-norm axioms](hyp:hG,hK), [the canonical anchor densities are bounded](hyp:hDensity),
[the nuisances have two L2 derivatives represented by operators](hyp:hC2),
[weak kernel and Riesz representation holds](hyp:hWeak), [the domain moments are integrable](hyp:hMom),
[the target agrees with its extension on available classes](hyp:hValues), and
[the nuisance classes have compatible common density presentations](hyp:hOwner).
With [a positive regularity radius](hyp:hr), [a convex slice class](hyp:hConvex),
[a positive time cap](hyp:hct), and [anchor-space invariance along the two distinguished directions](hyp:_hInv),
[the first, mixed and diagonal target formulas hold on finite feasible directions under their support conditions; any such direction admitting constant anchor-L2 versions of the regression classes throughout the interval has zero diagonal target curvature](goal). -/
theorem SourceCompute2ndOrderDifferentialAnchorLawGammaVersions
    (αPop : (A : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 A) -- @realizes \alpha(population L2 carrier)
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (hAnchor : (P,Q) ∈ model)
    (hG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (hDensity : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) P Q (pChosen P) (qChosen Q))
    (hC2 : Assumptions.NuisanceTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen P) (qChosen Q)
      normG normK r valueγ valueα)
    (hWeak : WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ H)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ H, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ H hWeak hMom χ)
    (hOwner : PopulationNuisanceVersions.CompatibleOwner μ₁ μ₂ μW M model
      Γ αPop Γγ Γα valueγ valueα pChosen qChosen P Q)
    (hr : 0 < r) (hConvex : Convex ℝ M) (ct : ℝ) (hct : 0 < ct)
    (d₀ e₀ : RawDirection (Z₁ × Z₂) W)
    (_hInv : PopulationModelRestriction.SourceAnchorInvariantDirections μ₁ μ₂ μW M model
      P Q (pChosen P) (qChosen Q) Γ αPop valueγ valueα d₀ e₀ ct) :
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
      (∃ v : ℝ → Lp ℝ 2 (trainingMarginal P : Measure (Z₁ × Z₂)),
        ∀ t : ℝ, |t| ≤ ct →
          (∃ A : ProbabilityMeasure ((Z₁ × Z₂) × W),
            (A : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure +
              t • (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)) ∧
          v t = v 0 ∧ (v t : Z₁ × Z₂ → ℝ) =ᵐ[μ₁.prod μ₂]
            (Γ (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t) : Z₁ × Z₂ → ℝ)) →
      targetSecondRaw μ₁ μ₂ μW P Q χ d d = 0) := by
  have hGammaVersions : ∀ A B f g,
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model A B f g →
        Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (Γ A)
          (Definitions.selectedGamma valueγ f) := by
    intro A B f g hAd
    exact (hOwner.1 A B f g hAd).1
  obtain ⟨hFirst,hMixed,hDiagonal,hZero⟩ := SourceCompute2ndOrderDifferentialExtendedLawGammaVersions
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling) (P := P) (Q := Q) (normG := normG) (normK := normK) (κ := κ) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (H := H) (Γ := Γ) (valueγ := valueγ) (valueα := valueα) (χ := χ) (r := r)
    hAnchor hG hK hDensity hC2.1 hWeak hMom hValues hGammaVersions hr hConvex ct hct
  refine ⟨hFirst,hMixed,hDiagonal,?_⟩
  intro d hd hAnchor
  apply hZero d hd
  obtain ⟨v,hv⟩ := hAnchor
  intro t ht
  apply Lp.ext
  have hAt := hv t ht
  have hAtZero := hv 0 (by simpa only [abs_zero] using hct.le)
  have hBase : (v 0 : Z₁ × Z₂ → ℝ) =ᵐ[μ₁.prod μ₂] (Γ P : Z₁ × Z₂ → ℝ) := by
    simpa only [Case1GapComponents.signedPathLaw_time_zero] using hAtZero.2.2
  exact hAt.2.2.symm.trans (by simpa only [hAt.2.1] using hBase)

namespace Physical
/-- Suppose [the pointwise regression and auxiliary versions represent the population nuisance classes](hyp:h_versions),
[the anchor belongs to the feasible-law model](hyp:hAnchor), [the gauges satisfy the direction-norm axioms](hyp:hG,hK),
[the canonical anchor densities are bounded](hyp:hDensity), [the nuisance maps have two L2 derivatives represented by operators](hyp:hC2),
[the physical versions satisfy weak kernel and Riesz representation](hyp:hWeak), [the domain moments are integrable](hyp:hMom),
[the target equals its extension on available classes](hyp:hValues), and [the population nuisance classes have compatible presentations](hyp:hOwner).
With [a positive regularity radius](hyp:hr), [a convex slice class](hyp:hConvex), [a positive time cap](hyp:hct),
and [physical anchor-space invariance along the two distinguished directions](hyp:_hInv),
[the first, mixed and diagonal target formulas hold on finite feasible directions under their support conditions, and any such direction whose physical regression curve is constant in anchor L2 throughout the interval has zero diagonal target curvature](goal). -/
-- @node: prop:compute-2nd-order-differential
theorem SourceCompute2ndOrderDifferentialAnchorLawGammaVersions
    (αPop : (A : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 A) -- @realizes \alpha(population L2 carrier)
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (γRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
    (αRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (h_versions : PhysicalSource.NuisanceVersions (μ₁.prod μ₂) model Γ αPop γRaw αRaw)
    (hAnchor : (P,Q) ∈ model)
    (hG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (hDensity : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) P Q (pChosen P) (qChosen Q))
    (hC2 : Assumptions.NuisanceTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen P) (qChosen Q)
      normG normK r valueγ valueα)
    (hWeak : WeakFixedKernelRieszObjects model κ γRaw αRaw νm νρ m₁ ρ H)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ H, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γRaw αRaw νm νρ m₁ ρ H hWeak hMom χ)
    (hOwner : PopulationNuisanceVersions.CompatibleOwner μ₁ μ₂ μW M model
      Γ αPop Γγ Γα valueγ valueα pChosen qChosen P Q)
    (hr : 0 < r) (hConvex : Convex ℝ M) (ct : ℝ) (hct : 0 < ct)
    (d₀ e₀ : RawDirection (Z₁ × Z₂) W)
    (_hInv : PhysicalSource.SourceAnchorInvariantDirections μ₁ μ₂ μW P Q γRaw αRaw d₀ e₀ ct) :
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
      DirectAnchorInvariance.CurveInvariant (trainingMarginal P : Measure (Z₁ × Z₂))
        (γRaw P) (fun t => γRaw (signedPathLaw P
          (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)) ct →
      targetSecondRaw μ₁ μ₂ μW P Q χ d d = 0) := by
  have hSelected (A B) (hAB : (A,B) ∈ model) :
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model A B (pChosen A) (qChosen B) := by
    have hAd := Case1FeasibilityComponents.feasibleModel_selected_admissible
      μ₁ μ₂ μW M pChosen qChosen coupling A B
      (by rwa [AdmissibleDensityChoices.selected_model_eq_law_model])
    simpa only [AdmissibleDensityChoices.selected_model_eq_law_model] using hAd
  have hAgree (A B) (hAB : (A,B) ∈ model) :
      γRaw A =ᵐ[(trainingMarginal A : Measure _)] γ A ∧
      αRaw A B =ᵐ[(trainingMarginal A : Measure _)] α A B := by
    have hAd := hSelected A B hAB
    have hMarg := GeneralUpperBiasComponents.marginal_represents
      (μ₁.prod μ₂) μW A (pChosen A) hAd.2.1
    have hAC : (trainingMarginal A : Measure _) ≪ μ₁.prod μ₂ := by
      rw [← hMarg.2.2]
      exact withDensity_absolutelyContinuous _ _
    have hOwn := hOwner.1 A B _ _ hAd
    have hPhys := h_versions A B hAB
    exact ⟨(selectedVersions_ae_eq (Γ A) _ _ hPhys.1 hOwn.1).filter_mono hAC.ae_le,
      selectedVersions_ae_eq (αPop A B) _ _ hPhys.2 hOwn.2.1⟩
  have hWeakSelected : WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ H := by
    intro AB hAB
    obtain ⟨hCore,hMarkov,hDisint,hScore⟩ := hWeak AB hAB
    have hEq := hAgree AB.1 AB.2 hAB
    refine ⟨{ hCore with auxiliary_quotient := hEq.2.symm.trans hCore.auxiliary_quotient },
      hMarkov,hDisint,?_⟩
    filter_upwards [hScore,hEq.1] with z hz heq
    simpa only [← heq] using hz
  have hValuesSelected :
      EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ H
        hWeakSelected hMom χ := by
    intro A B hAB hg
    have heq := (hAgree A B hAB).1
    have hgRaw := (memLp_congr_ae heq).mpr hg
    have hClass := hgRaw.toLp_congr hg heq
    have hv := hValues A B hAB hgRaw
    simpa only [hClass] using hv
  have hGammaVersions : ∀ A B f g,
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model A B f g →
        Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (Γ A)
          (Definitions.selectedGamma valueγ f) := by
    intro A B f g hAd
    exact (hOwner.1 A B f g hAd).1
  have hResult (cap : ℝ) (hcap : 0 < cap) :=
    SourceCompute2ndOrderDifferentialExtendedLawGammaVersions
      (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling)
      (P := P) (Q := Q) (normG := normG) (normK := normK) (κ := κ)
      (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (H := H) (Γ := Γ)
      (valueγ := valueγ) (valueα := valueα) (χ := χ) (r := r)
      hAnchor hG hK hDensity hC2.1 hWeakSelected hMom hValuesSelected
      hGammaVersions hr hConvex cap hcap
  obtain ⟨hFirst,hMixed,hDiagonal,_⟩ := hResult ct hct
  refine ⟨hFirst,hMixed,hDiagonal,?_⟩
  intro d hd hInv
  obtain ⟨a,ha,hPath⟩ := hd.2
  have hcap : 0 < min a ct := lt_min ha hct
  apply (hResult (min a ct) hcap).2.2.2 d hd
  intro t ht
  obtain ⟨A,B,hA,hB,hAB⟩ := hPath t (ht.trans (min_le_left _ _))
  have hAt : signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t = A := by
    exact Case1FeasibilityComponents.probability_eq_of_signed _ _
      ((signedPathLaw_realizes P _ t ⟨A,hA⟩).trans hA.symm)
  obtain ⟨b₀,b₁,hBounds⟩ := hDensity
  have hRef := BumpReferenceComponents.positive_joint_marginal_reference_ac
    (μ₁.prod μ₂) μW P (pChosen P) hBounds.1
    (hBounds.2.2.2.2.1.mono fun _ hz => lt_of_lt_of_le hBounds.2.2.1 hz.1)
  have hAtInv := hInv.2 t (ht.trans (min_le_right _ _))
  apply DirectAnchorInvariance.reference_eq_of_anchor_eq
    (μ₁.prod μ₂) (trainingMarginal P : Measure _) _ _
    (γRaw (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t))
    (γRaw P) hRef
  · simpa only [hAt] using (h_versions A B hAB).1
  · exact (h_versions P Q hAnchor).1
  · exact hAtInv.1
  · exact hInv.1
  · exact hAtInv.2
end Physical

end Papers.GeneralFunctional.SourcePopulationLawDifferential
