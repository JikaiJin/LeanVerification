module

public import Papers.GeneralFunctional.Helpers.AENuisanceVersions
public import Papers.GeneralFunctional.AlignmentV2NaturalOverviewComponents

/-! Source affine lower-bound proofs with almost-everywhere nuisance versions.
The original target identities, balances, radii and rate arguments are retained. -/

@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.AEAffineAxis
open RieszExtensionTargetBackend

section Port0

open Filter ProbabilityTheory
open scoped NNReal Topology
open RieszExtensionCalculusRepair RawCommonVersionsProposal
open Case1FeasibilityComponents Case1GapComponents Case1RiskComponents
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
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)

variable (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Kernel (Z₁ × Z₂) W)

set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- From [the admitted anchor and density bounds](hyp:hAnchor,hDensity),
[direction norm and modulation laws](hyp:hG,hK,hModG,hModK),
[finite source directions and actual centered rectangles](hyp:hDirections,hRectangle),
[the invariant nuisance versions and nonzero mixed curvatures](hyp:hInvariant,hMixed),
[the selected-version owner](hyp:hOwner),
[weak Riesz data, on-domain moments and the same target VALUE definition](hyp:hWeak,hMom,hValues),
[the affine score and actual finite zero kernel moments](hyp:hAffine,hKernelMoment),
[integrability of weighted score intercepts at supplied actual population classes](hyp:hWeighted), and
[the balanced positive paired partition](hyp:m,hm,B,hB,hPart),
[derive full-cap target affinity along every actual auxiliary-invariant signed axis](goal).
Only the weighted intercept is globally integrable; no true/comparison-score L1,
raw moment-domain membership, target affinity or rate is assumed. -/
lemma source_alpha_axis_affine_for_partitions
    (hAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat p0 q0)
    (hDensity : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
      Phat Qhat p0 q0 b₀ b₁)
    (hG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (hModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) →
      ∀ g : (Z₁ × Z₂) × W → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) →
        normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1 * g o)) ≤
          ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (hModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) →
      ∀ k : Z₁ × Z₂ → ℝ, Integrable k (μ₁.prod μ₂) →
        normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
          ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (hDirections : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q
      normG normK d₀ d₁ e₀ e₁ ct)
    (hRectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat p0 q0
      d₀ d₁ e₀ e₁ ct)
    (hInvariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) p0 q0
      valueγ valueα d₀ e₀ ct)
    (hMixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (hOwner : AENuisanceVersions.RawOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα)
    (hWeak : WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ domain, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ domain hWeak hMom χ)
    (hAffine : Assumptions.MixedBiasAffineScore ρ)
    (hKernelMoment : ∀ PQ ∈ model,
      ConditionalFamilySourceDraft.KernelScoreMoment PQ.1 (κ PQ.1) ρ (γ PQ.1))
    (hWeighted : ∀ PQ ∈ model,
      MemLp (γ PQ.1) 2 (trainingMarginal PQ.1 : Measure _) →
      Integrable (fun o => ρ o 0 * α PQ.1 PQ.2 o.1) (PQ.1 : Measure _))
    (m : ℕ) (hm : 0 < m) (B : Fin m × Bool → Set Z₁)
    (hB : Definitions.IsPairedPartition B)
    (hPart : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW p0 q0 Φ dd.1 dd.2 B) :
    ∀ signs : Fin m → Bool,
      let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      let ψ := Definitions.GeneralPairedBump m hm B hB signs
      let u := modulateRaw ψ dd.1
      ∃ A B : ℝ, ∀ t : ℝ, |t| ≤ ct →
        χ (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) t)
          (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) t) = A * t + B := by
  intro signs
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
  let ψ := Definitions.GeneralPairedBump m hm B hB signs
  let u₀ := modulateRaw ψ dd.1
  let u₁ := modulateRaw ψ dd.2
  have hct : 0 < ct := hDirections.1
  have hI : 0 < targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2 :=
    oriented_mixed_positive μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁ hMixed.2
  have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable hm B hB signs
  have hbψ (z : Z₁) : |ψ z| ≤ 1 := by
    have hh := PairedBumpComponents.bump_square_one hm B hB signs z
    change ψ z ^ 2 = 1 at hh
    nlinarith [sq_abs (ψ z),abs_nonneg (ψ z)]
  have hfd₀ := (hDirections.2 e₀ (by simp)).1
  have hfd₁ := (hDirections.2 e₁ (by simp)).1
  have hdd := oriented_finite_and_norm μ₁ μ₂ μW normG normK hG hK Phat Qhat χ e₀ e₁ hfd₀ hfd₁
  have hu₀ := modulated_unit_direction μ₁ μ₂ μW normG normK hG hK hModG hModK
    dd.1 hdd.1 hdd.2.2.1 ψ hmψ hbψ
  have hu₁ := modulated_unit_direction μ₁ μ₂ μW normG normK hG hK hModG hModK
    dd.2 hdd.2.1 hdd.2.2.2 ψ hmψ hbψ
  have hCenters := case1_partition_centered μ₁ μ₂ μW p0 q0 Φ dd.1 dd.2 hm B hB hPart signs
  have hRect : PresentedRectangle μ₁ μ₂ μW M model Phat Qhat p0 q0 u₀ u₁ ct ct :=
    oriented_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK χ e₀ e₁ ψ ct
      ((hRectangle ψ hmψ hbψ).2) hCenters hI
  let R := localRieszLawRectangle_of_presented_finite μ₁ μ₂ μW M model Phat Qhat p0 q0
    hAnchor normG normK hG hK u₀ u₁ hu₀.1 hu₁.1 b₀ hDensity.2.2.1
      (hDensity.2.2.2.2.1.mono fun _ hx => hx.1) ct ct hct hct hRect
  obtain ⟨c₀,hc₀,hBound₀⟩ := TargetDifferentialComponents.anchor_marginal_reference_domination
    (μ₁.prod μ₂) μW Phat Qhat p0 q0 hAnchor.2.1 hAnchor.2.2.1 b₀ b₁ hDensity.2.2.1
    (hDensity.2.2.2.2.1.mono fun _ hx => hx.1)
    (hDensity.2.2.2.2.1.mono fun _ hx => hx.2)
  have hVersions (s t : ℝ) (hs : |s| ≤ R.a) (ht : |t| ≤ R.b) :
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (γClass (R.Ppath s t)) (γ (R.Ppath s t)) := by
    have hSelected := feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling
      (R.Ppath s t) (R.Qpath s t) (R.in_model s t hs ht)
    exact (hOwner _ _ _ _ hSelected).1
  have hTarget := local_identification_of_available_extension_values (μ₁.prod μ₂) model κ γ γClass
    α νm νρ m₁ ρ domain hWeak hMom χ hValues Phat Qhat R c₀ hc₀ hBound₀ hVersions
  have hAd (t : ℝ) (ht : |t| ≤ ct) :
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model (R.Ppath t 0) (R.Qpath t 0)
        (Definitions.affineDensity p0 u₀.1 t) (Definitions.affineDensity q0 u₀.2 t) := by
    have h := rectangle_actual_admissible μ₁ μ₂ μW M model Phat Qhat p0 q0 u₀ u₁
      ct ct t 0 hRect ht (by simpa only [R,localRieszLawRectangle_of_presented_finite,abs_zero] using hct.le)
    have hp : Definitions.twoParameterDensity p0 u₀.1 u₁.1 t 0 =
        Definitions.affineDensity p0 u₀.1 t := by
      funext o
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    have hq : Definitions.twoParameterDensity q0 u₀.2 u₁.2 t 0 =
        Definitions.affineDensity q0 u₀.2 t := by
      funext z
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    simpa only [hp,hq,R,localRieszLawRectangle_of_presented_finite] using h
  have hAlpha (t : ℝ) (ht : |t| ≤ ct) :
      α (R.Ppath t 0) (R.Qpath t 0) =ᵐ[(trainingMarginal (R.Ppath t 0) : Measure _)]
        α Phat Qhat := by
    have hOwn := AENuisanceVersions.actual_nuisance_versions_raw (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (p := p) (q := q) (coupling := coupling) hOwner (R.Ppath t 0) (R.Qpath t 0)
      (Definitions.affineDensity p0 u₀.1 t) (Definitions.affineDensity q0 u₀.2 t) (hAd t ht)
    have hOrigin := AENuisanceVersions.actual_nuisance_versions_raw (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (p := p) (q := q) (coupling := coupling) hOwner Phat Qhat p0 q0 hAnchor
    have hRaw := AEInvariantComponents.normalized_alpha_invariant_ae μ₁ μ₂ μW normG normK
      p0 q0 valueα e₀ ψ (AEInvariantComponents.paired_bump_range_finite hm B hB signs)
      t ct hbψ ht (fun s hs => (hInvariant s hs).2)
    have hRef : α (R.Ppath t 0) (R.Qpath t 0) =ᵐ[μ₁.prod μ₂] α Phat Qhat :=
      hOwn.2.2.2.2.2.symm.trans (hRaw.trans hOrigin.2.2.2.2.2)
    have hMarginal := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW
      (R.Ppath t 0) (Definitions.affineDensity p0 u₀.1 t) (hAd t ht).2.1
    have hAC : (trainingMarginal (R.Ppath t 0) : Measure _) ≪ μ₁.prod μ₂ := by
      rw [← hMarginal.2.2]
      exact withDensity_absolutelyContinuous _ _
    exact hRef.filter_mono hAC.ae_le
  have hTargetWeighted (t : ℝ) (ht : |t| ≤ ct) :
      χ (R.Ppath t 0) (R.Qpath t 0) =
        ∫ o, ρ o 0 * α (R.Ppath t 0) (R.Qpath t 0) o.1 ∂(R.Ppath t 0 : Measure _) := by
    have hZero : |(0 : ℝ)| ≤ R.b := by simpa only [R,localRieszLawRectangle_of_presented_finite,abs_zero] using hct.le
    have hMember := R.in_model t 0 ht hZero
    have hWeakAt := hWeak _ hMember
    let core := hWeakAt.1
    obtain ⟨_hν,L,hPair,hAgree⟩ := core.representation
    have hExtension := TargetDifferentialComponents.extends_domain_of_witnesses
      (R.Ppath t 0) domain (fun f => ∫ z, m₁ z f ∂(R.Qpath t 0 : Measure _)) L hAgree
    have hIdentification := hTarget t 0 ht hZero
    obtain ⟨_hMeas,hPopulation,hClass⟩ := hIdentification.1
    have hValue := hIdentification.2 L hExtension
    rw [← hClass] at hValue
    have hCoefficient : ∀ᵐ z ∂(trainingMarginal (R.Ppath t 0) : Measure _),
        α (R.Ppath t 0) (R.Qpath t 0) z * νρ (R.Ppath t 0) z =
          -νm (R.Ppath t 0) (R.Qpath t 0) z := by
      filter_upwards [core.auxiliary_quotient,core.derivative_nonzero] with z ha hn
      rw [ha]
      field_simp
    have hDerivative : ConditionalFamilySourceDraft.SharedKernelDerivativeDomain
        (R.Ppath t 0) (κ (R.Ppath t 0)) ρ (γ (R.Ppath t 0)) (νρ (R.Ppath t 0)) :=
      by
      refine ⟨⟨hWeakAt.2.1,hWeakAt.2.2.1⟩,?_⟩
      filter_upwards [hWeakAt.2.2.2,core.derivative_nonzero] with z hz hn
      exact ⟨hz.1,hz.2,hn⟩
    exact hValue.trans (population_affine_target_eq_weighted_intercept (R.Ppath t 0)
      (κ (R.Ppath t 0)) (γ (R.Ppath t 0)) (α (R.Ppath t 0) (R.Qpath t 0))
      (νm (R.Ppath t 0) (R.Qpath t 0)) (νρ (R.Ppath t 0)) hPopulation L hPair hCoefficient
      ρ (hKernelMoment _ hMember) hDerivative hAffine (hWeighted _ hMember hPopulation))
  have hPathDensity (t : ℝ) (ht : |t| ≤ ct) : RepresentsDensity ((μ₁.prod μ₂).prod μW)
      (R.Ppath t 0) (Definitions.affineDensity p0 u₀.1 t) := (hAd t ht).2.1
  obtain ⟨b,hAff⟩ := target_affine_of_weighted_alpha_invariant ((μ₁.prod μ₂).prod μW)
    (fun t => R.Ppath t 0) p0 u₀.1 ct hct hPathDensity (fun o => ρ o 0)
    (fun t => α (R.Ppath t 0) (R.Qpath t 0)) (α Phat Qhat) hAlpha
    (fun t => χ (R.Ppath t 0) (R.Qpath t 0)) hTargetWeighted
    (fun t ht => by
      have hAt := (hTarget t 0 ht (by simpa only [R,localRieszLawRectangle_of_presented_finite,abs_zero] using hct.le)).1
      obtain ⟨_hMeas,hPopulation,_hClass⟩ := hAt
      exact hWeighted _ (R.in_model t 0 ht (by simpa only [R,localRieszLawRectangle_of_presented_finite,abs_zero] using hct.le)) hPopulation)
  refine ⟨b,χ (R.Ppath 0 0) (R.Qpath 0 0),?_⟩
  intro t ht
  have h := hAff t ht
  change χ (signedTwoParameterLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u₀.1)
      (((μ₁.prod μ₂).prod μW).withDensityᵥ u₁.1) t 0)
    (signedTwoParameterLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u₀.2)
      ((μ₁.prod μ₂).withDensityᵥ u₁.2) t 0) =
        χ (R.Ppath 0 0) (R.Qpath 0 0) + t * b at h
  simpa only [signedTwoParameterLaw,signedPathLaw_time_zero,mul_comm,add_comm] using h

end Port0

end Papers.GeneralFunctional.AEAffineAxis
