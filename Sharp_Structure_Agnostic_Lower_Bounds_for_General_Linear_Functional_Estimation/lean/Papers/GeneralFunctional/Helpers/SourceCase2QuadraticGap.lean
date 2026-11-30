module

public import Papers.GeneralFunctional.AlignmentV2NonlinearCase2Components
public import Papers.GeneralFunctional.AlignmentV2NaturalMainComponents
public import Papers.GeneralFunctional.FixedKernelLowerSourceComponents

/-!
# Quadratic target gap without a parametric direction

The analytic gap uses finite feasible directions, the common balanced presentation,
and nonzero diagonal curvature. A first-order parametric witness is unnecessary.
The saved endpoints and their proof bodies remain available.
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RawCommonVersionsProposal
open Case2GapComponents Case1FeasibilityComponents Case1GapComponents
open FixedKernelLowerRebased.PartitionGapScopeComponents.SignPresentation

-- @env: S3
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

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ




set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
-- Reuse the existing large common-presentation transport proof.
/-- Suppose [the anchor densities form an admissible presentation](hyp:h_anchor),
[the training and target gauges satisfy the direction-norm axioms](hyp:h_normG,h_normK),
and [multiplication by a bounded measurable function scales each gauge by at most its bound](hyp:h_normModG,h_normModK).
Assume [positive lower and finite upper anchor-density bounds](hyp:h_density),
[positive neighborhood radii and derivative constants](hyp:h_neighborhood),
[twice L2 differentiability of the nuisances](hyp:h_nuisanceC2), [uniform nuisance derivative bounds](hyp:h_nuisanceBounds),
[nuisance Taylor remainder bounds](hyp:h_remainder), [first-derivative change bounds](hyp:h_change),
[twice differentiability of the target](hyp:h_targetC2), and [target Hessian bounds](hyp:h_hessian).
Assume [convex integrable slices](hyp:h_convex), [conditional slice dependence of the nuisance classes](hyp:h_slice),
[the lower-bound Riesz representation conditions](hyp:h_riesz), [integrability of the required expectations](hyp:h_integrable),
[the target slice-integral formula](hyp:h_representation), and [dominated differentiation under that integral](hyp:h_dominated).
With [four finite feasible directions](hyp:h_directions), [their two-step density feasibility rectangles](hyp:h_rectangle),
[nonzero mixed curvatures](hyp:h_mixed), [common compatible nuisance presentations](hyp:h_owner),
[a testing quantile strictly between one half and one](hyp:h_quantile), [a positive radius-floor constant](hyp:h_floorConstant),
[feasible centered modulation paths for the quadratic direction](hyp:h_modulation), and [nonzero diagonal curvature in that direction](hyp:hpure),
[there is a positive time cap such that every paired partition balancing the two training moments, two target moments and first slice derivative, and every sign vector and regression tolerance, gives a target change in the curvature's sign at least one quarter of the absolute normalized diagonal curvature times the squared step, with the step equal to the tolerance divided by eight times the sum of the two nuisance derivative bounds and one, clipped at that cap](goal). -/
lemma quadraticGapFromPartitionWithoutParametric
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat p0 q0)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat p0
      q0 b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model p0 q0
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat p0 q0 normG
      normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat p0 q0
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat p0 q0 normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model p0 q0 normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model p0 q0 normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW
      model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model p0 q0 normG normK
      r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat p0 q0
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.Z1ModulationPath μ₁ μ₂ μW model Phat Qhat e₀.1 e₀.2)
    (hpure : Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀)
    :
    let d := normalizedRawDirection μ₁ μ₂ μW normG normK e₀
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ m : ℕ, ∀ hm : 0 < m,
      ∀ B : Fin m × Bool → Set Z₁, ∀ hB : Definitions.IsPairedPartition B,
      (∀ f ∈ ({p0, d.1} : Set (((Z₁ × Z₂) × W) → ℝ)), ∀ j,
        (∫ o in {o | o.1.1 ∈ B j}, f o ∂(μ₁.prod μ₂).prod μW) =
          ((2 * m : ℕ) : ℝ)⁻¹ * ∫ o, f o ∂(μ₁.prod μ₂).prod μW) →
      (∀ f ∈ ({q0, d.2} : Set ((Z₁ × Z₂) → ℝ)), ∀ j,
        (∫ z in {z | z.1 ∈ B j}, f z ∂μ₁.prod μ₂) =
          ((2 * m : ℕ) : ℝ)⁻¹ * ∫ z, f z ∂μ₁.prod μ₂) →
      (∀ j, (∫ z₁ in B j, sliceTargetFirst Φ p0 q0 d z₁ ∂μ₁) =
        ((2 * m : ℕ) : ℝ)⁻¹ * ∫ z₁, sliceTargetFirst Φ p0 q0 d z₁ ∂μ₁) →
      ∀ εγ : ℝ≥0, ∀ signs : Fin m → Bool,
        let ψ := Definitions.GeneralPairedBump m hm B hB signs
        let t := min ((εγ : ℝ) / (8 * (L₁ + L₂ + 1))) t₀
        let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat d d ψ t 0
        Real.sign I * (χ PQ.1 PQ.2 - χ Phat Qhat) ≥ |I| *t ^ 2 / 4 := by
  classical
  let d := normalizedRawDirection μ₁ μ₂ μW normG normK e₀
  let e := normalizedRawDirection μ₁ μ₂ μW normG normK e₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d
  have hI : I ≠ 0 := Case1RiskComponents.normalized_mixed_nonzero μ₁ μ₂ μW normG normK Phat Qhat χ
    e₀ e₀ hpure
  have hIpos : 0 < |I| := abs_pos.mpr hI
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hL₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  have hd₀ := h_directions.2 e₀ (by simp)
  have hd₁ := h_directions.2 e₁ (by simp)
  have hd := normalized_finite μ₁ μ₂ μW normG normK h_normG h_normK e₀ hd₀.1
  have he := normalized_finite μ₁ μ₂ μW normG normK h_normG h_normK e₁ hd₁.1
  have hnd := normalized_raw_norm_le_one μ₁ μ₂ μW normG normK h_normG h_normK e₀
  have hne := normalized_raw_norm_le_one μ₁ μ₂ μW normG normK h_normG h_normK e₁
  have hnD := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK d hd hnd
  have hnE := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK e he hne
  have hc₀ : RawCentered μ₁ μ₂ μW e₀ := ⟨hd₀.2.density.1,hd₀.2.density.2.1⟩
  have hc₁ : RawCentered μ₁ μ₂ μW e₁ := ⟨hd₁.2.density.1,hd₁.2.density.2.1⟩
  have hcd : RawCentered μ₁ μ₂ μW d := raw_centered_scale μ₁ μ₂ μW e₀ _ hc₀
  have hce : RawCentered μ₁ μ₂ μW e := raw_centered_scale μ₁ μ₂ μW e₁ _ hc₁
  have hConstRect := normalized_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK e₀
    e₁ (fun _ => 1) ct
    (h_rectangle (fun _ => 1) measurable_const (fun _ => by norm_num)).2
    (by simpa only [modulateRaw_one] using hcd) (by simpa only [modulateRaw_one] using hce)
  simp only [modulateRaw_one] at hConstRect
  have hp00 (u v : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity p0 u.1 v.1 0 0=p0 :=
    by funext x; simp [Definitions.twoParameterDensity]
  have hq00 (u v : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity q0 u.2 v.2 0 0=q0 :=
    by funext x; simp [Definitions.twoParameterDensity]
  obtain ⟨rmod,hModOriginal⟩ :=
    modulation_at_radius_of_standing_path
    μ₁ μ₂ μW model Phat Qhat e₀ h_modulation
  let c := (max 1 (rawDirectionNorm μ₁ μ₂ μW normG normK e₀))⁻¹
  have hc : |c| ≤ 1 := by
    rw [abs_of_pos (normalization_factor μ₁ μ₂ μW normG normK e₀).1]
    exact (normalization_factor μ₁ μ₂ μW normG normK e₀).2
  have hMod : ModulationAtRadius μ₁ μ₂ μW model Phat Qhat d rmod :=
    modulation_radius_preserved_by_small_scaling
      μ₁ μ₂ μW model Phat Qhat e₀ rmod c hc hModOriginal
  have hOriginal : ∀ s : ℝ, |s| ≤ ct → ∃ P : ProbabilityMeasure ((Z₁ × Z₂) × W),
      ∃ Q : ProbabilityMeasure (Z₁ × Z₂),Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q
        (Definitions.affineDensity p0 d.1 s) (Definitions.affineDensity q0 d.2 s) := by
    intro s hs
    obtain ⟨P,Q,_hP,_hQ,hA⟩ := hConstRect s 0 hs (by simpa using h_directions.1.le)
    have hpEq : Definitions.twoParameterDensity p0 d.1 e.1 s 0 = Definitions.affineDensity p0 d.1 s
      := by
      funext o
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    have hqEq : Definitions.twoParameterDensity q0 d.2 e.2 s 0 = Definitions.affineDensity q0 d.2 s
      := by
      funext z
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    change Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q
      (Definitions.twoParameterDensity p0 d.1 e.1 s 0)
      (Definitions.twoParameterDensity q0 d.2 e.2 s 0) at hA
    rw [hpEq,hqEq] at hA
    exact ⟨P,Q,hA⟩
  have hRep : ∀ PQ ∈ model,RepresentsDensity ((μ₁.prod μ₂).prod μW) PQ.1 (p PQ.1) ∧
      RepresentsDensity (μ₁.prod μ₂) PQ.2 (q PQ.2) := by
    rintro PQ ⟨hp,hq,_hPair,_hCoupling⟩
    exact ⟨hp,hq⟩
  let ctSmall := (min ct rmod)/2
  have hctSmall : 0 < ctSmall := half_pos (lt_min h_directions.1 hMod.1)
  have hctLe : ctSmall ≤ ct := (half_le_self (lt_min h_directions.1 hMod.1).le).trans (min_le_left
    _ _)
  have hHSmall := MainRateComponents.target_hessian_shrink_ct μ₁ μ₂ μW M model p0 q0
    normG normK r ctSmall ct χ Lχ₂ Lχ₃ hctLe h_hessian
  let t₀ := min 1 (min (r/4) (min (ctSmall/4) (|I|/(2*(Lχ₃+1)))))
  have ht₀ : 0 < t₀ := lt_min (by norm_num) (lt_min (by linarith [h_neighborhood.1])
    (lt_min (by linarith [h_directions.1]) (div_pos hIpos (by positivity))))
  have hr4 : 4*t₀ ≤ r := by
    have hh : t₀ ≤ r/4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hct4 : 4*t₀ ≤ ctSmall := by
    have hh : t₀ ≤ ctSmall/4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _
      _))
    linarith
  have hSmall : Lχ₃*t₀ ≤ |I|/2 := by
    have hh : t₀ ≤ |I|/(2*(Lχ₃+1)) := (min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _))
    have hh' := (le_div_iff₀ (by positivity : 0 < 2*(Lχ₃+1))).mp hh
    nlinarith
  have hDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK d e hd he hnD hnE
    r ct t₀ 0 0 ht₀ (by simpa using ht₀.le) (by simpa using ht₀.le) hr4 (hct4.trans hctLe)
      hConstRect
  rw [hp00,hq00] at hDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hDom
  obtain ⟨δ,hδ,hSeg⟩ := hDom.2.1.2
  have hDiag := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat p0 p0 q0 q0 d r δ hδ
    hSeg
  have hCurvOriginal := target_second_as_slice_integral μ₁ μ₂ μW M model p0 q0 normG normK r m₁ γ Φ
    h_representation h_dominated Phat Qhat p0 q0 d d hDom.1 hDom.2.1 hDom.2.1 hDiag
  have hvD := Case1RiskComponents.slice_first_integrable_of_dominated μ₁ μ₂ μW M model p0 q0 normG
    normK r Φ h_dominated
    Phat Qhat p0 q0 d d hDom.1 hDom.2.1 hDom.2.1 hDiag
  have hvE := Case1RiskComponents.slice_first_integrable_of_dominated μ₁ μ₂ μW M model p0 q0 normG
    normK r Φ h_dominated
    Phat Qhat p0 q0 d e hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2
  have hpInt := DensityPresentationComponents.represented_density_integrable ((μ₁.prod μ₂).prod μW)
    Phat p0 h_anchor.2.1
  have hqInt := DensityPresentationComponents.represented_density_integrable (μ₁.prod μ₂) Qhat q0
    h_anchor.2.2.1
  refine ⟨t₀,ht₀,?_⟩
  intro m hm B hB hTraining hTarget hSlice εγ signs
  let ψ := Definitions.GeneralPairedBump m hm B hB signs
  let u := modulateRaw ψ d
  let t := min ((εγ : ℝ)/(8*(L₁+L₂+1))) t₀
  have ht : 0 ≤ t := le_min (div_nonneg εγ.coe_nonneg (by positivity)) ht₀.le
  have htt : t ≤ t₀ := min_le_right _ _
  have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable hm B hB signs
  have hSign (z : Z₁) : ψ z=1 ∨ ψ z=-1 :=
    sq_eq_one_iff.mp (PairedBumpComponents.bump_square_one hm B hB signs z)
  have hbψ (z : Z₁) : |ψ z| ≤ 1 := by
    rcases hSign z with hz | hz <;> rw [hz] <;> norm_num
  have hu := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK d
    hd hnd ψ hmψ hbψ
  have hc : RawCentered μ₁ μ₂ μW u := partition_direction_centered μ₁ μ₂ μW d hm B hB signs
    hd.2.1 hd.2.2.2.1 (hTraining d.1 (by right; rfl)) (hTarget d.2 (by right; rfl))
  have hRectData := generic_presented_sign_diagonal_rectangle
    μ₁ μ₂ μW M model p q Phat Qhat p0 q0 h_anchor.2.1 h_anchor.2.2.1 hRep d ct rmod h_directions.1
    ⟨hd.1,hd.2.1,hnD.1.trans_lt (by norm_num)⟩ ⟨hd.2.2.1,hd.2.2.2.1,hnD.2.trans_lt (by norm_num)⟩
    hOriginal hMod ψ hmψ hSign hc
  have hRect : PresentedRectangle μ₁ μ₂ μW M model Phat Qhat p0 q0 u u ctSmall ctSmall :=
    hRectData.2
  have hAt := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK u u hu.1 hu.1
    hu.2.2 hu.2.2
    r ctSmall t₀ 0 0 ht₀ (by simpa using ht₀.le) (by simpa using ht₀.le) hr4 hct4 hRect
  rw [hp00,hq00] at hAt
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hAt
  obtain ⟨δu,hδu,hSegu⟩ := hAt.2.1.2
  have hDiagu := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat p0 p0 q0 q0 u r δu
    hδu hSegu
  have hFirst : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u=0 := by
    rw [target_first_as_slice_integral μ₁ μ₂ μW M model p0 q0 normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat p0 q0 u u hAt.1 hAt.2.1 hAt.2.1 hDiagu]
    exact paired_slice_first_integral_zero μ₁ Φ p0 q0 d hm B hB signs hvD hSlice
  have hSecond : targetSecondRaw μ₁ μ₂ μW Phat Qhat χ u u=I := by
    rw [target_second_as_slice_integral μ₁ μ₂ μW M model p0 q0 normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat p0 q0 u u hAt.1 hAt.2.1 hAt.2.1 hDiagu]
    change (∫ z, sliceTargetSecond Φ p0 q0 (modulateRaw ψ d) (modulateRaw ψ d) z ∂μ₁)=I
    simp_rw [slice_second_modulation]
    have hsq (z : Z₁) : ψ z^2=1 := PairedBumpComponents.bump_square_one hm B hB signs z
    simp_rw [hsq,one_mul]
    exact hCurvOriginal.symm
  let f := fun s => χ (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) s)
    (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) s)
  let H := fun s => targetSecondRaw μ₁ μ₂ μW
    (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) s)
    (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) s) χ u u
  have hData := actual_axis_derivative_data μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK u u
    hu.1 hu.1 hu.2.2 hu.2.2 hu.2.1 hu.2.1 r ctSmall t₀ t ht₀ htt hr4 hct4 hRect χ Lχ₂ Lχ₃ hL₃.le
      h_targetC2 hHSmall
  have hz : deriv f 0=0 := by
    have hh := (hData 0 ⟨le_rfl,ht⟩).1.deriv
    simpa only [signedPathLaw_time_zero,hFirst] using hh
  have hLower := signed_quadratic_lower f (deriv f) H t I ht hI
    (fun s hs => (hData s hs).1.differentiableAt.hasDerivAt)
    (fun s hs => (hData s hs).2.1) hz
    (fun s hs => by
      have hh := (hData s hs).2.2
      rw [hSecond] at hh
      exact hh.trans ((mul_le_mul_of_nonneg_left (hs.2.trans htt) hL₃.le).trans hSmall))
  have hZero : f 0=χ Phat Qhat := by simp only [f,signedPathLaw_time_zero]
  rw [hZero] at hLower
  dsimp only
  simp only [rawAlternativeLaws,signedTwoParameterLaw,signedPathLaw_time_zero]
  change |I| *t^2/4 ≤ Real.sign I*(f t-χ Phat Qhat)
  exact hLower

end Papers.GeneralFunctional.RawCommonVersionsProposal

namespace Papers.GeneralFunctional.NaturalCase2PublicProposal
open RawCommonVersionsProposal
-- @env: S3
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityTheory.Kernel (Z₁ × Z₂) W)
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

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
-- Reuse the existing large common-presentation transport proof.
/-- Assume [the chosen anchor densities are admissible](hyp:h_anchor),
[both gauges satisfy the direction-norm axioms](hyp:h_normG,h_normK),
[both gauges obey bounded measurable modulation inequalities](hyp:h_normModG,h_normModK),
[the anchor densities have positive lower and finite upper bounds](hyp:h_density),
and [the neighborhood radii and derivative constants are positive](hyp:h_neighborhood).
Suppose [the nuisances are twice L2 differentiable](hyp:h_nuisanceC2) with [uniform derivative bounds](hyp:h_nuisanceBounds),
[Taylor remainder bounds](hyp:h_remainder), and [first-derivative change bounds](hyp:h_change),
while [the target is twice differentiable](hyp:h_targetC2) with [bounded Hessian and Hessian variation](hyp:h_hessian).
Assume [convex integrable slices](hyp:h_convex), [conditional nuisance slice dependence](hyp:h_slice),
[fixed-kernel Riesz representation](hyp:h_riesz), [integrable expectations](hyp:h_integrable),
[a target slice-integral representation](hyp:h_representation), and [dominated differentiation under that integral](hyp:h_dominated).
Given [four finite feasible directions](hyp:h_directions), [two-step law feasibility](hyp:h_rectangle),
[nonzero mixed curvatures](hyp:h_mixed), [complete common nuisance presentations](hyp:h_owner),
[a testing quantile strictly between one half and one](hyp:h_quantile), [a positive radius-floor constant](hyp:h_floorConstant),
[centered modulation paths for all four directions](hyp:h_modulation), and [nonzero diagonal curvature in the quadratic direction](hyp:hpure),
[there exists a positive threshold such that every positive caller cap below it, every paired partition balancing the five moments in the common presentation, every regression tolerance and every sign vector yield a target change in the curvature's sign at least one quarter of the absolute normalized diagonal curvature times the squared step; the step is the tolerance divided by eight times the sum of the two nuisance derivative bounds and one, clipped at the caller cap](goal). -/
-- keep: Legacy SourceCase2QuadraticGapFromPartitionFourDirections API; preserve signature and proof.
-- Canonical gap uses SourceQuadraticGap.source_quadratic_gap_from_partition_forχ with explicit χ.
lemma SourceCase2QuadraticGapFromPartitionFourDirections
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat) b₀ b₁)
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
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz :
      Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceFixedKernelRieszObjects model
      κ γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q Qhat)
      normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_rectangle : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_owner : SourceOwnerComplete μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : ∀ d ∈ ({d₀, d₁, e₀, e₁} : Set (RawDirection (Z₁ × Z₂) W)),
      Assumptions.Z1ModulationPath μ₁ μ₂ μW model Phat Qhat d.1 d.2)
    (hpure : Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀)
 :
    let C := commonMainLawPresentation μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
      d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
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
  classical
  have hOwnerLegacy := sourceOwnerComplete_to_legacy μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ
    valueα p q h_owner
  have hLowerRiesz := FixedKernelLowerConsumerProposal.fixed_source_riesz_to_lower
    μW model p κ γ α νm νρ m₁ ρ domain h_riesz
  let C := commonMainLawPresentation μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
  let c := ct/4
  have hct : 0 < ct := h_directions.1
  have hc : 0 < c := by dsimp [c]; positivity
  have hcc : c ≤ ct := by dsimp [c]; linarith
  have hDensityNew := anchorDensityBounds_of_ae ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    Phat Qhat (p Phat) C.p0 (q Qhat) C.q0 b₀ b₁ h_density
    C.anchor_admissible.2.1 C.anchor_admissible.2.2.1 C.p0_ae C.q0_ae
  have hNeighborhoodNew : Assumptions.RegularityNeighborhood r c L₁ L₂ Lχ₂ Lχ₃ :=
    ⟨h_neighborhood.1,hc,h_neighborhood.2.2⟩
  have hC2New := Eq.mpr (nuisanceTwiceDifferentiable_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK valueγ valueα) h_nuisanceC2
  have hBoundsNew := Eq.mpr (nuisanceDerivativesBounded_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK Phat valueγ valueα L₁ L₂)
      h_nuisanceBounds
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
  have hRectangleNew := commonMain_rectangles μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
  have hMixedNew := commonMain_mixed_curvature μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle χ h_mixed
  have hModulationNew : Assumptions.Z1ModulationPath μ₁ μ₂ μW model Phat Qhat
      (C.e 2).1 (C.e 2).2 := by
    apply Z1ModulationPath_congr_ae μ₁ μ₂ μW model Phat Qhat e₀ (C.e 2)
      (by simpa [mainFourDirections] using (C.e_ae 2).1)
      (by simpa [mainFourDirections] using (C.e_ae 2).2)
    exact h_modulation e₀ (by simp)
  have hG2 : (C.e 2).1 =ᵐ[((μ₁.prod μ₂).prod μW)] e₀.1 := by
    simpa [mainFourDirections] using (C.e_ae 2).1
  have hK2 : (C.e 2).2 =ᵐ[μ₁.prod μ₂] e₀.2 := by
    simpa [mainFourDirections] using (C.e_ae 2).2
  have hPureNew : Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ (C.e 2) := by
    change targetSecondRaw μ₁ μ₂ μW Phat Qhat χ (C.e 2) (C.e 2) ≠ 0
    rw [targetSecondRaw_congr_ae μ₁ μ₂ μW Phat Qhat χ e₀ e₀ (C.e 2) (C.e 2) hG2 hK2 hG2 hK2]
    exact hpure
  obtain ⟨gapCap,hGapCap,hGap⟩ := quadraticGapFromPartitionWithoutParametric
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (d₀ := C.e 0) (d₁ := C.e 1) (e₀ := C.e 2) (e₁ := C.e 3)
    (r := r) (ct := c) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (b₀ := b₀) (b₁ := b₁) (cmin := cmin) (ξ := ξ) (p0 := C.p0) (q0 := C.q0)
    C.anchor_admissible h_normG h_normK h_normModG h_normModK hDensityNew hNeighborhoodNew
    hC2New hBoundsNew hTaylorNew hChangeNew hTargetNew hHessianNew h_convex
    h_slice hLowerRiesz h_integrable h_representation hDominatedNew hDirectionsNew
    hRectangleNew hMixedNew hOwnerLegacy h_quantile h_floorConstant hModulationNew hPureNew
  dsimp only
  refine ⟨gapCap,hGapCap,?_⟩
  intro τ hτ hτcap m hm B hB hTraining hTarget hSlice εγ signs
  let Cη := 8*(L₁+L₂+1)
  have hCη : 0 < Cη := by
    dsimp only [Cη]
    have hL₁ := h_neighborhood.2.2.1
    have hL₂ := h_neighborhood.2.2.2.1
    positivity
  let t := min ((εγ : ℝ)/Cη) τ
  have ht : 0 ≤ t := le_min (div_nonneg εγ.coe_nonneg hCη.le) hτ.le
  let εold : ℝ≥0 := ⟨Cη*t,mul_nonneg hCη.le ht⟩
  have hTime : min ((εold : ℝ)/(8*(L₁+L₂+1))) gapCap=t := by
    change min ((Cη*t)/Cη) gapCap=t
    rw [mul_div_cancel_left₀ _ (ne_of_gt hCη)]
    exact min_eq_left ((min_le_right _ _).trans hτcap)
  have h := hGap m hm B hB hTraining hTarget hSlice εold signs
  have hNormAE := normalizedRawDirection_congr_ae μ₁ μ₂ μW normG normK e₀ (C.e 2) hG2 hK2
  have hIeq := targetSecondRaw_congr_ae μ₁ μ₂ μW Phat Qhat χ
    (normalizedRawDirection μ₁ μ₂ μW normG normK e₀) (normalizedRawDirection μ₁ μ₂ μW normG normK
      e₀)
    (normalizedRawDirection μ₁ μ₂ μW normG normK (C.e 2)) (normalizedRawDirection μ₁ μ₂ μW normG
      normK (C.e 2))
    hNormAE.1 hNormAE.2 hNormAE.1 hNormAE.2
  have hLaws := rawAlternativeLaws_congr_ae μ₁ μ₂ μW Phat Qhat
    (normalizedRawDirection μ₁ μ₂ μW normG normK e₀) (normalizedRawDirection μ₁ μ₂ μW normG normK
      e₀)
    (normalizedRawDirection μ₁ μ₂ μW normG normK (C.e 2)) (normalizedRawDirection μ₁ μ₂ μW normG
      normK (C.e 2))
    hNormAE.1 hNormAE.2 hNormAE.1 hNormAE.2
    (Definitions.GeneralPairedBump m hm B hB signs) t 0
  simpa only [hTime,hIeq,hLaws] using h

end Papers.GeneralFunctional.NaturalCase2PublicProposal
