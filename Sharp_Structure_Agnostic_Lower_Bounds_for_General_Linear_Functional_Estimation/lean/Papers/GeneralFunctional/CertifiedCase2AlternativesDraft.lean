module

public import Papers.GeneralFunctional.PartitionGapScopeComponents
public import Papers.GeneralFunctional.AECase2RiskComponents

/-!
# CertifiedCase2AlternativesDraft

Existing source interfaces and checked proofs, exported through the module system.
-/

@[expose] public section

/-!
Certified normalized-curvature alternatives at every supplied paired partition with five balances: exact legacy values, actual laws, admissibility, density representations and signed gap.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.CertifiedCase2AlternativesDraft
open Case2GapComponents Case1FeasibilityComponents Case1GapComponents

/-- [A certified Case2 alternative contains the exact legacy curvature/time/raw-density tuple and the same actual law pair, together with admissibility, both density representations and the curvature-oriented quadratic gap](goal). Its time is min(εγ/[8(L₁+L₂+1)],t₀). This payload alone contains no alpha-invariance or fitted-class membership assertion. Use [the slicing-coordinate type](hyp:Z₁), [the second-coordinate type](hyp:Z₂), [the outcome type](hyp:W), [the slicing reference](hyp:μ₁), [the second-coordinate reference](hyp:μ₂), [the outcome reference](hyp:μW), [the raw slice class](hyp:M), [the law-pair model](hyp:model), [the anchor training law](hyp:P), [the anchor target law](hyp:Q), [the anchor training density](hyp:p), [the anchor target density](hyp:q), [the actual target functional](hyp:χ), [the raw direction](hyp:d), [the first-coordinate modulation](hyp:ψ), [the nonnegative regression radius](hyp:εγ), [the first-derivative bound](hyp:L₁), [the second-derivative bound](hyp:L₂), [the fixed amplitude cap](hyp:t₀). -/
structure CertifiedCase2Alternative {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (ψ : Z₁ → ℝ)
    (εγ : ℝ≥0) (L₁ L₂ t₀ : ℝ) where
  value : ℝ × ℝ × (((Z₁ × Z₂) × W) → ℝ) × ((Z₁ × Z₂) → ℝ)
  laws : ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)
  value_eq : value = Definitions.Case2Alternatives μ₁ μ₂ μW P Q χ p q d ψ εγ L₁ L₂ t₀
  laws_eq : laws = rawAlternativeLaws μ₁ μ₂ μW P Q d d ψ
    (min ((εγ : ℝ)/(8*(L₁+L₂+1))) t₀) 0
  admissible : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model laws.1 laws.2
    value.2.2.1 value.2.2.2
  training_represents : RepresentsDensity ((μ₁.prod μ₂).prod μW) laws.1 value.2.2.1
  target_represents : RepresentsDensity (μ₁.prod μ₂) laws.2 value.2.2.2
  gap : Real.sign value.1 * (χ laws.1 laws.2 - χ P Q) ≥ |value.1| * value.2.1^2 / 4

/-- [A Case2 data factory fixes the actual normalized e₀, represented anchor densities, nonzero diagonal curvature and one positive cap before any supplied partition, nuisance radius or signs](goal). The cap has the stated neighborhood, modulation, curvature and b₀/4 constraints. Its constructor accepts every paired partition satisfying exactly two training, two target and one first-slice-derivative balance. Alpha invariance and fitted membership are supplied by the subsequent source specialization, not by this generic data structure. Use [the slicing-coordinate type](hyp:Z₁), [the second-coordinate type](hyp:Z₂), [the outcome type](hyp:W), [the slicing reference](hyp:μ₁), [the second-coordinate reference](hyp:μ₂), [the outcome reference](hyp:μW), [the raw slice class](hyp:M), [the law-pair model](hyp:model), [the anchor training law](hyp:P), [the anchor target law](hyp:Q), [the anchor training density](hyp:p), [the anchor target density](hyp:q), [the training direction norm](hyp:normG), [the target direction norm](hyp:normK), [the source e₀ witness](hyp:e₀), [the actual target functional](hyp:χ), [the target slice functional](hyp:Φ), [the locality radius](hyp:r), [the original common time cap](hyp:ct), [the first-derivative bound](hyp:L₁), [the second-derivative bound](hyp:L₂), [the Hessian variation bound](hyp:Lχ₃), [the anchor density lower bound](hyp:b₀). -/
structure CertifiedCase2SourceFactory {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (e₀ : RawDirection (Z₁ × Z₂) W)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
    (r ct L₁ L₂ Lχ₃ b₀ : ℝ) where
  direction : RawDirection (Z₁ × Z₂) W
  direction_eq : direction = normalizedRawDirection μ₁ μ₂ μW normG normK e₀
  anchorTraining : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p
  anchorTarget : RepresentsDensity (μ₁.prod μ₂) Q q
  curvature_ne : targetSecondRaw μ₁ μ₂ μW P Q χ direction direction ≠ 0
  modulationRadius : ℝ
  modulation_valid : ModulationAtRadius μ₁ μ₂ μW model P Q direction modulationRadius
  cap : ℝ
  cap_eq :
    let I := targetSecondRaw μ₁ μ₂ μW P Q χ direction direction
    let ctSmall := (min ct modulationRadius)/2
    cap = min (min 1 (min (r/4) (min (ctSmall/4) (|I|/(2*(Lχ₃+1)))))) (b₀/4)
  cap_pos : 0 < cap
  cap_one : cap ≤ 1
  cap_density : cap ≤ b₀/4
  cap_neighborhood : 4*cap ≤ r
  cap_modulus : 4*cap ≤ (min ct modulationRadius)/2
  cap_curvature : Lχ₃*cap ≤ |targetSecondRaw μ₁ μ₂ μW P Q χ direction direction|/2
  build : ∀ m : ℕ, ∀ hm : 0 < m,
    ∀ B : Fin m × Bool → Set Z₁, ∀ hB : Definitions.IsPairedPartition B,
    (∀ f ∈ ({p, direction.1} : Set (((Z₁ × Z₂) × W) → ℝ)), ∀ j,
      (∫ o in {o | o.1.1 ∈ B j}, f o ∂(μ₁.prod μ₂).prod μW) =
        ((2*m : ℕ) : ℝ)⁻¹ * ∫ o, f o ∂(μ₁.prod μ₂).prod μW) →
    (∀ f ∈ ({q, direction.2} : Set ((Z₁ × Z₂) → ℝ)), ∀ j,
      (∫ z in {z | z.1 ∈ B j}, f z ∂μ₁.prod μ₂) =
        ((2*m : ℕ) : ℝ)⁻¹ * ∫ z, f z ∂μ₁.prod μ₂) →
    (∀ j, (∫ z₁ in B j, sliceTargetFirst Φ p q direction z₁ ∂μ₁) =
      ((2*m : ℕ) : ℝ)⁻¹ * ∫ z₁, sliceTargetFirst Φ p q direction z₁ ∂μ₁) →
    ∀ εγ : ℝ≥0, ∀ signs : Fin m → Bool,
      CertifiedCase2Alternative μ₁ μ₂ μW M model P Q p q χ direction
        (Definitions.GeneralPairedBump m hm B hB signs) εγ L₁ L₂ cap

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

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ




omit [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW] in
set_option maxHeartbeats 12000000 in
/-- [The original feasible-direction, regularity and modulation inputs produce a Case2 data factory with the actual normalized e₀ and exact legacy alternatives](goal). Admissible sign-diagonal rectangles and density representations are derived internally for every supplied partition with the five source balances. This stronger generic data-and-gap result does not require alpha invariance and does not itself conclude fitted membership. Use [the admissible anchor presentation](hyp:h_anchor), [the training norm axioms](hyp:h_normG), [the target norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the represented anchor density bounds](hyp:h_density), [the positive regularity neighborhood and bounds](hyp:h_neighborhood), [the twice-differentiable nuisance maps](hyp:h_nuisanceC2), [the nuisance derivative estimates](hyp:h_nuisanceBounds), [the nuisance Taylor estimates](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the twice-differentiable target](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the source slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the conditional-slice nuisance dependence](hyp:h_slice), [the linear Riesz and score identities](hyp:h_riesz), [the moment and score integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation under the slice integral](hyp:h_dominated), [the same centered feasible source witness tuple](hyp:h_directions), [the original modulated two-step feasibility](hyp:h_rectangle), [the nonzero mixed source curvatures](hyp:h_mixed), [the feasible parametric source direction](hyp:h_parametric), [the selected L2-version ownership](hyp:h_owner), [the source quantile range](hyp:h_quantile), [the positive floor coefficient](hyp:h_floorConstant), [the law-level source modulation closure](hyp:h_modulation), [the nonzero actual diagonal curvature](hyp:hpure). -/
theorem source_case2_factory_nonempty
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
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
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Assumptions.LinearRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)
    (hpure : Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀)

    : Nonempty (CertifiedCase2SourceFactory μ₁ μ₂ μW M model Phat Qhat
      (p Phat) (q Qhat) normG normK e₀ χ Φ r ct L₁ L₂ Lχ₃ b₀) := by
  have _source_h_nuisanceC2 := h_nuisanceC2
  have _source_h_nuisanceBounds := h_nuisanceBounds
  have _source_h_remainder := h_remainder
  have _source_h_change := h_change
  have _source_h_nontrivial := h_nontrivial
  have _source_h_convex := h_convex
  have _source_h_slice := h_slice
  have _source_h_riesz := h_riesz
  have _source_h_integrable := h_integrable
  have _source_h_mixed := h_mixed
  have _source_h_parametric := h_parametric
  have _source_h_owner := h_owner
  have _source_h_quantile := h_quantile
  have _source_h_floorConstant := h_floorConstant

  classical
  let d := normalizedRawDirection μ₁ μ₂ μW normG normK e₀
  let e := normalizedRawDirection μ₁ μ₂ μW normG normK e₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d
  have hI : I ≠ 0 := Case1RiskComponents.normalized_mixed_nonzero μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₀ hpure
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
  have hConstRect := normalized_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK e₀ e₁ (fun _ => 1) ct
    (h_rectangle (fun _ => 1) measurable_const (fun _ => by norm_num)).2
    (by simpa only [modulateRaw_one] using hcd) (by simpa only [modulateRaw_one] using hce)
  simp only [modulateRaw_one] at hConstRect
  have hp00 (u v : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity (p Phat) u.1 v.1 0 0=p Phat := by funext x; simp [Definitions.twoParameterDensity]
  have hq00 (u v : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity (q Qhat) u.2 v.2 0 0=q Qhat := by funext x; simp [Definitions.twoParameterDensity]
  obtain ⟨rmod,hModOriginal⟩ := Papers.GeneralFunctional.PartitionGapScopeComponents.SignPresentation.modulation_at_radius_of_standing_path
    μ₁ μ₂ μW model Phat Qhat e₀ (h_modulation e₀ (by simp))
  let c := (max 1 (rawDirectionNorm μ₁ μ₂ μW normG normK e₀))⁻¹
  have hc : |c| ≤ 1 := by
    rw [abs_of_pos (normalization_factor μ₁ μ₂ μW normG normK e₀).1]
    exact (normalization_factor μ₁ μ₂ μW normG normK e₀).2
  have hMod : ModulationAtRadius μ₁ μ₂ μW model Phat Qhat d rmod :=
    Papers.GeneralFunctional.PartitionGapScopeComponents.SignPresentation.modulation_radius_preserved_by_small_scaling
      μ₁ μ₂ μW model Phat Qhat e₀ rmod c hc hModOriginal
  have hOriginal : ∀ s : ℝ, |s| ≤ ct → ∃ P : ProbabilityMeasure ((Z₁ × Z₂) × W),
      ∃ Q : ProbabilityMeasure (Z₁ × Z₂),Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q
        (Definitions.affineDensity (p Phat) d.1 s) (Definitions.affineDensity (q Qhat) d.2 s) := by
    intro s hs
    obtain ⟨P,Q,_hP,_hQ,hA⟩ := hConstRect s 0 hs (by simpa using h_directions.1.le)
    have hpEq : Definitions.twoParameterDensity (p Phat) d.1 e.1 s 0 = Definitions.affineDensity (p Phat) d.1 s := by
      funext o
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    have hqEq : Definitions.twoParameterDensity (q Qhat) d.2 e.2 s 0 = Definitions.affineDensity (q Qhat) d.2 s := by
      funext z
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    change Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q
      (Definitions.twoParameterDensity (p Phat) d.1 e.1 s 0)
      (Definitions.twoParameterDensity (q Qhat) d.2 e.2 s 0) at hA
    rw [hpEq,hqEq] at hA
    exact ⟨P,Q,hA⟩
  have hRep : ∀ PQ ∈ model,RepresentsDensity ((μ₁.prod μ₂).prod μW) PQ.1 (p PQ.1) ∧
      RepresentsDensity (μ₁.prod μ₂) PQ.2 (q PQ.2) := by
    rintro PQ ⟨hp,hq,_hPair,_hCoupling⟩
    exact ⟨hp,hq⟩
  let ctSmall := (min ct rmod)/2
  have hctSmall : 0 < ctSmall := half_pos (lt_min h_directions.1 hMod.1)
  have hctLe : ctSmall ≤ ct := (half_le_self (lt_min h_directions.1 hMod.1).le).trans (min_le_left _ _)
  have hHSmall := MainRateComponents.target_hessian_shrink_ct μ₁ μ₂ μW M model (p Phat) (q Qhat)
    normG normK r ctSmall ct χ Lχ₂ Lχ₃ hctLe h_hessian
  let a₀ := min 1 (min (r/4) (min (ctSmall/4) (|I|/(2*(Lχ₃+1)))))
  let t₀ := min a₀ (b₀/4)
  have ha₀ : 0 < a₀ := lt_min (by norm_num) (lt_min (by linarith [h_neighborhood.1])
    (lt_min (by linarith [h_directions.1]) (div_pos hIpos (by positivity))))
  have ht₀ : 0 < t₀ := lt_min ha₀ (by linarith [h_density.2.2.1])
  have hta : t₀ ≤ a₀ := min_le_left _ _
  have ht1 : t₀ ≤ 1 := hta.trans (min_le_left _ _)
  have htb : t₀ ≤ b₀/4 := min_le_right _ _
  have hr4 : 4*t₀ ≤ r := by
    have hh : t₀ ≤ r/4 := hta.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hct4 : 4*t₀ ≤ ctSmall := by
    have hh : t₀ ≤ ctSmall/4 := hta.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hSmall : Lχ₃*t₀ ≤ |I|/2 := by
    have hh : t₀ ≤ |I|/(2*(Lχ₃+1)) := hta.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hh' := (le_div_iff₀ (by positivity : 0 < 2*(Lχ₃+1))).mp hh
    nlinarith
  have hDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK d e hd he hnD hnE
    r ct t₀ 0 0 ht₀ (by simpa using ht₀.le) (by simpa using ht₀.le) hr4 (hct4.trans hctLe) hConstRect
  rw [hp00,hq00] at hDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hDom
  obtain ⟨δ,hδ,hSeg⟩ := hDom.2.1.2
  have hDiag := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (p Phat) (q Qhat) (q Qhat) d r δ hδ hSeg
  have hCurvOriginal := target_second_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
    h_representation h_dominated Phat Qhat (p Phat) (q Qhat) d d hDom.1 hDom.2.1 hDom.2.1 hDiag
  have hvD := Case1RiskComponents.slice_first_integrable_of_dominated μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ h_dominated
    Phat Qhat (p Phat) (q Qhat) d d hDom.1 hDom.2.1 hDom.2.1 hDiag
  have hvE := Case1RiskComponents.slice_first_integrable_of_dominated μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ h_dominated
    Phat Qhat (p Phat) (q Qhat) d e hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2
  have hpInt := DensityPresentationComponents.represented_density_integrable ((μ₁.prod μ₂).prod μW) Phat (p Phat) h_anchor.2.1
  have hqInt := DensityPresentationComponents.represented_density_integrable (μ₁.prod μ₂) Qhat (q Qhat) h_anchor.2.2.1
  refine ⟨{
    direction := d
    direction_eq := rfl
    anchorTraining := h_anchor.2.1
    anchorTarget := h_anchor.2.2.1
    curvature_ne := hI
    modulationRadius := rmod
    modulation_valid := hMod
    cap := t₀
    cap_eq := rfl
    cap_pos := ht₀
    cap_one := ht1
    cap_density := htb
    cap_neighborhood := hr4
    cap_modulus := hct4
    cap_curvature := hSmall
    build := ?_
  }⟩
  intro m hm B hB hTraining hTarget hSlice εγ signs
  apply Classical.choice
  change Nonempty (CertifiedCase2Alternative μ₁ μ₂ μW M model Phat Qhat
    (p Phat) (q Qhat) χ d (Definitions.GeneralPairedBump m hm B hB signs) εγ L₁ L₂ t₀)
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
  have hu := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK d hd hnd ψ hmψ hbψ
  have hc : RawCentered μ₁ μ₂ μW u := partition_direction_centered μ₁ μ₂ μW d hm B hB signs
    hd.2.1 hd.2.2.2.1 (hTraining d.1 (by right; rfl)) (hTarget d.2 (by right; rfl))
  have hRectData := Papers.GeneralFunctional.PartitionGapScopeComponents.SignPresentation.presented_sign_diagonal_rectangle
    μ₁ μ₂ μW M model p q Phat Qhat h_anchor.2.1 h_anchor.2.2.1 hRep d ct rmod h_directions.1
    ⟨hd.1,hd.2.1,hnD.1.trans_lt (by norm_num)⟩ ⟨hd.2.2.1,hd.2.2.2.1,hnD.2.trans_lt (by norm_num)⟩
    hOriginal hMod ψ hmψ hSign hc
  have hRect : PresentedRectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) u u ctSmall ctSmall := hRectData.2
  have hAt := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK u u hu.1 hu.1 hu.2.2 hu.2.2
    r ctSmall t₀ 0 0 ht₀ (by simpa using ht₀.le) (by simpa using ht₀.le) hr4 hct4 hRect
  rw [hp00,hq00] at hAt
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hAt
  obtain ⟨δu,hδu,hSegu⟩ := hAt.2.1.2
  have hDiagu := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (p Phat) (q Qhat) (q Qhat) u r δu hδu hSegu
  have hFirst : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u=0 := by
    rw [target_first_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u u hAt.1 hAt.2.1 hAt.2.1 hDiagu]
    exact paired_slice_first_integral_zero μ₁ Φ (p Phat) (q Qhat) d hm B hB signs hvD hSlice
  have hSecond : targetSecondRaw μ₁ μ₂ μW Phat Qhat χ u u=I := by
    rw [target_second_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u u hAt.1 hAt.2.1 hAt.2.1 hDiagu]
    change (∫ z, sliceTargetSecond Φ (p Phat) (q Qhat) (modulateRaw ψ d) (modulateRaw ψ d) z ∂μ₁)=I
    simp_rw [slice_second_modulation]
    have hsq (z : Z₁) : ψ z^2=1 := PairedBumpComponents.bump_square_one hm B hB signs z
    simp_rw [hsq,one_mul]
    exact hCurvOriginal.symm
  let f := fun s => χ (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) s)
    (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) s)
  let H := fun s => targetSecondRaw μ₁ μ₂ μW
    (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) s)
    (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) s) χ u u
  have hData := actual_axis_derivative_data μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK u u
    hu.1 hu.1 hu.2.2 hu.2.2 hu.2.1 hu.2.1 r ctSmall t₀ t ht₀ htt hr4 hct4 hRect χ Lχ₂ Lχ₃ hL₃.le h_targetC2 hHSmall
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
  have hGap :
      Real.sign I *
        (χ (rawAlternativeLaws μ₁ μ₂ μW Phat Qhat d d ψ t 0).1
          (rawAlternativeLaws μ₁ μ₂ μW Phat Qhat d d ψ t 0).2 - χ Phat Qhat)
      ≥ |I| *t^2/4 := by
    simp only [rawAlternativeLaws,signedTwoParameterLaw,signedPathLaw_time_zero]
    change |I| *t^2/4 ≤ Real.sign I*(f t-χ Phat Qhat)
    exact hLower
  have htRect : |t| ≤ ctSmall := by
    rw [abs_of_nonneg ht]
    linarith [htt, hct4, ht₀]
  have hAd := Case1FeasibilityComponents.rawAlternativeLaws_admissible
    μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) d d ψ ctSmall hRect t 0
    htRect (by simpa only [abs_zero] using hctSmall.le)
  have hAdAffine :
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
        (rawAlternativeLaws μ₁ μ₂ μW Phat Qhat d d ψ t 0).1
        (rawAlternativeLaws μ₁ μ₂ μW Phat Qhat d d ψ t 0).2
        (Definitions.affineDensity (p Phat) (modulateRaw ψ d).1 t)
        (Definitions.affineDensity (q Qhat) (modulateRaw ψ d).2 t) := by
    have hpZero : Definitions.twoParameterDensity (p Phat) (modulateRaw ψ d).1
        (modulateRaw ψ d).1 t 0 = Definitions.affineDensity (p Phat) (modulateRaw ψ d).1 t := by
      funext o
      change (p Phat) o + t * (modulateRaw ψ d).1 o + 0 * (modulateRaw ψ d).1 o =
        (p Phat) o + t * (modulateRaw ψ d).1 o
      ring
    have hqZero : Definitions.twoParameterDensity (q Qhat) (modulateRaw ψ d).2
        (modulateRaw ψ d).2 t 0 = Definitions.affineDensity (q Qhat) (modulateRaw ψ d).2 t := by
      funext z
      change (q Qhat) z + t * (modulateRaw ψ d).2 z + 0 * (modulateRaw ψ d).2 z =
        (q Qhat) z + t * (modulateRaw ψ d).2 z
      ring
    rw [hpZero,hqZero] at hAd
    exact hAd
  exact ⟨{
    value := Definitions.Case2Alternatives μ₁ μ₂ μW Phat Qhat χ
      (p Phat) (q Qhat) d ψ εγ L₁ L₂ t₀
    laws := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat d d ψ t 0
    value_eq := rfl
    laws_eq := rfl
    admissible := hAdAffine
    training_represents := hAdAffine.2.1
    target_represents := hAdAffine.2.2.1
    gap := hGap
  }⟩


/-- [A Case2 data factory is chosen from the factory-existence result with the same source inputs](goal). Its normalized direction, fixed cap, five-balance alternatives, actual laws and legacy-value identities are retained. Alpha-invariant source binding is provided by the separate invariant specialization. Use [the slicing-coordinate type](hyp:Z₁), [the second-coordinate type](hyp:Z₂), [the outcome type](hyp:W), [the slicing reference](hyp:μ₁), [the second-coordinate reference](hyp:μ₂), [the outcome reference](hyp:μW), [the raw slice class](hyp:M), [the selected training density family](hyp:p), [the selected target density family](hyp:q), [the source law coupling](hyp:coupling), [the anchor training law](hyp:Phat), [the anchor target law](hyp:Qhat), [the training direction norm](hyp:normG), [the target direction norm](hyp:normK), [the linear moment map](hyp:m₁), [the score](hyp:ρ), [the moment representer](hyp:νm), [the conditional score derivative](hyp:νρ), [the moment domain](hyp:domain), [the regression L2 family](hyp:γClass), [the auxiliary L2 family](hyp:αClass), [the regression slice L2 family](hyp:Γγ), [the auxiliary slice L2 family](hyp:Γα), [the regression slice-value map](hyp:valueγ), [the auxiliary slice-value map](hyp:valueα), [the target slice functional](hyp:Φ), [the source regression-invariant direction](hyp:d₀), [its companion direction](hyp:d₁), [the source e₀ witness](hyp:e₀), [the source auxiliary companion direction](hyp:e₁), [the source parametric direction](hyp:dc), [the locality radius](hyp:r), [the original common time cap](hyp:ct), [the first-derivative bound](hyp:L₁), [the second-derivative bound](hyp:L₂), [the target Hessian bound](hyp:Lχ₂), [the Hessian variation bound](hyp:Lχ₃), [the anchor density lower bound](hyp:b₀), [the anchor density upper bound](hyp:b₁), [the nuisance-radius floor coefficient](hyp:cmin), [the quantile level](hyp:ξ), [the admissible anchor presentation](hyp:h_anchor), [the training norm axioms](hyp:h_normG), [the target norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the represented anchor density bounds](hyp:h_density), [the positive regularity neighborhood and bounds](hyp:h_neighborhood), [the twice-differentiable nuisance maps](hyp:h_nuisanceC2), [the nuisance derivative estimates](hyp:h_nuisanceBounds), [the nuisance Taylor estimates](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the twice-differentiable target](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the source slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the conditional-slice nuisance dependence](hyp:h_slice), [the linear Riesz and score identities](hyp:h_riesz), [the moment and score integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation under the slice integral](hyp:h_dominated), [the same centered feasible source witness tuple](hyp:h_directions), [the original modulated two-step feasibility](hyp:h_rectangle), [the nonzero mixed source curvatures](hyp:h_mixed), [the feasible parametric source direction](hyp:h_parametric), [the selected L2-version ownership](hyp:h_owner), [the source quantile range](hyp:h_quantile), [the positive floor coefficient](hyp:h_floorConstant), [the law-level source modulation closure](hyp:h_modulation), [the nonzero actual diagonal curvature](hyp:hpure). -/
noncomputable def sourceCase2AlternativesFactory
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
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Assumptions.LinearRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)
    (hpure : Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀)

    : CertifiedCase2SourceFactory μ₁ μ₂ μW M model Phat Qhat
      (p Phat) (q Qhat) normG normK e₀ χ Φ r ct L₁ L₂ Lχ₃ b₀ := by
  classical
  exact Classical.choice (source_case2_factory_nonempty
    (h_anchor := h_anchor)
    (h_normG := h_normG)
    (h_normK := h_normK)
    (h_normModG := h_normModG)
    (h_normModK := h_normModK)
    (h_density := h_density)
    (h_neighborhood := h_neighborhood)
    (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds)
    (h_remainder := h_remainder)
    (h_change := h_change)
    (h_targetC2 := h_targetC2)
    (h_hessian := h_hessian)
    (h_nontrivial := h_nontrivial)
    (h_convex := h_convex)
    (h_slice := h_slice)
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
    (h_representation := h_representation)
    (h_dominated := h_dominated)
    (h_directions := h_directions)
    (h_rectangle := h_rectangle)
    (h_mixed := h_mixed)
    (h_parametric := h_parametric)
    (h_owner := h_owner)
    (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant)
    (h_modulation := h_modulation)
    (hpure := hpure)
  )

end Papers.GeneralFunctional.CertifiedCase2AlternativesDraft

#print axioms Papers.GeneralFunctional.CertifiedCase2AlternativesDraft.CertifiedCase2Alternative
#print axioms Papers.GeneralFunctional.CertifiedCase2AlternativesDraft.CertifiedCase2SourceFactory
#print axioms Papers.GeneralFunctional.CertifiedCase2AlternativesDraft.source_case2_factory_nonempty
#print axioms Papers.GeneralFunctional.CertifiedCase2AlternativesDraft.sourceCase2AlternativesFactory
