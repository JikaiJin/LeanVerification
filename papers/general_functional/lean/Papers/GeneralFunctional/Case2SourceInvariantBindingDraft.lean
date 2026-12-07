module

public import Papers.GeneralFunctional.CertifiedCase2AlternativesDraft
public import Papers.GeneralFunctional.AEInvariantComponents

/-!
# Case2SourceInvariantBindingDraft

Existing source interfaces and checked proofs, exported through the module system.
-/

@[expose] public section

/-!
The source alpha-invariant witness, unchanged certified alternative values and laws, and fitted-class membership for every supplied partition with exactly five balances.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.Case2SourceInvariantBindingDraft
open Papers.GeneralFunctional.CertifiedCase2AlternativesDraft
open Case1FeasibilityComponents Case1GapComponents Case2GapComponents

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




set_option maxHeartbeats 12000000 in
/-- [The approved almost-everywhere invariance premise for the same d₀ and e₀ yields the unchanged Case2 factory with its source witness linkage, normalized bumped alpha invariance and fitted-class membership for every exact-five-balance packet](goal). The returned factory equals the original one, so its cap, legacy values, selectors, model and actual laws are unchanged. Membership holds for every pair of nonnegative nuisance radii, including zero, without an eight-weight partition requirement. Use [the slicing-coordinate type](hyp:Z₁), [the second-coordinate type](hyp:Z₂), [the outcome type](hyp:W), [the slicing reference](hyp:μ₁), [the second-coordinate reference](hyp:μ₂), [the outcome reference](hyp:μW), [the raw slice class](hyp:M), [the selected training density family](hyp:p), [the selected target density family](hyp:q), [the source law coupling](hyp:coupling), [the anchor training law](hyp:Phat), [the anchor target law](hyp:Qhat), [the training direction norm](hyp:normG), [the target direction norm](hyp:normK), [the linear moment map](hyp:m₁), [the score](hyp:ρ), [the moment representer](hyp:νm), [the conditional score derivative](hyp:νρ), [the moment domain](hyp:domain), [the regression L2 family](hyp:γClass), [the auxiliary L2 family](hyp:αClass), [the regression slice L2 family](hyp:Γγ), [the auxiliary slice L2 family](hyp:Γα), [the regression slice-value map](hyp:valueγ), [the auxiliary slice-value map](hyp:valueα), [the target slice functional](hyp:Φ), [the source regression-invariant direction](hyp:d₀), [its companion direction](hyp:d₁), [the source e₀ witness](hyp:e₀), [the source auxiliary companion direction](hyp:e₁), [the source parametric direction](hyp:dc), [the locality radius](hyp:r), [the original common time cap](hyp:ct), [the first-derivative bound](hyp:L₁), [the second-derivative bound](hyp:L₂), [the target Hessian bound](hyp:Lχ₂), [the Hessian variation bound](hyp:Lχ₃), [the anchor density lower bound](hyp:b₀), [the anchor density upper bound](hyp:b₁), [the nuisance-radius floor coefficient](hyp:cmin), [the quantile level](hyp:ξ), [the admissible anchor presentation](hyp:h_anchor), [the training norm axioms](hyp:h_normG), [the target norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the represented anchor density bounds](hyp:h_density), [the positive regularity neighborhood and bounds](hyp:h_neighborhood), [the twice-differentiable nuisance maps](hyp:h_nuisanceC2), [the nuisance derivative estimates](hyp:h_nuisanceBounds), [the nuisance Taylor estimates](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the twice-differentiable target](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the source slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the conditional-slice nuisance dependence](hyp:h_slice), [the linear Riesz and score identities](hyp:h_riesz), [the moment and score integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation under the slice integral](hyp:h_dominated), [the same centered feasible source witness tuple](hyp:h_directions), [the approved almost-everywhere source invariance for that tuple](hyp:h_invariant), [the original modulated two-step feasibility](hyp:h_rectangle), [the nonzero mixed source curvatures](hyp:h_mixed), [the feasible parametric source direction](hyp:h_parametric), [the selected L2-version ownership](hyp:h_owner), [the source quantile range](hyp:h_quantile), [the positive floor coefficient](hyp:h_floorConstant), [the law-level source modulation closure](hyp:h_modulation), [the nonzero actual diagonal curvature](hyp:hpure). -/
noncomputable def sourceCase2AlternativesFactoryWithInvariant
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
    (h_invariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂)
      (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct)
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

    :
    let original :=
      sourceCase2AlternativesFactory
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
    {F : CertifiedCase2SourceFactory μ₁ μ₂ μW M model Phat Qhat
      (p Phat) (q Qhat) normG normK e₀ χ Φ r ct L₁ L₂ Lχ₃ b₀ //
      F = original ∧
      AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂)
        (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct ∧
      (∀ m : ℕ, ∀ hm : 0 < m, ∀ B : Fin m × Bool → Set Z₁,
        ∀ hB : Definitions.IsPairedPartition B, ∀ εγ : ℝ≥0, ∀ signs : Fin m → Bool,
          let ψ := Definitions.GeneralPairedBump m hm B hB signs
          let t := min ((εγ : ℝ)/(8*(L₁+L₂+1))) F.cap
          rawAlpha valueα
            (Definitions.affineDensity (p Phat) (modulateRaw ψ F.direction).1 t)
            (Definitions.affineDensity (q Qhat) (modulateRaw ψ F.direction).2 t)
            =ᵐ[μ₁.prod μ₂] rawAlpha valueα (p Phat) (q Qhat)) ∧
      ∀ m : ℕ, ∀ hm : 0 < m, ∀ B : Fin m × Bool → Set Z₁,
        ∀ hB : Definitions.IsPairedPartition B,
        ∀ hTraining : (∀ f ∈ ({p Phat, F.direction.1} : Set (((Z₁ × Z₂) × W) → ℝ)), ∀ j,
          (∫ o in {o | o.1.1 ∈ B j}, f o ∂(μ₁.prod μ₂).prod μW) =
            ((2*m : ℕ) : ℝ)⁻¹ * ∫ o, f o ∂(μ₁.prod μ₂).prod μW),
        ∀ hTarget : (∀ f ∈ ({q Qhat, F.direction.2} : Set ((Z₁ × Z₂) → ℝ)), ∀ j,
          (∫ z in {z | z.1 ∈ B j}, f z ∂μ₁.prod μ₂) =
            ((2*m : ℕ) : ℝ)⁻¹ * ∫ z, f z ∂μ₁.prod μ₂),
        ∀ hSlice : (∀ j, (∫ z₁ in B j, sliceTargetFirst Φ (p Phat) (q Qhat) F.direction z₁ ∂μ₁) =
          ((2*m : ℕ) : ℝ)⁻¹ * ∫ z₁, sliceTargetFirst Φ (p Phat) (q Qhat) F.direction z₁ ∂μ₁),
        ∀ εγ εα : ℝ≥0, ∀ signs : Fin m → Bool,
          (F.build m hm B hB hTraining hTarget hSlice εγ signs).laws ∈
            fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) εγ εα} := by
  classical
  let F := sourceCase2AlternativesFactory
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
  have hAlphaAll : ∀ m : ℕ, ∀ hm : 0 < m, ∀ B : Fin m × Bool → Set Z₁,
      ∀ hB : Definitions.IsPairedPartition B, ∀ εγ : ℝ≥0, ∀ signs : Fin m → Bool,
        let ψ := Definitions.GeneralPairedBump m hm B hB signs
        let t := min ((εγ : ℝ)/(8*(L₁+L₂+1))) F.cap
        rawAlpha valueα
          (Definitions.affineDensity (p Phat) (modulateRaw ψ F.direction).1 t)
          (Definitions.affineDensity (q Qhat) (modulateRaw ψ F.direction).2 t)
          =ᵐ[μ₁.prod μ₂] rawAlpha valueα (p Phat) (q Qhat) := by
    intro m hm B hB εγ signs
    let ψ := Definitions.GeneralPairedBump m hm B hB signs
    let t := min ((εγ : ℝ)/(8*(L₁+L₂+1))) F.cap
    have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
    have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
    have ht : 0 ≤ t := le_min (div_nonneg εγ.coe_nonneg (by positivity)) F.cap_pos.le
    have hCapCt : F.cap ≤ ct := by
      have hCap := F.cap_modulus
      have hMin : min ct F.modulationRadius ≤ ct := min_le_left _ _
      linarith [F.cap_pos]
    have htct : |t| ≤ ct := by
      rw [abs_of_nonneg ht]
      exact (min_le_right _ _).trans hCapCt
    have hbψ : ∀ z, |ψ z| ≤ 1 := by
      intro z
      have hh : ψ z^2=1 := PairedBumpComponents.bump_square_one hm B hB signs z
      nlinarith [sq_abs (ψ z), abs_nonneg (ψ z)]
    change rawAlpha valueα
        (Definitions.affineDensity (p Phat) (modulateRaw ψ F.direction).1 t)
        (Definitions.affineDensity (q Qhat) (modulateRaw ψ F.direction).2 t)
        =ᵐ[μ₁.prod μ₂] rawAlpha valueα (p Phat) (q Qhat)
    rw [F.direction_eq]
    exact AEInvariantComponents.normalized_alpha_invariant_ae
      μ₁ μ₂ μW normG normK (p Phat) (q Qhat) valueα e₀ ψ
      (AEInvariantComponents.paired_bump_range_finite hm B hB signs)
      t ct hbψ htct (fun s hs => (h_invariant s hs).2)
  refine ⟨F, rfl, h_invariant, hAlphaAll, ?_⟩
  intro m hm B hB hTraining hTarget hSlice εγ εα signs
  let d := normalizedRawDirection μ₁ μ₂ μW normG normK e₀
  let e := normalizedRawDirection μ₁ μ₂ μW normG normK e₁
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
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
  let rmod := F.modulationRadius
  have hMod : ModulationAtRadius μ₁ μ₂ μW model Phat Qhat d rmod := by
    simpa only [F.direction_eq] using F.modulation_valid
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
  have hctLe : ctSmall ≤ ct :=
    (half_le_self (lt_min h_directions.1 hMod.1).le).trans (min_le_left _ _)
  have hTaylorSmall := MainRateComponents.nuisance_taylor_shrink_ct
    μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r ctSmall ct
    Phat valueγ valueα L₂ hctLe h_remainder
  let t₀ := F.cap
  have ht₀ : 0 < t₀ := F.cap_pos
  have ht1 : t₀ ≤ 1 := F.cap_one
  have htb : t₀ ≤ b₀/4 := F.cap_density
  have hr4 : 4*t₀ ≤ r := F.cap_neighborhood
  have hct4 : 4*t₀ ≤ ctSmall := F.cap_modulus
  let ψ := Definitions.GeneralPairedBump m hm B hB signs
  let u := modulateRaw ψ d
  let t := min ((εγ : ℝ)/(8*(L₁+L₂+1))) t₀
  have ht : 0 ≤ t := le_min (div_nonneg εγ.coe_nonneg (by positivity)) ht₀.le
  have htt : t ≤ t₀ := min_le_right _ _
  have htct : |t| ≤ ct := by
    rw [abs_of_nonneg ht]
    linarith [hct4, hctLe, ht₀]
  have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable hm B hB signs
  have hSign (z : Z₁) : ψ z=1 ∨ ψ z=-1 :=
    sq_eq_one_iff.mp (PairedBumpComponents.bump_square_one hm B hB signs z)
  have hbψ (z : Z₁) : |ψ z| ≤ 1 := by
    rcases hSign z with hz | hz <;> rw [hz] <;> norm_num
  have hu := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK
    h_normModG h_normModK d hd hnd ψ hmψ hbψ
  have hTrainingD : ∀ f ∈ ({p Phat, d.1} : Set (((Z₁ × Z₂) × W) → ℝ)), ∀ j,
      (∫ o in {o | o.1.1 ∈ B j}, f o ∂(μ₁.prod μ₂).prod μW) =
        ((2*m : ℕ) : ℝ)⁻¹ * ∫ o, f o ∂(μ₁.prod μ₂).prod μW := by
    simpa only [F.direction_eq] using hTraining
  have hTargetD : ∀ f ∈ ({q Qhat, d.2} : Set ((Z₁ × Z₂) → ℝ)), ∀ j,
      (∫ z in {z | z.1 ∈ B j}, f z ∂μ₁.prod μ₂) =
        ((2*m : ℕ) : ℝ)⁻¹ * ∫ z, f z ∂μ₁.prod μ₂ := by
    simpa only [F.direction_eq] using hTarget
  have hc : RawCentered μ₁ μ₂ μW u := partition_direction_centered μ₁ μ₂ μW d hm B hB signs
    hd.2.1 hd.2.2.2.1 (hTrainingD d.1 (by right; rfl)) (hTargetD d.2 (by right; rfl))
  have hRectData := PartitionGapScopeComponents.SignPresentation.presented_sign_diagonal_rectangle
    μ₁ μ₂ μW M model p q Phat Qhat h_anchor.2.1 h_anchor.2.2.1 hRep d ct rmod h_directions.1
    ⟨hd.1, hd.2.1, hnD.1.trans_lt (by norm_num)⟩
    ⟨hd.2.2.1, hd.2.2.2.1, hnD.2.trans_lt (by norm_num)⟩
    hOriginal hMod ψ hmψ hSign hc
  have hRect : PresentedRectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
      u u ctSmall ctSmall := hRectData.2
  have hAt := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
    normG normK u u hu.1 hu.1 hu.2.2 hu.2.2 r ctSmall t₀ 0 0 ht₀
    (by simpa using ht₀.le) (by simpa using ht₀.le) hr4 hct4 hRect
  rw [hp00,hq00] at hAt
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hAt
  obtain ⟨_hBase, R, S, _hR, _hS, _hEndBase, hStep, _hOtherStep⟩ :=
    two_coordinate_domains μ₁ μ₂ μW normG normK M model Phat Qhat (p Phat) (q Qhat)
      u u hu.1 hu.1 hu.2.2 hu.2.2 hu.2.1 hu.2.1 r ctSmall t₀ t 0 ht₀ ht
      (by norm_num) htt ht₀.le hr4 hct4 hRect
  have hCand := ParametricPathComponents.regular_segment_actual_base μ₁ μ₂ μW M model Phat Qhat
    (p Phat) (p Phat) (q Qhat) (q Qhat) u r (2*t₀) t hStep.2.1 hStep.2.2.1
  have hPD : densityDistance ((μ₁.prod μ₂).prod μW)
      (Definitions.affineDensity (p Phat) u.1 t) (p Phat) ≤ ENNReal.ofReal t := by
    have hh := two_parameter_distance ((μ₁.prod μ₂).prod μW) (p Phat)
      u.1 u.1 hu.1.1 hu.1.1 hu.2.2.1 hu.2.2.1 t 0
    have heq : Definitions.twoParameterDensity (p Phat) u.1 u.1 t 0 =
        Definitions.affineDensity (p Phat) u.1 t := by
      funext x
      simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    rw [heq] at hh
    simpa only [abs_zero,add_zero,abs_of_nonneg ht] using hh
  have hTrain := measure_le_twice ((μ₁.prod μ₂).prod μW) Phat
    (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) t)
    (p Phat) (Definitions.affineDensity (p Phat) u.1 t) h_density.1 hCand.1.2.1
    b₀ h_density.2.2.1 (h_density.2.2.2.2.1.mono fun _ hx => hx.1)
    (hPD.trans (ENNReal.ofReal_le_ofReal (by linarith [h_density.2.2.1])))
  have hAlphaInv := hAlphaAll m hm B hB εγ signs
  rw [F.direction_eq] at hAlphaInv
  let n := rawDirectionNorm μ₁ μ₂ μW normG normK u
  have hn₀ : 0 ≤ n := ENNReal.toReal_nonneg
  have hn₁ : n ≤ 1 := hu.2.1
  have hnt : n*t ≤ t := by nlinarith
  have hn₂ : n^2 ≤ 1 := by nlinarith
  have ht₂ : t^2 ≤ t := by nlinarith
  have hnt₂ : t^2*n^2 ≤ t := by
    calc
      _ ≤ t^2*1 := mul_le_mul_of_nonneg_left hn₂ (sq_nonneg t)
      _ ≤ _ := by simpa only [mul_one] using ht₂
  have hCη : 0 < 8*(L₁+L₂+1) := by positivity
  have hCal : t*(8*(L₁+L₂+1)) ≤ (εγ : ℝ) :=
    (le_div_iff₀ hCη).mp (min_le_left _ _)
  have hBudget : 2*(L₁*n*|t|+L₂*t^2*n^2) ≤ (εγ : ℝ) := by
    rw [abs_of_nonneg ht]
    have h₁ := mul_le_mul_of_nonneg_left hnt hL₁.le
    have h₂ := mul_le_mul_of_nonneg_left hnt₂ hL₂.le
    nlinarith
  have hFit := AECase2RiskComponents.alpha_invariant_fitted_membership_ae
    μ₁ μ₂ μW M p q coupling Phat Qhat (p Phat) (q Qhat) normG normK
    γClass αClass Γγ Γα valueγ valueα r ctSmall L₁ L₂ (2*t₀) t hL₁.le hL₂.le u
    h_owner hAt.1 hStep h_nuisanceBounds hTaylorSmall hTrain hAlphaInv εγ εα hBudget
  rw [(F.build m hm B hB hTraining hTarget hSlice εγ signs).laws_eq, F.direction_eq]
  simpa only [rawAlternativeLaws,signedTwoParameterLaw,signedPathLaw_time_zero] using hFit

end Papers.GeneralFunctional.Case2SourceInvariantBindingDraft

#print axioms Papers.GeneralFunctional.Case2SourceInvariantBindingDraft.sourceCase2AlternativesFactoryWithInvariant
