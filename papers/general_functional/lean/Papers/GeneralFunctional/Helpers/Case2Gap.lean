module

public import Papers.GeneralFunctional.PartitionGapScopeComponents

public import Papers.GeneralFunctional.Case2GapComponents
public import Papers.GeneralFunctional.Helpers.Alternatives
public import Papers.GeneralFunctional.Helpers.BumpedSlices
public import Papers.GeneralFunctional.Helpers.ModulationMeasures
public import Papers.GeneralFunctional.Helpers.PartitionModel

/-!
# Case2QuadraticGap on the actual presented probability-law paths
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional
open Case2GapComponents Case1FeasibilityComponents Case1GapComponents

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
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


-- keep: Currently unused saved-checkpoint/API compatibility endpoint Case2QuadraticGapSelectedPartition in Case2Gap; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- Assume [an admissible anchor training and target presentation](hyp:h_anchor). The [training and target norm axioms include essential-density domination](hyp:h_normG,h_normK), with [the two norm bounds under measurable bounded first-coordinate modulation](hyp:h_normModG,h_normModK). Require [anchor density bounds](hyp:h_density) and [positive neighborhood radii and derivative constants](hyp:h_neighborhood). The nuisances satisfy [twice differentiability on admitted raw neighborhoods](hyp:h_nuisanceC2), [first and second derivative bounds](hyp:h_nuisanceBounds), [Taylor remainder estimates](hyp:h_remainder), and [control of first-derivative changes](hyp:h_change). The target has [two derivatives](hyp:h_targetC2) with [bounded Hessian and Hessian variation](hyp:h_hessian). Assume [order-ten nondegeneracy of the first-coordinate reference](hyp:h_nontrivial), [a convex integrable raw slice class](hyp:h_convex), and [conditional-slice dependence of the nuisance classes and values](hyp:h_slice). Use [linear moment maps and their Riesz and score representations](hyp:h_riesz), [integrability of the moment, score and cross-law score products](hyp:h_integrable), [the integrated target-slice formula](hyp:h_representation), and [differentiation under the slice integral](hyp:h_dominated). Require [the centered feasible direction tuple](hyp:h_directions), [modulated two-step feasible rectangles](hyp:h_rectangle), [nonzero mixed target curvatures](hyp:h_mixed), and [a feasible parametric direction with nonzero target derivative](hyp:h_parametric). The [nuisance maps are measurable selected L2 versions](hyp:h_owner). Finally, [the quantile lies strictly between one half and one](hyp:h_quantile), [the floor constant is positive](hyp:h_floorConstant), and [the named directions obey law-level modulation closure](hyp:h_modulation). This interface also takes [pointwise constancy of regression along d0 and of the Riesz map along e0 over the original time interval](hyp:h_invariant). Assume [the diagonal target Hessian along e0 is nonzero](hyp:hpure). Then [one positive amplitude cap and a selected paired partition at each positive testing sample count give the displayed curvature-oriented quadratic target gap](goal). The partition satisfies the five displayed balances, and the gap holds for every nonnegative regression radius and every sign vector at the prescribed capped amplitude. The statement supplies a partition at the testing size; it does not quantify over every externally chosen balanced partition. -/
lemma Case2QuadraticGapSelectedPartition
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
    (h_invariant : Assumptions.InvariantDirections (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct)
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
    let d := normalizedRawDirection μ₁ μ₂ μW normG normK e₀
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ N : ℕ, ∀ hN : 0 < N,
      let m := (Definitions.TestingParameters N hN ξ h_quantile).2.1
      ∃ hm : 0 < m,
      ∃ B : Fin m × Bool → Set Z₁, ∃ hB : Definitions.IsPairedPartition B,
      (∀ f ∈ ({p Phat, d.1} : Set (((Z₁ × Z₂) × W) → ℝ)), ∀ j,
        (∫ o in {o | o.1.1 ∈ B j}, f o ∂(μ₁.prod μ₂).prod μW) =
          ((2 * m : ℕ) : ℝ)⁻¹ * ∫ o, f o ∂(μ₁.prod μ₂).prod μW) ∧
      (∀ f ∈ ({q Qhat, d.2} : Set ((Z₁ × Z₂) → ℝ)), ∀ j,
        (∫ z in {z | z.1 ∈ B j}, f z ∂μ₁.prod μ₂) =
          ((2 * m : ℕ) : ℝ)⁻¹ * ∫ z, f z ∂μ₁.prod μ₂) ∧
      (∀ j, (∫ z₁ in B j, sliceTargetFirst Φ (p Phat) (q Qhat) d z₁ ∂μ₁) =
        ((2 * m : ℕ) : ℝ)⁻¹ * ∫ z₁, sliceTargetFirst Φ (p Phat) (q Qhat) d z₁ ∂μ₁) ∧
      ∀ εγ : ℝ≥0, ∀ signs : Fin m → Bool,
        let ψ := Definitions.GeneralPairedBump m hm B hB signs
        let t := min ((εγ : ℝ) / (8 * (L₁ + L₂ + 1))) t₀
        let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat d d ψ t 0
        Real.sign I * (χ PQ.1 PQ.2 - χ Phat Qhat) ≥ |I| *t ^ 2 / 4 := by
  classical
  let d := normalizedRawDirection μ₁ μ₂ μW normG normK e₀
  let e := normalizedRawDirection μ₁ μ₂ μW normG normK e₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d
  have hI : I ≠ 0 := Case1RiskComponents.normalized_mixed_nonzero μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₀ hpure
  have hIpos : 0 < |I| := abs_pos.mpr hI
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hL₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  let t₀ := min 1 (min (r/4) (min (ct/4) (|I|/(2*(Lχ₃+1)))))
  have ht₀ : 0 < t₀ := lt_min (by norm_num) (lt_min (by linarith [h_neighborhood.1])
    (lt_min (by linarith [h_directions.1]) (div_pos hIpos (by positivity))))
  have hr4 : 4*t₀ ≤ r := by
    have hh : t₀ ≤ r/4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hct4 : 4*t₀ ≤ ct := by
    have hh : t₀ ≤ ct/4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hSmall : Lχ₃*t₀ ≤ |I|/2 := by
    have hh : t₀ ≤ |I|/(2*(Lχ₃+1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hh' := (le_div_iff₀ (by positivity : 0 < 2*(Lχ₃+1))).mp hh
    nlinarith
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
  have hDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK d e hd he hnD hnE
    r ct t₀ 0 0 ht₀ (by simpa using ht₀.le) (by simpa using ht₀.le) hr4 hct4 hConstRect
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
  refine ⟨t₀,ht₀,?_⟩
  intro N hN
  let k := ⌈Real.logb 2 (max (2*(N : ℝ)) (2*Real.exp 1*(N : ℝ)^2/((2*ξ-1)^2/4)))⌉₊
  let m := 2^k
  have hm : 0 < m := Nat.pow_pos (by norm_num)
  obtain ⟨B,hPart⟩ := Case1RiskComponents.selected_partition_from_integrable_weights μ₁ μ₂ μW h_nontrivial (p Phat) (q Qhat) Φ d e hpInt hqInt
    hd.2.1 he.2.1 hd.2.2.2.1 he.2.2.2.1 hvD hvE k
  have hB := hPart.2.1
  refine ⟨hm,B,hB,?_,?_,?_,?_⟩
  · intro f hf
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hf
    rcases hf with rfl|rfl
    · exact (hPart.2.2.1 _ (by simp)).2
    · exact (hPart.2.2.1 _ (by right; left; rfl)).2
  · intro f hf
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hf
    rcases hf with rfl|rfl
    · exact (hPart.2.2.2.1 _ (by simp)).2
    · exact (hPart.2.2.2.1 _ (by right; left; rfl)).2
  · exact (hPart.2.2.2.2 d (by simp)).2
  · intro εγ signs
    let ψ := Definitions.GeneralPairedBump m hm B hB signs
    let u := modulateRaw ψ d
    let v := modulateRaw ψ e
    let t := min ((εγ : ℝ)/(8*(L₁+L₂+1))) t₀
    have ht : 0 ≤ t := le_min (div_nonneg εγ.coe_nonneg (by positivity)) ht₀.le
    have htt : t ≤ t₀ := min_le_right _ _
    have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable hm B hB signs
    have hbψ (z : Z₁) : |ψ z| ≤ 1 := by
      have hh : ψ z^2=1 := PairedBumpComponents.bump_square_one hm B hB signs z
      nlinarith [sq_abs (ψ z),abs_nonneg (ψ z)]
    have hu := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK d hd hnd ψ hmψ hbψ
    have hv := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK e he hne ψ hmψ hbψ
    have hc := case1_partition_centered μ₁ μ₂ μW (p Phat) (q Qhat) Φ d e hm B hB hPart signs
    have hRect := normalized_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK e₀ e₁ ψ ct
      (h_rectangle ψ hmψ hbψ).2 hc.1 hc.2
    have hAt := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK u v hu.1 hv.1 hu.2.2 hv.2.2
      r ct t₀ 0 0 ht₀ (by simpa using ht₀.le) (by simpa using ht₀.le) hr4 hct4 hRect
    rw [hp00,hq00] at hAt
    simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hAt
    obtain ⟨δu,hδu,hSegu⟩ := hAt.2.1.2
    have hDiagu := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (p Phat) (q Qhat) (q Qhat) u r δu hδu hSegu
    have hFirst : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u=0 := by
      rw [target_first_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
        h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u u hAt.1 hAt.2.1 hAt.2.1 hDiagu]
      have hh := hPart.2.2.2.2 d (by simp)
      exact paired_slice_first_integral_zero μ₁ Φ (p Phat) (q Qhat) d hm B hB signs hh.1 hh.2
    have hSecond : targetSecondRaw μ₁ μ₂ μW Phat Qhat χ u u=I := by
      rw [target_second_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
        h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u u hAt.1 hAt.2.1 hAt.2.1 hDiagu]
      change (∫ z, sliceTargetSecond Φ (p Phat) (q Qhat) (modulateRaw ψ d) (modulateRaw ψ d) z ∂μ₁)=I
      simp_rw [slice_second_modulation]
      have hsq (z : Z₁) : ψ z^2=1 := PairedBumpComponents.bump_square_one hm B hB signs z
      simp_rw [hsq,one_mul]
      exact hCurvOriginal.symm
    have hSwap := presented_rectangle_swap μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) u v ct hRect
    let f := fun s => χ (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) s)
      (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) s)
    let H := fun s => targetSecondRaw μ₁ μ₂ μW
      (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) s)
      (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) s) χ u u
    have hData := actual_axis_derivative_data μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK v u
      hv.1 hu.1 hv.2.2 hu.2.2 hv.2.1 hu.2.1 r ct t₀ t ht₀ htt hr4 hct4 hSwap χ Lχ₂ Lχ₃ hL₃.le h_targetC2 h_hessian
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

-- Preserve the original standing hypotheses while exposing the checked source scope.
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
/-- Assume [an admissible anchor training and target presentation](hyp:h_anchor). The [training and target norm axioms include essential-density domination](hyp:h_normG,h_normK), with [the two norm bounds under measurable bounded first-coordinate modulation](hyp:h_normModG,h_normModK). Require [anchor density bounds](hyp:h_density) and [positive neighborhood radii and derivative constants](hyp:h_neighborhood). The nuisances satisfy [twice differentiability on admitted raw neighborhoods](hyp:h_nuisanceC2), [first and second derivative bounds](hyp:h_nuisanceBounds), [Taylor remainder estimates](hyp:h_remainder), and [control of first-derivative changes](hyp:h_change). The target has [two derivatives](hyp:h_targetC2) with [bounded Hessian and Hessian variation](hyp:h_hessian). Assume [order-ten nondegeneracy of the first-coordinate reference](hyp:h_nontrivial), [a convex integrable raw slice class](hyp:h_convex), and [conditional-slice dependence of the nuisance classes and values](hyp:h_slice). Use [linear moment maps and their Riesz and score representations](hyp:h_riesz), [integrability of the moment, score and cross-law score products](hyp:h_integrable), [the integrated target-slice formula](hyp:h_representation), and [differentiation under the slice integral](hyp:h_dominated). Require [the centered feasible direction tuple](hyp:h_directions), [modulated two-step feasible rectangles](hyp:h_rectangle), [nonzero mixed target curvatures](hyp:h_mixed), and [a feasible parametric direction with nonzero target derivative](hyp:h_parametric). The [nuisance maps are measurable selected L2 versions](hyp:h_owner). Finally, [the quantile lies strictly between one half and one](hyp:h_quantile), [the floor constant is positive](hyp:h_floorConstant), and [the named directions obey law-level modulation closure](hyp:h_modulation). Assume [the diagonal target Hessian along e0 is nonzero](hyp:hpure). Then [one positive amplitude cap works for every supplied paired partition satisfying exactly the five displayed balances, every nonnegative regression radius and every sign vector](goal). The cap precedes the partition, radius and signs. For the sign-modulated normalized e0 alternative at the prescribed capped amplitude t, the curvature-oriented target gap is at least the absolute diagonal curvature times t squared divided by four. The balances concern the anchor training density, its direction density, the anchor target density, its direction density and the first target-slice derivative. -/
lemma Case2QuadraticGap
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
    :
    let d := normalizedRawDirection μ₁ μ₂ μW normG normK e₀
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ m : ℕ, ∀ hm : 0 < m,
      ∀ B : Fin m × Bool → Set Z₁, ∀ hB : Definitions.IsPairedPartition B,
      (∀ f ∈ ({p Phat, d.1} : Set (((Z₁ × Z₂) × W) → ℝ)), ∀ j,
        (∫ o in {o | o.1.1 ∈ B j}, f o ∂(μ₁.prod μ₂).prod μW) =
          ((2 * m : ℕ) : ℝ)⁻¹ * ∫ o, f o ∂(μ₁.prod μ₂).prod μW) →
      (∀ f ∈ ({q Qhat, d.2} : Set ((Z₁ × Z₂) → ℝ)), ∀ j,
        (∫ z in {z | z.1 ∈ B j}, f z ∂μ₁.prod μ₂) =
          ((2 * m : ℕ) : ℝ)⁻¹ * ∫ z, f z ∂μ₁.prod μ₂) →
      (∀ j, (∫ z₁ in B j, sliceTargetFirst Φ (p Phat) (q Qhat) d z₁ ∂μ₁) =
        ((2 * m : ℕ) : ℝ)⁻¹ * ∫ z₁, sliceTargetFirst Φ (p Phat) (q Qhat) d z₁ ∂μ₁) →
      ∀ εγ : ℝ≥0, ∀ signs : Fin m → Bool,
        let ψ := Definitions.GeneralPairedBump m hm B hB signs
        let t := min ((εγ : ℝ) / (8 * (L₁ + L₂ + 1))) t₀
        let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat d d ψ t 0
        Real.sign I * (χ PQ.1 PQ.2 - χ Phat Qhat) ≥ |I| *t ^ 2 / 4  := by
  exact Papers.GeneralFunctional.PartitionGapScopeComponents.case2_gap_any_partition_without_invariance
    (Z₁ := Z₁) (Z₂ := Z₂) (W := W) (μ₁ := μ₁)
    (μ₂ := μ₂) (μW := μW) (M := M) (p := p)
    (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat)
    (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass)
    (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ)
    (valueα := valueα) (Φ := Φ) (d₀ := d₀) (d₁ := d₁)
    (e₀ := e₀) (e₁ := e₁) (dc := dc) (r := r)
    (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂)
    (Lχ₃ := Lχ₃) (b₀ := b₀) (b₁ := b₁) (cmin := cmin)
    (ξ := ξ) (h_anchor := h_anchor) (h_normG := h_normG) (h_normK := h_normK)
    (h_normModG := h_normModG) (h_normModK := h_normModK) (h_density := h_density) (h_neighborhood := h_neighborhood)
    (h_nuisanceC2 := h_nuisanceC2) (h_nuisanceBounds := h_nuisanceBounds) (h_remainder := h_remainder) (h_change := h_change)
    (h_targetC2 := h_targetC2) (h_hessian := h_hessian) (h_nontrivial := h_nontrivial) (h_convex := h_convex)
    (h_slice := h_slice) (h_riesz := h_riesz) (h_integrable := h_integrable) (h_representation := h_representation)
    (h_dominated := h_dominated) (h_directions := h_directions) (h_rectangle := h_rectangle) (h_mixed := h_mixed)
    (h_parametric := h_parametric) (h_owner := h_owner) (h_quantile := h_quantile) (h_floorConstant := h_floorConstant)
    (h_modulation := h_modulation) (hpure := hpure)

end Papers.GeneralFunctional
