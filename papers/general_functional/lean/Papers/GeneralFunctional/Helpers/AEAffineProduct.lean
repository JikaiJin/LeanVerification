module

public import Papers.GeneralFunctional.Helpers.AEAffineGeometry
public import Papers.GeneralFunctional.AlignmentV2NaturalOverviewComponents

/-! Source affine lower-bound proofs with almost-everywhere nuisance versions.
The original target identities, balances, radii and rate arguments are retained. -/

@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.AEAffineProduct
open RieszExtensionTargetBackend

section Port0

open Filter
open scoped NNReal Topology
open RawCommonVersionsProposal Case1FeasibilityComponents Case1GapComponents Case1RiskComponents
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


omit [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW] in
set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- With [the admitted anchor and bounded density](hyp:h_anchor,h_density),
[direction norm and modulation laws](hyp:h_normG,h_normK,h_normModG,h_normModK),
[positive local constants and nuisance controls](hyp:h_neighborhood,h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change),
[target derivatives and Hessian bounds](hyp:h_targetC2,h_hessian),
[the nontrivial slicing, convex slices and nuisance slice dependence](hyp:h_nontrivial,h_convex,h_slice),
[the same target's slice identity and dominated derivatives](hyp:h_representation,h_dominated),
[finite feasible directions, invariant versions and actual rectangles](hyp:h_directions,h_invariant,h_rectangle),
[nonzero mixed and parametric derivatives](hyp:h_mixed,h_parametric),
[the selected-version owner](hyp:h_owner), [the quantile and positive floor](hyp:h_quantile,h_floorConstant),
[modulation feasibility](hyp:h_modulation), [a positive cap in the original budgets](hyp:a₀,ha₀,hcap),
[vanishing ordered nuisance radii](hyp:εγ,εα,hvanish,horder),
[positive paired partitions and their balances](hyp:m,hm,B,hB,hpartition),
[the curvature-dependent cap](hyp:hbalance), and
[the actual auxiliary-invariant axes' affine value identities](hyp:hAxisAffine),
[prove the original eventual Case2 product-amplitude target separation for every sign vector](goal).
This is an internal analytic composition; the source weighted-intercept backend
must derive the affine identities before a public source theorem is instantiated. -/
lemma anchor_case2_affine_gap_of_axis_affine_forχ
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat p0 q0)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat p0 q0 b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model p0 q0
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat p0 q0 normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat p0 q0
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat p0 q0 normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model p0 q0 normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model p0 q0 normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model p0 q0 normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) p0 q0 valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat p0 q0
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : AENuisanceVersions.RawOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)))
    (horder : Assumptions.Case1RadiusOrder εα εγ)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW p0 q0 Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    (hAxisAffine : ∀ N (signs : Fin (m N) → Bool),
      let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
      let u := modulateRaw ψ dd.1
      ∃ A B : ℝ, ∀ t : ℝ, |t| ≤ a₀ →
        χ (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) t)
          (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) t) = A * t + B)
    : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ signs : Fin (m N) → Bool,
      let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
      let ab := Definitions.Case1Scales (εα N) (εγ N) L₁ L₂ Lχ₂ I a₀
      let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2
      χ PQ.1 PQ.2 - χ Phat Qhat ≥ I * ab.1 * ab.2 / 4 := by
  classical
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hLχ₂ : 0 < Lχ₂ := h_neighborhood.2.2.2.2.1
  have hLχ₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  have hcaps : a₀ ≤ 1 ∧ a₀ ≤ r/4 ∧ a₀ ≤ b₀/4 ∧ a₀ ≤ ct/4 := by simpa only [le_min_iff] using hcap
  have hr4 : 4*a₀ ≤ r := by linarith [hcaps.2.1]
  have hct4 : 4*a₀ ≤ ct := by linarith [hcaps.2.2.2]
  have hI : 0 < I := by
    have hd : 0 < 16*(Lχ₃+1) := by positivity
    have hh := (lt_div_iff₀ hd).mp (lt_of_lt_of_le ha₀ hbalance)
    simpa only [zero_mul] using hh
  have hd₀ := h_directions.2 e₀ (by simp)
  have hd₁ := h_directions.2 e₁ (by simp)
  have hdd := oriented_finite_and_norm μ₁ μ₂ μW normG normK h_normG h_normK Phat Qhat χ e₀ e₁ hd₀.1 hd₁.1
  have hn₀ := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.1 hdd.1 hdd.2.2.1
  have hn₁ := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.2 hdd.2.1 hdd.2.2.2
  have hc₀ : RawCentered μ₁ μ₂ μW e₀ := ⟨hd₀.2.density.1,hd₀.2.density.2.1⟩
  have hc₁ : RawCentered μ₁ μ₂ μW e₁ := ⟨hd₁.2.density.1,hd₁.2.density.2.1⟩
  have hcd₀ : RawCentered μ₁ μ₂ μW dd.1 := raw_centered_scale μ₁ μ₂ μW e₀ _ hc₀
  have hcd₁ : RawCentered μ₁ μ₂ μW dd.2 := raw_centered_scale μ₁ μ₂ μW _ _ (raw_centered_scale μ₁ μ₂ μW e₁ _ hc₁)
  have hConstRect := oriented_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK χ e₀ e₁ (fun _ => 1) ct
    (h_rectangle (fun _ => 1) measurable_const (fun _ => by norm_num)).2
    (by simpa only [modulateRaw_one] using And.intro hcd₀ hcd₁) hI
  simp only [modulateRaw_one] at hConstRect
  have hConstDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK dd.1 dd.2 hdd.1 hdd.2.1 hn₀ hn₁
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hConstRect
  have hp00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity p0 d.1 e.1 0 0=p0 := by
    funext x; simp [Definitions.twoParameterDensity]
  have hq00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity q0 d.2 e.2 0 0=q0 := by
    funext x; simp [Definitions.twoParameterDensity]
  rw [hp00,hq00] at hConstDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hConstDom
  have hMixedOriginal := target_second_as_slice_integral_forχ μ₁ μ₂ μW M model p0 q0 normG normK r χ Φ
    h_representation h_dominated Phat Qhat p0 q0 dd.1 dd.2 hConstDom.1 hConstDom.2.1 hConstDom.2.2.1 hConstDom.2.2.2
  refine ⟨0,?_⟩
  intro N _hN signs
  let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
  let u₀ := modulateRaw ψ dd.1
  let u₁ := modulateRaw ψ dd.2
  let ab := Definitions.Case1Scales (εα N) (εγ N) L₁ L₂ Lχ₂ I a₀
  let a := ab.1
  let b := ab.2
  have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable (hm N) (B N) (hB N) signs
  have hbψ (z : Z₁) : |ψ z| ≤ 1 := by
    have hh := PairedBumpComponents.bump_square_one (hm N) (B N) (hB N) signs z
    change ψ z^2=1 at hh
    nlinarith [sq_abs (ψ z),abs_nonneg (ψ z)]
  have hu₀ := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK dd.1 hdd.1 hdd.2.2.1 ψ hmψ hbψ
  have hu₁ := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK dd.2 hdd.2.1 hdd.2.2.2 ψ hmψ hbψ
  have hRect := (case1_selected_rectangle μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK χ e₀ e₁ ct Lχ₃ a₀
    hLχ₃ ha₀ hbalance (fun ψ hm hb => (h_rectangle ψ hm hb).2) Φ (hm N) (B N) (hB N) (hpartition N) signs).2
  have hDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hRect
  rw [hp00,hq00] at hDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hDom
  have hSwap := presented_rectangle_swap μ₁ μ₂ μW M model Phat Qhat p0 q0 u₀ u₁ ct hRect
  have hSwapDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK u₁ u₀ hu₁.1 hu₀.1 hu₁.2.2 hu₀.2.2
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hSwap
  rw [hp00,hq00] at hSwapDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hSwapDom
  have hPart : Assumptions.Case1SelectedPartition μ₁ μ₂ μW p0 q0 Φ dd.1 dd.2 (B N) := hpartition N
  have hv₀ := hPart.2.2.2.2 dd.1 (by simp)
  have hv₁ := hPart.2.2.2.2 dd.2 (by simp)
  have hFirst₀ : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u₀=0 := by
    rw [target_first_as_slice_integral_forχ μ₁ μ₂ μW M model p0 q0 normG normK r χ Φ
      h_representation h_dominated Phat Qhat p0 q0 u₁ u₀ hSwapDom.1 hSwapDom.2.1 hSwapDom.2.2.1 hSwapDom.2.2.2]
    exact paired_slice_first_integral_zero μ₁ Φ p0 q0 dd.1 (hm N) (B N) (hB N) signs hv₀.1 hv₀.2
  have hFirst₁ : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u₁=0 := by
    rw [target_first_as_slice_integral_forχ μ₁ μ₂ μW M model p0 q0 normG normK r χ Φ
      h_representation h_dominated Phat Qhat p0 q0 u₀ u₁ hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2]
    exact paired_slice_first_integral_zero μ₁ Φ p0 q0 dd.2 (hm N) (B N) (hB N) signs hv₁.1 hv₁.2
  have hMixed : targetSecondRaw μ₁ μ₂ μW Phat Qhat χ u₀ u₁=I := by
    rw [target_second_as_slice_integral_forχ μ₁ μ₂ μW M model p0 q0 normG normK r χ Φ
      h_representation h_dominated Phat Qhat p0 q0 u₀ u₁ hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2]
    change (∫ z, sliceTargetSecond Φ p0 q0 (modulateRaw ψ dd.1) (modulateRaw ψ dd.2) z ∂μ₁)=I
    simp_rw [slice_second_modulation]
    have hsq (z : Z₁) : ψ z^2=1 := PairedBumpComponents.bump_square_one (hm N) (B N) (hB N) signs z
    simp_rw [hsq,one_mul]
    exact hMixedOriginal.symm
  let G := ((μ₁.prod μ₂).prod μW).withDensityᵥ u₀.1
  let H := (μ₁.prod μ₂).withDensityᵥ u₀.2
  have hDerivAxis : HasDerivAt (fun t => χ (signedPathLaw Phat G t) (signedPathLaw Qhat H t)) 0 0 := by
    have hh := (h_targetC2 Phat Qhat p0 q0 hDom.1).1 u₀ hDom.2.1
    simpa only [hFirst₀] using hh
  have hAxis : ∀ t : ℝ, |t| ≤ a₀ →
      χ (signedPathLaw Phat G t) (signedPathLaw Qhat H t) = χ Phat Qhat := by
    obtain ⟨A,B,hAffine⟩ := hAxisAffine N signs
    change ∀ t : ℝ, |t| ≤ a₀ →
      χ (signedPathLaw Phat G t) (signedPathLaw Qhat H t) = A * t + B at hAffine
    have hAtZero := hAffine 0 (by simpa using ha₀.le)
    simp only [signedPathLaw_time_zero,mul_zero,zero_add] at hAtZero
    have hLocal : (fun t => χ (signedPathLaw Phat G t) (signedPathLaw Qhat H t))
        =ᶠ[𝓝 0] (fun t => A * t + B) := by
      filter_upwards [Ioo_mem_nhds (show -a₀ < (0 : ℝ) by linarith) ha₀] with t ht
      exact hAffine t (abs_lt.mpr ht).le
    have hAffineDerivative : HasDerivAt (fun t : ℝ => A * t + B) A 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul A).add_const B
    have hA : A = 0 := (hAffineDerivative.congr_of_eventuallyEq hLocal).unique hDerivAxis
    intro t ht
    rw [hAffine t ht,hA,zero_mul,zero_add]
    exact hAtZero.symm
  have hSc := scale_bounds (εα N) (εγ N) L₁ L₂ Lχ₂ I a₀ hL₁ hL₂ hLχ₂ hI ha₀
  have ha : 0 ≤ a := hSc.1
  have hb : 0 ≤ b := hSc.2.1
  have haa : a ≤ a₀ := hSc.2.2.2.1
  have hbb : b ≤ a₀ := hSc.2.2.1.trans haa
  let F := fun s t => χ
    (signedTwoParameterLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u₀.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ u₁.1) s t)
    (signedTwoParameterLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u₀.2) ((μ₁.prod μ₂).withDensityᵥ u₁.2) s t)
  let J := fun s t => targetSecondRaw μ₁ μ₂ μW
    (signedTwoParameterLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u₀.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ u₁.1) s t)
    (signedTwoParameterLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u₀.2) ((μ₁.prod μ₂).withDensityᵥ u₁.2) s t) χ u₀ u₁
  have hPartial (s t : ℝ) (hs : s ∈ Set.Icc 0 a) (ht : t ∈ Set.Icc 0 b) := actual_target_partial_derivatives μ₁ μ₂ μW M model Phat Qhat p0 q0
    normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2 r ct a₀ s t ha₀
    (by rw [abs_of_nonneg hs.1]; exact hs.2.trans haa) (by rw [abs_of_nonneg ht.1]; exact ht.2.trans hbb) hr4 hct4 hRect χ h_targetC2
  have hCurv (s : ℝ) (hs : s ∈ Set.Icc 0 a) (t : ℝ) (ht : t ∈ Set.Icc 0 b) : I-2*Lχ₃*a₀ ≤ J s t := by
    have hh := actual_hessian_variation μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2
      hu₀.2.1 hu₁.2.1 r ct a₀ s t ha₀ hs.1 ht.1 (hs.2.trans haa) (ht.2.trans hbb) hr4 hct4 hRect χ Lχ₂ Lχ₃ hLχ₃.le h_hessian
    rw [hMixed] at hh
    have hLow := (abs_le.mp hh).1
    change -(Lχ₃*(s+t)) ≤ J s t-I at hLow
    nlinarith [mul_nonneg hLχ₃.le (show 0 ≤ 2*a₀-(s+t) by linarith [hs.2,ht.2])]
  have hF00 : F 0 0=χ Phat Qhat := by simp only [F,signedTwoParameterLaw,signedPathLaw_time_zero]
  have hFaxis : F a 0=F 0 0 := by
    rw [hF00]
    simpa only [F,signedTwoParameterLaw,signedPathLaw_time_zero] using hAxis a (by rw [abs_of_nonneg ha]; exact haa)
  have hError := actual_axis_quadratic_error μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2
    hu₁.2.1 r ct a₀ b ha₀ hb hbb hr4 hct4 hRect χ Lχ₂ Lχ₃ hLχ₂.le h_targetC2 h_hessian hFirst₁
  have hErrLower : -(Lχ₂*b^2) ≤ F 0 b-F 0 0 := by
    simpa only [F,signedTwoParameterLaw,signedPathLaw_time_zero] using (abs_le.mp hError).1
  have hSmall := case1_separation_scale_bounds (εα N) (εγ N) L₁ L₂ Lχ₂ Lχ₃ I a₀ hL₁ hL₂ hLχ₂ hLχ₃.le hI ha₀ hbalance
  have hSep := separation_of_rectangle F (fun s t => deriv (F s) t) J a b I Lχ₂ Lχ₃ a₀ ha hb hI.le
    (fun s hs t ht => (hPartial s t hs ht).1.differentiableAt.hasDerivAt)
    (fun t ht s hs => (hPartial s t hs ht).2) hCurv hFaxis hErrLower hSmall.2.2.1 hSmall.2.2.2
  rw [hF00] at hSep
  exact hSep

end Port0

section Port1

open Filter
open scoped NNReal Topology
open RawCommonVersionsProposal Case1RiskComponents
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


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- Under [the represented anchor and density bounds](hyp:h_anchor,h_density),
[direction norms and modulation controls](hyp:h_normG,h_normK,h_normModG,h_normModK),
[positive local nuisance and target controls](hyp:h_neighborhood,h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change,h_targetC2,h_hessian),
[nontrivial slicing, convex slices and nuisance slice dependence](hyp:h_nontrivial,h_convex,h_slice),
[the same target's slice identity and dominated derivatives](hyp:h_representation,h_dominated),
[finite feasible directions, invariant versions and actual rectangles](hyp:h_directions,h_invariant,h_rectangle),
[nonzero mixed and parametric derivatives](hyp:h_mixed,h_parametric),
[the selected-version owner](hyp:h_owner), [the quantile and positive floor](hyp:h_quantile,h_floorConstant),
[modulation closure](hyp:h_modulation), and
[actual full-cap auxiliary-invariant-axis affine values](hyp:hAxisAffine),
[construct the original eventual mixed-Case2 product minimax lower rate](goal).
The partitions, hard laws, gap, Hellinger bound and zero-radius branches are
proved within the unchanged candidate class; no statistical rate is assumed. -/
lemma anchor_case2_affine_product_risk_of_axis_affine_forχ
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p0) (q0))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p0) (q0) b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p0) (q0)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p0) (q0) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p0) (q0)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p0) (q0) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p0) (q0) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p0) (q0) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p0) (q0) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) (p0) (q0) valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p0) (q0)
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : AENuisanceVersions.RawOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)

    (hAxisAffine : ∀ a₀ : ℝ, 0 < a₀ →
      a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))) →
      ∀ (m : ℕ) (hm : 0 < m) (B : Fin m × Bool → Set Z₁)
        (hB : Definitions.IsPairedPartition B),
      let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW p0 q0 Φ dd.1 dd.2 B →
      ∀ signs : Fin m → Bool,
        let ψ := Definitions.GeneralPairedBump m hm B hB signs
        let u := modulateRaw ψ dd.1
        ∃ A B : ℝ, ∀ t : ℝ, |t| ≤ a₀ →
          χ (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) t)
            (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) t) = A * t + B)
    : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα →
      Assumptions.Case1RadiusOrder εα εγ →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ))) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (LateOwnerSpaceCandidate.normFittedClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  classical
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
  have hI : 0 < I := oriented_mixed_positive μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁ h_mixed.2
  have hr : 0 < r := h_neighborhood.1
  have hct : 0 < ct := h_neighborhood.2.1
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hLχ₂ : 0 < Lχ₂ := h_neighborhood.2.2.2.2.1
  have hLχ₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  have hb₀ : 0 < b₀ := h_density.2.2.1
  let a₀ := min 1 (min (r/4) (min (b₀/4) (min (ct/4) (I/(16*(Lχ₃+1))))))
  have ha₀ : 0 < a₀ := lt_min (by norm_num) (lt_min (div_pos hr (by norm_num))
    (lt_min (div_pos hb₀ (by norm_num)) (lt_min (div_pos hct (by norm_num)) (div_pos hI (by positivity)))))
  have ha01 : a₀ ≤ 1 := min_le_left _ _
  have ha0r : a₀ ≤ r/4 := (min_le_right _ _).trans (min_le_left _ _)
  have ha0b : a₀ ≤ b₀/4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha0ct : a₀ ≤ ct/4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hbalance : a₀ ≤ I/(16*(Lχ₃+1)) := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hcap : a₀ ≤ min 1 (min (r/4) (min (b₀/4) (ct/4))) := le_min ha01 (le_min ha0r (le_min ha0b ha0ct))
  have hr4 : 4*a₀ ≤ r := by linarith
  have hct4 : 4*a₀ ≤ ct := by linarith
  have hd₀ := h_directions.2 e₀ (by simp)
  have hd₁ := h_directions.2 e₁ (by simp)
  have hdd := Case1FeasibilityComponents.oriented_finite_and_norm μ₁ μ₂ μW normG normK h_normG h_normK Phat Qhat χ e₀ e₁ hd₀.1 hd₁.1
  have hn₀ := Case1FeasibilityComponents.finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.1 hdd.1 hdd.2.2.1
  have hn₁ := Case1FeasibilityComponents.finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.2 hdd.2.1 hdd.2.2.2
  have hc₀ : RawCentered μ₁ μ₂ μW e₀ := ⟨hd₀.2.density.1,hd₀.2.density.2.1⟩
  have hc₁ : RawCentered μ₁ μ₂ μW e₁ := ⟨hd₁.2.density.1,hd₁.2.density.2.1⟩
  have hcd₀ : RawCentered μ₁ μ₂ μW dd.1 := Case1GapComponents.raw_centered_scale μ₁ μ₂ μW e₀ _ hc₀
  have hcd₁ : RawCentered μ₁ μ₂ μW dd.2 := Case1GapComponents.raw_centered_scale μ₁ μ₂ μW _ _ (Case1GapComponents.raw_centered_scale μ₁ μ₂ μW e₁ _ hc₁)
  have hRect := Case1FeasibilityComponents.oriented_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat (p0) (q0) normG normK χ e₀ e₁ (fun _ => 1) ct
    (h_rectangle (fun _ => 1) measurable_const (fun _ => by norm_num)).2
    (by simpa only [Case1GapComponents.modulateRaw_one] using And.intro hcd₀ hcd₁) hI
  simp only [Case1GapComponents.modulateRaw_one] at hRect
  have hDom := Case1GapComponents.actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p0) (q0) normG normK dd.1 dd.2 hdd.1 hdd.2.1 hn₀ hn₁
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hRect
  have hp00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity (p0) d.1 e.1 0 0=p0 := by funext x; simp [Definitions.twoParameterDensity]
  have hq00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity (q0) d.2 e.2 0 0=q0 := by funext x; simp [Definitions.twoParameterDensity]
  rw [hp00,hq00] at hDom
  simp only [signedTwoParameterLaw,Case1GapComponents.signedPathLaw_time_zero] at hDom
  have hSwap := Case1FeasibilityComponents.presented_rectangle_swap μ₁ μ₂ μW M model Phat Qhat (p0) (q0) dd.1 dd.2 ct hRect
  have hSwapDom := Case1GapComponents.actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p0) (q0) normG normK dd.2 dd.1 hdd.2.1 hdd.1 hn₁ hn₀
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hSwap
  rw [hp00,hq00] at hSwapDom
  simp only [signedTwoParameterLaw,Case1GapComponents.signedPathLaw_time_zero] at hSwapDom
  have hv₀ := slice_first_integrable_of_dominated μ₁ μ₂ μW M model (p0) (q0) normG normK r Φ h_dominated
    Phat Qhat (p0) (q0) dd.2 dd.1 hSwapDom.1 hSwapDom.2.1 hSwapDom.2.2.1 hSwapDom.2.2.2
  have hv₁ := slice_first_integrable_of_dominated μ₁ μ₂ μW M model (p0) (q0) normG normK r Φ h_dominated
    Phat Qhat (p0) (q0) dd.1 dd.2 hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2
  have hpInt := DensityPresentationComponents.represented_density_integrable ((μ₁.prod μ₂).prod μW) Phat (p0) h_anchor.2.1
  have hqInt := DensityPresentationComponents.represented_density_integrable (μ₁.prod μ₂) Qhat (q0) h_anchor.2.2.1
  let k := fun N : ℕ => ⌈Real.logb 2 (max (2*(N : ℝ)) (2*Real.exp 1*(N : ℝ)^2/((2*ξ-1)^2/4)))⌉₊
  let m := fun N => 2^(k N)
  have hm : ∀ N, 0 < m N := fun N => Nat.pow_pos (by norm_num)
  have hParts : ∀ N, ∃ B : Fin (m N) × Bool → Set Z₁, Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p0) (q0) Φ dd.1 dd.2 B := fun N =>
    selected_partition_from_integrable_weights μ₁ μ₂ μW h_nontrivial (p0) (q0) Φ dd.1 dd.2 hpInt hqInt
      hdd.1.2.1 hdd.2.1.2.1 hdd.1.2.2.2.1 hdd.2.1.2.2.2.1 hv₀ hv₁ (k N)
  choose B hPart using hParts
  have hB : ∀ N, Definitions.IsPairedPartition (B N) := fun N => (hPart N).2.1
  have hsize : ∀ N, ∀ hN : 0 < N, m N=(Definitions.TestingParameters N hN ξ h_quantile).2.1 := by intro N hN; rfl
  obtain ⟨K,hK,hScale⟩ := case1_scale_product_rate L₁ L₂ Lχ₂ I a₀ hL₁ hL₂ hLχ₂ hI ha₀
  let Cnp := I*K/8
  have hCnp : 0 < Cnp := div_pos (mul_pos hI hK) (by norm_num)
  refine ⟨Cnp,hCnp,?_⟩
  intro εγ εα hReg hOrder
  have hVanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) := ⟨hReg.2.1,hReg.2.2.1⟩
  obtain ⟨Nprod,hProd⟩ := hScale εα εγ hReg.2.1 hOrder
  obtain ⟨Nf,hFeas⟩ := AEAffineGeometry.anchor_case2_affine_feasible_forχ
    (χ := χ)
    (p0 := p0) (q0 := q0)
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
    (h_dominated := h_dominated)
    (h_directions := h_directions)
    (h_invariant := h_invariant)
    (h_rectangle := h_rectangle)
    (h_mixed := h_mixed)
    (h_parametric := h_parametric)
    (h_owner := h_owner)
    (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant)
    (h_modulation := h_modulation)
    (a₀ := a₀) (ha₀ := ha₀) (hcap := hcap) (εγ := εγ) (εα := εα) (hvanish := hVanish) (horder := hOrder)
    (m := m) (hm := hm) (B := B) (hB := hB) (hpartition := hPart) (hbalance := hbalance)
  obtain ⟨Nh,hHell⟩ := AEAffineGeometry.anchor_case2_affine_hellinger_forχ
    (χ := χ)
    (p0 := p0) (q0 := q0)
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
    (h_dominated := h_dominated)
    (h_directions := h_directions)
    (h_invariant := h_invariant)
    (h_rectangle := h_rectangle)
    (h_mixed := h_mixed)
    (h_parametric := h_parametric)
    (h_owner := h_owner)
    (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant)
    (h_modulation := h_modulation)
    (a₀ := a₀) (ha₀ := ha₀) (hcap := hcap) (εγ := εγ) (εα := εα) (hvanish := hVanish) (horder := hOrder)
    (m := m) (hm := hm) (B := B) (hB := hB) (hpartition := hPart) (hbalance := hbalance) (hsize := hsize)
  obtain ⟨Ng,hGap⟩ := anchor_case2_affine_gap_of_axis_affine_forχ
    (χ := χ)
    (p0 := p0) (q0 := q0)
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
    (h_representation := h_representation)
    (h_dominated := h_dominated)
    (h_directions := h_directions)
    (h_invariant := h_invariant)
    (h_rectangle := h_rectangle)
    (h_mixed := h_mixed)
    (h_parametric := h_parametric)
    (h_owner := h_owner)
    (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant)
    (h_modulation := h_modulation)
    (a₀ := a₀) (ha₀ := ha₀) (hcap := hcap) (εγ := εγ) (εα := εα) (hvanish := hVanish) (horder := hOrder)
    (m := m) (hm := hm) (B := B) (hB := hB) (hpartition := hPart) (hbalance := hbalance)
    (hAxisAffine := fun N signs => hAxisAffine a₀ ha₀ hcap (m N) (hm N) (B N) (hB N)
      (hPart N) signs)
  let N₀ := max Nf (max Nh (max Ng Nprod))
  refine ⟨N₀,?_⟩
  intro N hNN hN
  have hNBounds : Nf ≤ N ∧ Nh ≤ N ∧ Ng ≤ N ∧ Nprod ≤ N := by simpa only [N₀,max_le_iff] using hNN
  let ab := Definitions.Case1Scales (εα N) (εγ N) L₁ L₂ Lχ₂ I a₀
  let alternatives := fun signs => rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2
    (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) ab.1 ab.2
  let classN := LateOwnerSpaceCandidate.normFittedClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)
  have hAnchor : (Phat,Qhat) ∈ classN :=
    AENuisanceVersions.norm_anchor_mem model γ α Phat Qhat h_anchor.1 (εγ N) (εα N)
  have hAlt : ∀ signs, alternatives signs ∈ classN := fun signs => (hFeas N hNBounds.1 signs).1
  let π : ProbabilityMeasure (Fin (m N) → Bool) := ⟨(PMF.uniformOfFintype (Fin (m N) → Bool)).toMeasure,by infer_instance⟩
  have hH : Causalean.Stat.Minimax.hellingerSqMeasure (jointSampleLaw Phat Qhat N)
      ((π : Measure (Fin (m N) → Bool)).bind (fun signs => jointSampleLaw (alternatives signs).1 (alternatives signs).2 N)) ≤ (2*ξ-1)^2/4 :=
    hHell N hNBounds.2.1 hN
  have hRiskN := cs_risk_ge_of_full_joint_mixture χ N hN ξ h_quantile classN Phat Qhat hAnchor alternatives hAlt π (I*ab.1*ab.2/8)
    (fun signs => by have hg := hGap N hNBounds.2.2.1 signs; linarith) hH
  have hProduct := hProd N hNBounds.2.2.2
  have hReal : Cnp*(εγ N : ℝ)*(εα N : ℝ) ≤ I*ab.1*ab.2/8 := by
    have hmul := mul_le_mul_of_nonneg_left hProduct (show 0 ≤ I/8 by positivity)
    calc
      _ = (I/8)*(K*(εα N : ℝ)*(εγ N : ℝ)) := by dsimp only [Cnp]; ring
      _ ≤ (I/8)*(ab.1*ab.2) := hmul
      _ = _ := by ring
  have hRiskProd := (ENNReal.ofReal_le_ofReal hReal).trans hRiskN
  simpa only [mul_assoc] using hRiskProd

end Port1

end Papers.GeneralFunctional.AEAffineProduct
