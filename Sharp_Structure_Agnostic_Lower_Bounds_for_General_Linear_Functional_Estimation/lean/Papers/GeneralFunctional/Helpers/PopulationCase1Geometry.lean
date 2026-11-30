module
public import Papers.GeneralFunctional.Helpers.Case1WeakPorts02
public import Papers.GeneralFunctional.Helpers.LawClassFrames
public import Papers.GeneralFunctional.Helpers.RadiusOrderReadings
public import Papers.GeneralFunctional.Helpers.Case1WeakPorts03

/-! Actual-law membership and literal density bounds for the Case 1 alternatives. -/
public section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.PopulationCase1Ports
open RawCommonVersionsProposal Case1FeasibilityComponents Case1GapComponents
open Current13Case1Review Case1HellingerComponents
-- @env: S3
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
  (d₀ d₁ e₀ e₁ : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ ξ : ℝ)
  (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
local notation "pChosen" => AdmissibleDensityChoices.training μ₁ μ₂ μW M
local notation "qChosen" => AdmissibleDensityChoices.target μ₁ μ₂
local notation "p" => pChosen
local notation "q" => qChosen
local notation "model" => FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling

/-- Suppose [the anchor belongs to the model](hyp:h_anchor), [the training and target sizes are direction norms](hyp:h_normG,h_normK) obeying [their respective bounds under bounded modulation](hyp:h_normModG,h_normModK), and [both directions are finite](hyp:hd₀,hd₁) with [norms at most one](hyp:hn₀,hn₁). For a [measurable multiplier](hyp:hmψ) [bounded in absolute value by one](hyp:hbψ), if [the modulated directions span a feasible law rectangle](hyp:hrect) and [both times are within its cap](hyp:ha,hb), then [the resulting law pair belongs to the model, its two literal affine densities represent its laws, and both density distances from the anchor are at most the sum of the absolute times](goal). -/
-- @node: population_case1_law_geometry
lemma population_case1_law_geometry
    (h_anchor : (Phat, Qhat) ∈ model)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) →
      ∀ g : (Z₁ × Z₂) × W → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) →
        normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1 * g o)) ≤
          ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) →
      ∀ k : Z₁ × Z₂ → ℝ, Integrable k (μ₁.prod μ₂) →
        normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
          ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (hd₀ : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d₀)
    (hd₁ : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d₁)
    (hn₀ : rawDirectionNorm μ₁ μ₂ μW normG normK d₀ ≤ 1)
    (hn₁ : rawDirectionNorm μ₁ μ₂ μW normG normK d₁ ≤ 1)
    (ψ : Z₁ → ℝ) (hmψ : Measurable ψ) (hbψ : ∀ z, |ψ z| ≤ 1)
    (hrect : LawRectangle μ₁ μ₂ μW model Phat Qhat
      (modulateRaw ψ d₀) (modulateRaw ψ d₁) ct ct)
    (a b : ℝ) (ha : |a| ≤ ct) (hb : |b| ≤ ct) :
    let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat d₀ d₁ ψ a b
    let pq := Definitions.Case1Alternatives (pChosen Phat) (qChosen Qhat) d₀ d₁ ψ a b
    PQ ∈ model ∧
      RepresentsDensity ((μ₁.prod μ₂).prod μW) PQ.1 pq.1 ∧
      RepresentsDensity (μ₁.prod μ₂) PQ.2 pq.2 ∧
      densityDistance ((μ₁.prod μ₂).prod μW) pq.1 (pChosen Phat) ≤
        ENNReal.ofReal (|a| + |b|) ∧
      densityDistance (μ₁.prod μ₂) pq.2 (qChosen Qhat) ≤
        ENNReal.ofReal (|a| + |b|) := by
  let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat d₀ d₁ ψ a b
  have hLawP := signedTwoParameterLaw_realizes Phat
    (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d₀).1)
    (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d₁).1) ct
    (fun u v hu hv => by
      obtain ⟨R,S,hR,_hS,_hMem⟩ := hrect u v hu hv
      exact ⟨R,hR⟩) a b ha hb
  have hLawQ := signedTwoParameterLaw_realizes Qhat
    ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d₀).2)
    ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d₁).2) ct
    (fun u v hu hv => by
      obtain ⟨R,S,_hR,hS,_hMem⟩ := hrect u v hu hv
      exact ⟨S,hS⟩) a b ha hb
  obtain ⟨R,S,hR,hS,hMem⟩ := hrect a b ha hb
  have hEqP : PQ.1 = R := probability_eq_of_signed _ _ (hLawP.trans hR.symm)
  have hEqQ : PQ.2 = S := probability_eq_of_signed _ _ (hLawQ.trans hS.symm)
  have hPair : PQ ∈ model := by
    change (PQ.1,PQ.2) ∈ model
    simpa only [hEqP,hEqQ] using hMem
  have hModel := AdmissibleDensityChoices.selected_model_eq_law_model μ₁ μ₂ μW M coupling
  have hSelected : ∀ P Q, (P,Q) ∈ model →
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q (pChosen P) (qChosen Q) := by
    intro P Q hPQ
    simpa only [hModel] using feasibleModel_selected_admissible μ₁ μ₂ μW M
      pChosen qChosen coupling P Q (by simpa only [hModel] using hPQ)
  have hAnchor := hSelected Phat Qhat h_anchor
  have hAlt := hSelected PQ.1 PQ.2 hPair
  have hu₀ := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK
    h_normModG h_normModK d₀ hd₀ hn₀ ψ hmψ hbψ
  have hu₁ := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK
    h_normModG h_normModK d₁ hd₁ hn₁ ψ hmψ hbψ
  refine ⟨hPair, ?_, ?_, ?_, ?_⟩
  · exact natural_case1_two_parameter_density_represents _ Phat PQ.1
      (pChosen Phat) (pChosen PQ.1) _ _ hAnchor.2.1 hAlt.2.1
      hu₀.1.1 hu₁.1.1 hu₀.1.2.1 hu₁.1.2.1 a b hLawP
  · exact natural_case1_two_parameter_density_represents _ Qhat PQ.2
      (qChosen Qhat) (qChosen PQ.2) _ _ hAnchor.2.2.1 hAlt.2.2.1
      hu₀.1.2.2.1 hu₁.1.2.2.1 hu₀.1.2.2.2.1 hu₁.1.2.2.2.1 a b hLawQ
  · exact two_parameter_distance ((μ₁.prod μ₂).prod μW) (pChosen Phat)
      (modulateRaw ψ d₀).1 (modulateRaw ψ d₁).1 hu₀.1.1 hu₁.1.1
      hu₀.2.2.1 hu₁.2.2.1 a b
  · exact two_parameter_distance (μ₁.prod μ₂) (qChosen Qhat)
      (modulateRaw ψ d₀).2 (modulateRaw ψ d₁).2 hu₀.1.2.2.1 hu₁.1.2.2.1
      hu₀.2.2.2 hu₁.2.2.2 a b

/-- Assume [model membership of the anchor](hyp:h_anchor), [valid training and target direction norms](hyp:h_normG,h_normK) with [bounded-modulation inequalities](hyp:h_normModG,h_normModK), [a regularity neighborhood](hyp:h_neighborhood), [a convex slice class](hyp:h_convex), [the four main directions](hyp:h_directions), and [their two-step law feasibility](hyp:h_rectangle). For [a positive step cap](hyp:ha₀) [bounded by one and a quarter of the regularity radius, density floor and path cap](hyp:hcap), [regression and auxiliary tolerance sequences](hyp:εγ,εα), [positive cell-pair counts](hyp:hm), [paired partitions](hyp:hB) satisfying [the selected balance conditions in the common frame](hyp:hpartition), and [a step cap small enough relative to mixed curvature and the third derivative bound](hyp:hbalance), [every index and sign choice gives model laws whose two literal density distances are at most half the regularity radius at the Case 1 scales](goal). -/
-- @node: population_case1_source_geometry
lemma population_case1_source_geometry
    (h_anchor : (Phat, Qhat) ∈ model)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat pChosen qChosen normG
      normK d₀
      d₁ e₀ e₁ ct)
    (h_rectangle : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct)
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition :
      let C := LawClassFrames.lawCommonMainLawPresentation μ₁ μ₂ μW M coupling Phat Qhat normG normK
        d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor h_directions h_rectangle
      ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ (C.e 0) (C.e 1)
        Assumptions.Case1SelectedPartition μ₁ μ₂ μW C.p0 C.q0 Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      ∀ N : ℕ, ∀ signs : Fin (m N) → Bool,
        let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
        let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
        let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2
        PQ ∈ model ∧
          densityDistance ((μ₁.prod μ₂).prod μW)
            (Definitions.Case1Alternatives (pChosen Phat) (qChosen Qhat)
              dd.1 dd.2 ψ ab.1 ab.2).1 (pChosen Phat) ≤ ENNReal.ofReal (r / 2) ∧
          densityDistance (μ₁.prod μ₂)
            (Definitions.Case1Alternatives (pChosen Phat) (qChosen Qhat)
              dd.1 dd.2 ψ ab.1 ab.2).2 (qChosen Qhat) ≤ ENNReal.ofReal (r / 2) := by
  classical
  let C := LawClassFrames.lawCommonMainLawPresentation μ₁ μ₂ μW M coupling Phat Qhat
    normG normK d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor h_directions h_rectangle
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
  let ddC := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ (C.e 0) (C.e 1)
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
  have hAE₀ : (C.e 0).1 =ᵐ[((μ₁.prod μ₂).prod μW)] d₀.1 ∧
      (C.e 0).2 =ᵐ[μ₁.prod μ₂] d₀.2 := by simpa [mainFourDirections] using C.e_ae 0
  have hAE₁ : (C.e 1).1 =ᵐ[((μ₁.prod μ₂).prod μW)] d₁.1 ∧
      (C.e 1).2 =ᵐ[μ₁.prod μ₂] d₁.2 := by simpa [mainFourDirections] using C.e_ae 1
  have hOriented := orientedCase1Directions_congr_ae μ₁ μ₂ μW normG normK Phat Qhat χ
    d₀ d₁ (C.e 0) (C.e 1) hAE₀.1 hAE₀.2 hAE₁.1 hAE₁.2
  have hdd := oriented_finite_and_norm μ₁ μ₂ μW normG normK h_normG h_normK Phat Qhat χ
    d₀ d₁ (h_directions.2 d₀ (by simp)).1 (h_directions.2 d₁ (by simp)).1
  have hcaps : a₀ ≤ 1 ∧ a₀ ≤ r/4 ∧ a₀ ≤ b₀/4 ∧ a₀ ≤ ct/4 := by
    simpa only [le_min_iff] using hcap
  have hI : 0 < I := by
    have hden : 0 < 16 * (Lχ₃ + 1) := by
      have := h_neighborhood.2.2.2.2.2
      positivity
    have hh := (lt_div_iff₀ hden).mp (lt_of_lt_of_le ha₀ hbalance)
    simpa only [zero_mul] using hh
  dsimp only
  intro N signs
  let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
  have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable (hm N) (B N) (hB N) signs
  have hbψ (z : Z₁) : |ψ z| ≤ 1 := by
    have h := PairedBumpComponents.bump_square_one (hm N) (B N) (hB N) signs z
    change ψ z ^ 2 = 1 at h
    nlinarith [sq_abs (ψ z), abs_nonneg (ψ z)]
  have hCenterC : RawCentered μ₁ μ₂ μW (modulateRaw ψ ddC.1) ∧
      RawCentered μ₁ μ₂ μW (modulateRaw ψ ddC.2) :=
    case1_partition_centered μ₁ μ₂ μW C.p0 C.q0 Φ ddC.1 ddC.2
      (hm N) (B N) (hB N) (hpartition N) signs
  have hMod₀ := modulateRaw_congr_ae μ₁ μ₂ μW dd.1 ddC.1 hOriented.1 hOriented.2.1 ψ
  have hMod₁ := modulateRaw_congr_ae μ₁ μ₂ μW dd.2 ddC.2 hOriented.2.2.1 hOriented.2.2.2 ψ
  have hCenter : RawCentered μ₁ μ₂ μW (modulateRaw ψ dd.1) ∧
      RawCentered μ₁ μ₂ μW (modulateRaw ψ dd.2) := by
    constructor
    · constructor
      · rw [← WithDensityᵥEq.congr_ae hMod₀.1]; exact hCenterC.1.1
      · rw [← WithDensityᵥEq.congr_ae hMod₀.2]; exact hCenterC.1.2
    · constructor
      · rw [← WithDensityᵥEq.congr_ae hMod₁.1]; exact hCenterC.2.1
      · rw [← WithDensityᵥEq.congr_ae hMod₁.2]; exact hCenterC.2.2
  have hRect := natural_case1_oriented_law_rectangle μ₁ μ₂ μW model Phat Qhat normG normK χ
    d₀ d₁ ψ ct (h_rectangle ψ hmψ hbψ).1 hCenter hI
  let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
  have hSc := scale_bounds (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
    h_neighborhood.2.2.1 h_neighborhood.2.2.2.1 h_neighborhood.2.2.2.2.1 hI ha₀
  have ha : |ab.1| ≤ ct := by rw [abs_of_nonneg hSc.1]; linarith [hSc.2.2.2.1,hcaps.2.2.2]
  have hb : |ab.2| ≤ ct := by
    rw [abs_of_nonneg hSc.2.1]
    linarith [hSc.2.2.1,hSc.2.2.2.1,hcaps.2.2.2]
  have hGeom := population_case1_law_geometry μ₁ μ₂ μW M coupling Phat Qhat normG normK
    dd.1 dd.2 ct h_anchor h_normG h_normK h_normModG h_normModK
    hdd.1 hdd.2.1 hdd.2.2.1 hdd.2.2.2 ψ hmψ hbψ hRect ab.1 ab.2 ha hb
  have hDistance : ENNReal.ofReal (|ab.1| + |ab.2|) ≤ ENNReal.ofReal (r/2) := by
    apply ENNReal.ofReal_le_ofReal
    rw [abs_of_nonneg hSc.1, abs_of_nonneg hSc.2.1]
    linarith [hSc.2.2.2.2.2.2,hcaps.2.1]
  exact ⟨hGeom.1,hGeom.2.2.2.1.trans hDistance,hGeom.2.2.2.2.trans hDistance⟩

end Papers.GeneralFunctional.PopulationCase1Ports
