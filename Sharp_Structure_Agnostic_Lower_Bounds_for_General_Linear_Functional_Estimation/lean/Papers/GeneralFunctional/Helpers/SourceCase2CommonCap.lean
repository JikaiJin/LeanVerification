module
public import Papers.GeneralFunctional.Helpers.SourceCase2LawData

/-! Source Case 2 common caps and their proved availability. -/
@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.SourceCase2CommonCap
open Papers.GeneralFunctional.SourceCase2LawData
open RawCommonVersionsProposal Case1FeasibilityComponents Case1GapComponents
open FixedKernelLowerRebased.PartitionGapScopeComponents.SignPresentation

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
  (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
  (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
  (d₀ d₁ e₀ e₁ : RawDirection (Z₁ × Z₂) W) (ct : ℝ)
local notation "pChosen" => AdmissibleDensityChoices.training μ₁ μ₂ μW M
local notation "qChosen" => AdmissibleDensityChoices.target μ₁ μ₂
local notation "model" => FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling

omit [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW] in
/-- For [the references](hyp:μ₁,μ₂,μW), [a model and anchor](hyp:lawsModel,P₀,Q₀),
[the normalized direction](hyp:D), [source radii](hyp:r,b₀,ct), and [the proposed cap](hyp:t₀),
[a common cap](goal) is positive, obeys all numeric reductions, and admits
all centered bounded modulations on its whole interval. -/
def CommonCap
    (lawsModel : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P₀ : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q₀ : ProbabilityMeasure (Z₁ × Z₂))
    (D : RawDirection (Z₁ × Z₂) W) (r b₀ ct t₀ : ℝ) : Prop :=
  0 < t₀ ∧ t₀ ≤ 1 ∧ t₀ ≤ r / 4 ∧ t₀ ≤ b₀ / 4 ∧ t₀ ≤ ct / 4 ∧
    ModulationAtRadius μ₁ μ₂ μW lawsModel P₀ Q₀ D t₀

omit [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW] in
/-- Given [a regularity radius and a density-bound radius](hyp:r,b₀) that are
[positive](hyp:hr,hb₀), [a positive source time cap](hyp:hct), and
[feasible paths for all centered bounded modulations of the original direction](hyp:hModulation),
[there exists a positive common time cap, at most one and at most one quarter of each source radius and time cap, on which every such modulation of the normalized direction is feasible](goal). -/
-- keep: Earlier fixed-direction common-cap existence endpoint retained alongside
-- later source-cap interfaces.
lemma exists_commonCap
    (r b₀ : ℝ) (hr : 0 < r) (hb₀ : 0 < b₀) (hct : 0 < ct)
    (hModulation : Assumptions.Z1ModulationPath μ₁ μ₂ μW model Phat Qhat e₀.1 e₀.2) :
    ∃ t₀, CommonCap μ₁ μ₂ μW model Phat Qhat
      (normalizedRawDirection μ₁ μ₂ μW normG normK e₀) r b₀ ct t₀ := by
  obtain ⟨a, ha⟩ := modulation_at_radius_of_standing_path
    μ₁ μ₂ μW model Phat Qhat e₀ hModulation
  let c := (max 1 (rawDirectionNorm μ₁ μ₂ μW normG normK e₀))⁻¹
  have hc : |c| ≤ 1 := by
    rw [abs_of_pos (normalization_factor μ₁ μ₂ μW normG normK e₀).1]
    exact (normalization_factor μ₁ μ₂ μW normG normK e₀).2
  have hD : ModulationAtRadius μ₁ μ₂ μW model Phat Qhat
      (normalizedRawDirection μ₁ μ₂ μW normG normK e₀) a :=
    modulation_radius_preserved_by_small_scaling μ₁ μ₂ μW model Phat Qhat e₀ a c hc ha
  let t₀ := min 1 (min (r / 4) (min (b₀ / 4) (min (ct / 4) a)))
  have ht : 0 < t₀ := by
    dsimp [t₀]
    exact lt_min (by norm_num) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) ha.1)))
  have h₁ : t₀ ≤ min (r / 4) (min (b₀ / 4) (min (ct / 4) a)) := min_le_right _ _
  have h₂ : t₀ ≤ min (b₀ / 4) (min (ct / 4) a) := h₁.trans (min_le_right _ _)
  have h₃ : t₀ ≤ min (ct / 4) a := h₂.trans (min_le_right _ _)
  have h₄ : t₀ ≤ a := h₃.trans (min_le_right _ _)
  refine ⟨t₀, ht, min_le_left _ _, h₁.trans (min_le_left _ _),
    h₂.trans (min_le_left _ _), h₃.trans (min_le_left _ _), ht, ?_⟩
  intro ψ hψm hψb hcenter t htime
  exact hD.2 ψ hψm hψb hcenter t (htime.trans h₄)

omit [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW] in
/-- For [coordinate and outcome references, a raw slice class and its coupling](hyp:μ₁,μ₂,μW,M,coupling), [fixed anchor laws](hyp:Phat,Qhat), [the actual target and its slice integrand](hyp:χ,Φ), and [the four original directions and common time cap](hyp:d₀,d₁,e₀,e₁,ct), assume [full-law anchor membership](hyp:h_anchor), [convex slices](hyp:hM), [direction gauges and their axioms](hyp:normG,normK,hG,hK), [finite source directions and law rectangles](hyp:hDirs,hLaw), [nonzero source diagonal curvature](hyp:hpure). Choose [nonnegative derivative constants](hyp:L₁,L₂,hL₁,hL₂), [the source neighborhood and lower density radii](hyp:r,b₀), and [a positive common cap satisfying the source geometric reductions and centered modulation feasibility](hyp:t₀,ht₀,hcap) before [nonnegative regression radii](hyp:εγ) and [positive paired partitions](hyp:m,hm,B,hB) satisfying [the two training, two target and one slice balances](hyp:hTraining,hTarget,hSlice). [The definition constructs the original Case2 laws at the clipped step and retains their common-frame, curvature, balance and actual signed-law identities](goal). -/
-- @node: def:case2-alternatives
noncomputable def SourceCase2AlternativesCommonCap
    (h_anchor : (Phat,Qhat) ∈ model) (hM : Convex ℝ M)
    (hG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (hDirs : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat pChosen qChosen
      normG normK d₀ d₁ e₀ e₁ ct)
    (hLaw : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct)
    (hpure : Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀)
    (L₁ L₂ : ℝ) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (r : ℝ) -- @realizes r(neighborhood radius; positive by ht₀ and hcap)
    (b₀ : ℝ) -- @realizes b_0(lower density bound; positive by ht₀ and hcap)
    (t₀ : ℝ) (ht₀ : 0 < t₀) -- @realizes t_0(positive common cap)
    (hcap : CommonCap μ₁ μ₂ μW model Phat Qhat
      (normalizedRawDirection μ₁ μ₂ μW normG normK e₀) r b₀ ct t₀)
    (εγ : ℕ → ℝ≥0) (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hTraining :
      let C := LawClassFrames.lawCommonMainLawPresentation μ₁ μ₂ μW M coupling Phat Qhat
        normG normK d₀ d₁ e₀ e₁ ct hM h_anchor hDirs hLaw
      let d := normalizedRawDirection μ₁ μ₂ μW normG normK (C.e 2)
      ∀ N, ∀ f ∈ ({C.p0,d.1} : Set (((Z₁ × Z₂) × W) → ℝ)), ∀ j,
        (∫ o in {o | o.1.1 ∈ B N j}, f o ∂(μ₁.prod μ₂).prod μW) =
          ((2*m N : ℕ) : ℝ)⁻¹ * ∫ o, f o ∂(μ₁.prod μ₂).prod μW)
    (hTarget :
      let C := LawClassFrames.lawCommonMainLawPresentation μ₁ μ₂ μW M coupling Phat Qhat
        normG normK d₀ d₁ e₀ e₁ ct hM h_anchor hDirs hLaw
      let d := normalizedRawDirection μ₁ μ₂ μW normG normK (C.e 2)
      ∀ N, ∀ f ∈ ({C.q0,d.2} : Set ((Z₁ × Z₂) → ℝ)), ∀ j,
        (∫ z in {z | z.1 ∈ B N j}, f z ∂μ₁.prod μ₂) =
          ((2*m N : ℕ) : ℝ)⁻¹ * ∫ z, f z ∂μ₁.prod μ₂)
    (hSlice :
      let C := LawClassFrames.lawCommonMainLawPresentation μ₁ μ₂ μW M coupling Phat Qhat
        normG normK d₀ d₁ e₀ e₁ ct hM h_anchor hDirs hLaw
      let d := normalizedRawDirection μ₁ μ₂ μW normG normK (C.e 2)
      ∀ N, ∀ j, (∫ z₁ in B N j, sliceTargetFirst Φ C.p0 C.q0 d z₁ ∂μ₁) =
        ((2*m N : ℕ) : ℝ)⁻¹ * ∫ z₁, sliceTargetFirst Φ C.p0 C.q0 d z₁ ∂μ₁) :
    let C := LawClassFrames.lawCommonMainLawPresentation μ₁ μ₂ μW M coupling Phat Qhat
      normG normK d₀ d₁ e₀ e₁ ct hM h_anchor hDirs hLaw
    let d := normalizedRawDirection μ₁ μ₂ μW normG normK (C.e 2)
    let D := -- @realizes D(normalized H0,L0 pair)
      normalizedRawDirection μ₁ μ₂ μW normG normK e₀
    Case2ConstructionData μ₁ μ₂ μW M coupling Phat Qhat normG normK χ Φ
      C.p0 C.q0 d D L₁ L₂ t₀ εγ m hm B hB := by
  classical
  let C := LawClassFrames.lawCommonMainLawPresentation μ₁ μ₂ μW M coupling Phat Qhat
    normG normK d₀ d₁ e₀ e₁ ct hM h_anchor hDirs hLaw
  let d := normalizedRawDirection μ₁ μ₂ μW normG normK (C.e 2)
  let D := normalizedRawDirection μ₁ μ₂ μW normG normK e₀
  have hModel := AdmissibleDensityChoices.selected_model_eq_law_model μ₁ μ₂ μW M coupling
  have hAnchorC : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat C.p0 C.q0 := by
    simpa only [hModel] using C.anchor_admissible
  have hAE : (C.e 2).1 =ᵐ[((μ₁.prod μ₂).prod μW)] e₀.1 ∧
      (C.e 2).2 =ᵐ[μ₁.prod μ₂] e₀.2 := by
    simpa [mainFourDirections] using C.e_ae 2
  have hNormAE := normalizedRawDirection_congr_ae μ₁ μ₂ μW normG normK e₀ (C.e 2) hAE.1 hAE.2
  have hFd := (hDirs.2 e₀ (by simp)).1
  have hFc := (ParametricPathComponents.finite_direction_congr_ae
    ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e₀ (C.e 2) hFd
    (C.e_measurable 2).1 (C.e_measurable 2).2 hAE.1 hAE.2).1
  have hDfinite := normalized_finite μ₁ μ₂ μW normG normK hG hK e₀ hFd
  have hdfinite := normalized_finite μ₁ μ₂ μW normG normK hG hK (C.e 2) hFc
  have hDnorm := normalized_raw_norm_le_one μ₁ μ₂ μW normG normK hG hK e₀
  have hI := Case1RiskComponents.normalized_mixed_nonzero μ₁ μ₂ μW normG normK
    Phat Qhat χ e₀ e₀ hpure
  have hIeq := targetSecondRaw_congr_ae μ₁ μ₂ μW Phat Qhat χ D D d d
    hNormAE.1 hNormAE.2 hNormAE.1 hNormAE.2
  have hCoefficient : 0 < 8*(L₁+L₂+1) := by positivity
  let rmod := t₀
  have hModD : ModulationAtRadius μ₁ μ₂ μW model Phat Qhat D rmod :=
    hcap.2.2.2.2.2

  let laws := fun N signs => rawAlternativeLaws μ₁ μ₂ μW Phat Qhat D D
    (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs)
    (min ((εγ N : ℝ)/(8*(L₁+L₂+1))) t₀) 0
  refine {
    anchor_admissible := hAnchorC
    direction_training_ae := hNormAE.1
    direction_target_ae := hNormAE.2
    finite := hDfinite
    norm_one := hDnorm
    curvature_ne := hI
    curvature_eq := hIeq
    cap_pos := ht₀
    coefficient_pos := hCoefficient
    training_balances := hTraining
    target_balances := hTarget
    slice_balance := hSlice
    laws := laws
    laws_eq := fun _ _ => rfl
    coherent_laws_eq := ?_
    law_realization := ?_ }
  · intro N signs
    exact (rawAlternativeLaws_congr_ae μ₁ μ₂ μW Phat Qhat D D d d
      hNormAE.1 hNormAE.2 hNormAE.1 hNormAE.2 _ _ _).symm
  · intro N signs
    let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
    let t := min ((εγ N : ℝ)/(8*(L₁+L₂+1))) t₀
    have hψm : Measurable ψ := PairedBumpComponents.bump_measurable (hm N) (B N) (hB N) signs
    have hψb (x : Z₁) : |ψ x| ≤ 1 := by
      have hh := PairedBumpComponents.bump_square_one (hm N) (B N) (hB N) signs x
      change ψ x^2=1 at hh
      nlinarith [sq_abs (ψ x),abs_nonneg (ψ x)]
    have hCenterC : RawCentered μ₁ μ₂ μW (modulateRaw ψ d) :=
      partition_direction_centered μ₁ μ₂ μW d (hm N) (B N) (hB N) signs
        hdfinite.2.1 hdfinite.2.2.2.1
        (hTraining N d.1 (by simp [C,d])) (hTarget N d.2 (by simp [C,d]))
    have hMG : ((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1 =
        ((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ D).1 := by
      apply WithDensityᵥEq.congr_ae
      filter_upwards [hNormAE.1] with o ho
      change d.1 o = D.1 o at ho
      simp only [modulateRaw]
      exact congrArg (fun v : ℝ => ψ o.1.1 * v) ho
    have hMK : (μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2 =
        (μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ D).2 := by
      apply WithDensityᵥEq.congr_ae
      filter_upwards [hNormAE.2] with z hz
      change d.2 z = D.2 z at hz
      simp only [modulateRaw]
      exact congrArg (fun v : ℝ => ψ z.1 * v) hz
    have hCenter : RawCentered μ₁ μ₂ μW (modulateRaw ψ D) := by
      constructor
      · rw [← hMG]; exact hCenterC.1
      · rw [← hMK]; exact hCenterC.2
    have ht : 0 ≤ t := le_min (div_nonneg (εγ N).coe_nonneg hCoefficient.le) ht₀.le
    have htime : |t| ≤ rmod := by
      rw [abs_of_nonneg ht]
      exact min_le_right _ _
    have hActual := BumpPresentationComponents.Full.actual_members_at_radius model Phat Qhat
      (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ D).1)
      ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ D).2) rmod
      (hModD.2 ψ hψm hψb hCenter)
    simpa only [laws,rawAlternativeLaws,signedTwoParameterLaw,
      Case1GapComponents.signedPathLaw_time_zero] using hActual t htime

end Papers.GeneralFunctional.SourceCase2CommonCap
