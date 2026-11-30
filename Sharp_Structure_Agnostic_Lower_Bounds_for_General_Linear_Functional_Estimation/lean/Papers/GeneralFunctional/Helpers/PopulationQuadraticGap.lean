module
public import Papers.GeneralFunctional.Helpers.LawClassQuadraticGap
public import Papers.GeneralFunctional.Helpers.SourceCase2CommonCap

/-! Single-direction quadratic separation with the original caller caps and five balances. -/
public section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.PopulationQuadraticGap
open RawCommonVersionsProposal RieszExtensionTargetBackend Case1FeasibilityComponents
  Case1GapComponents
open SupportScopeFollowup BumpedSlicePublicScopeReviewProposal
open Case2GapComponents
open FixedKernelLowerRebased.PartitionGapScopeComponents.SignPresentation

/-- If [the slice class is convex](hyp:hM), [the anchor laws belong to the feasible model](hyp:hMember),
[the density perturbations are bounded and integrable](hyp:hd), [the time cap is positive](hyp:ha),
and [the entire law segment lies in the feasible model up to that cap](hyp:hSegment), then
[there is a common admissible density presentation with the same direction on both axes
and a presented segment extending to the original cap](goal). -/
-- @node: single_law_segment_common_frame
lemma single_law_segment_common_frame
    {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite μ₁] [SigmaFinite μ₂]
    (M : Set (Z₂ × W → ℝ)) (hM : Convex ℝ M)
    (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (hMember : (P, Q) ∈ feasibleModel μ₁ μ₂ μW M ps qs coupling)
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d)
    (a : ℝ) (ha : 0 < a)
    (hSegment : LawSegment μ₁ μ₂ μW (feasibleModel μ₁ μ₂ μW M ps qs coupling) P Q d a) :
    ∃ F : NaturalCompatiblePairFrame μ₁ μ₂ μW M
        (feasibleModel μ₁ μ₂ μW M ps qs coupling) P Q (ps P) (qs Q) d d,
      F.u = F.v ∧ PresentedSegment μ₁ μ₂ μW M
        (feasibleModel μ₁ μ₂ μW M ps qs coupling) P Q F.p0 F.q0 F.u a := by
  classical
  let C := commonFiniteLawPresentation_of_law_paths μ₁ μ₂ μW M hM ps qs coupling P Q
    hMember 1 (by norm_num) a ha (fun _ => d)
    (fun _ => ⟨hd.1.1, hd.1.2.1, hd.2.1, hd.2.2.1⟩)
    (fun _ t ht => hSegment t ht)
  have hu : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) (C.e 0) := by
    refine ⟨⟨(C.e_measurable 0).1, ?_, ?_⟩, ⟨(C.e_measurable 0).2, ?_, ?_⟩⟩
    · exact hd.1.2.1.congr (C.e_ae 0).1.symm
    · rw [eLpNorm_congr_ae (C.e_ae 0).1]; exact hd.1.2.2
    · exact hd.2.2.1.congr (C.e_ae 0).2.symm
    · rw [eLpNorm_congr_ae (C.e_ae 0).2]; exact hd.2.2.2
  have hPresented : PresentedSegment μ₁ μ₂ μW M
      (feasibleModel μ₁ μ₂ μW M ps qs coupling) P Q C.p0 C.q0 (C.e 0) a := by
    intro t ht
    obtain ⟨R,S,hR,hS,hRS⟩ := hSegment t ht
    have hAd := C.admissible_family (fun _ _ => 1) (fun _ => measurable_const)
      (fun _ _ => by norm_num) (fun _ => t)
      (by intro i; simpa only [Nat.cast_one, div_one] using ht) R S hRS
      (by simpa using hR) (by simpa using hS)
    refine ⟨R,S,?_,?_,?_⟩
    · rw [WithDensityᵥEq.congr_ae (C.e_ae 0).1]; exact hR
    · rw [WithDensityᵥEq.congr_ae (C.e_ae 0).2]; exact hS
    · change Assumptions.AdmissiblePresentation _ _ _ _ _ R S
        (fun x => C.p0 x + t * (C.e 0).1 x) (fun x => C.q0 x + t * (C.e 0).2 x)
      simpa only [Fin.sum_univ_one, mul_one] using hAd
  have hRect := presented_diagonal_rectangle_of_affine_segment
    μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M ps qs coupling) P Q C.p0 C.q0 (C.e 0) a hPresented
  have hPair : CanonicalPairs μ₁ μ₂ μW M
      (feasibleModel μ₁ μ₂ μW M ps qs coupling) P Q C.p0 C.q0 (C.e 0) (C.e 0) :=
    ⟨a/2,a/2,half_pos ha,half_pos ha,hRect⟩
  have hDir := canonicalDirection_of_pair_left μ₁ μ₂ μW M
    (feasibleModel μ₁ μ₂ μW M ps qs coupling) P Q C.p0 C.q0 (C.e 0) (C.e 0) hu hPair
  exact ⟨⟨C.p0,C.q0,C.e 0,C.e 0,C.p0_ae,C.q0_ae,
    (C.e_ae 0).1,(C.e_ae 0).2,(C.e_ae 0).1,(C.e_ae 0).2,
    C.anchor_admissible,hDir,hDir,hPair⟩,rfl,hPresented⟩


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
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ : ℝ)

local notation "pChosen" => AdmissibleDensityChoices.training μ₁ μ₂ μW M
local notation "qChosen" => AdmissibleDensityChoices.target μ₁ μ₂
local notation "model" => FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)



variable (e₀ : RawDirection (Z₁ × Z₂) W)

/-- Assume [the anchor laws are feasible](hyp:h_anchor), [both direction gauges satisfy the norm axioms](hyp:h_normG,h_normK),
[bounded modulation obeys the training and target norm inequalities](hyp:h_normModG,h_normModK),
[the anchor densities obey the fixed lower and upper bounds](hyp:h_density),
[the neighborhood radii are positive and the derivative constants are admissible](hyp:h_neighborhood),
[the nuisances have second derivatives with linear operators](hyp:h_nuisanceC2),
[their first and second derivatives are bounded](hyp:h_nuisanceBounds),
[their Taylor remainders satisfy the quadratic bound](hyp:h_remainder),
[their first derivatives satisfy the change bound](hyp:h_change),
[the target has two derivatives with linear operators](hyp:h_targetC2),
[its Hessian satisfies the magnitude and variation bounds](hyp:h_hessian),
[the slice class is convex and integrable](hyp:h_convex),
[the target is the integral of its slice functional](hyp:h_representation),
[slice differentiation may pass under the integral](hyp:h_dominated),
[the direction has finite norms](hyp:h_finite), [it generates a feasible joint perturbation](hyp:h_joint),
[its centered modulations generate feasible paths](hyp:h_modulation), and
[its diagonal target curvature is nonzero](hyp:hpure).
Then [the normalized direction admits one common density presentation and a positive threshold such that,
for every common cap below that threshold and every paired partition balancing the two anchor densities,
the two direction densities and the first slice derivative, every signed bump at the clipped regression
tolerance changes the target in the curvature's sign by at least one quarter of the absolute curvature
times the squared step](goal). -/
-- @node: lem:case2-quadratic-gap
lemma population_quadratic_gap_law_forχ
    (h_anchor : (Phat, Qhat) ∈ model)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat
      (pChosen
      Phat) (qChosen Qhat) b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen
      Phat) (qChosen Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (pChosen Phat)
      (qChosen
      Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (pChosen Phat)
      (qChosen Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen
      Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen Phat)
      (qChosen Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat)
      normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (pChosen Phat)
      (qChosen Qhat)
      normG normK r Φ)
    (h_finite : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e₀)
    (h_joint : Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
      pChosen qChosen model Phat Qhat
      (((μ₁.prod μ₂).prod μW).withDensityᵥ e₀.1)
      ((μ₁.prod μ₂).withDensityᵥ e₀.2))
    (h_modulation : Assumptions.Z1ModulationPath μ₁ μ₂ μW model Phat Qhat e₀.1 e₀.2)
    (hpure : Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀) :
    let D := normalizedRawDirection μ₁ μ₂ μW normG normK e₀
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ D D
    ∃ F : SupportScopeFollowup.NaturalCompatiblePairFrame μ₁ μ₂ μW M model Phat Qhat
        (pChosen Phat) (qChosen Qhat) D D,
    ∃ threshold : ℝ, 0 < threshold ∧
    ∀ t₀ : ℝ, SourceCase2CommonCap.CommonCap μ₁ μ₂ μW model Phat Qhat D r b₀ ct t₀ →
      t₀ ≤ threshold →
    ∀ m : ℕ, ∀ hm : 0 < m, ∀ B : Fin m × Bool → Set Z₁,
    ∀ hB : Definitions.IsPairedPartition B,
    (∀ f ∈ ({F.p0, F.u.1} : Set (((Z₁ × Z₂) × W) → ℝ)), ∀ j,
      (∫ o in {o | o.1.1 ∈ B j}, f o ∂(μ₁.prod μ₂).prod μW) =
        ((2 * m : ℕ) : ℝ)⁻¹ * ∫ o, f o ∂(μ₁.prod μ₂).prod μW) →
    (∀ f ∈ ({F.q0, F.u.2} : Set ((Z₁ × Z₂) → ℝ)), ∀ j,
      (∫ z in {z | z.1 ∈ B j}, f z ∂μ₁.prod μ₂) =
        ((2 * m : ℕ) : ℝ)⁻¹ * ∫ z, f z ∂μ₁.prod μ₂) →
    (∀ j, (∫ z₁ in B j, sliceTargetFirst Φ F.p0 F.q0 F.u z₁ ∂μ₁) =
      ((2 * m : ℕ) : ℝ)⁻¹ * ∫ z₁, sliceTargetFirst Φ F.p0 F.q0 F.u z₁ ∂μ₁) →
    ∀ εγ : ℝ≥0, ∀ signs : Fin m → Bool,
      let ψ := Definitions.GeneralPairedBump m hm B hB signs
      let t := min ((εγ : ℝ) / (8 * (L₁ + L₂ + 1))) t₀
      let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat D D ψ t 0
      Real.sign I * (χ PQ.1 PQ.2 - χ Phat Qhat) ≥ |I| * t ^ 2 / 4 := by
  classical
  let D := normalizedRawDirection μ₁ μ₂ μW normG normK e₀
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ D D
  have hD := normalized_finite μ₁ μ₂ μW normG normK h_normG h_normK e₀ h_finite
  have hnD := normalized_raw_norm_le_one μ₁ μ₂ μW normG normK h_normG h_normK e₀
  have hbD := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK D hD hnD
  obtain ⟨a, ha, hPath⟩ := h_joint.path
  have hSegment : LawSegment μ₁ μ₂ μW model Phat Qhat e₀ a := by
    intro t ht
    obtain ⟨R,S,hR,hS,hRS,_⟩ := hPath t ht
    exact ⟨R,S,hR,hS,hRS⟩
  have hc : |(max 1 (rawDirectionNorm μ₁ μ₂ μW normG normK e₀))⁻¹| ≤ 1 := by
    rw [abs_of_pos (normalization_factor μ₁ μ₂ μW normG normK e₀).1]
    exact (normalization_factor μ₁ μ₂ μW normG normK e₀).2
  have hDSegment : LawSegment μ₁ μ₂ μW model Phat Qhat D a :=
    LateF4ChoiceRepair.law_segment_scale_to_cap μ₁ μ₂ μW model Phat Qhat e₀ _ a a
      hc le_rfl hSegment
  have hModel := AdmissibleDensityChoices.selected_model_eq_law_model μ₁ μ₂ μW M coupling
  have hFrame : ∃ F : NaturalCompatiblePairFrame μ₁ μ₂ μW M model Phat Qhat
      (pChosen Phat) (qChosen Qhat) D D,
      F.u = F.v ∧ PresentedSegment μ₁ μ₂ μW M model Phat Qhat F.p0 F.q0 F.u a := by
    rw [← hModel]
    exact single_law_segment_common_frame μ₁ μ₂ μW M h_convex.1
      pChosen qChosen coupling Phat Qhat (by simpa only [hModel] using h_anchor)
      D ⟨⟨hD.1,hD.2.1,hbD.1.trans_lt (by norm_num)⟩,
        ⟨hD.2.2.1,hD.2.2.2.1,hbD.2.trans_lt (by norm_num)⟩⟩ a ha
      (by simpa only [hModel] using hDSegment)
  obtain ⟨F, _hUV, hPresented⟩ := hFrame
  have hd := (ParametricPathComponents.finite_direction_congr_ae
    ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK D F.u hD
    F.u_admitted.1.1 F.u_admitted.2.1.1 F.uG_ae F.uK_ae).1
  have hnd : rawDirectionNorm μ₁ μ₂ μW normG normK F.u ≤ 1 := by
    rw [rawDirectionNorm_congr_ae μ₁ μ₂ μW normG normK D F.u F.uG_ae F.uK_ae]
    exact hnD
  have hn := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK F.u hd hnd
  have hI : I ≠ 0 := Case1RiskComponents.normalized_mixed_nonzero
    μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₀ hpure
  have hIpos : 0 < |I| := abs_pos.mpr hI
  have hCurv : targetSecondRaw μ₁ μ₂ μW Phat Qhat χ F.u F.u = I :=
    targetSecondRaw_congr_ae μ₁ μ₂ μW Phat Qhat χ D D F.u F.u
      F.uG_ae F.uK_ae F.uG_ae F.uK_ae
  have hModD : Assumptions.Z1ModulationPath μ₁ μ₂ μW model Phat Qhat D.1 D.2 := by
    obtain ⟨rmod,hMod⟩ := modulation_at_radius_of_standing_path
      μ₁ μ₂ μW model Phat Qhat e₀ h_modulation
    have hh := modulation_radius_preserved_by_small_scaling
      μ₁ μ₂ μW model Phat Qhat e₀ rmod _ hc hMod
    refine ⟨rmod, hh.1, ?_⟩
    intro ψ hψm hψb
    dsimp only
    intro hG hK t ht
    exact hh.2 ψ hψm hψb ⟨hG,hK⟩ t ht
  have hModU := Z1ModulationPath_congr_ae μ₁ μ₂ μW model Phat Qhat D F.u
    F.uG_ae F.uK_ae hModD
  obtain ⟨rmod,hMod⟩ := modulation_at_radius_of_standing_path
    μ₁ μ₂ μW model Phat Qhat F.u hModU
  let c := min (min a rmod / 2) ct
  have hcpos : 0 < c := lt_min (half_pos (lt_min ha hMod.1)) h_neighborhood.2.1
  have hcc : c ≤ ct := min_le_right _ _
  have hca : c ≤ a / 2 := (min_le_left _ _).trans (by gcongr; exact min_le_left a rmod)
  have hcm : c ≤ min a rmod / 2 := min_le_left _ _
  have hTargetRegularity := Eq.mpr (targetTwiceDifferentiable_anchor_congr μ₁ μ₂ μW M model
    (pChosen Phat) F.p0 (qChosen Qhat) F.q0 r F.p_ae F.q_ae normG normK χ) h_targetC2.1
  have hHAnchor := Eq.mpr (targetHessianBounds_anchor_congr μ₁ μ₂ μW M model
    (pChosen Phat) F.p0 (qChosen Qhat) F.q0 r F.p_ae F.q_ae normG normK χ ct Lχ₂ Lχ₃) h_hessian
  have hH := MainRateComponents.target_hessian_shrink_ct μ₁ μ₂ μW M model F.p0 F.q0
    normG normK r c ct χ Lχ₂ Lχ₃ hcc hHAnchor
  have hDomInt := Eq.mpr (sliceDifferentiationUnderIntegral_anchor_congr μ₁ μ₂ μW M model
    (pChosen Phat) F.p0 (qChosen Qhat) F.q0 r F.p_ae F.q_ae normG normK Φ) h_dominated
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hL₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  let threshold := min (r/4) (min (c/4) (|I|/(2*(Lχ₃+1))))
  have hthreshold : 0 < threshold := lt_min (by linarith [h_neighborhood.1])
    (lt_min (by positivity) (div_pos hIpos (by positivity)))
  have hr4 : 4*threshold ≤ r := by
    have hh : threshold ≤ r/4 := min_le_left _ _
    linarith
  have hc4 : 4*threshold ≤ c := by
    have hh : threshold ≤ c/4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hSmall : Lχ₃*threshold ≤ |I|/2 := by
    have hh : threshold ≤ |I|/(2*(Lχ₃+1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hh' := (le_div_iff₀ (by positivity : 0 < 2*(Lχ₃+1))).mp hh
    nlinarith
  have hConstRect : PresentedRectangle μ₁ μ₂ μW M model Phat Qhat F.p0 F.q0 F.u F.u c c := by
    have hh := presented_diagonal_rectangle_of_affine_segment
      μ₁ μ₂ μW M model Phat Qhat F.p0 F.q0 F.u a hPresented
    intro s t hs ht
    exact hh s t (hs.trans hca) (ht.trans hca)
  have hp00 (u v : RawDirection (Z₁ × Z₂) W) :
      Definitions.twoParameterDensity F.p0 u.1 v.1 0 0 = F.p0 := by
    funext x; simp [Definitions.twoParameterDensity]
  have hq00 (u v : RawDirection (Z₁ × Z₂) W) :
      Definitions.twoParameterDensity F.q0 u.2 v.2 0 0 = F.q0 := by
    funext x; simp [Definitions.twoParameterDensity]
  have hDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat F.p0 F.q0 normG normK
    F.u F.u hd hd hn hn r c threshold 0 0 hthreshold
    (by simpa using hthreshold.le) (by simpa using hthreshold.le) hr4 hc4 hConstRect
  rw [hp00,hq00] at hDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hDom
  obtain ⟨δ,hδ,hSeg⟩ := hDom.2.1.2
  have hDiag := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat
    F.p0 F.p0 F.q0 F.q0 F.u r δ hδ hSeg
  have hCurvOriginal := target_second_as_slice_integral_forχ μ₁ μ₂ μW M model F.p0 F.q0
    normG normK r χ Φ h_representation hDomInt Phat Qhat F.p0 F.q0 F.u F.u
    hDom.1 hDom.2.1 hDom.2.1 hDiag
  have hvD := Case1RiskComponents.slice_first_integrable_of_dominated μ₁ μ₂ μW M model
    F.p0 F.q0 normG normK r Φ hDomInt Phat Qhat F.p0 F.q0 F.u F.u
    hDom.1 hDom.2.1 hDom.2.1 hDiag
  have hRep : ∀ PQ ∈ model, RepresentsDensity ((μ₁.prod μ₂).prod μW) PQ.1 (pChosen PQ.1) ∧
      RepresentsDensity (μ₁.prod μ₂) PQ.2 (qChosen PQ.2) := by
    intro PQ hPQ
    have hh := feasibleModel_selected_admissible μ₁ μ₂ μW M pChosen qChosen coupling PQ.1 PQ.2
      (by simpa only [hModel] using hPQ)
    exact ⟨hh.2.1, hh.2.2.1⟩
  refine ⟨F, threshold, hthreshold, ?_⟩
  intro t₀ hcap htcap m hm B hB hTraining hTarget hSlice εγ signs
  let ψ := Definitions.GeneralPairedBump m hm B hB signs
  let u := modulateRaw ψ F.u
  let t := min ((εγ : ℝ)/(8*(L₁+L₂+1))) t₀
  have ht : 0 ≤ t := le_min (div_nonneg εγ.coe_nonneg (by positivity)) hcap.1.le
  have htt : t ≤ threshold := (min_le_right _ _).trans htcap
  have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable hm B hB signs
  have hSign (z : Z₁) : ψ z = 1 ∨ ψ z = -1 :=
    sq_eq_one_iff.mp (PairedBumpComponents.bump_square_one hm B hB signs z)
  have hbψ (z : Z₁) : |ψ z| ≤ 1 := by
    rcases hSign z with hz | hz <;> rw [hz] <;> norm_num
  have hu := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK
    h_normModG h_normModK F.u hd hnd ψ hmψ hbψ
  have hcenter : RawCentered μ₁ μ₂ μW u := partition_direction_centered μ₁ μ₂ μW F.u hm B hB
    signs hd.2.1 hd.2.2.2.1 (hTraining F.u.1 (by right; rfl)) (hTarget F.u.2 (by right; rfl))
  have hRectData := generic_presented_sign_diagonal_rectangle μ₁ μ₂ μW M model pChosen qChosen
    Phat Qhat F.p0 F.q0 F.anchor.2.1 F.anchor.2.2.1 hRep F.u a rmod ha
    F.u_admitted.1 F.u_admitted.2.1
    (by intro s hs; obtain ⟨R,S,_,_,hA⟩ := hPresented s hs; exact ⟨R,S,hA⟩)
    hMod ψ hmψ hSign hcenter
  have hRect : PresentedRectangle μ₁ μ₂ μW M model Phat Qhat F.p0 F.q0 u u c c := by
    intro s t hs ht
    exact hRectData.2 s t (hs.trans hcm) (ht.trans hcm)
  have hAt := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat F.p0 F.q0 normG normK
    u u hu.1 hu.1 hu.2.2 hu.2.2 r c threshold 0 0 hthreshold
    (by simpa using hthreshold.le) (by simpa using hthreshold.le) hr4 hc4 hRect
  rw [hp00,hq00] at hAt
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hAt
  obtain ⟨δu,hδu,hSegu⟩ := hAt.2.1.2
  have hDiagu := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat
    F.p0 F.p0 F.q0 F.q0 u r δu hδu hSegu
  have hFirst : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u = 0 := by
    rw [target_first_as_slice_integral_forχ μ₁ μ₂ μW M model F.p0 F.q0 normG normK r χ Φ
      h_representation hDomInt Phat Qhat F.p0 F.q0 u u hAt.1 hAt.2.1 hAt.2.1 hDiagu]
    exact paired_slice_first_integral_zero μ₁ Φ F.p0 F.q0 F.u hm B hB signs hvD hSlice
  have hSecond : targetSecondRaw μ₁ μ₂ μW Phat Qhat χ u u = I := by
    rw [target_second_as_slice_integral_forχ μ₁ μ₂ μW M model F.p0 F.q0 normG normK r χ Φ
      h_representation hDomInt Phat Qhat F.p0 F.q0 u u hAt.1 hAt.2.1 hAt.2.1 hDiagu]
    change (∫ z, sliceTargetSecond Φ F.p0 F.q0 (modulateRaw ψ F.u) (modulateRaw ψ F.u) z ∂μ₁) = I
    simp_rw [slice_second_modulation]
    have hsq (z : Z₁) : ψ z ^ 2 = 1 := PairedBumpComponents.bump_square_one hm B hB signs z
    simp_rw [hsq,one_mul]
    exact hCurvOriginal.symm.trans hCurv
  let f := fun s => χ (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) s)
    (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) s)
  let H := fun s => targetSecondRaw μ₁ μ₂ μW
    (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) s)
    (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) s) χ u u
  have hData := actual_axis_derivative_data μ₁ μ₂ μW M model Phat Qhat F.p0 F.q0 normG normK
    u u hu.1 hu.1 hu.2.2 hu.2.2 hu.2.1 hu.2.1 r c threshold t hthreshold htt hr4 hc4
    hRect χ Lχ₂ Lχ₃ hL₃.le hTargetRegularity hH
  have hz : deriv f 0 = 0 := by
    have hh := (hData 0 ⟨le_rfl,ht⟩).1.deriv
    simpa only [signedPathLaw_time_zero,hFirst] using hh
  have hLower := signed_quadratic_lower f (deriv f) H t I ht hI
    (fun s hs => (hData s hs).1.differentiableAt.hasDerivAt)
    (fun s hs => (hData s hs).2.1) hz
    (fun s hs => by
      have hh := (hData s hs).2.2
      rw [hSecond] at hh
      exact hh.trans ((mul_le_mul_of_nonneg_left (hs.2.trans htt) hL₃.le).trans hSmall))
  have hZero : f 0 = χ Phat Qhat := by simp only [f,signedPathLaw_time_zero]
  rw [hZero] at hLower
  have hLaws := rawAlternativeLaws_congr_ae μ₁ μ₂ μW Phat Qhat D D F.u F.u
    F.uG_ae F.uK_ae F.uG_ae F.uK_ae ψ t 0
  dsimp only
  rw [← hLaws]
  simpa only [rawAlternativeLaws,signedTwoParameterLaw,signedPathLaw_time_zero] using hLower

end Papers.GeneralFunctional.PopulationQuadraticGap
