module

public import Papers.GeneralFunctional.GeneralFeasibleBumpReviewProposal
public import Papers.GeneralFunctional.Helpers.PresentationBridges
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.SimpRw
public import Papers.GeneralFunctional.LawInvariantComponents
public import Papers.GeneralFunctional.Helpers.TargetRegularity
public import Papers.GeneralFunctional.Helpers.Representation
public import Papers.GeneralFunctional.ParametricPathComponents
public import Papers.GeneralFunctional.Helpers.Alternatives
public import Papers.GeneralFunctional.BumpPresentationComponents
public import Papers.GeneralFunctional.Helpers.Risk
public import Papers.GeneralFunctional.FixedKernelLowerSourceComponents
public import Papers.GeneralFunctional.AlignmentV2CommonMainComponents

/-!
# AlignmentV2AffineCase2Components

Existing source interfaces and checked proofs, exported through the module system.
-/

@[expose] public section

section CommonCase1Part2


open MeasureTheory Filter
open scoped ENNReal
namespace Papers.GeneralFunctional.RawCommonVersionsProposal


section Reference
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (phat p0 : (Z₁ × Z₂) × W → ℝ) (qhat q0 : Z₁ × Z₂ → ℝ) (r : ℝ)
  (hp : p0 =ᵐ[((μ₁.prod μ₂).prod μW)] phat) (hq : q0 =ᵐ[μ₁.prod μ₂] qhat)

include hp hq




variable (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)









end Reference

end Papers.GeneralFunctional.RawCommonVersionsProposal

end CommonCase1Part2

section AffineRiskPart0


open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RawCommonVersionsProposal
open Papers.GeneralFunctional.Case1FeasibilityComponents Papers.GeneralFunctional.Case1GapComponents Papers.GeneralFunctional.Case2RiskComponents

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
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in



/-- [The target is constant along the balanced auxiliary-invariant axis under the displayed actual source and path conditions.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the affine score condition](hyp:h_affine), [the source zero conditional score moment](hyp:h_score), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the curvature-dependent balancing cap](hyp:hbalance), [the paired-cell count or count sequence](hyp:m), [strict positivity of each paired-cell count](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the required paired-partition balances](hyp:hPart), [the partition signs](hyp:signs). -/
lemma GenericAnchorAlphaInvariantAxisConstantAE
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model p0 q0 normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) p0 q0 valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat p0 q0
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)
    (h_affine : Assumptions.MixedBiasAffineScore ρ)
    (h_score : ∀ PQ ∈ model, Definitions.ScoreMoment PQ.1 γ ρ)
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r/4) (min (b₀/4) (ct/4))))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      a₀ ≤ targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2/(16*(Lχ₃+1)))
    (m : ℕ) (hm : 0 < m) (B : Fin m × Bool → Set Z₁) (hB : Definitions.IsPairedPartition B)
    (hPart : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW p0 q0 Φ dd.1 dd.2 B)
    (signs : Fin m → Bool) :
    let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
    let ψ := Definitions.GeneralPairedBump m hm B hB signs
    let u := modulateRaw ψ dd.1
    ∀ t : ℝ, |t| ≤ a₀ → χ
      (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) t)
      (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) t)=χ Phat Qhat := by
  classical
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
  let ψ := Definitions.GeneralPairedBump m hm B hB signs
  let u := modulateRaw ψ dd.1
  let v := modulateRaw ψ dd.2
  let PF := fun t => signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) t
  let QF := fun t => signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) t
  have hL₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  have hCaps : a₀ ≤ 1 ∧ a₀ ≤ r/4 ∧ a₀ ≤ b₀/4 ∧ a₀ ≤ ct/4 := by simpa only [le_min_iff] using hcap
  have hr4 : 4*a₀ ≤ r := by linarith [hCaps.2.1]
  have hct4 : 4*a₀ ≤ ct := by linarith [hCaps.2.2.2]
  have hct₀ : 0 ≤ ct := by linarith
  have hd₀ := h_directions.2 e₀ (by simp)
  have hd₁ := h_directions.2 e₁ (by simp)
  have hdd := oriented_finite_and_norm μ₁ μ₂ μW normG normK h_normG h_normK Phat Qhat χ e₀ e₁ hd₀.1 hd₁.1
  have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable hm B hB signs
  have hbψ (z : Z₁) : |ψ z| ≤ 1 := by
    have hh : ψ z^2=1 := PairedBumpComponents.bump_square_one hm B hB signs z
    nlinarith [sq_abs (ψ z),abs_nonneg (ψ z)]
  have hu := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK dd.1 hdd.1 hdd.2.2.1 ψ hmψ hbψ
  have hv := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK dd.2 hdd.2.1 hdd.2.2.2 ψ hmψ hbψ
  have hRect := (case1_selected_rectangle μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK χ e₀ e₁ ct Lχ₃ a₀
    hL₃ ha₀ hbalance (fun ψ hm hb => (h_rectangle ψ hm hb).2) Φ hm B hB hPart signs).2
  have hAd (t : ℝ) (ht : |t| ≤ a₀) : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model (PF t) (QF t)
      (Definitions.affineDensity p0 u.1 t) (Definitions.affineDensity q0 u.2 t) := by
    have hh := rectangle_actual_admissible μ₁ μ₂ μW M model Phat Qhat p0 q0 u v ct ct t 0 hRect
      (ht.trans (by linarith)) (by simpa using hct₀)
    have heqp : Definitions.twoParameterDensity p0 u.1 v.1 t 0=Definitions.affineDensity p0 u.1 t := by
      funext o; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    have heqq : Definitions.twoParameterDensity q0 u.2 v.2 t 0=Definitions.affineDensity q0 u.2 t := by
      funext z; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    rw [heqp,heqq] at hh
    simpa only [signedTwoParameterLaw,signedPathLaw_time_zero] using hh
  have hFixed : ∀ t : ℝ, |t| ≤ a₀ → Integrable (fun o => ρ o (γ Phat o.1)) (PF t : Measure ((Z₁ × Z₂) × W)) := by
    intro t ht
    have hDist : densityDistance ((μ₁.prod μ₂).prod μW) (Definitions.affineDensity p0 u.1 t) p0 ≤ ENNReal.ofReal |t| := by
      have hh := two_parameter_distance ((μ₁.prod μ₂).prod μW) p0 u.1 v.1 hu.1.1 hv.1.1 hu.2.2.1 hv.2.2.1 t 0
      have heq : Definitions.twoParameterDensity p0 u.1 v.1 t 0=Definitions.affineDensity p0 u.1 t := by
        funext o; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
      rw [heq] at hh
      simpa only [abs_zero,add_zero] using hh
    have hTrain := measure_le_twice ((μ₁.prod μ₂).prod μW) Phat (PF t) p0 (Definitions.affineDensity p0 u.1 t)
      h_density.1 (hAd t ht).2.1 b₀ h_density.2.2.1 (h_density.2.2.2.2.1.mono fun _ hx => hx.1)
      (hDist.trans (ENNReal.ofReal_le_ofReal (by linarith [hCaps.2.2.1,h_density.2.2.1])))
    have hF₀ := (h_integrable (Phat,Qhat) h_anchor.1).2.1
    exact (hF₀.smul_measure (c := (2 : ℝ≥0∞)) (by norm_num)).mono_measure hTrain
  have hAnchorAlpha : Definitions.selectedAlpha valueα p0 q0 =ᵐ[μ₁.prod μ₂] α Phat Qhat :=
    (Papers.GeneralFunctional.Case1FeasibilityComponents.actual_nuisance_versions
      μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
      Phat Qhat p0 q0 h_anchor).2.2.2.2.2
  have hAlpha (t : ℝ) (ht : |t| ≤ a₀) : α (PF t) (QF t) =ᵐ[(trainingMarginal (PF t) : Measure (Z₁ × Z₂))] α Phat Qhat := by
    have hRaw := AEInvariantComponents.normalized_alpha_invariant_ae μ₁ μ₂ μW normG normK
      p0 q0 valueα e₀ ψ
      (AEInvariantComponents.paired_bump_range_finite hm B hB signs)
      t ct hbψ (ht.trans (by linarith)) (fun s hs => (h_invariant s hs).2)
    have hOwn := actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
      (PF t) (QF t) (Definitions.affineDensity p0 u.1 t) (Definitions.affineDensity q0 u.2 t) (hAd t ht)
    have hMarg := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW (PF t) (Definitions.affineDensity p0 u.1 t) (hAd t ht).2.1
    have hAC : (trainingMarginal (PF t) : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂ := by
      rw [← hMarg.2.2]
      exact withDensity_absolutelyContinuous _ _
    filter_upwards [hOwn.2.2.2.2.2.filter_mono hAC.ae_le, hRaw.filter_mono hAC.ae_le,
      hAnchorAlpha.filter_mono hAC.ae_le] with z hz hraw hanchor
    rw [← hz]
    exact hraw.trans hanchor
  have hγAnchor : γ Phat ∈ domain := (h_riesz (Phat,Qhat) h_anchor.1).2.1
  obtain ⟨A,B₀,hAff⟩ := Papers.GeneralFunctional.FixedKernelLowerRebased.AffineScoreComponents.target_affine_on_alpha_invariant_path (μ₁.prod μ₂) μW model p γ α νm νρ m₁ ρ domain
    h_riesz h_integrable h_affine PF QF p0 u.1 q0 u.2 a₀ ha₀
    (fun t ht => (hAd t ht).1)
    (fun t ht => (feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling (PF t) (QF t) (hAd t ht).1).2.1)
    (fun t ht => (hAd t ht).2.1) (fun t ht => (hAd t ht).2.2.1)
    (fun t ht => h_score (PF t,QF t) (hAd t ht).1) (γ Phat) hγAnchor hFixed (α Phat Qhat) hAlpha
  have hAt := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK u v hu.1 hv.1 hu.2.2 hv.2.2
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hRect
  have hp00 : Definitions.twoParameterDensity p0 u.1 v.1 0 0=p0 := by funext o; simp [Definitions.twoParameterDensity]
  have hq00 : Definitions.twoParameterDensity q0 u.2 v.2 0 0=q0 := by funext z; simp [Definitions.twoParameterDensity]
  rw [hp00,hq00] at hAt
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hAt
  obtain ⟨δ,hδ,hSeg⟩ := hAt.2.1.2
  have hDiag := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat p0 p0 q0 q0 u r δ hδ hSeg
  have hFirst : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u=0 := by
    rw [target_first_as_slice_integral μ₁ μ₂ μW M model p0 q0 normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat p0 q0 u u hAt.1 hAt.2.1 hAt.2.1 hDiag]
    have hh := hPart.2.2.2.2 dd.1 (by left; rfl)
    exact paired_slice_first_integral_zero μ₁ Φ p0 q0 dd.1 hm B hB signs hh.1 hh.2
  have hD : HasDerivAt (fun t => χ (PF t) (QF t)) 0 0 := by
    have hh := (h_targetC2 Phat Qhat p0 q0 hAt.1).1 u hAt.2.1
    simpa only [hFirst] using hh
  have hConst := constant_of_local_affine_zero_derivative (fun t => χ (PF t) (QF t)) A B₀ a₀ ha₀ hAff hD
  change ∀ t : ℝ, |t| ≤ a₀ → χ (PF t) (QF t)=χ Phat Qhat
  intro t ht
  simpa only [PF,QF,signedPathLaw_time_zero] using hConst t ht


end Papers.GeneralFunctional.RawCommonVersionsProposal



open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RawCommonVersionsProposal
open Papers.GeneralFunctional.Case1FeasibilityComponents Papers.GeneralFunctional.Case1GapComponents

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
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in

/-- [The affine-score Case2 alternatives have the prescribed mixed-curvature product separation on the original two-step rectangle, eventually and uniformly over signs.](goal) Use [the nuisance-radius sequences](hyp:εγ,εα), [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the affine score condition](hyp:h_affine), [the source zero conditional score moment](hyp:h_score), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the vanishing nuisance radii](hyp:hvanish), [the internal non-strict auxiliary-radius ordering εα ≤ εγ](hyp:horder), [the paired-cell count or count sequence](hyp:m), [strict positivity of each paired-cell count](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the complete balanced-partition certificate](hyp:hpartition), [the curvature-dependent balancing cap](hyp:hbalance). -/
lemma GenericAnchorCase2AffineFunctionalGapAE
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model p0 q0 normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) p0 q0 valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat p0 q0
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)
    (h_affine : Assumptions.MixedBiasAffineScore ρ)
    (h_score : ∀ PQ ∈ model, Definitions.ScoreMoment PQ.1 γ ρ)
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
  have hMixedOriginal := target_second_as_slice_integral μ₁ μ₂ μW M model p0 q0 normG normK r m₁ γ Φ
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
    rw [target_first_as_slice_integral μ₁ μ₂ μW M model p0 q0 normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat p0 q0 u₁ u₀ hSwapDom.1 hSwapDom.2.1 hSwapDom.2.2.1 hSwapDom.2.2.2]
    exact paired_slice_first_integral_zero μ₁ Φ p0 q0 dd.1 (hm N) (B N) (hB N) signs hv₀.1 hv₀.2
  have hFirst₁ : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u₁=0 := by
    rw [target_first_as_slice_integral μ₁ μ₂ μW M model p0 q0 normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat p0 q0 u₀ u₁ hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2]
    exact paired_slice_first_integral_zero μ₁ Φ p0 q0 dd.2 (hm N) (B N) (hB N) signs hv₁.1 hv₁.2
  have hMixed : targetSecondRaw μ₁ μ₂ μW Phat Qhat χ u₀ u₁=I := by
    rw [target_second_as_slice_integral μ₁ μ₂ μW M model p0 q0 normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat p0 q0 u₀ u₁ hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2]
    change (∫ z, sliceTargetSecond Φ p0 q0 (modulateRaw ψ dd.1) (modulateRaw ψ dd.2) z ∂μ₁)=I
    simp_rw [slice_second_modulation]
    have hsq (z : Z₁) : ψ z^2=1 := PairedBumpComponents.bump_square_one (hm N) (B N) (hB N) signs z
    simp_rw [hsq,one_mul]
    exact hMixedOriginal.symm
  have hAxis := GenericAnchorAlphaInvariantAxisConstantAE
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
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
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
    (h_affine := h_affine)
    (h_score := h_score)
    (a₀ := a₀) (ha₀ := ha₀) (hcap := hcap) (hbalance := hbalance)
    (m := m N) (hm := hm N) (B := B N) (hB := hB N) (hPart := hpartition N) (signs := signs)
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



-- keep: Currently unused saved-checkpoint/API compatibility endpoint GenericAnchorCase2AffineGapCertificate in AlignmentV2AffineCase2Components; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
set_option maxHeartbeats 12000000 in
/-- [a proof-derived eventual index gives the actual target gap at least Iab/4 for every later sample count and sign vector, with the original Case1Scales(εα,εγ), compatible selected partition and actual law curvature](goal) Use [the nuisance-radius sequences](hyp:εγ,εα), [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the affine score condition](hyp:h_affine), [the source zero conditional score moment](hyp:h_score), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the vanishing nuisance radii](hyp:hvanish), [the internal non-strict auxiliary-radius ordering εα ≤ εγ](hyp:horder), [the paired-cell count or count sequence](hyp:m), [strict positivity of each paired-cell count](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the complete balanced-partition certificate](hyp:hpartition), [the curvature-dependent balancing cap](hyp:hbalance). The independent raw base p0/q0 carries only the analytic paths; statistical p/q, nuisances, target and model retain their original definitions. -/
noncomputable def GenericAnchorCase2AffineGapCertificate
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model p0 q0 normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) p0 q0 valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat p0 q0
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)
    (h_affine : Assumptions.MixedBiasAffineScore ρ)
    (h_score : ∀ PQ ∈ model, Definitions.ScoreMoment PQ.1 γ ρ)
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
    : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    {N₀ : ℕ // ∀ N ≥ N₀, ∀ signs : Fin (m N) → Bool,
      let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
      let ab := Definitions.Case1Scales (εα N) (εγ N) L₁ L₂ Lχ₂ I a₀
      let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2
      χ PQ.1 PQ.2 - χ Phat Qhat ≥ I * ab.1 * ab.2 / 4} := by
  classical
  have h := GenericAnchorCase2AffineFunctionalGapAE
    (Z₁ := Z₁)
    (Z₂ := Z₂)
    (W := W)
    (μ₁ := μ₁)
    (μ₂ := μ₂)
    (μW := μW)
    (M := M)
    (p := p)
    (q := q)
    (coupling := coupling)
    (Phat := Phat)
    (Qhat := Qhat)
    (normG := normG)
    (normK := normK)
    (m₁ := m₁)
    (ρ := ρ)
    (νm := νm)
    (νρ := νρ)
    (domain := domain)
    (γClass := γClass)
    (αClass := αClass)
    (Γγ := Γγ)
    (Γα := Γα)
    (valueγ := valueγ)
    (valueα := valueα)
    (Φ := Φ)
    (d₀ := d₀)
    (d₁ := d₁)
    (e₀ := e₀)
    (e₁ := e₁)
    (dc := dc)
    (r := r)
    (ct := ct)
    (L₁ := L₁)
    (L₂ := L₂)
    (Lχ₂ := Lχ₂)
    (Lχ₃ := Lχ₃)
    (b₀ := b₀)
    (b₁ := b₁)
    (cmin := cmin)
    (ξ := ξ)
    (p0 := p0)
    (q0 := q0)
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
    (h_invariant := h_invariant)
    (h_rectangle := h_rectangle)
    (h_mixed := h_mixed)
    (h_parametric := h_parametric)
    (h_owner := h_owner)
    (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant)
    (h_modulation := h_modulation)
    (h_affine := h_affine)
    (h_score := h_score)
    (a₀ := a₀)
    (ha₀ := ha₀)
    (hcap := hcap)
    (εγ := εγ)
    (εα := εα)
    (hvanish := hvanish)
    (horder := horder)
    (m := m)
    (hm := hm)
    (B := B)
    (hB := hB)
    (hpartition := hpartition)
    (hbalance := hbalance)
  exact ⟨Classical.choose h,Classical.choose_spec h⟩

end Papers.GeneralFunctional.RawCommonVersionsProposal



end AffineRiskPart0

-- ADDITIVE AFFINE INPUT formalization/checks/current_alignment_repair_v2/raw_affine_case2_risk/GenericAnchorCase2AffineFeasibleAE.UNCOMPILED.lean
section AffineRiskPart1


open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RawCommonVersionsProposal
open Case2RiskComponents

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
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


open Case1FeasibilityComponents



set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- [The affine-score Case2 alternatives belong to the original fitted uncertainty class with the stated nuisance budgets and density-distance bounds.](goal) Use [the nuisance-radius sequences](hyp:εγ,εα), [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the vanishing nuisance radii](hyp:hvanish), [the non-strict auxiliary-radius bound by the regression radius](hyp:horder), [the positive paired-partition size at each sample index](hyp:m), [positivity of each paired-partition size](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the complete balanced-partition certificate](hyp:hpartition), [the curvature-dependent balancing cap](hyp:hbalance). -/
lemma GenericAnchorCase2AffineFeasibleAE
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p0) (q0) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) (p0) (q0) valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p0) (q0)
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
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
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p0) (q0) Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ signs : Fin (m N) → Bool,
      let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
      let ab := Definitions.Case1Scales (εα N) (εγ N) L₁ L₂ Lχ₂ I a₀
      let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2
      PQ ∈ fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N) ∧
        densityDistance ((μ₁.prod μ₂).prod μW)
          (Definitions.Case1Alternatives (p0) (q0) dd.1 dd.2 ψ ab.1 ab.2).1
          (p0) ≤ ENNReal.ofReal (r / 2) ∧
        densityDistance (μ₁.prod μ₂)
          (Definitions.Case1Alternatives (p0) (q0) dd.1 dd.2 ψ ab.1 ab.2).2
          (q0) ≤ ENNReal.ofReal (r / 2) := by
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hLχ₂ : 0 < Lχ₂ := h_neighborhood.2.2.2.2.1
  have hLχ₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  have hcaps : a₀ ≤ 1 ∧ a₀ ≤ r/4 ∧ a₀ ≤ b₀/4 ∧ a₀ ≤ ct/4 := by simpa only [le_min_iff] using hcap
  have hr4 : 4*a₀ ≤ r := by linarith [hcaps.2.1]
  have hct4 : 4*a₀ ≤ ct := by linarith [hcaps.2.2.2]
  have hfd₀ := (h_directions.2 e₀ (by simp)).1
  have hfd₁ := (h_directions.2 e₁ (by simp)).1
  have hdd := oriented_finite_and_norm μ₁ μ₂ μW normG normK h_normG h_normK Phat Qhat χ e₀ e₁ hfd₀ hfd₁
  refine ⟨0,?_⟩
  intro N _hN signs
  let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
  let ab := Definitions.Case1Scales (εα N) (εγ N) L₁ L₂ Lχ₂ I a₀
  let a := ab.1
  let b := ab.2
  let u₀ := modulateRaw ψ dd.1
  let u₁ := modulateRaw ψ dd.2
  let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ a b
  have hRect := case1_selected_rectangle μ₁ μ₂ μW M model Phat Qhat (p0) (q0) normG normK χ e₀ e₁ ct Lχ₃ a₀
    hLχ₃ ha₀ hbalance (fun ψ hm hb => (h_rectangle ψ hm hb).2) Φ (hm N) (B N) (hB N) (hpartition N) signs
  have hSc := scale_bounds (εα N) (εγ N) L₁ L₂ Lχ₂ I a₀ hL₁ hL₂ hLχ₂ hRect.1 ha₀
  have ha : 0 ≤ a := hSc.1
  have hb : 0 ≤ b := hSc.2.1
  have hba : b ≤ a := hSc.2.2.1
  have haa : a ≤ a₀ := hSc.2.2.2.1
  have hbb : b ≤ a₀ := hba.trans haa
  have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable (hm N) (B N) (hB N) signs
  have hbψ (x : Z₁) : |ψ x| ≤ 1 := by
    have hh := PairedBumpComponents.bump_square_one (hm N) (B N) (hB N) signs x
    change ψ x^2=1 at hh
    nlinarith [sq_abs (ψ x),abs_nonneg (ψ x)]
  have hu₀ := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK
    dd.1 hdd.1 hdd.2.2.1 ψ hmψ hbψ
  have hu₁ := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK
    dd.2 hdd.2.1 hdd.2.2.2 ψ hmψ hbψ
  obtain ⟨hBaseA,R,S,_hR,_hS,hBaseM,hDom₀,hDom₁⟩ := two_coordinate_domains μ₁ μ₂ μW normG normK M model Phat Qhat
    (p0) (q0) u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2 hu₀.2.1 hu₁.2.1 r ct a₀ a b ha₀ ha hb haa hbb hr4 hct4 hRect.2
  have hs : |a| ≤ ct := by rw [abs_of_nonneg ha]; linarith
  have ht : |b| ≤ ct := by rw [abs_of_nonneg hb]; linarith
  let pM := Definitions.affineDensity (p0) u₀.1 a
  let qM := Definitions.affineDensity (q0) u₀.2 a
  let pF := Definitions.twoParameterDensity (p0) u₀.1 u₁.1 a b
  let qF := Definitions.twoParameterDensity (q0) u₀.2 u₁.2 a b
  have hFinalAd : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model PQ.1 PQ.2 pF qF :=
    rawAlternativeLaws_admissible μ₁ μ₂ μW M model Phat Qhat (p0) (q0) dd.1 dd.2 ψ ct hRect.2 a b hs ht
  have hOwnA := actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
    Phat Qhat (p0) (q0) h_anchor
  have hOwnM := actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner R S pM qM hBaseM.1
  have hOwnF := actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner PQ.1 PQ.2 pF qF hFinalAd
  let gA := rawGamma valueγ (p0) (q0)
  let gM := rawGamma valueγ pM qM
  let gF := rawGamma valueγ pF qF
  let aA := rawAlpha valueα (p0) (q0)
  let aM := rawAlpha valueα pM qM
  let aF := rawAlpha valueα pF qF
  have hgA : AEStronglyMeasurable gA (μ₁.prod μ₂) := hOwnA.2.2.1
  have haA : AEStronglyMeasurable aA (μ₁.prod μ₂) := hOwnA.2.2.2.1
  have hRepMarg := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW Phat (p0) h_anchor.2.1
  have hACa : (trainingMarginal Phat : Measure _) ≪ μ₁.prod μ₂ := by
    rw [← hRepMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hgM : AEStronglyMeasurable gM (trainingMarginal Phat : Measure _) := (hOwnM.2.2.1).mono_ac hACa
  have haM : AEStronglyMeasurable aM (trainingMarginal Phat : Measure _) := (hOwnM.2.2.2.1).mono_ac hACa
  have hgF : AEStronglyMeasurable gF (trainingMarginal Phat : Measure _) := (hOwnF.2.2.1).mono_ac hACa
  have haF : AEStronglyMeasurable aF (trainingMarginal Phat : Measure _) := (hOwnF.2.2.2.1).mono_ac hACa
  let Dg₀ := l2First (μ₁.prod μ₂) (rawGamma valueγ) (p0) (q0) u₀
  let Da₀ := l2First (μ₁.prod μ₂) (rawAlpha valueα) (p0) (q0) u₀
  let Dg₁ := l2First (μ₁.prod μ₂) (rawGamma valueγ) pM qM u₁
  let Da₁ := l2First (μ₁.prod μ₂) (rawAlpha valueα) pM qM u₁
  have hDg₀ : AEStronglyMeasurable Dg₀ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p0) (q0) u₀)).aestronglyMeasurable
  have hDa₀ : AEStronglyMeasurable Da₀ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawAlpha valueα) (p0) (q0) u₀)).aestronglyMeasurable
  have hDg₁ : AEStronglyMeasurable Dg₁ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) pM qM u₁)).aestronglyMeasurable
  have hDa₁ : AEStronglyMeasurable Da₁ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawAlpha valueα) pM qM u₁)).aestronglyMeasurable
  have hBound₀ := (h_nuisanceBounds Phat Qhat (p0) (q0) hBaseA).1 u₀ hDom₀.1
  have hBound₁ := (h_nuisanceBounds R S pM qM hBaseM).1 u₁ hDom₁.1
  have hRem₀ := h_remainder Phat Qhat (p0) (q0) hBaseA u₀ (2*a₀) a hDom₀
  have hRem₁ := h_remainder R S pM qM hBaseM u₁ (2*a₀) b hDom₁
  have hpF : Definitions.affineDensity pM u₁.1 b = pF := by funext x; rfl
  have hqF : Definitions.affineDensity qM u₁.2 b = qF := by funext x; rfl
  rw [hpF,hqF] at hRem₁
  have hStep₀ := paired_unit_step_error (trainingMarginal Phat) gA gM aA aM Dg₀ Da₀
    (hgA.mono_ac hACa) hgM (haA.mono_ac hACa) haM hDg₀ hDa₀
    a L₁ L₂ (rawDirectionNorm μ₁ μ₂ μW normG normK u₀) hL₁.le hL₂.le ⟨ENNReal.toReal_nonneg,hu₀.2.1⟩ hBound₀ hRem₀
  have hStep₁ := paired_unit_step_error (trainingMarginal Phat) gM gF aM aF Dg₁ Da₁
    hgM hgF haM haF hDg₁ hDa₁
    b L₁ L₂ (rawDirectionNorm μ₁ μ₂ μW normG normK u₁) hL₁.le hL₂.le ⟨ENNReal.toReal_nonneg,hu₁.2.1⟩ hBound₁ hRem₁
  have haInv : aM =ᵐ[μ₁.prod μ₂] aA :=
    AEInvariantComponents.normalized_alpha_invariant_ae μ₁ μ₂ μW normG normK
      (p0) (q0) valueα e₀ ψ
      (AEInvariantComponents.paired_bump_range_finite (hm N) (B N) (hB N) signs)
      a ct hbψ hs (fun t ht => (h_invariant t ht).2)
  have haInvActual : aM =ᵐ[(trainingMarginal Phat : Measure _)] aA := hACa.ae_le haInv
  let Cg := L₁*(a+b)+L₂*(a+b)^2
  let Ca := L₁*b+L₂*b^2
  have hGamma : eLpNorm (fun z => gF z-gA z) 2 (trainingMarginal Phat : Measure _) ≤ ENNReal.ofReal Cg := by
    have h0 : eLpNorm (fun z => gM z-gA z) 2 (trainingMarginal Phat : Measure _) ≤ ENNReal.ofReal (L₁*a+L₂*a^2) := by
      simpa only [abs_of_nonneg ha] using hStep₀.1
    have h1 : eLpNorm (fun z => gF z-gM z) 2 (trainingMarginal Phat : Measure _) ≤ ENNReal.ofReal (L₁*b+L₂*b^2) := by
      simpa only [abs_of_nonneg hb] using hStep₁.1
    have hC0 : 0 ≤ L₁*a+L₂*a^2 := add_nonneg (mul_nonneg hL₁.le ha) (mul_nonneg hL₂.le (sq_nonneg a))
    have hC1 : 0 ≤ L₁*b+L₂*b^2 := add_nonneg (mul_nonneg hL₁.le hb) (mul_nonneg hL₂.le (sq_nonneg b))
    have hTwo := two_step_error (trainingMarginal Phat : Measure _) gA gM gF (hgA.mono_ac hACa) hgM hgF
      (L₁*a+L₂*a^2) (L₁*b+L₂*b^2) hC0 hC1 h0 h1
    apply hTwo.trans
    apply ENNReal.ofReal_le_ofReal
    dsimp only [Cg]
    nlinarith [mul_nonneg hL₂.le (mul_nonneg ha hb)]
  have hAlpha : eLpNorm (fun z => aF z-aA z) 2 (trainingMarginal Phat : Measure _) ≤ ENNReal.ofReal Ca := by
    have hNorm : eLpNorm (fun z => aF z-aA z) 2 (trainingMarginal Phat : Measure _) =
        eLpNorm (fun z => aF z-aM z) 2 (trainingMarginal Phat : Measure _) :=
      eLpNorm_congr_ae (haInvActual.mono fun z hz => by
        change aF z-aA z = aF z-aM z
        rw [hz])
    rw [hNorm]
    simpa only [abs_of_nonneg hb] using hStep₁.2
  have hDP := two_parameter_distance ((μ₁.prod μ₂).prod μW) (p0) u₀.1 u₁.1 hu₀.1.1 hu₁.1.1 hu₀.2.2.1 hu₁.2.2.1 a b
  have hDQ := two_parameter_distance (μ₁.prod μ₂) (q0) u₀.2 u₁.2 hu₀.1.2.2.1 hu₁.1.2.2.1 hu₀.2.2.2 hu₁.2.2.2 a b
  have hDPr : densityDistance ((μ₁.prod μ₂).prod μW) pF (p0) ≤ ENNReal.ofReal (r/2) := by
    apply hDP.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.1]
  have hDQr : densityDistance (μ₁.prod μ₂) qF (q0) ≤ ENNReal.ofReal (r/2) := by
    apply hDQ.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.1]
  have hb₀ : 0 < b₀ := h_density.2.2.1
  have hDPb : densityDistance ((μ₁.prod μ₂).prod μW) pF (p0) ≤ ENNReal.ofReal b₀ := by
    apply hDP.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.2.1]
  have hJoint := measure_le_twice ((μ₁.prod μ₂).prod μW) Phat PQ.1 (p0) pF h_density.1 hFinalAd.2.1 b₀ hb₀
    (h_density.2.2.2.2.1.mono fun _ hz => hz.1) hDPb
  have hMarg := training_marginal_domination Phat PQ.1 hJoint
  have hAC : (trainingMarginal PQ.1 : Measure _) ≪ μ₁.prod μ₂ :=
    (Measure.absolutelyContinuous_of_le_smul hMarg).trans hACa
  have hGc := l2_transfer_twice (trainingMarginal PQ.1 : Measure _) (trainingMarginal Phat : Measure _) hMarg (fun z => gF z-gA z) Cg hGamma
  have hAc := l2_transfer_twice (trainingMarginal PQ.1 : Measure _) (trainingMarginal Phat : Measure _) hMarg (fun z => aF z-aA z) Ca hAlpha
  have hCal := error_calibration a b L₁ L₂ ha hb hba (haa.trans hcaps.1) hL₁.le hL₂.le
  have hGbudget : 2*Cg ≤ (εγ N : ℝ) := hCal.2.trans hSc.2.2.2.2.1
  have hAbudget : 2*Ca ≤ (εα N : ℝ) := hCal.1.trans hSc.2.2.2.2.2.1
  have hGe : eLpNorm (fun z => gA z-gF z) 2 (trainingMarginal PQ.1 : Measure _) ≤ (εγ N : ℝ≥0∞) := by
    have heq : (fun z => gA z-gF z) = -(fun z => gF z-gA z) := by funext z; simp only [Pi.neg_apply]; ring
    rw [heq,eLpNorm_neg]
    simpa using hGc.trans (ENNReal.ofReal_le_ofReal hGbudget)
  have hAe : eLpNorm (fun z => aA z-aF z) 2 (trainingMarginal PQ.1 : Measure _) ≤ (εα N : ℝ≥0∞) := by
    have heq : (fun z => aA z-aF z) = -(fun z => aF z-aA z) := by funext z; simp only [Pi.neg_apply]; ring
    rw [heq,eLpNorm_neg]
    simpa using hAc.trans (ENNReal.ofReal_le_ofReal hAbudget)
  have hAnchorG : gA =ᵐ[(trainingMarginal PQ.1 : Measure _)] γ Phat :=
    hAC.ae_le hOwnA.2.2.2.2.1
  have hAnchorA : aA =ᵐ[(trainingMarginal PQ.1 : Measure _)] α Phat Qhat :=
    hAC.ae_le hOwnA.2.2.2.2.2
  have hGeStat : eLpNorm (fun z => γ Phat z-gF z) 2 (trainingMarginal PQ.1 : Measure _) ≤
      (εγ N : ℝ≥0∞) := by
    have hEq : (fun z => γ Phat z-gF z) =ᵐ[(trainingMarginal PQ.1 : Measure _)] (fun z => gA z-gF z) := by
      filter_upwards [hAnchorG] with z hz
      rw [hz]
    rw [eLpNorm_congr_ae hEq]
    exact hGe
  have hAeStat : eLpNorm (fun z => α Phat Qhat z-aF z) 2 (trainingMarginal PQ.1 : Measure _) ≤
      (εα N : ℝ≥0∞) := by
    have hEq : (fun z => α Phat Qhat z-aF z) =ᵐ[(trainingMarginal PQ.1 : Measure _)] (fun z => aA z-aF z) := by
      filter_upwards [hAnchorA] with z hz
      rw [hz]
    rw [eLpNorm_congr_ae hEq]
    exact hAe
  have hClass := fitted_membership_of_raw_errors μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
    PQ.1 PQ.2 pF qF hFinalAd (γ Phat) (α Phat Qhat) hOwnA.1 hOwnA.2.1
    (εγ N) (εα N) hAC hGeStat hAeStat
  exact ⟨hClass,hDPr,hDQr⟩


end Papers.GeneralFunctional.RawCommonVersionsProposal

end AffineRiskPart1

-- ADDITIVE AFFINE INPUT formalization/checks/current_alignment_repair_v2/raw_affine_case2_risk/GenericAnchorCase2AffineHellingerAE.UNCOMPILED.lean
section AffineRiskPart2


open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RawCommonVersionsProposal
open Case2RiskComponents
open Case1FeasibilityComponents Case1HellingerComponents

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
local notation "χ" => Definitions.CsTargetFunctional m₁ γ




set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- [The original affine Case2 mixture satisfies the stated eventual Hellinger bound with the same capped amplitudes and testing-size choice.](goal) Use [the nuisance-radius sequences](hyp:εγ,εα), [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the vanishing nuisance radii](hyp:hvanish), [the non-strict auxiliary-radius bound by the regression radius](hyp:horder), [the positive paired-partition size at each sample index](hyp:m), [positivity of each paired-partition size](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the complete balanced-partition certificate](hyp:hpartition), [the curvature-dependent balancing cap](hyp:hbalance), [the prescribed testing-size relation](hyp:hsize). -/
lemma GenericAnchorCase2AffineHellingerAE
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p0) (q0) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) (p0) (q0) valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p0) (q0)
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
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
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p0) (q0) Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    (hsize : ∀ N, ∀ hN : 0 < N, m N = (Definitions.TestingParameters N hN ξ h_quantile).2.1)
    :
    let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 0 < N →
      let ab := Definitions.Case1Scales (εα N) (εγ N) L₁ L₂ Lχ₂ I a₀
      let alternatives := fun signs =>
        let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
        rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2
      
      let prior := (PMF.uniformOfFintype (Fin (m N) → Bool)).toMeasure
      let μ := jointSampleLaw Phat Qhat N
      let mix := Measure.bind prior (fun signs =>
        jointSampleLaw (alternatives signs).1 (alternatives signs).2 N)
      Causalean.Stat.hellingerSqDensity (μ + mix)
        (fun x => (μ.rnDeriv (μ + mix) x).toReal)
        (fun x => (mix.rnDeriv (μ + mix) x).toReal) ≤ (2 * ξ - 1) ^ 2 / 4 := by
  classical
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hLχ₂ : 0 < Lχ₂ := h_neighborhood.2.2.2.2.1
  have hLχ₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  have hcaps : a₀ ≤ 1 ∧ a₀ ≤ r/4 ∧ a₀ ≤ b₀/4 ∧ a₀ ≤ ct/4 := by simpa only [le_min_iff] using hcap
  have hfd₀ := (h_directions.2 e₀ (by simp)).1
  have hfd₁ := (h_directions.2 e₁ (by simp)).1
  have hdd := oriented_finite_and_norm μ₁ μ₂ μW normG normK h_normG h_normK Phat Qhat χ e₀ e₁ hfd₀ hfd₁
  have hdn₀ := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.1 hdd.1 hdd.2.2.1
  have hdn₁ := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.2 hdd.2.1 hdd.2.2.2
  have hI : 0 < I := by
    have hden : 0 < 16*(Lχ₃+1) := by positivity
    have hh := (lt_div_iff₀ hden).mp (lt_of_lt_of_le ha₀ hbalance)
    simpa only [zero_mul] using hh
  refine ⟨0,?_⟩
  intro N _ hN
  let ab := Definitions.Case1Scales (εα N) (εγ N) L₁ L₂ Lχ₂ I a₀
  let a := ab.1
  let b := ab.2
  let d : (Z₁ × Z₂) × W → ℝ := fun x => a*dd.1.1 x+b*dd.2.1 x
  let e : Z₁ × Z₂ → ℝ := fun x => a*dd.1.2 x+b*dd.2.2 x
  let alternatives := fun signs => rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2
    (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b
  have hSc := scale_bounds (εα N) (εγ N) L₁ L₂ Lχ₂ I a₀ hL₁ hL₂ hLχ₂ hI ha₀
  have ha : 0 ≤ a := hSc.1
  have hb : 0 ≤ b := hSc.2.1
  have haa : a ≤ a₀ := hSc.2.2.2.1
  have hbb : b ≤ a₀ := hSc.2.2.1.trans haa
  have hd : Integrable d ((μ₁.prod μ₂).prod μW) := (hdd.1.2.1.const_mul a).add (hdd.2.1.2.1.const_mul b)
  have he : Integrable e (μ₁.prod μ₂) := (hdd.1.2.2.2.1.const_mul a).add (hdd.2.1.2.2.2.1.const_mul b)
  have hdN : eLpNorm d ⊤ ((μ₁.prod μ₂).prod μW) ≤ ENNReal.ofReal (b₀/2) := by
    have ht := two_parameter_distance ((μ₁.prod μ₂).prod μW) (fun _ => 0) dd.1.1 dd.2.1 hdd.1.1 hdd.2.1.1 hdn₀.1 hdn₁.1 a b
    have heq : (fun x => Definitions.twoParameterDensity (fun _ => 0) dd.1.1 dd.2.1 a b x - 0) = d := by funext x; simp [Definitions.twoParameterDensity,d]
    change eLpNorm _ ⊤ _ ≤ _ at ht
    rw [heq] at ht
    apply ht.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.2.1]
  have heN : eLpNorm e ⊤ (μ₁.prod μ₂) ≤ ENNReal.ofReal (b₀/2) := by
    have ht := two_parameter_distance (μ₁.prod μ₂) (fun _ => 0) dd.1.2 dd.2.2 hdd.1.2.2.1 hdd.2.1.2.2.1 hdn₀.2 hdn₁.2 a b
    have heq : (fun x => Definitions.twoParameterDensity (fun _ => 0) dd.1.2 dd.2.2 a b x - 0) = e := by funext x; simp [Definitions.twoParameterDensity,e]
    change eLpNorm _ ⊤ _ ≤ _ at ht
    rw [heq] at ht
    apply ht.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.2.1]
  have hpart : Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p0) (q0) Φ dd.1 dd.2 (B N) := hpartition N
  have hpB := (hpart.2.2.1 (p0) (by simp)).2
  have hqB := (hpart.2.2.2.1 (q0) (by simp)).2
  have hdB (i : Fin (m N)) : (∫ x in {x | x.1.1 ∈ B N (i,true)}, d x ∂(μ₁.prod μ₂).prod μW) =
      ∫ x in {x | x.1.1 ∈ B N (i,false)}, d x ∂(μ₁.prod μ₂).prod μW := by
    apply balanced_linear_combination _ _ _ dd.1.1 dd.2.1 hdd.1.2.1 hdd.2.1.2.1
    · exact ((hpart.2.2.1 dd.1.1 (by simp)).2 (i,true)).trans ((hpart.2.2.1 dd.1.1 (by simp)).2 (i,false)).symm
    · exact ((hpart.2.2.1 dd.2.1 (by simp)).2 (i,true)).trans ((hpart.2.2.1 dd.2.1 (by simp)).2 (i,false)).symm
  have heB (i : Fin (m N)) : (∫ x in {x | x.1 ∈ B N (i,true)}, e x ∂μ₁.prod μ₂) =
      ∫ x in {x | x.1 ∈ B N (i,false)}, e x ∂μ₁.prod μ₂ := by
    apply balanced_linear_combination _ _ _ dd.1.2 dd.2.2 hdd.1.2.2.2.1 hdd.2.1.2.2.2.1
    · exact ((hpart.2.2.2.1 dd.1.2 (by simp)).2 (i,true)).trans ((hpart.2.2.2.1 dd.1.2 (by simp)).2 (i,false)).symm
    · exact ((hpart.2.2.2.1 dd.2.2 (by simp)).2 (i,true)).trans ((hpart.2.2.2.1 dd.2.2 (by simp)).2 (i,false)).symm
  have hAd (signs : Fin (m N) → Bool) := case1_scaled_laws_admissible μ₁ μ₂ μW M model Phat Qhat (p0) (q0) normG normK χ e₀ e₁ ct Lχ₃ a₀
    hLχ₃ ha₀ hbalance (fun ψ hm hb => (h_rectangle ψ hm hb).2) Φ (hm N) (B N) (hB N) (hpartition N) signs L₁ L₂ Lχ₂ hL₁ hL₂ hLχ₂ (εα N) (εγ N) hcaps.2.2.2
  have hPRep (signs : Fin (m N) → Bool) : RepresentsDensity ((μ₁.prod μ₂).prod μW) (alternatives signs).1
      (fun x => p0 x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1.1*d x) := by
    have heq : (Definitions.Case1Alternatives (p0) (q0) dd.1 dd.2
      (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).1 =
      (fun x => p0 x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1.1*d x) := by
      funext x
      simp only [Definitions.Case1Alternatives,Definitions.twoParameterDensity,modulateRaw,d]
      ring
    exact heq ▸ (hAd signs).2.1
  have hQRep (signs : Fin (m N) → Bool) : RepresentsDensity (μ₁.prod μ₂) (alternatives signs).2
      (fun x => q0 x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1*e x) := by
    have heq : (Definitions.Case1Alternatives (p0) (q0) dd.1 dd.2
      (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).2 =
      (fun x => q0 x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1*e x) := by
      funext x
      simp only [Definitions.Case1Alternatives,Definitions.twoParameterDensity,modulateRaw,e]
      ring
    exact heq ▸ (hAd signs).2.2.1
  have hsz := testing_size_bounds N hN ξ h_quantile
  rw [← hsize N hN] at hsz
  have hbound := Case1HellingerComponents.heterogeneous_paired_bound ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    Phat Qhat (fun signs => (alternatives signs).1) (fun signs => (alternatives signs).2)
    (p0) d (q0) e (fun x => x.1.1) Prod.fst (B N) (hB N) N (hm N) hsz.2.1 hsz.1
    h_density.1 h_density.2.1 (measurable_fst.comp measurable_fst) measurable_fst hd he hpB hqB hdB heB hPRep hQRep
    b₀ h_density.2.2.1 (h_density.2.2.2.2.1.mono fun _ hx => hx.1) (h_density.2.2.2.2.2.mono fun _ hx => hx.1) hdN heN
  have hδ : 0 ≤ (2*ξ-1)^2/4 := by positivity
  have hfinal := hbound.trans (ENNReal.ofReal_le_ofReal hsz.2.2.2)
  apply (ENNReal.ofReal_le_ofReal_iff hδ).mp
  exact hfinal





end Papers.GeneralFunctional.RawCommonVersionsProposal

end AffineRiskPart2

-- ADDITIVE AFFINE INPUT formalization/checks/current_alignment_repair_v2/raw_affine_case2_risk/GenericAnchorCase2AffineProductRiskAE.UNCOMPILED.lean
section AffineRiskPart3


open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RawCommonVersionsProposal
open Case1RiskComponents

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
local notation "χ" => Definitions.CsTargetFunctional m₁ γ




set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- [The generic raw-anchor affine Case2 alternatives yield the nuisance-error-product minimax lower bound on the unchanged original fitted class under the same vanishing-radius and floor conditions and non-strict reversed radius ordering.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the affine score condition](hyp:h_affine), [the source zero conditional score moment](hyp:h_score). -/
lemma GenericAnchorCase2AffineProductRiskAE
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p0) (q0) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) (p0) (q0) valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p0) (q0)
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)

    (h_affine : Assumptions.MixedBiasAffineScore ρ)
    (h_score : ∀ PQ ∈ model, Definitions.ScoreMoment PQ.1 γ ρ)
    : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα →
      Assumptions.Case1RadiusOrder εα εγ →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ))) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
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
  obtain ⟨Nf,hFeas⟩ := GenericAnchorCase2AffineFeasibleAE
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
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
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
  obtain ⟨Nh,hHell⟩ := GenericAnchorCase2AffineHellingerAE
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
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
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
    (m := m) (hm := hm) (B := B) (hB := hB) (hpartition := hPart) (hbalance := hbalance) (hsize := hsize)
  obtain ⟨Ng,hGap⟩ := GenericAnchorCase2AffineFunctionalGapAE
    (p0 := p0) (q0 := q0)
    (h_affine := h_affine) (h_score := h_score)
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
  let N₀ := max Nf (max Nh (max Ng Nprod))
  refine ⟨N₀,?_⟩
  intro N hNN hN
  have hNBounds : Nf ≤ N ∧ Nh ≤ N ∧ Ng ≤ N ∧ Nprod ≤ N := by simpa only [N₀,max_le_iff] using hNN
  let ab := Definitions.Case1Scales (εα N) (εγ N) L₁ L₂ Lχ₂ I a₀
  let alternatives := fun signs => rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2
    (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) ab.1 ab.2
  let classN := fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)
  have hSelectedAnchor := Case1FeasibilityComponents.feasibleModel_selected_admissible
    μ₁ μ₂ μW M p q coupling Phat Qhat h_anchor.1
  have hMeas := h_owner.selected_measurable Phat Qhat hSelectedAnchor
  have hAnchor : (Phat,Qhat) ∈ classN := by
    refine ⟨h_anchor.1,hMeas.1,hMeas.2,hMeas.1,hMeas.2,?_,?_⟩ <;> simp [l2Error]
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

end Papers.GeneralFunctional.RawCommonVersionsProposal

end AffineRiskPart3

-- ADDITIVE AFFINE INPUT formalization/checks/current_alignment_repair_v2/raw_affine_case2_risk/SourceLawCase2AffineProductRiskAE.UNCOMPILED.lean
section AffineRiskPart4


open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RawCommonVersionsProposal
open Case1RiskComponents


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


/-- [Law-level source feasibility and invariance give the full nuisance-product plus inverse-square-root minimax rate on the unchanged original fitted class in the non-strict reversed radius regime, with a common raw presentation chosen before all radius sequences.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the source nuisance-class invariance](hyp:h_invariant), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the affine score condition](hyp:h_affine), [the source zero conditional score moment](hyp:h_score). -/
lemma SourceLawCase2AffineProductRiskAE
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p Phat) (q Qhat) b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r valueγ valueα L₁ L₂)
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : LawInvariantComponents.LawInvariantDirections μ₁ μ₂ μW Phat Qhat γClass αClass d₀ e₀ ct)
    (h_rectangle : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)

    (h_affine : Assumptions.MixedBiasAffineScore ρ)
    (h_score : ∀ PQ ∈ model, Definitions.ScoreMoment PQ.1 γ ρ)
    : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα →
      Assumptions.Case1RadiusOrder εα εγ →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  classical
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
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK Phat valueγ valueα L₁ L₂) h_nuisanceBounds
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
  have hInvariantNew := commonMain_raw_invariance μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
    γClass αClass Γγ Γα valueγ valueα h_owner h_invariant
  have hRectangleNew := commonMain_rectangles μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
  have hMixedNew := commonMain_mixed_curvature μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle χ h_mixed
  have hModulationNew := commonMain_modulation μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle dc h_modulation
  obtain ⟨Cnp,hCnp,hProduct⟩ := GenericAnchorCase2AffineProductRiskAE
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (d₀ := C.e 0) (d₁ := C.e 1) (e₀ := C.e 2) (e₁ := C.e 3) (dc := dc)
    (r := r) (ct := c) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (b₀ := b₀) (b₁ := b₁) (cmin := cmin) (ξ := ξ) (p0 := C.p0) (q0 := C.q0)
    C.anchor_admissible h_normG h_normK h_normModG h_normModK hDensityNew hNeighborhoodNew
    hC2New hBoundsNew hTaylorNew hChangeNew hTargetNew hHessianNew h_nontrivial h_convex
    h_slice h_riesz h_integrable h_representation hDominatedNew hDirectionsNew hInvariantNew
    hRectangleNew hMixedNew h_parametric h_owner h_quantile h_floorConstant hModulationNew h_affine h_score
  obtain ⟨Cp,hCp,hParam⟩ := ParametricRateComponents.parametric_rootn_convex
    (h_anchor := h_anchor) (h_normG := h_normG) (h_normK := h_normK) (h_convex := h_convex)
    (h_density := ⟨b₀,b₁,h_density⟩) (h_neighborhood := h_neighborhood) (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds) (h_remainder := h_remainder) (h_change := h_change)
    (h_targetC2 := h_targetC2) (h_hessian := h_hessian) (h_parametric := ⟨dc,h_parametric⟩)
    (h_quantile := h_quantile) (h_floorConstant := h_floorConstant) (h_owner := h_owner)
  let Cfinal := min Cnp Cp/2
  have hCfinal : 0 < Cfinal := div_pos (lt_min hCnp hCp) (by norm_num)
  refine ⟨Cfinal,hCfinal,?_⟩
  intro εγ εα hReg hOrder
  obtain ⟨Nnp,hProductN⟩ := hProduct εγ εα hReg hOrder
  obtain ⟨Np,hParamN⟩ := hParam εγ εα (Case1RiskComponents.example_floor_for_parametric cmin εγ εα hReg)
  refine ⟨max Nnp Np,?_⟩
  intro N hNN hN
  have hRP := hProductN N ((le_max_left _ _).trans hNN) hN
  have hRR := hParamN N ((le_max_right _ _).trans hNN) hN
  let u := (εγ N : ℝ)*(εα N : ℝ)
  let v := (Real.sqrt (N : ℝ))⁻¹
  have hu : 0 ≤ u := mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  have hv : 0 ≤ v := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hCombine := Case1RiskComponents.combine_product_and_rootn Cnp Cp u v hu hv
  have hMax : max (ENNReal.ofReal (Cnp*u)) (ENNReal.ofReal (Cp*v)) ≤
      Definitions.CsMinimaxRisk χ N hN ξ ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩
        (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) :=
    max_le (by simpa only [u,mul_assoc] using hRP) (by simpa only [v,div_eq_mul_inv] using hRR)
  change ENNReal.ofReal (Cfinal*(u+v)) ≤ _
  apply (ENNReal.ofReal_le_ofReal hCombine).trans
  rw [ENNReal.ofReal_max]
  exact hMax

end Papers.GeneralFunctional.RawCommonVersionsProposal


end AffineRiskPart4
