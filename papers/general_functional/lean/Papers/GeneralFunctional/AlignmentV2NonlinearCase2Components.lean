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
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.SimpRw
public import Papers.GeneralFunctional.LawInvariantComponents
public import Papers.GeneralFunctional.Helpers.TargetRegularity
public import Papers.GeneralFunctional.Helpers.Representation
public import Papers.GeneralFunctional.ParametricPathComponents
public import Papers.GeneralFunctional.Helpers.Alternatives
public import Papers.GeneralFunctional.BumpPresentationComponents
public import Papers.GeneralFunctional.Helpers.Risk
public import Papers.GeneralFunctional.FixedKernelLowerSourceComponents
public import Papers.GeneralFunctional.AECase2RiskComponents
public import Papers.GeneralFunctional.AlignmentV2CommonMainComponents

/-!
# AlignmentV2NonlinearCase2Components

Existing source interfaces and checked proofs, exported through the module system.
-/

@[expose] public section

section GenericCase2AssemblyPart0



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

end GenericCase2AssemblyPart0


section GenericCase2AssemblyPart1


open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RawCommonVersionsProposal

/-- For [the reference measures](hyp:μ₁,μ₂,μW), [the admitted raw slice class](hyp:M), [the ORIGINAL law-pair model](hyp:model), [the original model density representation functions](hyp:p,q), [the actual anchor laws](hyp:Phat,Qhat), and [independent raw anchor densities](hyp:p0,q0), assume [their training density certificate](hyp:hp0), [their target density certificate](hyp:hq0), [the original density certificates at every model pair](hyp:hrep), [a raw direction](hyp:d), [the original path and modulation radii](hyp:r,rmod), [positive path radius](hyp:hr), [measurable integrable essentially bounded training and target direction components](hyp:hdg,hdk), [the original two-sided raw admissible path](hyp:hOriginal), [the actual law-level modulation property](hyp:hmod), [a first-coordinate multiplier](hyp:ψ), [its measurability](hyp:hψ), [its sign-valued range](hyp:hSign), and [the centered modulated direction](hyp:hCenter). Then [the positive minimum of the two radii gives an actual sign-modulated diagonal presented rectangle on p0/q0 at half that minimum, without changing the original model or any statistical selector](goal). -/
lemma generic_presented_sign_diagonal_rectangle {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)
    (hp0 : RepresentsDensity ((μ₁.prod μ₂).prod μW) Phat p0)
    (hq0 : RepresentsDensity (μ₁.prod μ₂) Qhat q0)
    (hrep : ∀ PQ ∈ model, RepresentsDensity ((μ₁.prod μ₂).prod μW) PQ.1 (p PQ.1) ∧
      RepresentsDensity (μ₁.prod μ₂) PQ.2 (q PQ.2))
    (d : RawDirection (Z₁ × Z₂) W) (r rmod : ℝ) (hr : 0 < r)
    (hdg : Measurable d.1 ∧ Integrable d.1 ((μ₁.prod μ₂).prod μW) ∧
      eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) < ⊤)
    (hdk : Measurable d.2 ∧ Integrable d.2 (μ₁.prod μ₂) ∧ eLpNorm d.2 ⊤ (μ₁.prod μ₂) < ⊤)
    (hOriginal : ∀ u : ℝ, |u| ≤ r → ∃ P : ProbabilityMeasure ((Z₁ × Z₂) × W),
      ∃ Q : ProbabilityMeasure (Z₁ × Z₂), Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q
        (Definitions.affineDensity p0 d.1 u) (Definitions.affineDensity q0 d.2 u))
    (hmod : ModulationAtRadius μ₁ μ₂ μW model Phat Qhat d rmod)
    (ψ : Z₁ → ℝ) (hψ : Measurable ψ) (hSign : ∀ z, ψ z=1 ∨ ψ z=-1)
    (hCenter : RawCentered μ₁ μ₂ μW (modulateRaw ψ d)) :
    0 < min r rmod ∧ PresentedRectangle μ₁ μ₂ μW M model Phat Qhat p0 q0
      (modulateRaw ψ d) (modulateRaw ψ d) ((min r rmod)/2) ((min r rmod)/2) := by
  classical
  let ps := Function.update p Phat p0
  let qs := Function.update q Qhat q0
  have hP0 : ps Phat=p0 := by simp [ps]
  have hQ0 : qs Qhat=q0 := by simp [qs]
  have hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) Phat (ps Phat) := by
    simpa only [hP0] using hp0
  have hq : RepresentsDensity (μ₁.prod μ₂) Qhat (qs Qhat) := by
    simpa only [hQ0] using hq0
  have hRepresent : ∀ PQ ∈ model, RepresentsDensity ((μ₁.prod μ₂).prod μW) PQ.1 (ps PQ.1) ∧
      RepresentsDensity (μ₁.prod μ₂) PQ.2 (qs PQ.2) := by
    intro PQ hPQ
    constructor
    · by_cases h : PQ.1=Phat
      · simpa [ps,h] using hp0
      · simpa [ps,h] using (hrep PQ hPQ).1
    · by_cases h : PQ.2=Qhat
      · simpa [qs,h] using hq0
      · simpa [qs,h] using (hrep PQ hPQ).2
  have hOriginalAux : ∀ u : ℝ, |u| ≤ r → ∃ P : ProbabilityMeasure ((Z₁ × Z₂) × W),
      ∃ Q : ProbabilityMeasure (Z₁ × Z₂), Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q
        (Definitions.affineDensity (ps Phat) d.1 u) (Definitions.affineDensity (qs Qhat) d.2 u) := by
    simpa only [hP0,hQ0] using hOriginal
  have hResult := FixedKernelLowerRebased.PartitionGapScopeComponents.SignPresentation.presented_sign_diagonal_rectangle
    μ₁ μ₂ μW M model ps qs Phat Qhat hp hq hRepresent d r rmod hr hdg hdk
    hOriginalAux hmod ψ hψ hSign hCenter
  simpa only [hP0,hQ0] using hResult

end Papers.GeneralFunctional.RawCommonVersionsProposal


open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RawCommonVersionsProposal
open Filter
open scoped ENNReal NNReal Topology
open Papers.GeneralFunctional.Case2GapComponents Papers.GeneralFunctional.Case1FeasibilityComponents Papers.GeneralFunctional.Case1GapComponents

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




set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in

/-- [One positive cap gives the curvature-oriented quadratic target gap for every supplied paired partition satisfying the five specified balances, every nonnegative regression radius and every sign vector. The direction is the actual normalized source direction.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the nonzero diagonal target curvature](hyp:hpure). -/
lemma GenericAnchorCase2QuadraticGap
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
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat p0 q0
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
  have hConstRect := normalized_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK e₀ e₁ (fun _ => 1) ct
    (h_rectangle (fun _ => 1) measurable_const (fun _ => by norm_num)).2
    (by simpa only [modulateRaw_one] using hcd) (by simpa only [modulateRaw_one] using hce)
  simp only [modulateRaw_one] at hConstRect
  have hp00 (u v : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity p0 u.1 v.1 0 0=p0 := by funext x; simp [Definitions.twoParameterDensity]
  have hq00 (u v : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity q0 u.2 v.2 0 0=q0 := by funext x; simp [Definitions.twoParameterDensity]
  obtain ⟨rmod,hModOriginal⟩ := Papers.GeneralFunctional.FixedKernelLowerRebased.PartitionGapScopeComponents.SignPresentation.modulation_at_radius_of_standing_path
    μ₁ μ₂ μW model Phat Qhat e₀ (h_modulation e₀ (by simp))
  let c := (max 1 (rawDirectionNorm μ₁ μ₂ μW normG normK e₀))⁻¹
  have hc : |c| ≤ 1 := by
    rw [abs_of_pos (normalization_factor μ₁ μ₂ μW normG normK e₀).1]
    exact (normalization_factor μ₁ μ₂ μW normG normK e₀).2
  have hMod : ModulationAtRadius μ₁ μ₂ μW model Phat Qhat d rmod :=
    Papers.GeneralFunctional.FixedKernelLowerRebased.PartitionGapScopeComponents.SignPresentation.modulation_radius_preserved_by_small_scaling
      μ₁ μ₂ μW model Phat Qhat e₀ rmod c hc hModOriginal
  have hOriginal : ∀ s : ℝ, |s| ≤ ct → ∃ P : ProbabilityMeasure ((Z₁ × Z₂) × W),
      ∃ Q : ProbabilityMeasure (Z₁ × Z₂),Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q
        (Definitions.affineDensity p0 d.1 s) (Definitions.affineDensity q0 d.2 s) := by
    intro s hs
    obtain ⟨P,Q,_hP,_hQ,hA⟩ := hConstRect s 0 hs (by simpa using h_directions.1.le)
    have hpEq : Definitions.twoParameterDensity p0 d.1 e.1 s 0 = Definitions.affineDensity p0 d.1 s := by
      funext o
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    have hqEq : Definitions.twoParameterDensity q0 d.2 e.2 s 0 = Definitions.affineDensity q0 d.2 s := by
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
  have hctLe : ctSmall ≤ ct := (half_le_self (lt_min h_directions.1 hMod.1).le).trans (min_le_left _ _)
  have hHSmall := MainRateComponents.target_hessian_shrink_ct μ₁ μ₂ μW M model p0 q0
    normG normK r ctSmall ct χ Lχ₂ Lχ₃ hctLe h_hessian
  let t₀ := min 1 (min (r/4) (min (ctSmall/4) (|I|/(2*(Lχ₃+1)))))
  have ht₀ : 0 < t₀ := lt_min (by norm_num) (lt_min (by linarith [h_neighborhood.1])
    (lt_min (by linarith [h_directions.1]) (div_pos hIpos (by positivity))))
  have hr4 : 4*t₀ ≤ r := by
    have hh : t₀ ≤ r/4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hct4 : 4*t₀ ≤ ctSmall := by
    have hh : t₀ ≤ ctSmall/4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hSmall : Lχ₃*t₀ ≤ |I|/2 := by
    have hh : t₀ ≤ |I|/(2*(Lχ₃+1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hh' := (le_div_iff₀ (by positivity : 0 < 2*(Lχ₃+1))).mp hh
    nlinarith
  have hDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK d e hd he hnD hnE
    r ct t₀ 0 0 ht₀ (by simpa using ht₀.le) (by simpa using ht₀.le) hr4 (hct4.trans hctLe) hConstRect
  rw [hp00,hq00] at hDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hDom
  obtain ⟨δ,hδ,hSeg⟩ := hDom.2.1.2
  have hDiag := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat p0 p0 q0 q0 d r δ hδ hSeg
  have hCurvOriginal := target_second_as_slice_integral μ₁ μ₂ μW M model p0 q0 normG normK r m₁ γ Φ
    h_representation h_dominated Phat Qhat p0 q0 d d hDom.1 hDom.2.1 hDom.2.1 hDiag
  have hvD := Case1RiskComponents.slice_first_integrable_of_dominated μ₁ μ₂ μW M model p0 q0 normG normK r Φ h_dominated
    Phat Qhat p0 q0 d d hDom.1 hDom.2.1 hDom.2.1 hDiag
  have hvE := Case1RiskComponents.slice_first_integrable_of_dominated μ₁ μ₂ μW M model p0 q0 normG normK r Φ h_dominated
    Phat Qhat p0 q0 d e hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2
  have hpInt := DensityPresentationComponents.represented_density_integrable ((μ₁.prod μ₂).prod μW) Phat p0 h_anchor.2.1
  have hqInt := DensityPresentationComponents.represented_density_integrable (μ₁.prod μ₂) Qhat q0 h_anchor.2.2.1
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
  have hu := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK d hd hnd ψ hmψ hbψ
  have hc : RawCentered μ₁ μ₂ μW u := partition_direction_centered μ₁ μ₂ μW d hm B hB signs
    hd.2.1 hd.2.2.2.1 (hTraining d.1 (by right; rfl)) (hTarget d.2 (by right; rfl))
  have hRectData := generic_presented_sign_diagonal_rectangle
    μ₁ μ₂ μW M model p q Phat Qhat p0 q0 h_anchor.2.1 h_anchor.2.2.1 hRep d ct rmod h_directions.1
    ⟨hd.1,hd.2.1,hnD.1.trans_lt (by norm_num)⟩ ⟨hd.2.2.1,hd.2.2.2.1,hnD.2.trans_lt (by norm_num)⟩
    hOriginal hMod ψ hmψ hSign hc
  have hRect : PresentedRectangle μ₁ μ₂ μW M model Phat Qhat p0 q0 u u ctSmall ctSmall := hRectData.2
  have hAt := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK u u hu.1 hu.1 hu.2.2 hu.2.2
    r ctSmall t₀ 0 0 ht₀ (by simpa using ht₀.le) (by simpa using ht₀.le) hr4 hct4 hRect
  rw [hp00,hq00] at hAt
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hAt
  obtain ⟨δu,hδu,hSegu⟩ := hAt.2.1.2
  have hDiagu := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat p0 p0 q0 q0 u r δu hδu hSegu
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
  dsimp only
  simp only [rawAlternativeLaws,signedTwoParameterLaw,signedPathLaw_time_zero]
  change |I| *t^2/4 ≤ Real.sign I*(f t-χ Phat Qhat)
  exact hLower


set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- [One positive cap gives the curvature-oriented quadratic target gap for every supplied paired partition satisfying the five specified balances, every nonnegative regression radius and every sign vector. The direction is the actual normalized source direction.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the nonzero diagonal target curvature](hyp:hpure). -/
lemma GenericAnchorCase2QuadraticGapFromPartition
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
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model p0 q0 normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat p0 q0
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
  have hConstRect := normalized_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK e₀ e₁ (fun _ => 1) ct
    (h_rectangle (fun _ => 1) measurable_const (fun _ => by norm_num)).2
    (by simpa only [modulateRaw_one] using hcd) (by simpa only [modulateRaw_one] using hce)
  simp only [modulateRaw_one] at hConstRect
  have hp00 (u v : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity p0 u.1 v.1 0 0=p0 := by funext x; simp [Definitions.twoParameterDensity]
  have hq00 (u v : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity q0 u.2 v.2 0 0=q0 := by funext x; simp [Definitions.twoParameterDensity]
  obtain ⟨rmod,hModOriginal⟩ := Papers.GeneralFunctional.FixedKernelLowerRebased.PartitionGapScopeComponents.SignPresentation.modulation_at_radius_of_standing_path
    μ₁ μ₂ μW model Phat Qhat e₀ (h_modulation e₀ (by simp))
  let c := (max 1 (rawDirectionNorm μ₁ μ₂ μW normG normK e₀))⁻¹
  have hc : |c| ≤ 1 := by
    rw [abs_of_pos (normalization_factor μ₁ μ₂ μW normG normK e₀).1]
    exact (normalization_factor μ₁ μ₂ μW normG normK e₀).2
  have hMod : ModulationAtRadius μ₁ μ₂ μW model Phat Qhat d rmod :=
    Papers.GeneralFunctional.FixedKernelLowerRebased.PartitionGapScopeComponents.SignPresentation.modulation_radius_preserved_by_small_scaling
      μ₁ μ₂ μW model Phat Qhat e₀ rmod c hc hModOriginal
  have hOriginal : ∀ s : ℝ, |s| ≤ ct → ∃ P : ProbabilityMeasure ((Z₁ × Z₂) × W),
      ∃ Q : ProbabilityMeasure (Z₁ × Z₂),Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q
        (Definitions.affineDensity p0 d.1 s) (Definitions.affineDensity q0 d.2 s) := by
    intro s hs
    obtain ⟨P,Q,_hP,_hQ,hA⟩ := hConstRect s 0 hs (by simpa using h_directions.1.le)
    have hpEq : Definitions.twoParameterDensity p0 d.1 e.1 s 0 = Definitions.affineDensity p0 d.1 s := by
      funext o
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    have hqEq : Definitions.twoParameterDensity q0 d.2 e.2 s 0 = Definitions.affineDensity q0 d.2 s := by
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
  have hctLe : ctSmall ≤ ct := (half_le_self (lt_min h_directions.1 hMod.1).le).trans (min_le_left _ _)
  have hHSmall := MainRateComponents.target_hessian_shrink_ct μ₁ μ₂ μW M model p0 q0
    normG normK r ctSmall ct χ Lχ₂ Lχ₃ hctLe h_hessian
  let t₀ := min 1 (min (r/4) (min (ctSmall/4) (|I|/(2*(Lχ₃+1)))))
  have ht₀ : 0 < t₀ := lt_min (by norm_num) (lt_min (by linarith [h_neighborhood.1])
    (lt_min (by linarith [h_directions.1]) (div_pos hIpos (by positivity))))
  have hr4 : 4*t₀ ≤ r := by
    have hh : t₀ ≤ r/4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hct4 : 4*t₀ ≤ ctSmall := by
    have hh : t₀ ≤ ctSmall/4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hSmall : Lχ₃*t₀ ≤ |I|/2 := by
    have hh : t₀ ≤ |I|/(2*(Lχ₃+1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hh' := (le_div_iff₀ (by positivity : 0 < 2*(Lχ₃+1))).mp hh
    nlinarith
  have hDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK d e hd he hnD hnE
    r ct t₀ 0 0 ht₀ (by simpa using ht₀.le) (by simpa using ht₀.le) hr4 (hct4.trans hctLe) hConstRect
  rw [hp00,hq00] at hDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hDom
  obtain ⟨δ,hδ,hSeg⟩ := hDom.2.1.2
  have hDiag := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat p0 p0 q0 q0 d r δ hδ hSeg
  have hCurvOriginal := target_second_as_slice_integral μ₁ μ₂ μW M model p0 q0 normG normK r m₁ γ Φ
    h_representation h_dominated Phat Qhat p0 q0 d d hDom.1 hDom.2.1 hDom.2.1 hDiag
  have hvD := Case1RiskComponents.slice_first_integrable_of_dominated μ₁ μ₂ μW M model p0 q0 normG normK r Φ h_dominated
    Phat Qhat p0 q0 d d hDom.1 hDom.2.1 hDom.2.1 hDiag
  have hvE := Case1RiskComponents.slice_first_integrable_of_dominated μ₁ μ₂ μW M model p0 q0 normG normK r Φ h_dominated
    Phat Qhat p0 q0 d e hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2
  have hpInt := DensityPresentationComponents.represented_density_integrable ((μ₁.prod μ₂).prod μW) Phat p0 h_anchor.2.1
  have hqInt := DensityPresentationComponents.represented_density_integrable (μ₁.prod μ₂) Qhat q0 h_anchor.2.2.1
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
  have hu := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK d hd hnd ψ hmψ hbψ
  have hc : RawCentered μ₁ μ₂ μW u := partition_direction_centered μ₁ μ₂ μW d hm B hB signs
    hd.2.1 hd.2.2.2.1 (hTraining d.1 (by right; rfl)) (hTarget d.2 (by right; rfl))
  have hRectData := generic_presented_sign_diagonal_rectangle
    μ₁ μ₂ μW M model p q Phat Qhat p0 q0 h_anchor.2.1 h_anchor.2.2.1 hRep d ct rmod h_directions.1
    ⟨hd.1,hd.2.1,hnD.1.trans_lt (by norm_num)⟩ ⟨hd.2.2.1,hd.2.2.2.1,hnD.2.trans_lt (by norm_num)⟩
    hOriginal hMod ψ hmψ hSign hc
  have hRect : PresentedRectangle μ₁ μ₂ μW M model Phat Qhat p0 q0 u u ctSmall ctSmall := hRectData.2
  have hAt := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK u u hu.1 hu.1 hu.2.2 hu.2.2
    r ctSmall t₀ 0 0 ht₀ (by simpa using ht₀.le) (by simpa using ht₀.le) hr4 hct4 hRect
  rw [hp00,hq00] at hAt
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hAt
  obtain ⟨δu,hδu,hSegu⟩ := hAt.2.1.2
  have hDiagu := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat p0 p0 q0 q0 u r δu hδu hSegu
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
  dsimp only
  simp only [rawAlternativeLaws,signedTwoParameterLaw,signedPathLaw_time_zero]
  change |I| *t^2/4 ≤ Real.sign I*(f t-χ Phat Qhat)
  exact hLower




-- keep: Currently unused saved-checkpoint/API compatibility endpoint GenericAnchorCase2QuadraticGapCertificate in AlignmentV2NonlinearCase2Components; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
set_option maxHeartbeats 12000000 in
/-- [a proof-derived positive cap works for every paired partition satisfying the same five balances and every regression radius and sign vector, giving sign(I) times the actual target gap at least |I|t²/4 at the original capped time](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [the admitted modulated two-step rectangles](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the nonzero diagonal target curvature](hyp:hpure). The independent raw base p0/q0 carries only the analytic paths; statistical p/q, nuisances, target and model retain their original definitions. -/
noncomputable def GenericAnchorCase2QuadraticGapCertificate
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
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat p0 q0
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
    {t₀ : ℝ // 0 < t₀ ∧ ∀ m : ℕ, ∀ hm : 0 < m,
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
        Real.sign I * (χ PQ.1 PQ.2 - χ Phat Qhat) ≥ |I| *t ^ 2 / 4} := by
  classical
  have h := GenericAnchorCase2QuadraticGap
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
    (h_rectangle := h_rectangle)
    (h_mixed := h_mixed)
    (h_parametric := h_parametric)
    (h_owner := h_owner)
    (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant)
    (h_modulation := h_modulation)
    (hpure := hpure)
  exact ⟨Classical.choose h,Classical.choose_spec h⟩

end Papers.GeneralFunctional.RawCommonVersionsProposal



end GenericCase2AssemblyPart1


section GenericCase2AssemblyPart2

open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RawCommonVersionsProposal
open Case1FeasibilityComponents ParametricPathComponents
/-- Use [the training signed-direction size function](hyp:normG), [the target signed-direction size function](hyp:normK), [nonnegativity of the first derivative coefficient](hyp:hL₁), [nonnegativity of the Taylor coefficient](hyp:hL₂), [the global/fibre L2-version and statistical-selector compatibility](hyp:hOwner), [the represented regular base at the fixed reference anchors](hyp:hBase), [the direction and time belonging to the regular feasible path domain](hyp:hDom), [the nuisance derivative bounds under the base training marginal](hyp:hBounds), [the nuisance quadratic Taylor bounds](hyp:hTaylor). [Both nuisance L2 changes under the original training marginal are bounded by L₁ n |t| + L₂ t² n², where n is the raw direction size](goal). -/
lemma GenericAnchorActualNuisanceStepError {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (pRaw : (Z₁ × Z₂) × W → ℝ) (qRaw : Z₁ × Z₂ → ℝ)
    (pRef : (Z₁ × Z₂) × W → ℝ) (qRef : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (r ct L₁ L₂ b t : ℝ) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (d : RawDirection (Z₁ × Z₂) W)
    (hOwner : Assumptions.BkOwner1 μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) γClass αClass Γγ Γα valueγ valueα p q)
    (hBase : RegularBase μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) pRef qRef r P Q pRaw qRaw)
    (hDom : Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) pRef qRef
      normG normK r ct P Q pRaw qRaw d b t)
    (hBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P pRef qRef
      normG normK r valueγ valueα L₁ L₂)
    (hTaylor : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P pRef qRef
      normG normK r ct valueγ valueα L₂) :
    let n := rawDirectionNorm μ₁ μ₂ μW normG normK d
    eLpNorm (fun z => rawGamma valueγ (Definitions.affineDensity pRaw d.1 t) (Definitions.affineDensity qRaw d.2 t) z-
      rawGamma valueγ pRaw qRaw z) 2 (trainingMarginal P : Measure (Z₁ × Z₂)) ≤ ENNReal.ofReal (L₁*n*|t|+L₂*t^2*n^2) ∧
    eLpNorm (fun z => rawAlpha valueα (Definitions.affineDensity pRaw d.1 t) (Definitions.affineDensity qRaw d.2 t) z-
      rawAlpha valueα pRaw qRaw z) 2 (trainingMarginal P : Measure (Z₁ × Z₂)) ≤ ENNReal.ofReal (L₁*n*|t|+L₂*t^2*n^2) := by
  have hAt := regular_segment_actual_base μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q
    pRef pRaw qRef qRaw d r b t hDom.2.1 hDom.2.2.1
  have hOwn₀ := Case1FeasibilityComponents.actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα hOwner P Q pRaw qRaw hBase.1
  have hOwn₁ := Case1FeasibilityComponents.actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα hOwner
    (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t) (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)
    (Definitions.affineDensity pRaw d.1 t) (Definitions.affineDensity qRaw d.2 t) hAt.1
  have hRepMarg := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW P pRaw hBase.1.2.1
  have hACBase : (trainingMarginal P : Measure _) ≪ μ₁.prod μ₂ := by
    rw [← hRepMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hDg : AEStronglyMeasurable (l2First (μ₁.prod μ₂) (rawGamma valueγ) pRaw qRaw d) (trainingMarginal P : Measure (Z₁ × Z₂)) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) pRaw qRaw d)).aestronglyMeasurable
  have hDa : AEStronglyMeasurable (l2First (μ₁.prod μ₂) (rawAlpha valueα) pRaw qRaw d) (trainingMarginal P : Measure (Z₁ × Z₂)) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawAlpha valueα) pRaw qRaw d)).aestronglyMeasurable
  exact paired_finite_step_error (trainingMarginal P) _ _ _ _ _ _
    (hOwn₀.2.2.1.mono_ac hACBase) (hOwn₁.2.2.1.mono_ac hACBase)
    (hOwn₀.2.2.2.1.mono_ac hACBase) (hOwn₁.2.2.2.1.mono_ac hACBase) hDg hDa
    t L₁ L₂ (rawDirectionNorm μ₁ μ₂ μW normG normK d) hL₁ hL₂ ENNReal.toReal_nonneg
    ((hBounds P Q pRaw qRaw hBase).1 d hDom.1) (hTaylor P Q pRaw qRaw hBase d b t hDom)

/-- Use [the training signed-direction size function](hyp:normG), [the target signed-direction size function](hyp:normK), [nonnegativity of the first derivative coefficient](hyp:hL₁), [nonnegativity of the Taylor coefficient](hyp:hL₂), [the global/fibre L2-version and statistical-selector compatibility](hyp:hOwner), [the represented regular base at the fixed reference anchors](hyp:hBase), [the direction and time belonging to the regular feasible path domain](hyp:hDom), [the nuisance derivative bounds under the base training marginal](hyp:hBounds), [the nuisance quadratic Taylor bounds](hyp:hTaylor), [domination of the endpoint training law by twice the base law](hyp:hTrain), [almost-everywhere invariance of the raw auxiliary along this path](hyp:hAlphaInv), [the nonnegative regression and auxiliary error radii](hyp:εγ,εα), [the doubled first-plus-second-order step error bounded by the regression radius](hyp:hBudget). [The actual signed-law endpoint belongs to the original fitted uncertainty class at the supplied radii, using the training domination and auxiliary invariance to measure the candidate errors](goal). -/
lemma GenericAnchorAlphaInvariantFittedMembershipAE {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (pRaw : (Z₁ × Z₂) × W → ℝ) (qRaw : Z₁ × Z₂ → ℝ)
    (pRef : (Z₁ × Z₂) × W → ℝ) (qRef : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (r ct L₁ L₂ b t : ℝ) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (d : RawDirection (Z₁ × Z₂) W)
    (hOwner : Assumptions.BkOwner1 μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) γClass αClass Γγ Γα valueγ valueα p q)
    (hBase : RegularBase μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) pRef qRef r P Q pRaw qRaw)
    (hDom : Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) pRef qRef
      normG normK r ct P Q pRaw qRaw d b t)
    (hBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P pRef qRef
      normG normK r valueγ valueα L₁ L₂)
    (hTaylor : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P pRef qRef
      normG normK r ct valueγ valueα L₂)
    (hTrain : (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t : Measure ((Z₁ × Z₂) × W)) ≤
      (2 : ℝ≥0∞) • (P : Measure ((Z₁ × Z₂) × W)))
    (hAlphaInv : rawAlpha valueα (Definitions.affineDensity pRaw d.1 t)
      (Definitions.affineDensity qRaw d.2 t) =ᵐ[μ₁.prod μ₂] rawAlpha valueα pRaw qRaw)
    (εγ εα : ℝ≥0)
    (hBudget : 2*(L₁*rawDirectionNorm μ₁ μ₂ μW normG normK d*|t|+
      L₂*t^2*(rawDirectionNorm μ₁ μ₂ μW normG normK d)^2) ≤ (εγ : ℝ)) :
    (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t,
      signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t) ∈
      fittedUncertaintyClass (feasibleModel μ₁ μ₂ μW M p q coupling)
        (fun U => Definitions.selectedGamma valueγ (p U))
        (fun U V => Definitions.selectedAlpha valueα (p U) (q V))
        (Definitions.selectedGamma valueγ (p P)) (Definitions.selectedAlpha valueα (p P) (q Q)) εγ εα := by
  have hAt := ParametricPathComponents.regular_segment_actual_base μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q
    pRef pRaw qRef qRaw d r b t hDom.2.1 hDom.2.2.1
  have hErr := GenericAnchorActualNuisanceStepError μ₁ μ₂ μW M p q coupling P Q pRaw qRaw pRef qRef normG normK
    γClass αClass Γγ Γα valueγ valueα r ct L₁ L₂ b t hL₁ hL₂ d hOwner hBase hDom hBounds hTaylor
  apply ParametricPathComponents.fitted_member_of_transferred_step_errors μ₁ μ₂ μW M p q coupling P _ Q _ pRaw _ qRaw _
    γClass αClass Γγ Γα valueγ valueα hOwner hBase.1 hAt.1 hTrain
    (L₁*rawDirectionNorm μ₁ μ₂ μW normG normK d*|t|+L₂*t^2*(rawDirectionNorm μ₁ μ₂ μW normG normK d)^2)
    0 εγ εα hErr.1 _ hBudget
  · simpa only [mul_zero] using (NNReal.coe_nonneg εα)
  · have hMarg := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW P pRaw hBase.1.2.1
    have hAC : (trainingMarginal P : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂ := by
      rw [← hMarg.2.2]
      exact withDensity_absolutelyContinuous _ _
    have hZero : (fun z => rawAlpha valueα (Definitions.affineDensity pRaw d.1 t)
        (Definitions.affineDensity qRaw d.2 t) z - rawAlpha valueα pRaw qRaw z) =ᵐ[(trainingMarginal P : Measure _)]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [hAlphaInv.filter_mono hAC.ae_le] with z hz
      rw [hz, sub_self]
    rw [eLpNorm_congr_ae hZero]
    simp

end Papers.GeneralFunctional.RawCommonVersionsProposal



end GenericCase2AssemblyPart2


section GenericCase2AssemblyPart3

open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RawCommonVersionsProposal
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

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


/-- Use [the represented anchor laws and their admissible raw slices](hyp:h_anchor), [the training direction-size axioms](hyp:h_normG), [the target direction-size axioms](hyp:h_normK), [the integrable training-density bounded-modulation inequality](hyp:h_normModG), [the integrable target-density bounded-modulation inequality](hyp:h_normModK), [the represented anchor densities and their common positive lower and upper bounds](hyp:h_density), [the positive density/path radii and regularity constants](hyp:h_neighborhood), [the uniform first and second nuisance derivative bounds](hyp:h_nuisanceBounds), [the quadratic nuisance Taylor remainder bounds](hyp:h_remainder), [the fixed global/fibre L2-version agreement and measurable statistical-selector compatibility](hyp:h_owner), [finiteness of the paired direction densities and their direction sizes](hyp:hd), [the direction-size bound by one](hyp:hnd), [positivity of the direction time cap](hyp:hct), [positive-radius centered-modulation law closure at the supplied radius](hyp:hmod), [the actual centered modulation paths of the supplied original direction](hyp:hOriginal), [raw auxiliary invariance along the admitted direction](hyp:hAlpha), [positivity of the caller cap](hyp:ht₀), [the cap bounded by one](hyp:ht1), [the time or cap bounded by one quarter of the anchor density floor](hyp:htb), [four times the cap bounded by the density radius](hyp:hr4), [four times the cap bounded by half the smaller direction/modulation radius](hyp:hct4), [positivity of the number of paired cells](hyp:hm), [the measurable disjoint covering paired-partition conditions](hyp:hB), [every cell carrying 1/(2m) of each training anchor-density and direction integral](hyp:hTraining), [every cell carrying 1/(2m) of each target anchor-density and direction integral](hyp:hTarget), [the nonnegative regression and auxiliary error radii](hyp:εγ,εα). [For every sign vector, the capped Case2 affine densities give an admissible presentation of the actual endpoint laws, preserve the raw auxiliary almost everywhere and lie in the original fitted uncertainty class](goal). -/
lemma GenericAnchorCase2FittedAtCap
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat p0 q0)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W → ℝ,
      Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1*g o)) ≤ ENNReal.ofReal C*normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1*k z)) ≤ ENNReal.ofReal C*normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat p0 q0 b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat p0 q0 normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat p0 q0 normG normK r ct valueγ valueα L₂)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (hnd : rawDirectionNorm μ₁ μ₂ μW normG normK d ≤ 1)
    (hct : 0 < ct) (rmod : ℝ)
    (hmod : ModulationAtRadius μ₁ μ₂ μW model Phat Qhat d rmod)
    (hOriginal : ∀ s : ℝ, |s| ≤ ct → ∃ P : ProbabilityMeasure ((Z₁ × Z₂) × W), ∃ Q : ProbabilityMeasure (Z₁ × Z₂),
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q (Definitions.affineDensity p0 d.1 s) (Definitions.affineDensity q0 d.2 s))
    (hAlpha : ∀ s : ℝ, |s| ≤ ct → rawAlpha valueα (Definitions.affineDensity p0 d.1 s) (Definitions.affineDensity q0 d.2 s) =ᵐ[μ₁.prod μ₂] rawAlpha valueα p0 q0)
    (t₀ : ℝ) (ht₀ : 0 < t₀) (ht1 : t₀ ≤ 1) (htb : t₀ ≤ b₀/4)
    (hr4 : 4*t₀ ≤ r) (hct4 : 4*t₀ ≤ (min ct rmod)/2)
    (m : ℕ) (hm : 0 < m) (B : Fin m × Bool → Set Z₁) (hB : Definitions.IsPairedPartition B)
    (hTraining : ∀ f ∈ ({p0,d.1} : Set (((Z₁ × Z₂) × W) → ℝ)), ∀ j,
      (∫ o in {o | o.1.1 ∈ B j}, f o ∂(μ₁.prod μ₂).prod μW) = ((2*m : ℕ) : ℝ)⁻¹ * ∫ o, f o ∂(μ₁.prod μ₂).prod μW)
    (hTarget : ∀ f ∈ ({q0,d.2} : Set ((Z₁ × Z₂) → ℝ)), ∀ j,
      (∫ z in {z | z.1 ∈ B j}, f z ∂μ₁.prod μ₂) = ((2*m : ℕ) : ℝ)⁻¹ * ∫ z, f z ∂μ₁.prod μ₂)
    (εγ εα : ℝ≥0) (signs : Fin m → Bool) :
    let ψ := Definitions.GeneralPairedBump m hm B hB signs
    let u := modulateRaw ψ d
    let t := min ((εγ : ℝ)/(8*(L₁+L₂+1))) t₀
    let alt := (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) t,
      signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) t)
    Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model alt.1 alt.2
      (Definitions.affineDensity p0 u.1 t) (Definitions.affineDensity q0 u.2 t) ∧
    rawAlpha valueα (Definitions.affineDensity p0 u.1 t) (Definitions.affineDensity q0 u.2 t) =ᵐ[μ₁.prod μ₂] rawAlpha valueα p0 q0 ∧
    alt ∈ fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) εγ εα := by
  have hnD := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK d hd hnd
  have hp00 (u v : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity p0 u.1 v.1 0 0=p0 := by funext x; simp [Definitions.twoParameterDensity]
  have hq00 (u v : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity q0 u.2 v.2 0 0=q0 := by funext x; simp [Definitions.twoParameterDensity]
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hRep : ∀ PQ ∈ model, RepresentsDensity ((μ₁.prod μ₂).prod μW) PQ.1 (p PQ.1) ∧
      RepresentsDensity (μ₁.prod μ₂) PQ.2 (q PQ.2) := by
    rintro PQ ⟨hp,hq,_hPair,_hCoupling⟩
    exact ⟨hp,hq⟩
  let ctSmall := (min ct rmod)/2
  have hMod : ModulationAtRadius μ₁ μ₂ μW model Phat Qhat d rmod := hmod
  have hctSmall : 0 < ctSmall := half_pos (lt_min hct hMod.1)
  have hctLe : ctSmall ≤ ct :=
    (half_le_self (lt_min hct hMod.1).le).trans (min_le_left _ _)
  have hTaylorSmall := MainRateComponents.nuisance_taylor_shrink_ct
    μ₁ μ₂ μW M model p0 q0 normG normK r ctSmall ct
    Phat valueγ valueα L₂ hctLe h_remainder
  let ψ := Definitions.GeneralPairedBump m hm B hB signs
  let u := modulateRaw ψ d
  let t := min ((εγ : ℝ)/(8*(L₁+L₂+1))) t₀
  have ht : 0 ≤ t := le_min (div_nonneg εγ.coe_nonneg (by positivity)) ht₀.le
  have htt : t ≤ t₀ := min_le_right _ _
  have htct : |t| ≤ ct := by
    rw [abs_of_nonneg ht]
    linarith [show 4*t₀ ≤ ctSmall from hct4, hctLe, ht₀, htt]
  have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable hm B hB signs
  have hSign (z : Z₁) : ψ z=1 ∨ ψ z=-1 :=
    sq_eq_one_iff.mp (PairedBumpComponents.bump_square_one hm B hB signs z)
  have hbψ (z : Z₁) : |ψ z| ≤ 1 := by
    rcases hSign z with hz | hz <;> rw [hz] <;> norm_num
  have hu := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK
    h_normModG h_normModK d hd hnd ψ hmψ hbψ
  have hTrainingD : ∀ f ∈ ({p0, d.1} : Set (((Z₁ × Z₂) × W) → ℝ)), ∀ j,
      (∫ o in {o | o.1.1 ∈ B j}, f o ∂(μ₁.prod μ₂).prod μW) =
        ((2*m : ℕ) : ℝ)⁻¹ * ∫ o, f o ∂(μ₁.prod μ₂).prod μW := by
    exact hTraining
  have hTargetD : ∀ f ∈ ({q0, d.2} : Set ((Z₁ × Z₂) → ℝ)), ∀ j,
      (∫ z in {z | z.1 ∈ B j}, f z ∂μ₁.prod μ₂) =
        ((2*m : ℕ) : ℝ)⁻¹ * ∫ z, f z ∂μ₁.prod μ₂ := by
    exact hTarget
  have hc : RawCentered μ₁ μ₂ μW u := partition_direction_centered μ₁ μ₂ μW d hm B hB signs
    hd.2.1 hd.2.2.2.1 (hTrainingD d.1 (by right; rfl)) (hTargetD d.2 (by right; rfl))
  have hRectData := generic_presented_sign_diagonal_rectangle
    μ₁ μ₂ μW M model p q Phat Qhat p0 q0 h_anchor.2.1 h_anchor.2.2.1 hRep d ct rmod hct
    ⟨hd.1, hd.2.1, hnD.1.trans_lt (by norm_num)⟩
    ⟨hd.2.2.1, hd.2.2.2.1, hnD.2.trans_lt (by norm_num)⟩
    hOriginal hMod ψ hmψ hSign hc
  have hRect : PresentedRectangle μ₁ μ₂ μW M model Phat Qhat p0 q0
      u u ctSmall ctSmall := hRectData.2
  have hAt := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat p0 q0
    normG normK u u hu.1 hu.1 hu.2.2 hu.2.2 r ctSmall t₀ 0 0 ht₀
    (by simpa using ht₀.le) (by simpa using ht₀.le) hr4 hct4 hRect
  rw [hp00,hq00] at hAt
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hAt
  obtain ⟨_hBase, R, S, _hR, _hS, _hEndBase, hStep, _hOtherStep⟩ :=
    two_coordinate_domains μ₁ μ₂ μW normG normK M model Phat Qhat p0 q0
      u u hu.1 hu.1 hu.2.2 hu.2.2 hu.2.1 hu.2.1 r ctSmall t₀ t 0 ht₀ ht
      (by norm_num) htt ht₀.le hr4 hct4 hRect
  have hCand := ParametricPathComponents.regular_segment_actual_base μ₁ μ₂ μW M model Phat Qhat
    p0 p0 q0 q0 u r (2*t₀) t hStep.2.1 hStep.2.2.1
  have hPD : densityDistance ((μ₁.prod μ₂).prod μW)
      (Definitions.affineDensity p0 u.1 t) p0 ≤ ENNReal.ofReal t := by
    have hh := two_parameter_distance ((μ₁.prod μ₂).prod μW) p0
      u.1 u.1 hu.1.1 hu.1.1 hu.2.2.1 hu.2.2.1 t 0
    have heq : Definitions.twoParameterDensity p0 u.1 u.1 t 0 =
        Definitions.affineDensity p0 u.1 t := by
      funext x
      simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    rw [heq] at hh
    simpa only [abs_zero,add_zero,abs_of_nonneg ht] using hh
  have hTrain := measure_le_twice ((μ₁.prod μ₂).prod μW) Phat
    (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) t)
    p0 (Definitions.affineDensity p0 u.1 t) h_density.1 hCand.1.2.1
    b₀ h_density.2.2.1 (h_density.2.2.2.2.1.mono fun _ hx => hx.1)
    (hPD.trans (ENNReal.ofReal_le_ofReal (by linarith [h_density.2.2.1])))
  have hAlphaInv : rawAlpha valueα (Definitions.affineDensity p0 u.1 t)
      (Definitions.affineDensity q0 u.2 t) =ᵐ[μ₁.prod μ₂] rawAlpha valueα p0 q0 := by
    simpa only [scaleRaw, one_mul] using
      AEInvariantComponents.scaled_alpha_invariant_ae (μ₁.prod μ₂) p0 q0 valueα d ψ
        (AEInvariantComponents.paired_bump_range_finite hm B hB signs) 1 t ct
        (by norm_num) hbψ htct hAlpha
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
  have hFit := GenericAnchorAlphaInvariantFittedMembershipAE
    μ₁ μ₂ μW M p q coupling Phat Qhat p0 q0 p0 q0 normG normK
    γClass αClass Γγ Γα valueγ valueα r ctSmall L₁ L₂ (2*t₀) t hL₁.le hL₂.le u
    h_owner hAt.1 hStep h_nuisanceBounds hTaylorSmall hTrain hAlphaInv εγ εα hBudget

  exact ⟨hCand.1, hAlphaInv, hFit⟩

end Papers.GeneralFunctional.RawCommonVersionsProposal

end GenericCase2AssemblyPart3


section GenericCase2AssemblyPart4

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RawCommonVersionsProposal
open Case1FeasibilityComponents Case1GapComponents Case2GapComponents
/-- Use [the training signed-direction size function](hyp:normG), [the target signed-direction size function](hyp:normK), [finiteness of the paired direction densities and their direction sizes](hyp:hd), [both direction-density essential suprema bounded by one](hyp:hnD), [the represented anchor densities and their common positive lower and upper bounds](hyp:h_density), [positivity of the sample count](hyp:hN), [the quantile level strictly between one half and one](hyp:h_quantile), [positivity of the number of paired cells](hyp:hm), [the prescribed testing pair count](hyp:hSize), [the measurable disjoint covering paired-partition conditions](hyp:hB), [every cell carrying 1/(2m) of each training anchor-density and direction integral](hyp:hTraining), [every cell carrying 1/(2m) of each target anchor-density and direction integral](hyp:hTarget), [nonnegativity of the perturbation time](hyp:ht), [the time or cap bounded by one quarter of the anchor density floor](hyp:htb), [admissibility of every sign-indexed actual affine alternative](hyp:hAd). [The squared Hellinger divergence between the original joint sample law and the uniform-sign mixture of the actual capped alternatives is at most (2ξ−1)²/4](goal). -/
lemma GenericAnchorCase2Hellinger
    {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (hnD : eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧ eLpNorm d.2 ⊤ (μ₁.prod μ₂) ≤ 1)
    (b₀ b₁ : ℝ)
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat p0 q0 b₀ b₁)
    (N : ℕ) (hN : 0 < N) (ξ : ℝ) (h_quantile : 1/2 < ξ ∧ ξ < 1)
    (m : ℕ) (hm : 0 < m) (hSize : m = (Definitions.TestingParameters N hN ξ h_quantile).2.1)
    (B : Fin m × Bool → Set Z₁) (hB : Definitions.IsPairedPartition B)
    (hTraining : ∀ f ∈ ({p0,d.1} : Set (((Z₁ × Z₂) × W) → ℝ)), ∀ j,
      (∫ o in {o | o.1.1 ∈ B j}, f o ∂(μ₁.prod μ₂).prod μW) = ((2*m : ℕ) : ℝ)⁻¹ * ∫ o, f o ∂(μ₁.prod μ₂).prod μW)
    (hTarget : ∀ f ∈ ({q0,d.2} : Set ((Z₁ × Z₂) → ℝ)), ∀ j,
      (∫ z in {z | z.1 ∈ B j}, f z ∂μ₁.prod μ₂) = ((2*m : ℕ) : ℝ)⁻¹ * ∫ z, f z ∂μ₁.prod μ₂)
    (t : ℝ) (ht : 0 ≤ t) (htb : t ≤ b₀/4)
    (hAd : ∀ signs : Fin m → Bool,
      let ψ := Definitions.GeneralPairedBump m hm B hB signs
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
        (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) t)
        (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) t)
        (Definitions.affineDensity p0 (modulateRaw ψ d).1 t)
        (Definitions.affineDensity q0 (modulateRaw ψ d).2 t)) :
    let π : ProbabilityMeasure (Fin m → Bool) := ⟨(PMF.uniformOfFintype (Fin m → Bool)).toMeasure,by infer_instance⟩
    Causalean.Stat.Minimax.hellingerSqMeasure (jointSampleLaw Phat Qhat N)
      ((π : Measure (Fin m → Bool)).bind (fun signs =>
        let ψ := Definitions.GeneralPairedBump m hm B hB signs
        jointSampleLaw
          (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) t)
          (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) t) N)) ≤ (2*ξ-1)^2/4 := by
  let bump := fun signs => Definitions.GeneralPairedBump m hm B hB signs
  let alternatives := fun signs =>
    (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw (bump signs) d).1) t,
     signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ (modulateRaw (bump signs) d).2) t)
  let dg : (Z₁ × Z₂) × W → ℝ := fun x => t*d.1 x
  let dk : Z₁ × Z₂ → ℝ := fun x => t*d.2 x
  have hdg : Integrable dg ((μ₁.prod μ₂).prod μW) := hd.2.1.const_mul t
  have hdk : Integrable dk (μ₁.prod μ₂) := hd.2.2.2.1.const_mul t
  have hdgN : eLpNorm dg ⊤ ((μ₁.prod μ₂).prod μW) ≤ ENNReal.ofReal (b₀/2) := by
    have hh := two_parameter_distance ((μ₁.prod μ₂).prod μW) (fun _ => 0) d.1 d.1 hd.1 hd.1 hnD.1 hnD.1 t 0
    have heq : (fun x => Definitions.twoParameterDensity (fun _ => 0) d.1 d.1 t 0 x-0)=dg := by funext x; simp [Definitions.twoParameterDensity,dg]
    change eLpNorm _ ⊤ _ ≤ _ at hh
    rw [heq] at hh
    apply hh.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ht,abs_zero,add_zero]
    linarith [h_density.2.2.1, htb]
  have hdkN : eLpNorm dk ⊤ (μ₁.prod μ₂) ≤ ENNReal.ofReal (b₀/2) := by
    have hh := two_parameter_distance (μ₁.prod μ₂) (fun _ => 0) d.2 d.2 hd.2.2.1 hd.2.2.1 hnD.2 hnD.2 t 0
    have heq : (fun x => Definitions.twoParameterDensity (fun _ => 0) d.2 d.2 t 0 x-0)=dk := by funext x; simp [Definitions.twoParameterDensity,dk]
    change eLpNorm _ ⊤ _ ≤ _ at hh
    rw [heq] at hh
    apply hh.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ht,abs_zero,add_zero]
    linarith [h_density.2.2.1, htb]
  have hpB := hTraining p0 (by simp)
  have hqB := hTarget q0 (by simp)
  have hdgB (i : Fin m) : (∫ x in {x | x.1.1 ∈ B (i,true)}, dg x ∂(μ₁.prod μ₂).prod μW)=
      ∫ x in {x | x.1.1 ∈ B (i,false)}, dg x ∂(μ₁.prod μ₂).prod μW := by
    dsimp only [dg]
    rw [integral_const_mul,integral_const_mul]
    congr 1
    exact (hTraining d.1 (by simp) (i,true)).trans (hTraining d.1 (by simp) (i,false)).symm
  have hdkB (i : Fin m) : (∫ x in {x | x.1 ∈ B (i,true)}, dk x ∂μ₁.prod μ₂)=
      ∫ x in {x | x.1 ∈ B (i,false)}, dk x ∂μ₁.prod μ₂ := by
    dsimp only [dk]
    rw [integral_const_mul,integral_const_mul]
    congr 1
    exact (hTarget d.2 (by simp) (i,true)).trans (hTarget d.2 (by simp) (i,false)).symm
  have hPRep (signs : Fin m → Bool) : RepresentsDensity ((μ₁.prod μ₂).prod μW) (alternatives signs).1
      (fun x => p0 x+bump signs x.1.1*dg x) := by
    have heq : Definitions.affineDensity p0 (modulateRaw (bump signs) d).1 t=
        (fun x => p0 x+bump signs x.1.1*dg x) := by
      funext x; dsimp only [Definitions.affineDensity,modulateRaw,dg]; ring
    exact heq ▸ (hAd signs).2.1
  have hQRep (signs : Fin m → Bool) : RepresentsDensity (μ₁.prod μ₂) (alternatives signs).2
      (fun x => q0 x+bump signs x.1*dk x) := by
    have heq : Definitions.affineDensity q0 (modulateRaw (bump signs) d).2 t=
        (fun x => q0 x+bump signs x.1*dk x) := by
      funext x; dsimp only [Definitions.affineDensity,modulateRaw,dk]; ring
    exact heq ▸ (hAd signs).2.2.1
  have hsz := Case1HellingerComponents.testing_size_bounds N hN ξ h_quantile
  rw [← hSize] at hsz
  have hbound := Case1HellingerComponents.heterogeneous_paired_bound ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    Phat Qhat (fun signs => (alternatives signs).1) (fun signs => (alternatives signs).2)
    p0 dg q0 dk (fun x => x.1.1) Prod.fst B hB N hm hsz.2.1 hsz.1
    h_density.1 h_density.2.1 (measurable_fst.comp measurable_fst) measurable_fst hdg hdk hpB hqB hdgB hdkB hPRep hQRep
    b₀ h_density.2.2.1 (h_density.2.2.2.2.1.mono fun _ hx => hx.1) (h_density.2.2.2.2.2.mono fun _ hx => hx.1) hdgN hdkN
  let π : ProbabilityMeasure (Fin m → Bool) := ⟨(PMF.uniformOfFintype (Fin m → Bool)).toMeasure,by infer_instance⟩
  have hH : Causalean.Stat.Minimax.hellingerSqMeasure (jointSampleLaw Phat Qhat N)
      ((π : Measure (Fin m → Bool)).bind (fun signs => jointSampleLaw (alternatives signs).1 (alternatives signs).2 N)) ≤ (2*ξ-1)^2/4 := by
    have hδ : 0 ≤ (2*ξ-1)^2/4 := by positivity
    apply (ENNReal.ofReal_le_ofReal_iff hδ).mp
    exact hbound.trans (ENNReal.ofReal_le_ofReal hsz.2.2.2)
  exact hH
end Papers.GeneralFunctional.RawCommonVersionsProposal

end GenericCase2AssemblyPart4


section GenericCase2AssemblyPart5

open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RawCommonVersionsProposal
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

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ




/-- Use [the represented anchor laws and their admissible raw slices](hyp:h_anchor), [the training direction-size axioms](hyp:h_normG), [the target direction-size axioms](hyp:h_normK), [the integrable training-density bounded-modulation inequality](hyp:h_normModG), [the integrable target-density bounded-modulation inequality](hyp:h_normModK), [the represented anchor densities and their common positive lower and upper bounds](hyp:h_density), [the positive density/path radii and regularity constants](hyp:h_neighborhood), [the first and mixed second nuisance differentiability with linear derivative maps](hyp:h_nuisanceC2), [the uniform first and second nuisance derivative bounds](hyp:h_nuisanceBounds), [the quadratic nuisance Taylor remainder bounds](hyp:h_remainder), [the nuisance first-derivative variation bound](hyp:h_change), [the target first and mixed second path differentiability](hyp:h_targetC2), [the bilinear target Hessian and its variation bound](hyp:h_hessian), [the order-ten nondegeneracy of the slicing reference](hyp:h_nontrivial), [convexity and integrability of the raw slice class](hyp:h_convex), [the global-to-fibre nuisance-class dependence](hyp:h_slice), [the fixed-kernel score derivative, dense moment-domain and population-L2 Riesz identities](hyp:h_riesz), [absolute integrability of the source moments, Riesz products and cross-law score differences](hyp:h_integrable), [the target identity as an integrable slice integral](hyp:h_representation), [the local integrable envelopes justifying first and mixed differentiation of that slice integral](hyp:h_dominated), [the finite feasible source directions at the anchor](hyp:h_directions), [the almost-everywhere raw nuisance invariances for the supplied common presentation](hyp:h_invariant), [admissible centered modulated raw rectangles for the supplied anchor presentation](hyp:h_rectangle), [nonzero mixed target curvatures](hyp:h_mixed), [the finite feasible parametric direction with nonzero first target derivative](hyp:h_parametric), [the fixed global/fibre L2-version agreement and measurable statistical-selector compatibility](hyp:h_owner), [the quantile level strictly between one half and one](hyp:h_quantile), [positivity of the parametric floor coefficient](hyp:h_floorConstant), [positive-radius centered modulation paths for the four directions and the parametric direction](hyp:h_modulation), [nonzero diagonal target curvature in the auxiliary-invariant direction](hyp:hpure). [One positive threshold admits every positive caller cap below it and supplies certified Case2 alternatives at that cap for every five-balanced partition, radii and sign vector, with auxiliary invariance and original fitted-class membership](goal). -/
lemma GenericAnchorCase2CertifiedFactory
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
    (hpure : Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀)
 :
    let d := normalizedRawDirection μ₁ μ₂ μW normG normK e₀
    ∃ cap : ℝ, 0 < cap ∧ cap ≤ 1 ∧ cap ≤ b₀/4 ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ cap →
    ∀ m : ℕ, ∀ hm : 0 < m, ∀ B : Fin m × Bool → Set Z₁, ∀ hB : Definitions.IsPairedPartition B,
    (∀ f ∈ ({p0,d.1} : Set (((Z₁ × Z₂) × W) → ℝ)), ∀ j,
      (∫ o in {o | o.1.1 ∈ B j}, f o ∂(μ₁.prod μ₂).prod μW) = ((2*m : ℕ) : ℝ)⁻¹*∫ o, f o ∂(μ₁.prod μ₂).prod μW) →
    (∀ f ∈ ({q0,d.2} : Set ((Z₁ × Z₂) → ℝ)), ∀ j,
      (∫ z in {z | z.1 ∈ B j}, f z ∂μ₁.prod μ₂) = ((2*m : ℕ) : ℝ)⁻¹*∫ z, f z ∂μ₁.prod μ₂) →
    (∀ j, (∫ z₁ in B j, sliceTargetFirst Φ p0 q0 d z₁ ∂μ₁) = ((2*m : ℕ) : ℝ)⁻¹*∫ z₁, sliceTargetFirst Φ p0 q0 d z₁ ∂μ₁) →
    ∀ εγ εα : ℝ≥0, ∀ signs : Fin m → Bool,
    Nonempty {A : FixedKernelLowerRebased.CertifiedCase2AlternativesDraft.CertifiedCase2Alternative
      μ₁ μ₂ μW M model Phat Qhat p0 q0 χ d (Definitions.GeneralPairedBump m hm B hB signs) εγ L₁ L₂ τ //
      (let ψ := Definitions.GeneralPairedBump m hm B hB signs
       let t := min ((εγ : ℝ)/(8*(L₁+L₂+1))) τ
       rawAlpha valueα (Definitions.affineDensity p0 (modulateRaw ψ d).1 t)
         (Definitions.affineDensity q0 (modulateRaw ψ d).2 t) =ᵐ[μ₁.prod μ₂] rawAlpha valueα p0 q0) ∧
      A.laws ∈ fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) εγ εα} := by
  classical
  let d := normalizedRawDirection μ₁ μ₂ μW normG normK e₀
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d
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
  have hConstRect := normalized_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK e₀ e₁ (fun _ => 1) ct
    (h_rectangle (fun _ => 1) measurable_const (fun _ => by norm_num)).2
    (by simpa only [modulateRaw_one] using hcd) (by simpa only [modulateRaw_one] using hce)
  simp only [modulateRaw_one] at hConstRect
  obtain ⟨rmod,hModOriginal⟩ := FixedKernelLowerRebased.PartitionGapScopeComponents.SignPresentation.modulation_at_radius_of_standing_path
    μ₁ μ₂ μW model Phat Qhat e₀ (h_modulation e₀ (by simp))
  let c := (max 1 (rawDirectionNorm μ₁ μ₂ μW normG normK e₀))⁻¹
  have hc : |c| ≤ 1 := by
    rw [abs_of_pos (normalization_factor μ₁ μ₂ μW normG normK e₀).1]
    exact (normalization_factor μ₁ μ₂ μW normG normK e₀).2
  have hMod : ModulationAtRadius μ₁ μ₂ μW model Phat Qhat d rmod :=
    FixedKernelLowerRebased.PartitionGapScopeComponents.SignPresentation.modulation_radius_preserved_by_small_scaling
      μ₁ μ₂ μW model Phat Qhat e₀ rmod c hc hModOriginal
  have hOriginal : ∀ s : ℝ, |s| ≤ ct → ∃ P : ProbabilityMeasure ((Z₁ × Z₂) × W),
      ∃ Q : ProbabilityMeasure (Z₁ × Z₂),Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q
        (Definitions.affineDensity p0 d.1 s) (Definitions.affineDensity q0 d.2 s) := by
    intro s hs
    obtain ⟨P,Q,_hP,_hQ,hA⟩ := hConstRect s 0 hs (by simpa using h_directions.1.le)
    have hpEq : Definitions.twoParameterDensity p0 d.1 e.1 s 0 = Definitions.affineDensity p0 d.1 s := by
      funext o
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    have hqEq : Definitions.twoParameterDensity q0 d.2 e.2 s 0 = Definitions.affineDensity q0 d.2 s := by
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
  obtain ⟨gapCap,hGapCap,hGap⟩ := GenericAnchorCase2QuadraticGap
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
  let ctSmall := (min ct rmod)/2
  have hctSmall : 0 < ctSmall := half_pos (lt_min h_directions.1 hMod.1)
  let feasibleCap := min 1 (min (r/4) (min (ctSmall/4) (b₀/4)))
  have hFeasibleCap : 0 < feasibleCap := lt_min (by norm_num)
    (lt_min (by linarith [h_neighborhood.1]) (lt_min (by linarith) (by linarith [h_density.2.2.1])))
  let cap := min gapCap feasibleCap
  have hcap : 0 < cap := lt_min hGapCap hFeasibleCap
  have hcap1 : cap ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hcapb : cap ≤ b₀/4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨cap,hcap,hcap1,hcapb,?_⟩
  intro τ hτ hτcap m hm B hB hTraining hTarget hSlice εγ εα signs
  have hτfeas : τ ≤ feasibleCap := hτcap.trans (min_le_right _ _)
  have hτgap : τ ≤ gapCap := hτcap.trans (min_le_left _ _)
  have hτ1 : τ ≤ 1 := hτcap.trans hcap1
  have hτb : τ ≤ b₀/4 := hτcap.trans hcapb
  have hτr : 4*τ ≤ r := by
    have h := hτfeas.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hτct : 4*τ ≤ ctSmall := by
    have h := hτfeas.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hAlpha : ∀ s : ℝ, |s| ≤ ct →
      rawAlpha valueα (Definitions.affineDensity p0 d.1 s) (Definitions.affineDensity q0 d.2 s)
        =ᵐ[μ₁.prod μ₂] rawAlpha valueα p0 q0 := by
    intro s hs
    simpa only [modulateRaw_one] using
      AEInvariantComponents.normalized_alpha_invariant_ae μ₁ μ₂ μW normG normK p0 q0 valueα
        e₀ (fun _ => 1) Set.finite_range_const s ct (fun _ => by norm_num) hs (fun t ht => (h_invariant t ht).2)
  have hFit := GenericAnchorCase2FittedAtCap
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK)
    (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα)
    (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (b₀ := b₀) (b₁ := b₁)
    (p0 := p0) (q0 := q0) h_anchor h_normG h_normK h_normModG h_normModK h_density h_neighborhood
    h_nuisanceBounds h_remainder h_owner d hd hnd h_directions.1 rmod hMod hOriginal hAlpha
    τ hτ hτ1 hτb hτr hτct m hm B hB hTraining hTarget εγ εα signs
  let Cη := 8*(L₁+L₂+1)
  have hCη : 0 < Cη := by dsimp only [Cη]; positivity
  let t := min ((εγ : ℝ)/Cη) τ
  have ht : 0 ≤ t := le_min (div_nonneg εγ.coe_nonneg hCη.le) hτ.le
  let εold : ℝ≥0 := ⟨Cη*t, mul_nonneg hCη.le ht⟩
  have hTime : min ((εold : ℝ)/Cη) gapCap = t := by
    change min ((Cη*t)/Cη) gapCap=t
    rw [mul_div_cancel_left₀ _ (ne_of_gt hCη)]
    exact min_eq_left ((min_le_right _ _).trans hτgap)
  have hGapOld := hGap m hm B hB hTraining hTarget hSlice εold signs
  let ψ := Definitions.GeneralPairedBump m hm B hB signs
  let u := modulateRaw ψ d
  let alt := (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) t,
    signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) t)
  have hGapActual : Real.sign I * (χ alt.1 alt.2 - χ Phat Qhat) ≥ |I| *t^2/4 := by
    have hTimeLiteral : min ((εold : ℝ)/(8*(L₁+L₂+1))) gapCap = t := hTime
    simpa only [hTimeLiteral, rawAlternativeLaws, signedTwoParameterLaw, signedPathLaw_time_zero] using hGapOld
  let A : FixedKernelLowerRebased.CertifiedCase2AlternativesDraft.CertifiedCase2Alternative
      μ₁ μ₂ μW M model Phat Qhat p0 q0 χ d ψ εγ L₁ L₂ τ := {
    value := Definitions.Case2Alternatives μ₁ μ₂ μW Phat Qhat χ p0 q0 d ψ εγ L₁ L₂ τ
    laws := alt
    value_eq := rfl
    laws_eq := by
      simp only [alt, rawAlternativeLaws, signedTwoParameterLaw, signedPathLaw_time_zero]
      rfl
    admissible := hFit.1
    training_represents := hFit.1.2.1
    target_represents := hFit.1.2.2.1
    gap := hGapActual }
  exact ⟨⟨A,hFit.2.1,hFit.2.2⟩⟩

end Papers.GeneralFunctional.RawCommonVersionsProposal

end GenericCase2AssemblyPart5


section GenericCase2AssemblyPart6

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RawCommonVersionsProposal
open Case1RiskComponents Case1FeasibilityComponents Case1GapComponents Case2GapComponents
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




/-- Use [the represented anchor laws and their admissible raw slices](hyp:h_anchor), [the training direction-size axioms](hyp:h_normG), [the target direction-size axioms](hyp:h_normK), [the integrable training-density bounded-modulation inequality](hyp:h_normModG), [the integrable target-density bounded-modulation inequality](hyp:h_normModK), [the represented anchor densities and their common positive lower and upper bounds](hyp:h_density), [the positive density/path radii and regularity constants](hyp:h_neighborhood), [the first and mixed second nuisance differentiability with linear derivative maps](hyp:h_nuisanceC2), [the uniform first and second nuisance derivative bounds](hyp:h_nuisanceBounds), [the quadratic nuisance Taylor remainder bounds](hyp:h_remainder), [the nuisance first-derivative variation bound](hyp:h_change), [the target first and mixed second path differentiability](hyp:h_targetC2), [the bilinear target Hessian and its variation bound](hyp:h_hessian), [the order-ten nondegeneracy of the slicing reference](hyp:h_nontrivial), [convexity and integrability of the raw slice class](hyp:h_convex), [the global-to-fibre nuisance-class dependence](hyp:h_slice), [the fixed-kernel score derivative, dense moment-domain and population-L2 Riesz identities](hyp:h_riesz), [absolute integrability of the source moments, Riesz products and cross-law score differences](hyp:h_integrable), [the target identity as an integrable slice integral](hyp:h_representation), [the local integrable envelopes justifying first and mixed differentiation of that slice integral](hyp:h_dominated), [the finite feasible source directions at the anchor](hyp:h_directions), [the almost-everywhere raw nuisance invariances for the supplied common presentation](hyp:h_invariant), [admissible centered modulated raw rectangles for the supplied anchor presentation](hyp:h_rectangle), [nonzero mixed target curvatures](hyp:h_mixed), [the finite feasible parametric direction with nonzero first target derivative](hyp:h_parametric), [the fixed global/fibre L2-version agreement and measurable statistical-selector compatibility](hyp:h_owner), [the quantile level strictly between one half and one](hyp:h_quantile), [positivity of the parametric floor coefficient](hyp:h_floorConstant), [positive-radius centered modulation paths for the four directions and the parametric direction](hyp:h_modulation), [nonzero diagonal target curvature in the auxiliary-invariant direction](hyp:hpure). [One positive constant before the radius sequences bounds the original fitted-class minimax quantile risk below by the squared regression radius for every vanishing radius pair and all sufficiently large positive sample counts](goal). No parametric floor or Case2 ordering is required for this squared-radius-only conclusion. -/
lemma GenericAnchorCase2QuadraticRiskAE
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
    (hpure : Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀)
 : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C*(εγ N : ℝ)^2) ≤ Definitions.CsMinimaxRisk χ N hN ξ
          ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩
          (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  classical
  let d := normalizedRawDirection μ₁ μ₂ μW normG normK e₀
  let e := normalizedRawDirection μ₁ μ₂ μW normG normK e₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d
  have hI : I ≠ 0 := Case1RiskComponents.normalized_mixed_nonzero μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₀ hpure
  have hIpos : 0 < |I| := abs_pos.mpr hI
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hL₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  let a₀ := min 1 (min (r/4) (min (ct/4) (|I|/(2*(Lχ₃+1)))))
  let s₀ := min a₀ (b₀/4)
  have ha₀ : 0 < a₀ := lt_min (by norm_num) (lt_min (by linarith [h_neighborhood.1])
    (lt_min (by linarith [h_directions.1]) (div_pos hIpos (by positivity))))
  have hs₀ : 0 < s₀ := lt_min ha₀ (by linarith [h_density.2.2.1])
  have hsa : s₀ ≤ a₀ := min_le_left _ _
  have hs1 : s₀ ≤ 1 := hsa.trans (min_le_left _ _)
  have hsb : s₀ ≤ b₀/4 := min_le_right _ _
  have hGeomR4 : 4*s₀ ≤ r := by
    have hh : a₀ ≤ r/4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hGeomCt4 : 4*s₀ ≤ ct := by
    have hh : a₀ ≤ ct/4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hSmall : Lχ₃*s₀ ≤ |I|/2 := by
    have hh : a₀ ≤ |I|/(2*(Lχ₃+1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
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
  have hConstRect := normalized_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK e₀ e₁ (fun _ => 1) ct
    (h_rectangle (fun _ => 1) measurable_const (fun _ => by norm_num)).2
    (by simpa only [modulateRaw_one] using hcd) (by simpa only [modulateRaw_one] using hce)
  simp only [modulateRaw_one] at hConstRect
  have hp00 (u v : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity p0 u.1 v.1 0 0=p0 := by funext x; simp [Definitions.twoParameterDensity]
  have hq00 (u v : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity q0 u.2 v.2 0 0=q0 := by funext x; simp [Definitions.twoParameterDensity]
  have hDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK d e hd he hnD hnE
    r ct s₀ 0 0 hs₀ (by simpa using hs₀.le) (by simpa using hs₀.le) hGeomR4 hGeomCt4 hConstRect
  rw [hp00,hq00] at hDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hDom
  obtain ⟨δ,hδ,hSeg⟩ := hDom.2.1.2
  have hDiag := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat p0 p0 q0 q0 d r δ hδ hSeg
  have hCurvOriginal := target_second_as_slice_integral μ₁ μ₂ μW M model p0 q0 normG normK r m₁ γ Φ
    h_representation h_dominated Phat Qhat p0 q0 d d hDom.1 hDom.2.1 hDom.2.1 hDiag
  have hvD := Case1RiskComponents.slice_first_integrable_of_dominated μ₁ μ₂ μW M model p0 q0 normG normK r Φ h_dominated
    Phat Qhat p0 q0 d d hDom.1 hDom.2.1 hDom.2.1 hDiag
  have hvE := Case1RiskComponents.slice_first_integrable_of_dominated μ₁ μ₂ μW M model p0 q0 normG normK r Φ h_dominated
    Phat Qhat p0 q0 d e hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2
  have hpInt := DensityPresentationComponents.represented_density_integrable ((μ₁.prod μ₂).prod μW) Phat p0 h_anchor.2.1
  have hqInt := DensityPresentationComponents.represented_density_integrable (μ₁.prod μ₂) Qhat q0 h_anchor.2.2.1
  obtain ⟨t₀,ht₀,ht1,htb,hBuild⟩ := GenericAnchorCase2CertifiedFactory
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
    (hpure := hpure)
  let Cη := 8*(L₁+L₂+1)
  have hCη : 0 < Cη := by dsimp only [Cη]; positivity
  let Cnp := |I|/(8*Cη^2)
  have hCnp : 0 < Cnp := div_pos hIpos (by positivity)
  refine ⟨Cnp,hCnp,?_⟩
  intro εγ εα hVanish
  have hsmall : ∀ᶠ N in atTop, (εγ N : ℝ) < t₀*Cη := hVanish.1.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨Ns,hNs⟩ := eventually_atTop.1 hsmall
  refine ⟨Ns,?_⟩
  intro N hNsN hN
  let t := (εγ N : ℝ)/Cη
  have ht : 0 ≤ t := div_nonneg (NNReal.coe_nonneg _) hCη.le
  have htt : t ≤ t₀ := (div_le_iff₀ hCη).mpr (hNs N hNsN).le
  let k := ⌈Real.logb 2 (max (2*(N : ℝ)) (2*Real.exp 1*(N : ℝ)^2/((2*ξ-1)^2/4)))⌉₊
  let m := 2^k
  have hm : 0 < m := Nat.pow_pos (by norm_num)
  have hSize : m=(Definitions.TestingParameters N hN ξ h_quantile).2.1 := rfl
  obtain ⟨B,hPart⟩ := Case1RiskComponents.selected_partition_from_integrable_weights μ₁ μ₂ μW h_nontrivial p0 q0 Φ d d hpInt hqInt
    hd.2.1 hd.2.1 hd.2.2.2.1 hd.2.2.2.1 hvD hvD k
  have hB := hPart.2.1
  let bump := fun signs => Definitions.GeneralPairedBump m hm B hB signs
  let alternatives := fun signs =>
    (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw (bump signs) d).1) t,
     signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ (modulateRaw (bump signs) d).2) t)
  let classN := fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)
  have hTraining : ∀ f ∈ ({p0,d.1} : Set (((Z₁ × Z₂) × W) → ℝ)), ∀ j,
      (∫ o in {o | o.1.1 ∈ B j}, f o ∂(μ₁.prod μ₂).prod μW) = ((2*m : ℕ) : ℝ)⁻¹*∫ o, f o ∂(μ₁.prod μ₂).prod μW := by
    intro f hf j
    rcases Set.mem_insert_iff.mp hf with hfp | hfd
    · simpa only [hfp] using (hPart.2.2.1 p0 (by simp)).2 j
    · have h : f=d.1 := Set.mem_singleton_iff.mp hfd
      simpa only [h] using (hPart.2.2.1 d.1 (by simp)).2 j
  have hTarget : ∀ f ∈ ({q0,d.2} : Set ((Z₁ × Z₂) → ℝ)), ∀ j,
      (∫ z in {z | z.1 ∈ B j}, f z ∂μ₁.prod μ₂) = ((2*m : ℕ) : ℝ)⁻¹*∫ z, f z ∂μ₁.prod μ₂ := by
    intro f hf j
    rcases Set.mem_insert_iff.mp hf with hfp | hfd
    · simpa only [hfp] using (hPart.2.2.2.1 q0 (by simp)).2 j
    · have h : f=d.2 := Set.mem_singleton_iff.mp hfd
      simpa only [h] using (hPart.2.2.2.1 d.2 (by simp)).2 j
  have hSlice := (hPart.2.2.2.2 d (by simp)).2
  have hTime : min ((εγ N : ℝ)/(8*(L₁+L₂+1))) t₀=t := min_eq_left htt
  have hPacket (signs : Fin m → Bool) :
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model (alternatives signs).1 (alternatives signs).2
        (Definitions.affineDensity p0 (modulateRaw (bump signs) d).1 t)
        (Definitions.affineDensity q0 (modulateRaw (bump signs) d).2 t) ∧
      alternatives signs ∈ classN ∧
      |I| *t^2/4 ≤ Real.sign I*(χ (alternatives signs).1 (alternatives signs).2-χ Phat Qhat) := by
    let S := Classical.choice (hBuild t₀ ht₀ le_rfl m hm B hB hTraining hTarget hSlice (εγ N) (εα N) signs)
    let A := S.val
    refine ⟨?_,?_,?_⟩
    · simpa only [A.laws_eq,A.value_eq,Definitions.Case2Alternatives,hTime,
        rawAlternativeLaws,signedTwoParameterLaw,signedPathLaw_time_zero] using A.admissible
    · have hFitA : A.laws ∈ classN := S.property.2
      simpa only [A.laws_eq,hTime,rawAlternativeLaws,signedTwoParameterLaw,signedPathLaw_time_zero] using hFitA
    · simpa only [A.laws_eq,A.value_eq,Definitions.Case2Alternatives,hTime,
        rawAlternativeLaws,signedTwoParameterLaw,signedPathLaw_time_zero] using A.gap
  let π : ProbabilityMeasure (Fin m → Bool) := ⟨(PMF.uniformOfFintype (Fin m → Bool)).toMeasure,by infer_instance⟩
  have hH : Causalean.Stat.Minimax.hellingerSqMeasure (jointSampleLaw Phat Qhat N)
      ((π : Measure (Fin m → Bool)).bind (fun signs => jointSampleLaw (alternatives signs).1 (alternatives signs).2 N)) ≤ (2*ξ-1)^2/4 := by
    exact GenericAnchorCase2Hellinger μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK d hd hnD
      b₀ b₁ h_density N hN ξ h_quantile m hm hSize B hB hTraining hTarget t ht
      (htt.trans htb) (fun signs => (hPacket signs).1)
  have hOwnAnchor := Case1FeasibilityComponents.actual_nuisance_versions μ₁ μ₂ μW M p q coupling
    γClass αClass Γγ Γα valueγ valueα h_owner Phat Qhat p0 q0 h_anchor
  have hAnchor : (Phat,Qhat) ∈ classN := by
    refine ⟨h_anchor.1,hOwnAnchor.1,hOwnAnchor.2.1,hOwnAnchor.1,hOwnAnchor.2.1,?_,?_⟩ <;> simp [l2Error]
  have hAlt : ∀ signs, alternatives signs ∈ classN := fun signs => (hPacket signs).2.1
  have hRiskSigned := Case1RiskComponents.cs_risk_ge_of_full_joint_mixture (fun P Q => Real.sign I*χ P Q) N hN ξ h_quantile
    classN Phat Qhat hAnchor alternatives hAlt π (|I| *t^2/8)
    (fun signs => by have hh := (hPacket signs).2.2; linarith) hH
  have hσ : |Real.sign I|=1 := by
    rcases lt_or_gt_of_ne hI with hneg|hpos
    · rw [Real.sign_of_neg hneg]; norm_num
    · rw [Real.sign_of_pos hpos]; norm_num
  have hRiskQuad := hRiskSigned.trans (Case2RiskComponents.cs_minimax_unit_mul_le χ N hN ξ
    ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩ classN (Real.sign I) hσ)
  have hScale : Cnp*(εγ N : ℝ)^2=|I| *t^2/8 := by
    dsimp only [Cnp,t]
    field_simp
  rw [← hScale] at hRiskQuad
  exact hRiskQuad

end Papers.GeneralFunctional.RawCommonVersionsProposal

end GenericCase2AssemblyPart6


section GenericCase2AssemblyPart7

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


-- keep: Saved legacy endpoint retained for exact old-interface/proof comparison under the explicit preservation instruction; no current production caller is claimed.
/-- Use [the represented anchor laws and their admissible raw slices](hyp:h_anchor), [the training direction-size axioms](hyp:h_normG), [the target direction-size axioms](hyp:h_normK), [the integrable training-density bounded-modulation inequality](hyp:h_normModG), [the integrable target-density bounded-modulation inequality](hyp:h_normModK), [the represented anchor densities and their common positive lower and upper bounds](hyp:h_density), [the positive density/path radii and regularity constants](hyp:h_neighborhood), [the first and mixed second nuisance differentiability with linear derivative maps](hyp:h_nuisanceC2), [the uniform first and second nuisance derivative bounds](hyp:h_nuisanceBounds), [the quadratic nuisance Taylor remainder bounds](hyp:h_remainder), [the nuisance first-derivative variation bound](hyp:h_change), [the target first and mixed second path differentiability](hyp:h_targetC2), [the bilinear target Hessian and its variation bound](hyp:h_hessian), [the order-ten nondegeneracy of the slicing reference](hyp:h_nontrivial), [convexity and integrability of the raw slice class](hyp:h_convex), [the global-to-fibre nuisance-class dependence](hyp:h_slice), [the fixed-kernel score derivative, dense moment-domain and population-L2 Riesz identities](hyp:h_riesz), [absolute integrability of the source moments, Riesz products and cross-law score differences](hyp:h_integrable), [the target identity as an integrable slice integral](hyp:h_representation), [the local integrable envelopes justifying first and mixed differentiation of that slice integral](hyp:h_dominated), [the finite feasible source directions at the anchor](hyp:h_directions), [the statistical law-class nuisance invariances](hyp:h_invariant), [law-level centered modulated rectangles in the original model](hyp:h_rectangle), [nonzero mixed target curvatures](hyp:h_mixed), [the finite feasible parametric direction with nonzero first target derivative](hyp:h_parametric), [the fixed global/fibre L2-version agreement and measurable statistical-selector compatibility](hyp:h_owner), [the quantile level strictly between one half and one](hyp:h_quantile), [positivity of the parametric floor coefficient](hyp:h_floorConstant), [positive-radius centered modulation paths for the four directions and the parametric direction](hyp:h_modulation), [nonzero diagonal target curvature in the auxiliary-invariant direction](hyp:hpure). [One positive constant before the radius sequences bounds the original fitted-class minimax quantile risk below by the squared regression radius plus the inverse-square-root sample term for every vanishing, eventually floored radius pair with auxiliary radius strictly below regression radius at every index for all sufficiently large positive sample counts](goal). The Case2 ordering and eventual parametric floors occur in the conclusion’s permitted radius regimes, not as assumed rate conclusions. -/
lemma SourceLawCase2AsymptoticSeparationAE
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

    (hpure : Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀)
    : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα →
      Assumptions.Case2RadiusOrder εγ εα →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ)^2 + (Real.sqrt N)⁻¹)) ≤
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
  have hG2 : (C.e 2).1 =ᵐ[((μ₁.prod μ₂).prod μW)] e₀.1 := by
    simpa [mainFourDirections] using (C.e_ae 2).1
  have hK2 : (C.e 2).2 =ᵐ[μ₁.prod μ₂] e₀.2 := by
    simpa [mainFourDirections] using (C.e_ae 2).2
  have hPureNew : Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ (C.e 2) := by
    change targetSecondRaw μ₁ μ₂ μW Phat Qhat χ (C.e 2) (C.e 2) ≠ 0
    rw [targetSecondRaw_congr_ae μ₁ μ₂ μW Phat Qhat χ e₀ e₀ (C.e 2) (C.e 2) hG2 hK2 hG2 hK2]
    exact hpure
  obtain ⟨Cnp,hCnp,hQuadratic⟩ := GenericAnchorCase2QuadraticRiskAE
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
    hRectangleNew hMixedNew h_parametric h_owner h_quantile h_floorConstant hModulationNew hPureNew
  obtain ⟨Cp,hCp,hParam⟩ := ParametricRateComponents.parametric_rootn_convex
    (h_anchor := h_anchor) (h_normG := h_normG) (h_normK := h_normK) (h_convex := h_convex)
    (h_density := ⟨b₀,b₁,h_density⟩) (h_neighborhood := h_neighborhood) (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds) (h_remainder := h_remainder) (h_change := h_change)
    (h_targetC2 := h_targetC2) (h_hessian := h_hessian) (h_parametric := ⟨dc,h_parametric⟩)
    (h_quantile := h_quantile) (h_floorConstant := h_floorConstant) (h_owner := h_owner)
  let Cfinal := min Cnp Cp/2
  have hCfinal : 0 < Cfinal := div_pos (lt_min hCnp hCp) (by norm_num)
  refine ⟨Cfinal,hCfinal,?_⟩
  intro εγ εα hReg _hOrder
  obtain ⟨Nnp,hProductN⟩ := hQuadratic εγ εα ⟨hReg.2.1,hReg.2.2.1⟩
  obtain ⟨Np,hParamN⟩ := hParam εγ εα (Case1RiskComponents.example_floor_for_parametric cmin εγ εα hReg)
  refine ⟨max Nnp Np,?_⟩
  intro N hNN hN
  have hRP := hProductN N ((le_max_left _ _).trans hNN) hN
  have hRR := hParamN N ((le_max_right _ _).trans hNN) hN
  let u := (εγ N : ℝ)^2
  let v := (Real.sqrt (N : ℝ))⁻¹
  have hu : 0 ≤ u := sq_nonneg _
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

end GenericCase2AssemblyPart7

