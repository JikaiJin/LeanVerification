module

public import Papers.GeneralFunctional.Helpers.Case1DensityPartition
public import Papers.GeneralFunctional.AlignmentV2PredicateBindings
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
public import Mathlib.Tactic.Ext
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
# AlignmentV2NaturalCase1Aux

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

section NaturalCase1AuxPart0


open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RawCommonVersionsProposal
open Papers.GeneralFunctional.Case1FeasibilityComponents Papers.GeneralFunctional.Case1GapComponents

/-- Under [unit absolute bounds on the first scaling coefficient](hyp:hc₀) and [the second scaling coefficient](hyp:hc₁), [an actual-law rectangle](hyp:hrect) gives [the same actual-law rectangle after scaling both directions, without raw slice-admissibility requirements](goal). -/
lemma natural_case1_law_rectangle_scale {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W) (r c₀ c₁ : ℝ) (hc₀ : |c₀| ≤ 1) (hc₁ : |c₁| ≤ 1)
    (hrect : LawRectangle μ₁ μ₂ μW model P Q d₀ d₁ r r) :
    LawRectangle μ₁ μ₂ μW model P Q (scaleRaw c₀ d₀) (scaleRaw c₁ d₁) r r := by
  intro s t hs ht
  have hs' : |s*c₀| ≤ r := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hc₀ (abs_nonneg s)).trans (by simpa using hs)
  have ht' : |t*c₁| ≤ r := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hc₁ (abs_nonneg t)).trans (by simpa using ht)
  obtain ⟨R,S,hR,hS,hpres⟩ := hrect (s*c₀) (t*c₁) hs' ht'
  refine ⟨R,S,?_,?_,?_⟩
  · simpa only [scaleRaw,density_scale,smul_smul] using hR
  · simpa only [scaleRaw,density_scale,smul_smul] using hS
  · exact hpres

/-- With [the signed training-direction gauge](hyp:normG) and [the signed target-direction gauge](hyp:normK), given [actual law feasibility of every centered modulated source rectangle](hyp:hrect), [centering of both normalized oriented modulated directions](hyp:hcenter), and [positive oriented mixed target curvature](hyp:hI), [the full original time cap remains law-feasible for the normalized oriented pair](goal). -/
lemma natural_case1_oriented_law_rectangle {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W) (ψ : Z₁ → ℝ) (r : ℝ)
    (hrect : RawCentered μ₁ μ₂ μW (modulateRaw ψ d₀) → RawCentered μ₁ μ₂ μW (modulateRaw ψ d₁) →
      LawRectangle μ₁ μ₂ μW model P Q (modulateRaw ψ d₀) (modulateRaw ψ d₁) r r)
    (hcenter : RawCentered μ₁ μ₂ μW (modulateRaw ψ (orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁).1) ∧
      RawCentered μ₁ μ₂ μW (modulateRaw ψ (orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁).2))
    (hI : 0 < targetSecondRaw μ₁ μ₂ μW P Q χ (orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁).1
      (orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁).2) :
    LawRectangle μ₁ μ₂ μW model P Q
      (modulateRaw ψ (orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁).1)
      (modulateRaw ψ (orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁).2) r r := by
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁
  let n₀ := normalizedRawDirection μ₁ μ₂ μW normG normK d₀
  let n₁ := normalizedRawDirection μ₁ μ₂ μW normG normK d₁
  let c₀ := (max 1 (rawDirectionNorm μ₁ μ₂ μW normG normK d₀))⁻¹
  let k₁ := (max 1 (rawDirectionNorm μ₁ μ₂ μW normG normK d₁))⁻¹
  let J := targetSecondRaw μ₁ μ₂ μW P Q χ n₀ n₁
  let c₁ := Real.sign J*k₁
  have hc₀ := Case1FeasibilityComponents.normalization_factor μ₁ μ₂ μW normG normK d₀
  have hk₁ := Case1FeasibilityComponents.normalization_factor μ₁ μ₂ μW normG normK d₁
  change 0 < c₀ ∧ c₀ ≤ 1 at hc₀
  change 0 < k₁ ∧ k₁ ≤ 1 at hk₁
  have heq₀ : dd.1 = scaleRaw c₀ d₀ := rfl
  have heq₁ : dd.2 = scaleRaw c₁ d₁ := by
    change scaleRaw (Real.sign J) (scaleRaw k₁ d₁) = scaleRaw (Real.sign J*k₁) d₁
    exact scaleRaw_mul _ _ _
  have hc₁ : c₁ ≠ 0 := by
    intro hz
    have hd1 : dd.2 = 0 := by rw [heq₁,hz,scaleRaw_zero]
    change 0 < targetSecondRaw μ₁ μ₂ μW P Q χ dd.1 dd.2 at hI
    rw [hd1,targetSecondRaw_zero_right] at hI
    exact (lt_irrefl (0 : ℝ)) hI
  have hsign : |Real.sign J| ≤ 1 := by
    rcases Real.sign_apply_eq J with h|h|h <;> rw [h] <;> norm_num
  have hc₁b : |c₁| ≤ 1 := by
    dsimp only [c₁]
    rw [abs_mul,abs_of_pos hk₁.1]
    nlinarith [mul_nonneg (sub_nonneg.mpr hsign) hk₁.1.le]
  have hcent₀ := hcenter.1
  have hcent₁ := hcenter.2
  change RawCentered μ₁ μ₂ μW (modulateRaw ψ dd.1) at hcent₀
  change RawCentered μ₁ μ₂ μW (modulateRaw ψ dd.2) at hcent₁
  rw [heq₀,modulate_scale] at hcent₀
  rw [heq₁,modulate_scale] at hcent₁
  have horig₀ := (centered_scale_iff μ₁ μ₂ μW _ c₀ hc₀.1.ne').mp hcent₀
  have horig₁ := (centered_scale_iff μ₁ μ₂ μW _ c₁ hc₁).mp hcent₁
  change LawRectangle μ₁ μ₂ μW model P Q (modulateRaw ψ dd.1) (modulateRaw ψ dd.2) r r
  rw [heq₀,heq₁,modulate_scale,modulate_scale]
  exact natural_case1_law_rectangle_scale μ₁ μ₂ μW model P Q _ _ r c₀ c₁
    (by simpa only [abs_of_pos hc₀.1] using hc₀.2) hc₁b (hrect horig₀ horig₁)
/-- Given [the anchor density representation](hyp:hp), [the endpoint density representation](hyp:hq), [measurability of both direction densities](hyp:hg₀m,hg₁m), [absolute integrability of both direction densities](hyp:hg₀,hg₁), and [the actual signed two-parameter law identity](hyp:hpath), [the literal two-parameter affine density represents that endpoint law, without requiring raw-model membership](goal). -/
lemma natural_case1_two_parameter_density_represents {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P Q : ProbabilityMeasure Ω) (p q g₀ g₁ : Ω → ℝ)
    (hp : RepresentsDensity μ P p) (hq : RepresentsDensity μ Q q)
    (hg₀m : Measurable g₀) (hg₁m : Measurable g₁)
    (hg₀ : Integrable g₀ μ) (hg₁ : Integrable g₁ μ) (a b : ℝ)
    (hpath : (Q : Measure Ω).toSignedMeasure = (P : Measure Ω).toSignedMeasure +
      a • μ.withDensityᵥ g₀ + b • μ.withDensityᵥ g₁) :
    RepresentsDensity μ Q (Definitions.twoParameterDensity p g₀ g₁ a b) := by
  have hSum : μ.withDensityᵥ (fun x => a*g₀ x+b*g₁ x) =
      a • μ.withDensityᵥ g₀+b • μ.withDensityᵥ g₁ := by
    change μ.withDensityᵥ ((fun x => a*g₀ x)+(fun x => b*g₁ x)) = _
    rw [withDensityᵥ_add (hg₀.const_mul a) (hg₁.const_mul b)]
    rw [density_scale,density_scale]
  have hRep := DensityPresentationComponents.affine_density_represents μ P Q p q
    (fun x => a*g₀ x+b*g₁ x) hp hq
    ((measurable_const.mul hg₀m).add (measurable_const.mul hg₁m))
    ((hg₀.const_mul a).add (hg₁.const_mul b)) 1
    (by simpa only [one_smul,hSum,add_assoc] using hpath)
  have hFun : Definitions.twoParameterDensity p g₀ g₁ a b =
      (fun x => p x+1*(a*g₀ x+b*g₁ x)) := by
    funext x
    dsimp only [Definitions.twoParameterDensity]
    ring
  rw [hFun]
  exact hRep

end Papers.GeneralFunctional.RawCommonVersionsProposal


end NaturalCase1AuxPart0

-- NATURAL CASE1 AUX INPUT formalization/checks/current_alignment_repair_v2/raw_affine_case2_risk/natural_case1_aux/SourceLawCase1Gap.UNCOMPILED.lean
section NaturalCase1AuxPart1


open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.RawCommonVersionsProposal
open Papers.GeneralFunctional.Case1FeasibilityComponents
open Papers.GeneralFunctional.Case1GapComponents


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



/-- [Uniformly over signs, the original Case1 alternative has target gap at least I times the original two scale coefficients divided by four, eventually for every supplied qualifying partition sequence.](goal) Use [the nuisance-radius sequences](hyp:εγ,εα), [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [invariance of the law-indexed nuisance L2 classes](hyp:h_invariant), [actual-law two-step feasibility for every centered unit-bounded measurable modulation](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the vanishing nuisance radii](hyp:hvanish), [the regression radius bounded by the auxiliary radius](hyp:horder), [the positive paired-partition size at each sample index](hyp:m), [positivity of each paired-partition size](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the complete eight-weight balance for each supplied qualifying partition](hyp:hpartition), [the curvature-dependent balancing cap](hyp:hbalance). -/
lemma SourceLawCase1FunctionalValueGapAE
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
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)))
    (horder : Assumptions.Case1RadiusOrder εγ εα)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition :
      let C := commonMainLawPresentation μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
        d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
      ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ (C.e 0) (C.e 1)
        Assumptions.Case1SelectedPartition μ₁ μ₂ μW C.p0 C.q0 Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ signs : Fin (m N) → Bool,
      let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
      let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
      let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2
      χ PQ.1 PQ.2 - χ Phat Qhat ≥ I * ab.1 * ab.2 / 4 := by
  classical
  let C := commonMainLawPresentation μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
  let c := ct/4
  let aSmall := min a₀ (ct/16)
  let ddOld := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
  let ddNew := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ (C.e 0) (C.e 1)
  let Iold := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ ddOld.1 ddOld.2
  let Inew := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ ddNew.1 ddNew.2
  have hct : 0 < ct := h_directions.1
  have hc : 0 < c := by dsimp [c]; positivity
  have hcc : c ≤ ct := by dsimp [c]; linarith
  have haSmall : 0 < aSmall := lt_min ha₀ (div_pos hct (by norm_num))
  have haSmallOld : aSmall ≤ a₀ := min_le_left _ _
  have hcaps : a₀ ≤ 1 ∧ a₀ ≤ r/4 ∧ a₀ ≤ b₀/4 ∧ a₀ ≤ ct/4 := by
    simpa only [le_min_iff] using hcap
  have haSmallCt : aSmall ≤ c/4 := by
    dsimp [aSmall,c]
    nlinarith [min_le_right a₀ (ct/16)]
  have hcapSmall : aSmall ≤ min 1 (min (r/4) (min (b₀/4) (c/4))) :=
    le_min (haSmallOld.trans hcaps.1)
      (le_min (haSmallOld.trans hcaps.2.1)
        (le_min (haSmallOld.trans hcaps.2.2.1) haSmallCt))
  have hAE₀ : (C.e 0).1 =ᵐ[((μ₁.prod μ₂).prod μW)] d₀.1 ∧
      (C.e 0).2 =ᵐ[μ₁.prod μ₂] d₀.2 := by simpa [mainFourDirections] using C.e_ae 0
  have hAE₁ : (C.e 1).1 =ᵐ[((μ₁.prod μ₂).prod μW)] d₁.1 ∧
      (C.e 1).2 =ᵐ[μ₁.prod μ₂] d₁.2 := by simpa [mainFourDirections] using C.e_ae 1
  have hOriented := orientedCase1Directions_congr_ae μ₁ μ₂ μW normG normK Phat Qhat χ
    d₀ d₁ (C.e 0) (C.e 1) hAE₀.1 hAE₀.2 hAE₁.1 hAE₁.2
  have hIeq : Inew = Iold :=
    targetSecondRaw_congr_ae μ₁ μ₂ μW Phat Qhat χ ddOld.1 ddOld.2 ddNew.1 ddNew.2
      hOriented.1 hOriented.2.1 hOriented.2.2.1 hOriented.2.2.2
  have hbalanceNew : aSmall ≤ Inew/(16*(Lχ₃+1)) := by
    rw [hIeq]
    exact haSmallOld.trans hbalance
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
  have hGap := GenericAnchorCase1FunctionalValueGapAE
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
    hRectangleNew hMixedNew h_parametric h_owner h_quantile h_floorConstant hModulationNew
    aSmall haSmall hcapSmall εγ εα hvanish horder m hm B hB hpartition hbalanceNew
  obtain ⟨NGap,hGap⟩ := hGap
  have hCapEqual := case1Scales_eventually_cap_eq εγ εα L₁ L₂ Lχ₂ Iold aSmall a₀
    haSmall ha₀ hvanish.2
  obtain ⟨NCap,hCapEqual⟩ := Filter.eventually_atTop.mp hCapEqual
  refine ⟨max NGap NCap,?_⟩
  intro N hN signs
  have hGN := hGap N ((le_max_left _ _).trans hN) signs
  have hAB := hCapEqual N ((le_max_right _ _).trans hN)
  dsimp only at hGN ⊢
  dsimp only [Inew,Iold,ddNew,ddOld] at hIeq hAB
  rw [hIeq,hAB] at hGN
  let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
  let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ Iold a₀
  have hLaws := rawAlternativeLaws_congr_ae μ₁ μ₂ μW Phat Qhat ddOld.1 ddOld.2 ddNew.1 ddNew.2
    hOriented.1 hOriented.2.1 hOriented.2.2.1 hOriented.2.2.2 ψ ab.1 ab.2
  change χ (rawAlternativeLaws μ₁ μ₂ μW Phat Qhat ddNew.1 ddNew.2 ψ ab.1 ab.2).1
      (rawAlternativeLaws μ₁ μ₂ μW Phat Qhat ddNew.1 ddNew.2 ψ ab.1 ab.2).2 -
      χ Phat Qhat ≥ Iold*ab.1*ab.2/4 at hGN
  rw [hLaws] at hGN
  exact hGN

end Papers.GeneralFunctional.RawCommonVersionsProposal


end NaturalCase1AuxPart1

-- NATURAL CASE1 AUX INPUT formalization/checks/current_alignment_repair_v2/raw_affine_case2_risk/natural_case1_aux/SourceLawCase1Feasibility.UNCOMPILED.lean
section NaturalCase1AuxPart2


open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.RawCommonVersionsProposal
open Papers.GeneralFunctional.Case1FeasibilityComponents
open Papers.GeneralFunctional.Case1GapComponents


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



/-- [Eventually, every original Case1 alternative belongs to the original fitted uncertainty class and both literal density distances from the statistical anchors are at most r/2.](goal) Use [the nuisance-radius sequences](hyp:εγ,εα), [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [invariance of the law-indexed nuisance L2 classes](hyp:h_invariant), [actual-law two-step feasibility for every centered unit-bounded measurable modulation](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the vanishing nuisance radii](hyp:hvanish), [the regression radius bounded by the auxiliary radius](hyp:horder), [the positive paired-partition size at each sample index](hyp:m), [positivity of each paired-partition size](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the complete eight-weight balance for each supplied qualifying partition](hyp:hpartition), [the curvature-dependent balancing cap](hyp:hbalance). -/
lemma SourceLawCase1BumpPerturbationsFeasibleAE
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
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)))
    (horder : Assumptions.Case1RadiusOrder εγ εα)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition :
      let C := commonMainLawPresentation μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
        d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
      ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ (C.e 0) (C.e 1)
        Assumptions.Case1SelectedPartition μ₁ μ₂ μW C.p0 C.q0 Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ signs : Fin (m N) → Bool,
      let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
      let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
      let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2
      PQ ∈ fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N) ∧
        densityDistance ((μ₁.prod μ₂).prod μW)
          (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2 ψ ab.1 ab.2).1
          (p Phat) ≤ ENNReal.ofReal (r / 2) ∧
        densityDistance (μ₁.prod μ₂)
          (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2 ψ ab.1 ab.2).2
          (q Qhat) ≤ ENNReal.ofReal (r / 2) := by
  classical
  let C := commonMainLawPresentation μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
  let c := ct/4
  let aSmall := min a₀ (ct/16)
  let ddOld := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
  let ddNew := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ (C.e 0) (C.e 1)
  let Iold := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ ddOld.1 ddOld.2
  let Inew := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ ddNew.1 ddNew.2
  have hct : 0 < ct := h_directions.1
  have hc : 0 < c := by dsimp [c]; positivity
  have hcc : c ≤ ct := by dsimp [c]; linarith
  have haSmall : 0 < aSmall := lt_min ha₀ (div_pos hct (by norm_num))
  have haSmallOld : aSmall ≤ a₀ := min_le_left _ _
  have hcaps : a₀ ≤ 1 ∧ a₀ ≤ r/4 ∧ a₀ ≤ b₀/4 ∧ a₀ ≤ ct/4 := by
    simpa only [le_min_iff] using hcap
  have haSmallCt : aSmall ≤ c/4 := by
    dsimp [aSmall,c]
    nlinarith [min_le_right a₀ (ct/16)]
  have hcapSmall : aSmall ≤ min 1 (min (r/4) (min (b₀/4) (c/4))) :=
    le_min (haSmallOld.trans hcaps.1)
      (le_min (haSmallOld.trans hcaps.2.1)
        (le_min (haSmallOld.trans hcaps.2.2.1) haSmallCt))
  have hAE₀ : (C.e 0).1 =ᵐ[((μ₁.prod μ₂).prod μW)] d₀.1 ∧
      (C.e 0).2 =ᵐ[μ₁.prod μ₂] d₀.2 := by simpa [mainFourDirections] using C.e_ae 0
  have hAE₁ : (C.e 1).1 =ᵐ[((μ₁.prod μ₂).prod μW)] d₁.1 ∧
      (C.e 1).2 =ᵐ[μ₁.prod μ₂] d₁.2 := by simpa [mainFourDirections] using C.e_ae 1
  have hOriented := orientedCase1Directions_congr_ae μ₁ μ₂ μW normG normK Phat Qhat χ
    d₀ d₁ (C.e 0) (C.e 1) hAE₀.1 hAE₀.2 hAE₁.1 hAE₁.2
  have hIeq : Inew = Iold :=
    targetSecondRaw_congr_ae μ₁ μ₂ μW Phat Qhat χ ddOld.1 ddOld.2 ddNew.1 ddNew.2
      hOriented.1 hOriented.2.1 hOriented.2.2.1 hOriented.2.2.2
  have hbalanceNew : aSmall ≤ Inew/(16*(Lχ₃+1)) := by
    rw [hIeq]
    exact haSmallOld.trans hbalance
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
  have hFeas := GenericAnchorCase1BumpPerturbationsFeasibleAE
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
    hRectangleNew hMixedNew h_parametric h_owner h_quantile h_floorConstant hModulationNew
    aSmall haSmall hcapSmall εγ εα hvanish horder m hm B hB hpartition hbalanceNew
  obtain ⟨NFeas,hFeas⟩ := hFeas
  have hCapEqual := case1Scales_eventually_cap_eq εγ εα L₁ L₂ Lχ₂ Iold aSmall a₀
    haSmall ha₀ hvanish.2
  obtain ⟨NCap,hCapEqual⟩ := Filter.eventually_atTop.mp hCapEqual
  refine ⟨max NFeas NCap,?_⟩
  intro N hN signs
  have hGN := hFeas N ((le_max_left _ _).trans hN) signs
  have hAB := hCapEqual N ((le_max_right _ _).trans hN)
  dsimp only at hGN ⊢
  dsimp only [Inew,Iold,ddNew,ddOld] at hIeq hAB
  rw [hIeq,hAB] at hGN
  let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
  let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ Iold a₀
  have hLaws := rawAlternativeLaws_congr_ae μ₁ μ₂ μW Phat Qhat ddOld.1 ddOld.2 ddNew.1 ddNew.2
    hOriented.1 hOriented.2.1 hOriented.2.2.1 hOriented.2.2.2 ψ ab.1 ab.2
  have hDP :
      densityDistance ((μ₁.prod μ₂).prod μW)
        (Definitions.Case1Alternatives (p Phat) (q Qhat) ddOld.1 ddOld.2 ψ ab.1 ab.2).1 (p Phat) =
      densityDistance ((μ₁.prod μ₂).prod μW)
        (Definitions.Case1Alternatives C.p0 C.q0 ddNew.1 ddNew.2 ψ ab.1 ab.2).1 C.p0 := by
    unfold densityDistance
    apply eLpNorm_congr_ae
    filter_upwards [hOriented.1,hOriented.2.2.1] with o h0 h1
    dsimp only [Definitions.Case1Alternatives,Definitions.twoParameterDensity,modulateRaw]
    rw [h0,h1]
    ring
  have hDQ :
      densityDistance (μ₁.prod μ₂)
        (Definitions.Case1Alternatives (p Phat) (q Qhat) ddOld.1 ddOld.2 ψ ab.1 ab.2).2 (q Qhat) =
      densityDistance (μ₁.prod μ₂)
        (Definitions.Case1Alternatives C.p0 C.q0 ddNew.1 ddNew.2 ψ ab.1 ab.2).2 C.q0 := by
    unfold densityDistance
    apply eLpNorm_congr_ae
    filter_upwards [hOriented.2.1,hOriented.2.2.2] with z h0 h1
    dsimp only [Definitions.Case1Alternatives,Definitions.twoParameterDensity,modulateRaw]
    rw [h0,h1]
    ring
  refine ⟨?_,?_,?_⟩
  · have hMember := hGN.1
    change rawAlternativeLaws μ₁ μ₂ μW Phat Qhat ddNew.1 ddNew.2 ψ ab.1 ab.2 ∈
      fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N) at hMember
    rw [hLaws] at hMember
    exact hMember
  · rw [hDP]
    exact hGN.2.1
  · rw [hDQ]
    exact hGN.2.2

end Papers.GeneralFunctional.RawCommonVersionsProposal


end NaturalCase1AuxPart2

-- NATURAL CASE1 AUX INPUT formalization/checks/current_alignment_repair_v2/raw_affine_case2_risk/natural_case1_aux/SourceLawCase1Hellinger.UNCOMPILED.lean
section NaturalCase1AuxPart3


open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RawCommonVersionsProposal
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


local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in

/-- [For every positive sample count with the specified testing size, the original uniform-sign mixture has Hellinger square at most delta-xi at the original scales and cap.](goal) Use [the nuisance-radius sequences](hyp:εγ,εα), [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [invariance of the law-indexed nuisance L2 classes](hyp:h_invariant), [actual-law two-step feasibility for every centered unit-bounded measurable modulation](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the vanishing nuisance radii](hyp:hvanish), [the regression radius bounded by the auxiliary radius](hyp:horder), [the positive paired-partition size at each sample index](hyp:m), [positivity of each paired-partition size](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the complete eight-weight balance for each supplied qualifying partition](hyp:hpartition), [the curvature-dependent balancing cap](hyp:hbalance), [the prescribed testing-size relation](hyp:hsize). -/
lemma SourceLawCase1HellingerBound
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
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)))
    (horder : Assumptions.Case1RadiusOrder εγ εα)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    (hsize : ∀ N, ∀ hN : 0 < N, m N = (Definitions.TestingParameters N hN ξ h_quantile).2.1)
    :
    let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∀ N : ℕ, 0 < N →
      let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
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
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hLχ₂ : 0 < Lχ₂ := h_neighborhood.2.2.2.2.1
  have hLχ₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  have hcaps : a₀ ≤ 1 ∧ a₀ ≤ r/4 ∧ a₀ ≤ b₀/4 ∧ a₀ ≤ ct/4 := by simpa only [le_min_iff] using hcap
  have hfd₀ := (h_directions.2 d₀ (by simp)).1
  have hfd₁ := (h_directions.2 d₁ (by simp)).1
  have hdd := oriented_finite_and_norm μ₁ μ₂ μW normG normK h_normG h_normK Phat Qhat χ d₀ d₁ hfd₀ hfd₁
  have hdn₀ := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.1 hdd.1 hdd.2.2.1
  have hdn₁ := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.2 hdd.2.1 hdd.2.2.2
  have hI : 0 < I := by
    have hden : 0 < 16*(Lχ₃+1) := by positivity
    have hh := (lt_div_iff₀ hden).mp (lt_of_lt_of_le ha₀ hbalance)
    simpa only [zero_mul] using hh
  dsimp only
  intro N hN
  let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
  let a := ab.1
  let b := ab.2
  let d : (Z₁ × Z₂) × W → ℝ := fun x => a*dd.1.1 x+b*dd.2.1 x
  let e : Z₁ × Z₂ → ℝ := fun x => a*dd.1.2 x+b*dd.2.2 x
  let alternatives := fun signs => rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2
    (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b
  have hSc := scale_bounds (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀ hL₁ hL₂ hLχ₂ hI ha₀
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
  have hpart : Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N) := hpartition N
  have hpB := (hpart.2.2.1 (p Phat) (by simp)).2
  have hqB := (hpart.2.2.2.1 (q Qhat) (by simp)).2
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
  have hReps (signs : Fin (m N) → Bool) :
      RepresentsDensity ((μ₁.prod μ₂).prod μW) (alternatives signs).1
        (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2
          (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).1 ∧
      RepresentsDensity (μ₁.prod μ₂) (alternatives signs).2
        (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2
          (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).2 := by
    let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
    have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable (hm N) (B N) (hB N) signs
    have hbψ (x : Z₁) : |ψ x| ≤ 1 := by
      have h := PairedBumpComponents.bump_square_one (hm N) (B N) (hB N) signs x
      change ψ x^2=1 at h
      nlinarith [sq_abs (ψ x),abs_nonneg (ψ x)]
    have hCenter := case1_partition_centered μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2
      (hm N) (B N) (hB N) (hpartition N) signs
    have hRect := natural_case1_oriented_law_rectangle μ₁ μ₂ μW model Phat Qhat normG normK χ
      d₀ d₁ ψ ct (h_rectangle ψ hmψ hbψ).1 hCenter hI
    have hs : |a| ≤ ct := by rw [abs_of_nonneg ha]; linarith [hcaps.2.2.2]
    have ht : |b| ≤ ct := by rw [abs_of_nonneg hb]; linarith [hcaps.2.2.2]
    obtain ⟨R,S,hR,hS,hMem⟩ := hRect a b hs ht
    have hLawP := signedTwoParameterLaw_realizes Phat
      (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ dd.1).1)
      (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ dd.2).1) ct
      (fun u v hu hv => by obtain ⟨R,S,hR,_hS,_hMem⟩ := hRect u v hu hv; exact ⟨R,hR⟩) a b hs ht
    have hLawQ := signedTwoParameterLaw_realizes Qhat
      ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ dd.1).2)
      ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ dd.2).2) ct
      (fun u v hu hv => by obtain ⟨R,S,_hR,hS,_hMem⟩ := hRect u v hu hv; exact ⟨S,hS⟩) a b hs ht
    have hEqP : (alternatives signs).1 = R := probability_eq_of_signed _ _ (hLawP.trans hR.symm)
    have hEqQ : (alternatives signs).2 = S := probability_eq_of_signed _ _ (hLawQ.trans hS.symm)
    have hSelected := feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling
      (alternatives signs).1 (alternatives signs).2 (by simpa only [hEqP,hEqQ] using hMem)
    have hu₀ := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK
      dd.1 hdd.1 hdd.2.2.1 ψ hmψ hbψ
    have hu₁ := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK
      dd.2 hdd.2.1 hdd.2.2.2 ψ hmψ hbψ
    exact ⟨natural_case1_two_parameter_density_represents _ Phat (alternatives signs).1
      (p Phat) (p (alternatives signs).1) _ _ h_density.1 hSelected.2.1
      hu₀.1.1 hu₁.1.1 hu₀.1.2.1 hu₁.1.2.1 a b hLawP,
      natural_case1_two_parameter_density_represents _ Qhat (alternatives signs).2
      (q Qhat) (q (alternatives signs).2) _ _ h_density.2.1 hSelected.2.2.1
      hu₀.1.2.2.1 hu₁.1.2.2.1 hu₀.1.2.2.2.1 hu₁.1.2.2.2.1 a b hLawQ⟩
  have hPRep (signs : Fin (m N) → Bool) : RepresentsDensity ((μ₁.prod μ₂).prod μW) (alternatives signs).1
      (fun x => (p Phat) x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1.1*d x) := by
    have heq : (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2
      (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).1 =
      (fun x => (p Phat) x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1.1*d x) := by
      funext x
      simp only [Definitions.Case1Alternatives,Definitions.twoParameterDensity,modulateRaw,d]
      ring
    exact heq ▸ (hReps signs).1
  have hQRep (signs : Fin (m N) → Bool) : RepresentsDensity (μ₁.prod μ₂) (alternatives signs).2
      (fun x => (q Qhat) x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1*e x) := by
    have heq : (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2
      (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).2 =
      (fun x => (q Qhat) x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1*e x) := by
      funext x
      simp only [Definitions.Case1Alternatives,Definitions.twoParameterDensity,modulateRaw,e]
      ring
    exact heq ▸ (hReps signs).2
  have hsz := testing_size_bounds N hN ξ h_quantile
  rw [← hsize N hN] at hsz
  have hbound := Case1HellingerComponents.heterogeneous_paired_bound ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    Phat Qhat (fun signs => (alternatives signs).1) (fun signs => (alternatives signs).2)
    (p Phat) d (q Qhat) e (fun x => x.1.1) Prod.fst (B N) (hB N) N (hm N) hsz.2.1 hsz.1
    h_density.1 h_density.2.1 (measurable_fst.comp measurable_fst) measurable_fst hd he hpB hqB hdB heB hPRep hQRep
    b₀ h_density.2.2.1 (h_density.2.2.2.2.1.mono fun _ hx => hx.1) (h_density.2.2.2.2.2.mono fun _ hx => hx.1) hdN heN
  have hδ : 0 ≤ (2*ξ-1)^2/4 := by positivity
  have hfinal := hbound.trans (ENNReal.ofReal_le_ofReal hsz.2.2.2)
  apply (ENNReal.ofReal_le_ofReal_iff hδ).mp
  exact hfinal






end Papers.GeneralFunctional.RawCommonVersionsProposal

end NaturalCase1AuxPart3

-- NATURAL CASE1 AUX INPUT formalization/checks/current_alignment_repair_v2/raw_affine_case2_risk/natural_case1_aux/NaturalCase1PublicWrappers3.UNCOMPILED.lean
section NaturalCase1AuxPart4



section
open Papers.GeneralFunctional.RawCommonVersionsProposal


open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.NaturalCase1AuxSource
open Papers.GeneralFunctional.Case1FeasibilityComponents
open Papers.GeneralFunctional.Case1GapComponents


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
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ



/-- [Eventually, every original Case1 alternative belongs to the original fitted uncertainty class and both literal density distances from the statistical anchors are at most r/2.](goal) Use [the nuisance-radius sequences](hyp:εγ,εα), [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [invariance of the law-indexed nuisance L2 classes](hyp:h_invariant), [actual-law two-step feasibility for every centered unit-bounded measurable modulation](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the vanishing nuisance radii](hyp:hvanish), [the regression radius bounded by the auxiliary radius](hyp:horder), [the positive paired-partition size at each sample index](hyp:m), [positivity of each paired-partition size](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the complete eight-weight balance for each supplied qualifying partition](hyp:hpartition), [the curvature-dependent balancing cap](hyp:hbalance). -/
-- Saved legacy API; its statement and proof remain available for interface comparison.
-- keep: Earlier four-direction Case1 feasibility endpoint retained under its original
-- hypotheses for checkpoint/API compatibility.
lemma SourceCase1BumpPerturbationsFeasible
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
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
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)))
    (horder : Assumptions.Case1RadiusOrder εγ εα)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition :
      let C := commonMainLawPresentation μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
        d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
      ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ (C.e 0) (C.e 1)
        Assumptions.Case1SelectedPartition μ₁ μ₂ μW C.p0 C.q0 Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ signs : Fin (m N) → Bool,
      let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
      let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
      let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2
      PQ ∈ fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N) ∧
        densityDistance ((μ₁.prod μ₂).prod μW)
          (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2 ψ ab.1 ab.2).1
          (p Phat) ≤ ENNReal.ofReal (r / 2) ∧
        densityDistance (μ₁.prod μ₂)
          (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2 ψ ab.1 ab.2).2
          (q Qhat) ≤ ENNReal.ofReal (r / 2) := by
  have hLower := Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.fixed_source_riesz_to_lower
    μW model p κ γ α νm νρ m₁ ρ domain h_riesz
  exact Papers.GeneralFunctional.RawCommonVersionsProposal.SourceLawCase1BumpPerturbationsFeasibleAE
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
    (h_riesz := hLower)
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

end Papers.GeneralFunctional.NaturalCase1AuxSource
end

section
open Papers.GeneralFunctional.RawCommonVersionsProposal


open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.NaturalCase1AuxSource
open Papers.GeneralFunctional.Case1FeasibilityComponents
open Papers.GeneralFunctional.Case1GapComponents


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
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ



-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- SourceCase1FunctionalValueGap in AlignmentV2NaturalCase1Aux; retain the existing
-- proof/interface under the explicit old-proof preservation instruction, without
-- asserting current reachability.
/-- [Uniformly over signs, the original Case1 alternative has target gap at least I times the original two scale coefficients divided by four, eventually for every supplied qualifying partition sequence.](goal) Use [the nuisance-radius sequences](hyp:εγ,εα), [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [invariance of the law-indexed nuisance L2 classes](hyp:h_invariant), [actual-law two-step feasibility for every centered unit-bounded measurable modulation](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the vanishing nuisance radii](hyp:hvanish), [the regression radius bounded by the auxiliary radius](hyp:horder), [the positive paired-partition size at each sample index](hyp:m), [positivity of each paired-partition size](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the complete eight-weight balance for each supplied qualifying partition](hyp:hpartition), [the curvature-dependent balancing cap](hyp:hbalance). -/
lemma SourceCase1FunctionalValueGap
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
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
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)))
    (horder : Assumptions.Case1RadiusOrder εγ εα)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition :
      let C := commonMainLawPresentation μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
        d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
      ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ (C.e 0) (C.e 1)
        Assumptions.Case1SelectedPartition μ₁ μ₂ μW C.p0 C.q0 Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ signs : Fin (m N) → Bool,
      let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
      let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
      let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2
      χ PQ.1 PQ.2 - χ Phat Qhat ≥ I * ab.1 * ab.2 / 4 := by
  have hLower := Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.fixed_source_riesz_to_lower
    μW model p κ γ α νm νρ m₁ ρ domain h_riesz
  exact Papers.GeneralFunctional.RawCommonVersionsProposal.SourceLawCase1FunctionalValueGapAE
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
    (h_riesz := hLower)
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

end Papers.GeneralFunctional.NaturalCase1AuxSource
end

section
open Papers.GeneralFunctional.RawCommonVersionsProposal


open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.NaturalCase1AuxSource
open Case1FeasibilityComponents Case1HellingerComponents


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
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)


local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- SourceCase1HellingerBound in AlignmentV2NaturalCase1Aux; retain the existing
-- proof/interface under the explicit old-proof preservation instruction, without
-- asserting current reachability.
/-- [For every positive sample count with the specified testing size, the original uniform-sign mixture has Hellinger square at most delta-xi at the original scales and cap.](goal) Use [the nuisance-radius sequences](hyp:εγ,εα), [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [invariance of the law-indexed nuisance L2 classes](hyp:h_invariant), [actual-law two-step feasibility for every centered unit-bounded measurable modulation](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the feasible nonzero parametric direction](hyp:h_parametric), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the law-level modulation closure](hyp:h_modulation), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the vanishing nuisance radii](hyp:hvanish), [the regression radius bounded by the auxiliary radius](hyp:horder), [the positive paired-partition size at each sample index](hyp:m), [positivity of each paired-partition size](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the complete eight-weight balance for each supplied qualifying partition](hyp:hpartition), [the curvature-dependent balancing cap](hyp:hbalance), [the prescribed testing-size relation](hyp:hsize). -/
lemma SourceCase1HellingerBound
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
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
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)))
    (horder : Assumptions.Case1RadiusOrder εγ εα)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    (hsize : ∀ N, ∀ hN : 0 < N, m N = (Definitions.TestingParameters N hN ξ h_quantile).2.1)
    :
    let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∀ N : ℕ, 0 < N →
      let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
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
  have hLower := Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.fixed_source_riesz_to_lower
    μW model p κ γ α νm νρ m₁ ρ domain h_riesz
  exact Papers.GeneralFunctional.RawCommonVersionsProposal.SourceLawCase1HellingerBound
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
    (h_riesz := hLower)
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
    (hsize := hsize)

end Papers.GeneralFunctional.NaturalCase1AuxSource
end


end NaturalCase1AuxPart4


-- Additive four-direction interfaces and source radius specializations.
section Current13Case1Additive

/-! Four-direction source intakes and application-specific radius adapters. Existing full Main/root-N packages are retained; these radius specializations do not complete a generic global registration. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.Current13Case1Review
open Papers.GeneralFunctional Papers.GeneralFunctional.RawCommonVersionsProposal
variable {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)

/-- [Four finite-norm feasible joint perturbation directions and a positive common time parameter exist at the actual training and target anchor laws](goal). Invariance, two-step feasibility, mixed curvature and the separate parametric direction remain sibling conditions. -/
-- @node: ass:main-directions-exist
def SourceMainFourDirectionsExist : Prop :=
  ∃ (d₀ d₁ e₀ e₁ : RawDirection (Z₁ × Z₂) W) (ct : ℝ),
    Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀ d₁ e₀ e₁ ct

variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))

/-- For [the first source direction pair](hyp:d₀), [its companion](hyp:d₁), [the auxiliary-invariant direction pair](hyp:e₀), [its companion](hyp:e₁), and [their common time cap](hyp:ct), [the same four witnesses satisfy finite feasible directions, law-class invariance, actual-law two-step rectangles and nonzero mixed target curvature](goal). No parametric witness or risk conclusion is a field. -/
structure FourDirectionJointAt (d₀ d₁ e₀ e₁ : RawDirection (Z₁ × Z₂) W) (ct : ℝ) : Prop where
  directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀ d₁ e₀ e₁ ct
  invariant : LawInvariantComponents.LawInvariantDirections μ₁ μ₂ μW Phat Qhat γClass αClass d₀ e₀ ct
  rectangles : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct
  mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- full_main_to_four_exists in AlignmentV2NaturalCase1Aux; retain the existing
-- proof/interface under the explicit old-proof preservation instruction, without
-- asserting current reachability.
/-- For [the modulation and diagonal-curvature flags](hyp:modulated,quadratic), [the existing full Main direction package including its separate parametric witness](hyp:h) implies [existence of the four finite feasible source directions](goal). No reverse implication from that leaf alone is asserted. -/
lemma full_main_to_four_exists (modulated quadratic : Bool)
    (h : SourceMainDirectionsWithLaw μ₁ μ₂ μW model Phat Qhat p q normG normK χ γClass αClass modulated quadratic) :
    SourceMainFourDirectionsExist μ₁ μ₂ μW model Phat Qhat p q normG normK := by
  obtain ⟨d₀,d₁,e₀,e₁,dc,ct,hDirs,_hRest⟩ := h
  exact ⟨d₀,d₁,e₀,e₁,ct,hDirs⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- full_main_iff_shared_four_and_parametric in AlignmentV2NaturalCase1Aux; retain the
-- existing proof/interface under the explicit old-proof preservation instruction,
-- without asserting current reachability.
/-- For [the modulation and diagonal-curvature flags](hyp:modulated,quadratic), [the existing full Main package equals one shared four-direction joint intake together with its separate feasible nonzero-first-derivative direction and the same optional clauses](goal). The equivalence preserves the witnesses and the root-N hypotheses. -/
lemma full_main_iff_shared_four_and_parametric (modulated quadratic : Bool) :
    SourceMainDirectionsWithLaw μ₁ μ₂ μW model Phat Qhat p q normG normK χ γClass αClass modulated quadratic ↔
    ∃ (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W) (ct : ℝ),
      FourDirectionJointAt μ₁ μ₂ μW model Phat Qhat p q normG normK χ γClass αClass d₀ d₁ e₀ e₁ ct ∧
      Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG normK χ dc ∧
      (modulated = true → Assumptions.MainModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc) ∧
      (quadratic = true → Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀) := by
  constructor
  · rintro ⟨d₀,d₁,e₀,e₁,dc,ct,hD,hI,hR,hM,hP,hMod,hPure⟩
    exact ⟨d₀,d₁,e₀,e₁,dc,ct,⟨hD,hI,hR,hM⟩,hP,hMod,hPure⟩
  · rintro ⟨d₀,d₁,e₀,e₁,dc,ct,hFour,hP,hMod,hPure⟩
    exact ⟨d₀,d₁,e₀,e₁,dc,ct,hFour.directions,hFour.invariant,hFour.rectangles,hFour.mixed,hP,hMod,hPure⟩

end Papers.GeneralFunctional.Current13Case1Review

section
open Papers.GeneralFunctional Papers.GeneralFunctional.RawCommonVersionsProposal
namespace Papers.GeneralFunctional.Current13Case1Review
open Papers.GeneralFunctional.Case1FeasibilityComponents
open Papers.GeneralFunctional.Case1GapComponents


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





set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- Use [the represented anchor laws and their admissible raw slices](hyp:h_anchor), [the training direction-size axioms](hyp:h_normG), [the target direction-size axioms](hyp:h_normK), [the integrable training-density bounded-modulation inequality](hyp:h_normModG), [the integrable target-density bounded-modulation inequality](hyp:h_normModK), [the represented anchor densities and their common positive lower and upper bounds](hyp:h_density), [the positive density/path radii and regularity constants](hyp:h_neighborhood), [the first and mixed second nuisance differentiability with linear derivative maps](hyp:h_nuisanceC2), [the uniform first and second nuisance derivative bounds](hyp:h_nuisanceBounds), [the quadratic nuisance Taylor remainder bounds](hyp:h_remainder), [the nuisance first-derivative variation bound](hyp:h_change), [the target first and mixed second path differentiability](hyp:h_targetC2), [the bilinear target Hessian and its variation bound](hyp:h_hessian), [the order-ten nondegeneracy of the slicing reference](hyp:h_nontrivial), [convexity and integrability of the raw slice class](hyp:h_convex), [the global-to-fibre nuisance-class dependence](hyp:h_slice), [the fixed-kernel score derivative, dense moment-domain and population-L2 Riesz identities](hyp:h_riesz), [absolute integrability of the source moments, Riesz products and cross-law score differences](hyp:h_integrable), [the target identity as an integrable slice integral](hyp:h_representation), [the local integrable envelopes justifying first and mixed differentiation of that slice integral](hyp:h_dominated), [the finite feasible source directions at the anchor](hyp:h_directions), [the almost-everywhere raw nuisance invariances for the supplied common presentation](hyp:h_invariant), [admissible centered modulated raw rectangles for the supplied anchor presentation](hyp:h_rectangle), [nonzero mixed target curvatures](hyp:h_mixed), [the fixed global/fibre L2-version agreement and measurable statistical-selector compatibility](hyp:h_owner), [the quantile level strictly between one half and one](hyp:h_quantile), [positivity of the parametric floor coefficient](hyp:h_floorConstant), [positivity of the supplied Case1 cap](hyp:ha₀), [the cap below one and the quarter density, lower-density and path radii](hyp:hcap), [the indexed families of nonnegative nuisance radii](hyp:εγ,εα), [both nuisance-radius sequences tending to zero](hyp:hvanish), [the regression radius at most the auxiliary radius at every sample index](hyp:horder), [positivity of the number of paired cells](hyp:hm), [the measurable disjoint covering paired-partition conditions](hyp:hB), [the selected Case1 paired-cell density, direction and slice-derivative balances](hyp:hpartition), [the cap bounded by the oriented mixed curvature divided by 16 times one plus the target third-order bound](hyp:hbalance). [Uniformly over every sign vector, all sufficiently large sample counts give target separation at least I a b/4 for the oriented Case1 alternatives with the supplied cap](goal). -/
lemma GenericCase1GapFourOnly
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
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)))
    (horder : Assumptions.Case1RadiusOrder εγ εα)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW p0 q0 Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ signs : Fin (m N) → Bool,
      let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
      let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
      let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2
      χ PQ.1 PQ.2 - χ Phat Qhat ≥ I * ab.1 * ab.2 / 4 := by
  classical
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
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
  have hd₀ := h_directions.2 d₀ (by simp)
  have hd₁ := h_directions.2 d₁ (by simp)
  have hdd := oriented_finite_and_norm μ₁ μ₂ μW normG normK h_normG h_normK Phat Qhat χ d₀ d₁ hd₀.1 hd₁.1
  have hn₀ := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.1 hdd.1 hdd.2.2.1
  have hn₁ := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.2 hdd.2.1 hdd.2.2.2
  have hc₀ : RawCentered μ₁ μ₂ μW d₀ := ⟨hd₀.2.density.1,hd₀.2.density.2.1⟩
  have hc₁ : RawCentered μ₁ μ₂ μW d₁ := ⟨hd₁.2.density.1,hd₁.2.density.2.1⟩
  have hcd₀ : RawCentered μ₁ μ₂ μW dd.1 := raw_centered_scale μ₁ μ₂ μW d₀ _ hc₀
  have hcd₁ : RawCentered μ₁ μ₂ μW dd.2 := raw_centered_scale μ₁ μ₂ μW _ _ (raw_centered_scale μ₁ μ₂ μW d₁ _ hc₁)
  have hConstRect := oriented_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK χ d₀ d₁ (fun _ => 1) ct
    (h_rectangle (fun _ => 1) measurable_const (fun _ => by norm_num)).1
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
  let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
  let a := ab.1
  let b := ab.2
  have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable (hm N) (B N) (hB N) signs
  have hbψ (z : Z₁) : |ψ z| ≤ 1 := by
    have hh := PairedBumpComponents.bump_square_one (hm N) (B N) (hB N) signs z
    change ψ z^2=1 at hh
    nlinarith [sq_abs (ψ z),abs_nonneg (ψ z)]
  have hu₀ := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK dd.1 hdd.1 hdd.2.2.1 ψ hmψ hbψ
  have hu₁ := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK dd.2 hdd.2.1 hdd.2.2.2 ψ hmψ hbψ
  have hRect := (case1_selected_rectangle μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK χ d₀ d₁ ct Lχ₃ a₀
    hLχ₃ ha₀ hbalance (fun ψ hm hb => (h_rectangle ψ hm hb).1) Φ (hm N) (B N) (hB N) (hpartition N) signs).2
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
  let G := ((μ₁.prod μ₂).prod μW).withDensityᵥ u₀.1
  let H := (μ₁.prod μ₂).withDensityᵥ u₀.2
  have hct₀ : 0 ≤ ct := by linarith
  have hAdAxis (t : ℝ) (ht : |t| ≤ a₀) : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
      (signedPathLaw Phat G t) (signedPathLaw Qhat H t)
      (Definitions.affineDensity p0 u₀.1 t) (Definitions.affineDensity q0 u₀.2 t) := by
    have htct : |t| ≤ ct := ht.trans (by linarith)
    have hh := rectangle_actual_admissible μ₁ μ₂ μW M model Phat Qhat p0 q0 u₀ u₁ ct ct t 0 hRect htct (by simpa using hct₀)
    have hp : Definitions.twoParameterDensity p0 u₀.1 u₁.1 t 0=Definitions.affineDensity p0 u₀.1 t := by funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    have hq : Definitions.twoParameterDensity q0 u₀.2 u₁.2 t 0=Definitions.affineDensity q0 u₀.2 t := by funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    rw [hp,hq] at hh
    simpa only [signedTwoParameterLaw,signedPathLaw_time_zero] using hh
  have hPathQ (t : ℝ) (ht : |t| ≤ a₀) : ∃ S : ProbabilityMeasure (Z₁ × Z₂),
      (S : Measure _).toSignedMeasure=(Qhat : Measure _).toSignedMeasure+t • H := by
    obtain ⟨R,S,_hR,hS,_hAd⟩ := hRect t 0 (ht.trans (by linarith)) (by simpa using hct₀)
    exact ⟨S,by simpa only [zero_smul,add_zero] using hS⟩
  have hγAnchor : γ Phat ∈ domain := (h_riesz (Phat,Qhat) h_anchor.1).2.1
  have hExtAxis (t : ℝ) (ht : |t| ≤ a₀) : (γ (signedPathLaw Phat G t) ∈ domain) ∧
      ∃ L : StrongDual ℝ (PopulationL2 (signedPathLaw Phat G t)), ∀ h ∈ domain,
        ∃ hh : MemLp h 2 (trainingMarginal (signedPathLaw Phat G t) : Measure _),
          L (hh.toLp h)=∫ z, m₁ z h ∂(signedPathLaw Qhat H t : Measure _) := by
    obtain ⟨_hDomain,hγt,_hLinear,_hMeas,_hPos,_hScore,_hAlpha,_hMem,L,_hRiesz,hExt⟩ :=
      h_riesz (signedPathLaw Phat G t,signedPathLaw Qhat H t) (hAdAxis t ht).1
    exact ⟨hγt,L,hExt⟩
  have hAnchorVersion : Definitions.selectedGamma valueγ p0 =ᵐ[μ₁.prod μ₂] γ Phat :=
    (Papers.GeneralFunctional.Case1FeasibilityComponents.actual_nuisance_versions
      μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
      Phat Qhat p0 q0 h_anchor).2.2.2.2.1
  have hInvAxis (t : ℝ) (ht : |t| ≤ a₀) : γ (signedPathLaw Phat G t) =ᵐ[(trainingMarginal (signedPathLaw Phat G t) : Measure _)] γ Phat := by
    apply Papers.GeneralFunctional.FixedKernelLowerRebased.AECase1GapComponents.actual_invariant_gamma_ae_of_raw_ae μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
      (signedPathLaw Phat G t) (signedPathLaw Qhat H t)
      (Definitions.affineDensity p0 u₀.1 t) (Definitions.affineDensity q0 u₀.2 t) (γ Phat) (hAdAxis t ht)
    exact (AEInvariantComponents.normalized_gamma_invariant_ae μ₁ μ₂ μW normG normK
      p0 q0 valueγ d₀ ψ
      (AEInvariantComponents.paired_bump_range_finite (hm N) (B N) (hB N) signs)
      t ct hbψ (ht.trans (by linarith)) (fun v hv => (h_invariant v hv).1)).trans hAnchorVersion
  have hMinus : Integrable (fun z => m₁ z (γ Phat)) (signedPathLaw Qhat H (-a₀) : Measure _) :=
    ((h_integrable (signedPathLaw Phat G (-a₀),signedPathLaw Qhat H (-a₀)) (hAdAxis (-a₀) (by rw [abs_neg,abs_of_pos ha₀])).1).1 _ hγAnchor).1
  have hPlus : Integrable (fun z => m₁ z (γ Phat)) (signedPathLaw Qhat H a₀ : Measure _) :=
    ((h_integrable (signedPathLaw Phat G a₀,signedPathLaw Qhat H a₀) (hAdAxis a₀ (by rw [abs_of_pos ha₀])).1).1 _ hγAnchor).1
  have hDerivAxis : HasDerivAt (fun t => χ (signedPathLaw Phat G t) (signedPathLaw Qhat H t)) 0 0 := by
    have hh := (h_targetC2 Phat Qhat p0 q0 hDom.1).1 u₀ hDom.2.1
    simpa only [hFirst₀] using hh
  have hAxis := target_constant_of_invariant_gamma Phat Qhat G H m₁ γ domain a₀ ha₀ hγAnchor hPathQ hExtAxis hInvAxis hMinus hPlus hDerivAxis
  have hSc := scale_bounds (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀ hL₁ hL₂ hLχ₂ hI ha₀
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
  have hSmall := case1_separation_scale_bounds (εγ N) (εα N) L₁ L₂ Lχ₂ Lχ₃ I a₀ hL₁ hL₂ hLχ₂ hLχ₃.le hI ha₀ hbalance
  have hSep := separation_of_rectangle F (fun s t => deriv (F s) t) J a b I Lχ₂ Lχ₃ a₀ ha hb hI.le
    (fun s hs t ht => (hPartial s t hs ht).1.differentiableAt.hasDerivAt)
    (fun t ht s hs => (hPartial s t hs ht).2) hCurv hFaxis hErrLower hSmall.2.2.1 hSmall.2.2.2
  rw [hF00] at hSep
  exact hSep


end Papers.GeneralFunctional.Current13Case1Review
end

section
open Papers.GeneralFunctional Papers.GeneralFunctional.RawCommonVersionsProposal
namespace Papers.GeneralFunctional.Current13Case1Review
open Papers.GeneralFunctional.Case1FeasibilityComponents
open Papers.GeneralFunctional.Case1GapComponents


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

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ





set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- [Uniformly over signs, the original Case1 alternative has target gap at least I times the original two scale coefficients divided by four, eventually for every supplied qualifying partition sequence.](goal) Use [the nuisance-radius sequences](hyp:εγ,εα), [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [invariance of the law-indexed nuisance L2 classes](hyp:h_invariant), [actual-law two-step feasibility for every centered unit-bounded measurable modulation](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the vanishing nuisance radii](hyp:hvanish), [the regression radius bounded by the auxiliary radius](hyp:horder), [the positive paired-partition size at each sample index](hyp:m), [positivity of each paired-partition size](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the complete eight-weight balance for each supplied qualifying partition](hyp:hpartition), [the curvature-dependent balancing cap](hyp:hbalance). -/
lemma SourceLawCase1GapFourOnly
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
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)))
    (horder : Assumptions.Case1RadiusOrder εγ εα)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition :
      let C := commonMainLawPresentation μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
        d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
      ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ (C.e 0) (C.e 1)
        Assumptions.Case1SelectedPartition μ₁ μ₂ μW C.p0 C.q0 Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ signs : Fin (m N) → Bool,
      let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
      let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
      let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2
      χ PQ.1 PQ.2 - χ Phat Qhat ≥ I * ab.1 * ab.2 / 4 := by
  classical
  let C := commonMainLawPresentation μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
  let c := ct/4
  let aSmall := min a₀ (ct/16)
  let ddOld := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
  let ddNew := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ (C.e 0) (C.e 1)
  let Iold := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ ddOld.1 ddOld.2
  let Inew := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ ddNew.1 ddNew.2
  have hct : 0 < ct := h_directions.1
  have hc : 0 < c := by dsimp [c]; positivity
  have hcc : c ≤ ct := by dsimp [c]; linarith
  have haSmall : 0 < aSmall := lt_min ha₀ (div_pos hct (by norm_num))
  have haSmallOld : aSmall ≤ a₀ := min_le_left _ _
  have hcaps : a₀ ≤ 1 ∧ a₀ ≤ r/4 ∧ a₀ ≤ b₀/4 ∧ a₀ ≤ ct/4 := by
    simpa only [le_min_iff] using hcap
  have haSmallCt : aSmall ≤ c/4 := by
    dsimp [aSmall,c]
    nlinarith [min_le_right a₀ (ct/16)]
  have hcapSmall : aSmall ≤ min 1 (min (r/4) (min (b₀/4) (c/4))) :=
    le_min (haSmallOld.trans hcaps.1)
      (le_min (haSmallOld.trans hcaps.2.1)
        (le_min (haSmallOld.trans hcaps.2.2.1) haSmallCt))
  have hAE₀ : (C.e 0).1 =ᵐ[((μ₁.prod μ₂).prod μW)] d₀.1 ∧
      (C.e 0).2 =ᵐ[μ₁.prod μ₂] d₀.2 := by simpa [mainFourDirections] using C.e_ae 0
  have hAE₁ : (C.e 1).1 =ᵐ[((μ₁.prod μ₂).prod μW)] d₁.1 ∧
      (C.e 1).2 =ᵐ[μ₁.prod μ₂] d₁.2 := by simpa [mainFourDirections] using C.e_ae 1
  have hOriented := orientedCase1Directions_congr_ae μ₁ μ₂ μW normG normK Phat Qhat χ
    d₀ d₁ (C.e 0) (C.e 1) hAE₀.1 hAE₀.2 hAE₁.1 hAE₁.2
  have hIeq : Inew = Iold :=
    targetSecondRaw_congr_ae μ₁ μ₂ μW Phat Qhat χ ddOld.1 ddOld.2 ddNew.1 ddNew.2
      hOriented.1 hOriented.2.1 hOriented.2.2.1 hOriented.2.2.2
  have hbalanceNew : aSmall ≤ Inew/(16*(Lχ₃+1)) := by
    rw [hIeq]
    exact haSmallOld.trans hbalance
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
  have hGap := GenericCase1GapFourOnly
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (d₀ := C.e 0) (d₁ := C.e 1) (e₀ := C.e 2) (e₁ := C.e 3)
    (r := r) (ct := c) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (b₀ := b₀) (b₁ := b₁) (cmin := cmin) (ξ := ξ) (p0 := C.p0) (q0 := C.q0)
    C.anchor_admissible h_normG h_normK h_normModG h_normModK hDensityNew hNeighborhoodNew
    hC2New hBoundsNew hTaylorNew hChangeNew hTargetNew hHessianNew h_nontrivial h_convex
    h_slice h_riesz h_integrable h_representation hDominatedNew hDirectionsNew hInvariantNew
    hRectangleNew hMixedNew h_owner h_quantile h_floorConstant
    aSmall haSmall hcapSmall εγ εα hvanish horder m hm B hB hpartition hbalanceNew
  obtain ⟨NGap,hGap⟩ := hGap
  have hCapEqual := case1Scales_eventually_cap_eq εγ εα L₁ L₂ Lχ₂ Iold aSmall a₀
    haSmall ha₀ hvanish.2
  obtain ⟨NCap,hCapEqual⟩ := Filter.eventually_atTop.mp hCapEqual
  refine ⟨max NGap NCap,?_⟩
  intro N hN signs
  have hGN := hGap N ((le_max_left _ _).trans hN) signs
  have hAB := hCapEqual N ((le_max_right _ _).trans hN)
  dsimp only at hGN ⊢
  dsimp only [Inew,Iold,ddNew,ddOld] at hIeq hAB
  rw [hIeq,hAB] at hGN
  let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
  let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ Iold a₀
  have hLaws := rawAlternativeLaws_congr_ae μ₁ μ₂ μW Phat Qhat ddOld.1 ddOld.2 ddNew.1 ddNew.2
    hOriented.1 hOriented.2.1 hOriented.2.2.1 hOriented.2.2.2 ψ ab.1 ab.2
  change χ (rawAlternativeLaws μ₁ μ₂ μW Phat Qhat ddNew.1 ddNew.2 ψ ab.1 ab.2).1
      (rawAlternativeLaws μ₁ μ₂ μW Phat Qhat ddNew.1 ddNew.2 ψ ab.1 ab.2).2 -
      χ Phat Qhat ≥ Iold*ab.1*ab.2/4 at hGN
  rw [hLaws] at hGN
  exact hGN


end Papers.GeneralFunctional.Current13Case1Review
end

section
open Papers.GeneralFunctional Papers.GeneralFunctional.RawCommonVersionsProposal
namespace Papers.GeneralFunctional.Current13Case1Review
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
  (d₀ d₁ e₀ e₁ : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)


local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ




set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- [For every positive sample count with the specified testing size, the original uniform-sign mixture has Hellinger square at most delta-xi at the original scales and cap.](goal) Use [the nuisance-radius sequences](hyp:εγ,εα), [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [invariance of the law-indexed nuisance L2 classes](hyp:h_invariant), [actual-law two-step feasibility for every centered unit-bounded measurable modulation](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the vanishing nuisance radii](hyp:hvanish), [the regression radius bounded by the auxiliary radius](hyp:horder), [the positive paired-partition size at each sample index](hyp:m), [positivity of each paired-partition size](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the complete eight-weight balance for each supplied qualifying partition](hyp:hpartition), [the curvature-dependent balancing cap](hyp:hbalance), [the prescribed testing-size relation](hyp:hsize). -/
lemma SourceLawCase1HellingerFourOnly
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
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)))
    (horder : Assumptions.Case1RadiusOrder εγ εα)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      Assumptions.Case1DensityPartition μ₁ μ₂ μW (p Phat) (q Qhat) dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    (hsize : ∀ N, ∀ hN : 0 < N, m N = (Definitions.TestingParameters N hN ξ h_quantile).2.1)
    :
    let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∀ N : ℕ, 0 < N →
      let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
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
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hLχ₂ : 0 < Lχ₂ := h_neighborhood.2.2.2.2.1
  have hLχ₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  have hcaps : a₀ ≤ 1 ∧ a₀ ≤ r/4 ∧ a₀ ≤ b₀/4 ∧ a₀ ≤ ct/4 := by simpa only [le_min_iff] using hcap
  have hfd₀ := (h_directions.2 d₀ (by simp)).1
  have hfd₁ := (h_directions.2 d₁ (by simp)).1
  have hdd := oriented_finite_and_norm μ₁ μ₂ μW normG normK h_normG h_normK Phat Qhat χ d₀ d₁ hfd₀ hfd₁
  have hdn₀ := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.1 hdd.1 hdd.2.2.1
  have hdn₁ := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.2 hdd.2.1 hdd.2.2.2
  have hI : 0 < I := by
    have hden : 0 < 16*(Lχ₃+1) := by positivity
    have hh := (lt_div_iff₀ hden).mp (lt_of_lt_of_le ha₀ hbalance)
    simpa only [zero_mul] using hh
  dsimp only
  intro N hN
  let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
  let a := ab.1
  let b := ab.2
  let d : (Z₁ × Z₂) × W → ℝ := fun x => a*dd.1.1 x+b*dd.2.1 x
  let e : Z₁ × Z₂ → ℝ := fun x => a*dd.1.2 x+b*dd.2.2 x
  let alternatives := fun signs => rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2
    (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b
  have hSc := scale_bounds (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀ hL₁ hL₂ hLχ₂ hI ha₀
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
  have hpart : Assumptions.Case1DensityPartition μ₁ μ₂ μW (p Phat) (q Qhat) dd.1 dd.2 (B N) := hpartition N
  have hpB := (hpart.1 (p Phat) (by simp)).2
  have hqB := (hpart.2 (q Qhat) (by simp)).2
  have hdB (i : Fin (m N)) : (∫ x in {x | x.1.1 ∈ B N (i,true)}, d x ∂(μ₁.prod μ₂).prod μW) =
      ∫ x in {x | x.1.1 ∈ B N (i,false)}, d x ∂(μ₁.prod μ₂).prod μW := by
    apply balanced_linear_combination _ _ _ dd.1.1 dd.2.1 hdd.1.2.1 hdd.2.1.2.1
    · exact ((hpart.1 dd.1.1 (by simp)).2 (i,true)).trans ((hpart.1 dd.1.1 (by simp)).2 (i,false)).symm
    · exact ((hpart.1 dd.2.1 (by simp)).2 (i,true)).trans ((hpart.1 dd.2.1 (by simp)).2 (i,false)).symm
  have heB (i : Fin (m N)) : (∫ x in {x | x.1 ∈ B N (i,true)}, e x ∂μ₁.prod μ₂) =
      ∫ x in {x | x.1 ∈ B N (i,false)}, e x ∂μ₁.prod μ₂ := by
    apply balanced_linear_combination _ _ _ dd.1.2 dd.2.2 hdd.1.2.2.2.1 hdd.2.1.2.2.2.1
    · exact ((hpart.2 dd.1.2 (by simp)).2 (i,true)).trans ((hpart.2 dd.1.2 (by simp)).2 (i,false)).symm
    · exact ((hpart.2 dd.2.2 (by simp)).2 (i,true)).trans ((hpart.2 dd.2.2 (by simp)).2 (i,false)).symm
  have hReps (signs : Fin (m N) → Bool) :
      RepresentsDensity ((μ₁.prod μ₂).prod μW) (alternatives signs).1
        (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2
          (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).1 ∧
      RepresentsDensity (μ₁.prod μ₂) (alternatives signs).2
        (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2
          (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).2 := by
    let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
    have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable (hm N) (B N) (hB N) signs
    have hbψ (x : Z₁) : |ψ x| ≤ 1 := by
      have h := PairedBumpComponents.bump_square_one (hm N) (B N) (hB N) signs x
      change ψ x^2=1 at h
      nlinarith [sq_abs (ψ x),abs_nonneg (ψ x)]
    have hCenter : RawCentered μ₁ μ₂ μW (modulateRaw ψ dd.1) ∧
        RawCentered μ₁ μ₂ μW (modulateRaw ψ dd.2) := by
      constructor
      · exact partition_direction_centered μ₁ μ₂ μW dd.1 (hm N) (B N) (hB N) signs
          hdd.1.2.1 hdd.1.2.2.2.1
          (hpart.1 dd.1.1 (by simp)).2 (hpart.2 dd.1.2 (by simp)).2
      · exact partition_direction_centered μ₁ μ₂ μW dd.2 (hm N) (B N) (hB N) signs
          hdd.2.1.2.1 hdd.2.1.2.2.2.1
          (hpart.1 dd.2.1 (by simp)).2 (hpart.2 dd.2.2 (by simp)).2
    have hRect := natural_case1_oriented_law_rectangle μ₁ μ₂ μW model Phat Qhat normG normK χ
      d₀ d₁ ψ ct (h_rectangle ψ hmψ hbψ).1 hCenter hI
    have hs : |a| ≤ ct := by rw [abs_of_nonneg ha]; linarith [hcaps.2.2.2]
    have ht : |b| ≤ ct := by rw [abs_of_nonneg hb]; linarith [hcaps.2.2.2]
    obtain ⟨R,S,hR,hS,hMem⟩ := hRect a b hs ht
    have hLawP := signedTwoParameterLaw_realizes Phat
      (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ dd.1).1)
      (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ dd.2).1) ct
      (fun u v hu hv => by obtain ⟨R,S,hR,_hS,_hMem⟩ := hRect u v hu hv; exact ⟨R,hR⟩) a b hs ht
    have hLawQ := signedTwoParameterLaw_realizes Qhat
      ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ dd.1).2)
      ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ dd.2).2) ct
      (fun u v hu hv => by obtain ⟨R,S,_hR,hS,_hMem⟩ := hRect u v hu hv; exact ⟨S,hS⟩) a b hs ht
    have hEqP : (alternatives signs).1 = R := probability_eq_of_signed _ _ (hLawP.trans hR.symm)
    have hEqQ : (alternatives signs).2 = S := probability_eq_of_signed _ _ (hLawQ.trans hS.symm)
    have hSelected := feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling
      (alternatives signs).1 (alternatives signs).2 (by simpa only [hEqP,hEqQ] using hMem)
    have hu₀ := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK
      dd.1 hdd.1 hdd.2.2.1 ψ hmψ hbψ
    have hu₁ := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK
      dd.2 hdd.2.1 hdd.2.2.2 ψ hmψ hbψ
    exact ⟨natural_case1_two_parameter_density_represents _ Phat (alternatives signs).1
      (p Phat) (p (alternatives signs).1) _ _ h_density.1 hSelected.2.1
      hu₀.1.1 hu₁.1.1 hu₀.1.2.1 hu₁.1.2.1 a b hLawP,
      natural_case1_two_parameter_density_represents _ Qhat (alternatives signs).2
      (q Qhat) (q (alternatives signs).2) _ _ h_density.2.1 hSelected.2.2.1
      hu₀.1.2.2.1 hu₁.1.2.2.1 hu₀.1.2.2.2.1 hu₁.1.2.2.2.1 a b hLawQ⟩
  have hPRep (signs : Fin (m N) → Bool) : RepresentsDensity ((μ₁.prod μ₂).prod μW) (alternatives signs).1
      (fun x => (p Phat) x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1.1*d x) := by
    have heq : (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2
      (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).1 =
      (fun x => (p Phat) x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1.1*d x) := by
      funext x
      simp only [Definitions.Case1Alternatives,Definitions.twoParameterDensity,modulateRaw,d]
      ring
    exact heq ▸ (hReps signs).1
  have hQRep (signs : Fin (m N) → Bool) : RepresentsDensity (μ₁.prod μ₂) (alternatives signs).2
      (fun x => (q Qhat) x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1*e x) := by
    have heq : (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2
      (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).2 =
      (fun x => (q Qhat) x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1*e x) := by
      funext x
      simp only [Definitions.Case1Alternatives,Definitions.twoParameterDensity,modulateRaw,e]
      ring
    exact heq ▸ (hReps signs).2
  have hsz := testing_size_bounds N hN ξ h_quantile
  rw [← hsize N hN] at hsz
  have hbound := Case1HellingerComponents.heterogeneous_paired_bound ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    Phat Qhat (fun signs => (alternatives signs).1) (fun signs => (alternatives signs).2)
    (p Phat) d (q Qhat) e (fun x => x.1.1) Prod.fst (B N) (hB N) N (hm N) hsz.2.1 hsz.1
    h_density.1 h_density.2.1 (measurable_fst.comp measurable_fst) measurable_fst hd he hpB hqB hdB heB hPRep hQRep
    b₀ h_density.2.2.1 (h_density.2.2.2.2.1.mono fun _ hx => hx.1) (h_density.2.2.2.2.2.mono fun _ hx => hx.1) hdN heN
  have hδ : 0 ≤ (2*ξ-1)^2/4 := by positivity
  have hfinal := hbound.trans (ENNReal.ofReal_le_ofReal hsz.2.2.2)
  apply (ENNReal.ofReal_le_ofReal_iff hδ).mp
  exact hfinal







end Papers.GeneralFunctional.Current13Case1Review
end

section
open Papers.GeneralFunctional Papers.GeneralFunctional.RawCommonVersionsProposal
namespace Papers.GeneralFunctional.Current13Case1Review
open Papers.GeneralFunctional.Case1FeasibilityComponents
open Papers.GeneralFunctional.Case1GapComponents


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






set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- [Uniformly over signs, the original Case1 alternative has target gap at least I times the original two scale coefficients divided by four, eventually for every supplied qualifying partition sequence.](goal) Use [the nuisance-radius sequences](hyp:εγ,εα), [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [invariance of the law-indexed nuisance L2 classes](hyp:h_invariant), [actual-law two-step feasibility for every centered unit-bounded measurable modulation](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the vanishing nuisance radii](hyp:hvanish), [the regression radius bounded by the auxiliary radius](hyp:horder), [the positive paired-partition size at each sample index](hyp:m), [positivity of each paired-partition size](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the complete eight-weight balance for each supplied qualifying partition](hyp:hpartition), [the curvature-dependent balancing cap](hyp:hbalance). 

The common four-direction presentation is fixed before the partitions and used
inside its certified ct/4 proof box. The analytic proof takes
 aSmall = min a0 (ct/16). The lemma case1Scales_eventually_cap_eq restores the
original public scales eventually, and direction/law congruence returns the
original alternatives with the same Iab/4 bound. All partition weights are
computed on this single chosen family. No transfer between arbitrary raw Phi
representatives or full four-direction raw ct box is asserted.
-/
-- Saved legacy API; its statement and proof remain available for interface comparison.
-- keep: Earlier four-direction, supplied-partition Case1 target-gap endpoint retained
-- as a public compatibility API.
lemma SourceCase1GapFourOnly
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : LawInvariantComponents.LawInvariantDirections μ₁ μ₂ μW Phat Qhat γClass αClass d₀ e₀ ct)
    (h_rectangle : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)))
    (horder : Assumptions.Case1RadiusOrder εγ εα)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition :
      let C := commonMainLawPresentation μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
        d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
      ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ (C.e 0) (C.e 1)
        Assumptions.Case1SelectedPartition μ₁ μ₂ μW C.p0 C.q0 Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ signs : Fin (m N) → Bool,
      let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
      let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
      let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2
      χ PQ.1 PQ.2 - χ Phat Qhat ≥ I * ab.1 * ab.2 / 4 := by
  have hLower := Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.fixed_source_riesz_to_lower
    μW model p κ γ α νm νρ m₁ ρ domain h_riesz
  exact Papers.GeneralFunctional.Current13Case1Review.SourceLawCase1GapFourOnly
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
    (h_riesz := hLower)
    (h_integrable := h_integrable)
    (h_representation := h_representation)
    (h_dominated := h_dominated)
    (h_directions := h_directions)
    (h_invariant := h_invariant)
    (h_rectangle := h_rectangle)
    (h_mixed := h_mixed)
    (h_owner := h_owner)
    (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant)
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


end Papers.GeneralFunctional.Current13Case1Review
end

section
open Papers.GeneralFunctional Papers.GeneralFunctional.RawCommonVersionsProposal
namespace Papers.GeneralFunctional.Current13Case1Review
open Case1FeasibilityComponents Case1HellingerComponents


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




set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- [For every positive sample count with the specified testing size, the original uniform-sign mixture has Hellinger square at most delta-xi at the original scales and cap.](goal) Use [the nuisance-radius sequences](hyp:εγ,εα), [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the training norm modulation bound](hyp:h_normModG), [the target norm modulation bound](hyp:h_normModK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the slicing-space nondegeneracy](hyp:h_nontrivial), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the common centered feasible source directions](hyp:h_directions), [invariance of the law-indexed nuisance L2 classes](hyp:h_invariant), [actual-law two-step feasibility for every centered unit-bounded measurable modulation](hyp:h_rectangle), [the nonzero mixed target curvatures](hyp:h_mixed), [the fixed-version and class-compatibility owner](hyp:h_owner), [the source quantile interval](hyp:h_quantile), [the positive floor constant](hyp:h_floorConstant), [the common first-step cap](hyp:a₀), [the positive amplitude cap](hyp:ha₀), [the neighborhood, density and path caps](hyp:hcap), [the vanishing nuisance radii](hyp:hvanish), [the regression radius bounded by the auxiliary radius](hyp:horder), [the positive paired-partition size at each sample index](hyp:m), [positivity of each paired-partition size](hyp:hm), [the paired partition cells](hyp:B), [the paired-partition certificate](hyp:hB), [the complete eight-weight balance for each supplied qualifying partition](hyp:hpartition), [the curvature-dependent balancing cap](hyp:hbalance), [the prescribed testing-size relation](hyp:hsize). -/
-- Saved legacy API; its statement and proof remain available for interface comparison.
-- keep: Earlier four-direction Case1 mixture-Hellinger endpoint retained with its
-- full positive-sample interface.
lemma SourceCase1HellingerFourOnly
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : LawInvariantComponents.LawInvariantDirections μ₁ μ₂ μW Phat Qhat γClass αClass d₀ e₀ ct)
    (h_rectangle : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)))
    (horder : Assumptions.Case1RadiusOrder εγ εα)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      Assumptions.Case1DensityPartition μ₁ μ₂ μW (p Phat) (q Qhat) dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    (hsize : ∀ N, ∀ hN : 0 < N, m N = (Definitions.TestingParameters N hN ξ h_quantile).2.1)
    :
    let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∀ N : ℕ, 0 < N →
      let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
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
  have hLower := Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.fixed_source_riesz_to_lower
    μW model p κ γ α νm νρ m₁ ρ domain h_riesz
  exact Papers.GeneralFunctional.Current13Case1Review.SourceLawCase1HellingerFourOnly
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
    (h_riesz := hLower)
    (h_integrable := h_integrable)
    (h_representation := h_representation)
    (h_dominated := h_dominated)
    (h_directions := h_directions)
    (h_invariant := h_invariant)
    (h_rectangle := h_rectangle)
    (h_mixed := h_mixed)
    (h_owner := h_owner)
    (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant)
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
    (hsize := hsize)


end Papers.GeneralFunctional.Current13Case1Review
end

namespace Papers.GeneralFunctional.Current13Case1Review
open Papers.GeneralFunctional
/-- For [the source covariate-density lower parameter](hyp:lX), [the source overlap margin](hyp:c), and [the chosen density-neighborhood radius](hyp:r), [the radius is exactly half the actual ATE joint-density lower bound lX times c squared](goal). -/
def AteSourceRadius (lX c r : ℝ) : Prop := r = (lX*c^2)/2
/-- For [the DS joint-density lower parameter](hyp:jointLower) and [the chosen neighborhood radius](hyp:r), [the radius is positive and no greater than half that joint lower bound](goal). -/
def DsSourceRadius (jointLower r : ℝ) : Prop := 0 < r ∧ r ≤ jointLower/2
-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- ds_radius_iff_marginal_quarter in AlignmentV2NaturalCase1Aux; retain the existing
-- proof/interface under the explicit old-proof preservation instruction, without
-- asserting current reachability.
/-- For [the DS joint-density lower parameter](hyp:jointLower) and [the chosen neighborhood radius](hyp:r), [the joint-half radius restriction equals the marginal-quarter restriction when the marginal lower bound is twice the joint lower bound](goal). -/
lemma ds_radius_iff_marginal_quarter (jointLower r : ℝ) :
    DsSourceRadius jointLower r ↔ 0 < r ∧ r ≤ (2*jointLower)/4 := by
  unfold DsSourceRadius
  have h : (2*jointLower)/4 = jointLower/2 := by ring
  rw [h]
-- keep: Currently unused saved-checkpoint/API compatibility endpoint ds_half_radius
-- in AlignmentV2NaturalCase1Aux; retain the existing proof/interface under the
-- explicit old-proof preservation instruction, without asserting current
-- reachability.
/-- For [the DS joint-density lower parameter](hyp:jointLower), [its strict positivity](hyp:hl) gives [the source-admissible exact-half neighborhood radius](goal). -/
lemma ds_half_radius (jointLower : ℝ) (hl : 0 < jointLower) :
    DsSourceRadius jointLower (jointLower/2) :=
  ⟨half_pos hl,le_rfl⟩
end Papers.GeneralFunctional.Current13Case1Review

namespace Papers.GeneralFunctional.Current13Case1Review
open Papers.GeneralFunctional
/-- For [the covariate reference](hyp:μX), [the actual raw ATE anchor density](hyp:phat), [the overlap margin](hyp:c), [the covariate-density lower parameter](hyp:lX), [the upper parameter](hyp:uX), and [the neighborhood radius](hyp:r), [the original binary local law class and binary slices have their common positive density box at the exact source joint-half radius](goal). This is an ATE specialization, not a universal cap on arbitrary lower-bound witnesses. -/
def AteLocalModelAtSourceRadius {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (phat : (X × Bool) × Bool → ℝ) (c lX uX r : ℝ) : Prop :=
  AteSourceRadius lX c r ∧
  CurrentAlignmentPredicateBindingsV2.SourceExamplesLocalModelV2
    μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) phat
    (binaryLocalLaws μX phat r (lX*c^2) uX) (binarySliceClass (lX*c^2) uX)
    (lX*c^2) r ((lX*c^2)/2) (2*uX)

/-- Given [the source overlap-margin range](hyp:hc), [the actual anchor propensity and outcome-regression overlap bounds](hyp:ho), and [the source anchor covariate-marginal density bounds](hyp:hm), [the existing ATE local certificate supplies the exact source-radius model-and-slice intake](goal). No risk conclusion is assumed. -/
lemma ate_source_radius_intake {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (phat : (X × Bool) × Bool → ℝ) (c lX uX : ℝ)
    (hc : Assumptions.AteConstant c)
    (ho : Assumptions.AteAnchorOverlap (binaryPropensity phat) (binaryArmMean phat) c)
    (hm : Assumptions.AteAnchorMarginalBounds (binaryCovariateMass phat) lX uX) :
    AteLocalModelAtSourceRadius μX phat c lX uX ((lX*c^2)/2) := by
  have h := SourceLocalModelDraft.ate_pinned_certificate μX phat c lX uX hc ho hm
  refine ⟨rfl,?_⟩
  exact ⟨h.1,h.2.1,h.2.2.2.1,h.2.2.2.2⟩

/-- For [the covariate reference](hyp:μX), [the actual flat DS anchor density](hyp:phat), [the joint-density lower parameter](hyp:l), [the upper parameter](hyp:u), and [the neighborhood radius](hyp:r), [the full lifted local DS law class and its binary slices satisfy the original common box with a positive joint-half radius](goal). This radius is marginal-quarter only after identifying the marginal lower bound as twice l. -/
def DsLocalModelAtSourceRadius {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (phat : X × Bool → ℝ) (l u r : ℝ) : Prop :=
  DsSourceRadius l r ∧
  CurrentAlignmentPredicateBindingsV2.SourceExamplesLocalModelV2
    μX absentReference (Measure.count : Measure Bool)
    (fun o : (X × PUnit.{1}) × Bool => phat (o.1.1,o.2))
    (liftAbsentLaw '' applicationLawClass (μX.prod (Measure.count : Measure Bool))
      (fun _ => True) phat r (l/2) (2*u))
    {h : PUnit.{1} × Bool → ℝ | ∀ o, l/2 ≤ h o ∧ h o ≤ 2*u}
    l r (l/2) (2*u)
end Papers.GeneralFunctional.Current13Case1Review


end Current13Case1Additive

/-! UNCOMPILED coherent source-application locality dispatch. No old generic
support, model, selector, theorem, risk, rate or sample regime is replaced.
The primary is parameterized by an actual application constructor, not an
arbitrary admissibility/radius predicate. Its proofs never assume a rate. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.SourceApplicationLocality8
open CurrentAlignmentPredicateBindingsV2 Current13Case1Review

variable {X : Type*} [MeasurableSpace X]

/-- For [the slicing reference](hyp:μ₁), [the second-coordinate reference](hyp:μ₂), [the outcome reference](hyp:μW), [the raw anchor density](hyp:anchor), [the fixed candidate law class](hyp:laws), [the fixed raw slice class](hyp:slices), [the actual anchor lower bound](hyp:anchorLower), [the chosen locality radius](hyp:radius), [the common lower density bound](hyp:lower), [the common upper density bound](hyp:upper), [retain the original positive-anchor locality condition and identical law-and-slice density box as an internal support predicate](goal). -/
abbrev Geometry {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (anchor : (Z₁ × Z₂) × W → ℝ)
    (laws : Set (ProbabilityMeasure ((Z₁ × Z₂) × W))) (slices : Set (Z₂ × W → ℝ))
    (anchorLower radius lower upper : ℝ) : Prop :=
  SourceExamplesLocalModelV2 μ₁ μ₂ μW anchor laws slices anchorLower radius lower upper

/-- For [the slicing reference](hyp:μ₁), [the second-coordinate reference](hyp:μ₂), [the outcome reference](hyp:μW), [the raw anchor density](hyp:anchor), [the raw-density regularity predicate of the already specified class](hyp:regular), [the fixed candidate law class](hyp:laws), [the fixed raw slice class](hyp:slices), [the anchor lower bound](hyp:a), [the locality radius](hyp:r), [the common law-and-slice lower bound](hyp:lo), [the common law-and-slice upper bound](hyp:hi), [strict positivity of the anchor lower bound](hyp:ha), [the actual reference-almost-everywhere anchor lower bound](hyp:hAnchor), [strict positivity of the locality radius](hyp:hr), [strict positivity of the common density lower bound](hyp:hlo), [the ordered common density box](hyp:hbox), [containment in the actual represented regular density class with the same radius and box](hyp:hSub), [the same almost-everywhere density box for every member of the given raw slice class](hyp:hSlices), [every member of the specified candidate subclass has a represented density within the same radius and positive box, with the same box on its slices](goal). -/
lemma geometry_of_application_subset {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (anchor : (Z₁ × Z₂) × W → ℝ) (regular : (((Z₁ × Z₂) × W) → ℝ) → Prop)
    (laws : Set (ProbabilityMeasure ((Z₁ × Z₂) × W))) (slices : Set (Z₂ × W → ℝ))
    (a r lo hi : ℝ) (ha : 0 < a)
    (hAnchor : ∀ᵐ o ∂(μ₁.prod μ₂).prod μW, a ≤ anchor o)
    (hr : 0 < r) (hlo : 0 < lo) (hbox : lo ≤ hi)
    (hSub : laws ⊆ applicationLawClass ((μ₁.prod μ₂).prod μW) regular anchor r lo hi)
    (hSlices : ∀ f ∈ slices, ∀ᵐ o ∂μ₂.prod μW, lo ≤ f o ∧ f o ≤ hi) :
    Geometry μ₁ μ₂ μW anchor laws slices a r lo hi := by
  refine ⟨ha,hAnchor,⟨hr,hlo,hbox,?_⟩,hSlices⟩
  intro P hP
  obtain ⟨p,hp,_hreg,hDist,hB⟩ := hSub hP
  exact ⟨p,hp,hDist,hB⟩

/-- For [the observation reference](hyp:μ), [the represented probability law](hyp:P), [the first raw density](hyp:p), [the source joint-density lower parameter](hyp:l), [the source density upper parameter](hyp:u), [the actual probability law represented by p under the reference](hyp:hp), [the same lower and upper bounds on p almost everywhere](hyp:hb), [the actual probability-density lower bound is no greater than its upper bound](goal). -/
lemma anchor_box_order {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (P : ProbabilityMeasure E) (p : E → ℝ) (l u : ℝ)
    (hp : RepresentsDensity μ P p) (hb : ∀ᵐ o ∂μ, l ≤ p o ∧ p o ≤ u) : l ≤ u := by
  have hn : μ ≠ 0 := by
    intro hzero
    have hmass := congrArg (fun ν : Measure E => ν Set.univ) hp.2.2
    simp [hzero] at hmass
  let : NeZero μ := ⟨hn⟩
  obtain ⟨o,ho⟩ := hb.exists
  exact ho.1.trans ho.2

/-- For [the covariate reference](hyp:μX), [the outcome reference](hyp:μW), [the first raw density](hyp:p), [the second raw density](hyp:q), [measurability of the first raw density](hyp:hp), [measurability of the second raw density](hyp:hq), [adding the original unused singleton coordinate preserves the exact extended density-supremum distance, including infinite values](goal). -/
lemma lifted_density_distance {W : Type*} [MeasurableSpace W]
    (μX : Measure X) (μW : Measure W) [SFinite μX] [SFinite μW]
    (p q : X × W → ℝ) (hp : Measurable p) (hq : Measurable q) :
    densityDistance ((μX.prod (Measure.count : Measure PUnit.{1})).prod μW)
      (fun o => p (o.1.1,o.2)) (fun o => q (o.1.1,o.2)) =
      densityDistance (μX.prod μW) p q := by
  let e : X × W → (X × PUnit.{1}) × W := fun o => ((o.1,PUnit.unit),o.2)
  have he : Measurable e := (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  have hg : Measurable (fun o : (X × PUnit.{1}) × W => p (o.1.1,o.2)-q (o.1.1,o.2)) :=
    (hp.sub hq).comp (measurable_fst.fst.prodMk measurable_snd)
  have h := eLpNorm_map_measure (μ := μX.prod μW) (p := (⊤ : ℝ≥0∞))
    hg.aestronglyMeasurable he.aemeasurable
  dsimp only [e] at h
  rw [AttPresentationComponents.joint_reference] at h
  simpa only [densityDistance,Function.comp_def,e] using h

/-- For [the covariate reference](hyp:μX), [the flat-reference almost-everywhere property](hyp:pred), [the predicate true almost everywhere under the original flat product reference](hyp:h), [the flat almost-everywhere property holds on the exact lifted product reference without changing its finite outcome coordinate](goal). -/
lemma finite_joint_ae_lift {W : Type*} [Fintype W] [MeasurableSpace W]
    [MeasurableSingletonClass W] (μX : Measure X) [IsFiniteMeasure μX]
    (pred : X × W → Prop) (h : ∀ᵐ o ∂μX.prod (Measure.count : Measure W), pred o) :
    ∀ᵐ o : (X × PUnit.{1}) × W
      ∂(μX.prod (Measure.count : Measure PUnit.{1})).prod (Measure.count : Measure W), pred (o.1.1,o.2) := by
  have hX := (Measure.ae_ae_of_ae_prod h).mono fun _ hx => Measure.ae_count_iff.mp hx
  have hCov := (Measure.quasiMeasurePreserving_fst
    (μ := μX) (ν := (Measure.count : Measure PUnit.{1}))).ae hX
  exact ((Measure.quasiMeasurePreserving_fst
    (μ := μX.prod (Measure.count : Measure PUnit.{1}))
    (ν := (Measure.count : Measure W))).ae hCov).mono fun o ho => ho o.2

/-- For [the covariate reference](hyp:μX), [the raw anchor density](hyp:anchor), [the raw-density regularity predicate of the already specified class](hyp:regular), [the anchor lower bound](hyp:a), [the locality radius](hyp:r), [the common law-and-slice lower bound](hyp:lo), [the common law-and-slice upper bound](hyp:hi), [strict positivity of the anchor lower bound](hyp:ha), [the actual reference-almost-everywhere anchor lower bound](hyp:hAnchor), [measurability of the raw anchor density](hyp:hMeas), [strict positivity of the locality radius](hyp:hr), [strict positivity of the common density lower bound](hyp:hlo), [the ordered common density box](hyp:hbox), [the full lifted application law class retains represented densities, the exact locality radius and the same positive law-and-slice density box](goal). -/
lemma geometry_of_lifted_application {W : Type*} [Fintype W] [MeasurableSpace W]
    [MeasurableSingletonClass W] (μX : Measure X) [IsProbabilityMeasure μX]
    (anchor : X × W → ℝ) (regular : (X × W → ℝ) → Prop)
    (a r lo hi : ℝ) (ha : 0 < a)
    (hAnchor : ∀ᵐ o ∂μX.prod (Measure.count : Measure W), a ≤ anchor o)
    (hMeas : Measurable anchor) (hr : 0 < r) (hlo : 0 < lo) (hbox : lo ≤ hi) :
    Geometry μX (Measure.count : Measure PUnit.{1}) (Measure.count : Measure W)
      (fun o => anchor (o.1.1,o.2))
      (liftAbsentLaw '' applicationLawClass (μX.prod (Measure.count : Measure W)) regular anchor r lo hi)
      {f : PUnit.{1} × W → ℝ | ∀ o, lo ≤ f o ∧ f o ≤ hi} a r lo hi := by
  refine ⟨ha,finite_joint_ae_lift μX _ hAnchor,⟨hr,hlo,hbox,?_⟩,?_⟩
  · rintro _ ⟨P,⟨p,hp,_hreg,hDist,hB⟩,rfl⟩
    refine ⟨(fun o => p (o.1.1,o.2)),?_,?_,?_⟩
    · exact AttPresentationComponents.joint_density_lift μX (Measure.count : Measure W) P p hp
    · rw [lifted_density_distance μX (Measure.count : Measure W) p anchor hp.1 hMeas]
      exact hDist
    · exact finite_joint_ae_lift μX _ hB
  · intro f hf
    exact Filter.Eventually.of_forall hf

/-- For [the source joint-density lower parameter](hyp:l), [the source density upper parameter](hyp:u), [the WAD dose-derivative budget](hyp:Cd), [every original WAD C1 slice has the prescribed density box almost everywhere under interval times binary counting reference](goal). -/
lemma wad_slice_box (l u Cd : ℝ) :
    ∀ f ∈ wadSliceClass l u Cd,
      ∀ᵐ o ∂intervalReference.prod (Measure.count : Measure Bool), l/2 ≤ f o ∧ f o ≤ 2*u := by
  have hI : ∀ᵐ d ∂intervalReference, d ∈ Icc (0 : ℝ) 1 := by
    unfold intervalReference
    exact MeasureTheory.ae_restrict_mem measurableSet_Icc
  have hp : ∀ᵐ o ∂intervalReference.prod (Measure.count : Measure Bool), o.1 ∈ Icc (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst (μ := intervalReference) (ν := (Measure.count : Measure Bool))).ae hI
  intro f hf
  exact hp.mono fun o ho => ⟨(hf.2 o.1 ho o.2).1,(hf.2 o.1 ho o.2).2.1⟩

/-- For [the source joint-density lower parameter](hyp:l), [the source density upper parameter](hyp:u), [the EQD dose-derivative budget](hyp:CX), [the EQD first outcome-derivative budget](hyp:CY), [the EQD second outcome-derivative budget](hyp:CYY), [every literal joint EQD source slice has its original almost-everywhere density box](goal). -/
lemma eqd_slice_box (l u CX CY CYY : ℝ) :
    ∀ f ∈ EqdJointFamilyBridge.sourceJointSliceClass l u CX CY CYY,
      ∀ᵐ o ∂intervalReference.prod intervalReference, l/2 ≤ f o ∧ f o ≤ 2*u := by
  intro f hf
  exact hf.1.2.2.1

/-- For [the measurable covariate carrier](hyp:X), [the eight constructors represent the actual ATE, ATT, APE, WAD, DS, LOD, EQD and PLM source classes, with no arbitrary radius-policy or rate-result field](goal). -/
inductive SourceApplication (X : Type*) [MeasurableSpace X] where
  | ate (μX : Measure X) (anchor : (X × Bool) × Bool → ℝ) (c lX uX : ℝ)
  | att (μX : Measure X) (anchor : X × (Bool × Bool) → ℝ) (c l u r : ℝ)
  | ape (μX : Measure X) (anchor : (X × ℝ) × Bool → ℝ) (l u : ℝ)
  | wad (μX : Measure X) (Phat : ProbabilityMeasure ((X × ℝ) × Bool))
      (anchor : (X × ℝ) × Bool → ℝ) (l u Cd : ℝ)
  | ds (μX : Measure X) (anchor : X × Bool → ℝ) (l u r : ℝ)
  | lod (μX : Measure X) (anchor : (X × Bool) × Bool → ℝ) (l u : ℝ)
  | eqd (μX : Measure X) (Phat : ProbabilityMeasure ((X × ℝ) × ℝ))
      (anchor : (X × ℝ) × ℝ → ℝ) (l u CX CY CYY q : ℝ) (w : X × ℝ → ℝ)
  | plm (K : ℕ) (PX : ProbabilityMeasure (AteCube K))
      (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool))
      (anchor : (AteCube K × Bool) × Bool → ℝ) (l u : ℝ)

/-- For [the fixed candidate law class](hyp:laws), [the original training-law to target-law coupling](hyp:target), [the law class is exactly the training-law projection of the original singleton model with the given target coupling](goal). -/
def liftedTrainingLaws {W : Type*} [MeasurableSpace W]
    (laws : Set (ProbabilityMeasure (X × W)))
    (target : ProbabilityMeasure (X × W) → ProbabilityMeasure X) :
    Set (ProbabilityMeasure ((X × PUnit.{1}) × W)) :=
  {P | ∃ Q : ProbabilityMeasure (X × PUnit.{1}), (P,Q) ∈ absentModel laws target}

/-- For [the fixed candidate law class](hyp:laws), [the original training-law to target-law coupling](hyp:target), [the training-law projection equals the full singleton-lifted source law class, so neither laws nor coupling are replaced](goal). -/
lemma lifted_training_laws_eq_image {W : Type*} [MeasurableSpace W]
    (laws : Set (ProbabilityMeasure (X × W)))
    (target : ProbabilityMeasure (X × W) → ProbabilityMeasure X) :
    liftedTrainingLaws laws target = liftAbsentLaw '' laws := by
  ext P
  constructor
  · rintro ⟨Q,R,hR,hP,_hQ⟩
    exact ⟨R,hR,hP.symm⟩
  · rintro ⟨R,hR,rfl⟩
    exact ⟨liftAbsentTarget (target R),R,hR,rfl,rfl⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint attSourceModel
-- in AlignmentV2NaturalCase1Aux; retain the existing proof/interface under the
-- explicit old-proof preservation instruction, without asserting current
-- reachability.
/-- For [the covariate reference](hyp:μX), [the raw anchor density](hyp:anchor), [the overlap margin](hyp:c), [the source joint-density lower parameter](hyp:l), [the source density upper parameter](hyp:u), [the locality radius](hyp:r), [form exactly the original coupled flat ATT local model with the treated-covariate target](goal). -/
def attSourceModel (μX : Measure X) (anchor : X × (Bool × Bool) → ℝ) (c l u r : ℝ) :=
  coupledApplicationClass
    (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) anchor r (l*c^2/2) (2*u)) attTargetLaw

-- keep: Currently unused saved-checkpoint/API compatibility endpoint dsSourceModel in
-- AlignmentV2NaturalCase1Aux; retain the existing proof/interface under the explicit
-- old-proof preservation instruction, without asserting current reachability.
/-- For [the covariate reference](hyp:μX), [the raw anchor density](hyp:anchor), [the source joint-density lower parameter](hyp:l), [the source density upper parameter](hyp:u), [the locality radius](hyp:r), [form exactly the original full flat no-shift DS local model](goal). -/
def dsSourceModel (μX : Measure X) (anchor : X × Bool → ℝ) (l u r : ℝ) :=
  noShiftLocalModel (applicationLawClass (μX.prod (Measure.count : Measure Bool))
    (fun _ => True) anchor r (l/2) (2*u))

/-- For [the covariate reference](hyp:μX), [the actual anchor law](hyp:Phat), [the raw anchor density](hyp:anchor), [the source joint-density lower parameter](hyp:l), [the source density upper parameter](hyp:u), [the WAD dose-derivative budget](hyp:Cd), [the locality radius](hyp:r), [retain exactly the compatible C1 proof subclass of the full local weak WAD law class under the original presentation selector](goal). -/
noncomputable def wadProofLawClass (μX : Measure X) (Phat : ProbabilityMeasure ((X × ℝ) × Bool))
    (anchor : (X × ℝ) × Bool → ℝ) (l u Cd r : ℝ) :=
  let laws := applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) anchor r (l/2) (2*u)
  let pFramework := WadPresentationProposal.presentation μX l u Cd Phat anchor
  {P ∈ laws | ∀ᵐ x ∂μX,
    (fun dy => pFramework P ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd}

-- keep: Currently unused saved-checkpoint/API compatibility endpoint wadSourceModel
-- in AlignmentV2NaturalCase1Aux; retain the existing proof/interface under the
-- explicit old-proof preservation instruction, without asserting current
-- reachability.
/-- For [the covariate reference](hyp:μX), [the actual anchor law](hyp:Phat), [the raw anchor density](hyp:anchor), [the source joint-density lower parameter](hyp:l), [the source density upper parameter](hyp:u), [the WAD dose-derivative budget](hyp:Cd), [the locality radius](hyp:r), [form the original no-shift WAD proof model from that compatible C1 subclass](goal). -/
noncomputable def wadSourceModel (μX : Measure X) (Phat : ProbabilityMeasure ((X × ℝ) × Bool))
    (anchor : (X × ℝ) × Bool → ℝ) (l u Cd r : ℝ) :=
  noShiftLocalModel (wadProofLawClass μX Phat anchor l u Cd r)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint eqdSourceModel
-- in AlignmentV2NaturalCase1Aux; retain the existing proof/interface under the
-- explicit old-proof preservation instruction, without asserting current
-- reachability.
/-- For [the covariate reference](hyp:μX), [the raw anchor density](hyp:anchor), [the source joint-density lower parameter](hyp:l), [the source density upper parameter](hyp:u), [the EQD dose-derivative budget](hyp:CX), [the EQD first outcome-derivative budget](hyp:CY), [the EQD second outcome-derivative budget](hyp:CYY), [the locality radius](hyp:r), [form the original no-shift model of literal joint source EQD slices](goal). -/
def eqdSourceModel (μX : Measure X) (anchor : (X × ℝ) × ℝ → ℝ)
    (l u CX CY CYY r : ℝ) :=
  noShiftLocalModel (applicationLawClass ((μX.prod intervalReference).prod intervalReference)
    (EqdJointFamilyBridge.sourceJointDensityDomain μX l u CX CY CYY) anchor r (l/2) (2*u))

/-- For [the covariate reference](hyp:μX), [the actual anchor law](hyp:Phat), [the raw anchor density](hyp:anchor), [the second raw density](hyp:q), [the covariate-dose moment weight](hyp:w), [the source joint-density lower parameter](hyp:l), [the source density upper parameter](hyp:u), [the EQD dose-derivative budget](hyp:CX), [the EQD first outcome-derivative budget](hyp:CY), [the EQD second outcome-derivative budget](hyp:CYY), [the locality radius](hyp:r), [the regression error radius](hyp:εγ), [the auxiliary error radius](hyp:εα), [retain exactly the full weak EQD uncertainty class with its original anchor, quantile, weight and two candidate-law error constraints](goal). -/
def eqdSourceCandidates (μX : Measure X) (Phat : ProbabilityMeasure ((X × ℝ) × ℝ))
    (anchor : (X × ℝ) × ℝ → ℝ) (q : ℝ) (w : X × ℝ → ℝ)
    (l u CX CY CYY r : ℝ) (εγ εα : ℝ≥0) :=
  eqdUncertaintyClass μX Phat anchor q w r l u CX CY CYY εγ εα

/-- For [the source covariate dimension](hyp:K), [the fixed PLM covariate law](hyp:PX), [the actual anchor law](hyp:Phat), [the raw anchor density](hyp:anchor), [the source joint-density lower parameter](hyp:l), [the source density upper parameter](hyp:u), [the locality radius](hyp:r), [the treatment-mean error radius](hyp:εg), [the outcome-mean error radius](hyp:εq), [retain exactly the nonlinear PLM restricted neighborhood intersected with the original boxed local law class, without a parametric radius floor](goal). -/
def plmSourceCandidates (K : ℕ) (PX : ProbabilityMeasure (AteCube K))
    (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (anchor : (AteCube K × Bool) × Bool → ℝ) (l u r : ℝ) (εg εq : ℝ≥0) :=
  plmNeighborhoodClass PX Phat εg εq ∩
    applicationLawClass (binaryReference (PX : Measure (AteCube K)))
      (fun _ => True) anchor r (l/2) (2*u)

/-- For [the typed source application with its actual reference, anchor and class parameters](hyp:s), [the application-specific locality requirement checks the actual classes for all eight source cases, computes their source-chosen radii, preserves arbitrary-positive ATT support and the DS range, and retains PLM and EQD candidate exceptions](goal). -/
noncomputable def SourceExamplesLocalModel (s : SourceApplication X) : Prop :=
  match s with
  | .ate μX anchor c lX uX =>
      Geometry μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) anchor
        (binaryLocalLaws μX anchor ((lX*c^2)/2) (lX*c^2) uX) (binarySliceClass (lX*c^2) uX)
        (lX*c^2) ((lX*c^2)/2) ((lX*c^2)/2) (2*uX)
  | .att μX anchor c l u r =>
      Geometry μX (Measure.count : Measure PUnit.{1}) (Measure.count : Measure (Bool × Bool))
        (fun o => anchor (o.1.1,o.2))
        (liftedTrainingLaws (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
          (fun _ => True) anchor r (l*c^2/2) (2*u)) attTargetLaw)
        {f : PUnit.{1} × (Bool × Bool) → ℝ | ∀ o, l*c^2/2 ≤ f o ∧ f o ≤ 2*u}
        (l*c^2) r (l*c^2/2) (2*u)
  | .ape μX anchor l u =>
      let r := l/2
      Geometry μX intervalReference (Measure.count : Measure Bool) anchor
        (applicationLawClass (continuousReference μX) (fun _ => True) anchor r (l/2) (2*u))
        (continuousSliceClass l u) l r (l/2) (2*u)
  | .wad μX Phat anchor l u Cd =>
      let r := l/2
      Geometry μX intervalReference (Measure.count : Measure Bool) anchor
        (applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) anchor r (l/2) (2*u))
        (wadSliceClass l u Cd) l r (l/2) (2*u) ∧
      Geometry μX intervalReference (Measure.count : Measure Bool) anchor
        (wadProofLawClass μX Phat anchor l u Cd r) (wadSliceClass l u Cd) l r (l/2) (2*u)
  | .ds μX anchor l u r =>
      DsSourceRadius l r ∧
      Geometry μX (Measure.count : Measure PUnit.{1}) (Measure.count : Measure Bool)
        (fun o => anchor (o.1.1,o.2))
        (liftedTrainingLaws (applicationLawClass (μX.prod (Measure.count : Measure Bool))
          (fun _ => True) anchor r (l/2) (2*u)) trainingMarginal)
        {f : PUnit.{1} × Bool → ℝ | ∀ o, l/2 ≤ f o ∧ f o ≤ 2*u} l r (l/2) (2*u)
  | .lod μX anchor l u =>
      let r := l/2
      Geometry μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) anchor
        (binaryLocalLaws μX anchor r l u) (binarySliceClass l u) l r (l/2) (2*u)
  | .eqd μX Phat anchor l u CX CY CYY q w =>
      let r := l/4
      Geometry μX intervalReference intervalReference anchor
        (applicationLawClass ((μX.prod intervalReference).prod intervalReference)
          (EqdWeakDomain μX l u CX CY CYY) anchor r (l/2) (2*u))
        (EqdJointFamilyBridge.sourceJointSliceClass l u CX CY CYY) l r (l/2) (2*u) ∧
      Geometry μX intervalReference intervalReference anchor
        (applicationLawClass ((μX.prod intervalReference).prod intervalReference)
          (EqdJointFamilyBridge.sourceJointDensityDomain μX l u CX CY CYY) anchor r (l/2) (2*u))
        (EqdJointFamilyBridge.sourceJointSliceClass l u CX CY CYY) l r (l/2) (2*u) ∧
      ∀ εγ εα : ℝ≥0, Geometry μX intervalReference intervalReference anchor
        (eqdSourceCandidates μX Phat anchor q w l u CX CY CYY r εγ εα)
        (EqdJointFamilyBridge.sourceJointSliceClass l u CX CY CYY) l r (l/2) (2*u)
  | .plm K PX Phat anchor l u =>
      let r := min 1 (l/2)
      ∀ εg εq : ℝ≥0,
        Geometry (PX : Measure (AteCube K)) (Measure.count : Measure Bool) (Measure.count : Measure Bool)
          anchor (plmSourceCandidates K PX Phat anchor l u r εg εq)
          (binarySliceClass l u) l r (l/2) (2*u)

/-- For [the typed source application with its actual reference, anchor and class parameters](hyp:s), [return the source radius computed by the application constructor, with no universal cap on arbitrary lower-bound witnesses](goal). -/
noncomputable def sourceRadius (s : SourceApplication X) : ℝ :=
  match s with
  | .ate _ _ c lX _ => (lX*c^2)/2
  | .att _ _ _ _ _ r => r
  | .ape _ _ l _ => l/2
  | .wad _ _ _ l _ _ => l/2
  | .ds _ _ _ _ r => r
  | .lod _ _ l _ => l/2
  | .eqd _ _ _ l _ _ _ _ _ _ => l/4
  | .plm _ _ _ _ l _ => min 1 (l/2)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- source_radius_positive in AlignmentV2NaturalCase1Aux; retain the existing
-- proof/interface under the explicit old-proof preservation instruction, without
-- asserting current reachability.
/-- For [the typed source application with its actual reference, anchor and class parameters](hyp:s), [all the actual application-specific locality and chosen-radius requirements](hyp:h), [every actual application branch has a strictly positive source locality radius](goal). -/
lemma source_radius_positive (s : SourceApplication X) (h : SourceExamplesLocalModel s) :
    0 < sourceRadius s := by
  cases s with
  | ate μX anchor c lX uX => exact h.2.2.1.1
  | att μX anchor c l u r => exact h.2.2.1.1
  | ape μX anchor l u => exact h.2.2.1.1
  | wad μX Phat anchor l u Cd => exact h.1.2.2.1.1
  | ds μX anchor l u r => exact h.1.1
  | lod μX anchor l u => exact h.2.2.1.1
  | eqd μX Phat anchor l u CX CY CYY q w => exact h.1.2.2.1.1
  | plm K PX Phat anchor l u => exact (h 0 0).2.2.1.1

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- ds_dispatch_iff_named_intake in AlignmentV2NaturalCase1Aux; retain the existing
-- proof/interface under the explicit old-proof preservation instruction, without
-- asserting current reachability.
/-- For [the covariate reference](hyp:μX), [the raw anchor density](hyp:anchor), [the source joint-density lower parameter](hyp:l), [the source density upper parameter](hyp:u), [the locality radius](hyp:r), [the complete DS dispatcher branch equals its already checked named source intake, including the actual lifted model projection and density box](goal). -/
lemma ds_dispatch_iff_named_intake (μX : Measure X) (anchor : X × Bool → ℝ) (l u r : ℝ) :
    SourceExamplesLocalModel (.ds μX anchor l u r) ↔
      DsLocalModelAtSourceRadius μX anchor l u r := by
  dsimp only [SourceExamplesLocalModel,DsLocalModelAtSourceRadius,Geometry]
  rw [lifted_training_laws_eq_image]
  rfl

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- ate_source_intake in AlignmentV2NaturalCase1Aux; retain the existing
-- proof/interface under the explicit old-proof preservation instruction, without
-- asserting current reachability.
/-- For [the covariate reference](hyp:μX), [the raw anchor density](hyp:anchor), [the overlap margin](hyp:c), [the covariate-density lower parameter](hyp:lX), [the covariate-density upper parameter](hyp:uX), [the overlap margin strictly between zero and one half](hyp:hc), [the source propensity and both arm means bounded between the margin and one minus that margin](hyp:ho), [the positive anchor covariate-marginal density bounds](hyp:hm), [the ATE branch is supplied at exactly half the actual joint anchor lower bound by the already proved source certificate](goal). -/
lemma ate_source_intake (μX : Measure X) [IsProbabilityMeasure μX]
    (anchor : (X × Bool) × Bool → ℝ) (c lX uX : ℝ)
    (hc : Assumptions.AteConstant c)
    (ho : Assumptions.AteAnchorOverlap (binaryPropensity anchor) (binaryArmMean anchor) c)
    (hm : Assumptions.AteAnchorMarginalBounds (binaryCovariateMass anchor) lX uX) :
    SourceExamplesLocalModel (.ate μX anchor c lX uX) :=
  (ate_source_radius_intake μX anchor c lX uX hc ho hm).2

/-- For [the covariate reference](hyp:μX), [the actual anchor law](hyp:Phat), [the raw anchor density](hyp:anchor), [the source joint-density lower parameter](hyp:l), [the source density upper parameter](hyp:u), [the locality radius](hyp:r), [representation of the anchor law by the actual raw density](hyp:hp), [the positive source anchor-density bounds and its reference-almost-everywhere density box](hyp:hb), [strict positivity of the locality radius](hyp:hr), [the radius no greater than half the actual joint-density lower bound](hyp:hcap), [the source DS bounds give the complete lifted-law locality certificate at every positive radius up to half the joint lower bound, equivalently a quarter of the marginal lower bound](goal). -/
lemma ds_source_intake (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure (X × Bool)) (anchor : X × Bool → ℝ) (l u r : ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) Phat anchor)
    (hb : 0 < l ∧ l ≤ u ∧ ∀ᵐ o ∂μX.prod (Measure.count : Measure Bool), l ≤ anchor o ∧ anchor o ≤ u)
    (hr : 0 < r) (hcap : r ≤ l/2) :
    SourceExamplesLocalModel (.ds μX anchor l u r) := by
  refine ⟨⟨hr,hcap⟩,?_⟩
  rw [lifted_training_laws_eq_image]
  exact geometry_of_lifted_application μX anchor (fun _ => True) l r (l/2) (2*u)
    hb.1 (hb.2.2.mono fun _ h => h.1) hp.1 hr (half_pos hb.1)
    (by linarith [hb.1,hb.2.1])

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- att_source_intake in AlignmentV2NaturalCase1Aux; retain the existing
-- proof/interface under the explicit old-proof preservation instruction, without
-- asserting current reachability.
/-- For [the covariate reference](hyp:μX), [the actual anchor law](hyp:Phat), [the raw anchor density](hyp:anchor), [the chosen treated-covariate density version](hyp:qWitness), [the overlap margin](hyp:c), [the source joint-density lower parameter](hyp:l), [the source density upper parameter](hyp:u), [the locality radius](hyp:r), [representation of the anchor law by the actual raw density](hyp:hp), [the overlap margin strictly between zero and one half](hyp:hc), [the source propensity and both arm means bounded between the margin and one minus that margin](hyp:ho), [the positive source anchor-density bounds and its reference-almost-everywhere density box](hyp:hb), [strict positivity of the locality radius](hyp:hr), [the actual ATT source bounds supply locality for every positive radius without another application imposing an upper cap](goal). -/
lemma att_source_intake (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure (X × (Bool × Bool))) (anchor : X × (Bool × Bool) → ℝ)
    (qWitness : X → ℝ) (c l u r : ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat anchor)
    (hc : Assumptions.AttConstant c)
    (ho : Assumptions.AttAnchorOverlap (fun o => anchor (o.1.1,(o.1.2,o.2))) c)
    (hb : Assumptions.AttAnchorMarginalBounds (fun o => anchor (o.1.1,(o.1.2,o.2))) qWitness l u)
    (hr : 0 < r) :
    SourceExamplesLocalModel (.att μX anchor c l u r) := by
  have hCell := AttLiftedFeasibilityComponents.original_anchor_cell_bounds anchor qWitness c l u hc ho hb
  have hl : 0 < l*c^2 := mul_pos hb.1 (sq_pos_of_pos hc.1)
  obtain ⟨x,hx⟩ := (ae_of_all μX (fun x => hCell (x,(false,false)))).exists
  change Geometry μX (Measure.count : Measure PUnit.{1}) (Measure.count : Measure (Bool × Bool)) _ _ _ _ _ _ _
  rw [lifted_training_laws_eq_image]
  exact geometry_of_lifted_application μX anchor (fun _ => True) (l*c^2) r (l*c^2/2) (2*u)
    hl (ae_of_all _ fun o => (hCell o).1) hp.1 hr (half_pos hl)
    (by linarith [hx.1,hx.2,hb.2.1])

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- ape_source_intake in AlignmentV2NaturalCase1Aux; retain the existing
-- proof/interface under the explicit old-proof preservation instruction, without
-- asserting current reachability.
/-- For [the covariate reference](hyp:μX), [the raw anchor density](hyp:anchor), [the source joint-density lower parameter](hyp:l), [the source density upper parameter](hyp:u), [the positive source anchor-density bounds and its reference-almost-everywhere density box](hyp:hb), [the selected APE lower-bound witness is paired with its exact half-radius and original class and slice box](goal). -/
lemma ape_source_intake (μX : Measure X)
    (anchor : (X × ℝ) × Bool → ℝ) (l u : ℝ)
    (hb : Assumptions.ApeAnchorBounded μX anchor l u) :
    SourceExamplesLocalModel (.ape μX anchor l u) := by
  have h := SourceLocalModelDraft.ape_pinned_certificate μX anchor l u hb
  exact ⟨h.1,h.2.1,h.2.2.2.1,h.2.2.2.2⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- wad_source_intake in AlignmentV2NaturalCase1Aux; retain the existing
-- proof/interface under the explicit old-proof preservation instruction, without
-- asserting current reachability.
/-- For [the covariate reference](hyp:μX), [the actual anchor law](hyp:Phat), [the raw anchor density](hyp:anchor), [the source joint-density lower parameter](hyp:l), [the source density upper parameter](hyp:u), [the WAD dose-derivative budget](hyp:Cd), [representation of the anchor law by the actual raw density](hyp:hp), [the positive source anchor-density bounds and its reference-almost-everywhere density box](hyp:hb), [both the full weak local WAD candidates and the compatible C1 proof model have the same source half-radius and density box](goal). -/
lemma wad_source_intake (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (anchor : (X × ℝ) × Bool → ℝ)
    (l u Cd : ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat anchor)
    (hb : Assumptions.WadAnchorDensityBounds μX anchor l u) :
    SourceExamplesLocalModel (.wad μX Phat anchor l u Cd) := by
  have hlu := anchor_box_order (continuousReference μX) Phat anchor l u hp hb.2.2
  refine ⟨?_,?_⟩
  · exact geometry_of_application_subset μX intervalReference (Measure.count : Measure Bool)
      anchor (WadWeakDomain μX Cd) _ (wadSliceClass l u Cd) l (l/2) (l/2) (2*u)
      hb.1 (hb.2.2.mono fun _ h => h.1) (half_pos hb.1) (half_pos hb.1)
      (by linarith [hb.1,hlu]) (fun _ h => h) (wad_slice_box l u Cd)
  · exact geometry_of_application_subset μX intervalReference (Measure.count : Measure Bool)
      anchor (WadWeakDomain μX Cd) _ (wadSliceClass l u Cd) l (l/2) (l/2) (2*u)
      hb.1 (hb.2.2.mono fun _ h => h.1) (half_pos hb.1) (half_pos hb.1)
      (by linarith [hb.1,hlu]) (fun _ h => h.1) (wad_slice_box l u Cd)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- lod_source_intake in AlignmentV2NaturalCase1Aux; retain the existing
-- proof/interface under the explicit old-proof preservation instruction, without
-- asserting current reachability.
/-- For [the covariate reference](hyp:μX), [the raw anchor density](hyp:anchor), [the source joint-density lower parameter](hyp:l), [the source density upper parameter](hyp:u), [the positive source anchor-density bounds and its reference-almost-everywhere density box](hyp:hb), [the full original binary LOD class has its source half-radius and unchanged positive slice box](goal). -/
lemma lod_source_intake (μX : Measure X) [IsProbabilityMeasure μX]
    (anchor : (X × Bool) × Bool → ℝ)
    (l u : ℝ)
    (hb : 0 < l ∧ l ≤ u ∧ ∀ᵐ o ∂binaryReference μX, l ≤ anchor o ∧ anchor o ≤ u) :
    SourceExamplesLocalModel (.lod μX anchor l u) := by
  exact geometry_of_application_subset μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
    anchor (fun _ => True) _ (binarySliceClass l u) l (l/2) (l/2) (2*u)
    hb.1 (hb.2.2.mono fun _ h => h.1) (half_pos hb.1) (half_pos hb.1)
    (by linarith [hb.1,hb.2.1]) (fun _ h => h) (SourceLocalModelDraft.binary_slice_same_box l u)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- plm_source_intake in AlignmentV2NaturalCase1Aux; retain the existing
-- proof/interface under the explicit old-proof preservation instruction, without
-- asserting current reachability.
/-- For [the source covariate dimension](hyp:K), [the fixed PLM covariate law](hyp:PX), [the actual anchor law](hyp:Phat), [the raw anchor density](hyp:anchor), [the source joint-density lower parameter](hyp:l), [the source density upper parameter](hyp:u), [the positive source anchor-density bounds and its reference-almost-everywhere density box](hyp:hb), [every actual PLM error-neighborhood intersection has the fixed source locality and density box, with no new radius floor or general-framework premise](goal). -/
lemma plm_source_intake (K : ℕ) (PX : ProbabilityMeasure (AteCube K))
    (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (anchor : (AteCube K × Bool) × Bool → ℝ) (l u : ℝ)
    (hb : 0 < l ∧ l ≤ u ∧ ∀ᵐ o ∂binaryReference (PX : Measure (AteCube K)), l ≤ anchor o ∧ anchor o ≤ u) :
    SourceExamplesLocalModel (X := X) (.plm K PX Phat anchor l u) := by
  dsimp only [SourceExamplesLocalModel]
  intro εg εq
  exact geometry_of_application_subset (PX : Measure (AteCube K))
    (Measure.count : Measure Bool) (Measure.count : Measure Bool)
    anchor (fun _ => True) _ (binarySliceClass l u) l (min 1 (l/2)) (l/2) (2*u)
    hb.1 (hb.2.2.mono fun _ h => h.1)
    (lt_min (by norm_num) (half_pos hb.1)) (half_pos hb.1)
    (by linarith [hb.1,hb.2.1]) (fun _ h => h.2) (SourceLocalModelDraft.binary_slice_same_box l u)

/-- For [the covariate reference](hyp:μX), [the actual anchor law](hyp:Phat), [the raw anchor density](hyp:anchor), [the source joint-density lower parameter](hyp:l), [the source density upper parameter](hyp:u), [the EQD dose-derivative budget](hyp:CX), [the EQD first outcome-derivative budget](hyp:CY), [the EQD second outcome-derivative budget](hyp:CYY), [the conditional quantile level](hyp:q), [the covariate-dose moment weight](hyp:w), [the positive source anchor-density bounds and its reference-almost-everywhere density box](hyp:hb), [the full weak EQD class, the separate literal joint proof model and every original uncertainty subclass have the same source quarter-radius and density box](goal). -/
lemma eqd_source_intake_from_box (μX : Measure X)
    (Phat : ProbabilityMeasure ((X × ℝ) × ℝ))
    (anchor : (X × ℝ) × ℝ → ℝ) (l u CX CY CYY q : ℝ) (w : X × ℝ → ℝ)
    (hb : 0 < l ∧ l ≤ u ∧ ∀ᵐ o ∂(μX.prod intervalReference).prod intervalReference, l ≤ anchor o ∧ anchor o ≤ u) :
    SourceExamplesLocalModel (.eqd μX Phat anchor l u CX CY CYY q w) := by
  refine ⟨?_,?_,?_⟩
  · exact geometry_of_application_subset μX intervalReference intervalReference
      anchor (EqdWeakDomain μX l u CX CY CYY) _
      (EqdJointFamilyBridge.sourceJointSliceClass l u CX CY CYY) l (l/4) (l/2) (2*u)
      hb.1 (hb.2.2.mono fun _ h => h.1) (div_pos hb.1 (by norm_num)) (half_pos hb.1)
      (by linarith [hb.1,hb.2.1]) (fun _ h => h) (eqd_slice_box l u CX CY CYY)
  · exact geometry_of_application_subset μX intervalReference intervalReference
      anchor (EqdJointFamilyBridge.sourceJointDensityDomain μX l u CX CY CYY) _
      (EqdJointFamilyBridge.sourceJointSliceClass l u CX CY CYY) l (l/4) (l/2) (2*u)
      hb.1 (hb.2.2.mono fun _ h => h.1) (div_pos hb.1 (by norm_num)) (half_pos hb.1)
      (by linarith [hb.1,hb.2.1]) (fun _ h => h) (eqd_slice_box l u CX CY CYY)
  · intro εγ εα
    exact geometry_of_application_subset μX intervalReference intervalReference
      anchor (EqdWeakDomain μX l u CX CY CYY) _
      (EqdJointFamilyBridge.sourceJointSliceClass l u CX CY CYY) l (l/4) (l/2) (2*u)
      hb.1 (hb.2.2.mono fun _ h => h.1) (div_pos hb.1 (by norm_num)) (half_pos hb.1)
      (by linarith [hb.1,hb.2.1]) (fun _ h => h.2.1) (eqd_slice_box l u CX CY CYY)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- eqd_source_intake in AlignmentV2NaturalCase1Aux; retain the existing
-- proof/interface under the explicit old-proof preservation instruction, without
-- asserting current reachability.
/-- For [the covariate reference](hyp:μX), [the actual anchor law](hyp:Phat), [the raw anchor density](hyp:anchor), [the source joint-density lower parameter](hyp:l), [the source density upper parameter](hyp:u), [the EQD dose-derivative budget](hyp:CX), [the EQD first outcome-derivative budget](hyp:CY), [the EQD second outcome-derivative budget](hyp:CYY), [the conditional quantile level](hyp:q), [the covariate-dose moment weight](hyp:w), [representation of the anchor law by the actual raw density](hyp:hp), [the genuine source dose and outcome derivative-existence clauses](hyp:hc), [the positive source anchor-density bounds and its reference-almost-everywhere density box](hyp:hb), [the positive source dose and first two outcome derivative budgets and corresponding derivative bounds](hyp:hd), [continuous bounded source mixed derivative maps of dose orders zero and one and outcome orders through three with their stated derivative identities](hyp:hmixed), [the already proved actual EQD regular-anchor selection supplies all joint-proof and full-weak-candidate locality clauses at its source quarter-radius](goal). -/
lemma eqd_source_intake (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × ℝ)) (anchor : (X × ℝ) × ℝ → ℝ)
    (l u CX CY CYY q : ℝ) (w : X × ℝ → ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) Phat anchor)
    (hc : Assumptions.EqdDensityDifferentiability anchor)
    (hb : Assumptions.EqdDensityBounds μX anchor l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX anchor CX CY CYY)
    (hmixed : Assumptions.EqdDensityMixedDerivatives anchor) :
    SourceExamplesLocalModel (.eqd μX Phat (eqdAnchorDensity μX Phat l u CX CY CYY)
      l u CX CY CYY q w) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  let pa := eqdAnchorDensity μX Phat l u CX CY CYY
  obtain ⟨_hs,_hcpa,_hmpa,hB⟩ := eqdAnchorDensity_regular μX Phat anchor l u CX CY CYY hp hc hb hd hmixed
  have hI : ∀ᵐ t ∂intervalReference, t ∈ Icc (0 : ℝ) 1 := by
    unfold intervalReference
    exact MeasureTheory.ae_restrict_mem measurableSet_Icc
  have hDose : ∀ᵐ z ∂μX.prod intervalReference, z.2 ∈ Icc (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).ae hI
  have hDoseJoint := (Measure.quasiMeasurePreserving_fst
    (μ := μX.prod intervalReference) (ν := intervalReference)).ae hDose
  have hOutcome := (Measure.quasiMeasurePreserving_snd
    (μ := μX.prod intervalReference) (ν := intervalReference)).ae hI
  have hAE : ∀ᵐ o ∂(μX.prod intervalReference).prod intervalReference, l ≤ pa o ∧ pa o ≤ u := by
    filter_upwards [hDoseJoint,hOutcome] with o ht hy
    exact hB o.1.1 o.1.2 o.2 ht hy
  have hpA := eqdAnchorDensity_represents μX Phat anchor l u CX CY CYY hp hc hb hd hmixed
  have hlu := anchor_box_order _ Phat pa l u hpA hAE
  exact eqd_source_intake_from_box μX Phat pa l u CX CY CYY q w ⟨hb.1,hlu,hAE⟩

end Papers.GeneralFunctional.SourceApplicationLocality8


section Post122DsQuarterInstallation

open MeasureTheory
namespace Papers.GeneralFunctional.Post122SourceLocality
variable {X : Type*} [MeasurableSpace X]

/-- For [the actual typed example data](hyp:s), [retain every existing locality
class and density box, and require the DS proof radius to be at most a quarter
of its joint anchor lower bound as pinned by bk-16](goal). Other branches retain
their previous conditions. This does not modify any main risk class. -/
-- @node: ass:examples-local-model
def SourceExamplesLocalModel (s : SourceApplicationLocality8.SourceApplication X) : Prop :=
  SourceApplicationLocality8.SourceExamplesLocalModel s ∧
    match s with
    | .ds _ _ l _ r => r ≤ l / 4
    | _ => True

-- keep: Currently unused saved-checkpoint/API compatibility endpoint legacy in
-- AlignmentV2NaturalCase1Aux; retain the existing proof/interface under the explicit
-- old-proof preservation instruction, without asserting current reachability.
/-- [The pinned source locality](hyp:h) implies [the complete original locality
certificate with the same classes, radius and boxes](goal). -/
lemma legacy (s : SourceApplicationLocality8.SourceApplication X)
    (h : SourceExamplesLocalModel s) :
    SourceApplicationLocality8.SourceExamplesLocalModel s := h.1

-- keep: Currently unused saved-checkpoint/API compatibility endpoint ds_iff in
-- AlignmentV2NaturalCase1Aux; retain the existing proof/interface under the explicit
-- old-proof preservation instruction, without asserting current reachability.
/-- For [the covariate reference](hyp:μX), [anchor density](hyp:anchor),
[joint lower bound](hyp:l), [upper bound](hyp:u), and [proof radius](hyp:r),
[the DS branch is exactly its existing certificate together with the pinned
joint-quarter condition](goal). -/
lemma ds_iff (μX : Measure X) (anchor : X × Bool → ℝ) (l u r : ℝ) :
    SourceExamplesLocalModel (.ds μX anchor l u r) ↔
    SourceApplicationLocality8.SourceExamplesLocalModel (.ds μX anchor l u r) ∧ r ≤ l / 4 :=
  Iff.rfl

/-- Given [the covariate probability reference](hyp:μX), [anchor law](hyp:Phat),
[anchor density](hyp:anchor), [joint lower and upper bounds](hyp:l,u),
[chosen radius](hyp:r), [density representation](hyp:hp), [positive ordered
anchor density box](hyp:hb), [positive radius](hyp:hr), and [the accepted joint
quarter cap](hyp:hcap), [the same DS candidate and slice classes satisfy the
pinned locality](goal). The old half-radius theorem remains unchanged support. -/
lemma ds_source_intake (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure (X × Bool)) (anchor : X × Bool → ℝ) (l u r : ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) Phat anchor)
    (hb : 0 < l ∧ l ≤ u ∧ ∀ᵐ o ∂μX.prod (Measure.count : Measure Bool), l ≤ anchor o ∧ anchor o ≤ u)
    (hr : 0 < r) (hcap : r ≤ l/4) :
    SourceExamplesLocalModel (.ds μX anchor l u r) := by
  refine ⟨SourceApplicationLocality8.ds_source_intake μX Phat anchor l u r hp hb hr ?_, hcap⟩
  linarith [hb.1]

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- ds_quarter_source_intake in AlignmentV2NaturalCase1Aux; retain the existing
-- proof/interface under the explicit old-proof preservation instruction, without
-- asserting current reachability.
/-- Given [the covariate probability reference](hyp:μX), [anchor law](hyp:Phat),
[anchor density](hyp:anchor), [joint lower and upper bounds](hyp:l,u),
[representation](hyp:hp), and [the positive anchor density box](hyp:hb),
[the exact positive joint-quarter radius supplies the pinned locality](goal).
This is a proof-radius witness; all existing rate conclusions remain unchanged. -/
lemma ds_quarter_source_intake (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure (X × Bool)) (anchor : X × Bool → ℝ) (l u : ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) Phat anchor)
    (hb : 0 < l ∧ l ≤ u ∧ ∀ᵐ o ∂μX.prod (Measure.count : Measure Bool), l ≤ anchor o ∧ anchor o ≤ u) :
    SourceExamplesLocalModel (.ds μX anchor l u (l/4)) := by
  exact ds_source_intake μX Phat anchor l u (l/4) hp hb (by linarith [hb.1]) le_rfl

end Papers.GeneralFunctional.Post122SourceLocality


end Post122DsQuarterInstallation
