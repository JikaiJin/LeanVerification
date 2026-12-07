module

public import Papers.GeneralFunctional.Helpers.Anchoring
public import Papers.GeneralFunctional.Helpers.AdmissibleDensityChoices
public import Papers.GeneralFunctional.GeneralFeasibleBumpReviewProposal
public import Papers.GeneralFunctional.Helpers.PresentationBridges
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ext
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
public import Papers.GeneralFunctional.AlignmentV2AffineCase2Components
public import Papers.GeneralFunctional.AlignmentV2NonlinearCase2Components
public import Papers.GeneralFunctional.AlignmentV2SourceOwnerComponents

/-!
# AlignmentV2NaturalMainComponents

Existing source interfaces and checked proofs, exported through the module system.
-/

@[expose] public section

section NaturalMainPart0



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

end NaturalMainPart0

section NaturalMainPart4
/-! Append after NaturalLawDirections. Match an existential direction radius
with a regularity radius without reintroducing any literal-raw admissibility.
The same direction tuple, laws, target and all source flags remain unchanged. -/
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.RawCommonVersionsProposal
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- Use [the first replacement cap no larger than the original cap](hyp:ha), [the second replacement cap no larger than the original cap](hyp:hb). [A law rectangle remains feasible when both time caps are reduced](goal). -/
lemma lawRectangle_mono
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (d e : RawDirection (Z₁ × Z₂) W) (a b a' b' : ℝ)
    (ha : a' ≤ a) (hb : b' ≤ b) (h : LawRectangle μ₁ μ₂ μW model P Q d e a b) :
    LawRectangle μ₁ μ₂ μW model P Q d e a' b' := by
  intro s t hs ht
  exact h s t (hs.trans ha) (ht.trans hb)

/-- Use [the replacement time cap no larger than the original cap](hyp:hct). [The law-level centered two-step feasibility condition remains true when its common time cap is reduced](goal). -/
lemma lawTwoStep_mono
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (d₀ d₁ e₀ e₁ : RawDirection (Z₁ × Z₂) W) (ct ct' : ℝ) (hct : ct' ≤ ct)
    (h : LawTwoStepFeasibility μ₁ μ₂ μW model P Q d₀ d₁ e₀ e₁ ct) :
    LawTwoStepFeasibility μ₁ μ₂ μW model P Q d₀ d₁ e₀ e₁ ct' := by
  intro ψ hψ hb
  have hPairs := h ψ hψ hb
  constructor
  · intro hc₀ hc₁
    exact lawRectangle_mono μ₁ μ₂ μW model P Q _ _ ct ct ct' ct' hct hct (hPairs.1 hc₀ hc₁)
  · intro hc₀ hc₁
    exact lawRectangle_mono μ₁ μ₂ μW model P Q _ _ ct ct ct' ct' hct hct (hPairs.2 hc₀ hc₁)

/-- Use [the replacement time cap no larger than the original cap](hyp:hct). [Both statistical nuisance-class invariances remain true on a smaller time cap](goal). -/
lemma lawInvariantDirections_mono
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (d₀ e₀ : RawDirection (Z₁ × Z₂) W) (ct ct' : ℝ) (hct : ct' ≤ ct)
    (h : LawInvariantComponents.LawInvariantDirections μ₁ μ₂ μW P Q γClass αClass d₀ e₀ ct) :
    LawInvariantComponents.LawInvariantDirections μ₁ μ₂ μW P Q γClass αClass d₀ e₀ ct' :=
  fun t ht => h t (ht.trans hct)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint mainDirectionsAt_mono in AlignmentV2NaturalMainComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Use [the training signed-direction size function](hyp:normG), [the target signed-direction size function](hyp:normK), [positivity of the smaller time cap](hyp:hct'). [The finite feasible source-direction conditions remain true on a smaller positive time cap](goal). -/
lemma mainDirectionsAt_mono
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (d₀ d₁ e₀ e₁ : RawDirection (Z₁ × Z₂) W) (ct ct' : ℝ) (hct' : 0 < ct')
    (h : Assumptions.MainDirectionsAt μ₁ μ₂ μW model P Q p q normG normK d₀ d₁ e₀ e₁ ct) :
    Assumptions.MainDirectionsAt μ₁ μ₂ μW model P Q p q normG normK d₀ d₁ e₀ e₁ ct' :=
  ⟨hct',h.2⟩
end Papers.GeneralFunctional.RawCommonVersionsProposal

namespace Papers.GeneralFunctional.RawCommonVersionsProposal
/-- Use [the training signed-direction size function](hyp:normG), [the target signed-direction size function](hyp:normK), [positivity of the requested upper radius](hyp:hcap). [The source direction package has witnesses with a positive common path radius no larger than the requested positive cap, retaining all direction, invariance, law-rectangle, curvature and flag-dependent conditions](goal). -/
lemma sourceMainDirections_bounded_radius
    {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (modulated quadratic : Bool)
    (h : SourceMainDirectionsWithLaw μ₁ μ₂ μW model P Q p q normG normK χ γClass αClass modulated quadratic)
    (cap : ℝ) (hcap : 0 < cap) :
    ∃ (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W) (ct : ℝ), ct ≤ cap ∧
      Assumptions.MainDirectionsAt μ₁ μ₂ μW model P Q p q normG normK d₀ d₁ e₀ e₁ ct ∧
      LawInvariantComponents.LawInvariantDirections μ₁ μ₂ μW P Q γClass αClass d₀ e₀ ct ∧
      LawTwoStepFeasibility μ₁ μ₂ μW model P Q d₀ d₁ e₀ e₁ ct ∧
      Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW P Q χ d₀ d₁ e₀ e₁ ∧
      Assumptions.ParametricDirectionAt μ₁ μ₂ μW model P Q p q normG normK χ dc ∧
      (modulated=true → Assumptions.MainModulation μ₁ μ₂ μW model P Q d₀ d₁ e₀ e₁ dc) ∧
      (quadratic=true → Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW P Q χ e₀) := by
  obtain ⟨d₀,d₁,e₀,e₁,dc,a,hD,hI,hR,hC,hP,hM,hQ⟩ := h
  let ct := min cap a
  have hct : 0 < ct := lt_min hcap hD.1
  have hca : ct ≤ a := min_le_right _ _
  refine ⟨d₀,d₁,e₀,e₁,dc,ct,min_le_left _ _,⟨hct,hD.2⟩,?_,?_,hC,hP,hM,hQ⟩
  · exact lawInvariantDirections_mono μ₁ μ₂ μW P Q γClass αClass d₀ e₀ a ct hca hI
  · exact lawTwoStep_mono μ₁ μ₂ μW model P Q d₀ d₁ e₀ e₁ a ct hca hR
end Papers.GeneralFunctional.RawCommonVersionsProposal

end NaturalMainPart4

section NaturalMainPart5
/-! Non-strict reversed internal regime: alpha2=min alpha gamma. This avoids
assuming global strict Case2 order and preserves the same eventual floor. -/
open MeasureTheory Filter
open scoped NNReal Topology
namespace Papers.GeneralFunctional.RawCommonVersionsProposal
/-- Use [the nonnegative regression and auxiliary radius sequences](hyp:g,a), [both radius sequences tending to zero](hyp:hV), [the common eventual parametric floors](hyp:hF). [Clipping the auxiliary radius by the regression radius yields a vanishing, eventually floored non-strict Case2 radius regime with auxiliary radius at most regression radius](goal). -/
lemma clipped_case2_nonstrict_regime (cmin : ℝ) (g a : ℕ → ℝ≥0)
    (hV : Assumptions.TolerancesVanish (fun N => (g N : ℝ)) (fun N => (a N : ℝ)))
    (hF : Assumptions.MainToleranceFloor cmin (fun N => (g N : ℝ)) (fun N => (a N : ℝ))) :
    Assumptions.ExampleRadiusRegime cmin g (fun N => min (a N) (g N)) ∧
      Assumptions.Case1RadiusOrder (fun N => min (a N) (g N)) g := by
  have hmin : Tendsto (fun N => ((min (a N) (g N) : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_min,min_self] using hV.2.min hV.1
  obtain ⟨hc,N₀,hN₀⟩ := hF
  refine ⟨⟨hc,hV.1,hmin,N₀,?_⟩,fun N => min_le_right _ _⟩
  intro N hNN _hN
  obtain ⟨hG,hA⟩ := hN₀ N hNN
  rw [NNReal.coe_min]
  exact ⟨hG,le_min hA hG⟩
end Papers.GeneralFunctional.RawCommonVersionsProposal

end NaturalMainPart5

section NaturalMainPart6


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


/-- Use [the represented anchor laws and their admissible raw slices](hyp:h_anchor), [the training direction-size axioms](hyp:h_normG), [the target direction-size axioms](hyp:h_normK), [the integrable training-density bounded-modulation inequality](hyp:h_normModG), [the integrable target-density bounded-modulation inequality](hyp:h_normModK), [the represented anchor densities and their common positive lower and upper bounds](hyp:h_density), [the positive density/path radii and regularity constants](hyp:h_neighborhood), [the first and mixed second nuisance differentiability with linear derivative maps](hyp:h_nuisanceC2), [the uniform first and second nuisance derivative bounds](hyp:h_nuisanceBounds), [the quadratic nuisance Taylor remainder bounds](hyp:h_remainder), [the nuisance first-derivative variation bound](hyp:h_change), [the target first and mixed second path differentiability](hyp:h_targetC2), [the bilinear target Hessian and its variation bound](hyp:h_hessian), [the order-ten nondegeneracy of the slicing reference](hyp:h_nontrivial), [convexity and integrability of the raw slice class](hyp:h_convex), [the global-to-fibre nuisance-class dependence](hyp:h_slice), [the fixed-kernel score derivative, dense moment-domain and population-L2 Riesz identities](hyp:h_riesz), [absolute integrability of the source moments, Riesz products and cross-law score differences](hyp:h_integrable), [the target identity as an integrable slice integral](hyp:h_representation), [the local integrable envelopes justifying first and mixed differentiation of that slice integral](hyp:h_dominated), [the finite feasible source directions at the anchor](hyp:h_directions), [the statistical law-class nuisance invariances](hyp:h_invariant), [law-level centered modulated rectangles in the original model](hyp:h_rectangle), [nonzero mixed target curvatures](hyp:h_mixed), [the finite feasible parametric direction with nonzero first target derivative](hyp:h_parametric), [the fixed global/fibre L2-version agreement and measurable statistical-selector compatibility](hyp:h_owner), [the quantile level strictly between one half and one](hyp:h_quantile), [positivity of the parametric floor coefficient](hyp:h_floorConstant), [positive-radius centered modulation paths for the four directions and the parametric direction](hyp:h_modulation), [nonzero diagonal target curvature in the auxiliary-invariant direction](hyp:hpure). [One positive constant before all radius sequences gives the squared-regression-radius plus inverse-square-root-sample minimax lower bound on the original fitted class for every vanishing, eventually floored radius pair, without a global Case2 ordering premise](goal). -/
lemma SourceLawCase2NoOrderRiskAE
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
  intro εγ εα hReg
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



end NaturalMainPart6

section NaturalMainPart7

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


-- keep: Currently unused saved-checkpoint/API compatibility endpoint SourceLawCase1AsymptoticSeparationAtIndex in AlignmentV2NaturalMainComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Use [the represented anchor laws and their admissible raw slices](hyp:h_anchor), [the training direction-size axioms](hyp:h_normG), [the target direction-size axioms](hyp:h_normK), [the integrable training-density bounded-modulation inequality](hyp:h_normModG), [the integrable target-density bounded-modulation inequality](hyp:h_normModK), [the represented anchor densities and their common positive lower and upper bounds](hyp:h_density), [the positive density/path radii and regularity constants](hyp:h_neighborhood), [the first and mixed second nuisance differentiability with linear derivative maps](hyp:h_nuisanceC2), [the uniform first and second nuisance derivative bounds](hyp:h_nuisanceBounds), [the quadratic nuisance Taylor remainder bounds](hyp:h_remainder), [the nuisance first-derivative variation bound](hyp:h_change), [the target first and mixed second path differentiability](hyp:h_targetC2), [the bilinear target Hessian and its variation bound](hyp:h_hessian), [the order-ten nondegeneracy of the slicing reference](hyp:h_nontrivial), [convexity and integrability of the raw slice class](hyp:h_convex), [the global-to-fibre nuisance-class dependence](hyp:h_slice), [the fixed-kernel score derivative, dense moment-domain and population-L2 Riesz identities](hyp:h_riesz), [absolute integrability of the source moments, Riesz products and cross-law score differences](hyp:h_integrable), [the target identity as an integrable slice integral](hyp:h_representation), [the local integrable envelopes justifying first and mixed differentiation of that slice integral](hyp:h_dominated), [the finite feasible source directions at the anchor](hyp:h_directions), [the statistical law-class nuisance invariances](hyp:h_invariant), [law-level centered modulated rectangles in the original model](hyp:h_rectangle), [nonzero mixed target curvatures](hyp:h_mixed), [the finite feasible parametric direction with nonzero first target derivative](hyp:h_parametric), [the fixed global/fibre L2-version agreement and measurable statistical-selector compatibility](hyp:h_owner), [the quantile level strictly between one half and one](hyp:h_quantile), [positivity of the parametric floor coefficient](hyp:h_floorConstant), [positive-radius centered modulation paths for the four directions and the parametric direction](hyp:h_modulation). [One positive constant before all radius sequences gives the product-radius plus inverse-square-root-sample minimax lower bound at every sufficiently large positive index where the regression radius is at most the auxiliary radius; no global Case1 ordering is assumed](goal). -/
lemma SourceLawCase1AsymptoticSeparationAtIndex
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

    : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N, εγ N ≤ εα N →
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  obtain ⟨C,hC,hRate⟩ := SourceLawCase1AsymptoticSeparationAE
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (d₀ := d₀) (d₁ := d₁) (e₀ := e₀) (e₁ := e₁) (dc := dc)
    (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (b₀ := b₀) (b₁ := b₁) (cmin := cmin) (ξ := ξ)
    h_anchor h_normG h_normK h_normModG h_normModK h_density h_neighborhood h_nuisanceC2
    h_nuisanceBounds h_remainder h_change h_targetC2 h_hessian h_nontrivial h_convex h_slice
    h_riesz h_integrable h_representation h_dominated h_directions h_invariant h_rectangle
    h_mixed h_parametric h_owner h_quantile h_floorConstant h_modulation
  refine ⟨C,hC,?_⟩
  intro εγ εα hReg
  have hComponents := Papers.GeneralFunctional.FixedKernelLowerRebased.CaseRadiusScopeComponents.example_regime_components
    cmin εγ εα hReg
  have hClipped := MainRateComponents.clipped_case1_regime cmin εγ εα hComponents.1 hComponents.2
  obtain ⟨N₀,hRateN⟩ := hRate (fun N => min (εγ N) (εα N)) εα hClipped.1 hClipped.2
  refine ⟨N₀,?_⟩
  intro N hNN hN hOrderN
  have h := hRateN N hNN hN
  simpa only [min_eq_left hOrderN] using h

end Papers.GeneralFunctional.RawCommonVersionsProposal

end NaturalMainPart7

section NaturalMainPart8

open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RawCommonVersionsProposal
open MainRateComponents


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
  (r ct L₁ L₂ Lχ₂ Lχ₃ cmin ξ : ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ

/-- Use [the represented anchor laws and their admissible raw slices](hyp:h_anchor), [the training direction-size axioms](hyp:h_normG), [the target direction-size axioms](hyp:h_normK), [the integrable training-density bounded-modulation inequality](hyp:h_normModG), [the integrable target-density bounded-modulation inequality](hyp:h_normModK), [the represented anchor densities and their common positive lower and upper bounds](hyp:h_density), [the order-ten nondegeneracy of the slicing reference](hyp:h_nontrivial), [convexity and integrability of the raw slice class](hyp:h_convex), [the global-to-fibre nuisance-class dependence](hyp:h_slice), [the fixed-kernel score derivative, dense moment-domain and population-L2 Riesz identities](hyp:h_riesz), [absolute integrability of the source moments, Riesz products and cross-law score differences](hyp:h_integrable), [the target identity as an integrable slice integral](hyp:h_representation), [the local integrable envelopes justifying first and mixed differentiation of that slice integral](hyp:h_dominated), [the positive density/path radii and regularity constants](hyp:h_neighborhood), [the first and mixed second nuisance differentiability with linear derivative maps](hyp:h_nuisanceC2), [the uniform first and second nuisance derivative bounds](hyp:h_nuisanceBounds), [the quadratic nuisance Taylor remainder bounds](hyp:h_remainder), [the nuisance first-derivative variation bound](hyp:h_change), [the target first and mixed second path differentiability](hyp:h_targetC2), [the bilinear target Hessian and its variation bound](hyp:h_hessian), [the natural feasible directions, statistical invariances, actual-law rectangles and flag-dependent modulation and curvatures](hyp:h_directions), [the fixed global/fibre L2-version agreement and measurable statistical-selector compatibility](hyp:h_owner), [the quantile level strictly between one half and one](hyp:h_quantile), [positivity of the parametric floor coefficient](hyp:h_floorConstant), [affinity of the score in its regression argument](hyp:h_affine), [zero conditional score moment at every model regression](hyp:h_score). [Positive constants chosen before all radius sequences give the full product-radius plus inverse-square-root-sample minimax lower bound on the unchanged fitted class for every vanishing, eventually floored pair and all sufficiently large positive samples, for all relative radius orders](goal). -/
theorem SourceLawMainMixedBiasAE
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat))
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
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
    (h_directions : SourceMainDirectionsWithLaw μ₁ μ₂ μW model Phat Qhat p q
      normG normK χ γClass αClass true false)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_affine : Assumptions.MixedBiasAffineScore ρ)
    (h_score : ∀ PQ ∈ model, Definitions.ScoreMoment PQ.1 γ ρ)
    : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainMixedBiasToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  classical
  obtain ⟨b₀,b₁,hD⟩ := h_density
  obtain ⟨d₀,d₁,e₀,e₁,dc,c,hcc,hDir,hInv,hRect,hMixed,hParam,hMod,_hPure⟩ :=
    sourceMainDirections_bounded_radius μ₁ μ₂ μW model Phat Qhat p q normG normK χ
      γClass αClass true false h_directions ct h_neighborhood.2.1
  have hNeighborhood : Assumptions.RegularityNeighborhood r c L₁ L₂ Lχ₂ Lχ₃ :=
    ⟨h_neighborhood.1,hDir.1,h_neighborhood.2.2⟩
  have hTaylor := MainRateComponents.nuisance_taylor_shrink_ct μ₁ μ₂ μW M model (p Phat) (q Qhat)
    normG normK r c ct Phat valueγ valueα L₂ hcc h_remainder
  have hChange := MainRateComponents.first_change_shrink_ct μ₁ μ₂ μW M model (p Phat) (q Qhat)
    normG normK r c ct Phat valueγ valueα L₁ hcc h_change
  have hHessian := MainRateComponents.target_hessian_shrink_ct μ₁ μ₂ μW M model (p Phat) (q Qhat)
    normG normK r c ct χ Lχ₂ Lχ₃ hcc h_hessian
  obtain ⟨C₁,hC₁,hRate₁⟩ := SourceLawCase1AsymptoticSeparationAE
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (d₀ := d₀) (d₁ := d₁) (e₀ := e₀) (e₁ := e₁) (dc := dc)
    (r := r) (ct := c) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (b₀ := b₀) (b₁ := b₁) (cmin := cmin) (ξ := ξ)
    h_anchor h_normG h_normK h_normModG h_normModK hD hNeighborhood h_nuisanceC2
    h_nuisanceBounds hTaylor hChange h_targetC2 hHessian h_nontrivial h_convex h_slice
    h_riesz h_integrable h_representation h_dominated hDir hInv hRect hMixed hParam
    h_owner h_quantile h_floorConstant (hMod rfl)
  obtain ⟨C₂,hC₂,hRate₂⟩ := SourceLawCase2AffineProductRiskAE
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (d₀ := d₀) (d₁ := d₁) (e₀ := e₀) (e₁ := e₁) (dc := dc)
    (r := r) (ct := c) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (b₀ := b₀) (b₁ := b₁) (cmin := cmin) (ξ := ξ)
    h_anchor h_normG h_normK h_normModG h_normModK hD hNeighborhood h_nuisanceC2
    h_nuisanceBounds hTaylor hChange h_targetC2 hHessian h_nontrivial h_convex h_slice
    h_riesz h_integrable h_representation h_dominated hDir hInv hRect hMixed hParam
    h_owner h_quantile h_floorConstant (hMod rfl) h_affine h_score
  let C := min C₁ C₂
  have hC : 0 < C := lt_min hC₁ hC₂
  refine ⟨c,hDir.1,C,hC,?_⟩
  intro εγ εα hV hF
  obtain ⟨hReg₁,hOrder₁⟩ := MainRateComponents.clipped_case1_regime cmin εγ εα hV hF
  obtain ⟨hReg₂,hOrder₂⟩ := clipped_case2_nonstrict_regime cmin εγ εα hV hF
  obtain ⟨N₁,hN₁⟩ := hRate₁ (fun N => min (εγ N) (εα N)) εα hReg₁ hOrder₁
  obtain ⟨N₂,hN₂⟩ := hRate₂ εγ (fun N => min (εα N) (εγ N)) hReg₂ hOrder₂
  refine ⟨max N₁ N₂,?_⟩
  intro N hNN hN
  let w := (Real.sqrt (N : ℝ))⁻¹
  have hw : 0 ≤ w := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hRateNonneg : 0 ≤ (εγ N : ℝ)*(εα N : ℝ)+w :=
    add_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) hw
  by_cases hCase : εγ N ≤ εα N
  · have hRisk := hN₁ N ((le_max_left _ _).trans hNN) hN
    have hOrig : ENNReal.ofReal (C₁*((εγ N : ℝ)*(εα N : ℝ)+w)) ≤
        Definitions.CsMinimaxRisk χ N hN ξ ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩
          (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
      simpa only [min_eq_left hCase,w] using hRisk
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left C₁ C₂) hRateNonneg)).trans hOrig
  · have hCase₂ : εα N ≤ εγ N := (lt_of_not_ge hCase).le
    have hRisk := hN₂ N ((le_max_right _ _).trans hNN) hN
    have hOrig : ENNReal.ofReal (C₂*((εγ N : ℝ)*(εα N : ℝ)+w)) ≤
        Definitions.CsMinimaxRisk χ N hN ξ ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩
          (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
      simpa only [min_eq_left hCase₂,w] using hRisk
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right C₁ C₂) hRateNonneg)).trans hOrig

end Papers.GeneralFunctional.RawCommonVersionsProposal

end NaturalMainPart8

section NaturalMainPart9

open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RawCommonVersionsProposal
open MainRateComponents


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
  (r ct L₁ L₂ Lχ₂ Lχ₃ cmin ξ : ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ

/-- Use [the represented anchor laws and their admissible raw slices](hyp:h_anchor), [the training direction-size axioms](hyp:h_normG), [the target direction-size axioms](hyp:h_normK), [the integrable training-density bounded-modulation inequality](hyp:h_normModG), [the integrable target-density bounded-modulation inequality](hyp:h_normModK), [the represented anchor densities and their common positive lower and upper bounds](hyp:h_density), [the order-ten nondegeneracy of the slicing reference](hyp:h_nontrivial), [convexity and integrability of the raw slice class](hyp:h_convex), [the global-to-fibre nuisance-class dependence](hyp:h_slice), [the fixed-kernel score derivative, dense moment-domain and population-L2 Riesz identities](hyp:h_riesz), [absolute integrability of the source moments, Riesz products and cross-law score differences](hyp:h_integrable), [the target identity as an integrable slice integral](hyp:h_representation), [the local integrable envelopes justifying first and mixed differentiation of that slice integral](hyp:h_dominated), [the positive density/path radii and regularity constants](hyp:h_neighborhood), [the first and mixed second nuisance differentiability with linear derivative maps](hyp:h_nuisanceC2), [the uniform first and second nuisance derivative bounds](hyp:h_nuisanceBounds), [the quadratic nuisance Taylor remainder bounds](hyp:h_remainder), [the nuisance first-derivative variation bound](hyp:h_change), [the target first and mixed second path differentiability](hyp:h_targetC2), [the bilinear target Hessian and its variation bound](hyp:h_hessian), [the natural feasible directions, statistical invariances, actual-law rectangles and flag-dependent modulation and curvatures](hyp:h_directions), [the fixed global/fibre L2-version agreement and measurable statistical-selector compatibility](hyp:h_owner), [the quantile level strictly between one half and one](hyp:h_quantile), [positivity of the parametric floor coefficient](hyp:h_floorConstant). [Positive constants chosen before all radius sequences give the full product-radius plus squared-regression-radius plus inverse-square-root-sample minimax lower bound on the unchanged fitted class for every vanishing, eventually floored pair and all sufficiently large positive samples, for all relative radius orders](goal). -/
theorem SourceLawMainGeneralAE
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat))
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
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
    (h_directions : SourceMainDirectionsWithLaw μ₁ μ₂ μW model Phat Qhat p q
      normG normK χ γClass αClass true true)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  classical
  obtain ⟨b₀,b₁,hD⟩ := h_density
  obtain ⟨d₀,d₁,e₀,e₁,dc,c,hcc,hDir,hInv,hRect,hMixed,hParam,hMod,hPure⟩ :=
    sourceMainDirections_bounded_radius μ₁ μ₂ μW model Phat Qhat p q normG normK χ
      γClass αClass true true h_directions ct h_neighborhood.2.1
  have hNeighborhood : Assumptions.RegularityNeighborhood r c L₁ L₂ Lχ₂ Lχ₃ :=
    ⟨h_neighborhood.1,hDir.1,h_neighborhood.2.2⟩
  have hTaylor := MainRateComponents.nuisance_taylor_shrink_ct μ₁ μ₂ μW M model (p Phat) (q Qhat)
    normG normK r c ct Phat valueγ valueα L₂ hcc h_remainder
  have hChange := MainRateComponents.first_change_shrink_ct μ₁ μ₂ μW M model (p Phat) (q Qhat)
    normG normK r c ct Phat valueγ valueα L₁ hcc h_change
  have hHessian := MainRateComponents.target_hessian_shrink_ct μ₁ μ₂ μW M model (p Phat) (q Qhat)
    normG normK r c ct χ Lχ₂ Lχ₃ hcc h_hessian
  obtain ⟨C₁,hC₁,hRate₁⟩ := SourceLawCase1AsymptoticSeparationAE
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (d₀ := d₀) (d₁ := d₁) (e₀ := e₀) (e₁ := e₁) (dc := dc)
    (r := r) (ct := c) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (b₀ := b₀) (b₁ := b₁) (cmin := cmin) (ξ := ξ)
    h_anchor h_normG h_normK h_normModG h_normModK hD hNeighborhood h_nuisanceC2
    h_nuisanceBounds hTaylor hChange h_targetC2 hHessian h_nontrivial h_convex h_slice
    h_riesz h_integrable h_representation h_dominated hDir hInv hRect hMixed hParam
    h_owner h_quantile h_floorConstant (hMod rfl)
  obtain ⟨C₂,hC₂,hRate₂⟩ := SourceLawCase2NoOrderRiskAE
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (d₀ := d₀) (d₁ := d₁) (e₀ := e₀) (e₁ := e₁) (dc := dc)
    (r := r) (ct := c) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (b₀ := b₀) (b₁ := b₁) (cmin := cmin) (ξ := ξ)
    h_anchor h_normG h_normK h_normModG h_normModK hD hNeighborhood h_nuisanceC2
    h_nuisanceBounds hTaylor hChange h_targetC2 hHessian h_nontrivial h_convex h_slice
    h_riesz h_integrable h_representation h_dominated hDir hInv hRect hMixed hParam
    h_owner h_quantile h_floorConstant (hMod rfl) (hPure rfl)
  let C := min C₁ C₂/4
  have hC : 0 < C := div_pos (lt_min hC₁ hC₂) (by norm_num)
  refine ⟨c,hDir.1,C,hC,?_⟩
  intro εγ εα hV hF
  obtain ⟨hReg₁,hOrder₁⟩ := MainRateComponents.clipped_case1_regime cmin εγ εα hV hF
  have hReg : Assumptions.ExampleRadiusRegime cmin εγ εα := by
    obtain ⟨hcmin,N₀,hFloor⟩ := hF
    exact ⟨hcmin,hV.1,hV.2,N₀,fun N hNN _hN => hFloor N hNN⟩
  obtain ⟨N₁,hN₁⟩ := hRate₁ (fun N => min (εγ N) (εα N)) εα hReg₁ hOrder₁
  obtain ⟨N₂,hN₂⟩ := hRate₂ εγ εα hReg
  refine ⟨max N₁ N₂,?_⟩
  intro N hNN hN
  let classN := fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)
  have hSub := MainRateComponents.fitted_class_mono model γ α (γ Phat) (α Phat Qhat)
    (min (εγ N) (εα N)) (εα N) (εγ N) (εα N) (min_le_left _ _) le_rfl
  have hRisk₁ := (hN₁ N ((le_max_left _ _).trans hNN) hN).trans
    (MainRateComponents.cs_minimax_mono_class χ N hN ξ
      ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩ _ classN hSub)
  have hRisk₂ := hN₂ N ((le_max_right _ _).trans hNN) hN
  let w := (Real.sqrt (N : ℝ))⁻¹
  have hw : 0 ≤ w := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hMerge := MainRateComponents.merge_clipped_rates C₁ C₂ (εγ N : ℝ) (εα N : ℝ) w
    hC₁.le hC₂.le (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) hw
  have hMax : max (ENNReal.ofReal (C₁*(min (εγ N : ℝ) (εα N : ℝ)*(εα N : ℝ)+w)))
      (ENNReal.ofReal (C₂*((εγ N : ℝ)^2+w))) ≤
      Definitions.CsMinimaxRisk χ N hN ξ ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩ classN :=
    max_le (by simpa only [NNReal.coe_min,w] using hRisk₁) (by simpa only [w] using hRisk₂)
  change ENNReal.ofReal (C*((εγ N : ℝ)*(εα N : ℝ)+(εγ N : ℝ)^2+w)) ≤ _
  apply (ENNReal.ofReal_le_ofReal hMerge).trans
  rw [ENNReal.ofReal_max]
  exact hMax

end Papers.GeneralFunctional.RawCommonVersionsProposal

end NaturalMainPart9

section NaturalMainPart10

open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RawCommonVersionsProposal
open MainRateComponents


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
  (r ct L₁ L₂ Lχ₂ Lχ₃ cmin ξ : ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ

/-- Use [the represented anchor laws and their admissible raw slices](hyp:h_anchor), [the training direction-size axioms](hyp:h_normG), [the target direction-size axioms](hyp:h_normK), [the integrable training-density bounded-modulation inequality](hyp:h_normModG), [the integrable target-density bounded-modulation inequality](hyp:h_normModK), [the represented anchor densities and their common positive lower and upper bounds](hyp:h_density), [the order-ten nondegeneracy of the slicing reference](hyp:h_nontrivial), [convexity and integrability of the raw slice class](hyp:h_convex), [the global-to-fibre nuisance-class dependence](hyp:h_slice), [the fixed-kernel score derivative, dense moment-domain and population-L2 Riesz identities](hyp:h_riesz), [absolute integrability of the source moments, Riesz products and cross-law score differences](hyp:h_integrable), [the target identity as an integrable slice integral](hyp:h_representation), [the local integrable envelopes justifying first and mixed differentiation of that slice integral](hyp:h_dominated), [the positive density/path radii and regularity constants](hyp:h_neighborhood), [the first and mixed second nuisance differentiability with linear derivative maps](hyp:h_nuisanceC2), [the uniform first and second nuisance derivative bounds](hyp:h_nuisanceBounds), [the quadratic nuisance Taylor remainder bounds](hyp:h_remainder), [the nuisance first-derivative variation bound](hyp:h_change), [the target first and mixed second path differentiability](hyp:h_targetC2), [the bilinear target Hessian and its variation bound](hyp:h_hessian), [the natural feasible directions, statistical invariances, actual-law rectangles and flag-dependent modulation and curvatures](hyp:h_directions), [one complete common-presentation owner retaining global and fibre L2-version compatibility](hyp:h_owner), [the quantile level strictly between one half and one](hyp:h_quantile), [positivity of the parametric floor coefficient](hyp:h_floorConstant), [affinity of the score in its regression argument](hyp:h_affine), [zero conditional score moment at every model regression](hyp:h_score). [With the natural law-direction package, complete common-version owner and proper fixed source kernel, the unchanged fitted-class minimax risk has the full product-radius plus inverse-square-root-sample lower bound for all radius orders, with constants before sequences and an eventual positive-sample guarantee](goal). -/
theorem SourceMainMixedBiasNaturalLaw
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat))
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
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
    (h_directions : SourceMainDirectionsWithLaw μ₁ μ₂ μW model Phat Qhat p q
      normG normK χ γClass αClass true false)
    (h_owner : SourceOwnerComplete μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_affine : Assumptions.MixedBiasAffineScore ρ)
    (h_score : ∀ PQ ∈ model, Definitions.ScoreMoment PQ.1 γ ρ)
    : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainMixedBiasToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N))  := by
  have hLowerRiesz := FixedKernelLowerConsumerProposal.fixed_source_riesz_to_lower
    μW model p κ γ α νm νρ m₁ ρ domain h_riesz
  exact SourceLawMainMixedBiasAE
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ)
    h_anchor h_normG h_normK h_normModG h_normModK h_density h_nontrivial h_convex h_slice
    hLowerRiesz h_integrable h_representation h_dominated h_neighborhood h_nuisanceC2
    h_nuisanceBounds h_remainder h_change h_targetC2 h_hessian h_directions h_owner.1
    h_quantile h_floorConstant h_affine h_score

end Papers.GeneralFunctional.RawCommonVersionsProposal

end NaturalMainPart10

section NaturalMainPart11

open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RawCommonVersionsProposal
open MainRateComponents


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
  (r ct L₁ L₂ Lχ₂ Lχ₃ cmin ξ : ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ

/-- Use [the represented anchor laws and their admissible raw slices](hyp:h_anchor), [the training direction-size axioms](hyp:h_normG), [the target direction-size axioms](hyp:h_normK), [the integrable training-density bounded-modulation inequality](hyp:h_normModG), [the integrable target-density bounded-modulation inequality](hyp:h_normModK), [the represented anchor densities and their common positive lower and upper bounds](hyp:h_density), [the order-ten nondegeneracy of the slicing reference](hyp:h_nontrivial), [convexity and integrability of the raw slice class](hyp:h_convex), [the global-to-fibre nuisance-class dependence](hyp:h_slice), [the fixed-kernel score derivative, dense moment-domain and population-L2 Riesz identities](hyp:h_riesz), [absolute integrability of the source moments, Riesz products and cross-law score differences](hyp:h_integrable), [the target identity as an integrable slice integral](hyp:h_representation), [the local integrable envelopes justifying first and mixed differentiation of that slice integral](hyp:h_dominated), [the positive density/path radii and regularity constants](hyp:h_neighborhood), [the first and mixed second nuisance differentiability with linear derivative maps](hyp:h_nuisanceC2), [the uniform first and second nuisance derivative bounds](hyp:h_nuisanceBounds), [the quadratic nuisance Taylor remainder bounds](hyp:h_remainder), [the nuisance first-derivative variation bound](hyp:h_change), [the target first and mixed second path differentiability](hyp:h_targetC2), [the bilinear target Hessian and its variation bound](hyp:h_hessian), [the natural feasible directions, statistical invariances, actual-law rectangles and flag-dependent modulation and curvatures](hyp:h_directions), [one complete common-presentation owner retaining global and fibre L2-version compatibility](hyp:h_owner), [the quantile level strictly between one half and one](hyp:h_quantile), [positivity of the parametric floor coefficient](hyp:h_floorConstant). [With the natural law-direction package, complete common-version owner and proper fixed source kernel, the unchanged fitted-class minimax risk has the full product-radius plus squared-regression-radius plus inverse-square-root-sample lower bound for all radius orders, with constants before sequences and an eventual positive-sample guarantee](goal). -/
theorem SourceMainNaturalLaw
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat))
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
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
    (h_directions : SourceMainDirectionsWithLaw μ₁ μ₂ μW model Phat Qhat p q
      normG normK χ γClass αClass true true)
    (h_owner : SourceOwnerComplete μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N))  := by
  have hLowerRiesz := FixedKernelLowerConsumerProposal.fixed_source_riesz_to_lower
    μW model p κ γ α νm νρ m₁ ρ domain h_riesz
  exact SourceLawMainGeneralAE
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ)
    h_anchor h_normG h_normK h_normModG h_normModK h_density h_nontrivial h_convex h_slice
    hLowerRiesz h_integrable h_representation h_dominated h_neighborhood h_nuisanceC2
    h_nuisanceBounds h_remainder h_change h_targetC2 h_hessian h_directions h_owner.1
    h_quantile h_floorConstant

end Papers.GeneralFunctional.RawCommonVersionsProposal

end NaturalMainPart11


section LawModelMainMixedBias

open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RawCommonVersionsProposal
open MainRateComponents


-- @env: S1
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityTheory.Kernel (Z₁ × Z₂) W)
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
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
  (r ct L₁ L₂ Lχ₂ Lχ₃ cmin ξ : ℝ)

local notation "pChosen" => AdmissibleDensityChoices.training μ₁ μ₂ μW M
local notation "qChosen" => AdmissibleDensityChoices.target μ₁ μ₂
local notation "model" => FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (pChosen P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (pChosen P) (qChosen Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


/-- Assume [the anchor belongs to the feasible law model](hyp:h_anchor), [training and target direction norms](hyp:h_normG,h_normK) with [bounded-modulation inequalities](hyp:h_normModG,h_normModK), [bounded positive anchor densities](hyp:h_density), [a nondegenerate slicing space](hyp:h_nontrivial), and [a convex integrable slice class](hyp:h_convex). Require [conditional slice dependence](hyp:h_slice), [fixed-kernel Riesz and score data](hyp:h_riesz), [absolute integrability of the moment and cross-law score expressions](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [dominating functions for differentiation under that integral](hyp:h_dominated), [positive regularity constants](hyp:h_neighborhood), [twice differentiable nuisances](hyp:h_nuisanceC2) with [bounded derivatives](hyp:h_nuisanceBounds), [quadratic Taylor remainder bounds](hyp:h_remainder) and [controlled derivative changes](hyp:h_change), [a twice differentiable target](hyp:h_targetC2) with [Hessian bounds](hyp:h_hessian), [finite feasible law directions with invariance, modulation and nonzero mixed curvature](hyp:h_directions), and [the original global/fibre L2-version and statistical-selector compatibility](hyp:h_owner). For [a quantile level between one half and one](hyp:h_quantile), [a positive tolerance-floor constant](hyp:h_floorConstant), [an affine score](hyp:h_affine) and [zero score moments throughout the model](hyp:h_score), [positive constants chosen before the tolerance sequences give the eventual full-law minimax lower bound by the tolerance product plus the inverse square root of sample size, for every vanishing pair satisfying the mixed-bias floor](goal). -/
theorem SourceMainMixedBiasLawModel
    (h_anchor : (Phat,Qhat) ∈ model)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (pChosen
      Phat) (qChosen Qhat))
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (pChosen Phat) (qChosen
      Qhat) normG normK r Φ)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen
      Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_directions : SourceMainDirectionsWithLaw μ₁ μ₂ μW model Phat Qhat pChosen qChosen
      normG normK χ γClass αClass true false)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα pChosen qChosen)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_affine : Assumptions.MixedBiasAffineScore ρ)
    (h_score : ∀ PQ ∈ model, Definitions.ScoreMoment PQ.1 γ ρ)
    : ∃ δ : ℝ, 0 < δ ∧ -- @realizes \delta(positive constant before radius sequences)
      ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainMixedBiasToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N))  := by
  have hModel := AdmissibleDensityChoices.selected_model_eq_law_model μ₁ μ₂ μW M coupling
  rw [← hModel] at h_anchor h_slice h_riesz h_integrable h_representation h_dominated h_nuisanceC2 h_nuisanceBounds h_remainder h_change h_targetC2 h_hessian h_directions h_owner h_score ⊢
  have hAnchor := Case1FeasibilityComponents.feasibleModel_selected_admissible
    μ₁ μ₂ μW M pChosen qChosen coupling Phat Qhat h_anchor
  have hLowerRiesz := FixedKernelLowerConsumerProposal.fixed_source_riesz_to_lower
    μW (feasibleModel μ₁ μ₂ μW M pChosen qChosen coupling) pChosen κ γ α νm νρ m₁ ρ domain h_riesz
  exact SourceLawMainMixedBiasAE
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := pChosen) (q := qChosen) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ)
    hAnchor h_normG h_normK h_normModG h_normModK h_density h_nontrivial h_convex h_slice
    hLowerRiesz h_integrable h_representation h_dominated h_neighborhood h_nuisanceC2
    h_nuisanceBounds h_remainder h_change h_targetC2 h_hessian h_directions h_owner
    h_quantile h_floorConstant h_affine h_score

end Papers.GeneralFunctional.RawCommonVersionsProposal

end LawModelMainMixedBias


section LateOwnerIntrinsicCarrierAppend

/-! Checked additive intrinsic-carrier bridges; old definitions and proofs remain available.
The reference measure remains the approved fixed global reference.
Risk transfer holds for the SAME target; no AE-extensionality of arbitrary m1 is asserted. -/

open MeasureTheory
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.LateOwnerSpaceCandidate

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- For [a candidate model](hyp:model), [regression and representer functions](hyp:γ,α), [their fitted estimates](hyp:γhat,αhat), and [two error tolerances](hyp:εγ,εα), [the norm-based fitted class](goal) consists of [candidate pairs in the model](step:1) whose [regression error](step:2) and [representer error](step:3), measured under each candidate's training marginal, stay within the respective tolerances. -/
def normFittedClass
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (γhat αhat : Z → ℝ) (εγ εα : ℝ≥0) :
    Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z) :=
  {PQ | PQ ∈ model ∧
    l2Error (trainingMarginal PQ.1 : Measure Z) γhat (γ PQ.1) ≤ (εγ : ℝ≥0∞) ∧
    l2Error (trainingMarginal PQ.1 : Measure Z) αhat (α PQ.1 PQ.2) ≤ (εα : ℝ≥0∞)}

/-- For [both error tolerances](hyp:εγ,εα), [every candidate satisfying the measurable fitted-class conditions also satisfies the same two norm-error bounds](goal). -/
lemma strict_subset_norm (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (γhat αhat : Z → ℝ) (εγ εα : ℝ≥0) :
    fittedUncertaintyClass model γ α γhat αhat εγ εα ⊆
      normFittedClass model γ α γhat αhat εγ εα := by
  intro PQ h
  exact ⟨h.1,h.2.2.2.2.2⟩

/-- If [the fitted regression](hyp:hγhat), [the fitted representer](hyp:hαhat), and [both selected nuisance functions at every candidate](hyp:hSelected) are measurable, [the measurable fitted class equals the class defined by the two norm-error bounds alone](goal), for [both error tolerances](hyp:εγ,εα). -/
lemma strict_eq_norm_of_measurable
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (γhat αhat : Z → ℝ) (εγ εα : ℝ≥0)
    (hγhat : Measurable γhat) (hαhat : Measurable αhat)
    (hSelected : ∀ P Q, (P,Q) ∈ model → Measurable (γ P) ∧ Measurable (α P Q)) :
    fittedUncertaintyClass model γ α γhat αhat εγ εα =
      normFittedClass model γ α γhat αhat εγ εα := by
  apply Set.Subset.antisymm (strict_subset_norm model γ α γhat αhat εγ εα)
  intro PQ h
  obtain ⟨hγ,hα⟩ := hSelected PQ.1 PQ.2 h.1
  exact ⟨h.1,hγhat,hαhat,hγ,hα,h.2⟩

/-- If [every candidate training marginal is absolutely continuous with respect to the reference measure](hyp:hAC), changing [the fitted regression](hyp:hγhat), [the fitted representer](hyp:hαhat), [candidate regressions](hyp:hγ), and [candidate representers](hyp:hα) on reference-null sets [leaves the entire norm-based fitted class unchanged](goal), for [both error tolerances](hyp:εγ,εα). -/
lemma normFittedClass_congr_ae (μ : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ γ' : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α α' : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (γhat αhat γhat' αhat' : Z → ℝ) (εγ εα : ℝ≥0)
    (hAC : ∀ P Q, (P,Q) ∈ model → (trainingMarginal P : Measure Z) ≪ μ)
    (hγhat : γhat =ᵐ[μ] γhat') (hαhat : αhat =ᵐ[μ] αhat')
    (hγ : ∀ P Q, (P,Q) ∈ model → γ P =ᵐ[μ] γ' P)
    (hα : ∀ P Q, (P,Q) ∈ model → α P Q =ᵐ[μ] α' P Q) :
    normFittedClass model γ α γhat αhat εγ εα =
      normFittedClass model γ' α' γhat' αhat' εγ εα := by
  ext PQ
  constructor
  · intro h
    have hg : (fun z => γhat z - γ PQ.1 z) =ᵐ[(trainingMarginal PQ.1 : Measure Z)]
        (fun z => γhat' z - γ' PQ.1 z) :=
      (hγhat.sub (hγ PQ.1 PQ.2 h.1)).filter_mono (hAC PQ.1 PQ.2 h.1).ae_le
    have ha : (fun z => αhat z - α PQ.1 PQ.2 z) =ᵐ[(trainingMarginal PQ.1 : Measure Z)]
        (fun z => αhat' z - α' PQ.1 PQ.2 z) :=
      (hαhat.sub (hα PQ.1 PQ.2 h.1)).filter_mono (hAC PQ.1 PQ.2 h.1).ae_le
    refine ⟨h.1,?_,?_⟩
    · change eLpNorm _ 2 _ ≤ _
      rw [← eLpNorm_congr_ae hg]
      exact h.2.1
    · change eLpNorm _ 2 _ ≤ _
      rw [← eLpNorm_congr_ae ha]
      exact h.2.2
  · intro h
    have hg : (fun z => γhat z - γ PQ.1 z) =ᵐ[(trainingMarginal PQ.1 : Measure Z)]
        (fun z => γhat' z - γ' PQ.1 z) :=
      (hγhat.sub (hγ PQ.1 PQ.2 h.1)).filter_mono (hAC PQ.1 PQ.2 h.1).ae_le
    have ha : (fun z => αhat z - α PQ.1 PQ.2 z) =ᵐ[(trainingMarginal PQ.1 : Measure Z)]
        (fun z => αhat' z - α' PQ.1 PQ.2 z) :=
      (hαhat.sub (hα PQ.1 PQ.2 h.1)).filter_mono (hAC PQ.1 PQ.2 h.1).ae_le
    refine ⟨h.1,?_,?_⟩
    · change eLpNorm _ 2 _ ≤ _
      rw [eLpNorm_congr_ae hg]
      exact h.2.1
    · change eLpNorm _ 2 _ ≤ _
      rw [eLpNorm_congr_ae ha]
      exact h.2.2

/-- For [a reference measure](hyp:μ), [a candidate model](hyp:model), [regression and representer classes](hyp:γClass,αClass), [their fitted classes](hyp:γhat,αhat), and [error tolerances](hyp:εγ,εα), [the intrinsic fitted class](goal) contains candidates satisfying the two training-marginal error bounds, evaluated using representatives of these square-integrable classes. -/
def classFittedClass (μ : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γClass : ProbabilityMeasure (Z × W) → Lp ℝ 2 μ)
    (αClass : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Lp ℝ 2 μ)
    (γhat αhat : Lp ℝ 2 μ) (εγ εα : ℝ≥0) :
    Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z) :=
  normFittedClass model (fun P => γClass P) (fun P Q => αClass P Q) γhat αhat εγ εα

/-- Under [absolute continuity of every candidate training marginal](hyp:hAC), suppose [the fitted regression](hyp:hγfit), [the fitted representer](hyp:hαfit), [candidate regressions](hyp:hγ), and [candidate representers](hyp:hα) represent their specified square-integrable classes. Then [the intrinsic fitted class equals the norm-based class computed from these functions](goal), for [both error tolerances](hyp:εγ,εα). -/
lemma classFittedClass_eq_raw (μ : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γC : ProbabilityMeasure (Z × W) → Lp ℝ 2 μ)
    (αC : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Lp ℝ 2 μ)
    (γfit αfit : Lp ℝ 2 μ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (γhat αhat : Z → ℝ) (εγ εα : ℝ≥0)
    (hAC : ∀ P Q, (P,Q) ∈ model → (trainingMarginal P : Measure Z) ≪ μ)
    (hγfit : Assumptions.IsSelectedL2Version μ γfit γhat)
    (hαfit : Assumptions.IsSelectedL2Version μ αfit αhat)
    (hγ : ∀ P Q, (P,Q) ∈ model → Assumptions.IsSelectedL2Version μ (γC P) (γ P))
    (hα : ∀ P Q, (P,Q) ∈ model → Assumptions.IsSelectedL2Version μ (αC P Q) (α P Q)) :
    classFittedClass μ model γC αC γfit αfit εγ εα =
      normFittedClass model γ α γhat αhat εγ εα := by
  apply normFittedClass_congr_ae μ model _ _ _ _ _ _ _ _ εγ εα hAC
  · exact (selectedVersion_ae_eq γfit γhat hγfit).symm
  · exact (selectedVersion_ae_eq αfit αhat hαfit).symm
  · intro P Q hPQ
    exact (selectedVersion_ae_eq (γC P) (γ P) (hγ P Q hPQ)).symm
  · intro P Q hPQ
    exact (selectedVersion_ae_eq (αC P Q) (α P Q) (hα P Q hPQ)).symm

/-- For [a positive sample size](hyp:hN), [a quantile level strictly between zero and one](hyp:hξ), and [both error tolerances](hyp:εγ,εα), [the minimax risk over the measurable fitted class is bounded above by the risk over the norm-based fitted class for the same target](goal). -/
lemma strict_risk_le_norm
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (γhat αhat : Z → ℝ) (εγ εα : ℝ≥0)
    (N : ℕ) (hN : 0 < N) (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1) :
    Definitions.CsMinimaxRisk χ N hN ξ hξ (fittedUncertaintyClass model γ α γhat αhat εγ εα) ≤
      Definitions.CsMinimaxRisk χ N hN ξ hξ (normFittedClass model γ α γhat αhat εγ εα) :=
  AnchoringComponents.risk_mono χ N hN ξ hξ _ _
    (strict_subset_norm model γ α γhat αhat εγ εα)

-- keep: Currently unused compatibility/support certificate. Retain the public equality between intrinsic L2 fitted classes and their certified measurable statistical encoding; it records the class/encoding compatibility result without claiming a current proof caller.
/-- For [both error tolerances](hyp:εγ,εα), [using the measurable representatives of the square-integrable classes gives exactly the intrinsic fitted class, including both original training-marginal error bounds](goal). -/
lemma classFittedClass_eq_strict_encoding (μ : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γC : ProbabilityMeasure (Z × W) → Lp ℝ 2 μ)
    (αC : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Lp ℝ 2 μ)
    (γfit αfit : Lp ℝ 2 μ) (εγ εα : ℝ≥0) :
    classFittedClass μ model γC αC γfit αfit εγ εα =
      fittedUncertaintyClass model (fun P => γC P) (fun P Q => αC P Q)
        γfit αfit εγ εα := by
  exact (strict_eq_norm_of_measurable model (fun P => γC P) (fun P Q => αC P Q)
    γfit αfit εγ εα (Lp.stronglyMeasurable γfit).measurable
    (Lp.stronglyMeasurable αfit).measurable
    (fun P Q _ => ⟨(Lp.stronglyMeasurable (γC P)).measurable,
      (Lp.stronglyMeasurable (αC P Q)).measurable⟩)).symm

end Papers.GeneralFunctional.LateOwnerSpaceCandidate

end LateOwnerIntrinsicCarrierAppend

section LateOwnerIntrinsicMainAppend

/-! Checked intrinsic-class Main facades. The full existing owner hypothesis is retained explicitly.
This facade changes only the risk carrier, by proved class inclusion; it is not a weak-owner Main. -/
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RawCommonVersionsProposal
open MainRateComponents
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
  (r ct L₁ L₂ Lχ₂ Lχ₃ cmin ξ : ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ

/-- Assume [an admissible anchor](hyp:h_anchor), [training and target direction norms](hyp:h_normG,h_normK) with [their bounded-modulation inequalities](hyp:h_normModG,h_normModK), [bounded anchor densities](hyp:h_density), [a nontrivial conditioning space](hyp:h_nontrivial), and [a convex slice class](hyp:h_convex). Under [conditional slice dependence](hyp:h_slice), [the fixed-kernel Riesz representation](hyp:h_riesz), [the required expectation integrability](hyp:h_integrable), [the target's slice-integral representation](hyp:h_representation), [differentiation under that integral](hyp:h_dominated), [a regularity neighborhood](hyp:h_neighborhood), [twice differentiable nuisances](hyp:h_nuisanceC2) with [bounded derivatives](hyp:h_nuisanceBounds), [Taylor remainder bounds](hyp:h_remainder) and [controlled first-derivative changes](hyp:h_change), [a twice differentiable target](hyp:h_targetC2) with [Hessian bounds](hyp:h_hessian), [the nonzero law-direction and invariance conditions](hyp:h_directions), and [the complete selected-version representation](hyp:h_owner), fix [a quantile level between one half and one](hyp:h_quantile) and [a positive tolerance-floor constant](hyp:h_floorConstant). Then [there are positive constants such that, for every vanishing pair of tolerance sequences satisfying the prescribed floor, the norm-class minimax risk is eventually bounded below by a constant times the tolerance product, squared regression tolerance, and inverse square root of sample size](goal). -/
theorem SourceMainNaturalLawNorm
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat))
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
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
    (h_directions : SourceMainDirectionsWithLaw μ₁ μ₂ μW model Phat Qhat p q
      normG normK χ γClass αClass true true)
    (h_owner : SourceOwnerComplete μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (LateOwnerSpaceCandidate.normFittedClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  have hStrict := SourceMainNaturalLaw
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (κ := κ) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ)
    h_anchor h_normG h_normK h_normModG h_normModK h_density h_nontrivial h_convex h_slice
    h_riesz h_integrable h_representation h_dominated h_neighborhood h_nuisanceC2
    h_nuisanceBounds h_remainder h_change h_targetC2 h_hessian h_directions h_owner
    h_quantile h_floorConstant
  obtain ⟨δ,hδ,C,hC,hRate⟩ := hStrict
  refine ⟨δ,hδ,C,hC,?_⟩
  intro εγ εα hVanish hFloor
  obtain ⟨N₀,hN₀⟩ := hRate εγ εα hVanish hFloor
  refine ⟨N₀,?_⟩
  intro N hNN hN
  exact (hN₀ N hNN hN).trans
    (LateOwnerSpaceCandidate.strict_risk_le_norm χ model γ α (γ Phat) (α Phat Qhat)
      (εγ N) (εα N) N hN ξ ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩)

-- keep: Currently unused compatibility/support certificate. Retain the owner-anchor equality between strict and norm-defined fitted classes as an explicit compatibility certificate for the earlier raw carrier; no current caller is asserted.
omit [SigmaFinite μW] in
/-- Given [an admissible anchor](hyp:h_anchor) and [the complete selected-version representation](hyp:h_owner), [the measurable and norm-based fitted classes agree for both anchor estimates](goal), at [both error tolerances](hyp:εγ,εα). -/
lemma strict_eq_norm_at_owner_anchor
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_owner : SourceOwnerComplete μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (εγ εα : ℝ≥0) :
    fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) εγ εα =
      LateOwnerSpaceCandidate.normFittedClass model γ α (γ Phat) (α Phat Qhat) εγ εα := by
  have hAnchorMeas := h_owner.1.selected_measurable Phat Qhat h_anchor
  apply LateOwnerSpaceCandidate.strict_eq_norm_of_measurable model γ α _ _ εγ εα
    hAnchorMeas.1 hAnchorMeas.2
  intro P Q hPQ
  exact h_owner.1.selected_measurable P Q
    (Case1FeasibilityComponents.feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling P Q hPQ)

/-- Given [an admissible anchor](hyp:h_anchor) and [the complete selected-version representation](hyp:h_owner), [the intrinsic fitted class agrees with the norm-based class computed from the selected anchor estimates](goal), at [both error tolerances](hyp:εγ,εα). -/
lemma intrinsic_eq_raw_at_owner_anchor
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_owner : SourceOwnerComplete μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (εγ εα : ℝ≥0) :
    LateOwnerSpaceCandidate.classFittedClass (μ₁.prod μ₂) model γClass αClass
      (γClass Phat) (αClass Phat Qhat) εγ εα =
      LateOwnerSpaceCandidate.normFittedClass model γ α (γ Phat) (α Phat Qhat) εγ εα := by
  have hChosen (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
      (hPQ : (P,Q) ∈ model) :=
    Case1FeasibilityComponents.feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling P Q hPQ
  apply LateOwnerSpaceCandidate.classFittedClass_eq_raw (μ₁.prod μ₂) model γClass αClass
    (γClass Phat) (αClass Phat Qhat) γ α (γ Phat) (α Phat Qhat) εγ εα
  · intro P Q hPQ
    have hMarg := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW P (p P)
      (hChosen P Q hPQ).2.1
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  · exact (h_owner.1.raw Phat Qhat (p Phat) (q Qhat) h_anchor).1
  · exact (h_owner.1.raw Phat Qhat (p Phat) (q Qhat) h_anchor).2.1
  · intro P Q hPQ
    exact (h_owner.1.raw P Q (p P) (q Q) (hChosen P Q hPQ)).1
  · intro P Q hPQ
    exact (h_owner.1.raw P Q (p P) (q Q) (hChosen P Q hPQ)).2.1

-- keep: Saved declaration SourceMainNaturalLawClass retained for earlier verified endpoint/API comparison under the explicit old-proof preservation instruction; no current production caller is claimed.
/-- Assume [an admissible anchor](hyp:h_anchor), [training and target direction norms](hyp:h_normG,h_normK) with [their bounded-modulation inequalities](hyp:h_normModG,h_normModK), [bounded anchor densities](hyp:h_density), [a nontrivial conditioning space](hyp:h_nontrivial), and [a convex slice class](hyp:h_convex). Under [conditional slice dependence](hyp:h_slice), [the fixed-kernel Riesz representation](hyp:h_riesz), [the required expectation integrability](hyp:h_integrable), [the target's slice-integral representation](hyp:h_representation), [differentiation under that integral](hyp:h_dominated), [a regularity neighborhood](hyp:h_neighborhood), [twice differentiable nuisances](hyp:h_nuisanceC2) with [bounded derivatives](hyp:h_nuisanceBounds), [Taylor remainder bounds](hyp:h_remainder) and [controlled first-derivative changes](hyp:h_change), [a twice differentiable target](hyp:h_targetC2) with [Hessian bounds](hyp:h_hessian), [the nonzero law-direction and invariance conditions](hyp:h_directions), and [the complete selected-version representation](hyp:h_owner), fix [a quantile level between one half and one](hyp:h_quantile) and [a positive tolerance-floor constant](hyp:h_floorConstant). Then [there are positive constants such that, for every vanishing pair of tolerance sequences satisfying the prescribed floor, the intrinsic-class minimax risk is eventually bounded below by a constant times the tolerance product, squared regression tolerance, and inverse square root of sample size, for the original fixed target](goal). -/
theorem SourceMainNaturalLawClass
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat))
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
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
    (h_directions : SourceMainDirectionsWithLaw μ₁ μ₂ μW model Phat Qhat p q
      normG normK χ γClass αClass true true)
    (h_owner : SourceOwnerComplete μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (LateOwnerSpaceCandidate.classFittedClass (μ₁.prod μ₂) model γClass αClass (γClass Phat) (αClass Phat Qhat) (εγ N) (εα N)) := by
  have hStrict := SourceMainNaturalLawNorm
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (κ := κ) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ)
    h_anchor h_normG h_normK h_normModG h_normModK h_density h_nontrivial h_convex h_slice
    h_riesz h_integrable h_representation h_dominated h_neighborhood h_nuisanceC2
    h_nuisanceBounds h_remainder h_change h_targetC2 h_hessian h_directions h_owner
    h_quantile h_floorConstant
  obtain ⟨δ,hδ,C,hC,hRate⟩ := hStrict
  refine ⟨δ,hδ,C,hC,?_⟩
  intro εγ εα hVanish hFloor
  obtain ⟨N₀,hN₀⟩ := hRate εγ εα hVanish hFloor
  refine ⟨N₀,?_⟩
  intro N hNN hN
  rw [intrinsic_eq_raw_at_owner_anchor (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW)
    (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat)
    (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα)
    (valueγ := valueγ) (valueα := valueα) h_anchor h_owner (εγ N) (εα N)]
  exact hN₀ N hNN hN

end Papers.GeneralFunctional.RawCommonVersionsProposal

end LateOwnerIntrinsicMainAppend
