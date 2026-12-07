module

public import Papers.GeneralFunctional.T1
public import Papers.GeneralFunctional.AEInvariantComponents

/-!
# Law-class invariance proof supplement

Checked proof bodies are retained up to the recorded namespace renames.
This supplement adds results without replacing any existing theorem or gate.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.Assumptions
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  -- @realizes G_0(signed training measure of d0 via directionMeasures)
  -- @realizes K_0(signed target measure of d0 via directionMeasures)
  -- @realizes G_1(signed training measure of d1 via directionMeasures)
  -- @realizes K_1(signed target measure of d1 via directionMeasures)
  -- @realizes H_0(signed training measure of e0 via directionMeasures)
  -- @realizes L_0(signed target measure of e0 via directionMeasures)
  -- @realizes H_1(signed training measure of e1 via directionMeasures)
  -- @realizes L_1(signed target companion of e1)
  -- @realizes G_{\mathrm{LC}}(signed training measure of dc via directionMeasures)
  -- @realizes K_{\mathrm{LC}}(signed target measure of dc via directionMeasures)
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W) (ct : ℝ)


/-- For [the flag requiring modulation closure `modulated` and the flag requiring extra pure curvature `quadratic`](hyp:modulated,quadratic), define [existence of five main raw directions and one common path cap satisfying the main-direction, almost-everywhere nuisance-invariance, two-step feasibility, nonzero mixed-curvature, and parametric-direction conditions, together with modulation when modulated is true and extra pure curvature when quadratic is true](goal). -/
def MainDirectionsWithAE (modulated quadratic : Bool) : Prop :=
  ∃ (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W) (ctMain : ℝ),
    MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀ d₁ e₀ e₁ ctMain ∧
    AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) phat qhat valueγ valueα d₀ e₀ ctMain ∧
    TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat phat qhat d₀ d₁ e₀ e₁ ctMain ∧
    MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁ ∧
    ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG normK χ dc ∧
    (modulated = true → MainModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc) ∧
    (quadratic = true → NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀)


/-- With [`ct'` is positive](hyp:hct'); [`ct'` is at most `ct`](hyp:hct); [a positive ct and finiteness of each of the four named raw directions, each with its own jointly feasible local probability-law path](hyp:hd); [constancy of the regression along d₀ and of the auxiliary along e₀ almost everywhere under the reference covariate measure at each time in the cap, with a separate exceptional set allowed for each time](hyp:hi); [both direction pairs admitting the prescribed common two-step probability-law rectangles after each measurable first-coordinate modulation bounded by one whose modulated signed densities are centered](hyp:hr), [Shrinking ct to the positive smaller cap ct′ preserves the same finite feasible direction tuple, timewise almost-everywhere nuisance invariance and both common two-step feasibility clauses](goal). -/
lemma main_directions_shrink_ae
    (ct' : ℝ) (hct' : 0 < ct') (hct : ct' ≤ ct)
    (hd : MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀ d₁ e₀ e₁ ct)
    (hi : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) phat qhat valueγ valueα d₀ e₀ ct)
    (hr : TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat phat qhat d₀ d₁ e₀ e₁ ct) :
    MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀ d₁ e₀ e₁ ct' ∧
    AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) phat qhat valueγ valueα d₀ e₀ ct' ∧
    TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat phat qhat d₀ d₁ e₀ e₁ ct' := by
  refine ⟨⟨hct', hd.2⟩, ?_, ?_⟩
  · intro t ht
    exact hi t (ht.trans hct)
  · intro ψ hψ hbound
    obtain ⟨hg, he⟩ := hr ψ hψ hbound
    constructor
    · intro hc₀ hc₁ s t hs ht
      exact hg hc₀ hc₁ s t (hs.trans hct) (ht.trans hct)
    · intro hc₀ hc₁ s t hs ht
      exact he hc₀ hc₁ s t (hs.trans hct) (ht.trans hct)


/-- Assume [positivity `0 < upper`](hyp:hupper). Then [There is one tuple of five raw directions with a positive common cap no larger than upper, finite feasible main directions, almost-everywhere nuisance invariance, two centered-modulation rectangles, nonzero target mixed curvatures, and a finite feasible nonzero parametric target derivative; the same tuple also satisfies the modulation and diagonal-curvature properties whenever their flags are true](goal).

The conclusion in notation is `∃ d₀ d₁ e₀ e₁ dc, ∃ ctMain ≤ upper, Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀ d₁ e₀ e₁ ctMain ∧ AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) phat qhat valueγ valueα d₀ e₀ ctMain ∧ Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat phat qhat d₀ d₁ e₀ e₁ ctMain ∧ Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁ ∧ Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG normK χ dc ∧ (modulated = true → Assumptions.MainModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc) ∧ (quadratic = true → Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀)`. -/
lemma main_directions_bounded_radius_ae (modulated quadratic : Bool)
    (h : MainDirectionsWithAE μ₁ μ₂ μW M model Phat Qhat p q phat qhat normG normK χ valueγ valueα
      modulated quadratic) (upper : ℝ) (hupper : 0 < upper) :
    ∃ (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W) (ctMain : ℝ),
      ctMain ≤ upper ∧
      MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀ d₁ e₀ e₁ ctMain ∧
      AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) phat qhat valueγ valueα d₀ e₀ ctMain ∧
      TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat phat qhat d₀ d₁ e₀ e₁ ctMain ∧
      MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁ ∧
      ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG normK χ dc ∧
      (modulated = true → MainModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc) ∧
      (quadratic = true → NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀) := by
  rcases h with ⟨d₀, d₁, e₀, e₁, dc, ctMain, hd, hi, hr, hc, hp, hm, hq⟩
  obtain ⟨hd', hi', hr'⟩ :
      MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀ d₁ e₀ e₁ (min ctMain upper) ∧
      AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) phat qhat valueγ valueα d₀ e₀ (min ctMain upper) ∧
      TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat phat qhat d₀ d₁ e₀ e₁ (min ctMain upper) := by
    apply main_directions_shrink_ae
    · exact lt_min hd.1 hupper
    · exact min_le_left ctMain upper
    · exact hd
    · exact hi
    · exact hr
  exact ⟨d₀, d₁, e₀, e₁, dc, min ctMain upper, min_le_right _ _, hd', hi', hr', hc, hp, hm, hq⟩



end Papers.GeneralFunctional.Assumptions

