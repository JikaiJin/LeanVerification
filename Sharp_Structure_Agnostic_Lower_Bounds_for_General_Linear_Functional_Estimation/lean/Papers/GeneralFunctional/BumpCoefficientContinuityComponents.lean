module
public import Papers.GeneralFunctional.BumpCoefficientDerivativeComponents
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.BumpCommonRadiusComponents
open MeasureTheory Filter
open scoped ENNReal
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [IsFiniteMeasure (μ₁.prod μ₂)]
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (phat p0 : (Z₁ × Z₂) × W → ℝ) (qhat q0 : Z₁ × Z₂ → ℝ)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (d e : RawDirection (Z₁ × Z₂) W) (rmod r L₁ L₂ : ℝ)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))


/-- [Both actual nuisance class differences between the coefficient-segment endpoints satisfy the common L2 Lipschitz estimate](goal). Assume [regression versions on every admissible presentation](hyp:hVersionΓ), [auxiliary versions on every admissible presentation](hyp:hVersionΑ) and [the training norm-modulation inequality](hyp:hModG). Assume [the target norm-modulation inequality](hyp:hModK), [centered modulation feasibility at the fixed radius](hyp:hMod) and [one compatible family of density presentations](hyp:hCompat). Assume [finite raw-direction data](hyp:hd), [both local L2 nuisance differentiability conditions](hyp:hC2) and [both uniform nuisance derivative bounds](hyp:hBounds). Assume [domination of the reference by the anchor covariate marginal](hyp:hAC), [a nonnegative first-derivative coefficient](hyp:hL₁) and [measurability of the base coefficient](hyp:hκm). Assume [measurability of the coefficient direction](hyp:hνm), [a nonnegative coefficient budget](hyp:hC) and [a nonnegative coefficient-direction budget](hyp:hD). Assume [a nonnegative real density budget](hyp:hN), [a strict margin between the inner and outer coefficient budgets](hyp:hBC) and [an outer budget within the modulation radius](hyp:hCmod). Assume [the coefficient-density budget within the regular neighborhood](hyp:hCN), [the base coefficient absolute bound](hyp:hκ) and [the coefficient-direction absolute bound](hyp:hν). Assume [both centering equalities for the base coefficient](hyp:hκc), [both centering equalities for the coefficient direction](hyp:hνc) and [the first direction-density essential bound](hyp:hG). Assume [the second direction-density essential bound](hyp:hK) and [the coefficient bound throughout the unit interpolation segment](hyp:hSegment). -/
lemma coefficient_segment_lipschitz
    (hVersionΓ : ∀ U V f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model U V f g →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (γClass U) (rawGamma valueγ f g))
    (hVersionΑ : ∀ U V f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model U V f g →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (αClass U V) (rawAlpha valueα f g))
    (hModG : BumpPresentationComponents.Family.NormModulation
      ((μ₁.prod μ₂).prod μW) (fun o => o.1.1) normG)
    (hModK : BumpPresentationComponents.Family.NormModulation (μ₁.prod μ₂) Prod.fst normK)
    (hMod : Assumptions.BumpModulationClosure μ₁ μ₂ μW p q model P Q d rmod)
    (hCompat : BumpPresentationComponents.Full.IsCompatibleBumpPresentation
      μ₁ μ₂ μW M model P Q phat qhat d rmod p0 q0 e)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (hC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model phat qhat
      normG normK r valueγ valueα)
    (hBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model P phat qhat
      normG normK r valueγ valueα L₁ L₂)
    (hAC : (μ₁.prod μ₂) ≪ (trainingMarginal P : Measure (Z₁ × Z₂)))
    (hL₁ : 0 ≤ L₁)
    (κ ν : Z₁ → ℝ) (hκm : Measurable κ) (hνm : Measurable ν)
    (B C D N : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hN : 0 ≤ N)
    (hBC : B < C) (hCmod : C ≤ rmod) (hCN : C*N ≤ r)
    (hκ : ∀ x, |κ x| ≤ B) (hν : ∀ x, |ν x| ≤ D)
    (hκc : RawCentered μ₁ μ₂ μW (modulateRaw κ d))
    (hνc : RawCentered μ₁ μ₂ μW (modulateRaw ν d))
    (hG : eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ ENNReal.ofReal N)
    (hK : eLpNorm d.2 ⊤ (μ₁.prod μ₂) ≤ ENNReal.ofReal N)
    (hSegment : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, |κ x+t*ν x| ≤ B) :
    let A : ℝ := (measureUnivNNReal (μ₁.prod μ₂) ^ (2 : ℝ≥0∞).toReal⁻¹ : ℝ≥0)
    ‖γClass (coefficientLaws μ₁ μ₂ μW P Q d (fun x => κ x+ν x)).1 -
        γClass (coefficientLaws μ₁ μ₂ μW P Q d κ).1‖ ≤
      (A*L₁*rawDirectionNorm μ₁ μ₂ μW normG normK d)*D ∧
    ‖αClass (coefficientLaws μ₁ μ₂ μW P Q d (fun x => κ x+ν x)).1
        (coefficientLaws μ₁ μ₂ μW P Q d (fun x => κ x+ν x)).2 -
        αClass (coefficientLaws μ₁ μ₂ μW P Q d κ).1
          (coefficientLaws μ₁ μ₂ μW P Q d κ).2‖ ≤
      (A*L₁*rawDirectionNorm μ₁ μ₂ μW normG normK d)*D := by
  have hTable := coefficient_segment_derivatives μ₁ μ₂ μW M model P Q p q phat p0 qhat q0
    normG normK d e rmod r L₁ L₂ valueγ valueα γClass αClass
    hVersionΓ hVersionΑ hModG hModK hMod hCompat hd hC2 hBounds hAC hL₁
    κ ν hκm hνm B C D N hC hD hN hBC hCmod hCN hκ hν hκc hνc hG hK hSegment
  have hΓ := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hTable t ht).1.hasDerivWithinAt)
    (fun t ht => (hTable t (Set.Ico_subset_Icc_self ht)).2.2.1)
  have hΑ := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hTable t ht).2.1.hasDerivWithinAt)
    (fun t ht => (hTable t (Set.Ico_subset_Icc_self ht)).2.2.2)
  exact ⟨by simpa only [zero_mul,one_mul,add_zero] using hΓ,
    by simpa only [zero_mul,one_mul,add_zero] using hΑ⟩

end Papers.GeneralFunctional.BumpCommonRadiusComponents

namespace Papers.GeneralFunctional.BumpCommonRadiusComponents
open MeasureTheory Filter
open scoped ENNReal
/-- [The real convex segment between two coefficients with absolute bound B retains that same bound at every parameter in the unit interval](goal). Assume [the base coefficient absolute bound](hyp:hκ) and [the comparison coefficient absolute bound](hyp:hφ). -/
lemma coefficient_convex_segment_bound {X : Type*} (κ φ : X → ℝ) (B : ℝ)
    (hκ : ∀ x, |κ x| ≤ B) (hφ : ∀ x, |φ x| ≤ B) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, |κ x+t*(φ x-κ x)| ≤ B := by
  intro t ht x
  have h0 : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  calc
    |κ x+t*(φ x-κ x)| = |(1-t)*κ x+t*φ x| := by congr 1; ring
    _ ≤ |(1-t)*κ x|+|t*φ x| := abs_add_le _ _
    _ = (1-t)*|κ x|+t*|φ x| := by
      rw [abs_mul,abs_mul,abs_of_nonneg h0,abs_of_nonneg ht.1]
    _ ≤ (1-t)*B+t*B := add_le_add (mul_le_mul_of_nonneg_left (hκ x) h0)
      (mul_le_mul_of_nonneg_left (hφ x) ht.1)
    _ = B := by ring

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [IsFiniteMeasure (μ₁.prod μ₂)]
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (phat p0 : (Z₁ × Z₂) × W → ℝ) (qhat q0 : Z₁ × Z₂ → ℝ)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (d e : RawDirection (Z₁ × Z₂) W) (rmod r L₁ L₂ : ℝ)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))


/-- [Both regression and auxiliary class differences are bounded by the uniform coefficient difference times the common derivative-norm coefficient](goal). Assume [regression versions on every admissible presentation](hyp:hVersionΓ), [auxiliary versions on every admissible presentation](hyp:hVersionΑ) and [the training norm-modulation inequality](hyp:hModG). Assume [the target norm-modulation inequality](hyp:hModK), [centered modulation feasibility at the fixed radius](hyp:hMod) and [one compatible family of density presentations](hyp:hCompat). Assume [finite raw-direction data](hyp:hd), [both local L2 nuisance differentiability conditions](hyp:hC2) and [both uniform nuisance derivative bounds](hyp:hBounds). Assume [domination of the reference by the anchor covariate marginal](hyp:hAC), [a nonnegative first-derivative coefficient](hyp:hL₁) and [measurability of the base coefficient](hyp:hκm). Assume [measurability of the comparison coefficient](hyp:hφm), [a nonnegative coefficient budget](hyp:hC) and [a nonnegative coefficient-direction budget](hyp:hD). Assume [a nonnegative real density budget](hyp:hN), [a strict margin between the inner and outer coefficient budgets](hyp:hBC) and [an outer budget within the modulation radius](hyp:hCmod). Assume [the coefficient-density budget within the regular neighborhood](hyp:hCN), [the base coefficient absolute bound](hyp:hκ) and [the comparison coefficient absolute bound](hyp:hφ). Assume [a uniform bound on the coefficient difference](hyp:hDiff), [both centering equalities for the base coefficient](hyp:hκc) and [both centering equalities for the comparison coefficient](hyp:hφc). Assume [the first direction-density essential bound](hyp:hG) and [the second direction-density essential bound](hyp:hK). -/
lemma coefficient_lipschitz_between
    (hVersionΓ : ∀ U V f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model U V f g →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (γClass U) (rawGamma valueγ f g))
    (hVersionΑ : ∀ U V f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model U V f g →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (αClass U V) (rawAlpha valueα f g))
    (hModG : BumpPresentationComponents.Family.NormModulation
      ((μ₁.prod μ₂).prod μW) (fun o => o.1.1) normG)
    (hModK : BumpPresentationComponents.Family.NormModulation (μ₁.prod μ₂) Prod.fst normK)
    (hMod : Assumptions.BumpModulationClosure μ₁ μ₂ μW p q model P Q d rmod)
    (hCompat : BumpPresentationComponents.Full.IsCompatibleBumpPresentation
      μ₁ μ₂ μW M model P Q phat qhat d rmod p0 q0 e)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (hC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model phat qhat
      normG normK r valueγ valueα)
    (hBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model P phat qhat
      normG normK r valueγ valueα L₁ L₂)
    (hAC : (μ₁.prod μ₂) ≪ (trainingMarginal P : Measure (Z₁ × Z₂)))
    (hL₁ : 0 ≤ L₁)
    (κ φ : Z₁ → ℝ) (hκm : Measurable κ) (hφm : Measurable φ)
    (B C D N : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hN : 0 ≤ N)
    (hBC : B < C) (hCmod : C ≤ rmod) (hCN : C*N ≤ r)
    (hκ : ∀ x, |κ x| ≤ B) (hφ : ∀ x, |φ x| ≤ B)
    (hDiff : ∀ x, |φ x-κ x| ≤ D)
    (hκc : RawCentered μ₁ μ₂ μW (modulateRaw κ d))
    (hφc : RawCentered μ₁ μ₂ μW (modulateRaw φ d))
    (hG : eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ ENNReal.ofReal N)
    (hK : eLpNorm d.2 ⊤ (μ₁.prod μ₂) ≤ ENNReal.ofReal N) :
    let A : ℝ := (measureUnivNNReal (μ₁.prod μ₂) ^ (2 : ℝ≥0∞).toReal⁻¹ : ℝ≥0)
    ‖γClass (coefficientLaws μ₁ μ₂ μW P Q d φ).1 -
        γClass (coefficientLaws μ₁ μ₂ μW P Q d κ).1‖ ≤
      (A*L₁*rawDirectionNorm μ₁ μ₂ μW normG normK d)*D ∧
    ‖αClass (coefficientLaws μ₁ μ₂ μW P Q d φ).1 (coefficientLaws μ₁ μ₂ μW P Q d φ).2 -
        αClass (coefficientLaws μ₁ μ₂ μW P Q d κ).1
          (coefficientLaws μ₁ μ₂ μW P Q d κ).2‖ ≤
      (A*L₁*rawDirectionNorm μ₁ μ₂ μW normG normK d)*D := by
  let ν := fun x => φ x-κ x
  have hνm : Measurable ν := hφm.sub hκm
  have hν : ∀ x, |ν x| ≤ D := hDiff
  have hνc : RawCentered μ₁ μ₂ μW (modulateRaw ν d) := by
    have h := coefficient_centered_add μ₁ μ₂ μW d hd.2.1 hd.2.2.2.1 φ κ hφm hκm
      B B hφ hκ hφc hκc (-1)
    simpa only [neg_one_mul,sub_eq_add_neg,ν] using h
  have hSegment : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, |κ x+t*ν x| ≤ B :=
    coefficient_convex_segment_bound κ φ B hκ hφ
  have h := coefficient_segment_lipschitz μ₁ μ₂ μW M model P Q p q phat p0 qhat q0
    normG normK d e rmod r L₁ L₂ valueγ valueα γClass αClass
    hVersionΓ hVersionΑ hModG hModK hMod hCompat hd hC2 hBounds hAC hL₁
    κ ν hκm hνm B C D N hC hD hN hBC hCmod hCN hκ hν hκc hνc hG hK hSegment
  have hEnd : (fun x => κ x+ν x) = φ := by
    funext x
    dsimp only [ν]
    ring
  rw [hEnd] at h
  exact h

end Papers.GeneralFunctional.BumpCommonRadiusComponents
