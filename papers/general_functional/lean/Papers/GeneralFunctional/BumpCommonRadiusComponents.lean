module
public import Papers.GeneralFunctional.BumpFiniteCoefficientComponents
/-! Common radii for centered bump paths and nuisance invariance. -/

public section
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


/-- [A bounded centered measurable coefficient preserves the regression class when its approximation and regularity budgets have positive margins](goal). Assume [regression versions on every admissible presentation](hyp:hVersionΓ), [auxiliary versions on every admissible presentation](hyp:hVersionΑ) and [the training norm-modulation inequality](hyp:hModG). Assume [the target norm-modulation inequality](hyp:hModK), [centered modulation feasibility at the fixed radius](hyp:hMod) and [one compatible family of density presentations](hyp:hCompat). Assume [finite raw-direction data](hyp:hd), [both local L2 nuisance differentiability conditions](hyp:hC2) and [both uniform nuisance derivative bounds](hyp:hBounds). Assume [domination of the reference by the anchor covariate marginal](hyp:hAC), [a nonnegative first-derivative coefficient](hyp:hL₁) and [measurability of the base coefficient](hyp:hκm). Assume [a nonnegative coefficient budget](hyp:hC), [a nonnegative real density budget](hyp:hN) and [a strict margin for the approximation budget](hyp:hbB). Assume [a strict margin between the inner and outer coefficient budgets](hyp:hBC), [an outer budget within the modulation radius](hyp:hCmod) and [the coefficient-density budget within the regular neighborhood](hyp:hCN). Assume [the base coefficient absolute bound](hyp:hκ), [both centering equalities for the base coefficient](hyp:hκc) and [the first direction-density essential bound](hyp:hG). Assume [the second direction-density essential bound](hyp:hK), [an approximation budget within the invariant interval](hyp:hBct) and [fixed-parameter invariance of the statistical regression class](hyp:hInv). -/
lemma bounded_coefficient_gamma_invariant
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
    (κ : Z₁ → ℝ) (hκm : Measurable κ)
    (b B C N : ℝ) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (hbB : b < B)
    (hBC : B < C) (hCmod : C ≤ rmod) (hCN : C*N ≤ r)
    (hκ : ∀ x, |κ x| ≤ b)
    (hκc : RawCentered μ₁ μ₂ μW (modulateRaw κ d))
    (hG : eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ ENNReal.ofReal N)
    (hK : eLpNorm d.2 ⊤ (μ₁.prod μ₂) ≤ ENNReal.ofReal N)
    (ct : ℝ) (hBct : B ≤ ct)
    (hInv : ∀ t : ℝ, |t| ≤ ct →
      γClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t) = γClass P) :
    γClass (coefficientLaws μ₁ μ₂ μW P Q d κ).1 = γClass P := by
  let A : ℝ := (measureUnivNNReal (μ₁.prod μ₂) ^ (2 : ℝ≥0∞).toReal⁻¹ : ℝ≥0)
  let K := A*L₁*rawDirectionNorm μ₁ μ₂ μW normG normK d
  have hA : 0 ≤ A := NNReal.coe_nonneg _
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg hA hL₁) ENNReal.toReal_nonneg
  refine constant_of_centered_finite_approx μ₁ μ₂ μW d
    (fun φ => γClass (coefficientLaws μ₁ μ₂ μW P Q d φ).1) (γClass P)
    hd.2.1 hd.2.2.2.1 κ hκm b B K hbB hK0 hκ hκc ?_ ?_
  · intro φ hm hFinite hCenter hφ
    exact finite_coefficient_gamma_invariant μ₁ μ₂ μW M model P Q p q phat p0 qhat q0
      d e rmod ct valueγ γClass hVersionΓ hMod hCompat hInv φ hm hFinite
      (fun x => le_min ((hφ x).trans hBct) ((hφ x).trans (hBC.le.trans hCmod))) hCenter
  · intro φ hm hCenter hφ δ hδ hNear
    have hBound := coefficient_lipschitz_between μ₁ μ₂ μW M model P Q p q phat p0 qhat q0
      normG normK d e rmod r L₁ L₂ valueγ valueα γClass αClass
      hVersionΓ hVersionΑ hModG hModK hMod hCompat hd hC2 hBounds hAC hL₁
      κ φ hκm hm B C δ N hC hδ.le hN hBC hCmod hCN
      (fun x => (hκ x).trans hbB.le) hφ hNear hκc hCenter hG hK
    exact hBound.1

end Papers.GeneralFunctional.BumpCommonRadiusComponents


namespace Papers.GeneralFunctional.BumpCommonRadiusComponents
open MeasureTheory Filter
open scoped ENNReal
/-- [One positive coefficient budget lies below both supplied radii and keeps its product with the real density budget within the regularity radius](goal). Assume [a positive modulation radius](hyp:hm), [a positive regularity radius](hyp:hr) and [a positive invariant time cap](hyp:hct). Assume [a nonnegative real density budget](hyp:hN). -/
lemma positive_regular_budget (rmod r ct N : ℝ)
    (hm : 0 < rmod) (hr : 0 < r) (hct : 0 < ct) (hN : 0 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ C ≤ rmod ∧ C ≤ ct ∧ C*N ≤ r := by
  let C := min rmod (min ct (r/(N+1)))
  have hDen : 0 < N+1 := by linarith
  have hC : 0 < C := lt_min hm (lt_min hct (div_pos hr hDen))
  have hCm : C ≤ rmod := min_le_left _ _
  have hCt : C ≤ ct := (min_le_right _ _).trans (min_le_left _ _)
  have hCr : C ≤ r/(N+1) := (min_le_right _ _).trans (min_le_right _ _)
  have hProd := (le_div_iff₀ hDen).mp hCr
  exact ⟨C,hC,hCm,hCt,by nlinarith [hC.le]⟩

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


/-- [One positive radius is chosen before every bounded measurable centered coefficient, and every such coefficient within that radius preserves the regression class](goal). Assume [regression versions on every admissible presentation](hyp:hVersionΓ), [auxiliary versions on every admissible presentation](hyp:hVersionΑ) and [the training norm-modulation inequality](hyp:hModG). Assume [the target norm-modulation inequality](hyp:hModK), [centered modulation feasibility at the fixed radius](hyp:hMod) and [one compatible family of density presentations](hyp:hCompat). Assume [finite raw-direction data](hyp:hd), [both local L2 nuisance differentiability conditions](hyp:hC2) and [both uniform nuisance derivative bounds](hyp:hBounds). Assume [domination of the reference by the anchor covariate marginal](hyp:hAC), [a nonnegative first-derivative coefficient](hyp:hL₁) and [a nonnegative real density budget](hyp:hN). Assume [the first direction-density essential bound](hyp:hG), [the second direction-density essential bound](hyp:hK) and [a positive regularity radius](hyp:hr). Assume [a positive invariant time cap](hyp:hct) and [fixed-parameter invariance of the statistical regression class](hyp:hInv). -/
lemma arbitrary_coefficient_common_radius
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
    (N : ℝ) (hN : 0 ≤ N)
    (hG : eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ ENNReal.ofReal N)
    (hK : eLpNorm d.2 ⊤ (μ₁.prod μ₂) ≤ ENNReal.ofReal N)
    (hr : 0 < r) (ct : ℝ) (hct : 0 < ct)
    (hInv : ∀ t : ℝ, |t| ≤ ct →
      γClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t) = γClass P) :
    ∃ b : ℝ, 0 < b ∧ b ≤ ct ∧ b ≤ rmod ∧
      ∀ κ : Z₁ → ℝ, Measurable κ → (∀ x, |κ x| ≤ b) →
        RawCentered μ₁ μ₂ μW (modulateRaw κ d) →
        γClass (coefficientLaws μ₁ μ₂ μW P Q d κ).1 = γClass P := by
  obtain ⟨C,hC,hCmod,hCct,hCN⟩ := positive_regular_budget rmod r ct N hMod.2.1.1 hr hct hN
  let b := C/4
  let B := C/2
  have hb : 0 < b := by dsimp only [b]; linarith
  have hbB : b < B := by dsimp only [b,B]; linarith
  have hBC : B < C := by dsimp only [B]; linarith
  have hbC : b ≤ C := hbB.le.trans hBC.le
  refine ⟨b,hb,hbC.trans hCct,hbC.trans hCmod,?_⟩
  intro κ hm hκ hc
  exact bounded_coefficient_gamma_invariant μ₁ μ₂ μW M model P Q p q phat p0 qhat q0
    normG normK d e rmod r L₁ L₂ valueγ valueα γClass αClass
    hVersionΓ hVersionΑ hModG hModK hMod hCompat hd hC2 hBounds hAC hL₁
    κ hm b B C N hC.le hN hbB hBC hCmod hCN hκ hc hG hK ct (hBC.le.trans hCct) hInv

end Papers.GeneralFunctional.BumpCommonRadiusComponents


namespace Papers.GeneralFunctional.BumpCommonRadiusComponents
open MeasureTheory Filter
open scoped ENNReal

/-- For [a reference measure](hyp:μ), [a density and coefficient](hyp:g,ψ), and [a real scalar](hyp:s), [Multiplying the coefficient by a real scalar scales the represented signed measure by exactly that scalar](goal). -/
lemma coefficient_density_scale {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (g ψ : X → ℝ) (s : ℝ) :
    μ.withDensityᵥ (fun x => (s*ψ x)*g x) =
      s • μ.withDensityᵥ (fun x => ψ x*g x) := by
  simpa only [mul_assoc] using Case1FeasibilityComponents.density_scale μ (fun x => ψ x*g x) s

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (d : RawDirection (Z₁ × Z₂) W) (ψ : Z₁ → ℝ)

/-- For the fixed references, anchors, raw direction and multiplier, use [a real path parameter](hyp:s). [The unit-parameter coefficient laws for s*psi are exactly the original modulated signed-law paths at parameter s](goal). -/
lemma coefficient_scaled_laws (s : ℝ) :
    coefficientLaws μ₁ μ₂ μW P Q d (fun x => s*ψ x) =
      (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) s,
        signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) s) := by
  apply Prod.ext
  · change signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ
        (fun x => (s*ψ x.1.1)*d.1 x)) 1 = _
    rw [coefficient_density_scale,Case1RiskComponents.signed_path_scale,one_mul]
    rfl
  · change signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ
        (fun x => (s*ψ x.1)*d.2 x)) 1 = _
    rw [coefficient_density_scale,Case1RiskComponents.signed_path_scale,one_mul]
    rfl

/-- [Real scaling of the coefficient preserves both actual signed-measure centering conditions](goal). Assume [centering of the original modulated direction](hyp:hCenter). -/
lemma coefficient_scaled_centered
    (hCenter : RawCentered μ₁ μ₂ μW (modulateRaw ψ d)) (s : ℝ) :
    RawCentered μ₁ μ₂ μW (modulateRaw (fun x => s*ψ x) d) := by
  dsimp only [RawCentered,modulateRaw] at hCenter ⊢
  constructor
  · rw [coefficient_density_scale]
    simp only [smul_apply,smul_eq_mul,hCenter.1,mul_zero]
  · rw [coefficient_density_scale]
    simp only [smul_apply,smul_eq_mul,hCenter.2,mul_zero]

/-- [A zero multiplier leaves both actual probability laws equal to their anchors at every real parameter](goal). Assume [pointwise vanishing of the multiplier](hyp:hZero). -/
lemma zero_modulated_laws (hZero : ∀ x, ψ x = 0) (s : ℝ) :
    (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) s,
      signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) s) = (P,Q) := by
  have hRaw : modulateRaw ψ d = 0 := by
    apply Prod.ext <;> funext x <;> simp [modulateRaw,hZero]
  rw [hRaw]
  simp only [Prod.fst_zero,Prod.snd_zero,withDensityᵥ_zero,Case1FeasibilityComponents.signedPathLaw_zero]

end Papers.GeneralFunctional.BumpCommonRadiusComponents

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


/-- [One positive radius works for every bounded measurable multiplier with the original supremum scaling and centering conditions; the zero multiplier works at every real parameter](goal). Assume [regression versions on every admissible presentation](hyp:hVersionΓ), [auxiliary versions on every admissible presentation](hyp:hVersionΑ) and [the training norm-modulation inequality](hyp:hModG). Assume [the target norm-modulation inequality](hyp:hModK), [centered modulation feasibility at the fixed radius](hyp:hMod) and [one compatible family of density presentations](hyp:hCompat). Assume [finite raw-direction data](hyp:hd), [both local L2 nuisance differentiability conditions](hyp:hC2) and [both uniform nuisance derivative bounds](hyp:hBounds). Assume [domination of the reference by the anchor covariate marginal](hyp:hAC), [a nonnegative first-derivative coefficient](hyp:hL₁) and [a nonnegative real density budget](hyp:hN). Assume [the first direction-density essential bound](hyp:hG), [the second direction-density essential bound](hyp:hK) and [a positive regularity radius](hyp:hr). Assume [a positive invariant time cap](hyp:hct) and [fixed-parameter invariance of the statistical regression class](hyp:hInv). -/
lemma arbitrary_bump_common_radius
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
    (N : ℝ) (hN : 0 ≤ N)
    (hG : eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ ENNReal.ofReal N)
    (hK : eLpNorm d.2 ⊤ (μ₁.prod μ₂) ≤ ENNReal.ofReal N)
    (hr : 0 < r) (ct : ℝ) (hct : 0 < ct)
    (hInv : ∀ t : ℝ, |t| ≤ ct →
      γClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t) = γClass P) :
    ∃ b : ℝ, 0 < b ∧ b ≤ ct ∧ b ≤ rmod ∧
      ∀ ψ : Z₁ → ℝ, Assumptions.BumpInvariantFunction ψ →
        ((∀ x, ψ x = 0) → ∀ s : ℝ,
          γClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) s) = γClass P) ∧
        ((∃ x, ψ x ≠ 0) → RawCentered μ₁ μ₂ μW (modulateRaw ψ d) →
          ∀ s : ℝ, |s| ≤ (sSup (Set.range (fun x => |ψ x|)))⁻¹ * min b rmod →
            γClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) s) = γClass P) := by
  obtain ⟨b,hb,hbct,hbm,hCoeff⟩ := arbitrary_coefficient_common_radius μ₁ μ₂ μW M model P Q
    p q phat p0 qhat q0 normG normK d e rmod r L₁ L₂ valueγ valueα γClass αClass
    hVersionΓ hVersionΑ hModG hModK hMod hCompat hd hC2 hBounds hAC hL₁ N hN hG hK hr ct hct hInv
  refine ⟨b,hb,hbct,hbm,?_⟩
  intro ψ hψ
  constructor
  · intro hZero s
    have h := congrArg Prod.fst (zero_modulated_laws μ₁ μ₂ μW P Q d ψ hZero s)
    change signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) s = P at h
    exact congrArg γClass h
  · intro hNonzero hCenter s hs
    let C := sSup (Set.range (fun x => |ψ x|))
    have hVal (x : Z₁) : |ψ x| ≤ C := le_csSup hψ.2 (Set.mem_range_self x)
    obtain ⟨x,hx⟩ := hNonzero
    have hC : 0 < C := (abs_pos.mpr hx).trans_le (hVal x)
    have hTime : |s| ≤ b/C := by
      simpa only [min_eq_left hbm,div_eq_mul_inv,mul_comm,C] using hs
    have hBudget : |s| * C ≤ b := (le_div_iff₀ hC).mp hTime
    have hκ : ∀ x, |s*ψ x| ≤ b := fun x => by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hVal x) (abs_nonneg s)).trans hBudget
    have hClass := hCoeff (fun x => s*ψ x) (measurable_const.mul hψ.1) hκ
      (coefficient_scaled_centered μ₁ μ₂ μW d ψ hCenter s)
    rw [coefficient_scaled_laws] at hClass
    exact hClass

end Papers.GeneralFunctional.BumpCommonRadiusComponents



namespace Papers.GeneralFunctional.BumpCommonRadiusComponents
open MeasureTheory Filter
open scoped ENNReal

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (d : RawDirection (Z₁ × Z₂) W) (r ct L₁ L₂ b₀ b₁ rmod : ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling

/-- [The original standing source conditions construct one common positive radius for arbitrary bounded measurable centered bumps of the actual law, including the zero multiplier at every parameter](goal). Assume [anchor admissibility](hyp:hAnchor), [the full training direction-norm certificate](hyp:hNormG) and [the full target direction-norm certificate](hyp:hNormK). Assume [the training norm-modulation inequality](hyp:hModG), [the target norm-modulation inequality](hyp:hModK) and [the standing positive anchor density bounds](hyp:hDensity). Assume [convexity and integrability of the slice class](hyp:hConvex), [all-presentation ownership of the nuisance classes](hyp:hOwner) and [finite raw-direction data](hyp:hd). Assume [the original feasible joint perturbation](hyp:hJoint), [centered modulation feasibility at the fixed radius](hyp:hMod) and [a positive regularity radius](hyp:hr). Assume [a positive invariant time cap](hyp:hct), [a nonnegative first-derivative coefficient](hyp:hL₁) and [both local L2 nuisance differentiability conditions](hyp:hC2). Assume [both uniform nuisance derivative bounds](hyp:hBounds) and [fixed-parameter invariance of the statistical regression class](hyp:hInv). -/
lemma source_arbitrary_bump_common_radius
    (hAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q (p P) (q Q))
    (hNormG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hNormK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (hModG : BumpPresentationComponents.Family.NormModulation
      ((μ₁.prod μ₂).prod μW) (fun o => o.1.1) normG)
    (hModK : BumpPresentationComponents.Family.NormModulation (μ₁.prod μ₂) Prod.fst normK)
    (hDensity : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
      P Q (p P) (q Q) b₀ b₁)
    (hConvex : Assumptions.SliceClassConvex μ₂ μW M)
    (hOwner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (hJoint : Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q model P Q
      (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) ((μ₁.prod μ₂).withDensityᵥ d.2))
    (hMod : ModulationAtRadius μ₁ μ₂ μW model P Q d rmod)
    (hr : 0 < r) (hct : 0 < ct) (hL₁ : 0 ≤ L₁)
    (hC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p P) (q Q)
      normG normK r valueγ valueα)
    (hBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model P (p P) (q Q)
      normG normK r valueγ valueα L₁ L₂)
    (hInv : ∀ t : ℝ, |t| ≤ ct →
      γClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t) = γClass P) :
    ∃ b : ℝ, 0 < b ∧ b ≤ ct ∧ b ≤ rmod ∧
      ∀ ψ : Z₁ → ℝ, Assumptions.BumpInvariantFunction ψ →
        ((∀ x, ψ x = 0) → ∀ s : ℝ,
          γClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) s) = γClass P) ∧
        ((∃ x, ψ x ≠ 0) → RawCentered μ₁ μ₂ μW (modulateRaw ψ d) →
          ∀ s : ℝ, |s| ≤ (sSup (Set.range (fun x => |ψ x|)))⁻¹ * min b rmod →
            γClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) s) = γClass P) := by
  have hRef := BumpReferenceComponents.anchor_reference_data (μ₁.prod μ₂) μW P Q
    (p P) (q Q) b₀ b₁ hDensity
  let : IsFiniteMeasure (μ₁.prod μ₂) := hRef.1
  have hBump : Assumptions.BumpModulationClosure μ₁ μ₂ μW p q model P Q d rmod := ⟨hJoint,hMod,hd.2.1,hd.2.2.2.1⟩
  obtain ⟨p0,q0,e,hCompat⟩ := BumpPresentationComponents.Full.full_compatible_presentations
    μ₁ μ₂ μW M hConvex.1 p q coupling P Q d hd.1 hd.2.2.1 hd.2.1 hd.2.2.2.1 hAnchor rmod hBump
  let N := rawDirectionNorm μ₁ μ₂ μW normG normK d+1
  have hBudget := ParametricPathComponents.finite_norm_density_bound ((μ₁.prod μ₂).prod μW)
    (μ₁.prod μ₂) normG normK hNormG hNormK d hd
  have hN : 0 ≤ N := by dsimp only [N,rawDirectionNorm]; positivity
  have hVersionΓ : ∀ U V f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model U V f g →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (γClass U) (rawGamma valueγ f g) :=
    fun U V f g hAd => (hOwner U V f g hAd).1
  have hVersionΑ : ∀ U V f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model U V f g →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (αClass U V) (rawAlpha valueα f g) :=
    fun U V f g hAd => (hOwner U V f g hAd).2.1
  exact arbitrary_bump_common_radius μ₁ μ₂ μW M model P Q p q (p P) p0 (q Q) q0
    normG normK d e rmod r L₁ L₂ valueγ valueα γClass αClass
    hVersionΓ hVersionΑ hModG hModK hBump hCompat hd hC2 hBounds hRef.2 hL₁ N hN
    hBudget.2.1 hBudget.2.2 hr ct hct hInv

end Papers.GeneralFunctional.BumpCommonRadiusComponents
