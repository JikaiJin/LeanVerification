module
public import Papers.GeneralFunctional.BumpCoefficientRegularityComponents
/-! Derivative identities for compatible bump coefficient paths. -/

public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.BumpCommonRadiusComponents
open MeasureTheory Filter
open scoped ENNReal

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (phat p0 : (Z₁ × Z₂) × W → ℝ) (qhat q0 : Z₁ × Z₂ → ℝ)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (d e : RawDirection (Z₁ × Z₂) W) (rmod r : ℝ)
  (η : (((Z₁ × Z₂) × W) → ℝ) → (Z₁ × Z₂ → ℝ) → Z₁ × Z₂ → ℝ)
  (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
    Lp ℝ 2 (μ₁.prod μ₂))

/-- [The actual coefficient-law nuisance curve has its genuine L2 derivative at zero, given by the compatible raw statistical derivative](goal). Assume [selected-version agreement on every admissible density presentation](hyp:hVersion), [centered modulation feasibility at the fixed radius](hyp:hMod) and [one compatible family of density presentations](hyp:hCompat). Assume [integrability of the training direction density](hyp:hg), [integrability of the target direction density](hyp:hk) and [measurability of the base coefficient](hyp:hκm). Assume [measurability of the coefficient direction](hyp:hνm), [a nonnegative coefficient-direction budget](hyp:hD) and [a strict margin inside the modulation radius](hyp:hB). Assume [the base coefficient absolute bound](hyp:hκ), [the coefficient-direction absolute bound](hyp:hν) and [both centering equalities for the base coefficient](hyp:hκc). Assume [both centering equalities for the coefficient direction](hyp:hνc), [a two-sided local regular direction](hyp:hLocal) and [L2 twice-directional regularity of the compatible raw nuisance map](hyp:hRaw). -/
lemma coefficient_curve_hasDerivAt
    (hVersion : ∀ U V f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model U V f g →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (ηClass U V) (η f g))
    (hMod : Assumptions.BumpModulationClosure μ₁ μ₂ μW p q model P Q d rmod)
    (hCompat : BumpPresentationComponents.Full.IsCompatibleBumpPresentation
      μ₁ μ₂ μW M model P Q phat qhat d rmod p0 q0 e)
    (hg : Integrable d.1 ((μ₁.prod μ₂).prod μW))
    (hk : Integrable d.2 (μ₁.prod μ₂))
    (κ ν : Z₁ → ℝ) (hκm : Measurable κ) (hνm : Measurable ν)
    (B D : ℝ) (hD : 0 ≤ D) (hB : B < rmod)
    (hκ : ∀ x, |κ x| ≤ B) (hν : ∀ x, |ν x| ≤ D)
    (hκc : RawCentered μ₁ μ₂ μW (modulateRaw κ d))
    (hνc : RawCentered μ₁ μ₂ μW (modulateRaw ν d))
    (hLocal : let R := coefficientLaws μ₁ μ₂ μW P Q d κ
      LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r R.1 R.2
        (Definitions.affineDensity p0 (modulateRaw κ e).1 1)
        (Definitions.affineDensity q0 (modulateRaw κ e).2 1) (modulateRaw ν e))
    (hRaw : let R := coefficientLaws μ₁ μ₂ μW P Q d κ
      let pk := Definitions.affineDensity p0 (modulateRaw κ e).1 1
      let qk := Definitions.affineDensity q0 (modulateRaw κ e).2 1
      RawC2At (μ₁.prod μ₂) η pk qk
        {u | LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r R.1 R.2 pk qk u}
        (RegularRectangle μ₁ μ₂ μW M model phat qhat r R.1 R.2 pk qk)) :
    HasDerivAt (fun t =>
      ηClass (coefficientLaws μ₁ μ₂ μW P Q d (fun x => κ x+t*ν x)).1
        (coefficientLaws μ₁ μ₂ μW P Q d (fun x => κ x+t*ν x)).2)
      (nuisanceFirst (μ₁.prod μ₂) η
        (Definitions.affineDensity p0 (modulateRaw κ e).1 1)
        (Definitions.affineDensity q0 (modulateRaw κ e).2 1) (modulateRaw ν e)) 0 := by
  let R := coefficientLaws μ₁ μ₂ μW P Q d κ
  let pk := Definitions.affineDensity p0 (modulateRaw κ e).1 1
  let qk := Definitions.affineDensity q0 (modulateRaw κ e).2 1
  have hRawD := (hRaw.2.1 (modulateRaw ν e) hLocal).2
  obtain ⟨a,ha,hSegment⟩ := hLocal.2
  have hLawD := (BumpLawComponents.Bridge.admitted_hasDerivAt_iff μ₁ μ₂ μW M model
    η ηClass hVersion phat qhat r R.1 R.2 pk qk (modulateRaw ν e) a ha hSegment _).mp hRawD
  have hGE : ((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ν e).1 =
      ((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ν d).1 := by
    apply WithDensityᵥEq.congr_ae
    filter_upwards [hCompat.2.2.1] with x hx
    change ν x.1.1 * e.1 x = ν x.1.1 * d.1 x
    rw [hx]
  have hKE : (μ₁.prod μ₂).withDensityᵥ (modulateRaw ν e).2 =
      (μ₁.prod μ₂).withDensityᵥ (modulateRaw ν d).2 := by
    apply WithDensityᵥEq.congr_ae
    filter_upwards [hCompat.2.2.2.1] with x hx
    change ν x.1 * e.2 x = ν x.1 * d.2 x
    rw [hx]
  obtain ⟨δ,hδ,hBudget⟩ := coefficient_budget_neighborhood κ ν B D rmod hD hB hκ hν
  have hEq : (fun t => ηClass
      (signedPathLaw R.1 (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ν e).1) t)
      (signedPathLaw R.2 ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ν e).2) t)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => ηClass (coefficientLaws μ₁ μ₂ μW P Q d (fun x => κ x+t*ν x)).1
        (coefficientLaws μ₁ μ₂ μW P Q d (fun x => κ x+t*ν x)).2) := by
    filter_upwards [Ioo_mem_nhds (show -δ < (0 : ℝ) by linarith) hδ] with t ht
    have hLaws := shifted_coefficient_laws μ₁ μ₂ μW M model P Q p q phat p0 qhat q0
      d e rmod hMod hCompat hg hk κ ν hκm hνm D
      (fun x => (hκ x).trans hB.le) hν hκc hνc t (fun x => (hBudget t (abs_lt.mpr ht).le x).le)
    rw [← hGE,← hKE] at hLaws
    rw [hLaws.1,hLaws.2]
  exact hEq.hasDerivAt_iff.mp hLawD

/-- [Both nuisance first-derivative L2 norms satisfy the same quantitative bound from the source derivative constant and direction budget](goal). Assume [a nonnegative first-derivative coefficient](hyp:hL₁), [both uniform nuisance derivative bounds](hyp:hBounds) and [domination of the reference by the anchor covariate marginal](hyp:hAC). Assume [admissibility and both regular density-distance bounds](hyp:hBase), [a two-sided local regular direction](hyp:hLocal) and [the quantitative raw-direction norm budget](hyp:hBudget). -/
lemma uniform_first_norm_bounds
    [IsFiniteMeasure (μ₁.prod μ₂)]
    (Phat U : ProbabilityMeasure ((Z₁ × Z₂) × W)) (V : ProbabilityMeasure (Z₁ × Z₂))
    (pu : (Z₁ × Z₂) × W → ℝ) (qv : Z₁ × Z₂ → ℝ)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (L₁ L₂ D B : ℝ) (hL₁ : 0 ≤ L₁)
    (hBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat phat qhat
      normG normK r valueγ valueα L₁ L₂)
    (hAC : (μ₁.prod μ₂) ≪ (trainingMarginal Phat : Measure (Z₁ × Z₂)))
    (hBase : RegularBase μ₁ μ₂ μW M model phat qhat r U V pu qv)
    (u : RawDirection (Z₁ × Z₂) W)
    (hLocal : LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r U V pu qv u)
    (hBudget : rawDirectionNorm μ₁ μ₂ μW normG normK u ≤ D * B) :
    let A : ℝ := (measureUnivNNReal (μ₁.prod μ₂) ^ (2 : ℝ≥0∞).toReal⁻¹ : ℝ≥0)
    ‖nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) pu qv u‖ ≤ (A*L₁*B)*D ∧
      ‖nuisanceFirst (μ₁.prod μ₂) (rawAlpha valueα) pu qv u‖ ≤ (A*L₁*B)*D := by
  let A : ℝ := (measureUnivNNReal (μ₁.prod μ₂) ^ (2 : ℝ≥0∞).toReal⁻¹ : ℝ≥0)
  have hA : 0 ≤ A := NNReal.coe_nonneg _
  have hBound := (hBounds U V pu qv hBase).1 u hLocal
  have hC : 0 ≤ L₁ * rawDirectionNorm μ₁ μ₂ μW normG normK u :=
    mul_nonneg hL₁ ENNReal.toReal_nonneg
  have hΓ := BumpReferenceComponents.essential_bound_to_reference (μ₁.prod μ₂)
    (trainingMarginal Phat : Measure (Z₁ × Z₂)) hAC
    (l2First (μ₁.prod μ₂) (rawGamma valueγ) pu qv u) _ hC ((le_add_right le_rfl).trans hBound)
  have hΑ := BumpReferenceComponents.essential_bound_to_reference (μ₁.prod μ₂)
    (trainingMarginal Phat : Measure (Z₁ × Z₂)) hAC
    (l2First (μ₁.prod μ₂) (rawAlpha valueα) pu qv u) _ hC ((le_add_left le_rfl).trans hBound)
  have hScalar : A * (L₁ * rawDirectionNorm μ₁ μ₂ μW normG normK u) ≤ (A*L₁*B)*D := by
    calc
      _ ≤ A * (L₁ * (D*B)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hBudget hL₁) hA
      _ = _ := by ring
  exact ⟨(Lp.norm_le_of_ae_bound hC hΓ).trans hScalar,
    (Lp.norm_le_of_ae_bound hC hΑ).trans hScalar⟩

end Papers.GeneralFunctional.BumpCommonRadiusComponents


namespace Papers.GeneralFunctional.BumpCommonRadiusComponents
open MeasureTheory Filter
open scoped ENNReal

/-- [A derivative at zero for the translated Banach-valued curve is the derivative of the original curve at the translation point](goal). Assume [the genuine derivative of the translated curve](hyp:h). -/
lemma hasDerivAt_of_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E) (v : E) (t : ℝ)
    (h : HasDerivAt (fun s => F (t+s)) v 0) : HasDerivAt F v t := by
  have h0 : HasDerivAt (fun s => F (t+s)) v (t-t) := by simpa using h
  have hout := h0.comp_sub_const t t
  have hEq : (fun x => F (t+(x-t))) = F := by
    funext x
    congr 1
    ring
  change HasDerivAt (fun x => F (t+(x-t))) v t at hout
  rwa [hEq] at hout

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

/-- [Both actual nuisance class curves have genuine derivatives throughout the unit coefficient segment with common uniform norm estimates](goal). Assume [regression versions on every admissible presentation](hyp:hVersionΓ), [auxiliary versions on every admissible presentation](hyp:hVersionΑ) and [the training norm-modulation inequality](hyp:hModG). Assume [the target norm-modulation inequality](hyp:hModK), [centered modulation feasibility at the fixed radius](hyp:hMod) and [one compatible family of density presentations](hyp:hCompat). Assume [finite raw-direction data](hyp:hd), [both local L2 nuisance differentiability conditions](hyp:hC2) and [both uniform nuisance derivative bounds](hyp:hBounds). Assume [domination of the reference by the anchor covariate marginal](hyp:hAC), [a nonnegative first-derivative coefficient](hyp:hL₁) and [measurability of the base coefficient](hyp:hκm). Assume [measurability of the coefficient direction](hyp:hνm), [a nonnegative coefficient budget](hyp:hC) and [a nonnegative coefficient-direction budget](hyp:hD). Assume [a nonnegative real density budget](hyp:hN), [a strict margin between the inner and outer coefficient budgets](hyp:hBC) and [an outer budget within the modulation radius](hyp:hCmod). Assume [the coefficient-density budget within the regular neighborhood](hyp:hCN), [the base coefficient absolute bound](hyp:hκ) and [the coefficient-direction absolute bound](hyp:hν). Assume [both centering equalities for the base coefficient](hyp:hκc), [both centering equalities for the coefficient direction](hyp:hνc) and [the first direction-density essential bound](hyp:hG). Assume [the second direction-density essential bound](hyp:hK) and [the coefficient bound throughout the unit interpolation segment](hyp:hSegment). -/
lemma coefficient_segment_derivatives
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
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let τ := fun x => κ x+t*ν x
      let vΓ := nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ)
        (Definitions.affineDensity p0 (modulateRaw τ e).1 1)
        (Definitions.affineDensity q0 (modulateRaw τ e).2 1) (modulateRaw ν e)
      let vΑ := nuisanceFirst (μ₁.prod μ₂) (rawAlpha valueα)
        (Definitions.affineDensity p0 (modulateRaw τ e).1 1)
        (Definitions.affineDensity q0 (modulateRaw τ e).2 1) (modulateRaw ν e)
      HasDerivAt (fun s => γClass (coefficientLaws μ₁ μ₂ μW P Q d (fun x => κ x+s*ν x)).1) vΓ t ∧
      HasDerivAt (fun s => αClass
        (coefficientLaws μ₁ μ₂ μW P Q d (fun x => κ x+s*ν x)).1
        (coefficientLaws μ₁ μ₂ μW P Q d (fun x => κ x+s*ν x)).2) vΑ t ∧
      ‖vΓ‖ ≤ (A*L₁*rawDirectionNorm μ₁ μ₂ μW normG normK d)*D ∧
      ‖vΑ‖ ≤ (A*L₁*rawDirectionNorm μ₁ μ₂ μW normG normK d)*D := by
  have hE := compatible_direction_data μ₁ μ₂ μW M model P Q phat p0 qhat q0 normG normK
    d e rmod hMod.2.1.1 hCompat hd
  have hνData := BumpPresentationComponents.Family.finite_modulation_norm_data μ₁ μ₂ μW
    normG normK hModG hModK e hE.1 ν hνm D hD hν
  have hNormE : rawDirectionNorm μ₁ μ₂ μW normG normK e =
      rawDirectionNorm μ₁ μ₂ μW normG normK d := by
    simp only [rawDirectionNorm,hE.2.1,hE.2.2]
  have hνNorm : rawDirectionNorm μ₁ μ₂ μW normG normK (modulateRaw ν e) ≤
      D * rawDirectionNorm μ₁ μ₂ μW normG normK d := by
    simpa only [hNormE] using hνData.2
  dsimp only
  intro t ht
  let τ := fun x => κ x+t*ν x
  let U := coefficientLaws μ₁ μ₂ μW P Q d τ
  let pu := Definitions.affineDensity p0 (modulateRaw τ e).1 1
  let qv := Definitions.affineDensity q0 (modulateRaw τ e).2 1
  have hτm : Measurable τ := hκm.add (measurable_const.mul hνm)
  have hτ : ∀ x, |τ x| ≤ B := hSegment t ht
  have hτc := coefficient_centered_add μ₁ μ₂ μW d hd.2.1 hd.2.2.2.1 κ ν hκm hνm
    B D hκ hν hκc hνc t
  have hBase := coefficient_regular_base μ₁ μ₂ μW M model P Q p q phat p0 qhat q0 d e rmod
    hMod hCompat τ hτm C N r hC hN hCmod hCN (fun x => (hτ x).trans hBC.le) hτc hG hK
  have hLocal := shifted_local_direction μ₁ μ₂ μW M model P Q p q phat p0 qhat q0
    normG normK d e rmod hModG hModK hMod hCompat hd τ ν hτm hνm B C D N r
    hC hD hN hBC hCmod hCN hτ hν hτc hνc hG hK
  have hRaw := hC2 U.1 U.2 pu qv hBase
  have hΓD := coefficient_curve_hasDerivAt μ₁ μ₂ μW M model P Q p q phat p0 qhat q0
    normG normK d e rmod r (rawGamma valueγ) (fun U _ => γClass U)
    hVersionΓ hMod hCompat hd.2.1 hd.2.2.2.1 τ ν hτm hνm B D hD
    (hBC.trans_le hCmod) hτ hν hτc hνc hLocal hRaw.1
  have hΑD := coefficient_curve_hasDerivAt μ₁ μ₂ μW M model P Q p q phat p0 qhat q0
    normG normK d e rmod r (rawAlpha valueα) αClass
    hVersionΑ hMod hCompat hd.2.1 hd.2.2.2.1 τ ν hτm hνm B D hD
    (hBC.trans_le hCmod) hτ hν hτc hνc hLocal hRaw.2
  have hArg (s : ℝ) : (fun x => τ x+s*ν x) = (fun x => κ x+(t+s)*ν x) := by
    funext x
    dsimp only [τ]
    ring
  have hΓEq : (fun s => γClass (coefficientLaws μ₁ μ₂ μW P Q d (fun x => τ x+s*ν x)).1) =
      (fun s => γClass (coefficientLaws μ₁ μ₂ μW P Q d (fun x => κ x+(t+s)*ν x)).1) := by
    funext s
    rw [hArg s]
  have hΑEq : (fun s => αClass (coefficientLaws μ₁ μ₂ μW P Q d (fun x => τ x+s*ν x)).1
      (coefficientLaws μ₁ μ₂ μW P Q d (fun x => τ x+s*ν x)).2) =
      (fun s => αClass (coefficientLaws μ₁ μ₂ μW P Q d (fun x => κ x+(t+s)*ν x)).1
        (coefficientLaws μ₁ μ₂ μW P Q d (fun x => κ x+(t+s)*ν x)).2) := by
    funext s
    rw [hArg s]
  rw [hΓEq] at hΓD
  rw [hΑEq] at hΑD
  refine ⟨hasDerivAt_of_shift _ _ t hΓD,hasDerivAt_of_shift _ _ t hΑD,?_⟩
  exact uniform_first_norm_bounds
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (model := model)
    (phat := phat) (qhat := qhat) (normG := normG) (normK := normK) (r := r)
    (Phat := P) (U := U.1) (V := U.2) (pu := pu) (qv := qv)
    (valueγ := valueγ) (valueα := valueα) (L₁ := L₁) (L₂ := L₂)
    (D := D) (B := rawDirectionNorm μ₁ μ₂ μW normG normK d)
    hL₁ hBounds hAC hBase (modulateRaw ν e) hLocal hνNorm

end Papers.GeneralFunctional.BumpCommonRadiusComponents
