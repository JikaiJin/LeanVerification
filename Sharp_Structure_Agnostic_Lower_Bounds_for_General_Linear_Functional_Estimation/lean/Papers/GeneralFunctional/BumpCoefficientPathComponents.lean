module
public import Papers.GeneralFunctional.BumpPresentationComponents
public import Papers.GeneralFunctional.LawInvariantComponents
public import Papers.GeneralFunctional.BumpReferenceComponents
public import Papers.GeneralFunctional.BumpLawComponents
public import Mathlib.Analysis.Calculus.MeanValue
public import Papers.GeneralFunctional.Case1RiskComponents
/-! Compatible raw presentations along bump coefficient paths. -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.BumpCommonRadiusComponents

/-- [The signed measure with density (kappa+t*nu)*g equals the first weighted signed measure plus t times the second](goal). Assume [integrability of the first weighted density](hyp:hκ) and [integrability of the second weighted density](hyp:hν). -/
lemma weighted_density_add_smul {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (g κ ν : X → ℝ)
    (hκ : Integrable (fun x => κ x * g x) μ)
    (hν : Integrable (fun x => ν x * g x) μ) (t : ℝ) :
    μ.withDensityᵥ (fun x => (κ x + t * ν x) * g x) =
      μ.withDensityᵥ (fun x => κ x * g x) + t • μ.withDensityᵥ (fun x => ν x * g x) := by
  have hFun : (fun x => (κ x + t * ν x) * g x) =
      (fun x => 1 * (κ x * g x) + t * (ν x * g x)) := by
    funext x
    ring
  rw [hFun]
  simpa only [one_smul, one_mul] using
    Case1FeasibilityComponents.combined_signed_identity μ _ _ hκ hν 1 t 1

/-- [A real affine combination of two bounded centered coefficients preserves both training and target centering equalities](goal). Assume [integrability of the training direction density](hyp:hg), [integrability of the target direction density](hyp:hk) and [measurability of the base coefficient](hyp:hκm). Assume [measurability of the coefficient direction](hyp:hνm), [the base coefficient absolute bound](hyp:hκb) and [the coefficient-direction absolute bound](hyp:hνb). Assume [both centering equalities for the first coefficient](hyp:hκ) and [both centering equalities for the second coefficient](hyp:hν). -/
lemma coefficient_centered_add {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (d : RawDirection (Z₁ × Z₂) W)
    (hg : Integrable d.1 ((μ₁.prod μ₂).prod μW))
    (hk : Integrable d.2 (μ₁.prod μ₂))
    (κ ν : Z₁ → ℝ) (hκm : Measurable κ) (hνm : Measurable ν)
    (C D : ℝ) (hκb : ∀ x, |κ x| ≤ C) (hνb : ∀ x, |ν x| ≤ D)
    (hκ : RawCentered μ₁ μ₂ μW (modulateRaw κ d))
    (hν : RawCentered μ₁ μ₂ μW (modulateRaw ν d)) (t : ℝ) :
    RawCentered μ₁ μ₂ μW (modulateRaw (fun x => κ x + t * ν x) d) := by
  have hGκ := bounded_modulation_integrable ((μ₁.prod μ₂).prod μW) d.1
    (fun o => κ o.1.1) hg (hκm.comp (measurable_fst.comp measurable_fst)) C (fun o => hκb o.1.1)
  have hGν := bounded_modulation_integrable ((μ₁.prod μ₂).prod μW) d.1
    (fun o => ν o.1.1) hg (hνm.comp (measurable_fst.comp measurable_fst)) D (fun o => hνb o.1.1)
  have hKκ := bounded_modulation_integrable (μ₁.prod μ₂) d.2
    (fun z => κ z.1) hk (hκm.comp measurable_fst) C (fun z => hκb z.1)
  have hKν := bounded_modulation_integrable (μ₁.prod μ₂) d.2
    (fun z => ν z.1) hk (hνm.comp measurable_fst) D (fun z => hνb z.1)
  dsimp only [RawCentered, modulateRaw] at hκ hν
  constructor
  · change (((μ₁.prod μ₂).prod μW).withDensityᵥ
      (fun o => (κ o.1.1 + t * ν o.1.1) * d.1 o)) Set.univ = 0
    rw [weighted_density_add_smul _ _ _ _ hGκ hGν t]
    simp only [add_apply, smul_apply, smul_eq_mul,
      hκ.1, hν.1, mul_zero, add_zero]
  · change ((μ₁.prod μ₂).withDensityᵥ
      (fun z => (κ z.1 + t * ν z.1) * d.2 z)) Set.univ = 0
    rw [weighted_density_add_smul _ _ _ _ hKκ hKν t]
    simp only [add_apply, smul_apply, smul_eq_mul,
      hκ.2, hν.2, mul_zero, add_zero]

/-- [The canonical signed path from the intermediate probability law is exactly the final probability law](goal). Assume [the signed-measure identity for the intermediate law](hyp:hR) and [the signed-measure identity for the final law](hyp:hS). -/
lemma shifted_law_eq {X : Type*} [MeasurableSpace X]
    (P R S : ProbabilityMeasure X) (G H : SignedMeasure X) (t : ℝ)
    (hR : (R : Measure X).toSignedMeasure = (P : Measure X).toSignedMeasure + G)
    (hS : (S : Measure X).toSignedMeasure = (P : Measure X).toSignedMeasure + G + t • H) :
    signedPathLaw R H t = S := by
  have hRealize := signedPathLaw_realizes R H t ⟨S, by rw [hR]; exact hS⟩
  apply Case1FeasibilityComponents.probability_eq_of_signed
  rw [hRealize, hR]
  exact hS.symm

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (phat p0 : (Z₁ × Z₂) × W → ℝ) (qhat q0 : Z₁ × Z₂ → ℝ)
  (d e : RawDirection (Z₁ × Z₂) W) (rmod : ℝ)

/-- For [the coefficient](hyp:κ), [The coefficient-law pair uses the training and target signed-path constructors at parameter one with the same first-coordinate coefficient](goal). Feasibility and realization of the intended increments are certified separately. -/
noncomputable def coefficientLaws (κ : Z₁ → ℝ) :=
  (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw κ d).1) 1,
    signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ (modulateRaw κ d).2) 1)

/-- [The coefficient-law pair realizes both prescribed signed increments and has the compatible literal affine density presentation](goal). Assume [centered modulation feasibility at the fixed radius](hyp:hMod), [one compatible family of density presentations](hyp:hCompat) and [measurability of the base coefficient](hyp:hκm). Assume [the base coefficient absolute bound](hyp:hκb) and [both exact signed-measure centering equalities](hyp:hCenter). -/
lemma coefficient_data
    (hMod : Assumptions.BumpModulationClosure μ₁ μ₂ μW p q model P Q d rmod)
    (hCompat : BumpPresentationComponents.Full.IsCompatibleBumpPresentation
      μ₁ μ₂ μW M model P Q phat qhat d rmod p0 q0 e)
    (κ : Z₁ → ℝ) (hκm : Measurable κ) (hκb : ∀ x, |κ x| ≤ rmod)
    (hCenter : RawCentered μ₁ μ₂ μW (modulateRaw κ d)) :
    let R := coefficientLaws μ₁ μ₂ μW P Q d κ
    (R.1 : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure +
      ((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw κ d).1 ∧
    (R.2 : Measure _).toSignedMeasure = (Q : Measure _).toSignedMeasure +
      (μ₁.prod μ₂).withDensityᵥ (modulateRaw κ d).2 ∧
    Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model R.1 R.2
      (Definitions.affineDensity p0 (modulateRaw κ e).1 1)
      (Definitions.affineDensity q0 (modulateRaw κ e).2 1) := by
  have hBound : Assumptions.BumpFunctionBounded κ rmod := ⟨hκm, hMod.2.1.1, hκb⟩
  have hTime : |(1 : ℝ)| ≤ rmod⁻¹ * rmod := by
    rw [inv_mul_cancel₀ hMod.2.1.1.ne']
    norm_num
  have hPath := BumpPathComponents.modulated_endpoint_laws μ₁ μ₂ μW model P Q d rmod hMod.2.1
    κ rmod hBound hCenter
  have hLaws := BumpPresentationComponents.Full.actual_members_at_radius model P Q _ _
    (rmod⁻¹ * rmod) hPath 1 hTime
  have hAd := hCompat.2.2.2.2.2 κ rmod hBound hCenter 1 hTime
  exact ⟨by simpa only [coefficientLaws, one_smul] using hLaws.1,
    by simpa only [coefficientLaws, one_smul] using hLaws.2.1, hAd⟩

/-- [Adding a centered coefficient direction gives actual coupled laws with the prescribed signed increments and admissible affine density versions](goal). Assume [centered modulation feasibility at the fixed radius](hyp:hMod), [one compatible family of density presentations](hyp:hCompat) and [integrability of the training direction density](hyp:hg). Assume [integrability of the target direction density](hyp:hk), [measurability of the base coefficient](hyp:hκm) and [measurability of the coefficient direction](hyp:hνm). Assume [the base coefficient absolute bound](hyp:hκb), [the coefficient-direction absolute bound](hyp:hνb) and [both centering equalities for the base coefficient](hyp:hκc). Assume [both centering equalities for the coefficient direction](hyp:hνc) and [the coefficient-path budget at every allowed parameter](hyp:hBudget). -/
lemma shifted_coefficient_admissible
    (hMod : Assumptions.BumpModulationClosure μ₁ μ₂ μW p q model P Q d rmod)
    (hCompat : BumpPresentationComponents.Full.IsCompatibleBumpPresentation
      μ₁ μ₂ μW M model P Q phat qhat d rmod p0 q0 e)
    (hg : Integrable d.1 ((μ₁.prod μ₂).prod μW))
    (hk : Integrable d.2 (μ₁.prod μ₂))
    (κ ν : Z₁ → ℝ) (hκm : Measurable κ) (hνm : Measurable ν)
    (D : ℝ) (hκb : ∀ x, |κ x| ≤ rmod) (hνb : ∀ x, |ν x| ≤ D)
    (hκc : RawCentered μ₁ μ₂ μW (modulateRaw κ d))
    (hνc : RawCentered μ₁ μ₂ μW (modulateRaw ν d))
    (t : ℝ) (hBudget : ∀ x, |κ x + t * ν x| ≤ rmod) :
    let R := coefficientLaws μ₁ μ₂ μW P Q d κ
    Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
      (signedPathLaw R.1 (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ν d).1) t)
      (signedPathLaw R.2 ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ν d).2) t)
      (Definitions.affineDensity (Definitions.affineDensity p0 (modulateRaw κ e).1 1)
        (modulateRaw ν e).1 t)
      (Definitions.affineDensity (Definitions.affineDensity q0 (modulateRaw κ e).2 1)
        (modulateRaw ν e).2 t) := by
  let η := fun x => κ x + t * ν x
  have hηm : Measurable η := hκm.add (measurable_const.mul hνm)
  have hηc := coefficient_centered_add μ₁ μ₂ μW d hg hk κ ν hκm hνm
    rmod D hκb hνb hκc hνc t
  have hκ := coefficient_data μ₁ μ₂ μW M model P Q p q phat p0 qhat q0 d e rmod
    hMod hCompat κ hκm hκb hκc
  have hη := coefficient_data μ₁ μ₂ μW M model P Q p q phat p0 qhat q0 d e rmod
    hMod hCompat η hηm hBudget hηc
  have hGκ := bounded_modulation_integrable ((μ₁.prod μ₂).prod μW) d.1
    (fun o => κ o.1.1) hg (hκm.comp (measurable_fst.comp measurable_fst)) rmod (fun o => hκb o.1.1)
  have hGν := bounded_modulation_integrable ((μ₁.prod μ₂).prod μW) d.1
    (fun o => ν o.1.1) hg (hνm.comp (measurable_fst.comp measurable_fst)) D (fun o => hνb o.1.1)
  have hKκ := bounded_modulation_integrable (μ₁.prod μ₂) d.2
    (fun z => κ z.1) hk (hκm.comp measurable_fst) rmod (fun z => hκb z.1)
  have hKν := bounded_modulation_integrable (μ₁.prod μ₂) d.2
    (fun z => ν z.1) hk (hνm.comp measurable_fst) D (fun z => hνb z.1)
  have hPG : (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw η d).1) =
      (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw κ d).1) +
        t • (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ν d).1) :=
    weighted_density_add_smul _ _ _ _ hGκ hGν t
  have hQK : ((μ₁.prod μ₂).withDensityᵥ (modulateRaw η d).2) =
      ((μ₁.prod μ₂).withDensityᵥ (modulateRaw κ d).2) +
        t • ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ν d).2) :=
    weighted_density_add_smul _ _ _ _ hKκ hKν t
  have hP := shifted_law_eq P _ _ _ _ t hκ.1 (by
    simpa only [hPG, add_assoc] using hη.1)
  have hQ := shifted_law_eq Q _ _ _ _ t hκ.2.1 (by
    simpa only [hQK, add_assoc] using hη.2.1)
  dsimp only
  rw [hP, hQ]
  have hp : Definitions.affineDensity (Definitions.affineDensity p0 (modulateRaw κ e).1 1)
      (modulateRaw ν e).1 t = Definitions.affineDensity p0 (modulateRaw η e).1 1 := by
    funext x
    dsimp only [Definitions.affineDensity, modulateRaw, η]
    ring
  have hq : Definitions.affineDensity (Definitions.affineDensity q0 (modulateRaw κ e).2 1)
      (modulateRaw ν e).2 t = Definitions.affineDensity q0 (modulateRaw η e).2 1 := by
    funext x
    dsimp only [Definitions.affineDensity, modulateRaw, η]
    ring
  rw [hp, hq]
  exact hη.2.2

end Papers.GeneralFunctional.BumpCommonRadiusComponents


namespace Papers.GeneralFunctional.BumpCommonRadiusComponents
open MeasureTheory Filter
open scoped ENNReal

/-- [A coefficient strictly inside an outer absolute bound admits one positive parameter neighborhood for every bounded coefficient direction](goal). Assume [a nonnegative coefficient-direction budget](hyp:hD), [a strict margin inside the outer coefficient bound](hyp:hBa) and [the base coefficient absolute bound](hyp:hκ). Assume [the coefficient-direction absolute bound](hyp:hν). -/
lemma coefficient_budget_neighborhood {X : Type*} (κ ν : X → ℝ)
    (B D a : ℝ) (hD : 0 ≤ D) (hBa : B < a)
    (hκ : ∀ x, |κ x| ≤ B) (hν : ∀ x, |ν x| ≤ D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ δ → ∀ x, |κ x + t * ν x| < a := by
  let δ := (a - B) / (D + 1)
  have hDen : 0 < D + 1 := by linarith
  have hδ : 0 < δ := div_pos (sub_pos.mpr hBa) hDen
  have hEq : δ * (D + 1) = a - B := div_mul_cancel₀ _ hDen.ne'
  refine ⟨δ, hδ, ?_⟩
  intro t ht x
  calc
    |κ x + t * ν x| ≤ |κ x| + |t * ν x| := abs_add_le _ _
    _ = |κ x| + |t| * |ν x| := by rw [abs_mul]
    _ ≤ B + δ * D := add_le_add (hκ x) (mul_le_mul ht (hν x) (abs_nonneg _) hδ.le)
    _ < a := by nlinarith

-- keep: Currently unused saved-checkpoint/API compatibility endpoint shifted_admissible_neighborhood in BumpCoefficientPathComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [Every interior coefficient has a positive neighborhood of admissible actual law pairs along the centered coefficient direction](goal). Assume [centered modulation feasibility at the fixed radius](hyp:hMod), [one compatible family of density presentations](hyp:hCompat) and [integrability of the training direction density](hyp:hg). Assume [integrability of the target direction density](hyp:hk), [measurability of the base coefficient](hyp:hκm) and [measurability of the coefficient direction](hyp:hνm). Assume [a nonnegative coefficient-direction budget](hyp:hD), [a strict margin inside the modulation radius](hyp:hB) and [the base coefficient absolute bound](hyp:hκb). Assume [the coefficient-direction absolute bound](hyp:hνb), [both centering equalities for the base coefficient](hyp:hκc) and [both centering equalities for the coefficient direction](hyp:hνc). -/
lemma shifted_admissible_neighborhood {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (phat p0 : (Z₁ × Z₂) × W → ℝ) (qhat q0 : Z₁ × Z₂ → ℝ)
    (d e : RawDirection (Z₁ × Z₂) W) (rmod : ℝ)
    (hMod : Assumptions.BumpModulationClosure μ₁ μ₂ μW p q model P Q d rmod)
    (hCompat : BumpPresentationComponents.Full.IsCompatibleBumpPresentation
      μ₁ μ₂ μW M model P Q phat qhat d rmod p0 q0 e)
    (hg : Integrable d.1 ((μ₁.prod μ₂).prod μW))
    (hk : Integrable d.2 (μ₁.prod μ₂))
    (κ ν : Z₁ → ℝ) (hκm : Measurable κ) (hνm : Measurable ν)
    (B D : ℝ) (hD : 0 ≤ D) (hB : B < rmod)
    (hκb : ∀ x, |κ x| ≤ B) (hνb : ∀ x, |ν x| ≤ D)
    (hκc : RawCentered μ₁ μ₂ μW (modulateRaw κ d))
    (hνc : RawCentered μ₁ μ₂ μW (modulateRaw ν d)) :
    let R := coefficientLaws μ₁ μ₂ μW P Q d κ
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ δ →
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
        (signedPathLaw R.1 (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ν d).1) t)
        (signedPathLaw R.2 ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ν d).2) t)
        (Definitions.affineDensity (Definitions.affineDensity p0 (modulateRaw κ e).1 1)
          (modulateRaw ν e).1 t)
        (Definitions.affineDensity (Definitions.affineDensity q0 (modulateRaw κ e).2 1)
          (modulateRaw ν e).2 t) := by
  obtain ⟨δ,hδ,hBudget⟩ := coefficient_budget_neighborhood κ ν B D rmod hD hB hκb hνb
  refine ⟨δ,hδ,?_⟩
  intro t ht
  exact shifted_coefficient_admissible μ₁ μ₂ μW M model P Q p q phat p0 qhat q0 d e rmod
    hMod hCompat hg hk κ ν hκm hνm D (fun x => (hκb x).trans hB.le) hνb hκc hνc
    t (fun x => (hBudget t ht x).le)

/-- [The essential density distance from the anchor is at most ofReal(C*N), where C bounds the coefficient and N is a real density budget](goal). Assume [a nonnegative coefficient budget](hyp:hC), [a nonnegative real density budget](hyp:hN) and [almost-everywhere agreement of the base density versions](hyp:hp). Assume [almost-everywhere agreement of the direction versions](hyp:he), [the first direction-density essential bound](hyp:hG) and [the base coefficient absolute bound](hyp:hκ). -/
lemma coefficient_density_distance {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (phat p0 g e κ : X → ℝ) (C N : ℝ)
    (hC : 0 ≤ C) (hN : 0 ≤ N)
    (hp : p0 =ᵐ[μ] phat) (he : e =ᵐ[μ] g)
    (hG : eLpNorm g ⊤ μ ≤ ENNReal.ofReal N)
    (hκ : ∀ x, |κ x| ≤ C) :
    densityDistance μ (Definitions.affineDensity p0 (fun x => κ x * e x) 1) phat ≤
      ENNReal.ofReal (C * N) := by
  have hBound := BumpReferenceComponents.essential_bound_to_reference μ μ
    (Measure.AbsolutelyContinuous.refl μ) g N hN hG
  have hProduct : ∀ᵐ x ∂μ, ‖κ x * e x‖ ≤ C * N := by
    filter_upwards [hBound,he] with x hx heq
    rw [Real.norm_eq_abs,abs_mul,heq]
    rw [Real.norm_eq_abs] at hx
    exact mul_le_mul (hκ x) hx (abs_nonneg _) hC
  have hNorm : eLpNorm (fun x => κ x * e x) ⊤ μ ≤ ENNReal.ofReal (C * N) :=
    eLpNormEssSup_le_of_ae_bound hProduct
  simpa only [abs_one, one_mul] using
    ParametricPathComponents.affine_distance_of_midpoint_ae μ p0 phat _ 1 (C*N) hp hNorm

end Papers.GeneralFunctional.BumpCommonRadiusComponents
