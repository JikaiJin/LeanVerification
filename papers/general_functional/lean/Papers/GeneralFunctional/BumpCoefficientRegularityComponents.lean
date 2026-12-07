module
public import Papers.GeneralFunctional.BumpCoefficientPathComponents
/-! Regularity of compatible bump coefficient paths. -/

public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.BumpCommonRadiusComponents
open MeasureTheory Filter
open scoped ENNReal

/-- [Measurability at two nonzero opposite affine parameters implies measurability of the direction function](goal). Assume [a nonzero affine parameter](hyp:ha), [measurability of the positive affine endpoint](hyp:hplus) and [measurability of the negative affine endpoint](hyp:hminus). -/
lemma measurable_direction_of_affines {X : Type*} [MeasurableSpace X]
    (p g : X → ℝ) (a : ℝ) (ha : a ≠ 0)
    (hplus : Measurable (Definitions.affineDensity p g a))
    (hminus : Measurable (Definitions.affineDensity p g (-a))) : Measurable g := by
  have hEq : (fun x => (Definitions.affineDensity p g a x -
      Definitions.affineDensity p g (-a) x) / (2*a)) = g := by
    funext x
    dsimp only [Definitions.affineDensity]
    field_simp [ha]
    ring
  rw [← hEq]
  exact (hplus.sub hminus).div_const (2*a)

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
  (d e : RawDirection (Z₁ × Z₂) W) (rmod : ℝ)

/-- [The compatible direction has finite raw-direction data and represents the same two actual signed measures as the original direction](goal). Assume [a positive modulation radius](hyp:hPos), [one compatible family of density presentations](hyp:hCompat) and [finite raw-direction data](hyp:hd). -/
lemma compatible_direction_data
    (hPos : 0 < rmod)
    (hCompat : BumpPresentationComponents.Full.IsCompatibleBumpPresentation
      μ₁ μ₂ μW M model P Q phat qhat d rmod p0 q0 e)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d) :
    FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e ∧
      ((μ₁.prod μ₂).prod μW).withDensityᵥ e.1 = ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1 ∧
      (μ₁.prod μ₂).withDensityᵥ e.2 = (μ₁.prod μ₂).withDensityᵥ d.2 := by
  have hplus := hCompat.2.2.2.2.1 rmod (by rw [abs_of_pos hPos])
  have hminus := hCompat.2.2.2.2.1 (-rmod) (by rw [abs_neg,abs_of_pos hPos])
  have hG := measurable_direction_of_affines p0 e.1 rmod hPos.ne' hplus.2.1.1 hminus.2.1.1
  have hK := measurable_direction_of_affines q0 e.2 rmod hPos.ne' hplus.2.2.1.1 hminus.2.2.1.1
  exact ParametricPathComponents.finite_direction_congr_ae ((μ₁.prod μ₂).prod μW)
    (μ₁.prod μ₂) normG normK d e hd hG hK hCompat.2.2.1 hCompat.2.2.2.1

/-- [The coefficient laws and their compatible affine density functions form a regular base in the original neighborhood](goal). Assume [centered modulation feasibility at the fixed radius](hyp:hMod), [one compatible family of density presentations](hyp:hCompat) and [measurability of the base coefficient](hyp:hκm). Assume [a nonnegative coefficient budget](hyp:hC), [a nonnegative real density budget](hyp:hN) and [an outer budget within the modulation radius](hyp:hCmod). Assume [the coefficient-density budget within the regular neighborhood](hyp:hCN), [the base coefficient absolute bound](hyp:hκ) and [both exact signed-measure centering equalities](hyp:hCenter). Assume [the first direction-density essential bound](hyp:hG) and [the second direction-density essential bound](hyp:hK). -/
lemma coefficient_regular_base
    (hMod : Assumptions.BumpModulationClosure μ₁ μ₂ μW p q model P Q d rmod)
    (hCompat : BumpPresentationComponents.Full.IsCompatibleBumpPresentation
      μ₁ μ₂ μW M model P Q phat qhat d rmod p0 q0 e)
    (κ : Z₁ → ℝ) (hκm : Measurable κ) (C N r : ℝ)
    (hC : 0 ≤ C) (hN : 0 ≤ N) (hCmod : C ≤ rmod) (hCN : C*N ≤ r)
    (hκ : ∀ x, |κ x| ≤ C)
    (hCenter : RawCentered μ₁ μ₂ μW (modulateRaw κ d))
    (hG : eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ ENNReal.ofReal N)
    (hK : eLpNorm d.2 ⊤ (μ₁.prod μ₂) ≤ ENNReal.ofReal N) :
    let R := coefficientLaws μ₁ μ₂ μW P Q d κ
    RegularBase μ₁ μ₂ μW M model phat qhat r R.1 R.2
      (Definitions.affineDensity p0 (modulateRaw κ e).1 1)
      (Definitions.affineDensity q0 (modulateRaw κ e).2 1) := by
  have hData := coefficient_data μ₁ μ₂ μW M model P Q p q phat p0 qhat q0 d e rmod
    hMod hCompat κ hκm (fun x => (hκ x).trans hCmod) hCenter
  refine ⟨hData.2.2,?_,?_⟩
  · exact (coefficient_density_distance ((μ₁.prod μ₂).prod μW) phat p0 d.1 e.1
      (fun o => κ o.1.1) C N hC hN hCompat.1 hCompat.2.2.1 hG (fun o => hκ o.1.1)).trans
      (ENNReal.ofReal_le_ofReal hCN)
  · exact (coefficient_density_distance (μ₁.prod μ₂) qhat q0 d.2 e.2
      (fun z => κ z.1) C N hC hN hCompat.2.1 hCompat.2.2.2.1 hK (fun z => hκ z.1)).trans
      (ENNReal.ofReal_le_ofReal hCN)

/-- [The bounded coefficient segment is a genuine regular law segment with exact signed-measure identities and compatible affine densities](goal). Assume [centered modulation feasibility at the fixed radius](hyp:hMod), [one compatible family of density presentations](hyp:hCompat) and [integrability of the training direction density](hyp:hg). Assume [integrability of the target direction density](hyp:hk), [measurability of the base coefficient](hyp:hκm) and [measurability of the coefficient direction](hyp:hνm). Assume [a nonnegative coefficient budget](hyp:hC), [a nonnegative real density budget](hyp:hN) and [an outer budget within the modulation radius](hyp:hCmod). Assume [the coefficient-density budget within the regular neighborhood](hyp:hCN), [the base coefficient absolute bound](hyp:hκ) and [the coefficient-direction absolute bound](hyp:hν). Assume [both centering equalities for the base coefficient](hyp:hκc), [both centering equalities for the coefficient direction](hyp:hνc) and [the first direction-density essential bound](hyp:hG). Assume [the second direction-density essential bound](hyp:hK) and [the coefficient-path budget at every allowed parameter](hyp:hBudget). -/
lemma shifted_regular_segment
    (hMod : Assumptions.BumpModulationClosure μ₁ μ₂ μW p q model P Q d rmod)
    (hCompat : BumpPresentationComponents.Full.IsCompatibleBumpPresentation
      μ₁ μ₂ μW M model P Q phat qhat d rmod p0 q0 e)
    (hg : Integrable d.1 ((μ₁.prod μ₂).prod μW))
    (hk : Integrable d.2 (μ₁.prod μ₂))
    (κ ν : Z₁ → ℝ) (hκm : Measurable κ) (hνm : Measurable ν)
    (C D N r a : ℝ) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (hCmod : C ≤ rmod) (hCN : C*N ≤ r)
    (hκ : ∀ x, |κ x| ≤ C) (hν : ∀ x, |ν x| ≤ D)
    (hκc : RawCentered μ₁ μ₂ μW (modulateRaw κ d))
    (hνc : RawCentered μ₁ μ₂ μW (modulateRaw ν d))
    (hG : eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ ENNReal.ofReal N)
    (hK : eLpNorm d.2 ⊤ (μ₁.prod μ₂) ≤ ENNReal.ofReal N)
    (hBudget : ∀ t : ℝ, |t| ≤ a → ∀ x, |κ x+t*ν x| ≤ C) :
    let R := coefficientLaws μ₁ μ₂ μW P Q d κ
    RegularSegment μ₁ μ₂ μW M model phat qhat r R.1 R.2
      (Definitions.affineDensity p0 (modulateRaw κ e).1 1)
      (Definitions.affineDensity q0 (modulateRaw κ e).2 1) (modulateRaw ν e) a := by
  let R := coefficientLaws μ₁ μ₂ μW P Q d κ
  have hData := coefficient_data μ₁ μ₂ μW M model P Q p q phat p0 qhat q0 d e rmod
    hMod hCompat κ hκm (fun x => (hκ x).trans hCmod) hκc
  have hAdκ := hData.2.2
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
  have hGν := bounded_modulation_integrable ((μ₁.prod μ₂).prod μW) e.1
    (fun o => ν o.1.1) (hg.congr hCompat.2.2.1.symm)
    (hνm.comp (measurable_fst.comp measurable_fst)) D (fun o => hν o.1.1)
  have hKν := bounded_modulation_integrable (μ₁.prod μ₂) e.2
    (fun z => ν z.1) (hk.congr hCompat.2.2.2.1.symm)
    (hνm.comp measurable_fst) D (fun z => hν z.1)
  change RegularSegment μ₁ μ₂ μW M model phat qhat r R.1 R.2
    (Definitions.affineDensity p0 (modulateRaw κ e).1 1)
    (Definitions.affineDensity q0 (modulateRaw κ e).2 1) (modulateRaw ν e) a
  intro t ht
  have hAd := shifted_coefficient_admissible μ₁ μ₂ μW M model P Q p q phat p0 qhat q0
    d e rmod hMod hCompat hg hk κ ν hκm hνm D (fun x => (hκ x).trans hCmod) hν hκc hνc
    t (fun x => (hBudget t ht x).trans hCmod)
  rw [← hGE,← hKE] at hAd
  let U := signedPathLaw R.1 (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ν e).1) t
  let V := signedPathLaw R.2 ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ν e).2) t
  refine ⟨U,V,?_,?_,hAd,?_,?_⟩
  · exact ParametricPathComponents.represented_affine_signed ((μ₁.prod μ₂).prod μW)
      R.1 U _ _ hAdκ.2.1 hGν t hAd.2.1
  · exact ParametricPathComponents.represented_affine_signed (μ₁.prod μ₂)
      R.2 V _ _ hAdκ.2.2.1 hKν t hAd.2.2.1
  · have hp : Definitions.affineDensity (Definitions.affineDensity p0 (modulateRaw κ e).1 1)
        (modulateRaw ν e).1 t =
        Definitions.affineDensity p0 (modulateRaw (fun x => κ x+t*ν x) e).1 1 := by
      funext x
      dsimp only [Definitions.affineDensity,modulateRaw]
      ring
    rw [hp]
    exact (coefficient_density_distance ((μ₁.prod μ₂).prod μW) phat p0 d.1 e.1
      (fun o => κ o.1.1+t*ν o.1.1) C N hC hN hCompat.1 hCompat.2.2.1 hG
      (fun o => hBudget t ht o.1.1)).trans (ENNReal.ofReal_le_ofReal hCN)
  · have hq : Definitions.affineDensity (Definitions.affineDensity q0 (modulateRaw κ e).2 1)
        (modulateRaw ν e).2 t =
        Definitions.affineDensity q0 (modulateRaw (fun x => κ x+t*ν x) e).2 1 := by
      funext x
      dsimp only [Definitions.affineDensity,modulateRaw]
      ring
    rw [hq]
    exact (coefficient_density_distance (μ₁.prod μ₂) qhat q0 d.2 e.2
      (fun z => κ z.1+t*ν z.1) C N hC hN hCompat.2.1 hCompat.2.2.2.1 hK
      (fun z => hBudget t ht z.1)).trans (ENNReal.ofReal_le_ofReal hCN)

/-- [The centered coefficient direction is a two-sided local regular direction at the shifted coefficient-law pair](goal). Assume [the training norm-modulation inequality](hyp:hModG), [the target norm-modulation inequality](hyp:hModK) and [centered modulation feasibility at the fixed radius](hyp:hMod). Assume [one compatible family of density presentations](hyp:hCompat), [finite raw-direction data](hyp:hd) and [measurability of the base coefficient](hyp:hκm). Assume [measurability of the coefficient direction](hyp:hνm), [a nonnegative coefficient budget](hyp:hC) and [a nonnegative coefficient-direction budget](hyp:hD). Assume [a nonnegative real density budget](hyp:hN), [a strict margin between the inner and outer coefficient budgets](hyp:hBC) and [an outer budget within the modulation radius](hyp:hCmod). Assume [the coefficient-density budget within the regular neighborhood](hyp:hCN), [the base coefficient absolute bound](hyp:hκ) and [the coefficient-direction absolute bound](hyp:hν). Assume [both centering equalities for the base coefficient](hyp:hκc), [both centering equalities for the coefficient direction](hyp:hνc) and [the first direction-density essential bound](hyp:hG). Assume [the second direction-density essential bound](hyp:hK). -/
lemma shifted_local_direction
    (hModG : BumpPresentationComponents.Family.NormModulation
      ((μ₁.prod μ₂).prod μW) (fun o => o.1.1) normG)
    (hModK : BumpPresentationComponents.Family.NormModulation (μ₁.prod μ₂) Prod.fst normK)
    (hMod : Assumptions.BumpModulationClosure μ₁ μ₂ μW p q model P Q d rmod)
    (hCompat : BumpPresentationComponents.Full.IsCompatibleBumpPresentation
      μ₁ μ₂ μW M model P Q phat qhat d rmod p0 q0 e)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (κ ν : Z₁ → ℝ) (hκm : Measurable κ) (hνm : Measurable ν)
    (B C D N r : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hN : 0 ≤ N)
    (hBC : B < C) (hCmod : C ≤ rmod) (hCN : C*N ≤ r)
    (hκ : ∀ x, |κ x| ≤ B) (hν : ∀ x, |ν x| ≤ D)
    (hκc : RawCentered μ₁ μ₂ μW (modulateRaw κ d))
    (hνc : RawCentered μ₁ μ₂ μW (modulateRaw ν d))
    (hG : eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ ENNReal.ofReal N)
    (hK : eLpNorm d.2 ⊤ (μ₁.prod μ₂) ≤ ENNReal.ofReal N) :
    let R := coefficientLaws μ₁ μ₂ μW P Q d κ
    LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r R.1 R.2
      (Definitions.affineDensity p0 (modulateRaw κ e).1 1)
      (Definitions.affineDensity q0 (modulateRaw κ e).2 1) (modulateRaw ν e) := by
  have hE := compatible_direction_data μ₁ μ₂ μW M model P Q phat p0 qhat q0 normG normK
    d e rmod hMod.2.1.1 hCompat hd
  have hFinite := (BumpPresentationComponents.Family.finite_modulation_norm_data μ₁ μ₂ μW
    normG normK hModG hModK e hE.1 ν hνm D hD hν).1
  obtain ⟨δ,hδ,hBudget⟩ := coefficient_budget_neighborhood κ ν B D C hD hBC hκ hν
  refine ⟨hFinite,δ,hδ,?_⟩
  exact shifted_regular_segment μ₁ μ₂ μW M model P Q p q phat p0 qhat q0 d e rmod
    hMod hCompat hd.2.1 hd.2.2.2.1 κ ν hκm hνm C D N r δ hC hN hCmod hCN
    (fun x => (hκ x).trans hBC.le) hν hκc hνc hG hK (fun t ht x => (hBudget t ht x).le)

end Papers.GeneralFunctional.BumpCommonRadiusComponents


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
  (d e : RawDirection (Z₁ × Z₂) W) (rmod : ℝ)


/-- [The shifted signed-law path agrees exactly with the coefficient-law pair obtained by adding the parameter times the coefficient direction](goal). Assume [centered modulation feasibility at the fixed radius](hyp:hMod), [one compatible family of density presentations](hyp:hCompat) and [integrability of the training direction density](hyp:hg). Assume [integrability of the target direction density](hyp:hk), [measurability of the base coefficient](hyp:hκm) and [measurability of the coefficient direction](hyp:hνm). Assume [the base coefficient absolute bound](hyp:hκb), [the coefficient-direction absolute bound](hyp:hνb) and [both centering equalities for the base coefficient](hyp:hκc). Assume [both centering equalities for the coefficient direction](hyp:hνc) and [the coefficient-path budget at every allowed parameter](hyp:hBudget). -/
lemma shifted_coefficient_laws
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
    let S := coefficientLaws μ₁ μ₂ μW P Q d (fun x => κ x+t*ν x)
    signedPathLaw R.1 (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ν d).1) t = S.1 ∧
      signedPathLaw R.2 ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ν d).2) t = S.2 := by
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
  exact ⟨hP,hQ⟩

end Papers.GeneralFunctional.BumpCommonRadiusComponents
