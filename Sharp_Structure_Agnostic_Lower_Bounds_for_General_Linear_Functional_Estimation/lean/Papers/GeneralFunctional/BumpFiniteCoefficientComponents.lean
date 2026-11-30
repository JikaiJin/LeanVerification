module
public import Papers.GeneralFunctional.BumpCoefficientContinuityComponents
/-! Finite coefficient identities for compatible bump paths. -/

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
  (d e : RawDirection (Z₁ × Z₂) W) (rmod ct : ℝ)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))

/-- [Every centered finite-valued coefficient within the full original invariant and modulation intervals preserves the actual regression class](goal). Assume [selected-version agreement on every admissible density presentation](hyp:hVersion), [centered modulation feasibility at the fixed radius](hyp:hMod) and [one compatible family of density presentations](hyp:hCompat). Assume [fixed-parameter invariance of the statistical regression class](hyp:hInv), [measurability of the base coefficient](hyp:hκm) and [finite range of the coefficient](hyp:hFinite). Assume [the base coefficient absolute bound](hyp:hκ) and [both exact signed-measure centering equalities](hyp:hCenter). -/
lemma finite_coefficient_gamma_invariant
    (hVersion : ∀ U V f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model U V f g →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (γClass U) (rawGamma valueγ f g))
    (hMod : Assumptions.BumpModulationClosure μ₁ μ₂ μW p q model P Q d rmod)
    (hCompat : BumpPresentationComponents.Full.IsCompatibleBumpPresentation
      μ₁ μ₂ μW M model P Q phat qhat d rmod p0 q0 e)
    (hInv : ∀ t : ℝ, |t| ≤ ct →
      γClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t) = γClass P)
    (κ : Z₁ → ℝ) (hκm : Measurable κ) (hFinite : (Set.range κ).Finite)
    (hκ : ∀ x, |κ x| ≤ min ct rmod)
    (hCenter : RawCentered μ₁ μ₂ μW (modulateRaw κ d)) :
    γClass (coefficientLaws μ₁ μ₂ μW P Q d κ).1 = γClass P := by
  have hZero := hCompat.2.2.2.2.1 0 (by simpa using hMod.2.1.1.le)
  have hpZero : Definitions.affineDensity p0 e.1 0 = p0 := by
    funext x
    simp [Definitions.affineDensity]
  have hqZero : Definitions.affineDensity q0 e.2 0 = q0 := by
    funext x
    simp [Definitions.affineDensity]
  rw [hpZero,hqZero] at hZero
  have hAdZero : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q p0 q0 := by
    simpa only [Case1GapComponents.signedPathLaw_time_zero] using hZero
  have hBase := hVersion P Q p0 q0 hAdZero
  have hEach : ∀ t ∈ Set.range κ,
      rawGamma valueγ (Definitions.affineDensity p0 e.1 t)
        (Definitions.affineDensity q0 e.2 t) =ᵐ[μ₁.prod μ₂] rawGamma valueγ p0 q0 := by
    rintro t ⟨x,rfl⟩
    have hAd := hCompat.2.2.2.2.1 (κ x) ((hκ x).trans (min_le_right _ _))
    have hV := hVersion _ _ _ _ hAd
    rw [hInv (κ x) ((hκ x).trans (min_le_left _ _))] at hV
    exact selectedVersions_ae_eq (γClass P) _ _ hV hBase
  have hAll := hFinite.eventually_all.mpr hEach
  have hRaw : rawGamma valueγ (Definitions.affineDensity p0 (modulateRaw κ e).1 1)
      (Definitions.affineDensity q0 (modulateRaw κ e).2 1) =ᵐ[μ₁.prod μ₂]
      rawGamma valueγ p0 q0 := by
    filter_upwards [hAll] with z hz
    have hPath := modulated_gamma_path_eq valueγ p0 e.1 κ 1 z
    have hInvAt := hz (κ z.1) (Set.mem_range_self z.1)
    have hStep : rawGamma valueγ (Definitions.affineDensity p0 (modulateRaw κ e).1 1)
        (Definitions.affineDensity q0 (modulateRaw κ e).2 1) z =
        rawGamma valueγ (Definitions.affineDensity p0 e.1 (κ z.1))
          (Definitions.affineDensity q0 e.2 (κ z.1)) z := by
      simpa only [one_mul,modulateRaw,rawGamma] using hPath
    exact hStep.trans hInvAt
  have hData := coefficient_data μ₁ μ₂ μW M model P Q p q phat p0 qhat q0 d e rmod
    hMod hCompat κ hκm (fun x => (hκ x).trans (min_le_right _ _)) hCenter
  have hV := hVersion _ _ _ _ hData.2.2
  exact (LawInvariantComponents.selected_class_eq_iff (μ₁.prod μ₂) _ _ _ _ hV hBase).mpr hRaw

/-- [The output at a bounded centered measurable coefficient equals the common finite-coefficient value by exactly centered uniform approximation](goal). Assume [integrability of the training direction density](hyp:hg), [integrability of the target direction density](hyp:hk) and [measurability of the base coefficient](hyp:hκm). Assume [a strict margin for the approximation budget](hyp:hbB), [a nonnegative Lipschitz coefficient](hyp:hK) and [the base coefficient absolute bound](hyp:hκ). Assume [both centering equalities for the base coefficient](hyp:hκc), [constancy on all centered finite-valued comparison coefficients](hyp:hFinite) and [the uniform L2 comparison estimate at the target coefficient](hyp:hLip). -/
lemma constant_of_centered_finite_approx {E : Type*} [NormedAddCommGroup E]
    (F : (Z₁ → ℝ) → E) (c : E)
    (hg : Integrable d.1 ((μ₁.prod μ₂).prod μW))
    (hk : Integrable d.2 (μ₁.prod μ₂))
    (κ : Z₁ → ℝ) (hκm : Measurable κ) (b B K : ℝ)
    (hbB : b < B) (hK : 0 ≤ K) (hκ : ∀ x, |κ x| ≤ b)
    (hκc : RawCentered μ₁ μ₂ μW (modulateRaw κ d))
    (hFinite : ∀ φ : Z₁ → ℝ, Measurable φ → (Set.range φ).Finite →
      RawCentered μ₁ μ₂ μW (modulateRaw φ d) → (∀ x, |φ x| ≤ B) → F φ = c)
    (hLip : ∀ φ : Z₁ → ℝ, Measurable φ → RawCentered μ₁ μ₂ μW (modulateRaw φ d) →
      (∀ x, |φ x| ≤ B) → ∀ δ : ℝ, 0 < δ → (∀ x, |φ x-κ x| ≤ δ) →
      ‖F φ-F κ‖ ≤ K*δ) : F κ = c := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := min ((B-b)/2) (ε/(K+1))
  have hDen : 0 < K+1 := by linarith
  have hδ : 0 < δ := lt_min (by linarith) (div_pos hε hDen)
  have hδB : δ ≤ (B-b)/2 := min_le_left _ _
  have hδε : δ ≤ ε/(K+1) := min_le_right _ _
  obtain ⟨φ,hm,hFin,hCenter,hNear,hBound⟩ :=
    BumpApproximationComponents.Uniform.raw_centered_finite_range μ₁ μ₂ μW d hg hk
      κ hκm b hκ hκc δ hδ
  have hφBound : ∀ x, |φ x| ≤ B := fun x => (hBound x).trans (by linarith)
  have hEstimate := hLip φ hm hCenter hφBound δ hδ (fun x => (hNear x).le)
  rw [hFinite φ hm hFin hCenter hφBound,norm_sub_rev] at hEstimate
  have hεBound := (le_div_iff₀ hDen).mp hδε
  have hSmall : K*δ ≤ ε := by nlinarith [hδ.le]
  simpa only [zero_add] using hEstimate.trans hSmall

end Papers.GeneralFunctional.BumpCommonRadiusComponents
