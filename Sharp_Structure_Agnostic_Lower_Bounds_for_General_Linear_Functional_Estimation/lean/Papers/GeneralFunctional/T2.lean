module

public import Papers.GeneralFunctional.Helpers.ATECausal
public import Papers.GeneralFunctional.AteUpperComponents
public import Papers.GeneralFunctional.IIDMeanComponents

/-!
# Finite-sample ATE bound on the original probability space
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional

open AteUpperComponents


/-- For [measurable covariates](hyp:hX), [measurable treatment](hyp:hD), [measurable observed response](hyp:hY), and [measurable treated](hyp:h₁) and [control potential responses](hyp:h₀), [causal identification](hyp:hc) and [bounded observed outcomes](hyp:hb) give [a finite-sample error bound for the debiased causal average treatment effect](goal) at a [positive tail parameter](hyp:hδ). Conditional on independent fixed fits satisfying the overlap, clipping and error conditions quantified below, the error is bounded by a constant times the product of the nuisance errors plus the inverse square-root sample size, with probability at least one minus the tail parameter. The original probability space is arbitrary. -/
theorem AteUpperBound (system : Causalean.PO.POSystem) {K : ℕ}
    (Xobs : system.Ω → Fin K → ℝ) (D : system.Ω → Bool)
    (Y Y₁ Y₀ : system.Ω → ℝ)
    (hX : Measurable Xobs) (hD : Measurable D)
    (hY : Measurable Y) (h₁ : Measurable Y₁) (h₀ : Measurable Y₀)
    (G c δ : ℝ) (hδ : 0 < δ)
    (hc : Assumptions.AteStandingCausalIdentification system.μ Xobs D Y Y₁ Y₀)
    (hb : Assumptions.AteUpperResponseBounded system.μ Y G) :
    ∃ Cδ : ℝ, 0 < Cδ ∧ ∀ n : ℕ, ∀ hn : 0 < n,
      ∀ original ghat : Bool → (Fin K → ℝ) → ℝ, ∀ mhat : (Fin K → ℝ) → ℝ,
      (∀ d, Measurable (ghat d)) → Measurable mhat →
      Assumptions.AteUpperClippedRegression original ghat G →
      Assumptions.AteUpperFittedOverlap mhat c → ∀ εm εg : ℝ≥0,
      (∀ d, l2Error system.μ (fun o => ghat d (Xobs o))
        (sourceArmMean system.μ Xobs D Y d) ≤ εg) →
      l2Error system.μ (fun o => mhat (Xobs o)) (sourcePropensity system.μ Xobs D) ≤ εm →
      (Measure.pi (fun _ : Fin n => system.μ)).real
        {sample | |Definitions.AteDebiasEstimator n hn ghat mhat
          (fun i => ((Xobs (sample i), D (sample i)), Y (sample i))) -
          -- @realizes \theta^{\ate}(original causal mean difference in the error target)
          (∫ o, Y₁ o - Y₀ o ∂system.μ)| ≤
            Cδ * ((εm : ℝ) * (εg : ℝ) + (Real.sqrt n)⁻¹)} ≥ 1 - δ := by
  have hG : 0 ≤ G := response_bound_nonneg system.μ Y G hb
  let U := 2 * G + 2 * G * |c⁻¹|
  let B := 2 * |c⁻¹|
  let C := (U + 1) / Real.sqrt δ
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨1 + B + C, by linarith, ?_⟩
  intro n hn original ghat mhat hghat hmhat hclip hfit εm εg herrH herrM
  let M := fun o => mhat (Xobs o)
  let H := fun d o => ghat d (Xobs o)
  have hXσ : @Measurable system.Ω (Fin K → ℝ)
      (MeasurableSpace.comap Xobs inferInstance) inferInstance Xobs := Measurable.of_comap_le le_rfl
  have hMσ : StronglyMeasurable[MeasurableSpace.comap Xobs inferInstance] M := (hmhat.comp hXσ).stronglyMeasurable
  have hHσ (d : Bool) : StronglyMeasurable[MeasurableSpace.comap Xobs inferInstance] (H d) :=
    ((hghat d).comp hXσ).stronglyMeasurable
  have hMr (o : system.Ω) : c ≤ M o ∧ M o ≤ 1 - c := hfit.2.2 (Xobs o)
  have hHr (d : Bool) (o : system.Ω) : |H d o| ≤ G := by
    change |ghat d (Xobs o)| ≤ G
    rw [hclip d (Xobs o)]
    exact clipped_bound G _ hG
  let ψ := fun o => scoreValue (D o) (Y o) (M o) (H true o) (H false o)
  have hψM : Measurable ψ := score_measurable D Y M H hD hY (hmhat.comp hX) (fun d => (hghat d).comp hX)
  have hcinv : |c⁻¹| = c⁻¹ := abs_of_pos (inv_pos.mpr hfit.1)
  have hψB : ∀ᵐ o ∂system.μ, |ψ o| ≤ U := by
    filter_upwards [hb] with o ho
    have hs := score_bound (D o) (Y o) (M o) (H true o) (H false o) G c hfit.1 (hMr o) ho (hHr true o) (hHr false o)
    simpa only [U, hcinv, div_eq_mul_inv] using hs
  have hBias : |(∫ o, ψ o ∂system.μ) - (∫ o, Y₁ o - Y₀ o ∂system.μ)| ≤ B * ((εm : ℝ) * (εg : ℝ)) := by
    have hs := integrated_score_bias system.μ Xobs D Y Y₁ Y₀ hX hD hY h₁ h₀ G c hfit.1 hb hc
      M H hMσ hHσ hMr hHr εm εg herrM herrH
    simpa only [ψ, B, hcinv, div_eq_mul_inv] using hs
  have hConf := IIDMeanComponents.bounded_mean_confidence system.μ n hn ψ hψM U δ hU hψB hδ
  have hEstimator (s : Fin n → system.Ω) :
      Definitions.AteDebiasEstimator n hn ghat mhat (fun i => ((Xobs (s i), D (s i)), Y (s i))) =
        IIDMeanComponents.iidMean n ψ s := by
    unfold Definitions.AteDebiasEstimator IIDMeanComponents.iidMean
    apply congrArg (fun v : ℝ => (n : ℝ)⁻¹ * v)
    apply Finset.sum_congr rfl
    intro i _
    have hm0 : M (s i) ≠ 0 := ne_of_gt (hfit.1.trans_le (hMr (s i)).1)
    have hm1 : 1 - M (s i) ≠ 0 := ne_of_gt (hfit.1.trans_le (by linarith [(hMr (s i)).2]))
    have hh := score_algebra (D (s i)) (Y (s i)) (M (s i)) (H true (s i)) (H false (s i)) hm0 hm1
    cases hd : D (s i) <;> simpa only [ψ, M, H, hd, Bool.false_eq_true, ↓reduceIte] using hh.symm
  have hIncl : {s : Fin n → system.Ω | |IIDMeanComponents.iidMean n ψ s - ∫ o, ψ o ∂system.μ| ≤ C * (Real.sqrt n)⁻¹} ⊆
      {s | |Definitions.AteDebiasEstimator n hn ghat mhat (fun i => ((Xobs (s i), D (s i)), Y (s i))) -
        (∫ o, Y₁ o - Y₀ o ∂system.μ)| ≤ (1 + B + C) * ((εm : ℝ) * (εg : ℝ) + (Real.sqrt n)⁻¹)} := by
    intro s hs
    change |Definitions.AteDebiasEstimator n hn ghat mhat (fun i => ((Xobs (s i), D (s i)), Y (s i))) -
      (∫ o, Y₁ o - Y₀ o ∂system.μ)| ≤ (1 + B + C) * ((εm : ℝ) * (εg : ℝ) + (Real.sqrt n)⁻¹)
    rw [hEstimator s]
    have hA : 0 ≤ (εm : ℝ) * (εg : ℝ) := mul_nonneg εm.2 εg.2
    have hN : 0 ≤ (Real.sqrt n)⁻¹ := by positivity
    calc
      |IIDMeanComponents.iidMean n ψ s - (∫ o, Y₁ o - Y₀ o ∂system.μ)| ≤
          |IIDMeanComponents.iidMean n ψ s - ∫ o, ψ o ∂system.μ| +
            |(∫ o, ψ o ∂system.μ) - (∫ o, Y₁ o - Y₀ o ∂system.μ)| := by
        have heq : IIDMeanComponents.iidMean n ψ s - (∫ o, Y₁ o - Y₀ o ∂system.μ) =
            (IIDMeanComponents.iidMean n ψ s - ∫ o, ψ o ∂system.μ) +
              ((∫ o, ψ o ∂system.μ) - (∫ o, Y₁ o - Y₀ o ∂system.μ)) := by ring
        rw [heq]
        exact abs_add_le _ _
      _ ≤ C * (Real.sqrt n)⁻¹ + B * ((εm : ℝ) * (εg : ℝ)) := add_le_add hs hBias
      _ ≤ (1 + B + C) * ((εm : ℝ) * (εg : ℝ) + (Real.sqrt n)⁻¹) := by
        nlinarith [mul_nonneg hB hN, mul_nonneg hC hA]
  exact hConf.trans (measureReal_mono hIncl)

end Papers.GeneralFunctional
