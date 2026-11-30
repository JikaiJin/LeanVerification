module
public import Papers.GeneralFunctional.MixtureLikelihoodMomentComponents
public import Papers.GeneralFunctional.HellingerDensityBridge

public section
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.ExtendedHellingerComponents
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Assume [the function `M` of type `Ω → ℝ≥0∞`](hyp:M); [`M` is measurable](hyp:hM); [`(∫⁻ x, M x ∂(P : Measure Ω))` equals `1`](hyp:hmass); [`(∫⁻ x, M x ^ 2 ∂(P : Measure Ω))` is at most `ENNReal.ofReal (Real.exp B)`](hyp:hsecond). Then [The squared Hellinger distance from `P` to its density-weighted law is at most `B` under the stated extended second-moment conditions](goal). -/
lemma hellinger_le_of_ennreal_second_moment
    (P : ProbabilityMeasure Ω) (M : Ω → ℝ≥0∞) (hM : Measurable M)
    (hmass : (∫⁻ x, M x ∂(P : Measure Ω)) = 1)
    (B : ℝ)
    (hsecond : (∫⁻ x, M x ^ 2 ∂(P : Measure Ω)) ≤ ENNReal.ofReal (Real.exp B)) :
    Causalean.Stat.Minimax.hellingerSqMeasure (P : Measure Ω)
      ((P : Measure Ω).withDensity M) ≤ B := by
  have hf : (∫⁻ x, M x ∂(P : Measure Ω)) ≠ ∞ := by rw [hmass]; simp
  have hAE := ae_lt_top hM hf
  let L : Ω → ℝ := fun x => (M x).toReal
  have hL : Measurable L := hM.ennreal_toReal
  have hL0 (x : Ω) : 0 ≤ L x := ENNReal.toReal_nonneg
  have heq : (fun x => ENNReal.ofReal (L x)) =ᵐ[(P : Measure Ω)] M := by
    filter_upwards [hAE] with x hx
    exact ENNReal.ofReal_toReal (ne_of_lt hx)
  have heq2 : (fun x => ENNReal.ofReal (L x ^ 2)) =ᵐ[(P : Measure Ω)] (fun x => M x ^ 2) := by
    filter_upwards [heq] with x hx
    rw [ENNReal.ofReal_pow (hL0 x), hx]
  have hlin : (∫⁻ x, ENNReal.ofReal (L x) ∂(P : Measure Ω)) = 1 :=
    (lintegral_congr_ae heq).trans hmass
  have hlin2 : (∫⁻ x, ENNReal.ofReal (L x ^ 2) ∂(P : Measure Ω)) =
      ∫⁻ x, M x ^ 2 ∂(P : Measure Ω) := lintegral_congr_ae heq2
  have hi : Integrable L (P : Measure Ω) := by
    refine ⟨hL.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hL0)).mpr ?_⟩
    rw [hlin]
    exact ENNReal.one_lt_top
  have hi2 : Integrable (fun x => L x ^ 2) (P : Measure Ω) := by
    refine ⟨(hL.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => sq_nonneg (L x))).mpr ?_⟩
    rw [hlin2]
    exact lt_of_le_of_lt hsecond ENNReal.ofReal_lt_top
  have hmean : (∫ x, L x ∂(P : Measure Ω)) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hL0)
      hL.aestronglyMeasurable, hlin]
    simp
  have hs : (∫ x, L x ^ 2 ∂(P : Measure Ω)) ≤ Real.exp B := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => sq_nonneg (L x)) (hL.pow_const 2).aestronglyMeasurable, hlin2]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsecond
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos B).le] using h
  have hprob : IsProbabilityMeasure ((P : Measure Ω).withDensity M) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ]
    simpa only [Measure.restrict_univ] using hmass
  let Q : ProbabilityMeasure Ω := ⟨(P : Measure Ω).withDensity M, hprob⟩
  have hQ : (Q : Measure Ω) = (P : Measure Ω).withDensity (fun x => ENNReal.ofReal (L x)) :=
    withDensity_congr_ae heq.symm
  exact HellingerDensityBridge.hellinger_measure_le_of_second_moment_exp
    P Q L hL hL0 hi hi2 hmean hQ B hs

end Papers.GeneralFunctional.ExtendedHellingerComponents
