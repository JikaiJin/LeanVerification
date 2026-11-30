module

public import Papers.GeneralFunctional.Helpers.GeneralReadings
public import Papers.GeneralFunctional.GeneralUpperBiasComponents
public import Papers.GeneralFunctional.BoundedAuxiliaryUpperComponents

/-!
# General finite-sample first-order debiasing bound
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional


-- @env: S1
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
  (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
  (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
  (p : Z × W → ℝ) (hp : RepresentsDensity (μZ.prod μW) P p)
  (ρ : Z × W → ℝ → ℝ) (m₁ : Z → (Z → ℝ) → ℝ)
  (γ γhat αhat : Z → ℝ) (domain : Set (Z → ℝ))
  (extension : StrongDual ℝ (PopulationL2 P))

local notation "νm" => (Definitions.RieszRepresenter P extension : Z → ℝ)
local notation "α" => (fun z => -νm z / conditionalScoreDerivative μW p ρ γ z)

set_option maxHeartbeats 1000000 in
set_option linter.unusedVariables false in
/-- The auxiliary function is the literal negative quotient of the fixed Riesz representer and the conditional mean score derivative. Assume [a dense linear domain of measurable L2 functions](hyp:h_domain), with [the true and fitted regressions in that domain](hyp:h_true,h_fit). Require [linearity of each moment map on the domain](hyp:h_linear), [agreement of the continuous L2 extension with target moment integrals](hyp:h_extension), and [a nonzero derivative of the conditional mean score at the true regression almost everywhere](hyp:h_nonzero). Use [an integrable true score with zero conditional mean](hyp:h_score), [measurable fitted score, auxiliary fit and fitted moment](hyp:h_measurable), [pointwise uniform auxiliary and fitted-moment bounds](hyp:h_uniform), and [the fitted-score L2 bound](hyp:h_moment). Assume [integrable score sections with a common conditional-mean Lipschitz bound](hyp:h_lipschitz) and [the quadratic conditional-mean remainder bound](hyp:h_remainder). At [a positive sample count](hyp:hN), take [nonnegative nuisance-error radii](hyp:εγ,εα) with [the regression radius inside the remainder ball](hyp:h_radius) and [the actual training-marginal L2 accuracy bounds](hyp:h_accuracy). Let [the failure parameter delta be positive](hyp:hδ). Then [the complete probability upper bound and its affine-score improvement hold for the actual independent two-sample evaluation law](goal). The error threshold is sqrt(2/delta)*(Cρ₁*εγ*εα + A*Cρ₂*εγ^2 + (Cm+A*Cρ₀)/sqrt(N)). In the affine subcase the conditional mean remainder vanishes and the squared-regression term drops out. Fitted functions are fixed in this statement, and every positive delta is allowed. This preserved interface applies its pointwise bound and fitted accuracy assumption to that literal quotient. -/
theorem UpperBoundGeneralSelectedQuotient
    (h_domain : Assumptions.IsDenseFunctionDomain P domain)
    (h_true : γ ∈ domain) (h_fit : γhat ∈ domain)
    (h_linear : ∀ z, LinearOnDomain domain (m₁ z))
    (h_extension : ∀ h ∈ domain,
      ∃ hh : MemLp h 2 (trainingMarginal P : Measure Z),
        extension (hh.toLp h) = ∫ z, m₁ z h ∂(Q : Measure Z))
    (h_nonzero : Assumptions.ScoreDerivativeNonzero P μZ μW p hp ρ γ)
    (h_score : Integrable (fun o => ρ o (γ o.1)) (P : Measure (Z × W)) ∧
      Definitions.ScoreMoment P (fun _ => γ) ρ)
    (h_measurable : Measurable (fun o => ρ o (γhat o.1)) ∧ Measurable αhat ∧
      Measurable (fun z => m₁ z γhat))
    (A Cm Cρ₀ Cρ₁ Cρ₂ rρ₂ : ℝ)
    (h_uniform : Assumptions.UpperUniformBounds m₁ γhat αhat α A Cm)
    (h_moment : Assumptions.UpperScoreSecondMoment P ρ γhat Cρ₀)
    (h_lipschitz : Assumptions.UpperScoreMeanLipschitz P μW p ρ γ γhat Cρ₁)
    (h_remainder : Assumptions.UpperScoreSecondOrderRemainder P μW p ρ γ domain Cρ₂ rρ₂)
    (N : ℕ) (hN : 0 < N) (εγ εα : ℝ≥0)
    (h_radius : Assumptions.UpperErrorRadius εγ rρ₂)
    (h_accuracy : Assumptions.UpperNuisanceAccuracy P γ α γhat αhat εγ εα)
    (δ : ℝ) (hδ : 0 < δ) :
    -- @realizes C_\delta(explicit finite probability constant sqrt 2/delta)
    let Cδ := Real.sqrt (2 / δ)
    (0 < Cδ ∧ (jointSampleLaw P Q N).real
      {sample | |Definitions.DmlEstimator N hN m₁ ρ γhat αhat sample.1 sample.2 -
        Definitions.CsTargetFunctional m₁ (fun _ => γ) P Q| ≤
          Cδ * (Cρ₁ * (εγ : ℝ) * (εα : ℝ) + A * Cρ₂ * (εγ : ℝ) ^ 2 +
            (Cm + A * Cρ₀) * (Real.sqrt N)⁻¹)} ≥ 1 - δ) ∧
    (Assumptions.UpperAffineSubcase ρ →
      (∀ g ∈ domain, MemLp g 2 (trainingMarginal P : Measure Z) →
        ∀ᵐ o ∂(P : Measure (Z × W)),
          (P : Measure (Z × W))[fun x => ρ x (g x.1) - ρ x (γ x.1)-
            conditionalScoreDerivative μW p ρ γ x.1 * (g x.1 - γ x.1) |
              MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)] o = 0) ∧
      (jointSampleLaw P Q N).real
        {sample | |Definitions.DmlEstimator N hN m₁ ρ γhat αhat sample.1 sample.2 -
          Definitions.CsTargetFunctional m₁ (fun _ => γ) P Q| ≤
            Cδ * (Cρ₁ * (εγ : ℝ) * (εα : ℝ) + (Cm + A * Cρ₀) * (Real.sqrt N)⁻¹)} ≥ 1 - δ)
              := by
  have hA : 0 ≤ A := h_uniform.1
  have hC1 : 0 ≤ Cρ₁ := h_lipschitz.1
  have hC2 : 0 ≤ Cρ₂ := h_remainder.1
  let B := Cρ₁*(εγ : ℝ)*(εα : ℝ)+A*Cρ₂*(εγ : ℝ)^2
  have hBias : |(∫ z, m₁ z γhat ∂(Q : Measure Z))+(∫ o, αhat o.1*ρ o (γhat o.1) ∂(P : Measure (Z × W)))-
      Definitions.CsTargetFunctional m₁ (fun _ => γ) P Q| ≤ B :=
    GeneralUpperBiasComponents.upper_population_bias μZ μW P Q p hp ρ m₁ extension γ γhat αhat domain h_domain h_true h_fit h_extension
      h_nonzero h_score h_measurable A Cm Cρ₀ Cρ₁ Cρ₂ rρ₂ h_uniform h_moment h_lipschitz h_remainder
      εγ εα h_radius h_accuracy
  have hProb := GeneralUpperBiasComponents.upper_probability_from_bias P Q m₁ ρ γhat αhat α A Cm Cρ₀
    (Definitions.CsTargetFunctional m₁ (fun _ => γ) P Q) B h_measurable h_uniform h_moment
    (by dsimp only [B]; positivity) hBias N hN δ hδ
  refine ⟨hProb,?_⟩
  intro hAffine
  have hAll (g : Z → ℝ) : ((P : Measure (Z × W))[fun x => ρ x (g x.1)-ρ x (γ x.1)-
      conditionalScoreDerivative μW p ρ γ x.1*(g x.1-γ x.1) |
        MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)]) =ᵐ[(P : Measure (Z × W))] 0 :=
    GeneralUpperBiasComponents.affine_conditional_remainder_zero μZ μW P p hp ρ γ g h_score.1 h_nonzero hAffine
  have hR0 : Assumptions.UpperScoreSecondOrderRemainder P μW p ρ γ domain 0 rρ₂ := by
    refine ⟨by norm_num,h_remainder.2.1,?_⟩
    intro g hg hmg hrad
    refine ⟨(h_remainder.2.2 g hg hmg hrad).1,?_⟩
    have hAbs : (fun o => |((P : Measure (Z × W))[fun x => ρ x (g x.1)-ρ x (γ x.1)-
        conditionalScoreDerivative μW p ρ γ x.1*(g x.1-γ x.1) |
          MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)]) o|) =ᵐ[(P : Measure (Z × W))] (fun _ => (0 : ℝ)) := by
      filter_upwards [hAll g] with o ho
      simp only [ho,Pi.zero_apply,abs_zero]
    have hInt : (∫ o, |((P : Measure (Z × W))[fun x => ρ x (g x.1)-ρ x (γ x.1)-
        conditionalScoreDerivative μW p ρ γ x.1*(g x.1-γ x.1) |
          MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)]) o| ∂(P : Measure (Z × W))) = 0 :=
      (integral_congr_ae hAbs).trans (integral_zero (Z × W) ℝ)
    simpa only [hInt,zero_mul] using (le_refl (0 : ℝ))
  have hBiasAff := GeneralUpperBiasComponents.upper_population_bias μZ μW P Q p hp ρ m₁ extension γ γhat αhat domain h_domain h_true h_fit h_extension
    h_nonzero h_score h_measurable A Cm Cρ₀ Cρ₁ 0 rρ₂ h_uniform h_moment h_lipschitz hR0
    εγ εα h_radius h_accuracy
  simp only [mul_zero,zero_mul,add_zero] at hBiasAff
  have hProbAff := GeneralUpperBiasComponents.upper_probability_from_bias P Q m₁ ρ γhat αhat α A Cm Cρ₀
    (Definitions.CsTargetFunctional m₁ (fun _ => γ) P Q) (Cρ₁*(εγ : ℝ)*(εα : ℝ)) h_measurable h_uniform h_moment
    (by positivity) hBiasAff N hN δ hδ
  refine ⟨?_,hProbAff.2⟩
  intro g _hg _hmg
  exact hAll g


/-- Use [one chosen auxiliary function](hyp:alpha), [identified with the negative quotient of the fixed Riesz representer and conditional mean score derivative almost everywhere under the training marginal](hyp:h_alpha_version). Assume [a dense linear domain of measurable L2 functions](hyp:h_domain), with [the true and fitted regressions in that domain](hyp:h_true,h_fit). Require [linearity of each moment map on the domain](hyp:h_linear), [agreement of the continuous L2 extension with target moment integrals](hyp:h_extension), and [a nonzero derivative of the conditional mean score at the true regression almost everywhere](hyp:h_nonzero). Use [an integrable true score with zero conditional mean](hyp:h_score), [measurable fitted score, auxiliary fit and fitted moment](hyp:h_measurable), [pointwise uniform auxiliary and fitted-moment bounds](hyp:h_uniform), and [the fitted-score L2 bound](hyp:h_moment). Assume [integrable score sections with a common conditional-mean Lipschitz bound](hyp:h_lipschitz) and [the quadratic conditional-mean remainder bound](hyp:h_remainder). At [a positive sample count](hyp:hN), take [nonnegative nuisance-error radii](hyp:εγ,εα) with [the regression radius inside the remainder ball](hyp:h_radius) and [the actual training-marginal L2 accuracy bounds](hyp:h_accuracy). Let [the failure parameter delta be positive](hyp:hδ). Then [the complete probability upper bound and its affine-score improvement hold for the actual independent two-sample evaluation law](goal). The error threshold is sqrt(2/delta)*(Cρ₁*εγ*εα + A*Cρ₂*εγ^2 + (Cm+A*Cρ₀)/sqrt(N)). In the affine subcase the conditional mean remainder vanishes and the squared-regression term drops out. Fitted functions are fixed in this statement, and every positive delta is allowed. The same chosen version appears in both the uniform bound and fitted accuracy assumptions. -/
theorem UpperBoundGeneral (alpha : Z → ℝ)

    (h_alpha_version : ∀ᵐ z ∂(trainingMarginal P : Measure Z),
      alpha z = -(Definitions.RieszRepresenter P extension : Z → ℝ) z /
        conditionalScoreDerivative μW p ρ γ z)
    (h_domain : Assumptions.IsDenseFunctionDomain P domain)
    (h_true : γ ∈ domain) (h_fit : γhat ∈ domain)
    (h_linear : ∀ z, LinearOnDomain domain (m₁ z))
    (h_extension : ∀ h ∈ domain,
      ∃ hh : MemLp h 2 (trainingMarginal P : Measure Z),
        extension (hh.toLp h) = ∫ z, m₁ z h ∂(Q : Measure Z))
    (h_nonzero : Assumptions.ScoreDerivativeNonzero P μZ μW p hp ρ γ)
    (h_score : Integrable (fun o => ρ o (γ o.1)) (P : Measure (Z × W)) ∧
      Definitions.ScoreMoment P (fun _ => γ) ρ)
    (h_measurable : Measurable (fun o => ρ o (γhat o.1)) ∧ Measurable αhat ∧
      Measurable (fun z => m₁ z γhat))
    (A Cm Cρ₀ Cρ₁ Cρ₂ rρ₂ : ℝ)
    (h_uniform : Assumptions.UpperUniformBounds m₁ γhat αhat alpha A Cm)
    (h_moment : Assumptions.UpperScoreSecondMoment P ρ γhat Cρ₀)
    (h_lipschitz : Assumptions.UpperScoreMeanLipschitz P μW p ρ γ γhat Cρ₁)
    (h_remainder : Assumptions.UpperScoreSecondOrderRemainder P μW p ρ γ domain Cρ₂ rρ₂)
    (N : ℕ) (hN : 0 < N) (εγ εα : ℝ≥0)
    (h_radius : Assumptions.UpperErrorRadius εγ rρ₂)
    (h_accuracy : Assumptions.UpperNuisanceAccuracy P γ alpha γhat αhat εγ εα)
    (δ : ℝ) (hδ : 0 < δ) :
    -- @realizes C_\delta(explicit finite probability constant sqrt 2/delta)
    let Cδ := Real.sqrt (2 / δ)
    (0 < Cδ ∧ (jointSampleLaw P Q N).real
      {sample | |Definitions.DmlEstimator N hN m₁ ρ γhat αhat sample.1 sample.2 -
        Definitions.CsTargetFunctional m₁ (fun _ => γ) P Q| ≤
          Cδ * (Cρ₁ * (εγ : ℝ) * (εα : ℝ) + A * Cρ₂ * (εγ : ℝ) ^ 2 +
            (Cm + A * Cρ₀) * (Real.sqrt N)⁻¹)} ≥ 1 - δ) ∧
    (Assumptions.UpperAffineSubcase ρ →
      (∀ g ∈ domain, MemLp g 2 (trainingMarginal P : Measure Z) →
        ∀ᵐ o ∂(P : Measure (Z × W)),
          (P : Measure (Z × W))[fun x => ρ x (g x.1) - ρ x (γ x.1)-
            conditionalScoreDerivative μW p ρ γ x.1 * (g x.1 - γ x.1) |
              MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)] o = 0) ∧
      (jointSampleLaw P Q N).real
        {sample | |Definitions.DmlEstimator N hN m₁ ρ γhat αhat sample.1 sample.2 -
          Definitions.CsTargetFunctional m₁ (fun _ => γ) P Q| ≤
            Cδ * (Cρ₁ * (εγ : ℝ) * (εα : ℝ) + (Cm + A * Cρ₀) * (Real.sqrt N)⁻¹)} ≥ 1 - δ)
               := by
  exact BoundedAuxiliaryUpperComponents.upper_bound_general_chosen_bounded_version
    μZ μW P Q p hp ρ m₁ γ γhat αhat alpha domain extension h_alpha_version
    h_domain h_true h_fit h_linear h_extension h_nonzero h_score h_measurable
    A Cm Cρ₀ Cρ₁ Cρ₂ rρ₂ h_uniform h_moment h_lipschitz h_remainder
    N hN εγ εα h_radius h_accuracy δ hδ

end Papers.GeneralFunctional
