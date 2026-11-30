module
public import Papers.GeneralFunctional.Helpers.GeneralReadings
public import Papers.GeneralFunctional.GeneralUpperBiasComponents
public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.BoundedAuxiliaryUpperComponents
open GeneralUpperBiasComponents

/-- Assume [p represents the training law](hyp:hp), [the chosen auxiliary equals the negative quotient almost everywhere under the training marginal](hyp:hQuot), [a dense measurable L2 domain](hyp:hDomain), and [true and fitted regressions in that domain](hyp:hTrue,hFit). Use [the nonzero conditional score derivative certificate](hyp:hNonzero), [integrability of the true score](hyp:hTrueInt), [measurable fitted score and auxiliary fit](hyp:hMeas), [uniform auxiliary and fitted-moment bounds](hyp:hU), [the fitted-score L2 bound](hyp:hM), and [the integrable quadratic conditional remainder condition](hyp:hR). At [nonnegative error radii](hyp:εγ,εα), assume [the regression radius fits the remainder ball](hyp:hRadius) and [the two nuisance accuracy bounds](hyp:hAccuracy). Then [a measurable weight bounded by A gives the cancellation identity and an auxiliary error no larger than the chosen-version error, with L2 norm at most εα](goal). The chosen auxiliary need not itself be a globally measurable representative. -/
lemma upper_fit_weight_chosen_version {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (p : Z × W → ℝ) (hp : RepresentsDensity (μZ.prod μW) P p)
    (ρ : Z × W → ℝ → ℝ) (m₁ : Z → (Z → ℝ) → ℝ)
    (extension : StrongDual ℝ (PopulationL2 P)) (γ γhat αhat alpha : Z → ℝ) (domain : Set (Z → ℝ))
    (hQuot : ∀ᵐ z ∂(trainingMarginal P : Measure Z),
      alpha z = -(Definitions.RieszRepresenter P extension : Z → ℝ) z /
        conditionalScoreDerivative μW p ρ γ z)
    (hDomain : Assumptions.IsDenseFunctionDomain P domain) (hTrue : γ ∈ domain) (hFit : γhat ∈ domain)
    (hNonzero : Assumptions.ScoreDerivativeNonzero P μZ μW p hp ρ γ)
    (hTrueInt : Integrable (fun o => ρ o (γ o.1)) (P : Measure (Z × W)))
    (hMeas : Measurable (fun o => ρ o (γhat o.1)) ∧ Measurable αhat)
    (A Cm Cρ C2 r2 : ℝ)
    (hU : Assumptions.UpperUniformBounds m₁ γhat αhat
      alpha A Cm)
    (hM : Assumptions.UpperScoreSecondMoment P ρ γhat Cρ)
    (hR : Assumptions.UpperScoreSecondOrderRemainder P μW p ρ γ domain C2 r2)
    (εγ εα : ℝ≥0) (hRadius : Assumptions.UpperErrorRadius εγ r2)
    (hAccuracy : Assumptions.UpperNuisanceAccuracy P γ
      alpha γhat αhat εγ εα) :
    let nu := (Definitions.RieszRepresenter P extension : Z → ℝ)
    let a := conditionalScoreDerivative μW p ρ γ
    ∃ w : Z → ℝ, Measurable w ∧ (∀ z, |w z| ≤ A) ∧
      (∀ᵐ z ∂(trainingMarginal P : Measure Z),
        w z*a z*(γhat z-γ z) = -nu z*(γhat z-γ z) ∧ |αhat z-w z| ≤ |αhat z-alpha z|) ∧
      MemLp (fun z => αhat z-w z) 2 (trainingMarginal P : Measure Z) ∧
      eLpNorm (fun z => αhat z-w z) 2 (trainingMarginal P : Measure Z) ≤ (εα : ℝ≥0∞) := by
  let nu := (Definitions.RieszRepresenter P extension : Z → ℝ)
  let a := conditionalScoreDerivative μW p ρ γ
  let d := fun z => γhat z-γ z
  have hγ := hDomain.2.2.2.1 γ hTrue
  have hγhat := hDomain.2.2.2.1 γhat hFit
  have hFitLp : MemLp (fun o => ρ o (γhat o.1)) 2 (P : Measure (Z × W)) :=
    ⟨hMeas.1.aestronglyMeasurable,hM.2.trans_lt ENNReal.ofReal_lt_top⟩
  have hRad : l2Error (trainingMarginal P : Measure Z) γhat γ ≤ ENNReal.ofReal r2 :=
    hAccuracy.1.trans (by simpa using ENNReal.ofReal_le_ofReal hRadius)
  have hRem := (hR.2.2 γhat hFit hγhat.2 hRad).1
  have hIntU : Integrable (fun o : Z × W => a o.1*d o.1) (P : Measure (Z × W)) := by
    apply (((hFitLp.integrable (by norm_num)).sub hTrueInt).sub hRem).congr
    exact Filter.Eventually.of_forall (fun o => by dsimp only [a,d,Pi.sub_apply]; ring)
  obtain ⟨V,hV,_hVInt,hVEq⟩ := covariate_integrable_measurable_version μZ μW P p (fun z => a z*d z) hp hIntU
  obtain ⟨w,hw,hWB,hRel⟩ := bounded_fit_weight_version (trainingMarginal P : Measure Z) nu d a alpha αhat V A hU.1
    (rieszRepresenter_measurable P extension) (hγhat.1.sub hγ.1) hMeas.2 hV hVEq
    (hNonzero.mono fun _ h => h.2) hQuot
    (fun z => ⟨(hU.2.2 z).1,(hU.2.2 z).2.1⟩)
  have hNorm : eLpNorm (fun z => αhat z-w z) 2 (trainingMarginal P : Measure Z) ≤ (εα : ℝ≥0∞) := by
    apply (eLpNorm_mono_ae ?_).trans hAccuracy.2
    filter_upwards [hRel] with z hz
    simpa only [Real.norm_eq_abs] using hz.2
  refine ⟨w,hw,hWB,hRel,?_,hNorm⟩
  exact ⟨(hMeas.2.sub hw).aestronglyMeasurable,hNorm.trans_lt ENNReal.coe_lt_top⟩

/-- Assume [p represents the training law](hyp:hp), [the chosen auxiliary equals the negative quotient almost everywhere](hyp:hQuot), [a dense measurable L2 domain](hyp:hDomain), [domain membership of the true and fitted regressions](hyp:hTrue,hFit), and [agreement of the continuous L2 extension with the target moment integrals](hyp:hExt). Require [the nonzero conditional score derivative certificate](hyp:hNonzero), [integrability and zero conditional mean of the true score](hyp:hScore), and [measurability of the fitted score, auxiliary fit and moment](hyp:hMeas). Use [uniform bounds on both auxiliary versions and fitted moment](hyp:hU), [the fitted-score L2 bound](hyp:hM), [the conditional-mean Lipschitz bound](hyp:hLip), and [the quadratic conditional remainder condition](hyp:hR). The [nonnegative error radii](hyp:εγ,εα) satisfy [the remainder-ball restriction](hyp:hRadius) and [both nuisance accuracy bounds](hyp:hAccuracy). Then [the absolute population bias is at most C1*εγ*εα + A*C2*εγ^2](goal), using the same chosen auxiliary throughout. -/
lemma upper_population_bias_chosen_version {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z) (p : Z × W → ℝ)
    (hp : RepresentsDensity (μZ.prod μW) P p) (ρ : Z × W → ℝ → ℝ) (m₁ : Z → (Z → ℝ) → ℝ)
    (extension : StrongDual ℝ (PopulationL2 P)) (γ γhat αhat alpha : Z → ℝ) (domain : Set (Z → ℝ))
    (hQuot : ∀ᵐ z ∂(trainingMarginal P : Measure Z),
      alpha z = -(Definitions.RieszRepresenter P extension : Z → ℝ) z /
        conditionalScoreDerivative μW p ρ γ z)
    (hDomain : Assumptions.IsDenseFunctionDomain P domain) (hTrue : γ ∈ domain) (hFit : γhat ∈ domain)
    (hExt : ∀ f ∈ domain, ∃ hf : MemLp f 2 (trainingMarginal P : Measure Z),
      extension (hf.toLp f) = ∫ z, m₁ z f ∂(Q : Measure Z))
    (hNonzero : Assumptions.ScoreDerivativeNonzero P μZ μW p hp ρ γ)
    (hScore : Integrable (fun o => ρ o (γ o.1)) (P : Measure (Z × W)) ∧ Definitions.ScoreMoment P (fun _ => γ) ρ)
    (hMeas : Measurable (fun o => ρ o (γhat o.1)) ∧ Measurable αhat ∧ Measurable (fun z => m₁ z γhat))
    (A Cm Cρ C1 C2 r2 : ℝ)
    (hU : Assumptions.UpperUniformBounds m₁ γhat αhat
      alpha A Cm)
    (hM : Assumptions.UpperScoreSecondMoment P ρ γhat Cρ)
    (hLip : Assumptions.UpperScoreMeanLipschitz P μW p ρ γ γhat C1)
    (hR : Assumptions.UpperScoreSecondOrderRemainder P μW p ρ γ domain C2 r2)
    (εγ εα : ℝ≥0) (hRadius : Assumptions.UpperErrorRadius εγ r2)
    (hAccuracy : Assumptions.UpperNuisanceAccuracy P γ
      alpha γhat αhat εγ εα) :
    |(∫ z, m₁ z γhat ∂(Q : Measure Z))+(∫ o, αhat o.1*ρ o (γhat o.1) ∂(P : Measure (Z × W)))-
      Definitions.CsTargetFunctional m₁ (fun _ => γ) P Q| ≤
        C1*(εγ : ℝ)*(εα : ℝ)+A*C2*(εγ : ℝ)^2 := by
  let nu := (Definitions.RieszRepresenter P extension : Z → ℝ)
  let a := conditionalScoreDerivative μW p ρ γ
  let d := fun z => γhat z-γ z
  obtain ⟨w,hw,hWB,hRel,hErr,hErrB⟩ := upper_fit_weight_chosen_version μZ μW P p hp ρ m₁ extension γ γhat αhat alpha domain hQuot
    hDomain hTrue hFit hNonzero hScore.1 ⟨hMeas.1,hMeas.2.1⟩ A Cm Cρ C2 r2 hU hM hR εγ εα hRadius hAccuracy
  have hγ := hDomain.2.2.2.1 γ hTrue
  have hγhat := hDomain.2.2.2.1 γhat hFit
  have hFitLp : MemLp (fun o => ρ o (γhat o.1)) 2 (P : Measure (Z × W)) :=
    ⟨hMeas.1.aestronglyMeasurable,hM.2.trans_lt ENNReal.ofReal_lt_top⟩
  have hRad : l2Error (trainingMarginal P : Measure Z) γhat γ ≤ ENNReal.ofReal r2 :=
    hAccuracy.1.trans (by simpa using ENNReal.ofReal_le_ofReal hRadius)
  have hRem := hR.2.2 γhat hFit hγhat.2 hRad
  have hMean := fitted_score_condExp_bound μZ μW P p hp ρ γ γhat C1 hScore.1
    (hFitLp.integrable (by norm_num)) hScore.2 hLip
  have hNu : MemLp nu 2 (trainingMarginal P : Measure Z) := Lp.memLp _
  have hDLp : MemLp d 2 (trainingMarginal P : Measure Z) := hγhat.2.sub hγ.2
  have hGeneric := conditional_bias_bound μZ μW P p (fun o => ρ o (γhat o.1)) (fun o => ρ o (γ o.1)) hp
    a nu d αhat w A C1 hU.1 hLip.1 hMeas.2.1 hw (fun z => (hU.2.2 z).1) hWB
    (hFitLp.integrable (by norm_num)) hScore.1 hRem.1 hScore.2 (hRel.mono fun _ h => h.1) hMean
    hNu hDLp hErr εγ εα hAccuracy.1 hErrB
  have hLin := riesz_target_difference P Q m₁ extension domain γ γhat hTrue hFit hExt
  have hRewrite : (∫ z, m₁ z γhat ∂(Q : Measure Z))+(∫ o, αhat o.1*ρ o (γhat o.1) ∂(P : Measure (Z × W)))-
      Definitions.CsTargetFunctional m₁ (fun _ => γ) P Q =
      (∫ z, nu z*d z ∂(trainingMarginal P : Measure Z))+(∫ o, αhat o.1*ρ o (γhat o.1) ∂(P : Measure (Z × W))) := by
    change (∫ z, m₁ z γhat ∂(Q : Measure Z))+(∫ o, αhat o.1*ρ o (γhat o.1) ∂(P : Measure (Z × W)))-
      (∫ z, m₁ z γ ∂(Q : Measure Z)) = _
    rw [← hLin]
    ring
  rw [hRewrite]
  have hReal : (l2Error (trainingMarginal P : Measure Z) γhat γ).toReal ≤ (εγ : ℝ) := by
    simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top hAccuracy.1
  have hSquare : (l2Error (trainingMarginal P : Measure Z) γhat γ).toReal^2 ≤ (εγ : ℝ)^2 := by
    nlinarith [ENNReal.toReal_nonneg (a := l2Error (trainingMarginal P : Measure Z) γhat γ)]
  have hRB := hRem.2.trans (mul_le_mul_of_nonneg_left hSquare hR.1)
  exact hGeneric.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hRB hU.1)).trans_eq (by ring))


variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
  (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
  (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
  (p : Z × W → ℝ) (hp : RepresentsDensity (μZ.prod μW) P p)
  (ρ : Z × W → ℝ → ℝ) (m₁ : Z → (Z → ℝ) → ℝ)
  (γ γhat αhat alpha : Z → ℝ) (domain : Set (Z → ℝ))
  (extension : StrongDual ℝ (PopulationL2 P))

local notation "νm" => (Definitions.RieszRepresenter P extension : Z → ℝ)
local notation "α" => alpha

set_option maxHeartbeats 1000000 in
set_option linter.unusedVariables false in
/-- Use one auxiliary function [identified with the negative quotient of the fixed Riesz representer and conditional mean score derivative almost everywhere under the training marginal](hyp:h_alpha_version). Assume [a dense linear domain of measurable L2 functions](hyp:h_domain), with [the true and fitted regressions in that domain](hyp:h_true,h_fit). Require [linearity of each moment map on the domain](hyp:h_linear), [agreement of the continuous L2 extension with target moment integrals](hyp:h_extension), and [a nonzero derivative of the conditional mean score at the true regression almost everywhere](hyp:h_nonzero). Use [an integrable true score with zero conditional mean](hyp:h_score), [measurable fitted score, auxiliary fit and fitted moment](hyp:h_measurable), [pointwise uniform auxiliary and fitted-moment bounds](hyp:h_uniform), and [the fitted-score L2 bound](hyp:h_moment). Assume [integrable score sections with a common conditional-mean Lipschitz bound](hyp:h_lipschitz) and [the quadratic conditional-mean remainder bound](hyp:h_remainder). At [a positive sample count](hyp:hN), take [nonnegative nuisance-error radii](hyp:εγ,εα) with [the regression radius inside the remainder ball](hyp:h_radius) and [the actual training-marginal L2 accuracy bounds](hyp:h_accuracy). Let [the failure parameter delta be positive](hyp:hδ). Then [the complete probability upper bound and its affine-score improvement hold for the actual independent two-sample evaluation law](goal). The error threshold is sqrt(2/delta)*(Cρ₁*εγ*εα + A*Cρ₂*εγ^2 + (Cm+A*Cρ₀)/sqrt(N)). In the affine subcase the conditional mean remainder vanishes and the squared-regression term drops out. Fitted functions are fixed in this statement, and every positive delta is allowed. The same auxiliary version appears in both its pointwise bound and fitted L2 accuracy condition. -/
theorem upper_bound_general_chosen_bounded_version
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
    upper_population_bias_chosen_version μZ μW P Q p hp ρ m₁ extension γ γhat αhat alpha domain h_alpha_version h_domain h_true h_fit h_extension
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
  have hBiasAff := upper_population_bias_chosen_version μZ μW P Q p hp ρ m₁ extension γ γhat αhat alpha domain h_alpha_version h_domain h_true h_fit h_extension
    h_nonzero h_score h_measurable A Cm Cρ₀ Cρ₁ 0 rρ₂ h_uniform h_moment h_lipschitz hR0
    εγ εα h_radius h_accuracy
  simp only [mul_zero,zero_mul,add_zero] at hBiasAff
  have hProbAff := GeneralUpperBiasComponents.upper_probability_from_bias P Q m₁ ρ γhat αhat α A Cm Cρ₀
    (Definitions.CsTargetFunctional m₁ (fun _ => γ) P Q) (Cρ₁*(εγ : ℝ)*(εα : ℝ)) h_measurable h_uniform h_moment
    (by positivity) hBiasAff N hN δ hδ
  refine ⟨?_,hProbAff.2⟩
  intro g _hg _hmg
  exact hAll g

end Papers.GeneralFunctional.BoundedAuxiliaryUpperComponents
