module

public import Papers.GeneralFunctional.T4

/-!
# The uniform, actual-experiment upper statement used by the overview
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional

/-- For [covariate and outcome carrier types](hyp:Z,W), [the universal upper-bound assertion](goal) quantifies the represented training law, the target law, reference measures, fixed fitted functions, comparison domain, continuous L2 extension and one chosen auxiliary version satisfying the upper-theorem conditions. It retains both probability bounds for every positive sample count and failure parameter, including the affine improvement. It also gives both error-quantile bounds at every quantile strictly between zero and one, with constant sqrt(2/(1-xi)). The chosen auxiliary is identified with the quotient only almost everywhere and is used consistently in the bound and accuracy assumptions. -/
def OverviewUpperStatement (Z W : Type*) [MeasurableSpace Z] [MeasurableSpace W] : Prop :=
  ∀ (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
  (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
  (p : Z × W → ℝ) (hp : RepresentsDensity (μZ.prod μW) P p)
  (ρ : Z × W → ℝ → ℝ) (m₁ : Z → (Z → ℝ) → ℝ)
  (γ γhat αhat alpha : Z → ℝ) (domain : Set (Z → ℝ))
  (extension : StrongDual ℝ (PopulationL2 P))
    (_h_alpha_version : ∀ᵐ z ∂(trainingMarginal P : Measure Z),
      alpha z = -(Definitions.RieszRepresenter P extension : Z → ℝ) z /
        conditionalScoreDerivative μW p ρ γ z)
    (_h_domain : Assumptions.IsDenseFunctionDomain P domain)
    (_h_true : γ ∈ domain) (_h_fit : γhat ∈ domain)
    (_h_linear : ∀ z, LinearOnDomain domain (m₁ z))
    (_h_extension : ∀ h ∈ domain,
      ∃ hh : MemLp h 2 (trainingMarginal P : Measure Z),
        extension (hh.toLp h) = ∫ z, m₁ z h ∂(Q : Measure Z))
    (_h_nonzero : Assumptions.ScoreDerivativeNonzero P μZ μW p hp ρ γ)
    (_h_score : Integrable (fun o => ρ o (γ o.1)) (P : Measure (Z × W)) ∧
      Definitions.ScoreMoment P (fun _ => γ) ρ)
    (_h_measurable : Measurable (fun o => ρ o (γhat o.1)) ∧ Measurable αhat ∧
      Measurable (fun z => m₁ z γhat))
    (A Cm Cρ₀ Cρ₁ Cρ₂ rρ₂ : ℝ)
    (_h_uniform : Assumptions.UpperUniformBounds m₁ γhat αhat alpha A Cm)
    (_h_moment : Assumptions.UpperScoreSecondMoment P ρ γhat Cρ₀)
    (_h_lipschitz : Assumptions.UpperScoreMeanLipschitz P μW p ρ γ γhat Cρ₁)
    (_h_remainder : Assumptions.UpperScoreSecondOrderRemainder P μW p ρ γ domain Cρ₂ rρ₂)
    (N : ℕ) (hN : 0 < N) (εγ εα : ℝ≥0)
    (_h_radius : Assumptions.UpperErrorRadius εγ rρ₂)
    (_h_accuracy : Assumptions.UpperNuisanceAccuracy P γ alpha γhat αhat εγ εα)
    (δ : ℝ) (_hδ : 0 < δ) ,
    (    let Cδ := Real.sqrt (2 / δ)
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
            Cδ * (Cρ₁ * (εγ : ℝ) * (εα : ℝ) + (Cm + A * Cρ₀) * (Real.sqrt N)⁻¹)} ≥ 1 - δ)) ∧
    (∀ ξ : ℝ, 0 < ξ → ξ < 1 →
      ENNReal.ofReal (absoluteErrorQuantile (jointSampleLaw P Q N)
        (fun sample => Definitions.DmlEstimator N hN m₁ ρ γhat αhat sample.1 sample.2)
        (Definitions.CsTargetFunctional m₁ (fun _ => γ) P Q) ξ) ≤
      ENNReal.ofReal (Real.sqrt (2 / (1 - ξ)) *
        (Cρ₁ * (εγ : ℝ) * (εα : ℝ) + A * Cρ₂ * (εγ : ℝ) ^ 2+
          (Cm + A * Cρ₀) * (Real.sqrt N)⁻¹))) ∧
    (Assumptions.UpperAffineSubcase ρ → ∀ ξ : ℝ, 0 < ξ → ξ < 1 →
      ENNReal.ofReal (absoluteErrorQuantile (jointSampleLaw P Q N)
        (fun sample => Definitions.DmlEstimator N hN m₁ ρ γhat αhat sample.1 sample.2)
        (Definitions.CsTargetFunctional m₁ (fun _ => γ) P Q) ξ) ≤
      ENNReal.ofReal (Real.sqrt (2 / (1 - ξ)) *
        (Cρ₁ * (εγ : ℝ) * (εα : ℝ) + (Cm + A * Cρ₀) * (Real.sqrt N)⁻¹)))

/-- [The universal upper-bound assertion](goal) holds with the complete probability and quantile conclusions, including the affine-score improvement. The claim ranges over the actual independent evaluation experiments and all fixed fits and nuisance radii meeting the common assumptions, with the same chosen auxiliary version throughout. -/
lemma overviewUpperStatement {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] :
    OverviewUpperStatement Z W := by
  intro μZ μW _ _ P Q p hp ρ m₁ γ γhat αhat alpha domain extension h_alpha_version h_domain h_true h_fit h_linear h_extension
    h_nonzero h_score h_measurable A Cm Cρ₀ Cρ₁ Cρ₂ rρ₂ h_uniform h_moment h_lipschitz h_remainder
    N hN εγ εα h_radius h_accuracy δ hδ
  have hT (d : ℝ) (hd : 0 < d) := UpperBoundGeneral μZ μW P Q p hp ρ m₁ γ γhat αhat domain extension alpha h_alpha_version
    h_domain h_true h_fit h_linear h_extension h_nonzero h_score h_measurable A Cm Cρ₀ Cρ₁ Cρ₂ rρ₂
    h_uniform h_moment h_lipschitz h_remainder N hN εγ εα h_radius h_accuracy d hd
  refine ⟨hT δ hδ,?_,?_⟩
  · intro ξ hξ hξ1
    have hcut := (hT (1-ξ) (sub_pos.mpr hξ1)).1.2
    have hc : (1-(1-ξ) : ℝ) = ξ := by ring
    rw [hc] at hcut
    exact ENNReal.ofReal_le_ofReal
      (UpperQuantileComponents.absolute_error_quantile_le_of_cdf_ge _ _ _ ξ _ hξ hcut)
  · intro hAffine ξ hξ hξ1
    have hcut := ((hT (1-ξ) (sub_pos.mpr hξ1)).2 hAffine).2
    have hc : (1-(1-ξ) : ℝ) = ξ := by ring
    rw [hc] at hcut
    exact ENNReal.ofReal_le_ofReal
      (UpperQuantileComponents.absolute_error_quantile_le_of_cdf_ge _ _ _ ξ _ hξ hcut)

end Papers.GeneralFunctional
