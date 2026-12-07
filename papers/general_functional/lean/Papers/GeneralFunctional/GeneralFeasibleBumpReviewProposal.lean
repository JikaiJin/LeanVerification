module

public import Papers.GeneralFunctional.BumpPresentationComponents
public import Papers.GeneralFunctional.BumpPathComponents

/-!
# GeneralFeasibleBumpReviewProposal

Existing source interfaces and checked proofs, exported through the module system.
-/

public section

/-!
General modulated feasibility and full-radius actual probability laws, density representations and compatible presentations. No finite T-norm condition is imposed on these structural conclusions.
-/

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.GeneralFeasibleBumpReviewProposal

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- Fix [reference measure](hyp:μ), [covariate reference measure](hyp:μZ), [training density selector assigning a raw density to each training law](hyp:p), [target density selector assigning a raw density to each target law](hyp:q), [law-pair model](hyp:model), [base training law](hyp:P), [base target law](hyp:Q), [raw joint direction](hyp:d). Assume [measurability and integrability of both raw direction components](hyp:hRaw); [zero masses and bounded density witnesses for both signed directions, together with a common positive feasible law-path radius and finite density distances](hyp:hJoint). Then [both supplied raw densities are measurable, integrable and essentially bounded, by identifying them almost everywhere with the original feasible-direction bounded witnesses; no direction gauge is used](goal). -/
lemma bounded_raw_densities_of_jointPerturbation
    (μ : Measure (Z × W)) (μZ : Measure Z)
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (q : ProbabilityMeasure Z → Z → ℝ)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (d : RawDirection Z W)
    (hRaw : Measurable d.1 ∧ Integrable d.1 μ ∧
      Measurable d.2 ∧ Integrable d.2 μZ)
    (hJoint : Definitions.JointPerturbation μ μZ p q model P Q
      (μ.withDensityᵥ d.1) (μZ.withDensityᵥ d.2)) :
    (Measurable d.1 ∧ Integrable d.1 μ ∧ eLpNorm d.1 ⊤ μ < ⊤) ∧
      (Measurable d.2 ∧ Integrable d.2 μZ ∧ eLpNorm d.2 ⊤ μZ < ⊤) := by
  obtain ⟨g,_hgm,hgi,hgEq,hgb⟩ := hJoint.density.2.2.1
  obtain ⟨k,_hkm,hki,hkEq,hkb⟩ := hJoint.density.2.2.2
  have hgAE : d.1 =ᵐ[μ] g :=
    hRaw.2.1.ae_eq_of_withDensityᵥ_eq hgi hgEq.symm
  have hkAE : d.2 =ᵐ[μZ] k :=
    hRaw.2.2.2.ae_eq_of_withDensityᵥ_eq hki hkEq.symm
  exact ⟨⟨hRaw.1,hRaw.2.1,(eLpNorm_congr_ae hgAE).trans_lt hgb⟩,
    ⟨hRaw.2.2.1,hRaw.2.2.2,(eLpNorm_congr_ae hkAE).trans_lt hkb⟩⟩

variable {Z₁ Z₂ : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂]

/-- Fix [first-coordinate reference measure](hyp:μ₁), [second-coordinate reference measure](hyp:μ₂), [outcome reference measure](hyp:μW), [training slice class](hyp:M), [training density selector assigning a raw density to each training law](hyp:p), [target density selector assigning a raw density to each target law](hyp:q), [source law-pair coupling relation](hyp:coupling), [base training law](hyp:P), [base target law](hyp:Q), [raw joint direction](hyp:d), [modulation radius](hyp:rmod), [first-coordinate multiplier](hyp:ψ), [positive multiplier bound](hyp:C). Assume [membership of the anchor pair in the model, representation by its selected densities, and almost-everywhere admissibility and integrability of the selected slices](hyp:hAnchor); [measurability and integrability of both raw direction components](hyp:hRaw); [the original feasible joint perturbation together with a positive rmod such that every measurable centered multiplier bounded by one gives model probability laws throughout |t| ≤ rmod](hyp:hMod); [measurability and the pointwise bound |ψ| ≤ C with C positive](hyp:hψ); [zero total mass of both modulated signed measures](hyp:hCenter). Then [the modulated signed measures form a feasible joint perturbation and, at every time in the full closed radius C⁻¹*rmod, actual model laws realize the increments, both literal affine densities represent those laws, and both selected-density distances from the anchor are finite; no finite T-norm premise is used](goal). -/
lemma original_path_prerequisites_without_TNorm
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (Q : ProbabilityMeasure (Z₁ × Z₂))
    (hAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M
      (feasibleModel μ₁ μ₂ μW M p q coupling) P Q (p P) (q Q))
    (d : RawDirection (Z₁ × Z₂) W) (rmod : ℝ)
    (hRaw : Measurable d.1 ∧ Integrable d.1 ((μ₁.prod μ₂).prod μW) ∧
      Measurable d.2 ∧ Integrable d.2 (μ₁.prod μ₂))
    (hMod : Assumptions.BumpModulationClosure μ₁ μ₂ μW p q
      (feasibleModel μ₁ μ₂ μW M p q coupling) P Q d rmod)
    (ψ : Z₁ → ℝ) (C : ℝ) (hψ : Assumptions.BumpFunctionBounded ψ C)
    (hCenter : RawCentered μ₁ μ₂ μW (modulateRaw ψ d)) :
    Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
      p q (feasibleModel μ₁ μ₂ μW M p q coupling) P Q
      (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1)
      ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) ∧
    (∀ s : ℝ, |s| ≤ C⁻¹*rmod →
      ∃ A : ProbabilityMeasure ((Z₁ × Z₂) × W),
      ∃ B : ProbabilityMeasure (Z₁ × Z₂),
        (A : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure +
          s • (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) ∧
        (B : Measure _).toSignedMeasure = (Q : Measure _).toSignedMeasure +
          s • ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) ∧
        (A,B) ∈ feasibleModel μ₁ μ₂ μW M p q coupling ∧
        RepresentsDensity ((μ₁.prod μ₂).prod μW) A
          (Definitions.affineDensity (p P) (modulateRaw ψ d).1 s) ∧
        RepresentsDensity (μ₁.prod μ₂) B
          (Definitions.affineDensity (q Q) (modulateRaw ψ d).2 s) ∧
        densityDistance ((μ₁.prod μ₂).prod μW) (p A) (p P) < ⊤ ∧
        densityDistance (μ₁.prod μ₂) (q B) (q Q) < ⊤) := by
  let model := feasibleModel μ₁ μ₂ μW M p q coupling
  have hrep : ∀ AB ∈ model,
      RepresentsDensity ((μ₁.prod μ₂).prod μW) AB.1 (p AB.1) ∧
      RepresentsDensity (μ₁.prod μ₂) AB.2 (q AB.2) := by
    intro AB hAB
    obtain ⟨hp,hq,_⟩ := hAB
    exact ⟨hp,hq⟩
  obtain ⟨hdg,hdk⟩ := bounded_raw_densities_of_jointPerturbation
    ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q model P Q d hRaw hMod.1
  refine ⟨?_,?_⟩
  · exact BumpPathComponents.modulated_joint_perturbation
      μ₁ μ₂ μW model p q P Q hAnchor.2.1 hAnchor.2.2.1 hrep
      d rmod hdg hdk hMod.2.1 ψ C hψ hCenter
  · intro s hs
    exact BumpPathComponents.full_modulated_endpoint_laws
      μ₁ μ₂ μW model p q P Q hAnchor.2.1 hAnchor.2.2.1 hrep
      d rmod hdg hdk hMod.2.1 ψ C hψ hCenter s hs

/-- Fix [first-coordinate reference measure](hyp:μ₁), [second-coordinate reference measure](hyp:μ₂), [outcome reference measure](hyp:μW), [training slice class](hyp:M), [training density selector assigning a raw density to each training law](hyp:p), [target density selector assigning a raw density to each target law](hyp:q), [source law-pair coupling relation](hyp:coupling), [base training law](hyp:P), [base target law](hyp:Q), [raw joint direction](hyp:d), [modulation radius](hyp:rmod). Assume [convexity of the original training slice class](hyp:hM); [membership of the anchor pair in the model, representation by its selected densities, and almost-everywhere admissibility and integrability of the selected slices](hyp:hAnchor); [measurability and integrability of both raw direction components](hyp:hRaw); [the original feasible joint perturbation together with a positive rmod such that every measurable centered multiplier bounded by one gives model probability laws throughout |t| ≤ rmod](hyp:hMod). Then [compatible anchor and direction versions present the original law path and all centered bounded modulations on the complete stated modulation radius, without a finite T-norm premise](goal). -/
lemma full_compatible_presentations_without_TNorm
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ)) (hM : Convex ℝ M)
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (Q : ProbabilityMeasure (Z₁ × Z₂))
    (hAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M
      (feasibleModel μ₁ μ₂ μW M p q coupling) P Q (p P) (q Q))
    (d : RawDirection (Z₁ × Z₂) W) (rmod : ℝ)
    (hRaw : Measurable d.1 ∧ Integrable d.1 ((μ₁.prod μ₂).prod μW) ∧
      Measurable d.2 ∧ Integrable d.2 (μ₁.prod μ₂))
    (hMod : Assumptions.BumpModulationClosure μ₁ μ₂ μW p q
      (feasibleModel μ₁ μ₂ μW M p q coupling) P Q d rmod) :
    BumpPresentationComponents.Full.CompatibleBumpPresentations
      μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling)
      P Q (p P) (q Q) d rmod := by
  exact BumpPresentationComponents.Full.full_compatible_presentations
    μ₁ μ₂ μW M hM p q coupling P Q d
    hRaw.1 hRaw.2.2.1 hRaw.2.1 hRaw.2.2.2 hAnchor rmod hMod

end Papers.GeneralFunctional.GeneralFeasibleBumpReviewProposal

#print axioms Papers.GeneralFunctional.GeneralFeasibleBumpReviewProposal.bounded_raw_densities_of_jointPerturbation
#print axioms Papers.GeneralFunctional.GeneralFeasibleBumpReviewProposal.original_path_prerequisites_without_TNorm
#print axioms Papers.GeneralFunctional.GeneralFeasibleBumpReviewProposal.full_compatible_presentations_without_TNorm
