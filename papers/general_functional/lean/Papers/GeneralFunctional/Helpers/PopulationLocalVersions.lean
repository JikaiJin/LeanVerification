module
public import Papers.GeneralFunctional.Helpers.PopulationRawOwner

/-! Local reference views supplied by the existing regularity and version certificates. -/

@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.PopulationNuisanceVersions

section Generic
variable {Z V : Type*} [MeasurableSpace Z] [MeasurableSpace V]
/-- For [a reference and actual training law](hyp:μ,P), [population and reference versions](hyp:vPop,vRef),
and [their shared raw function](hyp:raw), [the two versions agree under the candidate marginal](goal)
when [their version certificates](hyp:hPop,hRef) and [candidate absolute continuity](hyp:hAC) hold.
This identifies versions; it does not infer reference integrability from population integrability. -/
lemma population_reference_agree
    (μ : Measure Z) (P : ProbabilityMeasure (Z × V))
    (vPop : PopulationL2 P) (vRef : Lp ℝ 2 μ) (raw : Z → ℝ)
    (hPop : Assumptions.IsSelectedL2Version (trainingMarginal P : Measure Z) vPop raw)
    (hRef : Assumptions.IsSelectedL2Version μ vRef raw)
    (hAC : (trainingMarginal P : Measure Z) ≪ μ) :
    (vPop : Z → ℝ) =ᵐ[(trainingMarginal P : Measure Z)] (vRef : Z → ℝ) := by
  exact (selectedVersion_ae_eq vPop raw hPop).symm.trans
    ((selectedVersion_ae_eq vRef raw hRef).filter_mono hAC.ae_le)

/-- For [a reference measure](hyp:μ), [a training law and one population L2 class](hyp:P,vPop), and [two raw versions](hyp:rawA,rawB), assume [both versions represent that same population class](hyp:hA,hB) and [the reference is absolutely continuous with respect to the training marginal](hyp:hReverse). Then [the raw versions agree almost everywhere under the reference measure](goal). This transfers an almost-everywhere identity and does not infer reference-L2 integrability. -/
lemma raw_versions_agree_on_reference
    (μ : Measure Z) (P : ProbabilityMeasure (Z × V))
    (vPop : PopulationL2 P) (rawA rawB : Z → ℝ)
    (hA : Assumptions.IsSelectedL2Version (trainingMarginal P : Measure Z) vPop rawA)
    (hB : Assumptions.IsSelectedL2Version (trainingMarginal P : Measure Z) vPop rawB)
    (hReverse : μ ≪ (trainingMarginal P : Measure Z)) :
    rawA =ᵐ[μ] rawB :=
  (selectedVersions_ae_eq vPop rawA rawB hA hB).filter_mono hReverse.ae_le
end Generic

section LocalRegularity
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞) (r : ℝ)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)

/-- For [training and target laws](hyp:P,Q) with [raw density presentations](hyp:p,q), [twice differentiable nuisance maps](hyp:hC2) at [a regular base with those presentations](hyp:hBase) ensure [the selected raw auxiliary represents its square-integrable presentation class under the product reference measure](goal). -/
lemma regular_alpha_reference_version
    (hC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model phat qhat
      normG normK r valueγ valueα)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (hBase : RegularBase μ₁ μ₂ μW M model phat qhat r P Q p q) :
    Assumptions.IsSelectedL2Version (μ₁.prod μ₂)
      (presentationL2 (μ₁.prod μ₂) (Definitions.selectedAlpha valueα p q))
      (Definitions.selectedAlpha valueα p q) := by
  have hm : MemLp (Definitions.selectedAlpha valueα p q) 2 (μ₁.prod μ₂) :=
    (hC2 P Q p q hBase).2.1
  refine ⟨hm.aestronglyMeasurable, hm, ?_⟩
  simp [presentationL2, hm]
end LocalRegularity
end Papers.GeneralFunctional.PopulationNuisanceVersions
