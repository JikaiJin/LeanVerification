module

public import Papers.GeneralFunctional.Helpers.AENuisanceVersions
public import Papers.GeneralFunctional.Helpers.AEParametricPath
public import Papers.GeneralFunctional.AlignmentV2NonlinearCase2Components

/-!
# Invariant-path membership with almost-everywhere nuisance versions

The step-error bound and transfer to the perturbed training marginal are unchanged.
The endpoint belongs to the norm-error class without exact representative measurability.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.AECase2Membership
open RawCommonVersionsProposal
open Case1FeasibilityComponents ParametricPathComponents

/-- Use [the training signed-direction size function](hyp:normG), [the target signed-direction size function](hyp:normK), [nonnegativity of the first derivative coefficient](hyp:hL₁), [nonnegativity of the Taylor coefficient](hyp:hL₂), [the global and fibre L2 compatibility on each admissible presentation](hyp:hOwner), [the represented regular base at the fixed reference anchors](hyp:hBase), [the direction and time belonging to the regular feasible path domain](hyp:hDom), [the nuisance derivative bounds under the base training marginal](hyp:hBounds), [the nuisance quadratic Taylor bounds](hyp:hTaylor). [Both nuisance L2 changes under the original training marginal are bounded by L₁ n |t| + L₂ t² n², where n is the raw direction size](goal). -/
lemma GenericAnchorActualNuisanceStepError {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (pRaw : (Z₁ × Z₂) × W → ℝ) (qRaw : Z₁ × Z₂ → ℝ)
    (pRef : (Z₁ × Z₂) × W → ℝ) (qRef : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (r ct L₁ L₂ b t : ℝ) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (d : RawDirection (Z₁ × Z₂) W)
    (hOwner : AENuisanceVersions.RawOwner μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) γClass αClass Γγ Γα valueγ valueα)
    (hBase : RegularBase μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) pRef qRef r P Q pRaw qRaw)
    (hDom : Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) pRef qRef
      normG normK r ct P Q pRaw qRaw d b t)
    (hBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P pRef qRef
      normG normK r valueγ valueα L₁ L₂)
    (hTaylor : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P pRef qRef
      normG normK r ct valueγ valueα L₂) :
    let n := rawDirectionNorm μ₁ μ₂ μW normG normK d
    eLpNorm (fun z => rawGamma valueγ (Definitions.affineDensity pRaw d.1 t) (Definitions.affineDensity qRaw d.2 t) z-
      rawGamma valueγ pRaw qRaw z) 2 (trainingMarginal P : Measure (Z₁ × Z₂)) ≤ ENNReal.ofReal (L₁*n*|t|+L₂*t^2*n^2) ∧
    eLpNorm (fun z => rawAlpha valueα (Definitions.affineDensity pRaw d.1 t) (Definitions.affineDensity qRaw d.2 t) z-
      rawAlpha valueα pRaw qRaw z) 2 (trainingMarginal P : Measure (Z₁ × Z₂)) ≤ ENNReal.ofReal (L₁*n*|t|+L₂*t^2*n^2) := by
  have hAt := regular_segment_actual_base μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q
    pRef pRaw qRef qRaw d r b t hDom.2.1 hDom.2.2.1
  have hOwn₀ := AENuisanceVersions.actual_nuisance_versions_raw (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (p := p) (q := q) (coupling := coupling) hOwner P Q pRaw qRaw hBase.1
  have hOwn₁ := AENuisanceVersions.actual_nuisance_versions_raw (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (p := p) (q := q) (coupling := coupling) hOwner
    (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t) (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)
    (Definitions.affineDensity pRaw d.1 t) (Definitions.affineDensity qRaw d.2 t) hAt.1
  have hRepMarg := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW P pRaw hBase.1.2.1
  have hACBase : (trainingMarginal P : Measure _) ≪ μ₁.prod μ₂ := by
    rw [← hRepMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hDg : AEStronglyMeasurable (l2First (μ₁.prod μ₂) (rawGamma valueγ) pRaw qRaw d) (trainingMarginal P : Measure (Z₁ × Z₂)) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) pRaw qRaw d)).aestronglyMeasurable
  have hDa : AEStronglyMeasurable (l2First (μ₁.prod μ₂) (rawAlpha valueα) pRaw qRaw d) (trainingMarginal P : Measure (Z₁ × Z₂)) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawAlpha valueα) pRaw qRaw d)).aestronglyMeasurable
  exact paired_finite_step_error (trainingMarginal P) _ _ _ _ _ _
    (hOwn₀.2.2.1.mono_ac hACBase) (hOwn₁.2.2.1.mono_ac hACBase)
    (hOwn₀.2.2.2.1.mono_ac hACBase) (hOwn₁.2.2.2.1.mono_ac hACBase) hDg hDa
    t L₁ L₂ (rawDirectionNorm μ₁ μ₂ μW normG normK d) hL₁ hL₂ ENNReal.toReal_nonneg
    ((hBounds P Q pRaw qRaw hBase).1 d hDom.1) (hTaylor P Q pRaw qRaw hBase d b t hDom)

/-- Use [the training signed-direction size function](hyp:normG), [the target signed-direction size function](hyp:normK), [nonnegativity of the first derivative coefficient](hyp:hL₁), [nonnegativity of the Taylor coefficient](hyp:hL₂), [the global and fibre L2 compatibility on each admissible presentation](hyp:hOwner), [the represented regular base at the fixed reference anchors](hyp:hBase), [the direction and time belonging to the regular feasible path domain](hyp:hDom), [the nuisance derivative bounds under the base training marginal](hyp:hBounds), [the nuisance quadratic Taylor bounds](hyp:hTaylor), [domination of the endpoint training law by twice the base law](hyp:hTrain), [almost-everywhere invariance of the raw auxiliary along this path](hyp:hAlphaInv), [the nonnegative regression and auxiliary error radii](hyp:εγ,εα), [the doubled first-plus-second-order step error bounded by the regression radius](hyp:hBudget). [The actual signed-law endpoint belongs to the norm-error fitted class at the supplied radii, using the training domination and auxiliary invariance to measure the candidate errors](goal). -/
lemma GenericAnchorAlphaInvariantFittedMembershipAE {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (pRaw : (Z₁ × Z₂) × W → ℝ) (qRaw : Z₁ × Z₂ → ℝ)
    (pRef : (Z₁ × Z₂) × W → ℝ) (qRef : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (r ct L₁ L₂ b t : ℝ) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (d : RawDirection (Z₁ × Z₂) W)
    (hOwner : AENuisanceVersions.RawOwner μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) γClass αClass Γγ Γα valueγ valueα)
    (hBase : RegularBase μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) pRef qRef r P Q pRaw qRaw)
    (hDom : Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) pRef qRef
      normG normK r ct P Q pRaw qRaw d b t)
    (hBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P pRef qRef
      normG normK r valueγ valueα L₁ L₂)
    (hTaylor : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P pRef qRef
      normG normK r ct valueγ valueα L₂)
    (hTrain : (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t : Measure ((Z₁ × Z₂) × W)) ≤
      (2 : ℝ≥0∞) • (P : Measure ((Z₁ × Z₂) × W)))
    (hAlphaInv : rawAlpha valueα (Definitions.affineDensity pRaw d.1 t)
      (Definitions.affineDensity qRaw d.2 t) =ᵐ[μ₁.prod μ₂] rawAlpha valueα pRaw qRaw)
    (εγ εα : ℝ≥0)
    (hBudget : 2*(L₁*rawDirectionNorm μ₁ μ₂ μW normG normK d*|t|+
      L₂*t^2*(rawDirectionNorm μ₁ μ₂ μW normG normK d)^2) ≤ (εγ : ℝ)) :
    (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t,
      signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t) ∈
      LateOwnerSpaceCandidate.normFittedClass (feasibleModel μ₁ μ₂ μW M p q coupling)
        (fun U => Definitions.selectedGamma valueγ (p U))
        (fun U V => Definitions.selectedAlpha valueα (p U) (q V))
        (Definitions.selectedGamma valueγ (p P)) (Definitions.selectedAlpha valueα (p P) (q Q)) εγ εα := by
  have hAt := ParametricPathComponents.regular_segment_actual_base μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q
    pRef pRaw qRef qRaw d r b t hDom.2.1 hDom.2.2.1
  have hErr := GenericAnchorActualNuisanceStepError μ₁ μ₂ μW M p q coupling P Q pRaw qRaw pRef qRef normG normK
    γClass αClass Γγ Γα valueγ valueα r ct L₁ L₂ b t hL₁ hL₂ d hOwner hBase hDom hBounds hTaylor
  apply AEParametricPath.fitted_member_of_transferred_step_errors μ₁ μ₂ μW M p q coupling P _ Q _ pRaw _ qRaw _
    γClass αClass Γγ Γα valueγ valueα hOwner hBase.1 hAt.1 hTrain
    (L₁*rawDirectionNorm μ₁ μ₂ μW normG normK d*|t|+L₂*t^2*(rawDirectionNorm μ₁ μ₂ μW normG normK d)^2)
    0 εγ εα hErr.1 _ hBudget
  · simpa only [mul_zero] using (NNReal.coe_nonneg εα)
  · have hMarg := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW P pRaw hBase.1.2.1
    have hAC : (trainingMarginal P : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂ := by
      rw [← hMarg.2.2]
      exact withDensity_absolutelyContinuous _ _
    have hZero : (fun z => rawAlpha valueα (Definitions.affineDensity pRaw d.1 t)
        (Definitions.affineDensity qRaw d.2 t) z - rawAlpha valueα pRaw qRaw z) =ᵐ[(trainingMarginal P : Measure _)]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [hAlphaInv.filter_mono hAC.ae_le] with z hz
      rw [hz, sub_self]
    rw [eLpNorm_congr_ae hZero]
    simp

end Papers.GeneralFunctional.AECase2Membership
