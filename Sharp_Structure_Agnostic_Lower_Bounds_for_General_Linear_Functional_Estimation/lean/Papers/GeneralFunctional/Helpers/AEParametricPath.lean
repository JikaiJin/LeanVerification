module

public import Papers.GeneralFunctional.Helpers.AENuisanceVersions
public import Papers.GeneralFunctional.ParametricPathComponents

/-!
# Parametric path error bounds with a.e. nuisance versions

The analytic step-error and marginal-transfer calculations are preserved.
Only their selected-version certificate and fitted-class membership are changed.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.AEParametricPath
open ParametricPathComponents

/-- Assume [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [nonnegativity `0 ≤ L₁`](hyp:hL₁), and [nonnegativity `0 ≤ L₂`](hyp:hL₂), and [global and fibre L2 compatibility on each admissible presentation](hyp:hOwner), and [admissibility and both essential density distances lying within the anchor cap (`RegularBase μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q) r P Q pRaw qRaw`)](hyp:hBase), and [a finite locally feasible direction, a regular segment containing the given time, and the path-size cap on absolute time times direction size (`Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q) normG normK r ct P Q pRaw qRaw d b t`)](hyp:hDom), and [the fixed-anchor essential-norm bounds on the sums of both first and both mixed nuisance derivatives, with one and two direction-size factors respectively (`Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P (p P) (q Q) normG normK r valueγ valueα L₁ L₂`)](hyp:hBounds), and [the sum of both fixed-anchor L2 Taylor errors bounded by the quadratic coefficient times squared time and squared direction size on admitted paths (`Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P (p P) (q Q) normG normK r ct valueγ valueα L₂`)](hyp:hTaylor). Then [Each actual regression and auxiliary L2 step error under the base training marginal is at most L₁ n|t|+L₂t²n², where n is the raw direction norm](goal).

The conclusion in notation is `have n := rawDirectionNorm μ₁ μ₂ μW normG normK d; eLpNorm (fun z => rawGamma valueγ (Definitions.affineDensity pRaw d.1 t) (Definitions.affineDensity qRaw d.2 t) z - rawGamma valueγ pRaw qRaw z) 2 ↑(trainingMarginal P) ≤ ENNReal.ofReal (L₁ * n * |t| + L₂ * t ^ 2 * n ^ 2) ∧ eLpNorm (fun z => rawAlpha valueα (Definitions.affineDensity pRaw d.1 t) (Definitions.affineDensity qRaw d.2 t) z - rawAlpha valueα pRaw qRaw z) 2 ↑(trainingMarginal P) ≤ ENNReal.ofReal (L₁ * n * |t| + L₂ * t ^ 2 * n ^ 2)`. -/
lemma actual_nuisance_step_error {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (pRaw : (Z₁ × Z₂) × W → ℝ) (qRaw : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (r ct L₁ L₂ b t : ℝ) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (d : RawDirection (Z₁ × Z₂) W)
    (hOwner : AENuisanceVersions.RawOwner μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) γClass αClass Γγ Γα valueγ valueα)
    (hBase : RegularBase μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q) r P Q pRaw qRaw)
    (hDom : Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q)
      normG normK r ct P Q pRaw qRaw d b t)
    (hBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P (p P) (q Q)
      normG normK r valueγ valueα L₁ L₂)
    (hTaylor : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P (p P) (q Q)
      normG normK r ct valueγ valueα L₂) :
    let n := rawDirectionNorm μ₁ μ₂ μW normG normK d
    eLpNorm (fun z => rawGamma valueγ (Definitions.affineDensity pRaw d.1 t) (Definitions.affineDensity qRaw d.2 t) z-
      rawGamma valueγ pRaw qRaw z) 2 (trainingMarginal P : Measure (Z₁ × Z₂)) ≤ ENNReal.ofReal (L₁*n*|t|+L₂*t^2*n^2) ∧
    eLpNorm (fun z => rawAlpha valueα (Definitions.affineDensity pRaw d.1 t) (Definitions.affineDensity qRaw d.2 t) z-
      rawAlpha valueα pRaw qRaw z) 2 (trainingMarginal P : Measure (Z₁ × Z₂)) ≤ ENNReal.ofReal (L₁*n*|t|+L₂*t^2*n^2) := by
  have hAt := regular_segment_actual_base μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q
    (p P) pRaw (q Q) qRaw d r b t hDom.2.1 hDom.2.2.1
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

/-- Assume [global and fibre L2 compatibility on each admissible presentation](hyp:hOwner); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q pBase qBase`)](hyp:hBase); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) R S pCand qCand`)](hyp:hCand); [the numerical bounds `↑R ≤ 2 • ↑P`](hyp:hTrain); [the nonnegative real parameter `εγ`](hyp:εγ,εα); [the numerical bounds `eLpNorm (fun z => rawGamma valueγ pCand qCand z - rawGamma valueγ pBase qBase z) 2 ↑(trainingMarginal P) ≤ ENNReal.ofReal Cg`](hyp:hγ); [the numerical bounds `eLpNorm (fun z => rawAlpha valueα pCand qCand z - rawAlpha valueα pBase qBase z) 2 ↑(trainingMarginal P) ≤ ENNReal.ofReal Ca`](hyp:hα); [the numerical bounds `2 * Cg ≤ ↑εγ`](hyp:hBudgetγ); [the numerical bounds `2 * Ca ≤ ↑εα`](hyp:hBudgetα). Then [The actual endpoint pair belongs to the norm-error fitted class at the two given radii after transferring its stepwise nuisance error bounds](goal).

In notation: `(R, S) ∈ LateOwnerSpaceCandidate.normFittedClass (feasibleModel μ₁ μ₂ μW M p q coupling) (fun U => Definitions.selectedGamma valueγ (p U)) (fun U V => Definitions.selectedAlpha valueα (p U) (q V)) (Definitions.selectedGamma valueγ (p P)) (Definitions.selectedAlpha valueα (p P) (q Q)) εγ εα`. -/
lemma fitted_member_of_transferred_step_errors {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P R : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q S : ProbabilityMeasure (Z₁ × Z₂))
    (pBase pCand : (Z₁ × Z₂) × W → ℝ) (qBase qCand : Z₁ × Z₂ → ℝ)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hOwner : AENuisanceVersions.RawOwner μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) γClass αClass Γγ Γα valueγ valueα)
    (hBase : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q pBase qBase)
    (hCand : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) R S pCand qCand)
    (hTrain : (R : Measure ((Z₁ × Z₂) × W)) ≤ (2 : ℝ≥0∞) • (P : Measure ((Z₁ × Z₂) × W)))
    (Cg Ca : ℝ) (εγ εα : ℝ≥0)
    (hγ : eLpNorm (fun z => rawGamma valueγ pCand qCand z-rawGamma valueγ pBase qBase z) 2
      (trainingMarginal P : Measure (Z₁ × Z₂)) ≤ ENNReal.ofReal Cg)
    (hα : eLpNorm (fun z => rawAlpha valueα pCand qCand z-rawAlpha valueα pBase qBase z) 2
      (trainingMarginal P : Measure (Z₁ × Z₂)) ≤ ENNReal.ofReal Ca)
    (hBudgetγ : 2*Cg ≤ (εγ : ℝ)) (hBudgetα : 2*Ca ≤ (εα : ℝ)) :
    (R,S) ∈ LateOwnerSpaceCandidate.normFittedClass (feasibleModel μ₁ μ₂ μW M p q coupling)
      (fun U => Definitions.selectedGamma valueγ (p U)) (fun U V => Definitions.selectedAlpha valueα (p U) (q V))
      (Definitions.selectedGamma valueγ (p P)) (Definitions.selectedAlpha valueα (p P) (q Q)) εγ εα := by
  have hOwn₀ := AENuisanceVersions.actual_nuisance_versions_raw (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (p := p) (q := q) (coupling := coupling) hOwner P Q pBase qBase hBase
  have hMarg := Case1FeasibilityComponents.training_marginal_domination P R hTrain
  have hRep := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW R pCand hCand.2.1
  have hAC : (trainingMarginal R : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂ := by
    rw [← hRep.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hGe := Case1FeasibilityComponents.l2_transfer_twice _ _ hMarg _ Cg hγ
  have hAe := Case1FeasibilityComponents.l2_transfer_twice _ _ hMarg _ Ca hα
  have hEqG : (fun z => Definitions.selectedGamma valueγ (p P) z-rawGamma valueγ pCand qCand z) =ᵐ[(trainingMarginal R : Measure (Z₁ × Z₂))]
      -(fun z => rawGamma valueγ pCand qCand z-rawGamma valueγ pBase qBase z) := by
    filter_upwards [hOwn₀.2.2.2.2.1.filter_mono hAC.ae_le] with z hz
    change Definitions.selectedGamma valueγ (p P) z-Definitions.selectedGamma valueγ pCand z=
      -(Definitions.selectedGamma valueγ pCand z-Definitions.selectedGamma valueγ pBase z)
    rw [← hz]
    ring
  have hEqA : (fun z => Definitions.selectedAlpha valueα (p P) (q Q) z-rawAlpha valueα pCand qCand z) =ᵐ[(trainingMarginal R : Measure (Z₁ × Z₂))]
      -(fun z => rawAlpha valueα pCand qCand z-rawAlpha valueα pBase qBase z) := by
    filter_upwards [hOwn₀.2.2.2.2.2.filter_mono hAC.ae_le] with z hz
    change Definitions.selectedAlpha valueα (p P) (q Q) z-Definitions.selectedAlpha valueα pCand qCand z=
      -(Definitions.selectedAlpha valueα pCand qCand z-Definitions.selectedAlpha valueα pBase qBase z)
    rw [← hz]
    ring
  have hGfinal : eLpNorm (fun z => Definitions.selectedGamma valueγ (p P) z-Definitions.selectedGamma valueγ pCand z) 2
      (trainingMarginal R : Measure (Z₁ × Z₂)) ≤ (εγ : ℝ≥0∞) := by
    change eLpNorm (fun z => Definitions.selectedGamma valueγ (p P) z-rawGamma valueγ pCand qCand z) 2
      (trainingMarginal R : Measure (Z₁ × Z₂)) ≤ (εγ : ℝ≥0∞)
    rw [eLpNorm_congr_ae hEqG,eLpNorm_neg]
    exact hGe.trans (by simpa using ENNReal.ofReal_le_ofReal hBudgetγ)
  have hAfinal : eLpNorm (fun z => Definitions.selectedAlpha valueα (p P) (q Q) z-Definitions.selectedAlpha valueα pCand qCand z) 2
      (trainingMarginal R : Measure (Z₁ × Z₂)) ≤ (εα : ℝ≥0∞) := by
    change eLpNorm (fun z => Definitions.selectedAlpha valueα (p P) (q Q) z-rawAlpha valueα pCand qCand z) 2
      (trainingMarginal R : Measure (Z₁ × Z₂)) ≤ (εα : ℝ≥0∞)
    rw [eLpNorm_congr_ae hEqA,eLpNorm_neg]
    exact hAe.trans (by simpa using ENNReal.ofReal_le_ofReal hBudgetα)
  exact AENuisanceVersions.norm_membership_of_raw_errors (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (p := p) (q := q) (coupling := coupling) hOwner
    R S pCand qCand hCand _ _ εγ εα hAC hGfinal hAfinal

/-- Assume [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`L₁` is nonnegative](hyp:hL₁); [`L₂` is nonnegative](hyp:hL₂); [`b₀` is positive](hyp:hb₀); [global and fibre L2 compatibility on each admissible presentation](hyp:hOwner); [the base presentation is admissible and both density distances obey the stated neighborhood cap (`RegularBase μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q) r P Q pRaw qRaw`)](hyp:hBase); [the direction is local, the stated segment is regular, absolute time lies within its segment cap, and absolute time times raw direction size is within the common path cap (`Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q) normG normK r ct P Q pRaw qRaw d b t`)](hyp:hDom); [the sums of nuisance first- and second-derivative essential suprema under the anchor marginal are bounded by the stated constants times the corresponding direction sizes (`Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P (p P) (q Q) normG normK r valueγ valueα L₁ L₂`)](hyp:hBounds); [the sum of the two nuisance L2 Taylor remainders under the anchor marginal is bounded by the stated second-order constant times squared time and squared direction size on feasible paths (`Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P (p P) (q Q) normG normK r ct valueγ valueα L₂`)](hyp:hTaylor); [for almost every `x ∂(μ₁.prod μ₂).prod μW`, `b₀` is at most `pRaw x`](hyp:hpLower); [`eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW)` is at most `ENNReal.ofReal B`](hyp:hgBound); [`|t| * B` is at most `b₀`](hyp:hSmall); [the nonnegative radiuss `εγ εα`](hyp:εγ,εα); [`2*(L₁*(rawDirectionNorm μ₁ μ₂ μW normG normK d)*|t|+L₂*t^2*(rawDirectionNorm μ₁ μ₂ μW normG normK d)^2)` is at most `(εγ : ℝ)`](hyp:hBudgetγ); [`2*(L₁*(rawDirectionNorm μ₁ μ₂ μW normG normK d)*|t|+L₂*t^2*(rawDirectionNorm μ₁ μ₂ μW normG normK d)^2)` is at most `(εα : ℝ)`](hyp:hBudgetα). Then [At the stated sufficiently small feasible step, the actual signed-path law pair belongs to the norm-error fitted class](goal). -/
lemma actual_candidate_fitted_of_small_step {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (pRaw : (Z₁ × Z₂) × W → ℝ) (qRaw : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (r ct L₁ L₂ b t b₀ B : ℝ) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hb₀ : 0 < b₀) (d : RawDirection (Z₁ × Z₂) W)
    (hOwner : AENuisanceVersions.RawOwner μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) γClass αClass Γγ Γα valueγ valueα)
    (hBase : RegularBase μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q) r P Q pRaw qRaw)
    (hDom : Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q)
      normG normK r ct P Q pRaw qRaw d b t)
    (hBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P (p P) (q Q)
      normG normK r valueγ valueα L₁ L₂)
    (hTaylor : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P (p P) (q Q)
      normG normK r ct valueγ valueα L₂)
    (hpLower : ∀ᵐ x ∂(μ₁.prod μ₂).prod μW, b₀ ≤ pRaw x)
    (hgBound : eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ ENNReal.ofReal B) (hSmall : |t| * B ≤ b₀)
    (εγ εα : ℝ≥0)
    (hBudgetγ : 2*(L₁*(rawDirectionNorm μ₁ μ₂ μW normG normK d)*|t|+L₂*t^2*(rawDirectionNorm μ₁ μ₂ μW normG normK d)^2) ≤ (εγ : ℝ))
    (hBudgetα : 2*(L₁*(rawDirectionNorm μ₁ μ₂ μW normG normK d)*|t|+L₂*t^2*(rawDirectionNorm μ₁ μ₂ μW normG normK d)^2) ≤ (εα : ℝ)) :
    (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t,signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t) ∈
      LateOwnerSpaceCandidate.normFittedClass (feasibleModel μ₁ μ₂ μW M p q coupling)
        (fun U => Definitions.selectedGamma valueγ (p U)) (fun U V => Definitions.selectedAlpha valueα (p U) (q V))
        (Definitions.selectedGamma valueγ (p P)) (Definitions.selectedAlpha valueα (p P) (q Q)) εγ εα := by
  let R := signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t
  let S := signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t
  let pCand := Definitions.affineDensity pRaw d.1 t
  let qCand := Definitions.affineDensity qRaw d.2 t
  have hAt := regular_segment_actual_base μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q
    (p P) pRaw (q Q) qRaw d r b t hDom.2.1 hDom.2.2.1
  have hError := actual_nuisance_step_error μ₁ μ₂ μW M p q coupling P Q pRaw qRaw normG normK γClass αClass Γγ Γα valueγ valueα
    r ct L₁ L₂ b t hL₁ hL₂ d hOwner hBase hDom hBounds hTaylor
  have hDiff : densityDistance ((μ₁.prod μ₂).prod μW) pCand pRaw ≤ ENNReal.ofReal b₀ :=
    (ParametricPathComponents.affine_distance_of_midpoint_ae ((μ₁.prod μ₂).prod μW) pRaw pRaw d.1 t B Filter.EventuallyEq.rfl hgBound).trans
      (ENNReal.ofReal_le_ofReal hSmall)
  have hTrain := Case1FeasibilityComponents.measure_le_twice ((μ₁.prod μ₂).prod μW) P R pRaw pCand hBase.1.2.1 hAt.1.2.1 b₀ hb₀ hpLower hDiff
  exact fitted_member_of_transferred_step_errors μ₁ μ₂ μW M p q coupling P R Q S pRaw pCand qRaw qCand γClass αClass Γγ Γα valueγ valueα hOwner
    hBase.1 hAt.1 hTrain _ _ εγ εα hError.1 hError.2 hBudgetγ hBudgetα

end Papers.GeneralFunctional.AEParametricPath

