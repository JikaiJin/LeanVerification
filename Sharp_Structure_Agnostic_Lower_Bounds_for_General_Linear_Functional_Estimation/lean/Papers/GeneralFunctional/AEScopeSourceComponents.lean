module

public import Papers.GeneralFunctional.BumpedSliceL2ReviewProposal
public import Papers.GeneralFunctional.Helpers.TargetRegularity
public import Papers.GeneralFunctional.Case1FeasibilityComponents
public import Papers.GeneralFunctional.EqdVerificationComponents
public import Papers.GeneralFunctional.UnifiedSourceBumpReviewProposal
public import Papers.GeneralFunctional.AteHellingerFoundations
public import Papers.GeneralFunctional.AteFeasibilityComponents
public import Papers.GeneralFunctional.AteSeparationComponents
public import Papers.GeneralFunctional.GeneralUpperBiasComponents

/-!
# AEScopeSourceComponents

Existing source interfaces and checked proofs, exported through the module system.
-/

@[expose] public section

-- EXACT COMPOSITION INPUT formalization/checks/ae_scope_source_predicates/verification/CompleteAEScopeVerification.lean
section SourceTailPart0

/-! Composite source interfaces. Legacy-compatible header because direct production
BumpedSliceL2ReviewProposal has no module declaration. No production header edited. -/

-- BEGIN AEScopeSourcePredicatesDraft.lean
section AEScopePacketPart1

/-! Actual source predicates and almost-everywhere readings. Legacy objects and all old proofs stay.
No new admissible-raw-density AE closure property is inferred from these clauses.
The strengthened source owner makes the already required raw selected outputs
measurable on every admissible presentation, retaining old global/fibre links. -/
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.AEScopeSourcePredicatesDraft
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- Fix [first-coordinate reference](hyp:μ₁), [fibre-coordinate reference](hyp:μ₂), [outcome reference](hyp:μW), [admissible training slice class](hyp:M), [law-pair model](hyp:model), [law-indexed regression L2 classes](hyp:γClass), [law-pair-indexed auxiliary L2 classes](hyp:αClass), [fixed regression fibre L2 map](hyp:Γγ), [fixed auxiliary fibre L2 map](hyp:Γα), [selected raw regression fibre values](hyp:valueγ), [selected raw auxiliary fibre values](hyp:valueα), [statistical training-density selector](hyp:pStat), [statistical target-density selector](hyp:qStat). Then [the owner condition retains the global and fibre L2 selected-version identities and measurability at admissible statistical selectors, and additionally requires both selected raw nuisances to be measurable at every admissible density presentation](goal). -/
def SourceBkOwner1 (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (pStat : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (qStat : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ) : Prop :=
  Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα pStat qStat ∧
  ∀ P Q p q, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q p q →
    Measurable (Definitions.selectedGamma valueγ p) ∧
    Measurable (Definitions.selectedAlpha valueα p q)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint source_owner1_to_legacy in AEScopeSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Fix [first-coordinate reference](hyp:μ₁), [fibre-coordinate reference](hyp:μ₂), [outcome reference](hyp:μW), [admissible training slice class](hyp:M), [law-pair model](hyp:model), [law-indexed regression L2 classes](hyp:γClass), [law-pair-indexed auxiliary L2 classes](hyp:αClass), [fixed regression fibre L2 map](hyp:Γγ), [fixed auxiliary fibre L2 map](hyp:Γα), [selected raw regression fibre values](hyp:valueγ), [selected raw auxiliary fibre values](hyp:valueα), [statistical training-density selector](hyp:pStat), [statistical target-density selector](hyp:qStat), [global/fibre L2 ownership and raw measurability on every admissible presentation](hyp:h). Then [the stronger owner condition implies the original BkOwner1 condition with exactly the same classes, maps and statistical density selectors](goal). -/
lemma source_owner1_to_legacy (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (pStat : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (qStat : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ) (h : SourceBkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα pStat qStat) :
  Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα pStat qStat := h.1

/-- Fix [first-coordinate reference](hyp:μ₁), [fibre-coordinate reference](hyp:μ₂), [outcome reference](hyp:μW), [admissible training slice class](hyp:M), [law-pair model](hyp:model), [law-indexed regression L2 classes](hyp:γClass), [law-pair-indexed auxiliary L2 classes](hyp:αClass), [fixed regression fibre L2 map](hyp:Γγ), [fixed auxiliary fibre L2 map](hyp:Γα), [selected raw regression fibre values](hyp:valueγ), [selected raw auxiliary fibre values](hyp:valueα), [statistical training-density selector](hyp:pStat), [statistical target-density selector](hyp:qStat). Then [the parametric owner condition is the same strengthened SourceBkOwner1 condition, including global and fibre L2 identities and measurable selected raw nuisances for every admissible presentation](goal). -/
def SourceBkOwner2 (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (pStat : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (qStat : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ) : Prop := SourceBkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα pStat qStat

-- keep: Currently unused saved-checkpoint/API compatibility endpoint source_owner2_to_legacy in AEScopeSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Fix [first-coordinate reference](hyp:μ₁), [fibre-coordinate reference](hyp:μ₂), [outcome reference](hyp:μW), [admissible training slice class](hyp:M), [law-pair model](hyp:model), [law-indexed regression L2 classes](hyp:γClass), [law-pair-indexed auxiliary L2 classes](hyp:αClass), [fixed regression fibre L2 map](hyp:Γγ), [fixed auxiliary fibre L2 map](hyp:Γα), [selected raw regression fibre values](hyp:valueγ), [selected raw auxiliary fibre values](hyp:valueα), [statistical training-density selector](hyp:pStat), [statistical target-density selector](hyp:qStat), [the strengthened parametric ownership and raw measurability condition](hyp:h). Then [the strengthened parametric owner condition implies the original BkOwner2 condition](goal). -/
lemma source_owner2_to_legacy (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (pStat : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (qStat : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ) (h : SourceBkOwner2 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα pStat qStat) :
  Assumptions.BkOwner2 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα pStat qStat := h.1


/-- Fix [covariate reference](hyp:μZ), [raw anchor training density](hyp:phat), [closed time cap](hyp:ct), [selected raw regression fibre values](hyp:valueγ), [raw training density direction](hyp:g). Then [at each time with absolute value at most ct, the selected regression along the literal affine density path equals the anchor regression almost everywhere under μZ; the exceptional set may depend on time](goal). -/
def TargetInvariantSubcaseAE (μZ : Measure (Z₁ × Z₂))
    (phat : (Z₁ × Z₂) × W → ℝ) (ct : ℝ)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (g : (Z₁ × Z₂) × W → ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ ct →
    Definitions.selectedGamma valueγ (Definitions.affineDensity phat g t)
      =ᵐ[μZ] Definitions.selectedGamma valueγ phat

-- keep: Currently unused saved-checkpoint/API compatibility endpoint targetInvariant_of_pointwise in AEScopeSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
omit [MeasurableSpace W] in
/-- Fix [covariate reference](hyp:μZ), [raw anchor training density](hyp:phat), [closed time cap](hyp:ct), [selected raw regression fibre values](hyp:valueγ), [raw training density direction](hyp:g), [pointwise selected-regression invariance throughout the closed time range](hyp:h). Then [pointwise regression invariance at every admitted time implies almost-everywhere regression invariance at each such time under μZ](goal). -/
lemma targetInvariant_of_pointwise (μZ : Measure (Z₁ × Z₂))
    (phat : (Z₁ × Z₂) × W → ℝ) (ct : ℝ)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (g : (Z₁ × Z₂) × W → ℝ)
    (h : ∀ t : ℝ, |t| ≤ ct → ∀ z,
      Definitions.selectedGamma valueγ (Definitions.affineDensity phat g t) z =
        Definitions.selectedGamma valueγ phat z) :
    TargetInvariantSubcaseAE μZ phat ct valueγ g :=
  fun t ht => ae_of_all _ (h t ht)

/-- Fix [covariate reference](hyp:μZ), [fixed raw slice-value map](hyp:Γ), [raw training density](hyp:p), [raw target density](hyp:q), [raw training and target direction pair](hyp:d), [closed time cap](hyp:ct). Then [at each time of absolute value at most ct, the fixed slice map evaluated at both affine density paths equals its anchor value almost everywhere under μZ](goal). -/
def BumpedSliceInvarianceSubcaseAE (μZ : Measure (Z₁ × Z₂))
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (ct : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ ct →
    rawEta Γ (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)
      =ᵐ[μZ] rawEta Γ p q

-- keep: Currently unused saved-checkpoint/API compatibility endpoint bumpedInvariant_of_pointwise in AEScopeSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
omit [MeasurableSpace W] in
/-- Fix [covariate reference](hyp:μZ), [fixed raw slice-value map](hyp:Γ), [raw training density](hyp:p), [raw target density](hyp:q), [raw training and target direction pair](hyp:d), [closed time cap](hyp:ct), [pointwise slice-value invariance along both affine paths throughout the closed time range](hyp:h). Then [the original pointwise bumped-slice invariance implies its timewise almost-everywhere counterpart](goal). -/
lemma bumpedInvariant_of_pointwise (μZ : Measure (Z₁ × Z₂))
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (ct : ℝ)
    (h : Assumptions.BumpedSliceInvarianceSubcase Γ p q d ct) :
    BumpedSliceInvarianceSubcaseAE μZ Γ p q d ct :=
  fun t ht => ae_of_all _ (h t ht)

/-- Fix [fibre-coordinate reference](hyp:μ₂), [fixed raw slice-value map](hyp:Γ), [actual admissible slice domain](hyp:admissible). Then [for every fixed outer coordinate and training section, any two admissible target sections give the same fibre function almost everywhere under μ₂](goal).

The ignored q argument is compared as a fibre class on the supplied actual
admissible slice domain; raw representatives may differ on a μ₂-null set. -/
def SliceQIndependenceAE (μ₂ : Measure Z₂)
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (admissible : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Prop) : Prop :=
  ∀ z p q q', admissible z p q → admissible z p q' →
    Γ z p q =ᵐ[μ₂] Γ z p q'

/-- Fix [fibre-coordinate reference](hyp:μ₂), [admissible training slice class](hyp:M), [fixed raw slice-value map](hyp:Γ). Then [the slice map is independent of its target section as a μ₂-almost-everywhere function whenever the training section lies in M and both target sections are μ₂-integrable](goal). -/
-- @node: ass:pin-100
def CanonicalPin67AE (μ₂ : Measure Z₂) (M : Set (Z₂ × W → ℝ))
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) : Prop :=
  SliceQIndependenceAE μ₂ Γ (BumpedSliceL2ReviewProposal.canonicalSliceDomain μ₂ M)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint sliceQIndependence_of_pointwise in AEScopeSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
omit [MeasurableSpace Z₁] [MeasurableSpace W] in
/-- Fix [fibre-coordinate reference](hyp:μ₂), [fixed raw slice-value map](hyp:Γ), [actual admissible slice domain](hyp:admissible), [literal target-section independence on the admissible slice domain](hyp:h). Then [literal equality of the slice functions for admissible target sections implies equality of their μ₂-almost-everywhere classes](goal). -/
lemma sliceQIndependence_of_pointwise (μ₂ : Measure Z₂)
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (admissible : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Prop)
    (h : Assumptions.Pin57 Γ admissible) :
    SliceQIndependenceAE μ₂ Γ admissible := by
  intro z p q q' hp hq
  exact Filter.Eventually.of_forall (congrFun (h z p q q' hp hq))

/-- Fix [law-pair model](hyp:model), [covariate reference](hyp:μZ), [law-pair-indexed nuisance L2 class](hyp:ηClass). Then [for any two model pairs sharing the same training law, the nuisance L2 class is unchanged when the target law changes](goal).

P-only dependence is equality of the statistical classes for actual model
pairs, never literal equality of chosen raw representatives at arbitrary laws. -/
def POnlyOnModel
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (μZ : Measure (Z₁ × Z₂))
    (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 μZ) : Prop :=
  ∀ P Q Q', (P,Q) ∈ model → (P,Q') ∈ model → ηClass P Q = ηClass P Q'

/-- Fix [first-coordinate reference](hyp:μ₁), [fibre-coordinate reference](hyp:μ₂), [outcome reference](hyp:μW), [admissible training slice class](hyp:M), [law-pair model](hyp:model), [law-pair-indexed nuisance L2 class](hyp:ηClass), [fixed raw slice-value map](hyp:Γ). Then [every admissible density presentation gives an almost-everywhere strongly measurable raw slice value agreeing with the statistical nuisance class, and training-law-only dependence of that class on the model implies target-section independence on the canonical admissible slice domain](goal). -/
def SourceBumpedSliceDependenceAE
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂))
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) : Prop :=
  BumpedSliceL2ReviewProposal.SourceAEAgreement μ₁ μ₂ μW M model
      (fun P Q => (ηClass P Q : Z₁ × Z₂ → ℝ)) Γ ∧
    (POnlyOnModel model (μ₁.prod μ₂) ηClass → CanonicalPin67AE μ₂ M Γ)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint canonicalPin67AE_pOnly in AEScopeSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
omit [MeasurableSpace Z₁] [MeasurableSpace W] in
/-- Fix [fibre-coordinate reference](hyp:μ₂), [admissible training slice class](hyp:M), [training-slice-only fibre map](hyp:V). Then [a fibre map that ignores the target section satisfies canonical target-section independence as a μ₂-almost-everywhere equality](goal).

A genuinely q-free fibre map supplies the new class-valued independence. -/
lemma canonicalPin67AE_pOnly (μ₂ : Measure Z₂) (M : Set (Z₂ × W → ℝ))
    (V : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ) :
    CanonicalPin67AE μ₂ M (fun z p _q => V z p) := by
  intro z p q q' hp hq
  exact Filter.Eventually.of_forall fun _ => rfl

/-- Fix [first-coordinate reference](hyp:μ₁), [fibre-coordinate reference](hyp:μ₂), [outcome reference](hyp:μW), [admissible training slice class](hyp:M), [law-pair model](hyp:model), [base training law](hyp:P), [base target law](hyp:Q), [raw training density](hyp:p), [raw target density](hyp:q), [raw training and target direction pair](hyp:d), [segment or rectangle radius](hyp:r). Then [every time with absolute value at most r has a model law pair whose signed measures are the exact affine perturbations and whose displayed affine raw densities form an admissible presentation](goal).

First-derivative assertions require one represented direction segment only. -/
def PresentedSegment
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (r : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ r → ∃ R : ProbabilityMeasure ((Z₁ × Z₂) × W),
    ∃ S : ProbabilityMeasure (Z₁ × Z₂),
      (R : Measure ((Z₁ × Z₂) × W)).toSignedMeasure =
        (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure +
          t • (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) ∧
      (S : Measure (Z₁ × Z₂)).toSignedMeasure =
        (Q : Measure (Z₁ × Z₂)).toSignedMeasure + t • ((μ₁.prod μ₂).withDensityᵥ d.2) ∧
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model R S
        (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)

/-- Fix [first-coordinate reference](hyp:μ₁), [fibre-coordinate reference](hyp:μ₂), [outcome reference](hyp:μW), [admissible training slice class](hyp:M), [law-pair model](hyp:model), [base training law](hyp:P), [base target law](hyp:Q), [raw training density](hyp:p), [raw target density](hyp:q), [raw training and target direction pair](hyp:d), [outer-coordinate modulation function](hyp:ψ). Then [some positive radius gives the complete represented feasible segment along the modulated direction, with both affine raw density witnesses](goal). -/
def Bk4First
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (ψ : Z₁ → ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ PresentedSegment μ₁ μ₂ μW M model P Q p q (modulateRaw ψ d) r

/-- Fix [first-coordinate reference](hyp:μ₁), [fibre-coordinate reference](hyp:μ₂), [outcome reference](hyp:μW), [admissible training slice class](hyp:M), [law-pair model](hyp:model), [base training law](hyp:P), [base target law](hyp:Q), [raw training density](hyp:p), [raw target density](hyp:q), [first raw direction](hyp:d₀), [second raw direction](hyp:d₁), [outer-coordinate modulation function](hyp:ψ). Then [the mixed-derivative bookkeeping condition is exactly the original positive represented two-direction rectangle condition after modulation](goal).

Only the mixed derivative part retains the original two-direction rectangle. -/
def Bk4Mixed
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W) (ψ : Z₁ → ℝ) : Prop :=
  Assumptions.Bk4 μ₁ μ₂ μW M model P Q p q d₀ d₁ ψ

/-- Fix [first-coordinate reference](hyp:μ₁), [fibre-coordinate reference](hyp:μ₂), [outcome reference](hyp:μW), [admissible training slice class](hyp:M), [law-pair model](hyp:model), [base training law](hyp:P), [base target law](hyp:Q), [raw training density](hyp:p), [raw target density](hyp:q), [raw training and target direction pair](hyp:d), [second raw rectangle direction](hyp:e), [segment or rectangle radius](hyp:r), [nonnegativity of the radius](hyp:hr), [the complete signed-law and admissible-density represented rectangle](hyp:h). Then [a represented rectangle with nonnegative radius restricts at zero second coordinate to the complete represented first-direction segment of the same radius](goal). -/
lemma rectangle_to_first_segment
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d e : RawDirection (Z₁ × Z₂) W) (r : ℝ) (hr : 0 ≤ r)
    (h : PresentedRectangle μ₁ μ₂ μW M model P Q p q d e r r) :
    PresentedSegment μ₁ μ₂ μW M model P Q p q d r := by
  intro t ht
  obtain ⟨R,S,hR,hS,hAd⟩ := h t 0 ht (by simpa only [abs_zero] using hr)
  refine ⟨R,S,?_,?_,?_⟩
  · simpa only [zero_smul,add_zero] using hR
  · simpa only [zero_smul,add_zero] using hS
  · have hp0 : Definitions.twoParameterDensity p d.1 e.1 t 0 =
        Definitions.affineDensity p d.1 t := by
      funext x
      simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    have hq0 : Definitions.twoParameterDensity q d.2 e.2 t 0 =
        Definitions.affineDensity q d.2 t := by
      funext x
      simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    rw [hp0,hq0] at hAd
    exact hAd

/-- Fix [first-coordinate reference](hyp:μ₁), [fibre-coordinate reference](hyp:μ₂), [outcome reference](hyp:μW), [admissible training slice class](hyp:M), [law-pair model](hyp:model), [base training law](hyp:P), [base target law](hyp:Q), [raw training density](hyp:p), [raw target density](hyp:q), [first raw direction](hyp:d₀), [second raw direction](hyp:d₁), [outer-coordinate modulation function](hyp:ψ), [a positive represented rectangle along both modulated directions](hyp:h). Then [the original modulated two-direction rectangle condition supplies the first-direction represented segment with a positive radius](goal). -/
lemma legacy_bk4_to_first
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W) (ψ : Z₁ → ℝ)
    (h : Assumptions.Bk4 μ₁ μ₂ μW M model P Q p q d₀ d₁ ψ) :
    Bk4First μ₁ μ₂ μW M model P Q p q d₀ ψ := by
  obtain ⟨r,hr,hrect⟩ := h
  exact ⟨r,hr,rectangle_to_first_segment μ₁ μ₂ μW M model P Q p q
    (modulateRaw ψ d₀) (modulateRaw ψ d₁) r hr.le hrect⟩

end Papers.GeneralFunctional.AEScopeSourcePredicatesDraft



end AEScopePacketPart1
-- END AEScopeSourcePredicatesDraft.lean

-- BEGIN Pin89WeakDomainDraft.lean
section AEScopePacketPart2
open MeasureTheory
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.AEScopeSourcePredicatesDraft
/-- Fix [outer covariate reference](hyp:μX),
[training signed-measure norm function](hyp:normG),
[target signed-measure norm function](hyp:normK). Then [on every represented genuine
weak-density jet, the training norm equals the four-term density and weak-derivative
essential-norm cost under the training reference, and the target norm equals the
two-term cost under the target reference](goal).

This convention specifies no norm values outside the represented weak-jet domains. -/
-- @node: ass:pin-89
def Pin89OnWeakDensityDomain {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (normG : SignedMeasure ((X × ℝ) × ℝ) → ℝ≥0∞)
    (normK : SignedMeasure (X × ℝ) → ℝ≥0∞) : Prop :=
  (∀ (h dxh dyh dyyh : (X × ℝ) × ℝ → ℝ), -- @realizes h(training density)
    WeakTrainingJetDraft.HasWeakTrainingJet μX h dxh dyh dyyh →
    normG (((μX.prod intervalReference).prod intervalReference).withDensityᵥ h) =
      WeakTrainingNormDraft.trainingJetCost μX h dxh dyh dyyh) ∧ -- @realizes H(density h)
  ∀ (k dxk : X × ℝ → ℝ), -- @realizes k(target density)
    WeakDoseJetDraft.HasWeakDoseJet μX k dxk →
    normK ((μX.prod intervalReference).withDensityᵥ k) = -- @realizes K(density k)
      eLpNorm k ⊤ (μX.prod intervalReference) +
        eLpNorm dxk ⊤ (μX.prod intervalReference)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint actual_weak_gauges_realize_source in AEScopeSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Fix [finite outer covariate reference](hyp:μX). Then [the actual training and target weak gauges realize the source norm identities on every represented genuine weak-density jet](goal). -/
lemma actual_weak_gauges_realize_source {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] :
    Pin89OnWeakDensityDomain μX (WeakTrainingNormDraft.weakTrainingGauge μX)
      (WeakDoseNormDraft.weakDoseGauge μX) := by
  exact ⟨fun _ _ _ _ hJet => WeakTrainingNormDraft.gauge_of_weak_jet μX hJet,
    fun _ _ hJet => WeakDoseNormDraft.gauge_of_weak_jet μX hJet⟩
end Papers.GeneralFunctional.AEScopeSourcePredicatesDraft

end AEScopePacketPart2
-- END Pin89WeakDomainDraft.lean


end SourceTailPart0

-- EXACT COMPOSITION INPUT formalization/checks/ae_scope_source_predicates/source_complete_carriers/SourceBk4Carrier.fragment.lean
section SourceTailPart1
/-! Source-complete Bk4 feasibility carrier with distinct single-direction and mixed modes.
The dependency is the checked AE21 candidate, not its superseded frozen proof copy. -/
open MeasureTheory
namespace Papers.GeneralFunctional.AEScopeSourcePredicatesDraft
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- Use [coordinate and outcome references](hyp:μ₁,μ₂,μW), [raw slice class and law-pair model](hyp:M,model), [base laws and raw presentations](hyp:P,Q,p,q), [the first raw direction](hyp:d), [an optional actual mixed direction](hyp:second) and [modulation](hyp:ψ). [the source feasibility condition requires a positive represented one-direction segment when second is none, and a positive presented rectangle for the first and supplied second modulated directions, with the same radius on both axes, when second is some direction. Both modes retain the exact signed affine laws and admissible literal density presentations](goal). -/
def SourceBk4
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W)
    (second : Option (RawDirection (Z₁ × Z₂) W)) (ψ : Z₁ → ℝ) : Prop :=
  match second with
  | none => Bk4First μ₁ μ₂ μW M model P Q p q d ψ
  | some e => Bk4Mixed μ₁ μ₂ μW M model P Q p q d e ψ

-- keep: Currently unused saved-checkpoint/API compatibility endpoint sourceBk4_none_iff in AEScopeSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Use [coordinate and outcome references](hyp:μ₁,μ₂,μW), [raw slice class and law-pair model](hyp:M,model), [base laws and raw presentations](hyp:P,Q,p,q), [the first raw direction](hyp:d) and [modulation](hyp:ψ). [the source feasibility condition with no second direction is equivalent to existence of a positive represented segment for the modulated first direction](goal). -/
lemma sourceBk4_none_iff
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (ψ : Z₁ → ℝ) :
    SourceBk4 μ₁ μ₂ μW M model P Q p q d none ψ ↔
      Bk4First μ₁ μ₂ μW M model P Q p q d ψ := Iff.rfl

-- keep: Currently unused saved-checkpoint/API compatibility endpoint sourceBk4_some_iff in AEScopeSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Use [coordinate and outcome references](hyp:μ₁,μ₂,μW), [raw slice class and law-pair model](hyp:M,model), [base laws and raw presentations](hyp:P,Q,p,q), [the two actual raw directions](hyp:d,e) and [modulation](hyp:ψ). [the source feasibility condition with the supplied second direction is equivalent to existence of a positive presented rectangle for exactly the two modulated directions, with equal caps on the two axes](goal). -/
lemma sourceBk4_some_iff
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d e : RawDirection (Z₁ × Z₂) W) (ψ : Z₁ → ℝ) :
    SourceBk4 μ₁ μ₂ μW M model P Q p q d (some e) ψ ↔
      Bk4Mixed μ₁ μ₂ μW M model P Q p q d e ψ := Iff.rfl

-- keep: Currently unused saved-checkpoint/API compatibility endpoint sourceBk4_first in AEScopeSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Use [coordinate and outcome references](hyp:μ₁,μ₂,μW), [raw slice class and law-pair model](hyp:M,model), [base laws and raw presentations](hyp:P,Q,p,q), [the first raw direction](hyp:d), [optional second direction](hyp:second) and [modulation](hyp:ψ). Under [positive represented segment feasibility in the single mode, or positive presented rectangle feasibility in the mixed mode](hyp:h), [either source feasibility mode supplies a positive represented segment for the first modulated direction; the mixed mode restricts its existing rectangle at second parameter zero and keeps that radius](goal). -/
lemma sourceBk4_first
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W)
    (second : Option (RawDirection (Z₁ × Z₂) W)) (ψ : Z₁ → ℝ)
    (h : SourceBk4 μ₁ μ₂ μW M model P Q p q d second ψ) :
    Bk4First μ₁ μ₂ μW M model P Q p q d ψ := by
  cases second with
  | none => exact h
  | some e =>
      exact legacy_bk4_to_first μ₁ μ₂ μW M model P Q p q d e ψ h

end Papers.GeneralFunctional.AEScopeSourcePredicatesDraft


end SourceTailPart1

-- EXACT COMPOSITION INPUT formalization/checks/bump_source_complete_wrapper/MeasurableCompatiblePayload.UNCOMPILED.fragment.lean
section SourceTailPart2
/-! Common measurable representatives for the source Bump interface. Compose after the ACTUAL checked
AE21 SourceBkOwner1 packet. No canonical imports, sources, tags or proofs edited. -/

open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.BumpSourceCompleteWrapperProposal
open BumpPresentationComponents.Full
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- For [first-coordinate reference](hyp:μ₁), [fibre-coordinate reference](hyp:μ₂), [outcome reference](hyp:μW), [admissible raw slice class](hyp:M), [training-target law-pair model](hyp:model), [base training law](hyp:P), [base target law](hyp:Q), [fixed raw anchor training density](hyp:phat), [fixed raw anchor target density](hyp:qhat), [actual raw direction](hyp:d), [fixed modulation radius](hyp:rmod), [law-indexed regression L2 class](hyp:γClass), [law-pair-indexed auxiliary L2 class](hyp:αClass), [fixed raw regression slice-value map](hyp:valueγ), [fixed raw auxiliary slice-value map](hyp:valueα), [common raw training-density version](hyp:p0), [common raw target-density version](hyp:q0), [common raw direction version](hyp:e), [the given common raw densities and direction version agree almost everywhere with the originals, present all original and bounded centered-modulated signed-law paths on the full radii, give selected versions of both actual nuisance classes there, and retain both pointwise time-rescaling identities and the separately conditional first-raw-derivative modulation identities](goal). -/
def FixedCompatibleNuisanceData {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (rmod : ℝ)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) 
    (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ) (e : RawDirection (Z₁ × Z₂) W) : Prop :=
  IsCompatibleBumpPresentation μ₁ μ₂ μW M model P Q phat qhat d rmod p0 q0 e ∧
    (∀ t : ℝ, |t| ≤ rmod →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂)
        (γClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t))
        (rawGamma valueγ (Definitions.affineDensity p0 e.1 t) (Definitions.affineDensity q0 e.2 t)) ∧
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂)
        (αClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
          (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t))
        (rawAlpha valueα (Definitions.affineDensity p0 e.1 t) (Definitions.affineDensity q0 e.2 t))) ∧
    (∀ (ψ : Z₁ → ℝ) (C : ℝ), Assumptions.BumpFunctionBounded ψ C →
      RawCentered μ₁ μ₂ μW (modulateRaw ψ d) → ∀ s : ℝ, |s| ≤ C⁻¹*rmod →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂)
        (γClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) s))
        (rawGamma valueγ (Definitions.affineDensity p0 (modulateRaw ψ e).1 s) (Definitions.affineDensity q0 (modulateRaw ψ e).2 s)) ∧
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂)
        (αClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) s)
          (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) s))
        (rawAlpha valueα (Definitions.affineDensity p0 (modulateRaw ψ e).1 s) (Definitions.affineDensity q0 (modulateRaw ψ e).2 s))) ∧
    (∀ (ψ : Z₁ → ℝ) (s : ℝ) (z : Z₁ × Z₂),
      rawGamma valueγ (Definitions.affineDensity p0 (modulateRaw ψ e).1 s) (Definitions.affineDensity q0 (modulateRaw ψ e).2 s) z =
        rawGamma valueγ (Definitions.affineDensity p0 e.1 (s*ψ z.1)) (Definitions.affineDensity q0 e.2 (s*ψ z.1)) z ∧
      rawAlpha valueα (Definitions.affineDensity p0 (modulateRaw ψ e).1 s) (Definitions.affineDensity q0 (modulateRaw ψ e).2 s) z =
        rawAlpha valueα (Definitions.affineDensity p0 e.1 (s*ψ z.1)) (Definitions.affineDensity q0 e.2 (s*ψ z.1)) z) ∧
    ∀ ψ : Z₁ → ℝ, Assumptions.RawBumpDerivativeExistence p0 q0 valueγ valueα e →
      (∀ z, rawFirst (rawGamma valueγ) p0 q0 (modulateRaw ψ e) z = ψ z.1*rawFirst (rawGamma valueγ) p0 q0 e z) ∧
      (∀ z, rawFirst (rawAlpha valueα) p0 q0 (modulateRaw ψ e) z = ψ z.1*rawFirst (rawAlpha valueα) p0 q0 e z)

/-- For [first-coordinate reference](hyp:μ₁), [fibre-coordinate reference](hyp:μ₂), [outcome reference](hyp:μW), [admissible raw slice class](hyp:M), [training-target law-pair model](hyp:model), [base training law](hyp:P), [base target law](hyp:Q), [fixed raw anchor training density](hyp:phat), [fixed raw anchor target density](hyp:qhat), [actual raw direction](hyp:d), [fixed modulation radius](hyp:rmod), [law-indexed regression L2 class](hyp:γClass), [law-pair-indexed auxiliary L2 class](hyp:αClass), [fixed raw regression slice-value map](hyp:valueγ), [fixed raw auxiliary slice-value map](hyp:valueα), [one common pair of raw density versions and one direction version is chosen before every multiplier and time, satisfies the entire compatible-data property, and makes the SAME fixed raw regression and auxiliary outputs genuinely measurable at all original times |t|≤rmod and all centered modulated times |s|≤rmod/C](goal). -/
def SourceCompatibleMeasurableNuisanceVersions
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (rmod : ℝ)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) : Prop :=
  ∃ p0 : (Z₁ × Z₂) × W → ℝ, ∃ q0 : Z₁ × Z₂ → ℝ, ∃ e : RawDirection (Z₁ × Z₂) W,
    FixedCompatibleNuisanceData μ₁ μ₂ μW M model P Q phat qhat d rmod γClass αClass valueγ valueα p0 q0 e ∧
    (∀ t : ℝ, |t| ≤ rmod →
      Measurable (rawGamma valueγ (Definitions.affineDensity p0 e.1 t) (Definitions.affineDensity q0 e.2 t)) ∧
      Measurable (rawAlpha valueα (Definitions.affineDensity p0 e.1 t) (Definitions.affineDensity q0 e.2 t))) ∧
    ∀ (ψ : Z₁ → ℝ) (C : ℝ), Assumptions.BumpFunctionBounded ψ C →
      RawCentered μ₁ μ₂ μW (modulateRaw ψ d) → ∀ s : ℝ, |s| ≤ C⁻¹*rmod →
      Measurable (rawGamma valueγ
        (Definitions.affineDensity p0 (modulateRaw ψ e).1 s)
        (Definitions.affineDensity q0 (modulateRaw ψ e).2 s)) ∧
      Measurable (rawAlpha valueα
        (Definitions.affineDensity p0 (modulateRaw ψ e).1 s)
        (Definitions.affineDensity q0 (modulateRaw ψ e).2 s))

-- keep: Currently unused saved-checkpoint/API compatibility endpoint source_compatible_measurable_to_legacy in AEScopeSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [first-coordinate reference](hyp:μ₁), [fibre-coordinate reference](hyp:μ₂), [outcome reference](hyp:μW), [admissible raw slice class](hyp:M), [training-target law-pair model](hyp:model), [base training law](hyp:P), [base target law](hyp:Q), [fixed raw anchor training density](hyp:phat), [fixed raw anchor target density](hyp:qhat), [actual raw direction](hyp:d), [fixed modulation radius](hyp:rmod), [law-indexed regression L2 class](hyp:γClass), [law-pair-indexed auxiliary L2 class](hyp:αClass), [fixed raw regression slice-value map](hyp:valueγ), [fixed raw auxiliary slice-value map](hyp:valueα), [one common compatible raw presentation and nuisance-version family on the full original and centered modulation intervals](hyp:h), [the enriched common measurable representative family satisfies the entire original compatible nuisance-version predicate with those same witnesses and all its formulas](goal). -/
lemma source_compatible_measurable_to_legacy
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (rmod : ℝ)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (h : SourceCompatibleMeasurableNuisanceVersions μ₁ μ₂ μW M model P Q phat qhat d rmod γClass αClass valueγ valueα) :
    CompatibleNuisanceVersions μ₁ μ₂ μW M model P Q phat qhat d rmod γClass αClass valueγ valueα := by
  obtain ⟨p0,q0,e,hData,_hMeas,_hModMeas⟩ := h
  exact ⟨p0,q0,e,hData⟩

/-- For [first-coordinate reference](hyp:μ₁), [fibre-coordinate reference](hyp:μ₂), [outcome reference](hyp:μW), [admissible raw slice class](hyp:M), [training-target law-pair model](hyp:model), [base training law](hyp:P), [base target law](hyp:Q), [fixed raw anchor training density](hyp:phat), [fixed raw anchor target density](hyp:qhat), [actual raw direction](hyp:d), [fixed modulation radius](hyp:rmod), [law-indexed regression L2 class](hyp:γClass), [law-pair-indexed auxiliary L2 class](hyp:αClass), [fixed raw regression slice-value map](hyp:valueγ), [fixed raw auxiliary slice-value map](hyp:valueα), [fixed regression fibre L2 map](hyp:Γγ), [fixed auxiliary fibre L2 map](hyp:Γα), [statistical training-density selector](hyp:pStat), [statistical target-density selector](hyp:qStat), [the global and fibre selected-L2-version owner properties and actual measurability of both fixed raw nuisance outputs at every admissible presentation](hyp:hOwner), [one common compatible raw presentation and nuisance-version family on the full original and centered modulation intervals](hyp:h), [the existing common compatible family also has genuine measurability of the same fixed raw nuisance outputs throughout the full original and bounded centered-modulation intervals; the original shared witnesses and all formulas are retained](goal). -/
lemma compatible_nuisance_versions_measurable_from_source_owner
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (rmod : ℝ)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (pStat : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (qStat : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (hOwner : AEScopeSourcePredicatesDraft.SourceBkOwner1 μ₁ μ₂ μW M model
      γClass αClass Γγ Γα valueγ valueα pStat qStat)
    (h : CompatibleNuisanceVersions μ₁ μ₂ μW M model P Q phat qhat d rmod γClass αClass valueγ valueα) :
    SourceCompatibleMeasurableNuisanceVersions μ₁ μ₂ μW M model P Q phat qhat d rmod γClass αClass valueγ valueα := by
  obtain ⟨p0,q0,e,hPresentation,hOriginal,hModulated,hPointwise,hRawDerivative⟩ := h
  refine ⟨p0,q0,e,⟨hPresentation,hOriginal,hModulated,hPointwise,hRawDerivative⟩,?_,?_⟩
  · intro t ht
    exact hOwner.2 _ _ _ _ (hPresentation.2.2.2.2.1 t ht)
  · intro ψ C hψ hc s hs
    exact hOwner.2 _ _ _ _ (hPresentation.2.2.2.2.2 ψ C hψ hc s hs)

end Papers.GeneralFunctional.BumpSourceCompleteWrapperProposal

end SourceTailPart2

-- EXACT COMPOSITION INPUT formalization/checks/bump_source_complete_wrapper/SourceCompleteBump.UNCOMPILED.fragment.lean
section SourceTailPart3
/-! Complete source Bump wrapper. Compose after checked AE21 owner definitions
and MeasurableCompatiblePayload. Calls the original Unified theorem unchanged.
No registration tag, model restriction, raw AE-closure, or new proof gate. -/
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.BumpSourceCompleteWrapperProposal
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

-- keep: Currently unused saved-checkpoint/API compatibility endpoint source_unified_bump_complete_measurable_versions in AEScopeSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [first-coordinate reference](hyp:μ₁), [fibre-coordinate reference](hyp:μ₂), [outcome reference](hyp:μW), [admissible raw slice class](hyp:M), [training density selector](hyp:p), [target density selector](hyp:q), [law-pair coupling predicate](hyp:coupling), [base training law](hyp:P), [base target law](hyp:Q), [extended training signed-measure size function](hyp:normG), [extended target signed-measure size function](hyp:normK), [vanishing at zero, nondegeneracy, subadditivity, real-scalar homogeneity and integrable-density essential-norm domination for the training size function](hyp:hNormG), [the corresponding direction-norm properties for the target size function](hyp:hNormK), [the training size bound under bounded measurable covariate modulation](hyp:hModG), [the target size bound under bounded measurable covariate modulation](hyp:hModK), [law-indexed regression L2 class](hyp:γClass), [law-pair-indexed auxiliary L2 class](hyp:αClass), [fixed regression fibre L2 map](hyp:Γγ), [fixed auxiliary fibre L2 map](hyp:Γα), [fixed raw regression slice-value map](hyp:valueγ), [fixed raw auxiliary slice-value map](hyp:valueα), [the global and fibre selected-L2-version owner properties and actual measurability of both fixed raw nuisance outputs at every admissible presentation](hyp:hOwner), [admissibility of the anchor pair and its displayed raw densities](hyp:hAnchor), [anchor lower density constant and anchor upper density constant](hyp:b₀,b₁), [representation of both anchors with common positive ordered lower and upper almost-everywhere density bounds](hyp:hDensity), [regularity neighborhood radius and path-size cap and first nuisance derivative coefficient and second nuisance derivative coefficient](hyp:r,ct,L₁,L₂), [strict positivity of r](hyp:hr), [strict positivity of ct](hyp:hct), [nonnegativity of L₁](hyp:hL₁), [actual first and ordered mixed L2 nuisance derivatives and their direction linearity at all regular bases on the finite locally feasible domains](hyp:hC2), [fixed-anchor essential-norm bounds on first and mixed nuisance derivatives with their direction-size factors](hyp:hBounds), [real convexity of the raw slice class](hyp:hConvex), [actual raw direction](hyp:d), [fixed modulation radius](hyp:rmod), [measurability and integrability of both components of the given raw direction](hyp:hRaw), [the original joint perturbation and centered bounded-modulation feasibility on the full chosen radius](hyp:hMod), [first-coordinate modulation](hyp:ψ), [modulation absolute-value bound](hyp:C), [measurability of ψ and a positive uniform absolute-value bound C](hyp:hψ), [zero total mass of both ψ-modulated raw signed densities](hyp:hCenter), [the modulated direction is a joint perturbation and every |s|≤rmod/C has actual coupled probability endpoints, exact signed identities, literal affine density representations and finite selected-density distances. A compatible presentation and nuisance-version family exists on the full radius, with one common raw representative tuple chosen before all multipliers and times and genuinely measurable SAME raw slice-map outputs there. If the original direction has finite T size, all four unmodulated and modulated law-indexed L2 nuisance paths have genuine derivatives at zero and the modulated derivative classes equal ψ times the corresponding original derivatives almost everywhere. General feasibility does not require finite T size; no infinite-T derivative claim is added](goal). -/
lemma source_unified_bump_complete_measurable_versions
    (μ₁ : Measure Z₁)
    (μ₂ : Measure Z₂)
    (μW : Measure W)
    [SigmaFinite μ₁]
    [SigmaFinite μ₂]
    [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (Q : ProbabilityMeasure (Z₁ × Z₂))
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (hNormG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hNormK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (hModG : BumpPresentationComponents.Family.NormModulation
      ((μ₁.prod μ₂).prod μW) (fun o => o.1.1) normG)
    (hModK : BumpPresentationComponents.Family.NormModulation
      (μ₁.prod μ₂) Prod.fst normK)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hOwner : AEScopeSourcePredicatesDraft.SourceBkOwner1 μ₁ μ₂ μW M
      (feasibleModel μ₁ μ₂ μW M p q coupling) γClass αClass Γγ Γα valueγ valueα p q)
    (hAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M
      (feasibleModel μ₁ μ₂ μW M p q coupling) P Q (p P) (q Q))
    (b₀ b₁ : ℝ)
    (hDensity : Assumptions.AnchorDensityBounds
      ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) P Q (p P) (q Q) b₀ b₁)
    (r ct L₁ L₂ : ℝ)
    (hr : 0 < r)
    (hct : 0 < ct)
    (hL₁ : 0 ≤ L₁)
    (hC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M
      (feasibleModel μ₁ μ₂ μW M p q coupling)
      (p P) (q Q) normG normK r valueγ valueα)
    (hBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M
      (feasibleModel μ₁ μ₂ μW M p q coupling) P
      (p P) (q Q) normG normK r valueγ valueα L₁ L₂)
    (hConvex : Convex ℝ M)
    (d : RawDirection (Z₁ × Z₂) W)
    (rmod : ℝ)
    (hRaw : Measurable d.1 ∧ Integrable d.1 ((μ₁.prod μ₂).prod μW) ∧
      Measurable d.2 ∧ Integrable d.2 (μ₁.prod μ₂))
    (hMod : Assumptions.BumpModulationClosure μ₁ μ₂ μW p q
      (feasibleModel μ₁ μ₂ μW M p q coupling) P Q d rmod)
    (ψ : Z₁ → ℝ)
    (C : ℝ)
    (hψ : Assumptions.BumpFunctionBounded ψ C)
    (hCenter : RawCentered μ₁ μ₂ μW (modulateRaw ψ d)) :
    (Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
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
        densityDistance (μ₁.prod μ₂) (q B) (q Q) < ⊤) ∧
    BumpPresentationComponents.Full.CompatibleBumpPresentations
      μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling)
      P Q (p P) (q Q) d rmod ∧
    BumpPresentationComponents.Full.CompatibleNuisanceVersions
      μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling)
      P Q (p P) (q Q) d rmod γClass αClass valueγ valueα ∧
    (FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d →
      ∃ vΓ vΑ vΓψ vΑψ : Lp ℝ 2 (μ₁.prod μ₂),
        HasDerivAt
          (fun t => γClass
            (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)) vΓ 0 ∧
        HasDerivAt
          (fun t => αClass
            (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
            (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)) vΑ 0 ∧
        HasDerivAt
          (fun t => γClass
            (signedPathLaw P
              (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) t)) vΓψ 0 ∧
        HasDerivAt
          (fun t => αClass
            (signedPathLaw P
              (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) t)
            (signedPathLaw Q
              ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) t)) vΑψ 0 ∧
        (vΓψ : Z₁ × Z₂ → ℝ) =ᵐ[μ₁.prod μ₂]
          (fun z => ψ z.1 * (vΓ : Z₁ × Z₂ → ℝ) z) ∧
        (vΑψ : Z₁ × Z₂ → ℝ) =ᵐ[μ₁.prod μ₂]
          (fun z => ψ z.1 * (vΑ : Z₁ × Z₂ → ℝ) z))) ∧
    SourceCompatibleMeasurableNuisanceVersions μ₁ μ₂ μW M
      (feasibleModel μ₁ μ₂ μW M p q coupling) P Q (p P) (q Q) d rmod
      γClass αClass valueγ valueα := by
  have hResult := UnifiedSourceBumpReviewProposal.unified_source_bump_finite_derivative_branch
    (μ₁ := μ₁)
    (μ₂ := μ₂)
    (μW := μW)
    (M := M)
    (p := p)
    (q := q)
    (coupling := coupling)
    (P := P)
    (Q := Q)
    (normG := normG)
    (normK := normK)
    (hNormG := hNormG)
    (hNormK := hNormK)
    (hModG := hModG)
    (hModK := hModK)
    (γClass := γClass)
    (αClass := αClass)
    (valueγ := valueγ)
    (valueα := valueα)
    (hVersionΓ := fun A B f g hAd => (hOwner.1.raw A B f g hAd).1)
    (hVersionΑ := fun A B f g hAd => (hOwner.1.raw A B f g hAd).2.1)
    (hAnchor := hAnchor)
    (b₀ := b₀)
    (b₁ := b₁)
    (hDensity := hDensity)
    (r := r)
    (ct := ct)
    (L₁ := L₁)
    (L₂ := L₂)
    (hr := hr)
    (hct := hct)
    (hL₁ := hL₁)
    (hC2 := hC2)
    (hBounds := hBounds)
    (hConvex := hConvex)
    (d := d)
    (rmod := rmod)
    (hRaw := hRaw)
    (hMod := hMod)
    (ψ := ψ)
    (C := C)
    (hψ := hψ)
    (hCenter := hCenter)
  refine ⟨hResult, ?_⟩
  exact compatible_nuisance_versions_measurable_from_source_owner
    μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q (p P) (q Q) d rmod
    γClass αClass valueγ valueα Γγ Γα p q hOwner hResult.2.2.2.1

end Papers.GeneralFunctional.BumpSourceCompleteWrapperProposal

end SourceTailPart3

-- EXACT COMPOSITION INPUT formalization/checks/target_domain_source_repairs/ate_binding_audit/MarkedAteAlternative.lean
section SourceTailPart4

/-!
Marked source reading: an alternative is marked by its nuisance pair and its
actual Bernoulli experiment. The pair-to-experiment map need not be injective.
The marked regression is a version under the training (X,D) marginal, even when
one arm has zero probability. No change to the old pair-indexed risk is made.
-/
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.MarkedAteAlternativeSourceReview

/-- For [covariate cube dimension](hyp:K), [a marked alternative consists of a uniform unit-cube covariate law and a chosen measurable probability-valued propensity and two arm regressions; these marks determine its Bernoulli experiment but are not assumed uniquely recoverable from the unmarked observation law](goal). -/
structure Alternative (K : ℕ) where
  PX : ProbabilityMeasure (AteCube K)
  uniform : (PX : Measure (AteCube K)) = ateCubeReference K
  m : AteCube K → ℝ
  g : Bool → AteCube K → ℝ
  valid : IsAteNuisancePair m g

/-- For [marked alternative carrying its uniform PX, chosen valid nuisance pair and induced experiment](hyp:A), [the actual observation law is exactly the Bernoulli law generated by the marked uniform PX, propensity and two chosen arm regressions](goal). -/
noncomputable def Alternative.law {K : ℕ} (A : Alternative K) :
    ProbabilityMeasure ((AteCube K × Bool) × Bool) :=
  ateBinaryLaw A.PX A.m A.g A.valid

/-- For [marked alternative carrying its uniform PX, chosen valid nuisance pair and induced experiment](hyp:A), [the marked target is the PX-integral of the chosen treated regression minus the chosen control regression; marks on zero-probability arms are retained, without claiming equality to an intrinsic off-arm default](goal). -/
noncomputable def Alternative.target {K : ℕ} (A : Alternative K) : ℝ :=
  Definitions.AteAlternativeTarget A.PX A.g

/-- For [marked alternative carrying its uniform PX, chosen valid nuisance pair and induced experiment](hyp:A), [the marked target equals the integral of the chosen treated-minus-control regression under that same alternative’s uniform PX](goal). -/
lemma Alternative.target_formula {K : ℕ} (A : Alternative K) :
    A.target = ∫ x, A.g true x-A.g false x ∂(A.PX : Measure (AteCube K)) := rfl

/-- For [marked alternative carrying its uniform PX, chosen valid nuisance pair and induced experiment](hyp:A), [pushing the alternative’s actual Bernoulli experiment forward to X gives exactly its prescribed uniform PX](goal). -/
lemma Alternative.covariate_law {K : ℕ} (A : Alternative K) :
    A.law.map (measurable_fst.comp measurable_fst).aemeasurable = A.PX := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro B hB
  change (Measure.map (fun o : (AteCube K × Bool) × Bool => o.1.1)
    (ateBinaryLaw A.PX A.m A.g A.valid : Measure ((AteCube K × Bool) × Bool))) B = _
  rw [Measure.map_apply
    (show Measurable (fun o : (AteCube K × Bool) × Bool => o.1.1)
      from measurable_fst.comp measurable_fst) hB]
  exact AteHellingerFoundations.binary_law_cell_measure A.PX A.m A.g A.valid B hB

/-- For [prescribed cube covariate probability law](hyp:PX), [chosen measurable unit-range propensity](hyp:m), [chosen measurable unit-range arm regressions](hyp:g), [measurability and unit probability ranges of the marked propensity and both regressions](hyp:h), [g(D,X) is a genuine conditional expectation VERSION of the binary response given X and D under the actual candidate training law, hence represents its class under the actual training marginal. This permits zero propensities and zero response cells and makes no uniqueness claim on an unobserved arm](goal). -/
lemma generative_arm_regression_version {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (m : X → ℝ) (g : Bool → X → ℝ)
    (h : IsAteNuisancePair m g) :
    ((ateBinaryLaw PX m g h : Measure ((X × Bool) × Bool))[
      (fun o => if o.2 then (1 : ℝ) else 0) |
      MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace (X × Bool))])
      =ᵐ[(ateBinaryLaw PX m g h : Measure ((X × Bool) × Bool))]
        (fun o => g o.1.2 o.1.1) := by
  let P := ateBinaryLaw PX m g h
  let p := ateBinaryDensity m g
  have hd := AteHellingerFoundations.binary_law_density PX m g h
  have hp : RepresentsDensity (binaryReference (PX : Measure X)) P p :=
    ⟨hd.1,Filter.Eventually.of_forall hd.2.1,hd.2.2⟩
  let Y : (X × Bool) × Bool → ℝ := fun o => if o.2 then 1 else 0
  have hYMeas : Measurable Y :=
    (measurable_of_countable (fun b : Bool => if b then (1 : ℝ) else 0)).comp measurable_snd
  have hY : Integrable Y (P : Measure ((X × Bool) × Bool)) := by
    apply (integrable_const (1 : ℝ)).mono' hYMeas.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun o => by dsimp only [Y]; split_ifs <;> norm_num
  have hCE := GeneralUpperBiasComponents.density_condExp_ratio
    ((PX : Measure X).prod (Measure.count : Measure Bool))
    (Measure.count : Measure Bool) P p Y hp hY
  have hMarg := GeneralUpperBiasComponents.marginal_density_positive
    ((PX : Measure X).prod (Measure.count : Measure Bool))
    (Measure.count : Measure Bool) P p hp
  have hPull := ae_of_ae_map measurable_fst.aemeasurable hMarg
  filter_upwards [hCE,hPull] with o hce hmass
  rw [hce]
  have hden : p (o.1,true)+p (o.1,false) ≠ 0 := by
    simpa only [marginalDensity,integral_count,Fintype.sum_bool] using hmass.ne'
  simp only [marginalDensity,integral_count,Fintype.sum_bool,Y,
    Bool.false_eq_true,↓reduceIte,one_mul,zero_mul,add_zero]
  change p (o.1,true)/(p (o.1,true)+p (o.1,false)) = g o.1.2 o.1.1
  apply (div_eq_iff hden).mpr
  rcases o with ⟨⟨x,d⟩,y⟩
  cases d <;> dsimp only [p,ateBinaryDensity] <;>
    simp only [Bool.false_eq_true,↓reduceIte] <;> ring

/-- For [marked alternative carrying its uniform PX, chosen valid nuisance pair and induced experiment](hyp:A), [the marked regression g(D,X) is a version of the conditional mean of the binary response given X and D under that same alternative’s actual observation law, including zero-probability arms](goal). -/
lemma Alternative.regression_version {K : ℕ} (A : Alternative K) :
    ((A.law : Measure ((AteCube K × Bool) × Bool))[
      (fun o => if o.2 then (1 : ℝ) else 0) |
      MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace (AteCube K × Bool))])
      =ᵐ[(A.law : Measure ((AteCube K × Bool) × Bool))]
        (fun o => A.g o.1.2 o.1.1) :=
  generative_arm_regression_version A.PX A.m A.g A.valid

/-- For [covariate cube dimension](hyp:K), [prescribed cube covariate probability law](hyp:PX), [equality of PX with the uniform unit-cube reference](hyp:hU), [an arbitrary original candidate nuisance pair with its measurable unit-range certificate](hyp:mg), [every original valid nuisance pair becomes a marked alternative with the same pair, the same uniform PX and its existing induced Bernoulli experiment; boundary propensities remain included](goal). -/
noncomputable def fromOriginalPair (K : ℕ)
    (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mg : {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) //
      IsAteNuisancePair mg.1 mg.2}) : Alternative K :=
  ⟨PX,hU,mg.val.1,mg.val.2,mg.property⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint fromOriginalPair_target in AEScopeSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [covariate cube dimension](hyp:K), [prescribed cube covariate probability law](hyp:PX), [equality of PX with the uniform unit-cube reference](hyp:hU), [an arbitrary original candidate nuisance pair with its measurable unit-range certificate](hyp:mg), [marking an original nuisance pair leaves its target exactly equal to the original PX-integral of that pair’s arm-regression contrast](goal). -/
lemma fromOriginalPair_target (K : ℕ)
    (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mg : {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) //
      IsAteNuisancePair mg.1 mg.2}) :
    (fromOriginalPair K PX hU mg).target = Definitions.AteAlternativeTarget PX mg.val.2 := rfl

/-- For [covariate cube dimension](hyp:K), [prescribed cube covariate probability law](hyp:PX), [equality of PX with the uniform unit-cube reference](hyp:hU), [fitted propensity](hyp:mhat), [two fitted arm regressions](hyp:ghat), [measurability of the fitted propensity](hyp:hmg), [measurability of both fitted arm regressions](hyp:hgg), [common fitted overlap margin](hyp:c), [a margin strictly between zero and one half bounding the fitted propensity and both fitted arm means away from zero and one](hyp:hb), [nonnegative propensity tolerance and nonnegative arm-regression tolerance](hyp:εm,εg), [both original tolerances at most the fitted overlap margin](hyp:hs), [positive paired-partition exponent](hyp:r), [strict positivity of the partition exponent](hyp:hr), [paired partition cell family](hyp:B), [measurable disjoint paired cells covering the covariate space](hyp:hB), [one sign vector shared by the full alternative experiment](hyp:signs), [the original UNCAPPED paired-bump propensity and arm regressions, their uniform PX and the existing feasibility proof form one marked alternative. Both zero tolerances and zero outcome cells remain allowed](goal). -/
noncomputable def pairedAlternative (K : ℕ)
    (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ)
    (hmg : Measurable mhat) (hgg : ∀ d, Measurable (ghat d))
    (c : ℝ) (hb : Assumptions.EstimatorMargin mhat ghat c)
    (εm εg : ℝ≥0) (hs : Assumptions.AteAlternativeRadiiSmall εm εg c)
    (r : ℕ) (hr : 0 < r)
    (B : Fin (2^(r-1)) × Bool → Set (AteCube K)) (hB : Definitions.IsPairedPartition B)
    (signs : Fin (2^(r-1)) → Bool) : Alternative K :=
  let mg := Definitions.AteAlternatives mhat ghat εm εg
    (Definitions.AtePairedBump r hr B hB signs)
  { PX := PX
    uniform := hU
    m := mg.1
    g := mg.2
    valid := (AteFeasibilityComponents.ate_alternatives_feasible PX mhat ghat hmg hgg
      c hb εm εg hs r hr B hB signs).1 }

-- keep: Currently unused saved-checkpoint/API compatibility endpoint pairedAlternative_target in AEScopeSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [covariate cube dimension and sample count](hyp:K,n), [positive sample count](hyp:_hn), [prescribed cube covariate probability law](hyp:PX), [equality of PX with the uniform unit-cube reference](hyp:hU), [fitted propensity](hyp:mhat), [two fitted arm regressions](hyp:ghat), [measurability of the fitted propensity](hyp:hmg), [measurability of both fitted arm regressions](hyp:hgg), [common fitted overlap margin](hyp:c), [a margin strictly between zero and one half bounding the fitted propensity and both fitted arm means away from zero and one](hyp:hb), [nonnegative propensity tolerance and nonnegative arm-regression tolerance](hyp:εm,εg), [both original tolerances at most the fitted overlap margin](hyp:hs), [positive paired-partition exponent](hyp:r), [strict positivity of the partition exponent](hyp:hr), [paired partition cell family](hyp:B), [measurable disjoint paired cells covering the covariate space](hyp:hB), [positive partition size and balancing of the constant-one and centered fitted-propensity weights under PX](hyp:hpartition), [one sign vector shared by the full alternative experiment](hyp:signs), [for every positive sample count, the literal original uncapped marked hard alternative has target equal to the fitted PX arm contrast minus exactly 2εmεg, including zero tolerances. The proof adds no eventual-overlap cutoff or positive response-cell condition](goal). -/
lemma pairedAlternative_target (K n : ℕ) (_hn : 0 < n)
    (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ)
    (hmg : Measurable mhat) (hgg : ∀ d, Measurable (ghat d))
    (c : ℝ) (hb : Assumptions.EstimatorMargin mhat ghat c)
    (εm εg : ℝ≥0) (hs : Assumptions.AteAlternativeRadiiSmall εm εg c)
    (r : ℕ) (hr : 0 < r)
    (B : Fin (2^(r-1)) × Bool → Set (AteCube K)) (hB : Definitions.IsPairedPartition B)
    (hpartition : Assumptions.AteSelectedPartition (PX : Measure (AteCube K)) mhat r B)
    (signs : Fin (2^(r-1)) → Bool) :
    (pairedAlternative K PX hU mhat ghat hmg hgg c hb εm εg hs r hr B hB signs).target =
      Definitions.AteAlternativeTarget PX ghat-2*(εm : ℝ)*(εg : ℝ) :=
  AteSeparationComponents.ate_separation_actual PX mhat ghat hgg c hb εm εg
    r hr B hB hpartition signs

end Papers.GeneralFunctional.MarkedAteAlternativeSourceReview


end SourceTailPart4


namespace Papers.GeneralFunctional.MarkedAteAlternativeSourceReview
open MeasureTheory
open scoped ENNReal NNReal

/-- For [the cube dimension](hyp:K), [the covariate probability law](hyp:PX) with
[its uniform-cube reference identity](hyp:hU), [the fitted propensity](hyp:mhat),
[the fitted arm regressions](hyp:ghat), and [their measurability](hyp:hmg,hgg),
use [the common margin](hyp:c) with [zero<c<1/2 and fitted propensity and both arm regressions between c and 1-c everywhere](hyp:hb),
[the two nonnegative error radii](hyp:εm,εg) satisfying [both radii at most c](hyp:hs). Given [the dyadic partition exponent](hyp:r), [its positivity](hyp:hr),
[the paired cells](hyp:B) with [their measurable disjoint covering property](hyp:hB),
and [the fixed sign vector](hyp:signs), [the source alternative target is the marked
ATE of that exact constructed paired-bump alternative](goal). This retains the
original boundary and zero radii; it makes no unconditional unmarked-law
identification assertion and does not change the full pair-indexed risk class. -/
noncomputable def pairedAlternativeSourceTarget (K : ℕ)
    (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ)
    (hmg : Measurable mhat) (hgg : ∀ d, Measurable (ghat d))
    (c : ℝ) (hb : Assumptions.EstimatorMargin mhat ghat c)
    (εm εg : ℝ≥0) (hs : Assumptions.AteAlternativeRadiiSmall εm εg c)
    (r : ℕ) (hr : 0 < r)
    (B : Fin (2^(r-1)) × Bool → Set (AteCube K)) (hB : Definitions.IsPairedPartition B)
    (signs : Fin (2^(r-1)) → Bool) : ℝ :=
  (pairedAlternative K PX hU mhat ghat hmg hgg c hb εm εg hs r hr B hB signs).target

-- keep: Currently unused saved-checkpoint/API compatibility endpoint pairedAlternativeSourceTarget_eq_constructed in AEScopeSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the cube dimension](hyp:K), [the covariate probability law](hyp:PX) with
[its uniform-cube reference identity](hyp:hU), [the fitted propensity](hyp:mhat),
[the fitted arm regressions](hyp:ghat), and [their measurability](hyp:hmg,hgg),
use [the common margin](hyp:c) with [zero<c<1/2 and fitted propensity and both arm regressions between c and 1-c everywhere](hyp:hb),
[the two nonnegative error radii](hyp:εm,εg) satisfying [both radii at most c](hyp:hs). Given [the dyadic partition exponent](hyp:r), [its positivity](hyp:hr),
[the paired cells](hyp:B) with [their measurable disjoint covering property](hyp:hB),
and [the fixed sign vector](hyp:signs), [the qualified target equals that exact constructed
alternative's existing marked target by definition](goal). This retains the
original boundary and zero radii; it makes no unconditional unmarked-law
identification assertion and does not change the full pair-indexed risk class. -/
lemma pairedAlternativeSourceTarget_eq_constructed (K : ℕ)
    (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ)
    (hmg : Measurable mhat) (hgg : ∀ d, Measurable (ghat d))
    (c : ℝ) (hb : Assumptions.EstimatorMargin mhat ghat c)
    (εm εg : ℝ≥0) (hs : Assumptions.AteAlternativeRadiiSmall εm εg c)
    (r : ℕ) (hr : 0 < r)
    (B : Fin (2^(r-1)) × Bool → Set (AteCube K)) (hB : Definitions.IsPairedPartition B)
    (signs : Fin (2^(r-1)) → Bool) :
    pairedAlternativeSourceTarget K PX hU mhat ghat hmg hgg c hb εm εg hs r hr B hB signs =
      (pairedAlternative K PX hU mhat ghat hmg hgg c hb εm εg hs r hr B hB signs).target := rfl

end Papers.GeneralFunctional.MarkedAteAlternativeSourceReview


section Post122AteCausalCompletion34

open MeasureTheory Filter
open scoped ENNReal NNReal BigOperators

set_option autoImplicit false
namespace Papers.GeneralFunctional.Post122AteCausal
variable {X : Type*} [MeasurableSpace X]
/-- [The three binary coordinates are treatment and the two potential outcomes](goal). -/
abbrev Flags := Bool × (Bool × Bool)

/-- For [a binary outcome](hyp:b), [return its real zero-or-one value](goal). -/
def boolReal (b : Bool) : ℝ := if b then 1 else 0

/-- For [a probability value](hyp:a) and [a binary cell](hyp:b), [return its Bernoulli mass](goal). -/
def mass (a : ℝ) (b : Bool) : ℝ := if b then a else 1-a

/-- Given [a closed-unit probability](hyp:ha), [its two Bernoulli masses lie
in the closed unit interval](goal), including probabilities zero and one. -/
lemma mass_range (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (b : Bool) :
    0 ≤ mass a b ∧ mass a b ≤ 1 := by
  cases b <;> simp only [mass, Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> linarith [ha.1,ha.2]

/-- Given [a measurable real probability function](hyp:ha) and
[a measurable binary coordinate](hyp:hb), [the corresponding Bernoulli mass
is measurable](goal). -/
lemma measurable_mass {E : Type*} [MeasurableSpace E] (a : E → ℝ) (b : E → Bool)
    (ha : Measurable a) (hb : Measurable b) : Measurable (fun z => mass (a z) (b z)) := by
  exact Measurable.ite ((measurableSet_singleton true).preimage hb)
    ha (measurable_const.sub ha)

/-- Given [two closed-unit factors](hyp:ha,hb), [their product remains in the
closed unit interval](goal). -/
lemma mul_range (a b : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    0 ≤ a*b ∧ a*b ≤ 1 :=
  ⟨mul_nonneg ha.1 hb.1, by simpa using mul_le_mul ha.2 hb.2 hb.1 (by norm_num : (0:ℝ) ≤ 1)⟩

/-- For [the marked propensity](hyp:m), [both marked arm means](hyp:g), and
[the point carrying X,D,Y1,Y0](hyp:z), [the causal completion independently draws
treatment and both binary potential outcomes conditional on X](goal).
This product construction does not impose an independence assumption on the
paper's whole causal model; it supplies one completion for each marked pair. -/
def density (m : X → ℝ) (g : Bool → X → ℝ) (z : X × Flags) : ℝ :=
  mass (m z.1) z.2.1 * mass (g true z.1) z.2.2.1 * mass (g false z.1) z.2.2.2

/-- Given [a valid marked pair](hyp:h), [its actual causal completion density
is measurable](goal). -/
lemma density_measurable (m : X → ℝ) (g : Bool → X → ℝ)
    (h : IsAteNuisancePair m g) : Measurable (density m g) :=
  ((measurable_mass _ _ (h.1.comp measurable_fst) measurable_snd.fst).mul
    (measurable_mass _ _ ((h.2.1 true).comp measurable_fst) measurable_snd.snd.fst)).mul
      (measurable_mass _ _ ((h.2.1 false).comp measurable_fst) measurable_snd.snd.snd)

/-- Given [a valid closed-unit marked pair](hyp:h), [the completion density is
nonnegative and bounded by one](goal). No overlap bound is required. -/
lemma density_range (m : X → ℝ) (g : Bool → X → ℝ)
    (h : IsAteNuisancePair m g) (z : X × Flags) :
    0 ≤ density m g z ∧ density m g z ≤ 1 :=
  mul_range _ _ (mul_range _ _ (mass_range _ (h.2.2.1 z.1) z.2.1)
    (mass_range _ (h.2.2.2 true z.1) z.2.2.1))
      (mass_range _ (h.2.2.2 false z.1) z.2.2.2)

omit [MeasurableSpace X] in
/-- For [any marked numerical probabilities](hyp:m,g), [summing the eight
completion cells gives one at each covariate](goal). -/
lemma density_normalizes (m : X → ℝ) (g : Bool → X → ℝ) (x : X) :
    (∫ b : Flags, density m g (x,b) ∂(Measure.count : Measure Flags)) = 1 := by
  simp only [integral_count, Fintype.sum_prod_type, Fintype.sum_bool, density,
    mass, Bool.false_eq_true, ↓reduceIte]
  ring

/-- Given [the covariate law](hyp:PX) and [valid marked probabilities](hyp:h),
[the causal completion density is integrable under its finite reference](goal). -/
lemma density_integrable (PX : ProbabilityMeasure X) (m : X → ℝ)
    (g : Bool → X → ℝ) (h : IsAteNuisancePair m g) :
    Integrable (density m g) ((PX : Measure X).prod (Measure.count : Measure Flags)) := by
  apply (integrable_const (1 : ℝ)).mono' (density_measurable m g h).aestronglyMeasurable
  exact ae_of_all _ fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (density_range m g h z).1]
    exact (density_range m g h z).2

/-- Given [the covariate probability law](hyp:PX) and [a valid marked pair](hyp:h),
[the literal causal completion is a probability law](goal), including zero-arm
and deterministic-outcome boundary points. -/
lemma density_probability (PX : ProbabilityMeasure X) (m : X → ℝ)
    (g : Bool → X → ℝ) (h : IsAteNuisancePair m g) :
    IsProbabilityMeasure (((PX : Measure X).prod (Measure.count : Measure Flags)).withDensity
      (fun z => ENNReal.ofReal (density m g z))) := by
  have hi := density_integrable PX m g h
  have hn : (∫ z, density m g z ∂((PX : Measure X).prod (Measure.count : Measure Flags))) = 1 := by
    rw [integral_prod _ hi]
    simp_rw [density_normalizes]
    simp
  apply isProbabilityMeasure_iff.mpr
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => (density_range m g h z).1), hn]
  norm_num

/-- Given [a covariate law](hyp:PX), [a marked propensity](hyp:m), [marked arm means](hyp:g), and [a valid marked pair](hyp:h),
[construct one joint law of X,D,Y1,Y0 with its closed-range probabilities](goal).
The observed law is proved separately; no off-arm identification is asserted. -/
noncomputable def law (PX : ProbabilityMeasure X) (m : X → ℝ)
    (g : Bool → X → ℝ) (h : IsAteNuisancePair m g) : ProbabilityMeasure (X × Flags) :=
  ⟨((PX : Measure X).prod (Measure.count : Measure Flags)).withDensity
    (fun z => ENNReal.ofReal (density m g z)), density_probability PX m g h⟩

/-- Given [the marked pair and covariate law](hyp:PX,m,g,h), [the completion
has the displayed literal density](goal). -/
lemma represents (PX : ProbabilityMeasure X) (m : X → ℝ)
    (g : Bool → X → ℝ) (h : IsAteNuisancePair m g) :
    RepresentsDensity ((PX : Measure X).prod (Measure.count : Measure Flags))
      (law PX m g h) (density m g) :=
  ⟨density_measurable m g h, ae_of_all _ fun z => (density_range m g h z).1, rfl⟩

/-- At [the completed data point](hyp:z), [the observed outcome selects the potential outcome of the actual arm](goal). -/
def observed (z : X × Flags) : (X × Bool) × Bool :=
  ((z.1,z.2.1), if z.2.1 then z.2.2.1 else z.2.2.2)

/-- [The completion-to-observation map is measurable](goal). -/
lemma observed_measurable : Measurable (observed (X := X)) := by
  apply (measurable_fst.prodMk measurable_snd.fst).prodMk
  exact Measurable.ite ((measurableSet_singleton true).preimage measurable_snd.fst)
    measurable_snd.snd.fst measurable_snd.snd.snd

/-- Given [a measurable bounded integrand](hyp:F,hF,hB), [its completion
expectation is the finite conditional-cell sum integrated over PX](goal). -/
lemma integral_formula (PX : ProbabilityMeasure X) (m : X → ℝ)
    (g : Bool → X → ℝ) (h : IsAteNuisancePair m g) (F : X × Flags → ℝ)
    (hF : Measurable F) (hB : ∀ z, ‖F z‖ ≤ 1) :
    (∫ z, F z ∂(law PX m g h : Measure (X × Flags))) =
      ∫ x, ∑ b : Flags, F (x,b)*density m g (x,b) ∂(PX : Measure X) := by
  have hi : Integrable F (law PX m g h : Measure (X × Flags)) :=
    (integrable_const (1 : ℝ)).mono' hF.aestronglyMeasurable (ae_of_all _ hB)
  have hw := (GeneralUpperBiasComponents.represented_integrable_iff _ _ _ _ (represents PX m g h)).mp hi
  rw [GeneralUpperBiasComponents.represented_integral _ _ _ _ (represents PX m g h),
    integral_prod _ hw]
  simp only [integral_count]

/-- Given [a bounded measurable function on the observation](hyp:F,hF,hB),
[its original Bernoulli-law expectation equals its four-cell conditional sum](goal). -/
lemma binary_integral_formula (PX : ProbabilityMeasure X) (m : X → ℝ)
    (g : Bool → X → ℝ) (h : IsAteNuisancePair m g) (F : (X × Bool) × Bool → ℝ)
    (hF : Measurable F) (hB : ∀ z, ‖F z‖ ≤ 1) :
    (∫ z, F z ∂(ateBinaryLaw PX m g h : Measure ((X × Bool) × Bool))) =
      ∫ x, ∑ d : Bool, ∑ y : Bool,
        F ((x,d),y)*ateBinaryDensity m g ((x,d),y) ∂(PX : Measure X) := by
  have hp : RepresentsDensity (((PX : Measure X).prod (Measure.count : Measure Bool)).prod
      (Measure.count : Measure Bool)) (ateBinaryLaw PX m g h) (ateBinaryDensity m g) :=
    ⟨AteHellingerFoundations.binary_density_measurable m g h.1 h.2.1,
      ae_of_all _ fun z => (AteHellingerFoundations.binary_density_range m g h.2.2.1 h.2.2.2 z).1,rfl⟩
  have hi : Integrable F (ateBinaryLaw PX m g h : Measure ((X × Bool) × Bool)) :=
    (integrable_const (1 : ℝ)).mono' hF.aestronglyMeasurable (ae_of_all _ hB)
  have hw := (GeneralUpperBiasComponents.represented_integrable_iff _ _ _ _ hp).mp hi
  rw [GeneralUpperBiasComponents.represented_integral _ _ _ _ hp,integral_prod _ hw,
    integral_prod _ hw.integral_prod_left]
  simp only [integral_count]

omit [MeasurableSpace X] in
/-- For [any observation function](hyp:F), [marginalizing the unused potential
outcome gives exactly the original observed Bernoulli density](goal). -/
lemma observed_cell_identity (m : X → ℝ) (g : Bool → X → ℝ)
    (F : (X × Bool) × Bool → ℝ) (x : X) :
    (∑ b : Flags, F (observed (x,b))*density m g (x,b)) =
      ∑ d : Bool, ∑ y : Bool, F ((x,d),y)*ateBinaryDensity m g ((x,d),y) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, observed, density, mass,
    ateBinaryDensity, Bool.false_eq_true, ↓reduceIte]
  ring

/-- For [a set and evaluation point](hyp:A,z), [the unit indicator has norm
at most one](goal). -/
lemma indicator_bound {E : Type*} (A : Set E) (z : E) :
    ‖A.indicator (fun _ => (1 : ℝ)) z‖ ≤ 1 := by
  by_cases hz : z ∈ A <;> simp [Set.indicator_of_mem,Set.indicator_of_notMem,hz]

/-- Given [a full closed-range pair](hyp:h), [the observed marginal of its causal
completion is exactly the original sampling law](goal), with no strict overlap. -/
lemma observed_law (PX : ProbabilityMeasure X) (m : X → ℝ)
    (g : Bool → X → ℝ) (h : IsAteNuisancePair m g) :
    (law PX m g h).map observed_measurable.aemeasurable = ateBinaryLaw PX m g h := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro A hA
  apply (measureReal_eq_measureReal_iff).mp
  rw [← integral_indicator_one hA, ← integral_indicator_one hA]
  change (∫ z, A.indicator (fun _ => (1 : ℝ)) z ∂
    Measure.map observed (law PX m g h : Measure (X × Flags))) = _
  rw [integral_map observed_measurable.aemeasurable
    (measurable_const.indicator hA).aestronglyMeasurable]
  calc
    (∫ z, A.indicator (fun _ => (1 : ℝ)) (observed z)
        ∂(law PX m g h : Measure (X × Flags))) =
        ∫ x, ∑ b : Flags, A.indicator (fun _ => (1 : ℝ)) (observed (x,b))*density m g (x,b)
          ∂(PX : Measure X) :=
      integral_formula PX m g h _ ((measurable_const.indicator hA).comp observed_measurable)
        (fun z => indicator_bound A (observed z))
    _ = ∫ x, ∑ d : Bool, ∑ y : Bool,
        A.indicator (fun _ => (1 : ℝ)) ((x,d),y)*ateBinaryDensity m g ((x,d),y)
          ∂(PX : Measure X) :=
      integral_congr_ae (ae_of_all _ fun x => observed_cell_identity m g _ x)
    _ = ∫ z, A.indicator (fun _ => (1 : ℝ)) z
        ∂(ateBinaryLaw PX m g h : Measure ((X × Bool) × Bool)) :=
      (binary_integral_formula PX m g h _ (measurable_const.indicator hA) (indicator_bound A)).symm


/-- At [the completed data point](hyp:z), [the real potential-outcome contrast is the treated binary value minus the control binary value](goal). -/
def contrast (z : X × Flags) : ℝ := boolReal z.2.2.1-boolReal z.2.2.2

/-- [The contrast is measurable and bounded by one in absolute value](goal). -/
lemma contrast_data : Measurable (contrast (X := X)) ∧ ∀ z : X × Flags, ‖contrast z‖ ≤ 1 := by
  have hBool : Measurable boolReal := measurable_of_countable _
  refine ⟨(hBool.comp measurable_snd.snd.fst).sub (hBool.comp measurable_snd.snd.snd),?_⟩
  rintro ⟨x,d,y1,y0⟩
  cases y1 <;> cases y0 <;> norm_num [contrast,boolReal]

/-- Given [the full closed-range pair](hyp:h), [the causal completion's actual
potential-outcome expectation is the marked regression contrast](goal).
No claim of identification from the unmarked observation law is made. -/
lemma causal_ate (PX : ProbabilityMeasure X) (m : X → ℝ)
    (g : Bool → X → ℝ) (h : IsAteNuisancePair m g) :
    (∫ z, contrast z ∂(law PX m g h : Measure (X × Flags))) =
      Definitions.AteAlternativeTarget PX g := by
  rw [integral_formula PX m g h contrast contrast_data.1 contrast_data.2]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [Fintype.sum_prod_type,
      Fintype.sum_bool,contrast,boolReal,density,mass,Bool.false_eq_true,↓reduceIte]
    ring

/-- For [a bounded measurable observation](hyp:F,hF,hB), [its conditional
expectation given X is the actual finite conditional-cell mean](goal).
The denominator is exactly one, including boundary propensities. -/
lemma conditional_formula (PX : ProbabilityMeasure X) (m : X → ℝ)
    (g : Bool → X → ℝ) (h : IsAteNuisancePair m g) (F : X × Flags → ℝ)
    (hF : Measurable F) (hB : ∀ z, ‖F z‖ ≤ 1) :
    ((law PX m g h : Measure (X × Flags))[F |
      MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace X)]) =ᵐ[
        (law PX m g h : Measure (X × Flags))]
      (fun z => ∑ b : Flags,F (z.1,b)*density m g (z.1,b)) := by
  have hi : Integrable F (law PX m g h : Measure (X × Flags)) :=
    (integrable_const (1 : ℝ)).mono' hF.aestronglyMeasurable (ae_of_all _ hB)
  have hc := GeneralUpperBiasComponents.density_condExp_ratio (PX : Measure X)
    (Measure.count : Measure Flags) (law PX m g h) (density m g) F
    (represents PX m g h) hi
  have hm (x : X) : marginalDensity (Measure.count : Measure Flags) (density m g) x = 1 :=
    density_normalizes m g x
  simp only [hm,div_one] at hc
  simpa only [integral_count] using hc

omit [MeasurableSpace X] in
/-- For [potential-outcome and treatment events](hyp:A,B), [their conditional
cell probabilities factor under the constructed product kernel](goal). -/
lemma event_factorization (m : X → ℝ) (g : Bool → X → ℝ)
    (A : Set (ℝ × ℝ)) (B : Set Bool) (x : X) :
    (∑ b : Flags, (A ×ˢ B).indicator (fun _ => (1 : ℝ))
      ((boolReal b.2.1,boolReal b.2.2),b.1)*density m g (x,b)) =
    (∑ b : Flags,A.indicator (fun _ => (1 : ℝ))
      (boolReal b.2.1,boolReal b.2.2)*density m g (x,b)) *
    (∑ b : Flags,B.indicator (fun _ => (1 : ℝ)) b.1*density m g (x,b)) := by
  have hf (a : ℝ × ℝ) (d : Bool) :
      (A ×ˢ B).indicator (fun _ => (1 : ℝ)) (a,d) =
      A.indicator (fun _ => (1 : ℝ)) a * B.indicator (fun _ => (1 : ℝ)) d := by
    by_cases ha : a ∈ A <;> by_cases hd : d ∈ B <;> simp [ha,hd]
  simp_rw [hf]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,density,mass,
    Bool.false_eq_true,↓reduceIte]
  ring

/-- Given [the full marked pair](hyp:h), [the constructed potential outcomes
and treatment satisfy the paper's event-form conditional ignorability](goal).
Their conditional independence is derived from the constructed kernel. -/
lemma ignorability (PX : ProbabilityMeasure X) (m : X → ℝ)
    (g : Bool → X → ℝ) (h : IsAteNuisancePair m g) :
    JointIgnorability (law PX m g h : Measure (X × Flags)) Prod.fst (fun z => z.2.1)
      (fun z => boolReal z.2.2.1) (fun z => boolReal z.2.2.2) := by
  intro A hA B hB
  have hBool : Measurable boolReal := measurable_of_countable _
  have hY : Measurable (fun z : X × Flags => (boolReal z.2.2.1,boolReal z.2.2.2)) :=
    (hBool.comp measurable_snd.snd.fst).prodMk (hBool.comp measurable_snd.snd.snd)
  have hD : Measurable (fun z : X × Flags => z.2.1) := measurable_snd.fst
  have hJ := conditional_formula PX m g h
    (fun z => (A ×ˢ B).indicator (fun _ => (1 : ℝ))
      ((boolReal z.2.2.1,boolReal z.2.2.2),z.2.1))
    ((measurable_const.indicator (hA.prod hB)).comp (hY.prodMk hD))
    (fun z => indicator_bound (A ×ˢ B) _)
  have hYA := conditional_formula PX m g h
    (fun z => A.indicator (fun _ => (1 : ℝ)) (boolReal z.2.2.1,boolReal z.2.2.2))
    ((measurable_const.indicator hA).comp hY) (fun z => indicator_bound A _)
  have hDB := conditional_formula PX m g h
    (fun z => B.indicator (fun _ => (1 : ℝ)) z.2.1)
    ((measurable_const.indicator hB).comp hD) (fun z => indicator_bound B _)
  filter_upwards [hJ,hYA,hDB] with z hz ha hb
  rw [hz,ha,hb]
  exact event_factorization m g A B z.1

omit [MeasurableSpace X] in
/-- [The observed real outcome equals the potential outcome selected by actual
treatment, pointwise and hence almost everywhere](goal). -/
lemma consistency : ∀ z : X × Flags,
    boolReal (observed z).2 = if z.2.1 then boolReal z.2.2.1 else boolReal z.2.2.2 := by
  rintro ⟨x,d,y1,y0⟩
  cases d <;> rfl

/-- Given [any original marked alternative](hyp:A), [its actual causal value is
the potential-outcome expectation in the explicit completion](goal). -/
noncomputable def causalSourceTarget {K : ℕ}
    (A : MarkedAteAlternativeSourceReview.Alternative K) : ℝ :=
  ∫ z, contrast z ∂(law A.PX A.m A.g A.valid : Measure (AteCube K × Flags))

/-- Given [any original marked alternative](hyp:A), [the source causal target
is exactly its existing marked target](goal); observation law and marks are not
assumed injectively related. -/
lemma causalSourceTarget_eq_marked {K : ℕ}
    (A : MarkedAteAlternativeSourceReview.Alternative K) :
    causalSourceTarget A = A.target := by
  exact causal_ate A.PX A.m A.g A.valid


-- keep: Currently unused saved-checkpoint/API compatibility endpoint completion_certificate in AEScopeSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Given [an original marked alternative](hyp:A), [the explicit completion
has the unchanged observed law, satisfies the existing causal source reading,
and has the original marked target as its potential-outcome expectation](goal).
This certificate does not contain an overlap or observed-law injectivity field. -/
lemma completion_certificate {K : ℕ}
    (A : MarkedAteAlternativeSourceReview.Alternative K) :
    (law A.PX A.m A.g A.valid).map observed_measurable.aemeasurable = A.law ∧
    Assumptions.Pin80 (law A.PX A.m A.g A.valid : Measure (AteCube K × Flags))
      Prod.fst (fun z => z.2.1) (fun z => boolReal (observed z).2)
      (fun z => boolReal z.2.2.1) (fun z => boolReal z.2.2.2) ∧
    causalSourceTarget A = A.target := by
  refine ⟨observed_law A.PX A.m A.g A.valid,?_,causalSourceTarget_eq_marked A⟩
  exact ⟨ignorability A.PX A.m A.g A.valid,ae_of_all _ consistency⟩

/-- Given [the original paired-construction inputs](hyp:K,PX,hU,mhat,ghat,hmg,hgg,c,hb,εm,εg,hs,r,hr,B,hB,signs),
[the source target is the actual causal potential-outcome expectation of that
same constructed alternative](goal). Closed radii and zero arms are retained;
the observed marginal is unchanged by completion_certificate. -/
noncomputable def pairedAlternativeCausalSourceTarget (K : ℕ)
    (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ)
    (hmg : Measurable mhat) (hgg : ∀ d,Measurable (ghat d))
    (c : ℝ) (hb : Assumptions.EstimatorMargin mhat ghat c)
    (εm εg : ℝ≥0) (hs : Assumptions.AteAlternativeRadiiSmall εm εg c)
    (r : ℕ) (hr : 0 < r)
    (B : Fin (2^(r-1)) × Bool → Set (AteCube K)) (hB : Definitions.IsPairedPartition B)
    (signs : Fin (2^(r-1)) → Bool) : ℝ :=
  causalSourceTarget (MarkedAteAlternativeSourceReview.pairedAlternative K PX hU
    mhat ghat hmg hgg c hb εm εg hs r hr B hB signs)

/-- Given [the unchanged paired-construction inputs](hyp:K,PX,hU,mhat,ghat,hmg,hgg,c,hb,εm,εg,hs,r,hr,B,hB,signs),
[the actual causal target equals the existing source-family marked target](goal),
so the old separation identity and rate proofs keep their exact values. -/
lemma pairedAlternativeCausalSourceTarget_eq_marked (K : ℕ)
    (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ)
    (hmg : Measurable mhat) (hgg : ∀ d,Measurable (ghat d))
    (c : ℝ) (hb : Assumptions.EstimatorMargin mhat ghat c)
    (εm εg : ℝ≥0) (hs : Assumptions.AteAlternativeRadiiSmall εm εg c)
    (r : ℕ) (hr : 0 < r)
    (B : Fin (2^(r-1)) × Bool → Set (AteCube K)) (hB : Definitions.IsPairedPartition B)
    (signs : Fin (2^(r-1)) → Bool) :
    pairedAlternativeCausalSourceTarget K PX hU mhat ghat hmg hgg c hb εm εg hs r hr B hB signs =
      MarkedAteAlternativeSourceReview.pairedAlternativeSourceTarget K PX hU
        mhat ghat hmg hgg c hb εm εg hs r hr B hB signs := by
  exact causalSourceTarget_eq_marked _

end Papers.GeneralFunctional.Post122AteCausal




open MeasureTheory
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.Post122AteCausal

-- keep: Currently unused saved-checkpoint/API compatibility endpoint pairedAlternativeCausalSeparation in AEScopeSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the cube dimension](hyp:K), [the original uniform covariate law](hyp:PX)
with [its reference identity](hyp:hU), [the fitted propensity](hyp:mhat),
[the fitted arm means](hyp:ghat), [their measurability](hyp:hmg,hgg),
[the common margin](hyp:c) satisfying [the original fitted probability box](hyp:hb),
[the nonnegative radii](hyp:εm,εg) satisfying [the original closed bounds](hyp:hs),
[the partition exponent](hyp:r) with [its positivity](hyp:hr),
[the paired cells](hyp:B) satisfying [measurable paired partition conditions](hyp:hB)
and [the original constant and centered-propensity balances](hyp:hpartition),
and [the signs](hyp:signs), [the actual causal potential-outcome target of the
same constructed alternative equals the anchor contrast minus exactly twice
the product of the radii](goal). The closed boundary and zero-radius cases
are retained; the old unrestricted polynomial identity remains support. -/
lemma pairedAlternativeCausalSeparation (K : ℕ)
    (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ)
    (hmg : Measurable mhat) (hgg : ∀ d,Measurable (ghat d))
    (c : ℝ) (hb : Assumptions.EstimatorMargin mhat ghat c)
    (εm εg : ℝ≥0) (hs : Assumptions.AteAlternativeRadiiSmall εm εg c)
    (r : ℕ) (hr : 0 < r)
    (B : Fin (2^(r-1)) × Bool → Set (AteCube K)) (hB : Definitions.IsPairedPartition B)
    (hpartition : Assumptions.AteSelectedPartition (PX : Measure (AteCube K)) mhat r B)
    (signs : Fin (2^(r-1)) → Bool) :
    pairedAlternativeCausalSourceTarget K PX hU mhat ghat hmg hgg c hb εm εg hs r hr B hB signs =
      Definitions.AteAlternativeTarget PX ghat - 2*(εm : ℝ)*(εg : ℝ) := by
  rw [pairedAlternativeCausalSourceTarget_eq_marked]
  exact AteSeparationComponents.ate_separation_actual PX mhat ghat hgg c hb εm εg
    r hr B hB hpartition signs

end Papers.GeneralFunctional.Post122AteCausal

end Post122AteCausalCompletion34
