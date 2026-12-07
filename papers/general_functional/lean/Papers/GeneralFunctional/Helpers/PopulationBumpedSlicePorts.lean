module
public import Papers.GeneralFunctional.Helpers.PopulationBumpedSliceOwner
public import Papers.GeneralFunctional.Helpers.PopulationBumpedSliceReadings
public import Papers.GeneralFunctional.Helpers.PopulationSourceContracts
public import Papers.GeneralFunctional.Helpers.PopulationAnchorTransport
public import Papers.GeneralFunctional.Helpers.PopulationSecondTransport
public import Papers.GeneralFunctional.Helpers.PopulationBumpTransport
public import Papers.GeneralFunctional.Helpers.BumpedSliceAnchoredPorts02

/-! Population bumped-slice statements on full compatible families and fixed derivative spaces. -/
@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.PopulationBumpedSlicePorts
open RawCommonVersionsProposal SupportScopeFollowup LawCoveredPeanoSourceRepair
open DirectLawL2Transport PopulationBumpedSliceReadings
-- @env: S3
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (η : (R : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
    ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 R)

/-- For [reference measures on the three coordinates](hyp:μ₁,μ₂,μW), a [model of paired laws](hyp:model), [anchor laws](hyp:P,Q), and a [population nuisance family](hyp:η), [invariance under a bump](goal) means that, along the [paired density direction](hyp:d) multiplied by the [function of the first coordinate](hyp:ψ), every model law at a time of absolute value at most the [interval cap](hyp:ct) has nuisance equal almost everywhere to the anchor nuisance under its own training marginal. -/
def AdmittedPopulationBumpInvariance
    (d : RawDirection (Z₁ × Z₂) W) (ct : ℝ) (ψ : Z₁ → ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ ct →
    ∀ R : ProbabilityMeasure ((Z₁ × Z₂) × W), ∀ S : ProbabilityMeasure (Z₁ × Z₂),
      (R : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure +
        t • (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) →
      (S : Measure _).toSignedMeasure = (Q : Measure _).toSignedMeasure +
        t • ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) →
      (R, S) ∈ model →
      (η R S : Z₁ × Z₂ → ℝ) =ᵐ[(trainingMarginal R : Measure (Z₁ × Z₂))]
        (η P Q : Z₁ × Z₂ → ℝ)

/-- For [coordinate reference measures](hyp:μ₁,μ₂,μW), a [paired-law model](hyp:model), [anchor laws](hyp:P,Q), and a [population nuisance](hyp:η), [first derivative transport](goal) requires every derivative along a bounded feasible direction to remain differentiable after each admitted paired sign bump, with derivative equal almost everywhere to the original derivative multiplied by that bump. The bump uses [a number of cell pairs](hyp:m) that [is positive](hyp:hm), [cells on the first coordinate](hyp:cells), and [their paired partition property](hyp:hcells); derivatives are compared in the anchor's square-integrable function space. -/
def FirstPopulationBumpTransport
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) : Prop :=
  ∀ d : RawDirection (Z₁ × Z₂) W,
    BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d →
    (∃ a : ℝ, 0 < a ∧ LawSegment μ₁ μ₂ μW model P Q d a) →
    ∀ v : PopulationL2 P,
      HasDerivAt (fun t => anchorNuisance P η
        (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
        (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)) v 0 →
      ∀ signs : Fin m → Bool,
        let ψ := Definitions.GeneralPairedBump m hm cells hcells signs
        SourceBk4Natural μ₁ μ₂ μW model P Q d none ψ →
        ∃ vψ : PopulationL2 P,
          HasDerivAt (fun t => anchorNuisance P η
            (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) t)
            (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) t)) vψ 0 ∧
          (vψ : Z₁ × Z₂ → ℝ) =ᵐ[(trainingMarginal P : Measure (Z₁ × Z₂))]
            (fun z => ψ z.1 * v z)

/-- For [coordinate reference measures](hyp:μ₁,μ₂,μW), a [paired-law model](hyp:model), [anchor laws](hyp:P,Q), and a [population nuisance](hyp:η), [mixed second-difference transport](goal) requires every feasible pair's limit to persist under admitted paired sign bumps and to equal itself multiplied by the squared bump almost everywhere. The bumps use [a number of cell pairs](hyp:m) that [is positive](hyp:hm), [first-coordinate cells](hyp:cells), and [their paired partition property](hyp:hcells). -/
def DirectSecondPopulationBumpTransport
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) : Prop :=
  ∀ request : LawPairRequest μ₁ μ₂ μW model P Q,
    ∀ v : PopulationL2 P,
      PopulationSecondDifferenceLimit P Q η
        (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW request.d)
        (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW request.e) v →
      ∀ signs : Fin m → Bool,
        let ψ := Definitions.GeneralPairedBump m hm cells hcells signs
        SourceBk4Natural μ₁ μ₂ μW model P Q request.d (some request.e) ψ →
        PopulationSecondDifferenceLimit P Q η
          (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW (modulateRaw ψ request.d))
          (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW (modulateRaw ψ request.e)) v ∧
        (v : Z₁ × Z₂ → ℝ) =ᵐ[(trainingMarginal P : Measure (Z₁ × Z₂))]
          (fun z => ψ z.1 ^ 2 * v z)

variable
  (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γη : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)

/-- If [the nuisance and regression have compatible selected versions on the original and modulated law families](hyp:h_owner), [the anchor belongs to the model](hyp:hMember), and [the two anchor densities represent their laws](hyp:hp,hq), then for [a positive number of cell pairs](hyp:hm) forming [a paired partition](hyp:hcells), [every actual first nuisance derivative transports under admitted paired sign bumps in the fixed anchor space](goal). -/
-- @node: owner_firstPopulationBumpTransport
lemma owner_firstPopulationBumpTransport
    (h_owner : PopulationNuisanceVersions.CompatibleOwner μ₁ μ₂ μW M model
      γClass η Γγ Γη valueγ Γ (fun _ => p) (fun _ => q) P Q)
    (hMember : (P, Q) ∈ model)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q q)
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) :
    FirstPopulationBumpTransport μ₁ μ₂ μW model P Q η m hm cells hcells := by
  have hLocal := PopulationBumpedSliceOwner.localOwner_of_source
    μ₁ μ₂ μW M model γClass η Γγ Γη valueγ Γ P Q
    (fun _ => p) (fun _ => q) (fun _ => p) (fun _ => q) h_owner hMember hp hq
  intro d hd hSegment v hD signs
  dsimp only
  intro hBumped
  let ψ := Definitions.GeneralPairedBump m hm cells hcells signs
  have hψm : Measurable ψ := PairedBumpComponents.bump_measurable hm cells hcells signs
  have hSign (x : Z₁) : ψ x = 1 ∨ ψ x = -1 :=
    sq_eq_one_iff.mp (PairedBumpComponents.bump_square_one hm cells hcells signs x)
  have hS : MeasurableSet {z : Z₁ × Z₂ | ψ z.1 = 1} :=
    (hψm.comp measurable_fst) (measurableSet_singleton 1)
  exact PopulationBumpTransport.owner_population_first_derivative_transport
    μ₁ μ₂ μW M model (fun _ => p) (fun _ => q) γClass η Γγ Γη valueγ Γ P Q p q
    hLocal hp hq η Γ (fun R S f g hAd => (h_owner.1 R S f g hAd).2.1)
    d hd hSegment ψ hψm hSign hS hBumped v hD

/-- If [the nuisance and regression have compatible selected versions](hyp:h_owner), [the anchor is a model law pair](hyp:hMember), and [its densities represent the two laws](hyp:hp,hq), then for [a positive number of cell pairs](hyp:hm) forming [a paired partition](hyp:hcells), [mixed second-difference limits transport under every admitted paired sign bump on feasible law rectangles](goal). -/
-- @node: owner_directSecondPopulationBumpTransport
lemma owner_directSecondPopulationBumpTransport
    (h_owner : PopulationNuisanceVersions.CompatibleOwner μ₁ μ₂ μW M model
      γClass η Γγ Γη valueγ Γ (fun _ => p) (fun _ => q) P Q)
    (hMember : (P, Q) ∈ model)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q q)
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) :
    DirectSecondPopulationBumpTransport μ₁ μ₂ μW model P Q η m hm cells hcells := by
  have hLocal := PopulationBumpedSliceOwner.localOwner_of_source
    μ₁ μ₂ μW M model γClass η Γγ Γη valueγ Γ P Q
    (fun _ => p) (fun _ => q) (fun _ => p) (fun _ => q) h_owner hMember hp hq
  intro request v hLimit signs
  dsimp only
  intro hBumped
  let ψ := Definitions.GeneralPairedBump m hm cells hcells signs
  have hψm : Measurable ψ := PairedBumpComponents.bump_measurable hm cells hcells signs
  have hSquare (x : Z₁) : ψ x ^ 2 = 1 :=
    PairedBumpComponents.bump_square_one hm cells hcells signs x
  have hSign (x : Z₁) : ψ x = 1 ∨ ψ x = -1 := sq_eq_one_iff.mp (hSquare x)
  have hS : MeasurableSet {z : Z₁ × Z₂ | ψ z.1 = 1} :=
    (hψm.comp measurable_fst) (measurableSet_singleton 1)
  constructor
  · exact PopulationBumpTransport.owner_population_second_difference_transport
      μ₁ μ₂ μW M model (fun _ => p) (fun _ => q) γClass η Γγ Γη valueγ Γ P Q p q
      hLocal hp hq η Γ
      (fun R S f g hAd => (h_owner.1 R S f g hAd).2.1)
      request ψ hψm hSign hS hBumped v hLimit
  · exact Filter.Eventually.of_forall (fun z => by
      change v z = ψ z.1 ^ 2 * v z
      rw [hSquare z.1, one_mul])

/-- Suppose [the population nuisance has compatible selected versions](hyp:h_owner), [the anchor belongs to the model](hyp:hMember), [its two densities represent the laws](hyp:hp,hq), and [the perturbation direction is bounded and integrable](hyp:hd). If [the number of cell pairs is positive](hyp:hm), [the cells form a paired partition](hyp:hcells), and [the nuisance is invariant on the entire original closed interval](hyp:hInv), then [it is invariant at every admitted bumped law on that same interval for every paired sign choice](goal). -/
-- @node: owner_admittedPopulationBumpInvariance
lemma owner_admittedPopulationBumpInvariance
    (h_owner : PopulationNuisanceVersions.CompatibleOwner μ₁ μ₂ μW M model
      γClass η Γγ Γη valueγ Γ (fun _ => p) (fun _ => q) P Q)
    (hMember : (P, Q) ∈ model)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q q)
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d)
    (ct : ℝ) (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells)
    (hInv : StatisticalInvariantOnClosedIntervalPopulation μ₁ μ₂ μW model P Q η d ct) :
    ∀ signs : Fin m → Bool, AdmittedPopulationBumpInvariance μ₁ μ₂ μW model P Q η d ct
      (Definitions.GeneralPairedBump m hm cells hcells signs) := by
  have hLocal := PopulationBumpedSliceOwner.localOwner_of_source
    μ₁ μ₂ μW M model γClass η Γγ Γη valueγ Γ P Q
    (fun _ => p) (fun _ => q) (fun _ => p) (fun _ => q) h_owner hMember hp hq
  intro signs
  exact PopulationBumpTransport.owner_population_bump_invariance
    μ₁ μ₂ μW M model (fun _ => p) (fun _ => q) γClass η Γγ Γη valueγ Γ P Q p q
    hLocal hp hq d hd ct hInv (Definitions.GeneralPairedBump m hm cells hcells signs)
    (PairedBumpComponents.bump_measurable hm cells hcells signs)
    (fun x => sq_eq_one_iff.mp (PairedBumpComponents.bump_square_one hm cells hcells signs x))

/-- If [the population regression and nuisance share compatible selected versions on the full original and modulated families](hyp:h_owner), then [using the regression in both positions gives compatible reference-space versions with the same common presentations](goal). -/
-- @node: owner_repeatedGammaCompatible
lemma owner_repeatedGammaCompatible
    (h_owner : PopulationNuisanceVersions.CompatibleOwner μ₁ μ₂ μW M model
      γClass η Γγ Γη valueγ Γ (fun _ => p) (fun _ => q) P Q) :
    Assumptions.SourceBkOwner1AtAnchorCompatible μ₁ μ₂ μW M model
      γClass (fun R _S => γClass R) Γγ (fun x f _g => Γγ x f)
      valueγ (fun x f _g => valueγ x f) (fun _ => p) (fun _ => q) P Q := by
  constructor
  · intro R S f g hAd
    obtain ⟨hγ, _hη, hFibre⟩ := h_owner.1 R S f g hAd
    refine ⟨hγ, hγ, ?_⟩
    filter_upwards [hFibre] with x hx
    exact ⟨hx.1, hx.1⟩
  · intro g k a rmod hMem hp hq hg hig hk hik hbg hbk ha hr hLaw hMod
    obtain ⟨p0, q0, g0, k0, hp0, hq0, hg0, hk0, hAll, hMods⟩ :=
      h_owner.2 g k a rmod hMem hp hq hg hig hk hik hbg hbk ha hr hLaw hMod
    refine ⟨p0, q0, g0, k0, hp0, hq0, hg0, hk0, ?_, ?_⟩
    · intro t ht
      have hAt := hAll t ht
      exact ⟨hAt.1, hAt.2.1, hAt.2.2.1, hAt.2.2.2.1, hAt.2.2.2.1⟩
    · intro ψ C hψ hC hBound
      dsimp only
      intro hcG hcK t ht
      have hAt := hMods ψ C hψ hC hBound hcG hcK t ht
      exact ⟨hAt.1, hAt.2.1, hAt.2.2.1, hAt.2.2.2.1, hAt.2.2.2.1⟩

/-- Given [compatible population versions](hyp:h_owner), [model membership of the anchor](hyp:hMember), [density representations of both anchor laws](hyp:hp,hq), a [bounded integrable direction](hyp:hd), [a positive number of cell pairs](hyp:hm), and [a paired partition](hyp:hcells), [reference-space regression invariance transfers to every paired bump whenever original invariance holds, and both first derivative and mixed second-difference transports hold](goal). -/
-- @node: owner_referenceGammaBumpTransports
lemma owner_referenceGammaBumpTransports
    (h_owner : PopulationNuisanceVersions.CompatibleOwner μ₁ μ₂ μW M model
      γClass η Γγ Γη valueγ Γ (fun _ => p) (fun _ => q) P Q)
    (hMember : (P, Q) ∈ model)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q q)
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d)
    (ct : ℝ) (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) :
    (StatisticalInvariantOnClosedInterval μ₁ μ₂ μW model P Q
      (fun R _S => γClass R) d ct →
      ∀ signs : Fin m → Bool, AdmittedStatisticalBumpInvariance μ₁ μ₂ μW model P Q
        (fun R _S => γClass R) d ct
        (Definitions.GeneralPairedBump m hm cells hcells signs)) ∧
    FirstLawBumpTransport μ₁ μ₂ μW model P Q
      (fun R _S => γClass R) m hm cells hcells ∧
    DirectSecondLawBumpTransport μ₁ μ₂ μW model P Q
      (fun R _S => γClass R) m hm cells hcells := by
  have hRepeated := owner_repeatedGammaCompatible μ₁ μ₂ μW M model P Q η
    γClass Γγ Γη valueγ Γ p q h_owner
  have hLocal := BumpedSliceAnchoredOwnerProposal.localOwner_of_source
    μ₁ μ₂ μW M model γClass (fun R _S => γClass R) Γγ (fun x f _g => Γγ x f)
    valueγ (fun x f _g => valueγ x f) P Q
    (fun _ => p) (fun _ => q) (fun _ => p) (fun _ => q)
    hRepeated hMember hp hq
  have hInv := BumpedSliceAnchoredPorts.owner_statistical_bump_invariance_anchored
    μ₁ μ₂ μW M model (fun _ => p) (fun _ => q)
    γClass (fun R _S => γClass R) Γγ (fun x f _g => Γγ x f)
    valueγ (fun x f _g => valueγ x f) P Q p q
    hLocal hMember hp hq d hd ct m hm cells hcells
  have hFirst := BumpedSliceAnchoredPorts.owner_statistical_first_bump_transport_anchored
    μ₁ μ₂ μW M model (fun _ => p) (fun _ => q)
    γClass (fun R _S => γClass R) Γγ (fun x f _g => Γγ x f)
    valueγ (fun x f _g => valueγ x f) P Q p q
    hLocal hMember hp hq m hm cells hcells
  have hSecond := BumpedSliceAnchoredPorts.owner_statistical_second_bump_transport_anchored
    μ₁ μ₂ μW M model (fun _ => p) (fun _ => q)
    γClass (fun R _S => γClass R) Γγ (fun x f _g => Γγ x f)
    valueγ (fun x f _g => valueγ x f) P Q p q
    hLocal hMember hp hq m hm cells hcells
  exact ⟨hInv.2, hFirst.2, hSecond.2⟩

/-- Suppose [the physical nuisance represents the population classes](hyp:_h_versions), [the slice class is convex](hyp:h_sliceClass), [the nuisances have conditional slice dependence](hyp:_h_slice) and [compatible bumped-slice dependence](hyp:_h_dependence), and [their selected versions share compatible original and modulated presentations](hyp:h_owner). With [valid direction norms](hyp:_h_normG,_h_normK) satisfying [the two modulation bounds](hyp:_h_modG,_h_modK), [an anchor in the model](hyp:hMember), [representative anchor densities](hyp:hp,hq), [a bounded integrable direction](hyp:hd) satisfying [the bumped-slice perturbation conditions](hyp:_hPerturbation), and [a positive number of cell pairs](hyp:hm) forming [a paired partition](hyp:hcells), [the literal slice identities and common presentations hold, compatible pair frames preserve bump admissibility and supply nuisance and regression expansions, full-interval invariance transfers to admitted bumps, and first and mixed second derivative transports follow under their respective differentiability assumptions; target-independent slice maps also agree almost everywhere with their zero-target-section specialization and admit the corresponding carriers and transports](goal). -/
-- @node: SourceBumpedSlicePopulation
lemma SourceBumpedSlicePopulation
    (ηRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (_h_versions : ∀ R S, (R, S) ∈ model →
      Assumptions.IsSelectedL2Version (trainingMarginal R : Measure (Z₁ × Z₂))
        (η R S) (ηRaw R S))
    (h_sliceClass : Assumptions.SliceClassConvex μ₂ μW M)
    (_h_slice : PopulationSourceContracts.SourceConditionalSliceDependencePopulation
      μ₁ μ₂ μW M model γClass η)
    (_h_dependence : SourceBumpedSliceDependencePopulation μ₁ μ₂ μW M model η Γη Γ)
    (h_owner : PopulationNuisanceVersions.CompatibleOwner μ₁ μ₂ μW M model
      γClass η Γγ Γη valueγ Γ (fun _ => p) (fun _ => q) P Q)
    (_h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (_h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (_h_modG : BumpPresentationComponents.Family.NormModulation
      ((μ₁.prod μ₂).prod μW) (fun o => o.1.1) normG)
    (_h_modK : BumpPresentationComponents.Family.NormModulation (μ₁.prod μ₂) Prod.fst normK)
    (hMember : (P, Q) ∈ model)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q q)
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d)
    (_hPerturbation : Assumptions.BumpedSlicePerturbation
      ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) ps qs model P Q d)
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) (ct : ℝ) :
    (∀ signs : Fin m → Bool,
      let ψ := Definitions.GeneralPairedBump m hm cells hcells signs
      ∀ t z₁, Definitions.ConditionalDensitySlices
        (Definitions.affineDensity p (modulateRaw ψ d).1 t)
        (Definitions.affineDensity q (modulateRaw ψ d).2 t) z₁ =
        Definitions.ConditionalDensitySlices
          (Definitions.affineDensity p d.1 (t * ψ z₁))
          (Definitions.affineDensity q d.2 (t * ψ z₁)) z₁) ∧
    (∀ a : ℝ, 0 < a → LawSegment μ₁ μ₂ μW model P Q d a →
      PopulationBumpedSliceOwner.OriginalPathNuisanceVersions μ₁ μ₂ μW M model P Q p q d a
        γClass η valueγ Γ ∧
      (∀ rmod : ℝ,
        Assumptions.BumpModulationClosure μ₁ μ₂ μW ps qs model P Q d rmod →
        RawCommonVersionsProposal.JointOriginalModulationPresentation
          μ₁ μ₂ μW M model P Q p q d a rmod ∧
        RawCommonVersionsProposal.OriginalModulatedDensityRepresentations
          μ₁ μ₂ μW P Q p q d rmod)) ∧
    (∀ request : LawPairRequest μ₁ μ₂ μW model P Q,
      ∃ F : NaturalCompatiblePairFrame μ₁ μ₂ μW M model P Q p q request.d request.e,
        FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 Γ
          F.u F.v m hm cells hcells ct ∧
        FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0
          (fun x f (_g : Z₂ → ℝ) => valueγ x f) F.u F.v m hm cells hcells ct ∧
        (SourcePin113 μ₂ M Γ →
          FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0
            (fun x f (_g : Z₂ → ℝ) => Γ x f (fun _ => 0)) F.u F.v m hm cells hcells ct) ∧
        (∀ ψ : Z₁ → ℝ, SourceBk4Natural μ₁ μ₂ μW model P Q request.d none ψ ↔
          SourceBk4Natural μ₁ μ₂ μW model P Q F.u none ψ) ∧
        (∀ ψ : Z₁ → ℝ, SourceBk4Natural μ₁ μ₂ μW model P Q request.d (some request.e) ψ ↔
          SourceBk4Natural μ₁ μ₂ μW model P Q F.u (some F.v) ψ)) ∧
    (StatisticalInvariantOnClosedIntervalPopulation μ₁ μ₂ μW model P Q η d ct →
      ∀ signs : Fin m → Bool, AdmittedPopulationBumpInvariance μ₁ μ₂ μW model P Q η d ct
        (Definitions.GeneralPairedBump m hm cells hcells signs)) ∧
    (LawCoveredPeanoSourceRepair.StatisticalInvariantOnClosedInterval μ₁ μ₂ μW model P Q
      (fun R _S => γClass R) d ct →
      ∀ signs : Fin m → Bool, AdmittedStatisticalBumpInvariance μ₁ μ₂ μW model P Q
        (fun R _S => γClass R) d ct (Definitions.GeneralPairedBump m hm cells hcells signs)) ∧
    (ActualLawFirstDifferentiabilityPopulation μ₁ μ₂ μW model P Q normG normK η →
      FirstPopulationBumpTransport μ₁ μ₂ μW model P Q η m hm cells hcells) ∧
    (LateActualFirstInvariantQ.ActualLawFirstDifferentiability μ₁ μ₂ μW model P Q
      normG normK (fun R _S => γClass R) →
      FirstLawBumpTransport μ₁ μ₂ μW model P Q (fun R _S => γClass R) m hm cells hcells) ∧
    (SourcePin113 μ₂ M Γ →
      (∀ x f g, f ∈ M → Integrable g μ₂ →
        Γ x f (fun _ => 0) =ᵐ[μ₂] Γ x f g) ∧
      (ActualLawFirstDifferentiabilityPopulation μ₁ μ₂ μW model P Q normG normK η →
        FirstPopulationBumpTransport μ₁ μ₂ μW model P Q η m hm cells hcells)) ∧
    (SourceBumpedSliceSecondDerivativeActualPopulation μ₁ μ₂ μW M model P Q p q η Γ →
      DirectSecondPopulationBumpTransport μ₁ μ₂ μW model P Q η m hm cells hcells) ∧
    (Nonempty (DirectLawL2Transport.ActualLawSecondOrderData μ₁ μ₂ μW model P Q
      (fun R _S => γClass R)) →
      DirectSecondLawBumpTransport μ₁ μ₂ μW model P Q (fun R _S => γClass R) m hm cells hcells) ∧
    (SourcePin113 μ₂ M Γ →
      (∀ x f g, f ∈ M → Integrable g μ₂ →
        Γ x f (fun _ => 0) =ᵐ[μ₂] Γ x f g) ∧
      (SourceBumpedSliceSecondDerivativeActualPopulation μ₁ μ₂ μW M model P Q p q η Γ →
        DirectSecondPopulationBumpTransport μ₁ μ₂ μW model P Q η m hm cells hcells)) := by
  have hLocal := PopulationBumpedSliceOwner.localOwner_of_source
    μ₁ μ₂ μW M model γClass η Γγ Γη valueγ Γ P Q
    ps qs (fun _ => p) (fun _ => q) h_owner hMember hp hq
  have hRepeated := owner_repeatedGammaCompatible μ₁ μ₂ μW M model P Q η
    γClass Γγ Γη valueγ Γ p q h_owner
  have hGammaOwner := BumpedSliceAnchoredOwnerProposal.localOwner_of_source
    μ₁ μ₂ μW M model γClass (fun R _S => γClass R) Γγ (fun x f _g => Γγ x f)
    valueγ (fun x f _g => valueγ x f) P Q
    ps qs (fun _ => p) (fun _ => q) hRepeated hMember hp hq
  have hGamma := owner_referenceGammaBumpTransports μ₁ μ₂ μW M model P Q η
    γClass Γγ Γη valueγ Γ p q h_owner hMember hp hq d hd ct m hm cells hcells
  have hFirst := owner_firstPopulationBumpTransport μ₁ μ₂ μW M model P Q η
    γClass Γγ Γη valueγ Γ p q h_owner hMember hp hq m hm cells hcells
  have hSecond := owner_directSecondPopulationBumpTransport μ₁ μ₂ μW M model P Q η
    γClass Γγ Γη valueγ Γ p q h_owner hMember hp hq m hm cells hcells
  have hQFree (hPin : SourcePin113 μ₂ M Γ) :
      ∀ x f g, f ∈ M → Integrable g μ₂ →
        Γ x f (fun _ => 0) =ᵐ[μ₂] Γ x f g := by
    intro x f g hf hg
    exact hPin x f (fun _ => 0) g ⟨hf, integrable_zero Z₂ ℝ μ₂⟩ ⟨hf, hg⟩
  refine ⟨?_, ?_, ?_, ?_, hGamma.1, (fun _ => hFirst), (fun _ => hGamma.2.1),
    (fun hPin => ⟨hQFree hPin, fun _ => hFirst⟩), (fun _ => hSecond),
    (fun _ => hGamma.2.2), (fun hPin => ⟨hQFree hPin, fun _ => hSecond⟩)⟩
  · intro signs
    exact (BumpedSlice Γ p q d d m hm cells hcells signs ct).1
  · intro a ha hLaw
    exact ⟨hLocal.original p q hp hq d hd a ha hLaw,
      fun rmod hMod => hLocal.modulation p q hp hq d hd a rmod ha hLaw hMod⟩
  · intro request
    obtain ⟨F⟩ := BumpedSliceAnchoredPorts.naturalPairFrame_of_actual_law_rectangle_anchored
      μ₁ μ₂ μW M model ps qs γClass (fun R _S => γClass R)
      Γγ (fun x f _g => Γγ x f) valueγ (fun x f _g => valueγ x f)
      h_sliceClass.1 P Q hGammaOwner p q hMember hp hq request.d request.e
      request.bounded_d request.bounded_e request.a request.b
      request.positive_a request.positive_b request.rectangle
    refine ⟨F, feasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 Γ
      F.u F.v m hm cells hcells ct,
      feasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0
        (fun x f (_g : Z₂ → ℝ) => valueγ x f) F.u F.v m hm cells hcells ct,
      (fun _ => feasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0
        (fun x f (_g : Z₂ → ℝ) => Γ x f (fun _ => 0)) F.u F.v m hm cells hcells ct),
      ?_, ?_⟩
    · intro ψ
      exact naturalBk4_first_congr_ae μ₁ μ₂ μW model P Q request.d F.u F.uG_ae F.uK_ae ψ
    · intro ψ
      exact naturalBk4_pair_congr_ae μ₁ μ₂ μW model P Q request.d request.e F.u F.v
        F.uG_ae F.uK_ae F.vG_ae F.vK_ae ψ
  · exact owner_admittedPopulationBumpInvariance μ₁ μ₂ μW M model P Q η
      γClass Γγ Γη valueγ Γ p q h_owner hMember hp hq d hd ct m hm cells hcells

end Papers.GeneralFunctional.PopulationBumpedSlicePorts
