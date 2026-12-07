module
public import Papers.GeneralFunctional.Helpers.SourceBumpScope
/-! Source slice arities, linked statistical witnesses, and paired-bump transport. -/
@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.LinkedSliceSource
/-- The input arity declared by the source object, before restricting to a model. -/
inductive InputArity where
  /-- A source object with training and target inputs. -/
  | paired
  /-- A source object with only a training input. -/
  | training
  deriving DecidableEq
/-- [Equality between any two source input arities, whether training-only or paired training and target, is decidable](goal). -/
add_decl_doc instDecidableEqInputArity
section Maps
variable {Z₁ Z₂ W : Type*} [MeasurableSpace Z₂]
/-- For [the fibre reference](hyp:μ₂), [a source-arity witness](goal) consists of a fibre-L2 map and
scalar version with one training-density input or two training/target-density inputs according
to the given source arity. -/
-- @node: Witness
def Witness (μ₂ : Measure Z₂) : InputArity → Type _
  | .paired =>
    (Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂) ×
      (Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  | .training =>
    (Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂) ×
      (Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
/-- For [the fibre reference](hyp:μ₂), [the given source arity](hyp:a), and [its chosen
witness](hyp:w), [the common two-argument fibre map](goal) is the paired map or the training map
lifted by ignoring the target argument. -/
-- @node: gamma
def gamma (μ₂ : Measure Z₂) (a : InputArity) (w : Witness (Z₁ := Z₁) (W := W) μ₂ a) :
    Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂ :=
  match a, w with
  | .paired, w => w.1
  | .training, w => fun x f _q => w.1 x f
/-- For [the fibre reference](hyp:μ₂), [the given source arity](hyp:a), and [its chosen
witness](hyp:w), [the common scalar slice map](goal) is the paired map or the training-only
version lifted by ignoring the target argument. -/
-- @node: value
def value (μ₂ : Measure Z₂) (a : InputArity) (w : Witness (Z₁ := Z₁) (W := W) μ₂ a) :
    Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ :=
  match a, w with
  | .paired, w => w.2
  | .training, w => fun x f _q => w.2 x f
/-- For [the fibre reference](hyp:μ₂), [the training slice class](hyp:M), and [the fibre
map](hyp:Γ), [target-input congruence](goal) identifies almost-everywhere equal integrable
target inputs on every admissible training slice. -/
-- @node: TargetCongruence
def TargetCongruence (μ₂ : Measure Z₂) (M : Set (Z₂ × W → ℝ))
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂) : Prop :=
  ∀ x f g g', f ∈ M → Integrable g μ₂ → Integrable g' μ₂ →
    g =ᵐ[μ₂] g' → Γ x f g = Γ x f g'
/-- For [the fibre reference](hyp:μ₂), [the training slice class](hyp:M), and [a training-only
witness](hyp:w), [that exact witness satisfies the source target-independence convention](goal),
since its scalar value map ignores the target input for every argument. -/
-- @node: training_target_independent
lemma training_target_independent (μ₂ : Measure Z₂) (M : Set (Z₂ × W → ℝ))
    (w : Witness (Z₁ := Z₁) (W := W) μ₂ .training) :
    PopulationBumpedSliceReadings.SourcePin113 μ₂ M (value μ₂ .training w) := by
  exact BumpScopeRepair.training_lift_target_independent μ₂ M w.2
end Maps
section Agreement
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
/-- For [the outer, fibre and outcome references](hyp:μ₁,μ₂,μW), [the training slice class](hyp:M),
[the law model](hyp:model), [the statistic reference measure for each training law](hyp:ν), [the
same law-indexed L2 statistic](hyp:C), [its declared input arity](hyp:a), and [one fixed
witness](hyp:w), [agreement](goal) means that this witness represents that same statistic and
its fibre classes on every admissible presentation. -/
-- @node: SliceAgreement
def SliceAgreement
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (ν : ProbabilityMeasure ((Z₁ × Z₂) × W) → Measure (Z₁ × Z₂))
    (C : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (ν P))
    (a : InputArity) (w : Witness (Z₁ := Z₁) (W := W) μ₂ a) : Prop :=
  ∀ P Q p q, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q p q →
    Assumptions.IsSelectedL2Version (ν P) (C P Q)
      (Definitions.selectedAlpha (value μ₂ a w) p q) ∧
    ∀ᵐ x ∂μ₁,
      let s := Definitions.ConditionalDensitySlices p q x
      Assumptions.IsSelectedL2Version μ₂ (gamma μ₂ a w x s.1 s.2)
        (value μ₂ a w x s.1 s.2)
/-- For [the outer, fibre and outcome references](hyp:μ₁,μ₂,μW), [the training slice class](hyp:M),
[the law model](hyp:model), [the given source input arity](hyp:a), [the statistic measure
family](hyp:ν), and [the statistic](hyp:C), [source slice dependence](goal) requires a witness
of exactly that arity representing the same statistic on every admissible presentation and
respecting L1 target-input classes. Arity describes the source object before model restriction
and is not existentially chosen. -/
-- @node: ass:bumped-slice-dependence
def SliceDependence
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (a : InputArity)
    (ν : ProbabilityMeasure ((Z₁ × Z₂) × W) → Measure (Z₁ × Z₂))
    (C : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (ν P)) : Prop :=
  ∃ w : Witness (Z₁ := Z₁) (W := W) μ₂ a, SliceAgreement μ₁ μ₂ μW M model ν C a w ∧
    TargetCongruence μ₂ M (gamma μ₂ a w)
/-- For [the outer, fibre and outcome references](hyp:μ₁,μ₂,μW), [the training slice class](hyp:M),
[the law model](hyp:model), [the statistic measure family](hyp:ν), [the statistic](hyp:C), and
[its training-only source factorization](hyp:h), [one linked witness represents that same
statistic and is target independent](goal). -/
-- @node: linked_training_witness
-- keep: Source convention certification: exposes the SAME-statistic training witness and its Pin113 proof, retained as a reviewed public source-interface endpoint.
lemma linked_training_witness
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (ν : ProbabilityMeasure ((Z₁ × Z₂) × W) → Measure (Z₁ × Z₂))
    (C : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (ν P))
    (h : SliceDependence μ₁ μ₂ μW M model .training ν C) :
    ∃ w : Witness (Z₁ := Z₁) (W := W) μ₂ .training, SliceAgreement μ₁ μ₂ μW M model ν C .training w ∧
      PopulationBumpedSliceReadings.SourcePin113 μ₂ M (value μ₂ .training w) := by
  obtain ⟨w, hw, _⟩ := h
  exact ⟨w, hw, training_target_independent μ₂ M w⟩
/-- For [the outer, fibre and outcome references](hyp:μ₁,μ₂,μW), [the training slice class](hyp:M),
[the law model](hyp:model), [the actual-population L2 statistic](hyp:C), [the paired-arity
source convention is equivalent to the retained two-input factorization](goal), using the actual
training marginal as the statistic measure. -/
-- @node: paired_iff_legacy
-- keep: Exact compatibility bridge between the new paired-arity convention and the retained legacy factorization API.
lemma paired_iff_legacy
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (C : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P) :
    SliceDependence μ₁ μ₂ μW M model .paired
      (fun P => (trainingMarginal P : Measure (Z₁ × Z₂))) C ↔
    BumpScopeRepair.SliceDependenceExists μ₁ μ₂ μW M model C := by
  constructor
  · rintro ⟨w, hw, he⟩
    exact ⟨w.1, w.2, hw, he⟩
  · rintro ⟨Γ, v, hw, he⟩
    exact ⟨(Γ, v), hw, he⟩
/-- For [the outer, fibre and outcome references](hyp:μ₁,μ₂,μW), [the training slice class](hyp:M),
[the law model](hyp:model), [the actual-population statistic](hyp:C), [its source arity](hyp:a),
and [its linked factorization](hyp:h), [the retained general two-input factorization
follows](goal) by lifting the same witness. No model-only invariance implication is used. -/
-- @node: legacy_of_arity
-- keep: Compatibility projection from either given source arity to the retained generic two-input theorem API.
lemma legacy_of_arity
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (C : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P)
    (a : InputArity)
    (h : SliceDependence μ₁ μ₂ μW M model a
      (fun P => (trainingMarginal P : Measure (Z₁ × Z₂))) C) :
    BumpScopeRepair.SliceDependenceExists μ₁ μ₂ μW M model C := by
  obtain ⟨w, hw, he⟩ := h
  exact ⟨gamma μ₂ a w, value μ₂ a w, hw, he⟩
/-- For [the outer, fibre and outcome references](hyp:μ₁,μ₂,μW), [the training slice class](hyp:M),
[the law model](hyp:model), [reference-valued regression and population-valued auxiliary
families](hyp:γClass,αClass), [their fibre maps](hyp:Γγ,Γα), [their scalar slice
versions](hyp:valueγ,valueα), and [the existing raw owner](hyp:hOwner), [the same regression has
a linked training-only reference-L2 factorization](goal). The construction uses the owner’s
regression and first fibre certificates; it asserts no global population-L2 regression
membership. -/
-- @node: training_reference_of_raw_owner
-- keep: Reference-gamma instantiation of the source arity convention from the existing owner, retained to certify that no gamma-population premise is added.
lemma training_reference_of_raw_owner
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P)
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hOwner : PopulationNuisanceVersions.RawOwner μ₁ μ₂ μW M model
      γClass αClass Γγ Γα valueγ valueα) :
    SliceDependence μ₁ μ₂ μW M model .training
      (fun _ => μ₁.prod μ₂) (fun P _Q => γClass P) := by
  refine ⟨(Γγ, valueγ), ?_, ?_⟩
  · intro P Q p q hA
    obtain ⟨hg, _, hf⟩ := hOwner P Q p q hA
    constructor
    · change Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (γClass P)
        (Definitions.selectedGamma valueγ p)
      exact hg
    · filter_upwards [hf] with x hx
      exact hx.1
  · intro x f g g' _ _ _ _
    rfl
end Agreement
end Papers.GeneralFunctional.LinkedSliceSource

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


/-- Given [the source input arity](hyp:arity), [one fixed witness of that arity](hyp:w),
[its agreement with the same actual statistic](hyp:hAgreement),
[target L1 congruence](hyp:hExt), [a convex slice class](hyp:h_sliceClass),
[one compatible owner using exactly these maps](hyp:h_owner),
[anchor model membership](hyp:hMember), [anchor density representations](hyp:hp,hq),
[the bounded raw direction](hyp:d,hd), [a positive partition size](hyp:m,hm),
[the paired partition](hyp:cells,hcells), and [the time parameter](hyp:ct),
[all existing Bump conclusions hold with this same witness, and a training witness
is target independent](goal). The witness is fixed before every partition sign,
path time, modulation and pair-frame quantifier. -/
-- @node: lem:bumped-slice
lemma source_bump_with_linked_arities
    (arity : LinkedSliceSource.InputArity)
    (w : LinkedSliceSource.Witness (Z₁ := Z₁) (W := W) μ₂ arity)
    (hAgreement : LinkedSliceSource.SliceAgreement μ₁ μ₂ μW M model
      (fun R => (trainingMarginal R : Measure (Z₁ × Z₂))) η arity w)
    (hExt : LinkedSliceSource.TargetCongruence μ₂ M
      (LinkedSliceSource.gamma μ₂ arity w))
    (h_sliceClass : Assumptions.SliceClassConvex μ₂ μW M)
    
    
    (h_owner : PopulationNuisanceVersions.CompatibleOwner μ₁ μ₂ μW M model
      γClass η Γγ (LinkedSliceSource.gamma μ₂ arity w) valueγ (LinkedSliceSource.value μ₂ arity w) (fun _ => p) (fun _ => q) P Q)
    
    
    
    
    (hMember : (P, Q) ∈ model)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q q)
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d)
    
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) (ct : ℝ) :
    ((∀ signs : Fin m → Bool,
      let ψ := Definitions.GeneralPairedBump m hm cells hcells signs
      ∀ t z₁, Definitions.ConditionalDensitySlices
        (Definitions.affineDensity p (modulateRaw ψ d).1 t)
        (Definitions.affineDensity q (modulateRaw ψ d).2 t) z₁ =
        Definitions.ConditionalDensitySlices
          (Definitions.affineDensity p d.1 (t * ψ z₁))
          (Definitions.affineDensity q d.2 (t * ψ z₁)) z₁) ∧
    (∀ a : ℝ, 0 < a → LawSegment μ₁ μ₂ μW model P Q d a →
      PopulationBumpedSliceOwner.OriginalPathNuisanceVersions μ₁ μ₂ μW M model P Q p q d a
        γClass η valueγ (LinkedSliceSource.value μ₂ arity w) ∧
      (∀ rmod : ℝ,
        Assumptions.BumpModulationClosure μ₁ μ₂ μW ps qs model P Q d rmod →
        RawCommonVersionsProposal.JointOriginalModulationPresentation
          μ₁ μ₂ μW M model P Q p q d a rmod ∧
        RawCommonVersionsProposal.OriginalModulatedDensityRepresentations
          μ₁ μ₂ μW P Q p q d rmod)) ∧
    (∀ request : LawPairRequest μ₁ μ₂ μW model P Q,
      ∃ F : NaturalCompatiblePairFrame μ₁ μ₂ μW M model P Q p q request.d request.e,
        FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (LinkedSliceSource.value μ₂ arity w)
          F.u F.v m hm cells hcells ct ∧
        FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0
          (fun x f (_g : Z₂ → ℝ) => valueγ x f) F.u F.v m hm cells hcells ct ∧
        (SourcePin113 μ₂ M (LinkedSliceSource.value μ₂ arity w) →
          FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0
            (fun x f (_g : Z₂ → ℝ) => (LinkedSliceSource.value μ₂ arity w) x f (fun _ => 0)) F.u F.v m hm cells hcells ct) ∧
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
    (BumpScopeRepair.FullActualLawFirstDifferentiabilityPopulation μ₁ μ₂ μW model P Q η →
      FirstPopulationBumpTransport μ₁ μ₂ μW model P Q η m hm cells hcells) ∧
    (BumpScopeRepair.FullActualLawFirstDifferentiabilityReference μ₁ μ₂ μW model P Q (fun R _S => γClass R) →
      FirstLawBumpTransport μ₁ μ₂ μW model P Q (fun R _S => γClass R) m hm cells hcells) ∧
    (SourcePin113 μ₂ M (LinkedSliceSource.value μ₂ arity w) →
      (∀ x f g, f ∈ M → Integrable g μ₂ →
        (LinkedSliceSource.value μ₂ arity w) x f (fun _ => 0) =ᵐ[μ₂] (LinkedSliceSource.value μ₂ arity w) x f g) ∧
      (BumpScopeRepair.FullActualLawFirstDifferentiabilityPopulation μ₁ μ₂ μW model P Q η →
        FirstPopulationBumpTransport μ₁ μ₂ μW model P Q η m hm cells hcells)) ∧
    (BumpScopeRepair.StatisticalSecondDifferentiability μ₁ μ₂ μW model P Q η →
      DirectSecondPopulationBumpTransport μ₁ μ₂ μW model P Q η m hm cells hcells) ∧
    (Nonempty (DirectLawL2Transport.ActualLawSecondOrderData μ₁ μ₂ μW model P Q
      (fun R _S => γClass R)) →
      DirectSecondLawBumpTransport μ₁ μ₂ μW model P Q (fun R _S => γClass R) m hm cells hcells) ∧
    (SourcePin113 μ₂ M (LinkedSliceSource.value μ₂ arity w) →
      (∀ x f g, f ∈ M → Integrable g μ₂ →
        (LinkedSliceSource.value μ₂ arity w) x f (fun _ => 0) =ᵐ[μ₂] (LinkedSliceSource.value μ₂ arity w) x f g) ∧
      (BumpScopeRepair.StatisticalSecondDifferentiability μ₁ μ₂ μW model P Q η →
        DirectSecondPopulationBumpTransport μ₁ μ₂ μW model P Q η m hm cells hcells))) ∧
    (arity = .training → PopulationBumpedSliceReadings.SourcePin113 μ₂ M
      (LinkedSliceSource.value μ₂ arity w))  := by
  constructor
  · exact source_bump_full_feasible_statistical_scope
      (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (model := model)
      (ps := ps) (qs := qs) (P := P) (Q := Q)
      (γClass := γClass) (η := η) (Γγ := Γγ)
      (Γη := LinkedSliceSource.gamma μ₂ arity w) (valueγ := valueγ)
      (Γ := LinkedSliceSource.value μ₂ arity w) (p := p) (q := q)
      ⟨LinkedSliceSource.gamma μ₂ arity w, LinkedSliceSource.value μ₂ arity w,
        hAgreement, hExt⟩
      h_sliceClass h_owner hMember hp hq d hd m hm cells hcells ct
  · intro hTraining
    subst arity
    exact LinkedSliceSource.training_target_independent μ₂ M w
end Papers.GeneralFunctional.PopulationBumpedSlicePorts
