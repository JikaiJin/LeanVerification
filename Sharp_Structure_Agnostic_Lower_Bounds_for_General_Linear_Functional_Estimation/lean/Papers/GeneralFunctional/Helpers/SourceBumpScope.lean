module
public import Papers.GeneralFunctional.Helpers.PopulationBumpedSlicePorts
/-! Source-facing Bump scopes with existential maps and actual statistical derivatives. -/
@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.BumpScopeRepair
open RawCommonVersionsProposal SupportScopeFollowup LawCoveredPeanoSourceRepair
open DirectLawL2Transport PopulationBumpedSliceReadings
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- For [the outer, fibre and outcome reference measures](hyp:μ₁,μ₂,μW), [the training slice
class](hyp:M), [the joint law model](hyp:model), and [the actual-population L2
statistic](hyp:η), [slice dependence](goal) means that a fibre L2 map and a scalar version exist
which reconstruct the statistic and its fibres on every admissible presentation. The fibre map
identifies almost-everywhere equal integrable target sections. No independence of an arbitrary
prescribed map is inferred from independence observed only on model laws. -/
-- @node: SliceDependenceExists
def SliceDependenceExists
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (η : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P) : Prop :=
  ∃ Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂,
    ∃ value : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ,
      (∀ P Q p q, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q p q →
        Assumptions.IsSelectedL2Version (trainingMarginal P : Measure (Z₁ × Z₂))
          (η P Q) (Definitions.selectedAlpha value p q) ∧
        ∀ᵐ x ∂μ₁,
          let slices := Definitions.ConditionalDensitySlices p q x
          Assumptions.IsSelectedL2Version μ₂ (Γ x slices.1 slices.2)
            (value x slices.1 slices.2)) ∧
      (∀ x f g g', f ∈ M → Integrable g μ₂ → Integrable g' μ₂ →
        g =ᵐ[μ₂] g' → Γ x f g = Γ x f g')

/-- For [a scalar slice map depending only on the training section](hyp:valueP), [its two-input
lift](goal) evaluates that same map and ignores the target section for every input. -/
-- @node: trainingValueLift
def trainingValueLift
    (valueP : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ) :
    Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ :=
  fun x f _g => valueP x f

omit [MeasurableSpace Z₁] [MeasurableSpace W] in
/-- For [the fibre reference measure](hyp:μ₂), [the admissible training slice class](hyp:M), and [a
map with only a training-section input](hyp:valueP), [the lifted map satisfies the source
target-independence condition](goal). Its values are literally equal for all target sections,
hence also agree almost everywhere on the source admissible domain. -/
-- @node: training_lift_target_independent
lemma training_lift_target_independent (μ₂ : Measure Z₂)
    (M : Set (Z₂ × W → ℝ))
    (valueP : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ) :
    SourcePin113 μ₂ M (trainingValueLift valueP) := by
  intro x f g g' _hfg _hfg'
  exact Filter.Eventually.of_forall (fun _ => rfl)

/-- For [the outer, fibre and outcome reference measures](hyp:μ₁,μ₂,μW), [the law model](hyp:model),
[the anchor training and target laws](hyp:P,Q), and [the population-L2 statistic](hyp:η), [full
feasible first differentiability](goal) requires one linear derivative operator for every
feasible joint law direction. Each curve is viewed in the fixed anchor training-marginal L2
space; there is no additional finite-direction-norm filter. -/
-- @node: ass:bumped-slice-first-derivative
def FullActualLawFirstDifferentiabilityPopulation
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    
    
    (η : (R : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 R) : Prop :=
  ∃ L : LawCoveredPeanoSourceRepair.SignedDirection
      (Z₁ := Z₁) (Z₂ := Z₂) (W := W) →ₗ[ℝ] PopulationL2 P,
    ∀ D ∈ LawCoveredPeanoSourceRepair.FeasibleLawDirections μ₁ μ₂ μW model P Q,
      HasDerivAt (fun t =>
        let R := signedPathLaw P D.1 t
        let S := signedPathLaw Q D.2 t
        PopulationAnchorView.view (trainingMarginal P : Measure (Z₁ × Z₂))
          (trainingMarginal R : Measure (Z₁ × Z₂)) (η R S)) (L D) 0

/-- For [the outer, fibre and outcome reference measures](hyp:μ₁,μ₂,μW), [the law model](hyp:model),
[the anchor training and target laws](hyp:P,Q), and [the reference-L2 statistic](hyp:η), [full
feasible first differentiability](goal) requires one linear derivative operator for every
feasible joint direction in the fixed product-reference L2 space. -/
-- @node: FullActualLawFirstDifferentiabilityReference
def FullActualLawFirstDifferentiabilityReference
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (η : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂)) : Prop :=
  ∃ L : SignedDirection (Z₁ := Z₁) (Z₂ := Z₂) (W := W) →ₗ[ℝ] Lp ℝ 2 (μ₁.prod μ₂),
    ∀ D ∈ FeasibleLawDirections μ₁ μ₂ μW model P Q,
      HasDerivAt (fun t => η (signedPathLaw P D.1 t) (signedPathLaw Q D.2 t)) (L D) 0

/-- For [the outer, fibre and outcome reference measures](hyp:μ₁,μ₂,μW), [the law model](hyp:model),
[the anchor training and target laws](hyp:P,Q), and [the actual-population L2 statistic](hyp:η),
[statistical second differentiability](goal) requires first derivatives on all feasible
directions and mixed second-difference limits for all admissible pair requests in the fixed
anchor L2 space. Their coefficients agree with common linear and bilinear operators on the
feasible domains and are symmetric on feasible pairs; pointwise scalar Peano expansions are not
part of this condition. -/
-- @node: ass:bumped-slice-second-derivative
def StatisticalSecondDifferentiability
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (η : (R : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 R) : Prop :=
  ∃ first : 
      SignedDirection (Z₁ := Z₁) (Z₂ := Z₂) (W := W) → PopulationL2 P,
    ∃ second : SignedDirection (Z₁ := Z₁) (Z₂ := Z₂) (W := W) →
      SignedDirection (Z₁ := Z₁) (Z₂ := Z₂) (W := W) → PopulationL2 P,
      CommonDerivativeOperatorsOn
        (FeasibleLawDirections μ₁ μ₂ μW model P Q)
        (FeasibleLawPairs μ₁ μ₂ μW model P Q) first second ∧
      (∀ D ∈ FeasibleLawDirections μ₁ μ₂ μW model P Q,
        ∀ E ∈ FeasibleLawDirections μ₁ μ₂ μW model P Q,
          FeasibleLawPairs μ₁ μ₂ μW model P Q D E → second D E = second E D) ∧
      (∀ D ∈ FeasibleLawDirections μ₁ μ₂ μW model P Q,
        HasDerivAt (fun t => anchorNuisance P η
          (signedPathLaw P D.1 t) (signedPathLaw Q D.2 t)) (first D) 0) ∧
      (∀ request : LawPairRequest μ₁ μ₂ μW model P Q,
        PopulationSecondDifferenceLimit P Q η
          (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW request.d)
            (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW request.e)
          (second (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW request.d)
            (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW request.e)))
end Papers.GeneralFunctional.BumpScopeRepair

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


/-- Assume [an existential slice representation](hyp:_hFactor), [a convex training slice
class](hyp:h_sliceClass), [one compatible owner of the population and fibre
versions](hyp:h_owner), [anchor membership in the law model](hyp:hMember), [representations of
both anchor densities](hyp:hp,hq), [a raw joint direction and its boundedness](hyp:d,hd), [a
positive number of paired cells](hyp:m,hm), [the paired partition and its
certificate](hyp:cells,hcells), and [the perturbation time parameter](hyp:ct). Then [the full
paired-bump conclusions hold](goal): slices obey the exact time-rescaling identity; original and
modulated law paths have compatible presentations; feasible pair frames retain their guards and
invariances; and existing statistical first and mixed second limits transport with the
corresponding bump factors. The reference-regression and target-independent specializations
remain available under their displayed conditions. -/
-- @node: source_bump_full_feasible_statistical_scope
lemma source_bump_full_feasible_statistical_scope
    (_hFactor : BumpScopeRepair.SliceDependenceExists μ₁ μ₂ μW M model η)
    
    
    (h_sliceClass : Assumptions.SliceClassConvex μ₂ μW M)
    
    
    (h_owner : PopulationNuisanceVersions.CompatibleOwner μ₁ μ₂ μW M model
      γClass η Γγ Γη valueγ Γ (fun _ => p) (fun _ => q) P Q)
    
    
    
    
    (hMember : (P, Q) ∈ model)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q q)
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d)
    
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
    (BumpScopeRepair.FullActualLawFirstDifferentiabilityPopulation μ₁ μ₂ μW model P Q η →
      FirstPopulationBumpTransport μ₁ μ₂ μW model P Q η m hm cells hcells) ∧
    (BumpScopeRepair.FullActualLawFirstDifferentiabilityReference μ₁ μ₂ μW model P Q (fun R _S => γClass R) →
      FirstLawBumpTransport μ₁ μ₂ μW model P Q (fun R _S => γClass R) m hm cells hcells) ∧
    (SourcePin113 μ₂ M Γ →
      (∀ x f g, f ∈ M → Integrable g μ₂ →
        Γ x f (fun _ => 0) =ᵐ[μ₂] Γ x f g) ∧
      (BumpScopeRepair.FullActualLawFirstDifferentiabilityPopulation μ₁ μ₂ μW model P Q η →
        FirstPopulationBumpTransport μ₁ μ₂ μW model P Q η m hm cells hcells)) ∧
    (BumpScopeRepair.StatisticalSecondDifferentiability μ₁ μ₂ μW model P Q η →
      DirectSecondPopulationBumpTransport μ₁ μ₂ μW model P Q η m hm cells hcells) ∧
    (Nonempty (DirectLawL2Transport.ActualLawSecondOrderData μ₁ μ₂ μW model P Q
      (fun R _S => γClass R)) →
      DirectSecondLawBumpTransport μ₁ μ₂ μW model P Q (fun R _S => γClass R) m hm cells hcells) ∧
    (SourcePin113 μ₂ M Γ →
      (∀ x f g, f ∈ M → Integrable g μ₂ →
        Γ x f (fun _ => 0) =ᵐ[μ₂] Γ x f g) ∧
      (BumpScopeRepair.StatisticalSecondDifferentiability μ₁ μ₂ μW model P Q η →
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
