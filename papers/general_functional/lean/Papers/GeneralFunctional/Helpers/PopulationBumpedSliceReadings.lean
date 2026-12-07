module
public import Papers.GeneralFunctional.Helpers.PopulationRawOwner
public import Papers.GeneralFunctional.Helpers.DirectAnchorInvariance
public import Papers.GeneralFunctional.Helpers.PopulationAnchorView
public import Papers.GeneralFunctional.AlignmentV2SupportComponents
public import Papers.GeneralFunctional.AEScopeSourceComponents

/-! Target-slice independence on the source admissible fibre domain. -/
@[expose] public section
set_option autoImplicit false
open MeasureTheory
namespace Papers.GeneralFunctional.PopulationBumpedSliceReadings
-- @env: S3
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- For a [target-coordinate reference measure](hyp:μ₂), an [admissible training-slice class](hyp:M), and a [fixed pointwise slice map](hyp:Γ), [target-section independence](goal) means that changing between integrable target sections leaves the map equal almost everywhere on every admissible training slice. -/
-- @node: ass:pin-113
def SourcePin113 (μ₂ : Measure Z₂) (M : Set (Z₂ × W → ℝ))
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) : Prop :=
  AEScopeSourcePredicatesDraft.CanonicalPin67AE μ₂ M Γ

end Papers.GeneralFunctional.PopulationBumpedSliceReadings


/-! Source dependence and invariance with an actual population auxiliary. -/
set_option autoImplicit false
open MeasureTheory
namespace Papers.GeneralFunctional.PopulationBumpedSliceReadings
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- For [coordinate reference measures](hyp:μ₁,μ₂,μW), an [admissible slice class](hyp:M), a [paired-law model](hyp:model), a [population nuisance family](hyp:η), a [square-integrable fibre map](hyp:Γ), and its [pointwise version](hyp:value), [bumped-slice dependence](goal) requires [selected population and almost-everywhere fibre versions on admissible presentations](step:1), [almost-everywhere target-section independence of the pointwise map when the nuisance depends only on the training law](step:2), [selected fibre versions for every admissible training slice and integrable target slice](step:3), [target-section independence of the fibre classes under the same training-law-only condition](step:4), and [equal fibre classes for almost-everywhere equal integrable target slices](step:5). -/
-- @node: SourceBumpedSliceDependencePopulation
def SourceBumpedSliceDependencePopulation
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (η : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P)
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (value : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) : Prop :=
  (∀ P Q p q, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q p q →
    Assumptions.IsSelectedL2Version (trainingMarginal P : Measure (Z₁ × Z₂))
      (η P Q) (Definitions.selectedAlpha value p q) ∧
    ∀ᵐ x ∂μ₁,
      let slices := Definitions.ConditionalDensitySlices p q x
      Assumptions.IsSelectedL2Version μ₂ (Γ x slices.1 slices.2)
        (value x slices.1 slices.2)) ∧
  ((∀ P Q Q', (P,Q) ∈ model → (P,Q') ∈ model → η P Q = η P Q') →
    AEScopeSourcePredicatesDraft.CanonicalPin67AE μ₂ M value) ∧
  (∀ x f g, f ∈ M → Integrable g μ₂ →
    Assumptions.IsSelectedL2Version μ₂ (Γ x f g) (value x f g)) ∧
  ((∀ P Q Q', (P,Q) ∈ model → (P,Q') ∈ model → η P Q = η P Q') →
    ∀ x f g g', f ∈ M → Integrable g μ₂ → Integrable g' μ₂ →
      Γ x f g = Γ x f g') ∧
  (∀ x f g g', f ∈ M → Integrable g μ₂ → Integrable g' μ₂ →
    g =ᵐ[μ₂] g' → Γ x f g = Γ x f g')

/-- If [raw population ownership supplies selected population and fibre versions](hyp:hOwner), [training-law-only dependence implies almost-everywhere target-section independence of the pointwise map](hyp:hPOnly), [every admissible fibre has the selected pointwise version](hyp:hFibre), [training-law-only dependence also implies target-independent fibre classes](hyp:hClassPOnly), and [almost-everywhere equal integrable target sections give equal fibre classes](hyp:hTargetCongr), then [the population nuisance satisfies bumped-slice dependence](goal). -/
-- keep: Legacy dependence constructor retained with its original explicit
-- independence inputs; it is not the active linked-arity source convention.
lemma source_bumped_dependence_of_raw_owner
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (γ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (η : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P)
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (value : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hOwner : PopulationNuisanceVersions.RawOwner
      μ₁ μ₂ μW M model γ η Γγ Γ valueγ value)
    (hPOnly : (∀ P Q Q', (P, Q) ∈ model → (P, Q') ∈ model → η P Q = η P Q') →
      AEScopeSourcePredicatesDraft.CanonicalPin67AE μ₂ M value)
    (hFibre : ∀ x f g, f ∈ M → Integrable g μ₂ →
      Assumptions.IsSelectedL2Version μ₂ (Γ x f g) (value x f g))
    (hClassPOnly : (∀ P Q Q', (P,Q) ∈ model → (P,Q') ∈ model → η P Q = η P Q') →
      ∀ x f g g', f ∈ M → Integrable g μ₂ → Integrable g' μ₂ → Γ x f g = Γ x f g')
    (hTargetCongr : ∀ x f g g', f ∈ M → Integrable g μ₂ → Integrable g' μ₂ →
      g =ᵐ[μ₂] g' → Γ x f g = Γ x f g') :
    SourceBumpedSliceDependencePopulation μ₁ μ₂ μW M model η Γ value := by
  refine ⟨?_, hPOnly, hFibre, hClassPOnly, hTargetCongr⟩
  intro P Q p q hAd
  obtain ⟨_, hη, hFibre⟩ := hOwner P Q p q hAd
  refine ⟨hη, ?_⟩
  filter_upwards [hFibre] with x hx
  exact hx.2

/-- For [coordinate reference measures](hyp:μ₁,μ₂,μW), a [paired-law model](hyp:model), [anchor laws](hyp:P,Q), and a [population nuisance family](hyp:η), [closed-interval invariance](goal) means that every time of absolute value at most the [cap](hyp:ct) along the [paired density direction](hyp:d) has [a training law realizing its signed perturbation](step:1), [a target law realizing its signed perturbation](step:2), [membership of the pair in the model](step:3), and [nuisance equality with the anchor almost everywhere under the perturbed training marginal](step:4). -/
-- @node: ass:bumped-slice-invariance-subcase
def StatisticalInvariantOnClosedIntervalPopulation
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (η : (R : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 R)
    (d : RawDirection (Z₁ × Z₂) W) (ct : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ ct →
    ∃ R : ProbabilityMeasure ((Z₁ × Z₂) × W), ∃ S : ProbabilityMeasure (Z₁ × Z₂),
      (R : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure +
        t • (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) ∧
      (S : Measure _).toSignedMeasure = (Q : Measure _).toSignedMeasure +
        t • ((μ₁.prod μ₂).withDensityᵥ d.2) ∧
      (R,S) ∈ model ∧
      (η R S : Z₁ × Z₂ → ℝ) =ᵐ[(trainingMarginal R : Measure (Z₁ × Z₂))]
        (η P Q : Z₁ × Z₂ → ℝ)

end Papers.GeneralFunctional.PopulationBumpedSliceReadings

/-! The first-order source subcase retains all finite feasible joint directions. -/
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.PopulationBumpedSliceReadings
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- For [coordinate reference measures](hyp:μ₁,μ₂,μW), a [paired-law model](hyp:model), [anchor laws](hyp:P,Q), [training and target direction sizes](hyp:normG,normK), and a [population nuisance family](hyp:η), [actual-law first differentiability](goal) means that one linear operator gives the derivative at zero along every finite feasible joint law direction, after realizing nuisance values in the anchor's square-integrable function space. -/
-- @node: ActualLawFirstDifferentiabilityPopulation
def ActualLawFirstDifferentiabilityPopulation
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (η : (R : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 R) : Prop :=
  ∃ L : LawCoveredPeanoSourceRepair.SignedDirection
      (Z₁ := Z₁) (Z₂ := Z₂) (W := W) →ₗ[ℝ] PopulationL2 P,
    ∀ D ∈ LateActualFirstInvariantQ.FiniteActualLawDirections
        μ₁ μ₂ μW model P Q normG normK,
      HasDerivAt (fun t =>
        let R := signedPathLaw P D.1 t
        let S := signedPathLaw Q D.2 t
        PopulationAnchorView.view (trainingMarginal P : Measure (Z₁ × Z₂))
          (trainingMarginal R : Measure (Z₁ × Z₂)) (η R S)) (L D) 0

/-- Using [training and target direction sizes](hyp:normG,normK), if [the population nuisance has a common linear first derivative on finite feasible law directions](hyp:hFirst), [the raw direction is finite](hyp:hd), and [it admits a positive two-sided model-law segment](hyp:hSegment), then [the nuisance along that segment has a derivative at zero in the anchor's square-integrable function space](goal). -/
-- keep: Raw two-sided law-segment to population derivative adapter retained with its
-- original generic direction domain.
lemma actual_first_derivative_on_raw_segment_population
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (η : (R : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 R)
    (hFirst : ActualLawFirstDifferentiabilityPopulation μ₁ μ₂ μW model P Q normG normK η)
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection
      ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (hSegment : ∃ a : ℝ, 0 < a ∧ RawCommonVersionsProposal.LawSegment
      μ₁ μ₂ μW model P Q d a) :
    ∃ v : PopulationL2 P,
      HasDerivAt (fun t =>
        let R := signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t
        let S := signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t
        PopulationAnchorView.view (trainingMarginal P : Measure (Z₁ × Z₂))
          (trainingMarginal R : Measure (Z₁ × Z₂)) (η R S)) v 0 := by
  obtain ⟨L, hL⟩ := hFirst
  exact ⟨L (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW d),
    hL (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW d)
      ⟨d, hd, rfl, hSegment⟩⟩

end Papers.GeneralFunctional.PopulationBumpedSliceReadings

namespace Papers.GeneralFunctional.PopulationBumpedSliceReadings
open Filter RawCommonVersionsProposal LawCoveredPeanoSourceRepair DirectLawL2Transport
open SourcePeanoRepair SupportScopeFollowup
open scoped Topology
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

section SecondOrder
variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)

/-- For an [anchor training law](hyp:P), a [population nuisance family](hyp:η), a [training law](hyp:R), and a [target law](hyp:S), the [anchored nuisance](goal) is that pair's nuisance represented in the anchor training marginal's square-integrable function space. -/
noncomputable def anchorNuisance
    (η : (R : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 R)
    (R : ProbabilityMeasure ((Z₁ × Z₂) × W)) (S : ProbabilityMeasure (Z₁ × Z₂)) :
    PopulationL2 P :=
  PopulationAnchorView.view (trainingMarginal P : Measure (Z₁ × Z₂))
    (trainingMarginal R : Measure (Z₁ × Z₂)) (η R S)

/-- For [anchor training and target laws](hyp:P,Q), a [population nuisance family](hyp:η), [two joint signed law directions](hyp:D,E), and a [candidate limit in the anchor space](hyp:v), the [mixed second-difference limit property](goal) says that the nuisance at the combined perturbation, minus its values at the separate perturbations, plus its anchor value, divided by squared time, converges to that candidate through nonzero times in the anchor's square-integrable function space. -/
def PopulationSecondDifferenceLimit
    (η : (R : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 R)
    (D E : SignedDirection (Z₁ := Z₁) (Z₂ := Z₂) (W := W))
    (v : PopulationL2 P) : Prop :=
  Tendsto (fun t : ℝ => (t ^ 2)⁻¹ •
    (anchorNuisance P η (signedPathLaw P (D.1 + E.1) t) (signedPathLaw Q (D.2 + E.2) t)
      - anchorNuisance P η (signedPathLaw P D.1 t) (signedPathLaw Q D.2 t)
      - anchorNuisance P η (signedPathLaw P E.1 t) (signedPathLaw Q E.2 t)
      + anchorNuisance P η P Q)) (𝓝[≠] (0 : ℝ)) (𝓝 v)

/-- For [coordinate reference measures](hyp:μ₁,μ₂,μW), an [anchor training law](hyp:P), a [real vector space of coordinates](hyp:E), a [pointwise slice map](hyp:Γ0), [first](hyp:first) and [second](hyp:second) statistical coefficients, [anchor density representatives](hyp:p0,q0), and a [map from coordinates to paired density directions](hyp:L), [compatible scalar and statistical data](goal) means that there exist pointwise coefficients giving [scalar second-order expansions on all coordinates](step:1), whose [first coefficients agree almost everywhere with the statistical first coefficients](step:2) and whose [second coefficients agree almost everywhere with the statistical second coefficients](step:3). -/
def SelectedCoordinateScalarStatisticalDataPopulation
    (E : Type*) [AddCommGroup E] [Module ℝ E]
    (Γ0 : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (first : SignedDirection (Z₁ := Z₁) (Z₂ := Z₂) (W := W) → PopulationL2 P)
    (second : SignedDirection (Z₁ := Z₁) (Z₂ := Z₂) (W := W) →
      SignedDirection (Z₁ := Z₁) (Z₂ := Z₂) (W := W) → PopulationL2 P)
    (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)
    (L : E → RawDirection (Z₁ × Z₂) W) : Prop :=
  ∃ A : (Z₁ × Z₂) → E → ℝ,
    ∃ B : (Z₁ × Z₂) → E → E → ℝ,
      (∀ z : Z₁ × Z₂, ScalarPeanoCoefficients Set.univ (fun _ _ => True)
        (fun c t => rawEta Γ0 (Definitions.affineDensity p0 (L c).1 t)
          (Definitions.affineDensity q0 (L c).2 t) z)
        (rawEta Γ0 p0 q0 z) (A z) (B z)) ∧
      (∀ c : E, (fun z => A z c) =ᵐ[(trainingMarginal P : Measure (Z₁ × Z₂))]
        (first (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW (L c)) : Z₁ × Z₂ → ℝ)) ∧
      (∀ c d : E, (fun z => B z c d) =ᵐ[(trainingMarginal P : Measure (Z₁ × Z₂))]
        (second (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW (L c))
          (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW (L d)) : Z₁ × Z₂ → ℝ))

/-- For [coordinate reference measures](hyp:μ₁,μ₂,μW), an [admissible slice class](hyp:M), a [paired-law model](hyp:model), [anchor laws](hyp:P,Q), [anchor densities](hyp:p,q), a [pointwise slice map](hyp:Γ0), and [first and second statistical coefficients](hyp:first,second), [full-path scalar compatibility](goal) requires every bounded feasible positive-length path, with any requested positive modulation radius, to have common representatives satisfying [agreement with the training anchor density](step:1), [agreement with the target anchor density](step:2), [agreement with the training direction](step:3), [agreement with the target direction](step:4), [admissibility throughout the original interval](step:5), [compatibility throughout the requested modulation family](step:6), and [scalar expansions linked to the statistical coefficients on the resulting one-dimensional coordinate family](step:7). -/
def FullSinglePathScalarStatisticalDataPopulation
    (Γ0 : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (first : SignedDirection (Z₁ := Z₁) (Z₂ := Z₂) (W := W) → PopulationL2 P)
    (second : SignedDirection (Z₁ := Z₁) (Z₂ := Z₂) (W := W) →
      SignedDirection (Z₁ := Z₁) (Z₂ := Z₂) (W := W) → PopulationL2 P) : Prop :=
  ∀ (d : RawDirection (Z₁ × Z₂) W) (a : ℝ) (rmod : Option ℝ),
    BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d → 0 < a →
    LawSegment μ₁ μ₂ μW model P Q d a →
    (∀ r : ℝ, rmod = some r → 0 < r ∧ ModulationAtRadius μ₁ μ₂ μW model P Q d r) →
    ∃ p0 : (Z₁ × Z₂) × W → ℝ, ∃ q0 : Z₁ × Z₂ → ℝ,
    ∃ u : RawDirection (Z₁ × Z₂) W,
      p0 =ᵐ[((μ₁.prod μ₂).prod μW)] p ∧ q0 =ᵐ[μ₁.prod μ₂] q ∧
      u.1 =ᵐ[((μ₁.prod μ₂).prod μW)] d.1 ∧ u.2 =ᵐ[μ₁.prod μ₂] d.2 ∧
      (∀ t : ℝ, |t| ≤ a → Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
        (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
        (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)
        (Definitions.affineDensity p0 u.1 t) (Definitions.affineDensity q0 u.2 t)) ∧
      (∀ r : ℝ, rmod = some r →
        BumpPresentationComponents.Full.IsCompatibleBumpPresentation
          μ₁ μ₂ μW M model P Q p q d r p0 q0 u) ∧
      SelectedCoordinateScalarStatisticalDataPopulation μ₁ μ₂ μW P ℝ Γ0 first second p0 q0
        (fun c => c • u)


/-- For [coordinate reference measures](hyp:μ₁,μ₂,μW), an [admissible slice class](hyp:M), a [paired-law model](hyp:model), [anchor laws](hyp:P,Q), [anchor densities](hyp:p,q), a [population nuisance family](hyp:η), and a [pointwise slice map](hyp:Γ0), [actual second differentiability with compatible scalar expansions](goal) means there exist first and second coefficients with [common linear and bilinear derivative operators on feasible directions and pairs](step:1), [symmetry of the second coefficient](step:2), [actual first derivatives in the anchor space](step:3), [mixed second-difference limits on every feasible pair](step:4), [compatible scalar expansions on complete original and modulated single-path families](step:5), and [a family of local pair frames with compatible two-coordinate scalar expansions](step:6). -/
-- @node: SourceBumpedSliceSecondDerivativeActualPopulation
def SourceBumpedSliceSecondDerivativeActualPopulation
    (η : (R : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 R)
    (Γ0 : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) : Prop := -- @realizes \eta(L2 and compatible scalar family)
  ∃ first : -- @realizes \eta_{(P,Q)}'(anchor coefficient)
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
            (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW request.e))) ∧
      FullSinglePathScalarStatisticalDataPopulation μ₁ μ₂ μW M model P Q p q
        Γ0 first second ∧
      ∃ frames : FrameFamily μ₁ μ₂ μW M model P Q p q,
        ∀ request : LawPairRequest μ₁ μ₂ μW model P Q,
          let F := frames request
          SelectedCoordinateScalarStatisticalDataPopulation μ₁ μ₂ μW P (ℝ × ℝ)
            Γ0 first second F.p0 F.q0 (fun c => c.1 • F.u + c.2 • F.v)

end SecondOrder
end Papers.GeneralFunctional.PopulationBumpedSliceReadings


namespace Papers.GeneralFunctional.PopulationBumpedSliceReadings
open MeasureTheory
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
/-- For [coordinate reference measures](hyp:μ₁,μ₂,μW), a [paired-law model](hyp:model), [anchor laws](hyp:P,Q), a [physical nuisance family](hyp:ηRaw), a [paired density direction](hyp:d), and an [interval cap](hyp:ct), [physical closed-interval invariance](goal) requires [the anchor nuisance and every nuisance value throughout the interval to be square integrable under the anchor marginal with the same square-integrable class](step:1) and [the entire interval to be realized by model law pairs](step:2). -/
-- keep: Complete closed-interval physical invariance predicate retained for
-- compatibility with earlier theorem signatures.
def StatisticalInvariantOnClosedIntervalPhysical
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (ηRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (ct : ℝ) : Prop :=
  DirectAnchorInvariance.CurveInvariant (trainingMarginal P : Measure (Z₁ × Z₂))
    (ηRaw P Q) (fun t => ηRaw
      (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
      (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)) ct ∧
  RawCommonVersionsProposal.LawSegment μ₁ μ₂ μW model P Q d ct
end Papers.GeneralFunctional.PopulationBumpedSliceReadings

