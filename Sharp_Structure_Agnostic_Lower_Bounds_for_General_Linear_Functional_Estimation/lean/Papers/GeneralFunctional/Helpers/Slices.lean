module

public import Papers.GeneralFunctional.Helpers.Directions
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Convex.Basic

/-!+# Slice locality and paired modulations

The slice maps use raw density sections and explicit selected value maps.
Their measurable L2 versions agree with the class outputs almost everywhere;
identical raw arguments give identical selected values. Paired cells are indexed
by a pair number and a Boolean side, corresponding to the paper's cells
2i-1 and 2i. No normalization of a density section is performed.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Papers.GeneralFunctional

-- @env: S3
variable {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

namespace Assumptions

-- @node: ass:slice-class-convex
/-- For [the dose and outcome reference measures](hyp:μ₂,μW) and [a raw slice class](hyp:M), [the convex slice condition](goal) requires convexity over the reals and integrability of every member under the product reference. The members are literal raw functions. -/
def SliceClassConvex (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ)) : Prop :=
  Convex ℝ M ∧ ∀ h ∈ M, Integrable h (μ₂.prod μW)

/-- For [a reference measure](hyp:μ), [an L2 class](hyp:classValue), and [a real-valued function](hyp:value), [the selected-version condition](goal) requires almost-everywhere strong measurability and a finite L2 witness whose class equals the designated class. It identifies an equivalence class; it imposes no pointwise equality with a particular Lp coercion. -/
def IsSelectedL2Version {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (classValue : Lp ℝ 2 μ) (value : X → ℝ) : Prop :=
  AEStronglyMeasurable value μ ∧ ∃ h : MemLp value 2 μ, h.toLp value = classValue

/-- For [the product reference measures](hyp:μ₁,μ₂,μW), [raw training-slice class](hyp:M), and [law-pair model](hyp:model), [admissibility of the candidate laws and raw densities](hyp:P,Q,p,q) means [the pair belongs to the model and both densities represent their respective laws, with admissible integrable raw slices almost everywhere in the first coordinate](goal). The training section lies in M and is integrable under the dose-outcome reference; the target section is integrable under the dose reference. These sections are not normalized conditional kernels. -/
def AdmissiblePresentation (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ) : Prop :=
  (P, Q) ∈ model ∧ RepresentsDensity ((μ₁.prod μ₂).prod μW) P p ∧
    RepresentsDensity (μ₁.prod μ₂) Q q ∧
    ∀ᵐ z₁ ∂μ₁,
      let slices := Definitions.ConditionalDensitySlices p q z₁
      slices.1 ∈ M ∧ Integrable slices.1 (μ₂.prod μW) ∧ Integrable slices.2 μ₂

/-- Fix [the reference measures](hyp:μ₁,μ₂,μW), [raw slice class and law-pair model](hyp:M,model), and [global nuisance L2 classes](hyp:γClass,αClass). Choose [fixed slice L2 maps](hyp:Γγ,Γα) and [selected slice value maps](hyp:valueγ,valueα). [conditional-slice dependence](goal) requires that every admissible raw density presentation has the declared L2 slice values almost everywhere in the first coordinate. The selected value maps represent those slice classes, and the fibre restrictions of the global nuisance classes represent the same classes. All agreements are in L2, with almost-everywhere strong measurability of the selected slice values.

@realizes \Gamma_\gamma(fixed training-section L2 map)
@realizes \Gamma_\alpha(fixed joint-section L2 map) -/
def ConditionalSliceDependence (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) : Prop :=
  ∀ P Q p q, AdmissiblePresentation μ₁ μ₂ μW M model P Q p q →
    ∀ᵐ z₁ ∂μ₁,
      let slices := Definitions.ConditionalDensitySlices p q z₁
      IsSelectedL2Version μ₂ (Γγ z₁ slices.1) (valueγ z₁ slices.1) ∧
      IsSelectedL2Version μ₂ (Γα z₁ slices.1 slices.2) (valueα z₁ slices.1 slices.2) ∧
      (∃ h : MemLp (fun z₂ => (γClass P : Z₁ × Z₂ → ℝ) (z₁, z₂)) 2 μ₂,
        h.toLp _ = Γγ z₁ slices.1) ∧
      (∃ h : MemLp (fun z₂ => (αClass P Q : Z₁ × Z₂ → ℝ) (z₁, z₂)) 2 μ₂,
        h.toLp _ = Γα z₁ slices.1 slices.2)

/-- Fix [the reference measures](hyp:μ₁,μ₂,μW), [raw slice class and law-pair model](hyp:M,model), and [global nuisance L2 classes](hyp:γClass,αClass). Choose [fixed slice L2 maps](hyp:Γγ,Γα) and [selected slice value maps](hyp:valueγ,valueα). [the slice-factorization reading](goal) is exactly ConditionalSliceDependence. The same maps are used for every admissible presentation, and the fibre assertions hold almost everywhere under the first-coordinate reference. -/
def NewPin64 (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) : Prop :=
  ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα

/-- For [the reference measures](hyp:μ₁,μ₂,μW), [raw slice class and law-pair model](hyp:M,model), [global statistical L2 classes](hyp:γClass,αClass), [slice L2 maps](hyp:Γγ,Γα), [raw value maps](hyp:valueγ,valueα), and [statistical density selectors](hyp:pStat,qStat), [the owner condition](goal) has two parts. Every admissible raw presentation supplies selected versions of the global and fibre L2 classes. At admissible statistical density choices, the resulting nuisance functions are measurable. Pointwise raw derivatives and identities between derivative representatives are separate conditions. -/
structure BkOwner1 (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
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
    (qStat : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ) : Prop where
  raw : ∀ P Q p q, AdmissiblePresentation μ₁ μ₂ μW M model P Q p q →
    IsSelectedL2Version (μ₁.prod μ₂) (γClass P) (Definitions.selectedGamma valueγ p) ∧
    IsSelectedL2Version (μ₁.prod μ₂) (αClass P Q) (Definitions.selectedAlpha valueα p q) ∧
    ∀ᵐ z₁ ∂μ₁,
      let slices := Definitions.ConditionalDensitySlices p q z₁
      IsSelectedL2Version μ₂ (Γγ z₁ slices.1) (valueγ z₁ slices.1) ∧
      IsSelectedL2Version μ₂ (Γα z₁ slices.1 slices.2) (valueα z₁ slices.1 slices.2)

  selected_measurable : ∀ P Q,
    AdmissiblePresentation μ₁ μ₂ μW M model P Q (pStat P) (qStat Q) →
    Measurable (Definitions.selectedGamma valueγ (pStat P)) ∧
    Measurable (Definitions.selectedAlpha valueα (pStat P) (qStat Q))

/-- For [the reference measures, slice class and model](hyp:μ₁,μ₂,μW,M,model),
[the law-indexed nuisance classes and fixed slice maps](hyp:γClass,αClass,Γγ,Γα),
[their raw value maps](hyp:valueγ,valueα), and [the operational density selectors](hyp:pStat,qStat),
[the source owner condition is the existing selected-version condition](goal).
Raw versions need only the existing almost-everywhere strong measurability and L2
certificates; exact measurability is required at the admitted operational selectors.
Common presentations on the stated full original and modulation intervals are
constructed from this condition and slice convexity by the existing support proofs. -/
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
  BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα pStat qStat

/-- [An owner structure can be applied as a function to an admissible raw presentation; this exposes its raw component, giving selected global nuisance L2 versions and almost-everywhere selected fibre L2 versions, without altering the functions](goal). -/
instance (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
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
    (qStat : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ) : CoeFun (BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα pStat qStat)
    (fun _ => ∀ P Q p q, AdmissiblePresentation μ₁ μ₂ μW M model P Q p q →
      IsSelectedL2Version (μ₁.prod μ₂) (γClass P) (Definitions.selectedGamma valueγ p) ∧
      IsSelectedL2Version (μ₁.prod μ₂) (αClass P Q) (Definitions.selectedAlpha valueα p q) ∧
      ∀ᵐ z₁ ∂μ₁,
        let slices := Definitions.ConditionalDensitySlices p q z₁
        IsSelectedL2Version μ₂ (Γγ z₁ slices.1) (valueγ z₁ slices.1) ∧
        IsSelectedL2Version μ₂ (Γα z₁ slices.1 slices.2) (valueα z₁ slices.1 slices.2)) :=
  ⟨BkOwner1.raw⟩

/-- For [the reference measures](hyp:μ₁,μ₂,μW), [raw slice class and law-pair model](hyp:M,model), [statistical nuisance L2 classes](hyp:γClass,αClass), [slice L2 maps](hyp:Γγ,Γα), [raw value maps](hyp:valueγ,valueα), and [statistical density selectors](hyp:pStat,qStat), [the parametric owner condition](goal) is exactly BkOwner1. It retains both admissible-presentation L2 compatibility and measurability at admissible statistical choices. -/
def BkOwner2 (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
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
  BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα pStat qStat

/-- For [the reference measures](hyp:μ₁,μ₂,μW), [raw slice class and model](hyp:M,model), [the moment map](hyp:m₁), [the statistical regression](hyp:γ), and [the slice integrand](hyp:Φ), [the target-slice representation](goal) requires an integrable slice integrand for every admissible raw density presentation. The actual target equals its integral under the first-coordinate reference, using the same raw training and target sections.

@realizes \Phi(the real integrand of the actual target) -/
def TargetSliceIntegral (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ)
    (γ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ) : Prop :=
  ∀ P Q p q, AdmissiblePresentation μ₁ μ₂ μW M model P Q p q →
    Integrable (fun z₁ => Φ z₁ (Definitions.ConditionalDensitySlices p q z₁).1
      (Definitions.ConditionalDensitySlices p q z₁).2) μ₁ ∧
    Definitions.CsTargetFunctional m₁ γ P Q =
      ∫ z₁, Φ z₁ (Definitions.ConditionalDensitySlices p q z₁).1
        (Definitions.ConditionalDensitySlices p q z₁).2 ∂μ₁

-- @node: ass:bump-function-bounded
/-- For [a first-coordinate modulation](hyp:ψ) and [a bound](hyp:Cψ), [bounded modulation](goal) requires measurability, a strictly positive bound, and a pointwise absolute value no larger than that bound. The zero function is permitted with a positive bound. -/
def BumpFunctionBounded (ψ : Z₁ → ℝ) (Cψ : ℝ) : Prop :=
  Measurable ψ ∧ 0 < Cψ ∧ ∀ z, |ψ z| ≤ Cψ

/-- For [a first-coordinate modulation](hyp:ψ), [the bounded measurable modulation class](goal) requires measurability and an upper bound on the range of its absolute value. This includes the zero function and has no finite-range requirement. -/
def BumpInvariantFunction (ψ : Z₁ → ℝ) : Prop :=
  Measurable ψ ∧ BddAbove (Set.range (fun z => |ψ z|))

-- keep: Currently unused saved-checkpoint/API compatibility endpoint Pin21 in Slices; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the pair count](hyp:m) and [the total cell count](hyp:M), [the paired-partition integer convention](goal) requires a positive pair count and exactly twice that many cells. -/
def Pin21 (m M : ℕ) : Prop := 0 < m ∧ M = 2 * m

end Assumptions

namespace Definitions

/-- For [a family of cells indexed by a pair number and Boolean side](hyp:B), [the paired-partition property](goal) requires measurable cells, disjointness of distinct cells and union equal to the entire carrier. Integral balance is a separate condition. -/
def IsPairedPartition {X : Type*} [MeasurableSpace X] {m : ℕ}
    (B : Fin m × Bool → Set X) : Prop :=
  (∀ i, MeasurableSet (B i)) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧ (⋃ i, B i) = Set.univ

open Classical in
-- @node: def:general-paired-bump
/-- For [a positive pair count](hyp:m,_hm), [a paired cell family and its partition certificate](hyp:B,_hB), [one Boolean sign per pair](hyp:signs), and [a point](hyp:z), [the paired modulation value](goal) is the finite sum of each sign times the difference of the two cell indicators. True indexes the first cell of a pair and false the second, with opposite indicator contributions.

@realizes \Delta(the actual paired indicator sum)
@realizes \lambda(the finite vector of Boolean signs) -/
noncomputable def GeneralPairedBump (m : ℕ) (_hm : 0 < m)
    (B : Fin m × Bool → Set Z₁) (_hB : IsPairedPartition B)
    (signs : Fin m → Bool) (z : Z₁) : ℝ :=
  ∑ i : Fin m, (if signs i then (1 : ℝ) else -1) *
    ((B (i, true)).indicator (fun _ => (1 : ℝ)) z -
      (B (i, false)).indicator (fun _ => (1 : ℝ)) z)

open Classical in
-- @node: def:ate-paired-bump
/-- For [a positive cell-count exponent](hyp:r,_hr), [the paired partition with two to the power r minus one pairs](hyp:B,_hB), [one Boolean sign per pair](hyp:signs), and [a point](hyp:x), [the ATE paired modulation](goal) is the signed indicator difference on each pair. The total number of cells is two to the power r. -/
noncomputable def AtePairedBump {X : Type*} [MeasurableSpace X] (r : ℕ) (_hr : 0 < r)
    (B : Fin (2 ^ (r - 1)) × Bool → Set X)
    (_hB : IsPairedPartition B)
    (signs : Fin (2 ^ (r - 1)) → Bool) (x : X) : ℝ :=
  ∑ i : Fin (2 ^ (r - 1)), (if signs i then (1 : ℝ) else -1) *
    ((B (i, true)).indicator (fun _ => (1 : ℝ)) x -
      (B (i, false)).indicator (fun _ => (1 : ℝ)) x)

-- @node: def:bumped-directions
/-- For [the reference measures](hyp:μ₁,μ₂,μW), [a positive pair count](hyp:m,hm), [a paired partition](hyp:B,hB), and [Boolean signs](hyp:signs), use [training and target signed directions](hyp:G,K) with [integrable density functions](hyp:g,k,_hg,_hk), [the displayed density realizations](hyp:_hG,_hK), and [zero original masses](hyp:_hGzero,_hKzero). Then [the bumped direction construction](goal) returns the two signed measures with densities given by the paired modulation times g and k. Zero masses of the modulated measures require separate balance conditions.

@realizes G_\lambda(the actual modulated signed training measure)
@realizes K_\lambda(the actual modulated signed target measure) -/
noncomputable def BumpedDirections
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (m : ℕ) (hm : 0 < m) (B : Fin m × Bool → Set Z₁) (hB : IsPairedPartition B)
    (signs : Fin m → Bool)
    (G : SignedMeasure ((Z₁ × Z₂) × W)) (K : SignedMeasure (Z₁ × Z₂))
    (g : (Z₁ × Z₂) × W → ℝ) (k : Z₁ × Z₂ → ℝ)
    (_hg : Integrable g ((μ₁.prod μ₂).prod μW))
    (_hk : Integrable k (μ₁.prod μ₂))
    (_hG : ((μ₁.prod μ₂).prod μW).withDensityᵥ g = G)
    (_hK : (μ₁.prod μ₂).withDensityᵥ k = K)
    (_hGzero : G Set.univ = 0) (_hKzero : K Set.univ = 0) :=
  (((μ₁.prod μ₂).prod μW).withDensityᵥ
      (fun o => GeneralPairedBump m hm B hB signs o.1.1 * g o),
    (μ₁.prod μ₂).withDensityᵥ
      (fun z => GeneralPairedBump m hm B hB signs z.1 * k z))

end Definitions

end Papers.GeneralFunctional
