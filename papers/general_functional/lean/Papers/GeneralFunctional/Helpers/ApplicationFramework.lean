module

public import Papers.GeneralFunctional.Helpers.ExampleReadings
public import Papers.GeneralFunctional.Helpers.PLMModel
public import Papers.GeneralFunctional.Helpers.Alternatives

/-!
# Transparent outputs for concrete application verification
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional


variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

open Classical in
/-- For a [reference measure](hyp:μ) and a [real function](hyp:f), [the selected L2 class](goal) is the class of f when f is square-integrable under μ, and is zero otherwise. Square-integrability is checked by this definition; it is not inferred for an arbitrary input. -/
noncomputable def selectedFunctionClass {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (f : E → ℝ) : Lp ℝ 2 μ :=
  if h : MemLp f 2 μ then h.toLp f else 0

/-- Fix [first-coordinate](hyp:μ₁), [second-coordinate](hyp:μ₂), and [outcome](hyp:μW) reference measures, a [slice class](hyp:M), a [law-pair model](hyp:model), and an [anchor training](hyp:P) and [target](hyp:Q) law. Let [training](hyp:p) and [target](hyp:q) density selectors, [regression](hyp:valueγ) and [auxiliary](hyp:valueα) slice maps, a [moment map](hyp:m₁), a [score](hyp:ρ), and a [scalar target](hyp:χ) be fixed. For a [curvature flag](hyp:pure) and a [lower bound on the regularity constants](hyp:regularityFloor), [the application certificate](goal) requires direction gauges with both modulation bounds, a common raw function domain, a slice integrand, positive regularity constants and five directions. Its conjunction includes anchor admissibility, slice convexity, version ownership, Riesz and integrability conditions, target identities, nuisance and target calculus, feasible directions and nonzero curvature. The nuisance classes use the fixed product reference and the concrete selected functions. The current pointwise raw invariance clause remains part of this certificate; choosing a global invariance convention is a separate question. Extra nonaffine curvature is required when pure is true, and the score moment holds at every model pair. -/
def ApplicationFramework
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ)
    (ρ : ((Z₁ × Z₂) × W) → ℝ → ℝ)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (pure : Bool) (regularityFloor : ℝ := 0) : Prop :=
  let γ := fun R => Definitions.selectedGamma valueγ (p R)
  let α := fun R S => Definitions.selectedAlpha valueα (p R) (q S)
  let νρ := fun R => conditionalScoreDerivative μW (p R) ρ (γ R)
  let νm := fun R S z => -α R S z * νρ R z
  let γC := fun R => selectedFunctionClass (μ₁.prod μ₂) (γ R)
  let αC := fun R S => selectedFunctionClass (μ₁.prod μ₂) (α R S)
  let Γγ := fun z h => selectedFunctionClass μ₂ (valueγ z h)
  let Γα := fun z h k => selectedFunctionClass μ₂ (valueα z h k)
  ∃ normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞,
  ∃ normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞,
  ∃ domain : Set (Z₁ × Z₂ → ℝ),
  ∃ Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ,
  ∃ r ct L₁ L₂ Lχ₂ Lχ₃ : ℝ,
  ∃ d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W,
    IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG ∧
    IsDirectionNorm (μ₁.prod μ₂) normK ∧
    (∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) →
      ∀ g : (Z₁ × Z₂) × W → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) →
      normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1 * g o)) ≤
        ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g)) ∧
    (∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) →
      ∀ k : Z₁ × Z₂ → ℝ, Integrable k (μ₁.prod μ₂) →
      normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
        ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k)) ∧
    Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q (p P) (q Q) ∧
    Assumptions.SliceClassConvex μ₂ μW M ∧
    Assumptions.BkOwner1 μ₁ μ₂ μW M model γC αC Γγ Γα valueγ valueα p q ∧
    Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γC αC Γγ Γα valueγ valueα ∧
    Assumptions.LinearRieszObjects μW model p γ α νm νρ m₁ ρ domain ∧
    Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain ∧
    Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ ∧
    (∀ RS ∈ model, χ RS.1 RS.2 = Definitions.CsTargetFunctional m₁ γ RS.1 RS.2) ∧
    Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p P) (q Q)
      normG normK r Φ ∧
    regularityFloor ≤ min L₁ L₂ ∧
    Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃ ∧
    Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p P) (q Q)
      normG normK r valueγ valueα ∧
    Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model P (p P) (q Q)
      normG normK r valueγ valueα L₁ L₂ ∧
    Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model P (p P) (q Q)
      normG normK r ct valueγ valueα L₂ ∧
    Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model P (p P) (q Q)
      normG normK r ct valueγ valueα L₁ ∧
    Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p P) (q Q) normG normK χ r ∧
    Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p P) (q Q) normG normK χ r ct Lχ₂ Lχ₃ ∧
    Assumptions.MainDirectionsAt μ₁ μ₂ μW model P Q p q normG normK d₀ d₁ e₀ e₁ ct ∧
    Assumptions.InvariantDirections (p P) (q Q) valueγ valueα d₀ e₀ ct ∧
    Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model P Q (p P) (q Q) d₀ d₁ e₀ e₁ ct ∧
    Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW P Q χ d₀ d₁ e₀ e₁ ∧
    Assumptions.ParametricDirectionAt μ₁ μ₂ μW model P Q p q normG normK χ dc ∧
    Assumptions.MainModulation μ₁ μ₂ μW model P Q d₀ d₁ e₀ e₁ dc ∧
    (pure = true → Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW P Q χ e₀) ∧
    ∀ RS ∈ model, Definitions.ScoreMoment RS.1 γ ρ

/-- Given a [set of training laws](hyp:laws) and a [target-law map](hyp:targetLaw), [the coupled application class](goal) contains exactly the pairs whose training law lies in laws and whose target law is its image under targetLaw. No other target-law choice belongs to this class. -/
def coupledApplicationClass {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (laws : Set (ProbabilityMeasure (Z × W)))
    (targetLaw : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z) :=
  {PQ : ProbabilityMeasure (Z × W) × ProbabilityMeasure Z |
    PQ.1 ∈ laws ∧ PQ.2 = targetLaw PQ.1}

/-- [The reference for an absent coordinate](goal) is counting measure on the singleton type PUnit. Its total mass is one. -/
noncomputable def absentReference : Measure PUnit := Measure.count

/-- For a [training law on a covariate and outcome pair](hyp:P), [the lifted law](goal) is its pushforward under the measurable map that inserts a singleton second covariate coordinate. The original covariate and outcome are retained. -/
noncomputable def liftAbsentLaw {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    (P : ProbabilityMeasure (X × W)) : ProbabilityMeasure ((X × PUnit) × W) :=
  ProbabilityMeasure.map P
    (((measurable_fst.prodMk measurable_const).prodMk measurable_snd) :
      Measurable (fun o : X × W => ((o.1, PUnit.unit), o.2))).aemeasurable
/-- For a [training law with a singleton second covariate coordinate](hyp:P), [the reduced law](goal) is its pushforward under the measurable map that removes that coordinate. This definition specifies the map; inverse and experiment-transport properties are separate results. -/
noncomputable def dropAbsentLaw {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    (P : ProbabilityMeasure ((X × PUnit) × W)) : ProbabilityMeasure (X × W) :=
  ProbabilityMeasure.map P
    (((measurable_fst.comp measurable_fst).prodMk measurable_snd) :
      Measurable (fun o : (X × PUnit) × W => (o.1.1, o.2))).aemeasurable
/-- For a [target law](hyp:Q), [the lifted target law](goal) is its pushforward under the measurable map that appends the singleton coordinate. The target remains a probability law. -/
noncomputable def liftAbsentTarget {X : Type*} [MeasurableSpace X]
    (Q : ProbabilityMeasure X) : ProbabilityMeasure (X × PUnit) :=
  ProbabilityMeasure.map Q ((measurable_id.prodMk measurable_const) :
    Measurable (fun x : X => (x, PUnit.unit))).aemeasurable

open Classical in
/-- For a [law of covariates, binary treatment and binary response](hyp:P), [the target-law construction](goal) conditions the rearranged observation law on treatment being true and then takes its covariate marginal when that event has positive mass. At zero treatment mass it returns the original covariate marginal. The positive-mass branch uses the fixed treated-law construction. -/
noncomputable def attTargetLaw {X : Type*} [MeasurableSpace X]
    (P : ProbabilityMeasure (X × (Bool × Bool))) : ProbabilityMeasure X :=
  let R : ProbabilityMeasure ((X × Bool) × Bool) := ProbabilityMeasure.map P
    (((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)) :
        Measurable (fun o : X × (Bool × Bool) => ((o.1, o.2.1), o.2.2))).aemeasurable
  if h : 0 < (R : Measure ((X × Bool) × Bool))
    {o | o.1.2 = true} then Definitions.AttCoupledModel R h
  else trainingMarginal P

open Classical in
/-- For a [policy map](hyp:τ) and an [image argument](hyp:d), [the selected inverse value](goal) is one preimage in the closed unit interval when such a preimage exists, and is zero otherwise. This choice alone does not assert injectivity, measurability, or an inverse identity outside the policy image. -/
noncomputable def policyInverse (τ : ℝ → ℝ) (d : ℝ) : ℝ :=
  if h : ∃ t ∈ Set.Icc (0 : ℝ) 1, τ t = d then Classical.choose h else 0

end Papers.GeneralFunctional
