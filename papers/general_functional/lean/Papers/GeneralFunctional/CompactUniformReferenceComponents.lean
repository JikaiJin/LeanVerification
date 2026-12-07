module

public import Mathlib.Probability.Distributions.Uniform
public import Papers.GeneralFunctional.T8
public import Papers.GeneralFunctional.AttSuppliedDensityComponents
public import Papers.GeneralFunctional.T15

set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.CompactUniformReferenceComponents

/-- For a [literal covariate support in real coordinate space](hyp:S) and a [reference measure on that support](hyp:μX), [the source uniform-reference condition](goal) requires compactness, probability normalization, and uniformity of the fixed support inclusion with respect to ambient Lebesgue measure. This constrains the reference only; candidate covariate laws may have nonconstant densities. -/
def CompactUniformReference {K : ℕ} (S : Set (Fin K → ℝ)) (μX : Measure S) : Prop :=
  IsCompact S ∧ IsProbabilityMeasure μX ∧
    MeasureTheory.pdf.IsUniform (fun x : S => (x : Fin K → ℝ)) S μX volume

/-- For a [physical support](hyp:S) and its [reference measure](hyp:μX) satisfying [the source uniform-reference condition](hyp:hreference), [the coordinate pushforward is exactly normalized restricted Lebesgue measure on that support](goal). The inclusion is fixed by the actual covariate coordinates. -/
lemma uniform_reference_law {K : ℕ} (S : Set (Fin K → ℝ)) (μX : Measure S)
    (hreference : CompactUniformReference S μX) :
    Measure.map (fun x : S => (x : Fin K → ℝ)) μX = ProbabilityTheory.cond volume S :=
  hreference.2.2

/-- For a [physical support](hyp:S) and [reference measure](hyp:μX), [the source uniform probability condition](hyp:hreference) implies [the ambient support volume is nonzero and finite](goal). This is derived from probability normalization, so no additional positive-volume premise is introduced. -/
lemma uniform_reference_mass_ne_zero_and_top {K : ℕ}
    (S : Set (Fin K → ℝ)) (μX : Measure S)
    (hreference : CompactUniformReference S μX) :
    volume S ≠ 0 ∧ volume S ≠ ⊤ := by
  let := hreference.2.1
  have hne : ProbabilityTheory.cond volume S ≠ 0 := by
    intro hz
    have heq := congrArg (fun ν : Measure (Fin K → ℝ) => ν Set.univ)
      (uniform_reference_law S μX hreference)
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      Set.preimage_univ, measure_univ, hz] at heq
    simp at heq
  have hn := (ProbabilityTheory.cond_eq_zero (μ := volume) (s := S)).not.mp hne
  exact ⟨fun hz => hn (Or.inr hz),fun ht => hn (Or.inl ht)⟩

/-- For a [physical covariate support](hyp:S) and [reference measure](hyp:μX), [the ATE source slicing condition](goal) requires the uniform compact-support reference and the complete existing ten-function nondegeneracy condition. Probability normalization and every original zero-set condition are retained. -/
-- @node: ass:ate-slicing-nondegeneracy
def SourceAteSlicingNondegeneracy {K : ℕ} (S : Set (Fin K → ℝ))
    (μX : Measure S) : Prop :=
  CompactUniformReference S μX ∧ Assumptions.AteSlicingNondegeneracy μX

/-- For a [physical covariate support](hyp:S) and [reference measure](hyp:μX), [the ATT source slicing condition](goal) requires uniform probability on the compact support together with the full existing ten-function nondegeneracy condition. It does not constrain the actual candidate covariate marginal to be uniform. -/
-- @node: ass:att-slicing-nondegeneracy
def SourceAttSlicingNondegeneracy {K : ℕ} (S : Set (Fin K → ℝ))
    (μX : Measure S) : Prop :=
  CompactUniformReference S μX ∧ Assumptions.AttSlicingNondegeneracy μX

/-- For a [physical control-variable support](hyp:S) and [reference measure](hyp:μX), [the EQD source slicing condition](goal) requires a compact uniform reference and the full ten-function nondegeneracy condition. The complete EQD specialization identifies this support with the original control dimension. -/
-- @node: SourceEqdSlicingNondegeneracy
def SourceEqdSlicingNondegeneracy {K : ℕ} (S : Set (Fin K → ℝ))
    (μX : Measure S) : Prop :=
  CompactUniformReference S μX ∧ Assumptions.EqdSlicingNondegeneracy μX

/-- For a [support](hyp:S) and [reference measure](hyp:μX), [the qualified ATE slicing condition](hyp:hsource) supplies [the complete original generic slicing premise](goal), retaining its probability and nondegeneracy requirements. -/
lemma ate_source_to_generic {K : ℕ} (S : Set (Fin K → ℝ)) (μX : Measure S)
    (hsource : SourceAteSlicingNondegeneracy S μX) :
    Assumptions.AteSlicingNondegeneracy μX := hsource.2

/-- For a [support](hyp:S) and [reference measure](hyp:μX), [the qualified ATT slicing condition](hyp:hsource) supplies [the complete original generic slicing premise](goal), so the existing supplied-density and arbitrary-positive-radius proof applies. -/
lemma att_source_to_generic {K : ℕ} (S : Set (Fin K → ℝ)) (μX : Measure S)
    (hsource : SourceAttSlicingNondegeneracy S μX) :
    Assumptions.AttSlicingNondegeneracy μX := hsource.2

/-- For a [control support](hyp:S) and [reference measure](hyp:μX), [the qualified EQD slicing condition](hyp:hsource) supplies [the complete original generic slicing premise](goal), preserving every nondegeneracy requirement. -/
lemma eqd_source_to_generic {K : ℕ} (S : Set (Fin K → ℝ)) (μX : Measure S)
    (hsource : SourceEqdSlicingNondegeneracy S μX) :
    Assumptions.EqdSlicingNondegeneracy μX := hsource.2

/-- For a [literal compact covariate support](hyp:S) and [probability reference](hyp:μX) satisfying [the source uniform-reference condition](hyp:_hreference), [the example product references](goal) are the entire original pair of product measures. Continuous scalar coordinates retain unit-interval reference and binary coordinates retain counting measure. -/
noncomputable def SourceExamplesReferenceMeasures {K : ℕ} (S : Set (Fin K → ℝ))
    (μX : ProbabilityMeasure S) (_hreference : CompactUniformReference S (μX : Measure S)) :=
  Definitions.ExamplesReferenceMeasures μX

/-- For a [physical support](hyp:S) and [probability reference](hyp:μX) satisfying [the source uniform-reference condition](hyp:hreference), [the complete example-reference tuple equals the original constructor value](goal). No product measure or normalization is altered. -/
lemma source_example_references_value_eq {K : ℕ} (S : Set (Fin K → ℝ))
    (μX : ProbabilityMeasure S) (hreference : CompactUniformReference S (μX : Measure S)) :
    SourceExamplesReferenceMeasures S μX hreference = Definitions.ExamplesReferenceMeasures μX := rfl

/-- For a [covariate dimension and literal support](hyp:K,S), [probability reference](hyp:μX), [represented anchor](hyp:Phat,phat,hp), [original constants](hyp:c,lX,uX,ξ,cmin), [overlap and marginal conditions](hyp:hc,hoverlap,hmarginal), [source uniform slicing condition](hyp:hnondeg), and [level and floor conditions](hyp:hξ,hfloor), [the full original ATE framework and minimax lower rate hold](goal). The selected radius, candidate class, experiment, rates and all other conclusions are unchanged; the original generic theorem supplies the proof. -/
theorem SourceAte (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((S × Bool) × Bool)) (phat : (S × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat)
    (c lX uX ξ cmin : ℝ)
    (hc : Assumptions.AteConstant c)
    (hoverlap : Assumptions.AteAnchorOverlap (binaryPropensity phat) (binaryArmMean phat) c)
    (hmarginal : Assumptions.AteAnchorMarginalBounds (binaryCovariateMass phat) lX uX)
    (hnondeg : SourceAteSlicingNondegeneracy S μX)
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hfloor : 0 < cmin) :
    let l := lX * c ^ 2
    let u := uX
    ∃ r : ℝ, 0 < r ∧ r ≤ min (l / 2) (c * lX / 24) ∧
    let p := binaryPresentation μX Phat phat
    let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
    let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)
    let γ := fun P => Definitions.selectedGamma binaryGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
    -- @realizes \chi_{\ate}(candidate arm contrast under the actual no-shift law)
    let χ := Definitions.CsTargetFunctional armContrastMap γ
    ApplicationFramework μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model Phat (trainingMarginal Phat) p q
      binaryGammaSlice binaryAlphaSlice armContrastMap binaryMeanScore χ false ∧
    ConcreteLowerRate χ γ α model Phat (trainingMarginal Phat) ξ cmin
      ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false := by
  exact Papers.GeneralFunctional.Ate μX Phat phat hp c lX uX ξ cmin hc hoverlap hmarginal
    (ate_source_to_generic S μX hnondeg) hξ hfloor


/-- For a [covariate dimension and support](hyp:K,S), [probability reference](hyp:μX), [represented anchor](hyp:Phat,phat,hp), [original constants and overlap](hyp:c,l,u,ξ,cmin,hc,hoverlap), [chosen real density of the anchor treated-covariate law](hyp:qWitness), [measurability, nonnegativity and reference-weighting identity for that density](hyp:_hqWitness), [original marginal bounds](hyp:hb), [source uniform slicing](hyp:hnondeg), [level and floor](hyp:hξ,hfloor), and [any positive locality radius](hyp:r,hr), [the complete ATT framework and both original minimax lower bounds hold](goal). The supplied density version, coupled laws and arbitrary positive radius are preserved from the current canonical theorem. -/
theorem SourceAtt (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure (S × (Bool × Bool))) (phat : S × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat phat)
    (c l u ξ cmin : ℝ) (hc : Assumptions.AttConstant c)
    (hoverlap : Assumptions.AttAnchorOverlap (fun o => phat (o.1.1, (o.1.2, o.2))) c)
    (qWitness : S → ℝ)
    (_hqWitness : RepresentsDensity μX (attTargetLaw Phat) qWitness)
    (hb : Assumptions.AttAnchorMarginalBounds
      (fun o => phat (o.1.1, (o.1.2, o.2)))
      qWitness l u)
    (hnondeg : SourceAttSlicingNondegeneracy S μX)
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hfloor : 0 < cmin)
    (r : ℝ) (hr : 0 < r) :
    let μ := μX.prod (Measure.count : Measure (Bool × Bool))
    let p := anchoredApplicationDensity μ (fun _ => True) Phat phat
    let q := applicationDensity μX (fun _ => True)
    let laws := applicationLawClass μ (fun _ => True) phat r (l * c ^ 2 / 2) (2 * u)
    let model := coupledApplicationClass laws attTargetLaw
    let γ := fun P x => p P (x, (false, true)) / (p P (x, (false, false)) + p P (x, (false, true)))
    let α := fun P Q x => q Q x / (p P (x, (false, false)) + p P (x, (false, true)))
    let χ := fun P (Q : ProbabilityMeasure S) => ∫ x, γ P x ∂(Q : Measure S)
    let θ := fun (P : ProbabilityMeasure (S × (Bool × Bool))) (_Q : ProbabilityMeasure S) =>
      (∫ o, (if o.2.2 then (1 : ℝ) else 0) ∂
        (((P : Measure (S × (Bool × Bool))) {o | o.2.1 = true})⁻¹ •
          (P : Measure (S × (Bool × Bool))).restrict {o | o.2.1 = true})) -
        χ P (attTargetLaw P)
    let plift := absentPresentation μX (Measure.count : Measure (Bool × Bool))
      (fun _ => True) Phat phat
    let qlift := applicationDensity (μX.prod absentReference) (fun _ => True)
    let mlift := absentModel laws attTargetLaw
    let χlift := fun P Q => Definitions.CsTargetFunctional (fun z h => h z)
      (fun R => Definitions.selectedGamma attGammaSlice (plift R)) P Q
    ApplicationFramework μX absentReference (Measure.count : Measure (Bool × Bool))
      {h | ∀ o, l * c ^ 2 / 2 ≤ h o ∧ h o ≤ 2 * u} mlift
      (liftAbsentLaw Phat) (liftAbsentTarget (attTargetLaw Phat)) plift qlift
      attGammaSlice attAlphaSlice (fun z h => h z)
      (fun o a => (if o.2.1 then 0 else 1) * ((if o.2.2 then 1 else 0) - a)) χlift false ∧
    ConcreteLowerRate χ γ α model Phat (attTargetLaw Phat) ξ cmin
      ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false ∧
    ConcreteLowerRate θ γ α model Phat (attTargetLaw Phat) ξ cmin
      ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false := by
  exact Papers.GeneralFunctional.AttSuppliedDensityComponents.AttSuppliedTargetDensityForRadius
    μX Phat phat hp c l u ξ cmin hc hoverlap qWitness _hqWitness hb
    (att_source_to_generic S μX hnondeg) hξ hfloor r hr


/-- For the [original dimension and dimension condition](hyp:K,hK), [literal control support](hyp:S), [probability reference](hyp:μX), [represented anchor](hyp:Phat,phat,hp), [weight and original constants](hyp:w,W,CW,l,u,CX,CY₁,CY₂,q,ξ,cmin), [interior quantile level](hyp:hq), [weight conditions](hyp:hw,hwmeas,hboundary), [source density regularity and budgets](hyp:hc,hb,hd,hmixed,hslack), [uniform control-reference slicing](hyp:hnondeg), [nonzero derivatives and curvature](hyp:hnonzero,hcurvature), and [level and radius floor](hyp:hξ,hfloor), [the full original EQD conclusions hold](goal). The control support has dimension K minus one; the full weak-class lower rate and smooth-path framework are unchanged. -/
theorem SourceEqd
    (K : ℕ) (hK : Assumptions.EqdDimensionSlicing K) (S : Set (Fin (K - 1) → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((S × ℝ) × ℝ)) (phat : (S × ℝ) × ℝ → ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) Phat phat)
    (w : S × ℝ → ℝ) (W CW l u CX CY₁ CY₂ q ξ cmin : ℝ)
    (hq : 0 < q ∧ q < 1)
    (hw : Assumptions.EqdWeightSmoothBounded w W CW)
    (hwmeas : Assumptions.EqdWeightJointMeasurable w)
    (hboundary : Assumptions.EqdWeightBoundary w)
    (hc : Assumptions.EqdDensityDifferentiability phat)
    (hb : Assumptions.EqdDensityBounds μX phat l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX phat CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives phat)
    (hslack : eLpNorm (fun o => derivWithin (fun t => phat ((o.1.1, t), o.2))
      (Set.Icc 0 1) o.1.2) ⊤ ((μX.prod intervalReference).prod intervalReference) <
        ENNReal.ofReal CX ∧
      eLpNorm (fun o => derivWithin (fun y => phat (o.1, y)) (Set.Icc 0 1) o.2)
        ⊤ ((μX.prod intervalReference).prod intervalReference) < ENNReal.ofReal CY₁ ∧
      eLpNorm (fun o => derivWithin (fun y => derivWithin (fun v => phat (o.1, v))
        (Set.Icc 0 1) y) (Set.Icc 0 1) o.2)
        ⊤ ((μX.prod intervalReference).prod intervalReference) < ENNReal.ofReal CY₂)
    (hnondeg : SourceEqdSlicingNondegeneracy S μX)
    (hnonzero : Assumptions.EqdAlphaNonzero μX phat q w)
    (hcurvature : Assumptions.EqdCurvatureMass μX phat q w)
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hfloor : 0 < cmin) :
    let pa := eqdAnchorDensity μX Phat l u CX CY₁ CY₂
    ∃ r : ℝ, 0 < r ∧ r ≤ l / 2 ∧
    let p := anchoredApplicationDensity ((μX.prod intervalReference).prod intervalReference)
      (EqdSmoothDomain l u CX CY₁ CY₂) Phat pa
    let qdens := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let smooth := applicationLawClass ((μX.prod intervalReference).prod intervalReference)
      (EqdSmoothDomain l u CX CY₁ CY₂) pa r (l / 2) (2 * u)
    let model := noShiftLocalModel smooth
    let χ := fun P (_Q : ProbabilityMeasure (S × ℝ)) => Definitions.EqdTarget μX P q w
    ApplicationFramework μX intervalReference intervalReference (eqdSliceClass l u CX CY₁ CY₂)
      model Phat (trainingMarginal Phat) p qdens
      (fun x h => eqdGammaSlice x h q) (eqdAlphaSlice q w) (eqdLinearMap w)
      (fun o a => (if o.2 < a then 1 else 0) - q) χ true ∧
    (∀ P ∈ smooth, P ∈ applicationLawClass ((μX.prod intervalReference).prod intervalReference)
      (EqdWeakDomain μX l u CX CY₁ CY₂) pa r (l / 2) (2 * u)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα → ∃ n₀ : ℕ,
      ∀ n ≥ n₀, 0 < n →
        ENNReal.ofReal (C * ((εγ n : ℝ) ^ 2 + (εγ n : ℝ) * (εα n : ℝ) + (Real.sqrt n)⁻¹)) ≤
          csRiskAt χ ξ ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ n
            (noShiftLocalModel (eqdUncertaintyClass μX Phat pa q w r l u CX CY₁ CY₂
              (εγ n) (εα n)))  := by
  exact Papers.GeneralFunctional.Eqd K hK μX Phat phat hp w W CW l u CX CY₁ CY₂ q ξ cmin
    hq hw hwmeas hboundary hc hb hd hmixed hslack
    (eqd_source_to_generic S μX hnondeg) hnonzero hcurvature hξ hfloor


end Papers.GeneralFunctional.CompactUniformReferenceComponents

#print axioms Papers.GeneralFunctional.CompactUniformReferenceComponents.CompactUniformReference
#print axioms Papers.GeneralFunctional.CompactUniformReferenceComponents.uniform_reference_law
#print axioms Papers.GeneralFunctional.CompactUniformReferenceComponents.uniform_reference_mass_ne_zero_and_top
#print axioms Papers.GeneralFunctional.CompactUniformReferenceComponents.SourceAteSlicingNondegeneracy
#print axioms Papers.GeneralFunctional.CompactUniformReferenceComponents.SourceAttSlicingNondegeneracy
#print axioms Papers.GeneralFunctional.CompactUniformReferenceComponents.SourceEqdSlicingNondegeneracy
#print axioms Papers.GeneralFunctional.CompactUniformReferenceComponents.ate_source_to_generic
#print axioms Papers.GeneralFunctional.CompactUniformReferenceComponents.att_source_to_generic
#print axioms Papers.GeneralFunctional.CompactUniformReferenceComponents.eqd_source_to_generic
#print axioms Papers.GeneralFunctional.CompactUniformReferenceComponents.SourceExamplesReferenceMeasures
#print axioms Papers.GeneralFunctional.CompactUniformReferenceComponents.source_example_references_value_eq
#print axioms Papers.GeneralFunctional.CompactUniformReferenceComponents.SourceAte
#print axioms Papers.GeneralFunctional.CompactUniformReferenceComponents.SourceAtt
#print axioms Papers.GeneralFunctional.CompactUniformReferenceComponents.SourceEqd
