module

public import Papers.GeneralFunctional.SourceLocalModelDraft
public import Papers.GeneralFunctional.T10
public import Papers.GeneralFunctional.ExampleWitnessComponents
public import Papers.GeneralFunctional.CompactUniformReferenceComponents

/-!
# SourceApplicationBindingsDraft

Existing source interfaces and checked proofs, exported through the module system.
-/

@[expose] public section

/-!
Complete application bindings preserving existential APE density bounds, both global and both local WAD rates, and compact uniform EQD inputs at the quarter-radius weak-class result.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.SourceApplicationBindingsDraft

/-- [One pair of existential anchor bounds is selected before the APE radius and candidate model, and at radius l/2 the complete framework, inverse identities and original-selector lower rate hold](goal). The same selected bounds control the anchor, candidate box and slice class. No supplied-bounds assumption replaces the original existential input. Use [the covariate type](hyp:X), [the covariate reference](hyp:μX), [the anchor training law](hyp:Phat), [the fixed anchor density](hyp:phat), [the density representation](hyp:hp), [the policy transformation](hyp:τ), [the policy derivative lower bound](hyp:τlower), [the policy derivative upper bound](hyp:τupper), [the quantile level](hyp:ξ), [the nuisance-radius floor coefficient](hyp:cmin), [the original existential anchor density bounds](hyp:hbound), [the source slicing nondegeneracy](hyp:hnondeg), [the source policy regularity](hyp:hpolicy), [the policy nonidentity](hyp:hnotid), [the nonzero auxiliary or curvature quantity](hyp:hnonzero), [the source quantile range](hyp:hξ), [the positive floor coefficient](hyp:hfloor). -/
-- @node: thm:ape
theorem ApePinnedFromExistentialBounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (τ : ℝ → ℝ) (τlower τupper ξ cmin : ℝ)
    (hbound : ExampleWitnessComponents.ApeAnchorBoundsExist μX phat)
    (hnondeg : Assumptions.ApeSlicingNondegeneracy μX)
    (hpolicy : Assumptions.ApePolicyRegularity τ τlower τupper)
    (hnotid : Assumptions.ApePolicyNonidentity τ)
    (hnonzero : Assumptions.ApeAlphaNonzero Phat phat τ (policyInverse τ))
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hfloor : 0 < cmin) :
    ∃ l u : ℝ, Assumptions.ApeAnchorBounded μX phat l u ∧
    let r := l / 2
    0 < r ∧ r ≤ l / 2 ∧
    let p := anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let laws := applicationLawClass (continuousReference μX) (fun _ => True) phat r (l / 2) (2 * u)
    let model := noShiftLocalModel laws
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.ApeTarget μX P τ
    ApplicationFramework μX intervalReference (Measure.count : Measure Bool)
      (continuousSliceClass l u) model Phat (trainingMarginal Phat)
      (ApeBoundedApplication.BoundedPresentation.presentation μX Phat phat l u) q
      continuousGammaSlice (apeAlphaSlice τ) (apeLinearMap τ) binaryMeanScore χ false ∧
    (∀ d ∈ Set.Icc (0 : ℝ) 1, τ (policyInverse τ d) = d ∧
      policyInverse τ (τ d) = d) ∧
    ConcreteLowerRate χ γ α model Phat (trainingMarginal Phat) ξ cmin
      ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false := by
  obtain ⟨l, u, hb⟩ := hbound
  refine ⟨l, u, hb, half_pos hb.1, le_rfl, ?_⟩
  exact SourceLocalModelDraft.ApePinned μX Phat phat hp τ l u
    τlower τupper ξ cmin hb hnondeg hpolicy hnotid hnonzero hξ hfloor

/-- [At the exact WAD radius l/2, the complete smooth framework, both global C1 and compatible-C1 lower rates, and both corresponding locally intersected lower rates hold](goal). The source non-strict anchor derivative bound, original statistical selectors, candidate bounds and all rate quantifiers are retained. Use [the covariate type](hyp:X), [the covariate reference](hyp:μX), [the anchor training law](hyp:Phat), [the fixed anchor density](hyp:phat), [the density representation](hyp:hp), [the WAD weight](hyp:ω), [its source weight conditions](hyp:hω), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the treatment-derivative budget](hyp:Cd), [the quantile level](hyp:ξ), [the nuisance-radius floor coefficient](hyp:cmin), [the source derivative-budget condition](hyp:hd), [the anchor density bounds](hyp:hb), [the source slicing nondegeneracy](hyp:hnondeg), [the source quantile range](hyp:hξ), [the positive floor coefficient](hyp:hfloor). -/
-- @node: thm:wad
theorem WadPinnedWithLocalAndGlobalRates {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (l u Cd ξ cmin : ℝ)
    (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u)
    (hnondeg : Assumptions.WadSlicingNondegeneracy μX)
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hfloor : 0 < cmin) :
    let r := l / 2
    0 < r ∧ r ≤ l / 2 ∧
    let pFramework := WadPresentationProposal.presentation μX l u Cd Phat phat
    let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let laws := applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd)
      phat r (l / 2) (2 * u)
    let smooth := {P ∈ laws | ∀ᵐ x ∂μX,
      (fun dy => pFramework P ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd}
    let model := noShiftLocalModel smooth
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
    ApplicationFramework μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model Phat (trainingMarginal Phat) pFramework q
      continuousGammaSlice (wadAlphaSlice ω) (wadLinearMap ω) binaryMeanScore χ false ∧
    ConcreteLowerRate χ γ α (noShiftLocalModel (WadC1RateComponents.c1Laws μX Cd))
      Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false ∧
    ConcreteLowerRate χ γ α (noShiftLocalModel (WadC1RateComponents.compatibleC1Laws μX Cd))
      Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false  ∧
    ConcreteLowerRate χ γ α
      (noShiftLocalModel (applicationLawClass (continuousReference μX)
        (WadC1PresentationComponents.c1Domain Cd) phat r (l/2) (2*u)))
      Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false ∧
    ConcreteLowerRate χ γ α
      (noShiftLocalModel {P ∈ applicationLawClass (continuousReference μX)
        (WadWeakDomain μX Cd) phat r (l/2) (2*u) |
          P ∈ WadC1RateComponents.compatibleC1Laws μX Cd})
      Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false := by
  let G := WadPresentationProposal.goodSet μX phat l u Cd
  have hG := WadPresentationProposal.goodSet_spec μX phat l u Cd hb hd
  refine ⟨half_pos hb.1, le_rfl, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact WadNormalizedFrameworkDraft.normalized_framework μX Phat phat hp l u Cd (l/2) (half_pos hb.1)
      hb hd G hG.1 hG.2.1 hG.2.2 ω hω 0
  · exact WadC1RateComponents.full_c1_law_rate_source_assumptions μX Phat phat hp l u Cd
      hb hd ω hω hnondeg ξ cmin hξ hfloor
  · exact WadC1RateComponents.full_compatible_c1_law_rate_source_assumptions μX Phat phat hp l u Cd
      hb hd ω hω hnondeg ξ cmin hξ hfloor
  · exact SourceLocalModelDraft.WadLocalC1Pinned μX Phat phat hp l u Cd hb hd
      ω hω hnondeg ξ cmin hξ hfloor
  · exact SourceLocalModelDraft.WadLocalCompatibleC1Pinned μX Phat phat hp l u Cd hb hd
      ω hω hnondeg ξ cmin hξ hfloor

/-- [On the literal compact-uniform control support of dimension K−1, the EQD framework, smooth-to-weak inclusion and full weak-class lower rate hold at the exact radius l/4](goal). All original source regularity, actual derivative slack, curvature and quantile conditions are retained; the final weak law class is not narrowed to its smooth proof subclass. Use [the source covariate dimension](hyp:K), [the source dimension condition](hyp:hK), [the literal source support](hyp:S), [the covariate reference](hyp:μX), [the anchor training law](hyp:Phat), [the fixed anchor density](hyp:phat), [the density representation](hyp:hp), [the EQD weight](hyp:w), [the source weight bound](hyp:W), [the weight derivative budget](hyp:CW), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the treatment-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY₁), [the second outcome-derivative budget](hyp:CY₂), [the interior quantile level](hyp:q), [the quantile level](hyp:ξ), [the nuisance-radius floor coefficient](hyp:cmin), [the interior quantile level](hyp:hq), [the source weight smoothness and bounds](hyp:hw), [the joint weight measurability](hyp:hwmeas), [the weight boundary condition](hyp:hboundary), [the source density differentiability condition](hyp:hc), [the anchor density bounds](hyp:hb), [the source derivative-budget condition](hyp:hd), [the source mixed-density derivatives](hyp:hmixed), [the actual anchor derivative slack](hyp:hslack), [the source slicing nondegeneracy](hyp:hnondeg), [the nonzero auxiliary or curvature quantity](hyp:hnonzero), [the nonzero target curvature condition](hyp:hcurvature), [the source quantile range](hyp:hξ), [the positive floor coefficient](hyp:hfloor). -/
theorem SourceEqdQuarter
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
    (hnondeg : CompactUniformReferenceComponents.SourceEqdSlicingNondegeneracy S μX)
    (hnonzero : Assumptions.EqdAlphaNonzero μX phat q w)
    (hcurvature : Assumptions.EqdCurvatureMass μX phat q w)
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hfloor : 0 < cmin) :
    let pa := eqdAnchorDensity μX Phat l u CX CY₁ CY₂
    let r := l / 4
    0 < r ∧ r ≤ l / 2 ∧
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
  refine ⟨div_pos hb.1 (by norm_num), by linarith [hb.1], ?_⟩
  exact SourceLocalModelDraft.EqdPinnedQuarter K hK μX Phat phat hp
    w W CW l u CX CY₁ CY₂ q ξ cmin hq hw hwmeas hboundary hc hb hd hmixed hslack
    (CompactUniformReferenceComponents.eqd_source_to_generic S μX hnondeg)
    hnonzero hcurvature hξ hfloor

end Papers.GeneralFunctional.SourceApplicationBindingsDraft

#print axioms Papers.GeneralFunctional.SourceApplicationBindingsDraft.ApePinnedFromExistentialBounds
#print axioms Papers.GeneralFunctional.SourceApplicationBindingsDraft.WadPinnedWithLocalAndGlobalRates
#print axioms Papers.GeneralFunctional.SourceApplicationBindingsDraft.SourceEqdQuarter
