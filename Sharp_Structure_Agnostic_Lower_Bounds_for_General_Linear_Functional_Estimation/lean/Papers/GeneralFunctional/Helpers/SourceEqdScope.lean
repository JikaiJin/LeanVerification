module
public import Papers.GeneralFunctional.AlignmentV2NaturalOverviewComponents
/-! The EQD application on its literal uniform reference with slicing nondegeneracy. -/
@[expose] public section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.SourceEqdScopeRepair
open EqdJointFamilyBridge EqdWeakScoreRepair
/-- For [the literal covariate support](hyp:S) and [the reference measure on its subtype](hyp:μX),
[the uniform reference condition](goal) requires a probability measure whose coordinate
inclusion has the normalized restricted Lebesgue law on that same support. Compactness is not
required. -/
-- @node: UniformReference
def UniformReference {K : ℕ} (S : Set (Fin K → ℝ)) (μX : Measure S) : Prop :=
  IsProbabilityMeasure μX ∧
    MeasureTheory.pdf.IsUniform (fun x : S => (x : Fin K → ℝ)) S μX volume
/-- For [the literal covariate support](hyp:S) and [its reference measure](hyp:μX), [the EQD source
slicing condition](goal) combines the same-support uniform probability condition with the
original ten-function slicing nondegeneracy condition. -/
-- @node: ass:eqd-slicing-nondegeneracy
def SourceEqdSlicingNondegeneracy {K : ℕ} (S : Set (Fin K → ℝ))
    (μX : Measure S) : Prop :=
  UniformReference S μX ∧ Assumptions.EqdSlicingNondegeneracy μX
/-- For [the source covariate dimension and its slicing condition](hyp:K,hK), [the literal control
support](hyp:S), [its probability reference](hyp:μX), [the anchor law and
density](hyp:Phat,phat), [the anchor density representation](hyp:hp), [the weight](hyp:w), [the
weight and weight-derivative bounds](hyp:W,CW), [the lower and upper density bounds](hyp:l,u),
[the density derivative budgets](hyp:CX,CY₁,CY₂), [the quantile index](hyp:q), [the risk
quantile level](hyp:ξ), [the radius-floor coefficient](hyp:cmin), [an interior quantile
index](hyp:hq), [smooth bounded weight sections](hyp:hw), [joint weight
measurability](hyp:hwmeas), [zero endpoint weights](hyp:hboundary), [the genuine density
derivatives](hyp:hc), [positive anchor density bounds](hyp:hb), [the derivative-budget
conditions](hyp:hd), [the mixed density derivatives](hyp:hmixed), [strict anchor derivative
slack](hyp:hslack), [the uniform-reference slicing nondegeneracy](hyp:hnondeg), [the auxiliary
being nonzero on a set of positive measure](hyp:hnonzero), [nonzero curvature
mass](hyp:hcurvature), [risk quantile level between one half and one](hyp:hξ), and [a positive
floor coefficient](hyp:hfloor), [the smooth-class framework and full weak-class minimax lower
rate hold at the exact radius l/4](goal). The support, reference measure, full weak uncertainty
class and all original sample and radius quantifiers are unchanged; compactness is unnecessary. -/
-- @node: SourceEqdQuarter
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
    (hnondeg : SourceEqdSlicingNondegeneracy S μX)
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
    hnondeg.2
    hnonzero hcurvature hξ hfloor

/-- For [the source covariate dimension and its slicing condition](hyp:K,hK), [the literal control
support](hyp:S), [its probability reference](hyp:μX), [the anchor law and
density](hyp:Phat,phat), [the anchor density representation](hyp:hp), [the weight](hyp:w), [the
weight and weight-derivative bounds](hyp:W,CW), [the lower and upper density bounds](hyp:l,u),
[the density derivative budgets](hyp:CX,CY₁,CY₂), [the quantile index](hyp:q), [the risk
quantile level](hyp:ξ), [the radius-floor coefficient](hyp:cmin), [an interior quantile
index](hyp:hq), [smooth bounded weight sections](hyp:hw), [joint weight
measurability](hyp:hwmeas), [zero endpoint weights](hyp:hboundary), [the genuine density
derivatives](hyp:hc), [positive anchor density bounds](hyp:hb), [the derivative-budget
conditions](hyp:hd), [the mixed density derivatives](hyp:hmixed), [strict anchor derivative
slack](hyp:hslack), [the uniform-reference slicing nondegeneracy](hyp:hnondeg), [the auxiliary
being nonzero almost everywhere](hyp:hnonzero), [nonzero curvature mass](hyp:hcurvature), [risk
quantile level between one half and one](hyp:hξ), and [a positive floor
coefficient](hyp:hfloor), [the jointly regular source slice framework and full weak-class
minimax lower rate hold at the exact radius l/4](goal). The support, reference measure, full
weak uncertainty class and all original sample and radius quantifiers are unchanged; compactness
is unnecessary. -/
-- @node: SourceEqdQuarterAE
theorem SourceEqdQuarterAE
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
    (hnonzero : Assumptions.SourceEqdAlphaNonzeroAE μX phat q w)
    (hcurvature : Assumptions.EqdCurvatureMass μX phat q w)
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hfloor : 0 < cmin) :
    let pa := eqdAnchorDensity μX Phat l u CX CY₁ CY₂
    let r := l / 4
    0 < r ∧ r ≤ l / 2 ∧
    let p := anchoredApplicationDensity ((μX.prod intervalReference).prod intervalReference)
      (EqdSmoothDomain l u CX CY₁ CY₂) Phat pa
    let qdens := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let smooth := applicationLawClass ((μX.prod intervalReference).prod intervalReference)
      (sourceJointDensityDomain μX l u CX CY₁ CY₂) pa r (l / 2) (2 * u)
    let model := noShiftLocalModel smooth
    let χ := fun P (_Q : ProbabilityMeasure (S × ℝ)) => Definitions.EqdTarget μX P q w
    ApplicationFramework μX intervalReference intervalReference (sourceJointSliceClass l u CX CY₁ CY₂)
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
              (εγ n) (εα n))) := by
  have hPositive := AcceptedEqdAlphaRegistration.source_alpha_ae_implies_positive μX phat q w hnonzero
  have hGeneric := hnondeg.2
  have hQuarter := SourceEqdQuarter K hK S μX Phat phat hp w W CW l u CX CY₁ CY₂ q ξ cmin
    hq hw hwmeas hboundary hc hb hd hmixed hslack hnondeg hPositive hcurvature hξ hfloor
  dsimp only at hQuarter
  have hResult :
    let pa := eqdAnchorDensity μX Phat l u CX CY₁ CY₂
    let r := l / 4
    0 < r ∧ r ≤ l / 2 ∧
    let p := anchoredApplicationDensity ((μX.prod intervalReference).prod intervalReference)
      (EqdSmoothDomain l u CX CY₁ CY₂) Phat pa
    let qdens := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let smooth := applicationLawClass ((μX.prod intervalReference).prod intervalReference)
      (jointSmoothDensityDomain l u CX CY₁ CY₂) pa r (l / 2) (2 * u)
    let model := noShiftLocalModel smooth
    let χ := fun P (_Q : ProbabilityMeasure (S × ℝ)) => Definitions.EqdTarget μX P q w
    ApplicationFramework μX intervalReference intervalReference (jointSmoothSliceClass l u CX CY₁ CY₂)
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
              (εγ n) (εα n))) := by
    classical
    let : IsProbabilityMeasure intervalReference := by constructor; simp [intervalReference]
    dsimp only
    let pa := eqdAnchorDensity μX Phat l u CX CY₁ CY₂
    let r := l/4
    have hr : 0 < r := hQuarter.1
    refine ⟨hr,hQuarter.2.1,?_⟩
    let pSel := anchoredApplicationDensity ((μX.prod intervalReference).prod intervalReference)
      (EqdSmoothDomain l u CX CY₁ CY₂) Phat pa
    let qSel := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let smooth := applicationLawClass ((μX.prod intervalReference).prod intervalReference)
      (jointSmoothDensityDomain l u CX CY₁ CY₂) pa r (l/2) (2*u)
    let model := noShiftLocalModel smooth
    let γ := fun P => Definitions.selectedGamma (fun x h => eqdGammaSlice x h q) (pSel P)
    let α := fun P Q => Definitions.selectedAlpha (eqdAlphaSlice q w) (pSel P) (qSel Q)
    let χ := fun P (_ : ProbabilityMeasure (S × ℝ)) => Definitions.EqdTarget μX P q w
    have hData := EqdLawPopulationDraft.original_anchor_in_smooth_laws μX Phat phat l u CX CY₁ CY₂ r hp hc hb hd hmixed
    have hpa := hData.1
    have hs := hData.2.1
    have hFrame := original_joint_application_framework μX Phat phat l u CX CY₁ CY₂ W CW q r w hr hq hp hc hb hd hmixed hw hwmeas hboundary hPositive hcurvature
    have hSubset : ∀ P ∈ smooth, P ∈ applicationLawClass ((μX.prod intervalReference).prod intervalReference)
        (EqdWeakDomain μX l u CX CY₁ CY₂) pa r (l/2) (2*u) := by
      intro P hP
      obtain ⟨p,hp,hs,hDist,hBox⟩ := hP
      exact ⟨p,hp,eqd_smooth_domain_subset_weak μX l u CX CY₁ CY₂ p hp.1 hs.1,hDist,hBox⟩
    refine ⟨hFrame,hSubset,?_⟩
    obtain ⟨C,hC,hRate⟩ := original_joint_smooth_lower_rate μX Phat phat l u CX CY₁ CY₂ W CW q r w hr hq hp hc hb hd hmixed hw hwmeas hboundary hPositive hcurvature hGeneric ξ cmin hξ hfloor
    refine ⟨C,hC,?_⟩
    intro εγ εα hRegime
    obtain ⟨N,hLarge⟩ := hRate εγ εα hRegime
    refine ⟨N,?_⟩
    intro n hn hN
    have hBound := hLarge n hn hN
    let small := fittedUncertaintyClass model γ α (γ Phat) (α Phat (trainingMarginal Phat)) (εγ n) (εα n)
    let large := noShiftLocalModel (eqdUncertaintyClass μX Phat pa q w r l u CX CY₁ CY₂ (εγ n) (εα n))
    have hSub : small ⊆ large := by
      intro PQ hPQ
      apply AEGeneration.EqdWeakClassDraft.smooth_fitted_subset_weak μX Phat pa hpa w
        l u CX CY₁ CY₂ W CW q r hs hb.1 hq hw hwmeas (εγ n) (εα n)
      exact ⟨joint_noShift_model_subset_existing μX l u CX CY₁ CY₂ r pa hPQ.1,hPQ.2⟩
    have hMono : csRiskAt χ ξ ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ n small ≤
        csRiskAt χ ξ ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ n large := by
      simp only [csRiskAt,dif_pos hN]
      exact MainRateComponents.cs_minimax_mono_class χ n hN ξ _ small large hSub
    apply le_trans _ hMono
    simpa only [ite_true,add_comm ((εγ n : ℝ)*(εα n : ℝ)) ((εγ n : ℝ)^2)] using hBound

  dsimp only at hResult ⊢
  have hSlice := joint_slice_class_eq_source l u CX CY₁ CY₂ hb.1
  have hLaws := joint_application_laws_eq_source μX l u CX CY₁ CY₂ (l/4) hb.1
    (eqdAnchorDensity μX Phat l u CX CY₁ CY₂)
  simpa only [hSlice,hLaws] using hResult

/-- For [the source covariate dimension and its slicing condition](hyp:K,hK), [the literal control
support](hyp:S), [its probability reference](hyp:μX), [the anchor law and
density](hyp:Phat,phat), [the anchor density representation](hyp:hp), [the weight](hyp:w), [the
weight and weight-derivative bounds](hyp:W,CW), [the lower and upper density bounds](hyp:l,u),
[the density derivative budgets](hyp:CX,CY₁,CY₂), [the quantile index](hyp:q), [the risk
quantile level](hyp:ξ), [the radius-floor coefficient](hyp:cmin), [an interior quantile
index](hyp:hq), [smooth bounded weight sections](hyp:hw), [joint weight
measurability](hyp:hwmeas), [zero endpoint weights](hyp:hboundary), [the genuine density
derivatives](hyp:hc), [positive anchor density bounds](hyp:hb), [the derivative-budget
conditions](hyp:hd), [the mixed density derivatives](hyp:hmixed), [strict anchor derivative
slack](hyp:hslack), [the uniform-reference slicing nondegeneracy](hyp:hnondeg), [the auxiliary
being nonzero almost everywhere](hyp:hnonzero), [nonzero curvature mass](hyp:hcurvature), [risk
quantile level between one half and one](hyp:hξ), and [a positive floor
coefficient](hyp:hfloor), [the jointly regular source slice framework and full weak-class
minimax lower rate hold at the exact radius l/4 together with the integrated weak-moment
certificate, actual target identity and exact fitted quantile-version equality on each admitted
dense weak domain](goal). The support, reference measure, full weak uncertainty class and all
original sample and radius quantifiers are unchanged; compactness is unnecessary. -/
-- @node: thm:eqd
theorem SourceEqdQuarterWeakApplication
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
    (hnonzero : Assumptions.SourceEqdAlphaNonzeroAE μX phat q w)
    (hcurvature : Assumptions.EqdCurvatureMass μX phat q w)
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hfloor : 0 < cmin) :
    (    let pa := eqdAnchorDensity μX Phat l u CX CY₁ CY₂
    let r := l / 4
    0 < r ∧ r ≤ l / 2 ∧
    let p := anchoredApplicationDensity ((μX.prod intervalReference).prod intervalReference)
      (EqdSmoothDomain l u CX CY₁ CY₂) Phat pa
    let qdens := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let smooth := applicationLawClass ((μX.prod intervalReference).prod intervalReference)
      (sourceJointDensityDomain μX l u CX CY₁ CY₂) pa r (l / 2) (2 * u)
    let model := noShiftLocalModel smooth
    let χ := fun P (_Q : ProbabilityMeasure (S × ℝ)) => Definitions.EqdTarget μX P q w
    ApplicationFramework μX intervalReference intervalReference (sourceJointSliceClass l u CX CY₁ CY₂)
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
              (εγ n) (εα n)))) ∧
    (let pa := eqdAnchorDensity μX Phat l u CX CY₁ CY₂
     ∀ P : {P : ProbabilityMeasure ((S × ℝ) × ℝ) // ∃ p,
       RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p ∧
       EqdJointFamilyBridge.sourceJointDensityDomain μX l u CX CY₁ CY₂ p},
     let ps := applicationDensity ((μX.prod intervalReference).prod intervalReference) EqdContinuousSections P.val
     let γ := eqdQuantileRaw ps q
     let γhat := eqdQuantileRaw pa q
     let αhat := eqdWeakAlphaRaw pa q w
     ∀ H : Set (S × ℝ → ℝ),
       Assumptions.IsDenseFunctionDomain P.val H → γ ∈ H → γhat ∈ H →
       (∀ h ∈ H,∀ᵐ x ∂μX,∃ dh,HasWeakIntervalDerivative (fun t => h (x,t)) dh) →
       (∀ h ∈ H,Integrable (fun z => eqdWeakLinearMap w z h)
          (trainingMarginal P.val : Measure (S × ℝ))) →
       Nonempty (CertifiedIntegratedFunctionDomain P.val (trainingMarginal P.val)
         (eqdWeakLinearMap w) H γ γhat) ∧
       Definitions.EqdTarget μX P.val q w=
         (∫ z,eqdWeakLinearMap w z γ ∂(trainingMarginal P.val : Measure (S × ℝ))) ∧
       ∀ g : S × ℝ → ℝ,
         g=ᵐ[(trainingMarginal P.val : Measure (S × ℝ))](fun z => eqdWeakLinearMap w z γhat) →
         ∀ N : ℕ, ∀ hN : 0 < N, ∀ ζ : ℝ,
         absoluteErrorQuantile (jointSampleLaw P.val (trainingMarginal P.val) N)
           (fun sample => Definitions.DmlEstimator N hN (eqdWeakLinearMap w)
             (fun (o : (S × ℝ) × ℝ) a => (if o.2<a then (1 : ℝ) else 0)-q)
             γhat αhat sample.1 sample.2) (Definitions.EqdTarget μX P.val q w) ζ =
         absoluteErrorQuantile (jointSampleLaw P.val (trainingMarginal P.val) N)
           (fun sample => Definitions.DmlEstimator N hN (evalMomentVersion (eqdWeakLinearMap w) γhat g)
             (fun (o : (S × ℝ) × ℝ) a => (if o.2<a then (1 : ℝ) else 0)-q)
             γhat αhat sample.1 sample.2) (Definitions.EqdTarget μX P.val q w) ζ) := by
  constructor
  · exact (SourceEqdQuarterAE K hK S μX Phat phat hp w W CW l u CX CY₁ CY₂ q ξ cmin
      hq hw hwmeas hboundary hc hb hd hmixed hslack hnondeg hnonzero hcurvature hξ hfloor)
  · dsimp only
    intro P H hDense hTrue hFit hWeak hDefined
    let pa := eqdAnchorDensity μX Phat l u CX CY₁ CY₂
    let ps := applicationDensity ((μX.prod intervalReference).prod intervalReference) EqdContinuousSections P.val
    let γ := eqdQuantileRaw ps q
    let γhat := eqdQuantileRaw pa q
    let αhat := eqdWeakAlphaRaw pa q w
    refine ⟨⟨public_integrated_eqd_domain μX l u CX CY₁ CY₂ W CW q hb.1 hq P w hw hwmeas hboundary
      H γ γhat hDense hTrue hFit hWeak hDefined⟩,?_,?_⟩
    · exact weak_target_framework_agreement μX P.val q w (hDefined γ hTrue)
    · intro g hg N hN ζ
      exact original_fit_quantile_eq_eval_version P.val (trainingMarginal P.val)
        (eqdWeakLinearMap w) (fun (o : (S × ℝ) × ℝ) a => (if o.2<a then (1 : ℝ) else 0)-q)
        γhat αhat g hg N hN (Definitions.EqdTarget μX P.val q w) ζ
end Papers.GeneralFunctional.SourceEqdScopeRepair
