module
public import Papers.GeneralFunctional.T11
public import Papers.GeneralFunctional.T14
public import Papers.GeneralFunctional.Case1FeasibilityComponents

@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.ExampleWitnessComponents

/-- For a [covariate reference](hyp:μX), an [anchor law](hyp:Phat), [its raw density](hyp:phat), a [law-indexed density selector](hyp:p), and [lower and upper bounds](hyp:l,u), assume [the original almost-everywhere anchor bounds](hyp:hb) and [exact selector agreement at the anchor](hyp:hAnchor). [The complete candidate-marginal bookkeeping condition holds at radius l/2](goal). An essential-supremum density error at most l/2 bounds both binary cells on a common full-measure set; summing them bounds the candidate covariate-treatment density. -/
lemma bk7_of_anchor_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X)
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool))
    (phat : (X × ℝ) × Bool → ℝ)
    (p : ProbabilityMeasure ((X × ℝ) × Bool) → (X × ℝ) × Bool → ℝ)
    (l u : ℝ) (hb : Assumptions.ApeAnchorBounded μX phat l u)
    (hAnchor : p Phat = phat) :
    Assumptions.Bk7 μX p Phat (l / 2) l u := by
  refine ⟨rfl, ?_⟩
  intro P hDist
  rw [hAnchor] at hDist
  have hDiff := Case1FeasibilityComponents.ae_abs_of_top_bound
    ((μX.prod intervalReference).prod (Measure.count : Measure Bool))
    (fun o => p P o - phat o) (l / 2) (half_pos hb.1).le hDist
  have hBox : ∀ᵐ o ∂(μX.prod intervalReference).prod (Measure.count : Measure Bool),
      l / 2 ≤ p P o ∧ p P o ≤ u + l / 2 := by
    filter_upwards [hb.2.2, hDiff] with o ho hd
    constructor <;> linarith [(abs_le.mp hd).1, (abs_le.mp hd).2, ho.1, ho.2]
  have hCells := (Measure.ae_ae_of_ae_prod hBox).mono
    fun z hz => Measure.ae_count_iff.mp hz
  filter_upwards [hCells] with z hz
  dsimp only [continuousMass]
  constructor <;> linarith [(hz false).1, (hz true).1, (hz false).2, (hz true).2]


/-- For [a probability covariate reference](hyp:μX), an [anchor law and density](hyp:Phat,phat) with [density representation](hyp:hp), fix a [policy](hyp:τ), [joint density bounds](hyp:l,u), [policy derivative bounds](hyp:τlower,τupper), and [quantile and tolerance-floor parameters](hyp:ξ,cmin). Under [anchor bounds](hyp:hbound), [covariate nondegeneracy](hyp:hnondeg), [policy regularity](hyp:hpolicy), [nonidentity](hyp:hnotid), [nonzero auxiliary norm](hyp:hnonzero), [quantile range](hyp:hξ), and [positive tolerance floor](hyp:hfloor), [a positive local radius supplies the APE application framework, policy-inverse identities and full mixed-product minimax lower rate](goal). The radius is at most l/2; one positive rate constant precedes all admissible nuisance-error sequences. The bookkeeping condition follows from the anchor bounds and is not a separate premise. -/
theorem ApeWithDerivedBookkeeping {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (τ : ℝ → ℝ) (l u τlower τupper ξ cmin : ℝ)
    (hbound : Assumptions.ApeAnchorBounded μX phat l u)
    (hnondeg : Assumptions.ApeSlicingNondegeneracy μX)
    (hpolicy : Assumptions.ApePolicyRegularity τ τlower τupper)
    (hnotid : Assumptions.ApePolicyNonidentity τ)
    (hnonzero : Assumptions.ApeAlphaNonzero Phat phat τ (policyInverse τ))
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hfloor : 0 < cmin) :
    ∃ r : ℝ, 0 < r ∧ r ≤ l / 2 ∧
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
  have hBk : Assumptions.Bk7 μX
      (anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat)
      Phat (l / 2) l u :=
    bk7_of_anchor_bounds μX Phat phat
      (anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat)
      l u hbound (by simp [anchoredApplicationDensity])
  exact Papers.GeneralFunctional.Ape μX Phat phat hp τ l u τlower τupper ξ cmin
    hbound hnondeg hpolicy hnotid hnonzero hBk hξ hfloor


/-- For a [covariate reference](hyp:μX) and a [raw joint anchor density](hyp:phat), [existence of anchor density bounds](goal) means that one positive lower bound and one finite upper bound satisfy the complete almost-everywhere APE anchor condition. Both bounds are chosen together before defining the local candidate model. -/
-- @node: ass:pin-37
def ApeAnchorBoundsExist {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (phat : (X × ℝ) × Bool → ℝ) : Prop :=
  ∃ l u : ℝ, Assumptions.ApeAnchorBounded μX phat l u

/-- For [a probability covariate reference](hyp:μX), an [anchor law and density](hyp:Phat,phat) with [density representation](hyp:hp), fix a [policy](hyp:τ), [policy derivative bounds](hyp:τlower,τupper), and [quantile and tolerance-floor parameters](hyp:ξ,cmin). Assume [existence of joint density bounds](hyp:hbound), [covariate nondegeneracy](hyp:hnondeg), [policy regularity](hyp:hpolicy), [nonidentity](hyp:hnotid), [nonzero auxiliary norm](hyp:hnonzero), [quantile range](hyp:hξ), and [positive tolerance floor](hyp:hfloor). [One pair of density bounds and a positive local radius supplies the complete APE framework, policy-inverse identities and original minimax lower rate](goal). The same chosen bounds control the candidate neighborhood and the derived bookkeeping certificate; the rate constant is chosen before all error sequences and large sample sizes. -/
theorem ApeFromExistentialBounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (τ : ℝ → ℝ) (τlower τupper ξ cmin : ℝ)
    (hbound : ApeAnchorBoundsExist μX phat)
    (hnondeg : Assumptions.ApeSlicingNondegeneracy μX)
    (hpolicy : Assumptions.ApePolicyRegularity τ τlower τupper)
    (hnotid : Assumptions.ApePolicyNonidentity τ)
    (hnonzero : Assumptions.ApeAlphaNonzero Phat phat τ (policyInverse τ))
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hfloor : 0 < cmin) :
    ∃ l u : ℝ, Assumptions.ApeAnchorBounded μX phat l u ∧
    ∃ r : ℝ, 0 < r ∧ r ≤ l / 2 ∧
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
  exact ⟨l, u, hb, ApeWithDerivedBookkeeping μX Phat phat hp τ l u
    τlower τupper ξ cmin hb hnondeg hpolicy hnotid hnonzero hξ hfloor⟩

/-- For [an anchor law](hyp:Phat) and [its raw joint density](hyp:phat), [existence of an overlap margin](goal) means that one real margin strictly between zero and one half satisfies the full LOD overlap conjunction almost everywhere under the same covariate marginal. The same margin bounds the propensity and both outcome arm means. -/
-- @node: ass:lod-overlap
def LodOverlapExists {X : Type*} [MeasurableSpace X]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool))
    (phat : (X × Bool) × Bool → ℝ) : Prop :=
  ∃ η : ℝ, Assumptions.LodOverlap Phat phat η

/-- For [a positive cube dimension](hyp:K,hK), an [anchor law and density](hyp:Phat,phat), [density bounds](hyp:l,u), and a [tolerance-floor constant](hyp:cmin), assume [the original anchor density condition](hyp:hb), [existence of one overlap margin](hyp:hoverlap), [nonzero log-odds curvature](hyp:hnonzero), [covariate nondegeneracy](hyp:hnondeg), and [a positive tolerance floor](hyp:hfloor). [A positive local radius supplies the original LOD framework and complete expected-absolute-error minimax lower rate](goal). The original quadratic, mixed-product and inverse-square-root sample terms remain unchanged, with one positive constant before all admissible error sequences and sufficiently large sample sizes. The overlap witness is selected once and used in the original theorem. -/
-- @node: thm:lod
theorem LodFromExistentialOverlap (K : ℕ) (hK : 1 ≤ K)
    (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (phat : (AteCube K × Bool) × Bool → ℝ)
    (l u cmin : ℝ)
    (hb : Assumptions.LodAnchorDensity (ateCubeReference K) Phat phat l u)
    (hoverlap : LodOverlapExists Phat phat)
    (hnonzero : Assumptions.LodNondegeneracy Phat phat)
    (hnondeg : Assumptions.LodCovariateNondegeneracy K) (hfloor : 0 < cmin) :
    ∃ r : ℝ, 0 < r ∧ r ≤ l / 2 ∧
    let p := binaryPresentation (ateCubeReference K) Phat phat
    let q := applicationDensity ((ateCubeReference K).prod (Measure.count : Measure Bool))
      (fun _ => True)
    let laws := binaryLocalLaws (ateCubeReference K) phat r l u
    let model := noShiftLocalModel laws
    let γ := fun P => Definitions.selectedGamma lodGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (AteCube K × Bool)) =>
      Definitions.LodTarget (ateCubeReference K) P
    ApplicationFramework (ateCubeReference K) (Measure.count : Measure Bool)
      (Measure.count : Measure Bool) (binarySliceClass l u) model Phat (trainingMarginal Phat)
      p q lodGammaSlice binaryAlphaSlice armContrastMap lodScore χ true ∧
    ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα → ∃ n₀ : ℕ,
      ∀ n ≥ n₀, 0 < n →
        ENNReal.ofReal (C * ((εγ n : ℝ) ^ 2 + (εγ n : ℝ) * (εα n : ℝ) + (Real.sqrt n)⁻¹)) ≤
        ⨅ f : {f : (Fin n → ((AteCube K × Bool) × Bool)) → ℝ // Measurable f},
          ⨆ P : {P : ProbabilityMeasure ((AteCube K × Bool) × Bool) |
            (P, trainingMarginal P) ∈ fittedUncertaintyClass model γ α
              (γ Phat) (α Phat (trainingMarginal Phat)) (εγ n) (εα n)},
            ∫⁻ sample, ENNReal.ofReal |f.val sample - Definitions.LodTarget (ateCubeReference
              K) P.val|
              ∂Measure.pi (fun _ : Fin n => (P.val : Measure _)) := by
  obtain ⟨η, hη⟩ := hoverlap
  exact Papers.GeneralFunctional.Lod K hK Phat phat l u η cmin
    hb hη hnonzero hnondeg hfloor

end Papers.GeneralFunctional.ExampleWitnessComponents

#print axioms Papers.GeneralFunctional.ExampleWitnessComponents.bk7_of_anchor_bounds
#print axioms Papers.GeneralFunctional.ExampleWitnessComponents.ApeWithDerivedBookkeeping
#print axioms Papers.GeneralFunctional.ExampleWitnessComponents.ApeAnchorBoundsExist
#print axioms Papers.GeneralFunctional.ExampleWitnessComponents.ApeFromExistentialBounds
#print axioms Papers.GeneralFunctional.ExampleWitnessComponents.LodOverlapExists
#print axioms Papers.GeneralFunctional.ExampleWitnessComponents.LodFromExistentialOverlap
