module

public import Papers.GeneralFunctional.Helpers.ConcreteModels
public import Papers.GeneralFunctional.ApeBoundedApplicationComponents

/-!
# Average policy effect with the actual transported density
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional


/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) Phat phat`)](hyp:hp); [the APE anchor density lower and upper bounds (`Assumptions.ApeAnchorBounded μX phat l u`)](hyp:hbound); [a nondegenerate covariate function family of order ten (`Assumptions.ApeSlicingNondegeneracy μX`)](hyp:hnondeg); [the APE policy interval bijection, smoothness, and Jacobian bounds (`Assumptions.ApePolicyRegularity τ τlower τupper`)](hyp:hpolicy); [failure of the APE policy to equal the identity everywhere on the dose interval (`Assumptions.ApePolicyNonidentity τ`)](hyp:hnotid); [nonvanishing of the original APE auxiliary under the anchor law (`Assumptions.ApeAlphaNonzero Phat phat τ (policyInverse τ)`)](hyp:hnonzero); [the radius identity r = l/2 and the raw marginal bounds l ≤ continuousMass ≤ 2(u+r) for every selected candidate density within that radius of the anchor (`Assumptions.Bk7 μX (anchoredApplicationDensity (continuousReference μX) (fun x => True) Phat phat) Phat (l / 2) l u`)](hyp:h_bk7); [the confidence level lying strictly between one half and one (`Assumptions.ExamplesQuantileLevel ξ`)](hyp:hξ); [positivity of `cmin`](hyp:hfloor). Then [There is a positive APE model radius at most half the density lower bound for which the concrete bounded presentation satisfies the application framework, both policy-inverse identities hold on the unit interval, and the original concrete nonquadratic minimax lower rate holds](goal). -/
theorem Ape {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (τ : ℝ → ℝ) (l u τlower τupper ξ cmin : ℝ)
    (hbound : Assumptions.ApeAnchorBounded μX phat l u)
    (hnondeg : Assumptions.ApeSlicingNondegeneracy μX)
    (hpolicy : Assumptions.ApePolicyRegularity τ τlower τupper)
    (hnotid : Assumptions.ApePolicyNonidentity τ)
    (hnonzero : Assumptions.ApeAlphaNonzero Phat phat τ (policyInverse τ))
    (h_bk7 : Assumptions.Bk7 μX
      (anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat)
      Phat (l / 2) l u)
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
  let r := l/4
  have hr : 0 < r := by dsimp only [r];linarith [hbound.1]
  have hCap : r ≤ l/2 := by dsimp only [r];linarith [hbound.1]
  refine ⟨r,hr,hCap,?_,?_,?_⟩
  · exact ApeBoundedApplication.Application.bounded_ape_application_framework μX Phat phat hp l u r
      hbound hr hpolicy hnotid hnonzero 0
  · exact ApeBoundedApplication.Policy.original_inverse_conjunct hpolicy
  · exact ApeBoundedApplication.Rate.actual_lower_rate_original_selector μX Phat phat hp l u r
      hbound hr hpolicy hnotid hnonzero hnondeg h_bk7 ξ cmin hξ hfloor

end Papers.GeneralFunctional
