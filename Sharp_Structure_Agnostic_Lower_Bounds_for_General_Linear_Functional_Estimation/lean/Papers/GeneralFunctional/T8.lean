module

public import Papers.GeneralFunctional.Helpers.ConcreteModels
public import Papers.GeneralFunctional.AteConcreteApplicationComponents

/-!
# ATE application on a nonuniform candidate covariate law
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional


/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (binaryReference μX) Phat phat`)](hyp:hp); [the positive ATE overlap constant below one half (`Assumptions.AteConstant c`)](hyp:hc); [overlap bounds for the anchor propensity and both outcome regressions (`Assumptions.AteAnchorOverlap (binaryPropensity phat) (binaryArmMean phat) c`)](hyp:hoverlap); [the positive lower and finite upper anchor covariate-density bounds (`Assumptions.AteAnchorMarginalBounds (binaryCovariateMass phat) lX uX`)](hyp:hmarginal); [a probability covariate reference with a nondegenerate function family of order ten (`Assumptions.AteSlicingNondegeneracy μX`)](hyp:hnondeg); [the confidence level lying strictly between one half and one (`Assumptions.ExamplesQuantileLevel ξ`)](hyp:hξ); [positivity of `cmin`](hyp:hfloor). Then [There is a positive ATE model radius at most the minimum of half the joint-density lower bound and the stated overlap-marginal cap for which the original binary presentation satisfies the application framework and the concrete nonquadratic minimax lower rate](goal). -/
theorem Ate {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat)
    (c lX uX ξ cmin : ℝ)
    (hc : Assumptions.AteConstant c)
    (hoverlap : Assumptions.AteAnchorOverlap (binaryPropensity phat) (binaryArmMean phat) c)
    (hmarginal : Assumptions.AteAnchorMarginalBounds (binaryCovariateMass phat) lX uX)
    (hnondeg : Assumptions.AteSlicingNondegeneracy μX)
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
  dsimp only
  let l := lX*c^2
  have hl : 0 < l := mul_pos hmarginal.1 (sq_pos_of_pos hc.1)
  let b := min (l/2) (c*lX/24)
  have hb : 0 < b := lt_min (half_pos hl) (div_pos (mul_pos hc.1 hmarginal.1) (by norm_num))
  refine ⟨b/2,half_pos hb,half_le_self hb.le,?_⟩
  exact AteConcreteApplicationComponents.concrete_binary_application_and_lower_rate μX Phat phat hp
    c lX uX (b/2) ξ cmin hc hoverlap hmarginal (half_pos hb) hnondeg hξ hfloor

end Papers.GeneralFunctional
