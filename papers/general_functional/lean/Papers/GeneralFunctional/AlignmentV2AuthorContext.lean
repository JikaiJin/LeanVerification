import Papers.GeneralFunctional.AnchoringWitnessComponents
import Papers.GeneralFunctional.AEScopeSourceComponents
import Papers.GeneralFunctional.TargetDomainSourceComponents
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.CurrentAlignmentAuthorContext


/-- Use [measurability of the fitted regression](hyp:hγhat), [measurability of the fitted auxiliary](hyp:hαhat), [the nonnegative regression and auxiliary error radii](hyp:εγ,εα). [Every common anchor satisfying the density-ratio and both fitted-accuracy conditions gives the half-radius class inclusion and the corresponding minimax quantile comparison at every sample count and every level in (0,1)](goal). -/
-- @node: lem:anchoring
theorem anchoring_every_eligible_anchor {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (model subclass : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ)
    (γhat αhat : Z → ℝ) (hγhat : Measurable γhat) (hαhat : Measurable αhat)
    (εγ εα : ℝ≥0) (B : ℝ) :
    ∀ (Phat : ProbabilityMeasure (Z × W)) (Qhat : ProbabilityMeasure Z),
      Assumptions.AnchoringDensityRatio model subclass Phat B →
      Assumptions.AnchoringAccuracy model γ α Phat Qhat γhat αhat εγ εα B →
      ((subclass ∩ fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat)
        (εγ / 2) (εα / 2)) ⊆
        (subclass ∩ fittedUncertaintyClass model γ α γhat αhat εγ εα)) ∧
      ∀ (N : ℕ) (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1),
        AllSampleRiskComponents.CsMinimaxRiskAllSamples (Definitions.CsTargetFunctional m₁ γ)
          N ξ hξ (subclass ∩ fittedUncertaintyClass model γ α γhat αhat εγ εα) ≥
        AllSampleRiskComponents.CsMinimaxRiskAllSamples (Definitions.CsTargetFunctional m₁ γ)
          N ξ hξ (subclass ∩ fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat)
            (εγ / 2) (εα / 2)) := by
  intro Phat Qhat hRatio hAccuracy
  constructor
  · exact AnchoringWitnessComponents.anchor_half_class_subset model subclass γ α
      Phat Qhat γhat αhat hγhat hαhat εγ εα B hRatio hAccuracy
  · intro N ξ hξ
    exact AnchoringWitnessComponents.AnchoringAllSamplesAtAnchor model subclass γ α m₁
      Phat Qhat γhat αhat hγhat hαhat εγ εα B hRatio hAccuracy N ξ hξ


-- keep: Currently unused saved-checkpoint/API compatibility endpoint constructed_alternative_intrinsic_target in AlignmentV2AuthorContext; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Use [the fixed covariate law equalling uniform cube reference](hyp:hU), [measurability of the fitted propensity](hyp:hmg), [measurability of both fitted outcome regressions](hyp:hgg), [the common positive fitted propensity and outcome margin](hyp:hb), [the nonnegative propensity and regression radii](hyp:εm,εg), [the original small-radius conditions for the paired hard alternatives](hyp:hs), [the propensity error radius strictly below the fitted margin](hyp:hstrict), [positivity of the dyadic partition exponent](hyp:hr), [the measurable disjoint covering paired-partition conditions](hyp:hB). [For the actual paired-bump hard alternative, the integral of its law-based arm-regression contrast equals its marked ATE target under the fixed cube reference; the extra strict-margin condition is imposed only on this constructed family](goal). -/
theorem constructed_alternative_intrinsic_target {K : ℕ}
    (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ)
    (hmg : Measurable mhat) (hgg : ∀ d, Measurable (ghat d))
    (c : ℝ) (hb : Assumptions.EstimatorMargin mhat ghat c)
    (εm εg : ℝ≥0) (hs : Assumptions.AteAlternativeRadiiSmall εm εg c)
    (hstrict : (εm : ℝ) < c)
    (r : ℕ) (hr : 0 < r)
    (B : Fin (2^(r-1)) × Bool → Set (AteCube K)) (hB : Definitions.IsPairedPartition B)
    (signs : Fin (2^(r-1)) → Bool) :
    let A := MarkedAteAlternativeSourceReview.pairedAlternative K PX hU mhat ghat hmg hgg
      c hb εm εg hs r hr B hB signs
    (∫ x, TargetDomainSourceRepairs.actualArmRegression A.law true x -
      TargetDomainSourceRepairs.actualArmRegression A.law false x ∂(PX : Measure _)) = A.target := by
  let Δ := Definitions.AtePairedBump r hr B hB signs
  let mg := Definitions.AteAlternatives mhat ghat εm εg Δ
  have hvalid := (AteFeasibilityComponents.ate_alternatives_feasible PX mhat ghat hmg hgg
    c hb εm εg hs r hr B hB signs).1
  have hOverlap : ∀ᵐ x ∂(PX : Measure (AteCube K)), 0 < mg.1 x ∧ mg.1 x < 1 := by
    apply Filter.Eventually.of_forall
    intro x
    have hsq := PairedBumpComponents.bump_square_one
      (show 0 < 2^(r-1) by positivity) B hB signs x
    change Δ x ^ 2 = 1 at hsq
    have habs : |Δ x| ≤ 1 := by
      nlinarith [sq_abs (Δ x), abs_nonneg (Δ x)]
    have hd := abs_le.mp habs
    have hbase := hb.2.2.1 x
    have he : (0 : ℝ) ≤ εm := εm.2
    change 0 < mhat x + (εm : ℝ)*Δ x ∧ mhat x + (εm : ℝ)*Δ x < 1
    constructor <;> nlinarith
  exact TargetDomainSourceRepairs.actual_binary_candidate_target PX mg.1 mg.2 hvalid hOverlap

end Papers.GeneralFunctional.CurrentAlignmentAuthorContext
