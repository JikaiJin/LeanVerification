module
public import Papers.CateLrNov22.Prior.Helpers.FeatureGeometry
public import Papers.CateLrNov22.Prior.Helpers.BLPProductBounds
public import Papers.CateLrNov22.Prior.Helpers.ProductLower
public import Papers.CateLrNov22.Prior.Helpers.ObservationConsequences
public import Papers.CateLrNov22.Prior.Helpers.BLPLearners
public import Papers.CateLrNov22.Prior.Helpers.BLPWhitenedNormal
public import Papers.CateLrNov22.Prior.Helpers.BLPUpperBound
public import Papers.CateLrNov22.Prior.Helpers.BLPScoreMean
public import Papers.CateLrNov22.Prior.Helpers.BLPScoreCalibration
public import Papers.CateLrNov22.Prior.Helpers.BLPProjectionMoments
public import Papers.CateLrNov22.Prior.Helpers.BLPTanhLower
public import Papers.CateLrNov22.Prior.Helpers.VectorBernstein
public import Papers.CateLrNov22.Prior.Helpers.HypercubeProbability

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

/-- With [at least one fold](hyp:hL), [four BLP conclusions hold: under the
observation, positive definite covariance, whitened isotropy, directional subgaussian
bounds and their exponential-integral formula,
least squares on cross-fitted doubly robust outcomes has coefficient error bounded
with probability at least one minus the estimation and nuisance failure
probabilities by a constant times the square-root dimension-and-confidence term
plus the BLP product functional; under measurable covariance and second-moment
assumptions, local minimax risk is at least one quarter of that functional at half
radii and caps c/4 and c/8; for population exponent strictly above two, the product
functional is at most the product of radii times the largest directional norm of
the whitened features at conjugate exponent r/(r − 2), or one for infinite r;
and under the BLP sampling assumptions, local minimax risk is at least a positive
constant times the smaller of the regression radius and the square root of feature
dimension over sample size for sufficiently large samples and small positive
regression radius](goal). -/
theorem lr_blp (L : ℕ) (hL : 1 ≤ L) (K2 co MY : ℝ) :
    (∃ C : ℝ, 0 < C ∧
      ∀ (P : Causalean.PO.POSystem.{0,0,0})
        (X : Type) [MeasurableSpace X] (S : ObservationSystem (P := P) (X := X))
        (k : ℕ) (eta : X → Euclid k) (Ymin Ymax : ℝ) (r : ℝ≥0∞),
        Measurable eta → 2 ≤ r → assumption_lr_blp_feature_covariance (designLaw S) eta →
        assumption_eta_tails_isotropy (designLaw S) eta →
        assumption_eta_tails_subgaussian (designLaw S) eta K2 →
        assumption_pin_16 (designLaw S) eta →
      ∀ (n : ℕ) (fold : Fin L → Finset (Fin n)) (input : NuisanceInput (X := X) fold),
      let rawG := nuisanceRegression fold input
      let rawM := nuisancePropensity fold input
      ∀ choice : {v : Sample X n → Euclid k // Measurable v ∧ ∀ s beta,
        leastSquaresLoss eta (foldPseudoOutcomes fold rawG rawM co Ymin Ymax) s (v s) ≤
        leastSquaresLoss eta (foldPseudoOutcomes fold rawG rawM co Ymin Ymax) s beta},
      ∀ (eg em delta deltaNuis : ℝ) (E : Set (Sample X n)),
        upperObservationConditions S r fold input co Ymin Ymax MY eg em delta deltaNuis E →
        assumption_bk_1 MY → C*(k+Real.log (8*(L : ℝ)/delta)) ≤ n →
        ENNReal.ofReal (1-delta-deltaNuis) ≤ sampleLaw S.P_Z n {s |
          ENNReal.ofReal (coefficientNorm (designLaw S) eta
            (choice.1 s-(blp (designLaw S) eta (candidateTargetGeneral (designLaw S) (outcomeRegression S))).1)) ≤
          ENNReal.ofReal C*(ENNReal.ofReal (Real.sqrt ((k+Real.log (8*(L : ℝ)/delta))/n)) +
            blp_product (designLaw S) eta r em (2*eg/co) 1 (2*MY/co))}) ∧
    (∀ (d k : ℕ), 1 ≤ d → ∀ eta : Cube d → Euclid k, Measurable eta →
      assumption_lr_blp_feature_covariance (cubeMeasure d) eta →
      assumption_lr_blp_second_moments (cubeMeasure d) eta →
      ∀ (r : ℝ≥0∞), 2 ≤ r → ∀ (c gamma eg em : ℝ),
      0 < c → c < 1/4 → 0 < gamma → gamma < 1/2 → 0 ≤ eg → 0 ≤ em →
      ∀ n : ℕ, 1 ≤ n → (1/4 : ℝ≥0∞)*blp_product (cubeMeasure d) eta r (em/2) (eg/2) (c/4) (c/8) ≤
        local_minimax_risk n gamma r c eg em (constantPair (Cube d)) (featureProjection (cubeMeasure d) eta)) ∧
    (∀ (X : Type) [MeasurableSpace X] (PX : Measure X) [IsProbabilityMeasure PX]
      (k : ℕ) (eta : X → Euclid k), Measurable eta → assumption_lr_blp_feature_covariance PX eta →
      ∀ (r : ℝ≥0∞), 2 < r → ∀ eg em Mm Mg : ℝ,
      0 ≤ eg → 0 ≤ em → 0 < Mm → 0 < Mg →
      blp_product PX eta r em eg Mm Mg ≤ ENNReal.ofReal (eg*em) *
        ⨆ a : {a : Euclid k // ‖a‖ = 1},
          eLpNorm (fun x => inner ℝ a.1 (whitenedFeature PX eta x)) (if r = ⊤ then 1 else r/(r-2)) PX) ∧
    (∀ (r : ℝ≥0∞), 2 ≤ r → ∀ c gamma Kbar : ℝ,
      0 < c → c < 1/4 → 0 < gamma → gamma < 1/2 →
      ∃ cGamma eps0 n0 : ℝ, 0 < cGamma ∧ 0 < eps0 ∧ 0 < n0 ∧
      ∀ (d k : ℕ), 1 ≤ d → ∀ eta : Cube d → Euclid k, Measurable eta →
        assumption_lr_blp_feature_covariance (cubeMeasure d) eta →
        assumption_pin_3 (cubeMeasure d) eta r K2 Kbar →
      ∀ n : ℕ, 1 ≤ n → n0*k ≤ n → ∀ eg em : ℝ,
        0 < eg → eg ≤ eps0 → 0 ≤ em →
        ENNReal.ofReal (cGamma*min eg (Real.sqrt (k/(n : ℝ)))) ≤
          local_minimax_risk n gamma r c eg em (constantPair (Cube d)) (featureProjection (cubeMeasure d) eta)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact blp_upper_bound L hL K2 co MY
  · intro d k hd eta heta hcov hmom r hr c gamma eg em hc hc1 hg hg1 heg hem n hn
    exact blp_nuisance_lower hd eta heta hcov hmom r hr c gamma eg em
      hc hc1 hg hg1 heg hem n hn
  · intro X _ PX _ k eta heta hcov r hr eg em Mm Mg heg hem hMm hMg
    exact blp_product_holder PX eta heta hcov r hr eg em Mm Mg hem
  · intro r hr c gamma Kbar hc hc1 hg hg1
    exact blp_sampling_lower K2 r hr c gamma Kbar hc hc1 hg hg1

end
end Papers.CateLrNov22.Prior
