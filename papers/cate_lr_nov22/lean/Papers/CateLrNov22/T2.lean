module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.CrossFitting
public import Papers.CateLrNov22.Helpers.Kernel
public import Papers.CateLrNov22.Helpers.Observation
public import Papers.CateLrNov22.Helpers.Rates
public import Papers.CateLrNov22.Helpers.UpperNuisance
public import Papers.CateLrNov22.Prior.T2
public import Papers.CateLrNov22.Prior.Helpers.Kernel
public import Papers.CateLrNov22.Prior.Helpers.KernelCases
public import Papers.CateLrNov22.Prior.Helpers.RKHSLearners

/-! Current paper statements over the preserved Prior development. -/

public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open StatLean.NonparametricStatistics
open scoped ENNReal BigOperators Topology
noncomputable section

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

-- PRIOR: Papers.CateLrNov22.Prior.lr_rkhs_upper
-- @node: thm:lr-rkhs-upper
/-- For [a population norm exponent](hyp:r), suppose [the covariate dimension is positive](hyp:hd), [the exponent is at least two](hyp:hr), [the RKHS radius is positive](hyp:hR), [there is at least one fold](hyp:hL), [the RKHS is separable with a continuous nonzero kernel](hyp:hk), and [the given Mercer system and sampling and nuisance scales satisfy the polynomial or Gaussian upper-rate conditions](hyp:hcase). Then [a positive constant and a sample-size threshold exist such that, under the unconfoundedness, consistency, overlap, bounded-outcome, uniform-design, measurability, and foldwise nuisance-error conditions, every balanced-fold doubly robust RKHS loss minimizer estimates the projected CATE in L² within that constant times the sum of the sampling scale, the square root of log of eight times the fold count divided by delta over sample size, and the nuisance scale, with probability at least one minus delta minus the nuisance failure probability](goal). -/
theorem Results.lrRkhsUpper {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ] (hd : 1 ≤ d) (r : ℝ≥0∞) (hr : 2 ≤ r) -- @realizes d(positive covariate dimension) -- @realizes r(fixed population norm index at least two including infinity)
    (R co MY : ℝ) (hR : 0 < R) (L : ℕ) (hL : 1 ≤ L) (hk : Assumptions.rkhsSetup H) -- @realizes R(fixed strictly positive Hilbert-ball radius)
    (data : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer (cubeMeasure d) data})
    (p Cl Ci sigma : ℝ) (sc : Prior.Scales)
    (hcase : Prior.assumption_pin_1 data.1 r R p Cl Ci sigma sc) :
    ∃ C : ℝ, 0 < C ∧ ∃ n0 : ℕ, ∀ Ymin Ymax : ℝ, -- @realizes n_0(deterministic sample threshold preceding the failure parameter)
    ∀ (P : Causalean.PO.POSystem.{0,0,0}) (S : Prior.ObservationSystem (P := P) (X := Cube d)),
    ∀ (n : ℕ), n0 ≤ n → 1 ≤ n → ∀ fold : Fin L → Finset (Fin n), Prior.balancedFolds fold → -- @realizes n(positive observational sample size at or above the fixed threshold)
    ∀ input : Prior.NuisanceInput (X := Cube d) fold,
      let rawG := Prior.nuisanceRegression fold input
      let rawM := Prior.nuisancePropensity fold input
      ∀ T : Prior.rkhsDrChoice (H := H) R fold rawG rawM co Ymin Ymax,
      ∀ (eg em delta dn : ℝ),
        Assumptions.unconfoundednessConsistency S → Assumptions.unconfoundednessIndependence S →
        Prior.overlapAt S co → Assumptions.nuisanceErrorIndex r →
        ∀ hEvent : Assumptions.nuisanceErrorEvent S r (Prior.clippedRegression fold rawG Ymin Ymax)
          (Prior.clippedPropensity fold rawM co) eg em dn,
        Assumptions.nuisanceErrorRadii eg em →
        Assumptions.predictionsMeasurable fold rawG rawM →
        Assumptions.learnerMeasurable (cubeMeasure d) (fun s => Prior.kernelL2 (cubeMeasure d) (T.1 s)) →
        Assumptions.lrRkhsUpperOutcomes S Ymin Ymax MY →
        Assumptions.lrRkhsUpperDesign (H := H) (Prior.designLaw S)
          (Prior.kernelL2 (Prior.designLaw S) '' {f : H | ‖f‖ ≤ R}) R →
        Assumptions.pin11 S →
        0 < delta → delta < 1 →
        ENNReal.ofReal (1-delta-dn) ≤ sampleLaw S.P_Z n {s |
          ‖Prior.kernelL2 (cubeMeasure d) (T.1 s)-
            Prior.ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR
              (Prior.candidateTarget (Prior.propensity S,Prior.outcomeRegression S))‖ ≤
            C*(sc.1 n+Real.sqrt (Real.log (8*(L : ℝ)/delta)/n)+sc.2 eg em)} := by
  classical
  obtain ⟨C, hC, n0, hbound⟩ := Prior.lr_rkhs_upper hd r hr R (kernelBound H) co MY
    hR L hL (priorKernelSetup H hk) data p Cl Ci sigma sc hcase
  refine ⟨C, hC, n0, ?_⟩
  intro Ymin Ymax P S n hn hn1 fold hfold input
  dsimp only
  intro T eg em delta dn hcons hind hover hrange hEvent hradii hpred hlearner hy hdesign
    hpin hdelta hdelta1
  let rawG := Prior.nuisanceRegression fold input
  let rawM := Prior.nuisancePropensity fold input
  let E := Classical.choose hEvent
  have hE := Classical.choose_spec hEvent
  have applyPrior (dn' : ℝ) (E' : Set (Sample (Cube d) n))
      (hnuis : Prior.assumption_nuisance_error_2 S r
        (Prior.clippedRegression fold rawG Ymin Ymax)
        (Prior.clippedPropensity fold rawM co) eg em dn' E')
      (hone : L = 1 → dn' = 0) :
      ENNReal.ofReal (1-delta-dn') ≤ sampleLaw S.P_Z n {s |
        ‖Prior.kernelL2 (cubeMeasure d) (T.1 s)-
          Prior.ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR
            (Prior.candidateTarget (Prior.propensity S,Prior.outcomeRegression S))‖ ≤
          C*(sc.1 n+Real.sqrt (Real.log (8*(L : ℝ)/delta)/n)+sc.2 eg em)} := by
    exact hbound Ymin Ymax P S hdesign.1 n hn hn1 fold hfold
      (.inr (rawG, rawM)) T eg em delta dn' E'
      ⟨hr, hfold, hpred.1, hpred.2, hcons, hind, hover, hrange, hnuis, hradii,
        ⟨hone, trivial⟩, hy, hpin, hdelta, hdelta1⟩
  by_cases hdn : dn < 1
  · by_cases hone : L = 1
    · let : IsProbabilityMeasure S.P_Z := (Prior.observation_loss_law S Ymin Ymax MY hy).1
      have hfull := singleFoldNuisanceEvent S fold hfold hone rawG rawM r
        co Ymin Ymax eg em dn E hE hdn
      exact (ENNReal.ofReal_le_ofReal (by linarith only [hE.2.1])).trans
        (applyPrior 0 Set.univ hfull (fun _ => rfl))
    · exact applyPrior dn E hE (fun h => False.elim (hone h))
  · rw [ENNReal.ofReal_eq_zero.mpr (by linarith)]
    exact zero_le

end
end Papers.CateLrNov22
