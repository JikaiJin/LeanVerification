module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.CrossFitting
public import Papers.CateLrNov22.Helpers.Kernel
public import Papers.CateLrNov22.Helpers.Observation
public import Papers.CateLrNov22.Helpers.Rates
public import Papers.CateLrNov22.Prior.Helpers.RKHSLearners
public import Papers.CateLrNov22.Prior.Helpers.CrossFitMaster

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

-- PRIOR: Papers.CateLrNov22.Prior.master
-- @node: lem:master
/-- For [a positive RKHS radius](hyp:hR) and [at least one fold](hyp:hL), [there is a positive critical-radius constant depending only on the radius, kernel bound, overlap bound, outcome bound, and fold count, and a positive error constant for each admissible RKHS, such that under uniform cube design, unconfoundedness, consistency, bounded outcomes, known overlap, balanced folds, and measurable predictions and learner, every cross-fitted RKHS loss minimizer has squared L² error from the projected CATE bounded by the error constant times the squared confidence-adjusted critical radius plus the fold-size-weighted sum of absolute population integrals of the product of weight error, regression error, and estimation error, with probability at least one minus delta for every delta strictly between zero and one](goal). -/
lemma Results.master (R kappa co MY : ℝ) (hR : 0 < R) (L : ℕ) (hL : 1 ≤ L) :
    ∃ C0 : ℝ, 0 < C0 ∧ -- @realizes C_0(positive constant chosen using only L R kappa co MY, before the dimension and kernel carrier)
    ∀ (d : ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ] (hd : 1 ≤ d)
      (hk : Assumptions.rkhsSetup H), kernelBound H = kappa →
    ∃ C : ℝ, 0 < C ∧
    ∀ (data : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer (cubeMeasure d) data}),
    ∀ Ymin Ymax : ℝ,
    ∀ (P : Causalean.PO.POSystem.{0,0,0}) (S : Prior.ObservationSystem (P := P) (X := Cube d)),
      Prior.designLaw S = cubeMeasure d → Prior.overlapAt S co →
      Assumptions.unconfoundednessConsistency S → Assumptions.unconfoundednessIndependence S →
      Assumptions.pin11 S → Assumptions.outcomeBounded S Ymin Ymax MY → Assumptions.overlapKnown co →
    ∀ (n : ℕ), 2*L ≤ n → ∀ fold : Fin L → Finset (Fin n), Prior.balancedFolds fold →
    ∀ (rawG : Prior.FoldRegression (X := Cube d) fold) (rawM : Prior.FoldPropensity (X := Cube d) fold),
      Assumptions.predictionsMeasurable fold rawG rawM →
    ∀ T : Prior.rkhsDrChoice (H := H) R fold rawG rawM co Ymin Ymax,
      Assumptions.learnerMeasurable (cubeMeasure d) (fun s => Prior.kernelL2 (cubeMeasure d) (T.1 s)) →
    ∀ delta : ℝ, 0 < delta → delta < 1 →
      let center := Prior.ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR
        (Prior.candidateTarget (Prior.propensity S,Prior.outcomeRegression S))
      ENNReal.ofReal (1-delta) ≤ sampleLaw S.P_Z n {s |
        let f := Prior.kernelL2 (cubeMeasure d) (T.1 s)-center
        ‖f‖^2 ≤ C*(Prior.critical_radius data.1.1 R C0 L n delta).2^2 +
          C*∑ k, ((fold k).card : ℝ)/n * |∫ dx,
            (Prior.inducedWeight (Prior.clippedPropensity fold rawM co s k) dx.1 dx.2 -
              Prior.trueWeight S dx.1 dx.2) *
            (Prior.clippedRegression fold rawG Ymin Ymax s k dx.1 dx.2-
              Prior.outcomeRegression S dx.1 dx.2)*f dx.2 ∂Prior.treatmentDesignLaw S|} := by
  obtain ⟨C0, C, hC0, hC, hmaster⟩ := Prior.master R kappa co MY hR L hL
  refine ⟨C0, hC0, ?_⟩
  intro d H _ _ _ _ hd hk hkappa
  refine ⟨C, hC, ?_⟩
  intro data Ymin Ymax P S hPX ho hc hi hpin hy hknown n hn fold hfold
    rawG rawM hpred T hlearner delta hdelta hdelta1
  subst kappa
  exact hmaster Ymin Ymax d H hd (priorKernelSetup H hk) data P S
    hPX ho hc hi hpin hy n hn fold hfold rawG rawM hpred.1 hpred.2 T
    delta hdelta hdelta1

end
end Papers.CateLrNov22
