module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.CrossFitting
public import Papers.CateLrNov22.Helpers.LinearWhitening
public import Papers.CateLrNov22.Helpers.Observation
public import Papers.CateLrNov22.Prior.Helpers.BLPLearners
public import Papers.CateLrNov22.Prior.Helpers.BLPUpperBound

/-! Current paper statements over the preserved Prior development. -/

public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open scoped ENNReal BigOperators Topology
noncomputable section

-- PRIOR: Papers.CateLrNov22.Prior.blp_upper_bound
-- @node: prop:lr-blp-upper
/-- With [at least one fold](hyp:hL), [there is a positive constant such that, for measurable finite-dimensional features with exponent at least two, positive-definite second moments, sub-Gaussian tails, and the directional Orlicz-norm identity, every measurable least-squares fit to balanced-fold doubly robust pseudo-outcomes has BLP coefficient error at most that constant times the sum of the square root of feature dimension plus log of eight times the fold count divided by delta, all divided by sample size, and the BLP product modulus with propensity radius em, regression radius twice eg divided by the overlap bound, and caps one and twice the outcome bound divided by the overlap bound, with probability at least one minus delta minus the nuisance failure probability, under the unconfoundedness, consistency, overlap, bounded-outcome, nuisance-error, and measurability conditions and the stated dimension-plus-log sample-size requirement](goal). -/
theorem Results.lrBlpUpper (L : ℕ) (hL : 1 ≤ L) (K2 co MY : ℝ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (P : Causalean.PO.POSystem.{0,0,0}) (X : Type) [MeasurableSpace X]
      (S : Prior.ObservationSystem (P := P) (X := X)) (k : ℕ) (eta : X → Euclid k)
      (Ymin Ymax : ℝ) (r : ℝ≥0∞), Measurable eta → 2 ≤ r →
      linearClass (Prior.designLaw S) eta → Assumptions.etaTails (Prior.designLaw S) eta K2 →
      (∀ u : Euclid k, Assumptions.pin16 (Prior.designLaw S) ⟨2,Or.inr rfl⟩
        (fun x => inner ℝ u (whitenedFeature (Prior.designLaw S) eta x))) →
    ∀ (n : ℕ), 1 ≤ n → ∀ (fold : Fin L → Finset (Fin n)), Prior.balancedFolds fold →
    ∀ input : Prior.NuisanceInput (X := X) fold,
      let rawG := Prior.nuisanceRegression fold input
      let rawM := Prior.nuisancePropensity fold input
      ∀ choice : {v : Sample X n → Euclid k // Measurable v ∧ ∀ s beta,
        Prior.leastSquaresLoss eta (Prior.foldPseudoOutcomes fold rawG rawM co Ymin Ymax) s (v s) ≤
        Prior.leastSquaresLoss eta (Prior.foldPseudoOutcomes fold rawG rawM co Ymin Ymax) s beta},
      ∀ (eg em delta dn : ℝ),
        Assumptions.unconfoundednessConsistency S → Assumptions.unconfoundednessIndependence S →
        Prior.overlapAt S co → Assumptions.nuisanceErrorIndex r →
        ∀ hEvent : Assumptions.nuisanceErrorEvent S r (Prior.clippedRegression fold rawG Ymin Ymax)
          (Prior.clippedPropensity fold rawM co) eg em dn,
        Assumptions.nuisanceErrorRadii eg em → Assumptions.predictionsMeasurable fold rawG rawM →
        Assumptions.learnerMeasurable (Prior.designLaw S)
          (fun s => ∑ j, (choice.1 s) j • Prior.featureL2 (Prior.designLaw S) eta j) →
        Assumptions.lrBlpUpperOutcomes S Ymin Ymax MY → Assumptions.overlapKnown co →
        Assumptions.bk1 MY → Assumptions.pin11 S →
        0 < delta → delta < 1 → C*(k+Real.log (8*(L : ℝ)/delta)) ≤ n →
        ENNReal.ofReal (1-delta-dn) ≤ sampleLaw S.P_Z n {s |
          ENNReal.ofReal (Prior.coefficientNorm (Prior.designLaw S) eta
            (choice.1 s-(Prior.blp (Prior.designLaw S) eta
              (Prior.candidateTargetGeneral (Prior.designLaw S) (Prior.outcomeRegression S))).1)) ≤
          ENNReal.ofReal C*(ENNReal.ofReal (Real.sqrt ((k+Real.log (8*(L : ℝ)/delta))/n)) +
            blpProduct (Prior.designLaw S) eta r em (2*eg/co) 1 (2*MY/co))} := by
  classical
  obtain ⟨C, hC, hupper⟩ := Prior.blp_upper_bound L hL K2 co MY
  refine ⟨C, hC, ?_⟩
  intro P X _ S k eta Ymin Ymax r heta hr hlinear htail hpin16
    n hn fold hfold input
  dsimp only
  intro choice eg em delta dn hcons hind hov hrindex hEvent hradii hpred hlearner
    hout hco hMY hpin11 hd hd1 hnlarge
  by_cases hzero : 1 - delta - dn ≤ 0
  · rw [ENNReal.ofReal_eq_zero.mpr hzero]
    exact bot_le
  obtain ⟨E, hE⟩ := hEvent
  let rawG := Prior.nuisanceRegression fold input
  let rawM := Prior.nuisancePropensity fold input
  obtain ⟨hQ, hlaw, hinterval⟩ := Prior.observation_loss_law S Ymin Ymax MY hout
  let : IsProbabilityMeasure S.P_Z := hQ
  let : IsProbabilityMeasure (sampleLaw S.P_Z n) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => S.P_Z)))
  have hready : ∃ dn' : ℝ, ∃ E' : Set (Sample X n), dn' ≤ dn ∧
      Prior.assumption_nuisance_error_2 S r
        (Prior.clippedRegression fold rawG Ymin Ymax)
        (Prior.clippedPropensity fold rawM co) eg em dn' E' ∧
      (L = 1 → dn' = 0) := by
    by_cases hsingle : L = 1
    · have hEpos : 0 < sampleLaw S.P_Z n E :=
        lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by linarith)) hE.2.2.2.1
      obtain ⟨s0, hs0⟩ := nonempty_of_measure_ne_zero (ne_of_gt hEpos)
      have hmem (j : Fin L) (i : Fin n) : i ∈ fold j := by
        obtain ⟨j', hj', _⟩ := hfold.2.2.1 i
        have hj : j' = j := Fin.ext (by omega)
        simpa only [hj] using hj'
      have htrain (s : Sample X n) (j : Fin L) :
          (fun i : {i : Fin n // i ∉ fold j} => s i.1) =
          (fun i : {i : Fin n // i ∉ fold j} => s0 i.1) := by
        funext i
        exact (i.2 (hmem j i.1)).elim
      have hG (s : Sample X n) :
          Prior.clippedRegression fold rawG Ymin Ymax s =
          Prior.clippedRegression fold rawG Ymin Ymax s0 := by
        funext j a x
        unfold Prior.clippedRegression
        rw [htrain s j]
      have hM (s : Sample X n) :
          Prior.clippedPropensity fold rawM co s =
          Prior.clippedPropensity fold rawM co s0 := by
        funext j x
        unfold Prior.clippedPropensity
        rw [htrain s j]
      refine ⟨0, Set.univ, hE.2.1, ?_, fun _ => rfl⟩
      refine ⟨MeasurableSet.univ, le_rfl, by norm_num, by simp, ?_⟩
      intro s _
      simpa only [hG s, hM s] using hE.2.2.2.2 s0 hs0
    · exact ⟨dn, E, le_rfl, hE, fun h => (hsingle h).elim⟩
  obtain ⟨dn', E', hdn, hnuis, hsingle⟩ := hready
  -- The fitted-input representation preserves the supplied prediction maps exactly.
  let input' : Prior.NuisanceInput (X := X) fold := Sum.inr (rawG, rawM)
  have hcond : Prior.upperObservationConditions S r fold input'
      co Ymin Ymax MY eg em delta dn' E' := by
    exact ⟨hr, hfold, hpred.1, hpred.2, hcons, hind, hov, hrindex,
      hnuis, hradii, ⟨hsingle, trivial⟩, hout, hpin11, hd, hd1⟩
  have hpin : Prior.assumption_pin_16 (Prior.designLaw S) eta := by
    intro u hu
    simpa [Assumptions.pin16, orliczNorms, whitenedFeature, sq_abs] using (hpin16 u).2
  have hbound := hupper P X S k eta Ymin Ymax r heta hr hlinear.moments.2
    (linearClass_whitened_isotropy (Prior.designLaw S) eta hlinear) htail hpin
    n fold input' choice eg em delta dn' E' hcond hMY hnlarge
  exact (ENNReal.ofReal_le_ofReal (by linarith : 1-delta-dn ≤ 1-delta-dn')).trans hbound

end
end Papers.CateLrNov22
