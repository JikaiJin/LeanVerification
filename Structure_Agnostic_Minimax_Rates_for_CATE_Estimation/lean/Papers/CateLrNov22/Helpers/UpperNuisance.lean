module
public import Papers.CateLrNov22.Helpers.CrossFitting
public import Papers.CateLrNov22.Prior.Helpers.ObservationConsequences

/-! One balanced fold has an empty training complement and deterministic nuisance errors. -/

public section

namespace Papers.CateLrNov22
open MeasureTheory Prior
open scoped ENNReal

-- @node: singleFoldNuisanceEvent
/-- For [a population norm exponent](hyp:r), if [the evaluation folds are balanced](hyp:hfold), [there is exactly one fold](hyp:hL), [the clipped regression and propensity errors obey the Lʳ nuisance bounds on an event with failure probability at most dn](hyp:hE), and [dn is less than one](hyp:hdn), then [the same nuisance bounds hold on the entire sample space with zero failure probability](goal). -/
lemma singleFoldNuisanceEvent {P : Causalean.PO.POSystem.{0, 0, 0}}
    {X : Type} [MeasurableSpace X] (S : Prior.ObservationSystem (P := P) (X := X))
    {n L : ℕ} (fold : Fin L → Finset (Fin n)) (hfold : Prior.balancedFolds fold)
    (hL : L = 1) (rawG : Prior.FoldRegression (X := X) fold)
    (rawM : Prior.FoldPropensity (X := X) fold) (r : ℝ≥0∞)
    (co Ymin Ymax eg em dn : ℝ) (E : Set (Sample X n))
    [IsProbabilityMeasure S.P_Z]
    (hE : Prior.assumption_nuisance_error_2 S r
      (Prior.clippedRegression fold rawG Ymin Ymax)
      (Prior.clippedPropensity fold rawM co) eg em dn E) (hdn : dn < 1) :
    Prior.assumption_nuisance_error_2 S r
      (Prior.clippedRegression fold rawG Ymin Ymax)
      (Prior.clippedPropensity fold rawM co) eg em 0 Set.univ := by
  classical
  have hpos : 0 < sampleLaw S.P_Z n E :=
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr hdn)).trans_le hE.2.2.2.1
  obtain ⟨s0, hs0⟩ := nonempty_of_measure_ne_zero hpos.ne'
  have hmem (k : Fin L) (i : Fin n) : i ∈ fold k := by
    obtain ⟨j, hj, _⟩ := hfold.2.2.1 i
    have hjk : j = k := Fin.ext (by omega)
    simpa only [hjk] using hj
  have htrain (k : Fin L) (s : Sample X n) :
      (fun i : {i : Fin n // i ∉ fold k} => s i.1) =
      (fun i : {i : Fin n // i ∉ fold k} => s0 i.1) := by
    funext i
    exact False.elim (i.2 (hmem k i.1))
  let : IsProbabilityMeasure (sampleLaw S.P_Z n) := by
    unfold sampleLaw Prior.sampleLaw
    infer_instance
  refine ⟨MeasurableSet.univ, le_rfl, zero_le_one, ?_, ?_⟩
  · simp only [sub_zero, ENNReal.ofReal_one, measure_univ, le_refl]
  · intro s _
    simpa only [Prior.clippedRegression, Prior.clippedPropensity, htrain] using
      hE.2.2.2.2 s0 hs0

end Papers.CateLrNov22
