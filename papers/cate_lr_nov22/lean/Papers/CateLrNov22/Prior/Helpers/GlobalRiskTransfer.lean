module
public import Papers.CateLrNov22.Prior.Helpers.Experiments

/-! Fixed-reference to supplied-reference minimax risk transfer. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal
noncomputable section

/-- For [the nuisance-control exponent r](hyp:r), if [the fixed reference
belongs to the reference family](hyp:href), [the local minimax risk at that
reference is at most the global risk over the family for procedures supplied
with the reference, using the same projected loss and other parameters](goal). -/
lemma local_minimax_le_sa_global {d n : ℕ} (gamma : ℝ) (r : ℝ≥0∞)
    (c eg em : ℝ) (C : Set (Candidate (Cube d)))
    (ref : Candidate (Cube d)) (href : ref ∈ C)
    (proj : MetricProjection (cubeMeasure d)) :
    local_minimax_risk n gamma r c eg em ref proj ≤
      sa_global_risk n gamma r c eg em C proj := by
  apply le_iInf
  intro T
  let Tref : Procedure d n := ⟨T.1 ref, T.2 ref⟩
  apply (iInf_le_of_le Tref ?_)
  apply iSup_le
  intro z
  exact le_iSup_of_le ref (le_iSup_of_le href (le_iSup_of_le z le_rfl))

end
end Papers.CateLrNov22.Prior
