module
public import Papers.CateLrNov22.Prior.Helpers.Experiments
public import Papers.CateLrNov22.Prior.Helpers.Observation

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

@[expose] public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
/-- For [a propensity clipping level](hyp:c), [a reference propensity and pair
of outcome regressions](hyp:ref), and [an observation](hyp:z), the [clipped reference
score](goal) is the doubly robust pseudo-outcome using regressions clipped to the
unit interval and propensity clipped between the clipping level and its complement. -/
def clippedReferenceScore {d : ℕ} (c : ℝ) (ref : Candidate (Cube d)) (z : Observation (Cube d)) : ℝ :=
  dr_pseudo_outcome z (fun a x => clipProbability (ref.2 a x))
    (inducedWeight (fun x => min (max (ref.1 x) c) (1-c)))
/-- For [a propensity clipping level](hyp:c), [a reference nuisance pair](hyp:ref),
[a sample](hyp:s), and [a candidate treatment-effect function](hyp:theta), the
[reference loss](goal) is the sample average of squared differences between the
clipped reference scores and the candidate's values at the observed covariates. -/
def referenceLoss {d n : ℕ} (c : ℝ) (ref : Candidate (Cube d)) (s : Sample (Cube d) n)
    (theta : Cube d → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, (clippedReferenceScore c ref (s i)-theta (s i).1)^2
/-- [The sample-dependent rule that returns the projected reference target when
the regression error radius is at most the threshold, and otherwise uses the
reference procedure, is measurable](goal). -/
lemma switchProcedure_measurable (n : ℕ) (eg threshold : ℝ)
    (proj : L2 (cubeMeasure d) → L2 (cubeMeasure d)) (T : ReferenceProcedure d n)
    (ref : Candidate (Cube d)) :
    Measurable (fun s => if eg ≤ threshold then proj (candidateTarget ref) else T.1 ref s) := by
  by_cases h : eg ≤ threshold
  · simpa only [if_pos h] using
      (measurable_const : Measurable (fun _ : Sample (Cube d) n => proj (candidateTarget ref)))
  · simpa only [if_neg h] using T.2 ref
/-- For [a sample size](hyp:n), [a regression error radius](hyp:eg), [a switching
threshold](hyp:threshold), [a target projection](hyp:proj), and [a reference
procedure](hyp:T), the [switching procedure](goal) returns the projected reference
target when the error radius is at most the threshold and otherwise applies the
reference procedure to the reference nuisance pair and sample. -/
def switchProcedure (n : ℕ) (eg threshold : ℝ)
    (proj : L2 (cubeMeasure d) → L2 (cubeMeasure d)) (T : ReferenceProcedure d n) : ReferenceProcedure d n :=
  ⟨fun ref s => if eg ≤ threshold then proj (candidateTarget ref) else T.1 ref s,
    switchProcedure_measurable n eg threshold proj T⟩
/-- For [sample folds](hyp:fold), [fold-specific outcome regressions](hyp:rawG),
[fold-specific propensity estimates](hyp:rawM), [a propensity clipping level](hyp:co),
[lower and upper outcome clipping bounds](hyp:Ymin,Ymax), [a sample](hyp:s), and
[an observation index](hyp:i), the [fold pseudo-outcome](goal) sums the doubly robust
pseudo-outcome over all folds containing that observation, using each fold's
clipped regressions and inverse weights from its clipped propensity. -/
def foldPseudoOutcomes {X : Type*} [MeasurableSpace X] {n L : ℕ}
    (fold : Fin L → Finset (Fin n)) (rawG : FoldRegression (X := X) fold)
    (rawM : FoldPropensity (X := X) fold) (co Ymin Ymax : ℝ)
    (s : Sample X n) (i : Fin n) : ℝ :=
  ∑ k, if i ∈ fold k then dr_pseudo_outcome (s i)
    (clippedRegression fold rawG Ymin Ymax s k) (inducedWeight (clippedPropensity fold rawM co s k)) else 0

end
end Papers.CateLrNov22.Prior
