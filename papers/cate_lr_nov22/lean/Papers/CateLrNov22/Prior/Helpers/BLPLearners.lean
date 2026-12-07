module
public import Papers.CateLrNov22.Prior.Helpers.Features
public import Papers.CateLrNov22.Prior.Helpers.LearnerLoss
public import Causalean.Mathlib.MeasureTheory.CompactArgminSelection
public import Causalean.Mathlib.Analysis.MoorePenrose
public import Causalean.ML.Linear.ClosedForm

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

@[expose] public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators Matrix
noncomputable section
attribute [local instance] Classical.propDecidable
/-- For [features eta](hyp:eta), [clipping level c](hyp:c), [sample size n](hyp:n), and
[a coefficient selector T depending on the reference and sample](hyp:T), [BLP admissibility](goal) requires
[measurability in the sample for every reference](step:1) and [global least-squares minimality for every measurable reference,
using its clipped reference score as the response](step:2). -/
def referenceBLPAdmissible {d k : ℕ} (eta : Cube d → Euclid k) (c : ℝ) (n : ℕ)
    (T : Candidate (Cube d) → Sample (Cube d) n → Euclid k) : Prop :=
  (∀ ref, Measurable (T ref)) ∧ ∀ ref, measurablePair ref → ∀ s beta,
    leastSquaresLoss eta (fun s i => clippedReferenceScore c ref (s i)) s (T ref s) ≤
      leastSquaresLoss eta (fun s i => clippedReferenceScore c ref (s i)) s beta
/-- If [T is an admissible BLP coefficient selector](hyp:hT), then [the linear combination of the feature functions
with coefficients selected by T is measurable in the sample for each fixed reference](goal). -/
lemma referenceBLP_measurable {d k : ℕ} (eta : Cube d → Euclid k) (c : ℝ) (n : ℕ)
    (T : Candidate (Cube d) → Sample (Cube d) n → Euclid k)
    (hT : referenceBLPAdmissible eta c n T) (ref : Candidate (Cube d)) :
    Measurable (fun s => ∑ j : Fin k, T ref s j • featureL2 (cubeMeasure d) eta j) := by
  have hlin : Continuous (fun v : Euclid k =>
      ∑ j : Fin k, v j • featureL2 (cubeMeasure d) eta j) := by fun_prop
  exact hlin.measurable.comp (hT.1 ref)
/-- Given [features eta](hyp:eta), [clipping level c](hyp:c), [sample size n](hyp:n),
[a coefficient selector T](hyp:T), and [its BLP admissibility](hyp:hT), the [reference BLP procedure](goal)
returns the linear combination of the feature functions with the selected coefficients. -/
def referenceBLP {d k : ℕ} (eta : Cube d → Euclid k) (c : ℝ) (n : ℕ)
    (T : Candidate (Cube d) → Sample (Cube d) n → Euclid k)
    (hT : referenceBLPAdmissible eta c n T) : ReferenceProcedure d n :=
  ⟨fun ref s => ∑ j : Fin k, T ref s j • featureL2 (cubeMeasure d) eta j,
    referenceBLP_measurable eta c n T hT⟩
/-- If [the objective is jointly measurable](hyp:hf), [continuous in the Euclidean action for each input](hyp:hc),
and [attains a global minimum for every input](hyp:hmin), then [there exists a measurable choice of a global minimizer for every input](goal). -/
lemma blp_measurable_global_minimizer {A : Type*} [MeasurableSpace A]
    [StandardBorelSpace A] {k : ℕ} (f : A × Euclid k → ℝ) (hf : Measurable f)
    (hc : ∀ a, Continuous (fun v => f (a, v)))
    (hmin : ∀ a, ∃ v, ∀ w, f (a, v) ≤ f (a, w)) :
    ∃ T : A → Euclid k, Measurable T ∧ ∀ a w, f (a, T a) ≤ f (a, w) := by
  classical
  have hBall (j : ℕ) : ∃ pi : A → Euclid k, Measurable pi ∧
      ∀ a, pi a ∈ Metric.closedBall 0 ((j : ℝ)+1) ∧
        ∀ w ∈ Metric.closedBall 0 ((j : ℝ)+1), f (a, pi a) ≤ f (a, w) := by
    have hselector := Causalean.Mathlib.MeasureTheory.borelMeasurable_compact_argmin_selector
      (Metric.closedBall (0 : Euclid k) ((j : ℝ)+1)) (isCompact_closedBall _ _)
      (show (Metric.closedBall (0 : Euclid k) ((j : ℝ)+1)).Nonempty from
        ⟨0, by simp only [Metric.mem_closedBall, dist_self]; positivity⟩) f
    have hspace : WithLp.measurableSpace 2 (Fin k → ℝ) = instMeasurableSpaceEuclid k := by
      exact @BorelSpace.measurable_eq (Euclid k) _
        (WithLp.measurableSpace 2 (Fin k → ℝ)) inferInstance
    rw [hspace] at hselector
    exact hselector hf (fun a => (hc a).continuousOn)
  choose pi hpim hpi using hBall
  have hValue (j : ℕ) : Measurable (fun a => f (a, pi j a)) := by
    fun_prop
  let p : ℕ → A → Prop := fun j a => ∀ l : ℕ, f (a, pi j a) ≤ f (a, pi l a)
  have hp (j : ℕ) : MeasurableSet {a | p j a} := by
    change MeasurableSet {a | ∀ l : ℕ, f (a, pi j a) ≤ f (a, pi l a)}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun l => measurableSet_le (hValue j) (hValue l))
  have hex (a : A) : ∃ j, p j a := by
    obtain ⟨v, hv⟩ := hmin a
    obtain ⟨j, hj⟩ := exists_nat_ge ‖v‖
    refine ⟨j, ?_⟩
    intro l
    have hvBall : v ∈ Metric.closedBall 0 ((j : ℝ)+1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith
    exact ((hpi j a).2 v hvBall).trans (hv (pi l a))
  refine ⟨fun a => pi (Nat.find (hex a)) a, Measurable.find hpim hp hex, ?_⟩
  intro a w
  obtain ⟨j, hj⟩ := exists_nat_ge ‖w‖
  have hwBall : w ∈ Metric.closedBall 0 ((j : ℝ)+1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  exact ((Nat.find_spec (hex a)) j).trans ((hpi j a).2 w hwBall)

/-- [For any features, sample responses, and sample, the least-squares loss attains a global minimum over coefficient vectors](goal). -/
lemma blp_leastSquares_attains {d k n : ℕ} (eta : Cube d → Euclid k)
    (outcomes : Sample (Cube d) n → Fin n → ℝ) (s : Sample (Cube d) n) :
    ∃ v, ∀ w, leastSquaresLoss eta outcomes s v ≤ leastSquaresLoss eta outcomes s w := by
  classical
  let D : Matrix (Fin n) (Fin k) ℝ := fun i j => eta (s i).1 j
  let B := Causalean.Mathlib.Analysis.moorePenroseInverse D
  have hMP := Causalean.Mathlib.Analysis.moorePenroseInverse_spec D
  have hAdj : D.transpose * (D * B) = D.transpose := by
    calc
      _ = D.transpose * (D * B).transpose :=
        congrArg (fun M => D.transpose * M) hMP.2.2.1.symm
      _ = ((D * B) * D).transpose := (Matrix.transpose_mul (D * B) D).symm
      _ = D.transpose := congrArg Matrix.transpose hMP.1
  have hNE : (D.transpose * D) *ᵥ (B *ᵥ outcomes s) = D.transpose *ᵥ outcomes s := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hAdj]
  refine ⟨WithLp.toLp 2 (B *ᵥ outcomes s), ?_⟩
  intro w
  have hMin := Causalean.ML.ols_is_squaredLoss_ERM_of_normalEq D (outcomes s)
    (B *ᵥ outcomes s) hNE (fun j => w j)
  simpa only [leastSquaresLoss, Causalean.ML.olsObjective, Matrix.mulVec, dotProduct,
    PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    D, PiLp.toLp_apply] using hMin

/-- If [the reference propensity and arm regressions are measurable](hyp:href), then
[the clipped reference score is measurable as a function of the observation](goal). -/
@[fun_prop] lemma clippedReferenceScore_measurable {d : ℕ} (c : ℝ)
    (ref : Candidate (Cube d)) (href : measurablePair ref) :
    Measurable (clippedReferenceScore c ref) := by
  rcases href with ⟨hm, hg⟩
  have hgJoint : Measurable (Function.uncurry ref.2) :=
    measurable_from_prod_countable_right (fun a => hg a)
  have hbit (a b : ℝ) : Measurable (fun z : Observation (Cube d) =>
      if z.2.1 then a else b) :=
    (measurable_of_countable (fun t : Bool => if t then a else b)).comp
      measurable_snd.fst
  unfold clippedReferenceScore dr_pseudo_outcome inducedWeight clipProbability
  fun_prop

/-- If [the features are measurable](hyp:heta), then [there exists a coefficient selector that is measurable
in the sample for every reference and globally minimizes least-squares loss with the clipped reference score
for every measurable reference](goal). -/
lemma suppliedBLP_exists {d k : ℕ} (eta : Cube d → Euclid k) (heta : Measurable eta)
    (c : ℝ) (n : ℕ) :
    ∃ T : Candidate (Cube d) → Sample (Cube d) n → Euclid k,
      (∀ ref, Measurable (T ref)) ∧ ∀ ref, measurablePair ref → ∀ s beta,
        leastSquaresLoss eta (fun s i => clippedReferenceScore c ref (s i)) s (T ref s) ≤
        leastSquaresLoss eta (fun s i => clippedReferenceScore c ref (s i)) s beta := by
  let : PolishSpace unitInterval := isClosed_Icc.polishSpace
  have hselect (ref : Candidate (Cube d)) :
      ∃ T : Sample (Cube d) n → Euclid k, Measurable T ∧
        (measurablePair ref → ∀ s beta,
          leastSquaresLoss eta (fun s i => clippedReferenceScore c ref (s i)) s (T s) ≤
          leastSquaresLoss eta (fun s i => clippedReferenceScore c ref (s i)) s beta) := by
    by_cases href : measurablePair ref
    · let f : Sample (Cube d) n × Euclid k → ℝ := fun p =>
        leastSquaresLoss eta (fun s i => clippedReferenceScore c ref (s i)) p.1 p.2
      have hf : Measurable f := by
        unfold f leastSquaresLoss
        fun_prop
      have hc (s : Sample (Cube d) n) : Continuous (fun v => f (s, v)) := by
        dsimp only [f, leastSquaresLoss]
        fun_prop
      obtain ⟨T, hTm, hT⟩ := blp_measurable_global_minimizer f hf hc
        (blp_leastSquares_attains eta _)
      exact ⟨T, hTm, fun _ => hT⟩
    · exact ⟨fun _ => 0, measurable_const, fun h => (href h).elim⟩
  choose T hTm hT using hselect
  exact ⟨T, hTm, hT⟩
/-- For [features eta](hyp:eta) that are [measurable](hyp:heta), [clipping level c](hyp:c), and
[sample size n](hyp:n), the [chosen BLP coefficient selector](goal) is a measurable least-squares selector
for the clipped reference score, whose existence is guaranteed for these inputs. -/
def suppliedBLPCoefficients {d k : ℕ} (eta : Cube d → Euclid k) (heta : Measurable eta)
    (c : ℝ) (n : ℕ) := Classical.choose (suppliedBLP_exists eta heta c n)
/-- If [the features are measurable](hyp:heta), then [the linear combination of the feature functions using the chosen
BLP coefficients is measurable in the sample for every fixed reference](goal). -/
lemma suppliedBLP_measurable {d k : ℕ} (eta : Cube d → Euclid k) (heta : Measurable eta)
    (c : ℝ) (n : ℕ) (ref : Candidate (Cube d)) :
    Measurable (fun s => ∑ j : Fin k,
      suppliedBLPCoefficients eta heta c n ref s j • featureL2 (cubeMeasure d) eta j) := by
  apply referenceBLP_measurable eta c n (suppliedBLPCoefficients eta heta c n)
  exact Classical.choose_spec (suppliedBLP_exists eta heta c n)
/-- For [features eta](hyp:eta) that are [measurable](hyp:heta), [clipping level c](hyp:c), and
[sample size n](hyp:n), the [reference-aware estimator that fits the clipped doubly robust
reference score by least squares and returns the resulting linear combination of the feature
functions in population L²](goal) is measurable in the sample for every fixed reference. -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
def suppliedBLPDR {d k : ℕ} (eta : Cube d → Euclid k) (heta : Measurable eta)
    (c : ℝ) (n : ℕ) : ReferenceProcedure d n :=
  ⟨fun ref s => ∑ j : Fin k,
    suppliedBLPCoefficients eta heta c n ref s j • featureL2 (cubeMeasure d) eta j,
    suppliedBLP_measurable eta heta c n⟩
end
end Papers.CateLrNov22.Prior
