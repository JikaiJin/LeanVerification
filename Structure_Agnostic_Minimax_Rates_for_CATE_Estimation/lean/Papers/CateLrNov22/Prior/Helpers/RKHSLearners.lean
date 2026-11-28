module
public import Papers.CateLrNov22.Prior.Helpers.KernelCases
public import Papers.CateLrNov22.Prior.Helpers.LearnerLoss
public import Papers.CateLrNov22.Prior.Helpers.RKHSFiniteMinimizer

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
variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H X ℝ]
/-- For [an RKHS radius](hyp:R), [a collection of sample folds](hyp:fold),
[fold-specific outcome regression fits](hyp:rawG), [fold-specific propensity fits](hyp:rawM),
and [propensity clipping and lower and upper outcome clipping levels](hyp:co,Ymin,Ymax),
[the class of doubly robust RKHS learners](goal) consists of measurable functions of the sample
that always lie in the ball and minimize the cross-fitted squared loss over that ball. -/
def rkhsDrChoice {n L : ℕ} (R : ℝ) (fold : Fin L → Finset (Fin n))
    (rawG : FoldRegression (X := X) fold) (rawM : FoldPropensity (X := X) fold) (co Ymin Ymax : ℝ) : Type _ :=
  {T : Sample X n → H // @Measurable _ _ inferInstance (borel H) T ∧
    ∀ s, ‖T s‖ ≤ R ∧ ∀ theta : H, ‖theta‖ ≤ R →
      crossFitLoss fold rawG rawM co Ymin Ymax s (fun x => T s x) ≤
        crossFitLoss fold rawG rawM co Ymin Ymax s (fun x => theta x)}
variable {d : ℕ} [RKHS ℝ H (Cube d) ℝ]
/-- Under [the separable RKHS setup with continuous kernel and its exact diagonal bound](hyp:hk),
[the map sending an RKHS function to its population L2 equivalence class is continuous](goal). -/
@[fun_prop] lemma kernelL2_continuous (kappa : ℝ) (hk : assumption_rkhs_setup H kappa) :
    Continuous (kernelL2 (H := H) (cubeMeasure d)) := by
  let A : H →L[ℝ] L2 (cubeMeasure d) :=
    ((kernelL2_linear H kappa hk).mk' _).mkContinuous kappa
      (kernelL2_norm_le H kappa hk)
  exact A.continuous

/-- Under [the separable RKHS setup with continuous kernel and its exact diagonal bound](hyp:hk),
with [a positive ball radius](hyp:hR) and [a positive propensity clipping level](hyp:hc)
[below one quarter](hyp:hc1), [there exists a learner for every reference pair, measurable
in the sample for each pair, that for every measurable reference pair always lies in the ball
and minimizes empirical reference loss over the ball](goal). -/
lemma suppliedDR_exists (kappa R c : ℝ) (hk : assumption_rkhs_setup H kappa) (hR : 0 < R)
    (hc : 0 < c) (hc1 : c < 1/4) (n : ℕ) :
    ∃ T : Candidate (Cube d) → Sample (Cube d) n → H,
      (∀ ref, @Measurable _ _ inferInstance (borel H) (T ref)) ∧
      ∀ ref, measurablePair ref → ∀ s, ‖T ref s‖ ≤ R ∧
        ∀ theta : H, ‖theta‖ ≤ R → referenceLoss c ref s (fun x => T ref s x) ≤
          referenceLoss c ref s (fun x => theta x) := by
  classical
  have hselect (ref : Candidate (Cube d)) :
      ∃ T : Sample (Cube d) n → H,
        @Measurable _ _ inferInstance (borel H) T ∧
        (measurablePair ref → ∀ s, ‖T s‖ ≤ R ∧ ∀ theta : H, ‖theta‖ ≤ R →
          referenceLoss c ref s (fun x => T s x) ≤ referenceLoss c ref s (fun x => theta x)) := by
    by_cases href : measurablePair ref
    · obtain ⟨T, hTm, hT⟩ := referenceLoss_measurable_selection kappa R c hk hR ref href
      exact ⟨T, hTm, fun _ => hT⟩
    · exact ⟨fun _ => 0, measurable_const, fun h => (href h).elim⟩
  choose T hTm hT using hselect
  exact ⟨T, hTm, hT⟩
/-- For [a kernel diagonal bound, RKHS radius, and propensity clipping level](hyp:kappa,R,c)
satisfying [the separable continuous-kernel RKHS setup](hyp:hk), [positive radius](hyp:hR),
[positive clipping level](hyp:hc), and [clipping below one quarter](hyp:hc1), and
[a sample size](hyp:n), [the selected reference learner](goal) assigns each reference pair
a sample-measurable RKHS estimator that minimizes reference loss over the ball whenever
the reference pair is measurable. -/
def suppliedDRFunction (kappa R c : ℝ) (hk : assumption_rkhs_setup H kappa) (hR : 0 < R)
    (hc : 0 < c) (hc1 : c < 1/4) (n : ℕ) : Candidate (Cube d) → Sample (Cube d) n → H :=
  Classical.choose (suppliedDR_exists kappa R c hk hR hc hc1 n)
/-- Under [the separable RKHS setup with continuous kernel and its exact diagonal bound](hyp:hk),
with [a positive ball radius](hyp:hR) and [a positive clipping level](hyp:hc)
[below one quarter](hyp:hc1), [the selected learner's population L2 output is measurable
in the sample for every reference pair](goal). -/
lemma suppliedDR_measurable (kappa R c : ℝ) (hk : assumption_rkhs_setup H kappa) (hR : 0 < R)
    (hc : 0 < c) (hc1 : c < 1/4) (n : ℕ) (ref : Candidate (Cube d)) :
    Measurable (fun s => kernelL2 (cubeMeasure d) (suppliedDRFunction kappa R c hk hR hc hc1 n ref s)) := by
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  have hT := (Classical.choose_spec (suppliedDR_exists kappa R c hk hR hc hc1 n)).1 ref
  exact (kernelL2_continuous kappa hk).measurable.comp hT
-- keep: Retain the measurable reference-procedure adapter of the proved supplied learner; this preserves its reusable public output interface.
/-- For [a kernel diagonal bound, RKHS radius, and clipping level](hyp:kappa,R,c)
satisfying [the separable continuous-kernel RKHS setup](hyp:hk), [positive radius](hyp:hR),
[positive clipping](hyp:hc), and [clipping below one quarter](hyp:hc1), and
[a sample size](hyp:n), [the reference procedure](goal) returns the population L2
version of the selected RKHS reference-loss minimizer, together with its sample measurability. -/
def suppliedDR (kappa R c : ℝ) (hk : assumption_rkhs_setup H kappa) (hR : 0 < R)
    (hc : 0 < c) (hc1 : c < 1/4) (n : ℕ) : ReferenceProcedure d n :=
  ⟨fun ref s => kernelL2 (cubeMeasure d) (suppliedDRFunction kappa R c hk hR hc hc1 n ref s),
    suppliedDR_measurable kappa R c hk hR hc hc1 n⟩
/-- For [an RKHS radius and clipping level](hyp:R,c), [a sample size](hyp:n), and
[a learner taking a reference pair and sample to an RKHS function](hyp:T),
[reference-learner admissibility](goal) requires [sample measurability for every reference pair](step:1)
and [for every measurable reference pair and every sample, membership in the ball and
empirical reference loss no greater than that of any function in the ball](step:2). -/
def assumption_pin_owner_1 (R c : ℝ) (n : ℕ)
    (T : Candidate (Cube d) → Sample (Cube d) n → H) : Prop :=
  (∀ ref, @Measurable _ _ inferInstance (borel H) (T ref)) ∧
  ∀ ref, measurablePair ref → ∀ s, ‖T ref s‖ ≤ R ∧
    ∀ theta : H, ‖theta‖ ≤ R → referenceLoss c ref s (fun x => T ref s x) ≤
      referenceLoss c ref s (fun x => theta x)
/-- For [an RKHS-valued learner indexed by the reference pair and sample](hyp:T)
that [is sample-measurable and minimizes reference loss in the ball for measurable reference pairs](hyp:hT),
under [the separable RKHS setup with continuous kernel and its exact diagonal bound](hyp:hk),
[the learner's population L2 output is measurable in the sample for each reference pair](goal). -/
lemma referenceDR_measurable (R c : ℝ) (n : ℕ)
    (T : Candidate (Cube d) → Sample (Cube d) n → H)
    (hT : assumption_pin_owner_1 R c n T)
    (kappa : ℝ) (hk : assumption_rkhs_setup H kappa) (ref : Candidate (Cube d)) :
    Measurable (fun s => kernelL2 (cubeMeasure d) (T ref s)) := by
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  exact (kernelL2_continuous kappa hk).measurable.comp (hT.1 ref)
/-- For [an RKHS radius and clipping level](hyp:R,c), [a sample size](hyp:n), and
[an RKHS-valued learner indexed by reference pair and sample](hyp:T) satisfying
[reference-learner admissibility](hyp:hT), with [a kernel diagonal bound](hyp:kappa)
satisfying [the separable continuous-kernel RKHS setup](hyp:hk),
[the reference procedure](goal) returns that learner's population L2 output with its sample measurability. -/
def referenceDR (R c : ℝ) (n : ℕ)
    (T : Candidate (Cube d) → Sample (Cube d) n → H)
    (hT : assumption_pin_owner_1 R c n T) (kappa : ℝ) (hk : assumption_rkhs_setup H kappa) :
    ReferenceProcedure d n :=
  ⟨fun ref s => kernelL2 (cubeMeasure d) (T ref s), referenceDR_measurable R c n T hT kappa hk⟩
/-- For [an Lr exponent](hyp:r), [an RKHS radius, overlap constant, confidence level,
threshold multiplier, and kernel diagonal bound](hyp:R,c,gamma,c0,kappa), with
[the separable continuous-kernel RKHS setup](hyp:hk), [positive radius](hyp:hR),
[positive overlap](hyp:hc) [below one quarter](hyp:hc1),
[a class of reference pairs](hyp:C), and [sampling and nuisance scales](hyp:sc),
[the RKHS minimax conclusion](goal) asserts comparison constants and an error threshold with
[a positive lower comparison constant](step:1), [a positive upper comparison constant](step:2),
[a positive error threshold](step:3), and [a sample-size threshold beyond which, for all positive
sample sizes and nonnegative error radii below the error threshold, global minimax risk for
the RKHS ball lies between the two constants times the smaller of the regression radius and
the sum of sampling and nuisance scales, and every admissible reference learner attains the
upper bound after switching, and also without switching when the regression radius is at
least the threshold multiplier times the sampling scale](step:4). -/
def rkhsMinimaxConclusion (r : ℝ≥0∞) (R c gamma c0 kappa : ℝ)
    (hk : assumption_rkhs_setup H kappa) (hR : 0 < R) (hc : 0 < c) (hc1 : c < 1/4)
    (C : Set (Candidate (Cube d))) (sc : Scales) : Prop :=
  ∃ a b eps0 : ℝ, 0 < a ∧ 0 < b ∧ 0 < eps0 ∧ ∃ n0 : ℕ,
  ∀ n : ℕ, n0 ≤ n → 1 ≤ n → ∀ eg em : ℝ, 0 ≤ eg → eg ≤ eps0 → 0 ≤ em → em ≤ eps0 →
    let proj := ballProjection H kappa R hk hR
    let scale := min eg (sc.1 n + sc.2 eg em)
    ENNReal.ofReal (a*scale) ≤ sa_global_risk n gamma r c eg em C proj ∧
    sa_global_risk n gamma r c eg em C proj ≤ ENNReal.ofReal (b*scale) ∧
    (∀ (T : Candidate (Cube d) → Sample (Cube d) n → H)
      (hT : assumption_pin_owner_1 R c n T),
      procedureRisk n gamma r c eg em C proj
        (switchProcedure n eg (sc.1 n+sc.2 eg em) proj (referenceDR R c n T hT kappa hk)) ≤
          ENNReal.ofReal (b*scale) ∧
      (c0*sc.1 n ≤ eg → procedureRisk n gamma r c eg em C proj
        (referenceDR R c n T hT kappa hk) ≤ ENNReal.ofReal (b*scale)))


/-- For [an Lr exponent](hyp:r), [an RKHS radius, kernel diagonal bound, overlap level,
and outcome bound](hyp:R,kappa,co,MY), with [positive radius](hyp:hR),
[a number of folds](hyp:L), [the separable continuous-kernel RKHS setup](hyp:hk), and
[sampling and nuisance scales](hyp:sc), [the upper guarantee](goal) asserts
[a positive comparison constant](step:1) and [a sample-size threshold such that, at every
positive sample size above that threshold, every balanced-fold doubly robust RKHS loss minimizer,
under the observation and nuisance-error conditions with uniform cube covariates, lies within
that constant times the sum of the sampling scale, the square-root logarithmic confidence term,
and the nuisance scale of the projected population CATE, with probability at least one minus
the sum of the estimation and nuisance failure probabilities](step:2). -/
def upperGuarantee (r : ℝ≥0∞) (R kappa co MY : ℝ)
    (hR : 0 < R) (L : ℕ) (hk : assumption_rkhs_setup H kappa) (sc : Scales) : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∃ n0 : ℕ,
    ∀ Ymin Ymax : ℝ,
    ∀ (P : Causalean.PO.POSystem.{0,0,0})
      (S : ObservationSystem (P := P) (X := Cube d)), designLaw S = cubeMeasure d →
    ∀ (n : ℕ), n0 ≤ n → 1 ≤ n → ∀ fold : Fin L → Finset (Fin n), balancedFolds fold →
    ∀ input : NuisanceInput (X := Cube d) fold,
    let rawG := nuisanceRegression fold input
    let rawM := nuisancePropensity fold input
    ∀ (T : rkhsDrChoice (H := H) R fold rawG rawM co Ymin Ymax) (eg em delta deltaNuis : ℝ)
      (E : Set (Sample (Cube d) n)),
      upperObservationConditions S r fold input co Ymin Ymax MY eg em delta deltaNuis E →
      ENNReal.ofReal (1-delta-deltaNuis) ≤ sampleLaw S.P_Z n {s |
        ‖kernelL2 (cubeMeasure d) (T.1 s)-ballProjection H kappa R hk hR
          (candidateTarget (propensity S,outcomeRegression S))‖ ≤
        C*(sc.1 n+Real.sqrt (Real.log (8*(L : ℝ)/delta)/n)+sc.2 eg em)}

end
end Papers.CateLrNov22.Prior
