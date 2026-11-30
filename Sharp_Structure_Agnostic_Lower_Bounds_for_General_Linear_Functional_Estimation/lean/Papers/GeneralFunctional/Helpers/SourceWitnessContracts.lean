module

public import Papers.GeneralFunctional.Helpers.Slices
public import Papers.GeneralFunctional.Helpers.Risk
public import Papers.GeneralFunctional.Helpers.TargetRegularity
public import Papers.GeneralFunctional.FullLawInvariantComponents

/-!
# Source contracts with shared existential witnesses

The original predicates describe particular witnesses. These carriers retain the
source existential scope, while the introduction and elimination lemmas keep the
same witnesses in every dependent regularity, target and score occurrence.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Papers.GeneralFunctional.Assumptions

-- @env: S3
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- For [the references, slice class, model and statistical nuisance
families](hyp:μ₁,μ₂,μW,M,model,γClass,αClass), [one pair of fixed slice maps and selected
representatives works for every admissible law presentation](goal). All four witnesses precede
the law, density, direction and time quantifiers. -/
def SourceConditionalSliceDependence (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂))
 : Prop :=
  ∃ (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂) -- @realizes \Gamma_\gamma(shared map)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂) -- @realizes \Gamma_\alpha(shared map)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ),
    ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα

-- keep: Saved source-carrier bridge retained for explicit introduction/elimination and provenance audit of the existing interface; no current production caller is claimed.
/-- [A suitable shared family](hyp:h) gives [the source existential slice contract](goal). -/
lemma sourceConditionalSliceDependence_intro (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (h : ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα) :
    SourceConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass :=
  ⟨Γγ, Γα, valueγ, valueα, h⟩

-- keep: Saved source-carrier bridge retained for explicit introduction/elimination and provenance audit of the existing interface; no current production caller is claimed.
/-- [The source contract](hyp:h) and [a consequence for one suitable shared family](hyp:use) give
[that consequence with the same witnesses throughout](goal). -/
lemma sourceConditionalSliceDependence_elim (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂))
    {R : Prop} (h : SourceConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass)
    (use : ∀ (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ),
      ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα → R) : R := by
  obtain ⟨Γγ, Γα, valueγ, valueα, hmaps⟩ := h
  exact use Γγ Γα valueγ valueα hmaps

/-- For [both radius sequences](hyp:εγ,εα), [the source mixed-bias floor has one positive constant
and one eventual threshold shared by both radii](goal). -/
-- @node: ass:main-mixed-bias-tolerance-floor
def SourceMainMixedBiasToleranceFloor (εγ εα : ℕ → ℝ) : Prop :=
  ∃ cmin : ℝ, -- @realizes c_{\min}(shared positive eventual floor)
    MainMixedBiasToleranceFloor cmin εγ εα

/-- For [both radius sequences](hyp:εγ,εα), [the source general floor has the same shared positive
eventual witness](goal). -/
-- @node: ass:main-tolerance-floor
def SourceMainToleranceFloor (εγ εα : ℕ → ℝ) : Prop :=
  ∃ cmin : ℝ, -- @realizes c_{\min}(shared positive eventual floor)
    MainToleranceFloor cmin εγ εα

-- keep: Saved source-carrier bridge retained for explicit introduction/elimination and provenance audit of the existing interface; no current production caller is claimed.
/-- [A fixed mixed-bias floor witness](hyp:h) supplies [the existential source condition](goal). -/
lemma sourceMainMixedBiasToleranceFloor_intro (cmin : ℝ) (εγ εα : ℕ → ℝ)
    (h : MainMixedBiasToleranceFloor cmin εγ εα) :
    SourceMainMixedBiasToleranceFloor εγ εα := ⟨cmin, h⟩

-- keep: Saved source-carrier bridge retained for explicit introduction/elimination and provenance audit of the existing interface; no current production caller is claimed.
/-- [A fixed general floor witness](hyp:h) supplies [the existential source condition](goal). -/
lemma sourceMainToleranceFloor_intro (cmin : ℝ) (εγ εα : ℕ → ℝ)
    (h : MainToleranceFloor cmin εγ εα) :
    SourceMainToleranceFloor εγ εα := ⟨cmin, h⟩

-- keep: Saved source-carrier bridge retained for explicit introduction/elimination and provenance audit of the existing interface; no current production caller is claimed.
/-- [The existential mixed-bias floor](hyp:h) and [a consequence for every fixed witness](hyp:use)
supply [that consequence with the same common floor](goal). -/
lemma sourceMainMixedBiasToleranceFloor_elim (εγ εα : ℕ → ℝ)
    {R : Prop} (h : SourceMainMixedBiasToleranceFloor εγ εα)
    (use : ∀ cmin, MainMixedBiasToleranceFloor cmin εγ εα → R) : R := by
  obtain ⟨cmin, hcmin⟩ := h
  exact use cmin hcmin

-- keep: Saved source-carrier bridge retained for explicit introduction/elimination and provenance audit of the existing interface; no current production caller is claimed.
/-- [The existential general floor](hyp:h) and [a consequence for every fixed witness](hyp:use)
supply [that consequence with the same common floor](goal). -/
lemma sourceMainToleranceFloor_elim (εγ εα : ℕ → ℝ)
    {R : Prop} (h : SourceMainToleranceFloor εγ εα)
    (use : ∀ cmin, MainToleranceFloor cmin εγ εα → R) : R := by
  obtain ⟨cmin, hcmin⟩ := h
  exact use cmin hcmin

section Target
variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
  (r : ℝ)

/-- For [the original finite feasible target
domain](hyp:μ₁,μ₂,μW,M,model,phat,qhat,normG,normK,χ,r), [the source reading includes genuine
path derivatives realized by common linear and bilinear operators](goal). No continuity,
symmetry or derivative existence outside that domain is asserted. -/
-- @node: ass:pin-34
def SourcePin34WithOperators : Prop :=
  TargetTwiceDifferentiableWithOperators μ₁ μ₂ μW M model phat qhat normG normK χ r

-- keep: Saved source-carrier bridge retained for explicit introduction/elimination and provenance audit of the existing interface; no current production caller is claimed.
/-- [The complete source target convention](hyp:h) gives [the saved actual-path existence
profile](goal). -/
lemma sourcePin34WithOperators_to_legacy
    (h : SourcePin34WithOperators μ₁ μ₂ μW M model phat qhat normG normK χ r) :
    Pin34 μ₁ μ₂ μW M model phat qhat normG normK χ r := h.1
end Target
end Papers.GeneralFunctional.Assumptions

namespace Papers.GeneralFunctional.FullLawInvariantComponents
-- @env: S3
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))

/-- For [an arbitrary raw slice class and actual laws](hyp:μ₁,μ₂,μW,M,P,Q), [source feasibility
existentially retains valid density presentations and the two original member conditions](goal).
The class is not replaced by its almost-everywhere saturation; coupling remains separate. -/
def FeasibleLawPairRaw : Prop :=
  (P,Q) ∈ lawFeasibleModel μ₁ μ₂ μW M (fun _ _ => True)

-- keep: Saved source-carrier bridge retained for explicit introduction/elimination and provenance audit of the existing interface; no current production caller is claimed.
/-- [Raw no-shift membership is exactly source feasibility and marginal coupling for the unchanged
raw slice class and laws](goal). -/
lemma raw_no_shift_mem_iff :
    (P,Q) ∈ lawFeasibleModel μ₁ μ₂ μW M (fun R S => S = trainingMarginal R) ↔
      FeasibleLawPairRaw μ₁ μ₂ μW M P Q ∧ Q = trainingMarginal P := by
  constructor
  · rintro ⟨p,q,hp,hq,hpair,hshift⟩
    exact ⟨⟨p,q,hp,hq,hpair,trivial⟩,hshift⟩
  · rintro ⟨⟨p,q,hp,hq,hpair,_⟩,hshift⟩
    exact ⟨p,q,hp,hq,hpair,hshift⟩
end Papers.GeneralFunctional.FullLawInvariantComponents
