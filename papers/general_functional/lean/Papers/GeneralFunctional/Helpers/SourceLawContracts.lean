module

public import Papers.GeneralFunctional.AlignmentV2NaturalOverviewComponents
public import Papers.GeneralFunctional.Helpers.SourceWitnessContracts

/-!
# Source law-path contracts

Existential Riesz witnesses have common law scope. Nuisance operators are algebraic
maps on finite feasible directions, with genuine derivatives in the fixed anchor
marginal L2 space. Training invariance carries no global target-companion interval.
The saved witness-parametric predicates and closed proofs remain available.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Papers.GeneralFunctional.RieszExtensionSourceBindings
-- @env: S1
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- For [the model, fixed conditional kernels and nuisance families](hyp:model,κ,γ,α), [score, raw
moment domain and used fits](hyp:ρ,H,fits), [one moment map and representer families satisfy the
full existing source Riesz contract](goal). Witnesses are fixed before evaluating laws,
directions, times or fitted arguments. -/
-- @node: ass:linear-riesz-objects
def SourceWeakRieszObjectsExist
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (ρ : Z × W → ℝ → ℝ) (H : Set (Z → ℝ))
    (fits : ProbabilityMeasure (Z × W) → Set (Z → ℝ)) : Prop :=
  ∃ (m₁ : Z → (Z → ℝ) → ℝ) -- @realizes m_1(shared moment map)
      (νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
        -- @realizes \nu_m(shared law-pair representer family)
        -- @realizes \nu_m(shared law-pair representer family)
      (νρ : ProbabilityMeasure (Z × W) → Z → ℝ), -- @realizes \nu_\rho(shared derivative family)
    SourceWeakRieszObjectsOnUsedArguments model κ γ α νm νρ m₁ ρ H fits

-- keep: Saved source-carrier bridge retained for explicit introduction/elimination and provenance audit of the existing interface; no current production caller is claimed.
/-- [A full shared Riesz witness](hyp:h) gives [the source existential contract](goal). -/
lemma sourceWeakRieszObjectsExist_intro
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (νρ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (H : Set (Z → ℝ))
    (fits : ProbabilityMeasure (Z × W) → Set (Z → ℝ))
    (h : SourceWeakRieszObjectsOnUsedArguments model κ γ α νm νρ m₁ ρ H fits) :
    SourceWeakRieszObjectsExist model κ γ α ρ H fits :=
  ⟨m₁, νm, νρ, h⟩

/-- [The existential source Riesz contract](hyp:h) and [a consequence using one shared witness
family](hyp:use) give [that consequence with identical moment, score and target
witnesses](goal). -/
lemma sourceWeakRieszObjectsExist_elim
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (ρ : Z × W → ℝ → ℝ) (H : Set (Z → ℝ))
    (fits : ProbabilityMeasure (Z × W) → Set (Z → ℝ))
    {R : Prop} (h : SourceWeakRieszObjectsExist model κ γ α ρ H fits)
    (use : ∀ (m₁ : Z → (Z → ℝ) → ℝ)
      (νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
      (νρ : ProbabilityMeasure (Z × W) → Z → ℝ), -- @realizes \nu_\rho(shared derivative family)
      SourceWeakRieszObjectsOnUsedArguments model κ γ α νm νρ m₁ ρ H fits → R) : R := by
  obtain ⟨m₁, νm, νρ, hRiesz⟩ := h
  exact use m₁ νm νρ hRiesz

end Papers.GeneralFunctional.RieszExtensionSourceBindings

namespace Papers.GeneralFunctional.SourceLawContracts
open NaturalDifferentialProposal Current13SharedPredicateReview
open RawCommonVersionsProposal LawCoveredPeanoSourceRepair

-- @env: S3
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

section Operators
variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (r : ℝ)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (γ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (trainingMarginal Phat : Measure (Z₁ × Z₂)))
  (α : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
    Lp ℝ 2 (trainingMarginal Phat : Measure (Z₁ × Z₂)))

/-- For [the actual law neighborhood, anchor-marginal topology and finite direction
sizes](hyp:μ₁,μ₂,μW,model,p,q,Phat,Qhat,r,normG,normK,γ,α), [each base has common linear first
and bilinear ordered second nuisance operators](goal). The same operators realize genuine
law-path derivatives for every admitted direction and pair. Bases, direction paths and
rectangles all remain in the original anchor density neighborhood. No continuous operator, symmetry,
derivative bound or off-domain derivative is required. -/
-- @node: ass:pin-95
def SourcePin95WithOperators : Prop :=
  0 < r ∧ ∀ P Q, (P,Q) ∈ Pin95LawNeighborhood μ₁ μ₂ μW model p q Phat Qhat r →
    ∃ Lγ Lα : RawDirection (Z₁ × Z₂) W →ₗ[ℝ]
        Lp ℝ 2 (trainingMarginal Phat : Measure (Z₁ × Z₂)),
    ∃ Bγ Bα : RawDirection (Z₁ × Z₂) W →ₗ[ℝ]
        (RawDirection (Z₁ × Z₂) W →ₗ[ℝ] Lp ℝ 2 (trainingMarginal Phat : Measure (Z₁ × Z₂))),
      (∀ d, FiniteLawDirection μ₁ μ₂ μW
          (Pin95LawNeighborhood μ₁ μ₂ μW model p q Phat Qhat r) P Q normG normK d →
        HasDerivAt (fun t => γ
          (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)) (Lγ d) 0 ∧
        HasDerivAt (fun t => α (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
          (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)) (Lα d) 0) ∧
      ∀ d₀ d₁,
        FiniteLawDirection μ₁ μ₂ μW
          (Pin95LawNeighborhood μ₁ μ₂ μW model p q Phat Qhat r) P Q normG normK d₀ →
        FiniteLawDirection μ₁ μ₂ μW
          (Pin95LawNeighborhood μ₁ μ₂ μW model p q Phat Qhat r) P Q normG normK d₁ →
        FeasibleLawPair μ₁ μ₂ μW
          (Pin95LawNeighborhood μ₁ μ₂ μW model p q Phat Qhat r) P Q d₀ d₁ →
        GenuineLawL2DerivativeValues Phat γ α P Q
          (((μ₁.prod μ₂).prod μW).withDensityᵥ d₀.1)
          (((μ₁.prod μ₂).prod μW).withDensityᵥ d₁.1)
          ((μ₁.prod μ₂).withDensityᵥ d₀.2) ((μ₁.prod μ₂).withDensityᵥ d₁.2)
          (Lγ d₁) (Lα d₁) (Bγ d₀ d₁) (Bα d₀ d₁)

-- keep: Saved source-carrier bridge retained for explicit introduction/elimination and provenance audit of the existing interface; no current production caller is claimed.
/-- [The full common-operator source condition](hyp:h) projects to [the saved genuine-existence
profile on its original neighborhood domain](goal). The projection retains the fixed
anchor-marginal L2 space and ordered derivative identities. -/
lemma sourcePin95WithOperators_to_legacy
    (h : SourcePin95WithOperators μ₁ μ₂ μW model p q Phat Qhat r normG normK γ α) :
    SourcePin95GenuineFiniteDomain μ₁ μ₂ μW model p q Phat Qhat r normG normK γ α := by
  refine ⟨h.1, ?_⟩
  intro P Q hPQ d₀ d₁ hd₀ hd₁ hpair
  obtain ⟨Lγ,Lα,Bγ,Bα,_hFirst,hSecond⟩ := h.2 P Q hPQ
  exact ⟨Lγ d₁,Lα d₁,Bγ d₀ d₁,Bα d₀ d₁,hSecond d₀ d₁ hd₀ hd₁ hpair⟩

end Operators

section Invariance
variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W))
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (g : (Z₁ × Z₂) × W → ℝ) (ct : ℝ)

/-- For [the actual training law, its regression L2 family, a training density direction and the
stated interval](hyp:μ₁,μ₂,μW,P,γClass,g,ct), [the regression class is invariant on that full
training interval through actual affine training probability laws](goal). No target direction
or full-interval joint-model feasibility is required. -/
-- @node: ass:target-invariant-subcase
def SourceTargetInvariantSubcase : Prop :=
  ∀ t : ℝ, |t| ≤ ct →
    ∃ R : ProbabilityMeasure ((Z₁ × Z₂) × W),
      (R : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure +
        t • (((μ₁.prod μ₂).prod μW).withDensityᵥ g) ∧ γClass R = γClass P

-- keep: Saved source-carrier bridge retained for explicit introduction/elimination and provenance audit of the existing interface; no current production caller is claimed.
/-- [The saved stronger joint-path invariant condition](hyp:h) supplies [the source training-only
invariance with exactly the same interval](goal). -/
lemma sourceTargetInvariantSubcase_of_legacy
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Q : ProbabilityMeasure (Z₁ × Z₂)) (k : Z₁ × Z₂ → ℝ)
    (h : LateActualFirstInvariantQ.ActualTargetInvariantSubcase
      μ₁ μ₂ μW model P Q γClass (g, k) ct) :
    SourceTargetInvariantSubcase μ₁ μ₂ μW P γClass g ct :=
by
  intro t ht
  obtain ⟨R,S,hR,_hS,_hModel,hClass⟩ := h t ht
  exact ⟨R,hR,hClass⟩

/-- [Source training-path invariance with actual probability laws](hyp:h) implies [the same equality
along the signed-path curve on the whole source interval](goal). The path is identified using
its actual affine probability law; no fallback value is used. -/
lemma sourceTargetInvariantSubcase_class
    (h : SourceTargetInvariantSubcase μ₁ μ₂ μW P γClass g ct) :
    ∀ t : ℝ, |t| ≤ ct →
      γClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ g) t) = γClass P := by
  intro t ht
  obtain ⟨R,hR,hClass⟩ := h t ht
  have hPath := signedPathLaw_realizes P _ t ⟨R,hR⟩
  have hEqual := Case1FeasibilityComponents.probability_eq_of_signed _ _ (hPath.trans hR.symm)
  rw [hEqual]
  exact hClass

-- keep: Saved source-carrier bridge retained for explicit introduction/elimination and provenance audit of the existing interface; no current production caller is claimed.
/-- [Full-interval training invariance](hyp:hInv) and [an independently supplied local joint
feasible segment](hyp:hSegment), with [positive original and local radii](hyp:hct,ha), give [a
positive smaller joint interval with unchanged regression classes](goal). Only the existing
local companion feasibility is used; no full source-cap target path is assumed. -/
lemma sourceTargetInvariantSubcase_local_joint
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Q : ProbabilityMeasure (Z₁ × Z₂)) (k : Z₁ × Z₂ → ℝ) (a : ℝ)
    (hct : 0 < ct) (ha : 0 < a)
    (hInv : SourceTargetInvariantSubcase μ₁ μ₂ μW P γClass g ct)
    (hSegment : LawSegment μ₁ μ₂ μW model P Q (g, k) a) :
    ∃ b : ℝ, 0 < b ∧ b ≤ ct ∧
      StatisticalInvariantOnClosedInterval μ₁ μ₂ μW model P Q (fun R _ => γClass R) (g, k) b := by
  refine ⟨min a ct, lt_min ha hct, min_le_right _ _, ?_⟩
  apply (statisticalInvariant_iff_segment_and_class μ₁ μ₂ μW model P Q
    (fun R _ => γClass R) (g, k) (min a ct)).2
  constructor
  · intro t ht
    exact hSegment t (ht.trans (min_le_left _ _))
  · intro t ht
    exact sourceTargetInvariantSubcase_class μ₁ μ₂ μW P γClass g ct hInv t
      (ht.trans (min_le_right _ _))
end Invariance
end Papers.GeneralFunctional.SourceLawContracts
