module

public import Papers.GeneralFunctional.Helpers.MeasureModel
public import Mathlib.Data.EReal.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Norm

/-!
# Source-facing signed expected-loss selector (checked source implementation proposal)

The existing GeneralizedRegression and GeneralizedRegressionBochner declarations
are neither changed nor redefined. No source registration tags are attached here.
A signed expectation is used only with a proof that its positive and negative
parts are not both infinite. Measurability is an expectation-domain condition.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Papers.GeneralFunctional.SignedRiskSource

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For [a measure](hyp:μ) and [a real loss function](hyp:f), [the extended positive-part loss mass](goal) is the integral of max(f,0), retaining infinity. -/
noncomputable def positiveLossMass (μ : Measure Ω) (f : Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ o, ENNReal.ofReal (f o) ∂μ

/-- For [a measure](hyp:μ) and [a real loss function](hyp:f), [the extended negative-part loss mass](goal) is the integral of max(−f,0), retaining infinity. -/
noncomputable def negativeLossMass (μ : Measure Ω) (f : Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ o, ENNReal.ofReal (-f o) ∂μ

/-- For [a measure](hyp:μ) and [a real loss function](hyp:f), [the signed-expectation domain](goal) requires f to be almost everywhere strongly measurable and at least one of its positive and negative loss masses to be finite. This excludes infinity minus infinity while allowing a single infinite part. -/
def SignedExpectationDefined (μ : Measure Ω) (f : Ω → ℝ) : Prop :=
  AEStronglyMeasurable f μ ∧
    (positiveLossMass μ f ≠ ⊤ ∨ negativeLossMass μ f ≠ ⊤)

/-- For [a measure](hyp:μ) and [a real loss function](hyp:f), [the finite-part condition](goal) requires both its positive and negative loss masses to be finite. Measurability is a separate condition. -/
def SignedExpectationFinite (μ : Measure Ω) (f : Ω → ℝ) : Prop :=
  positiveLossMass μ f ≠ ⊤ ∧ negativeLossMass μ f ≠ ⊤

/-- For [a measure](hyp:μ) and [a real loss function](hyp:f), with [measurability and at least one finite loss part](hyp:_h), [the signed extended expected loss](goal) is the positive loss mass minus the negative loss mass in the extended reals. -/
noncomputable def signedExpectedLoss (μ : Measure Ω) (f : Ω → ℝ)
    (_h : SignedExpectationDefined μ f) : EReal :=
  (positiveLossMass μ f : EReal) - (negativeLossMass μ f : EReal)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint signedExpectedLoss_proof_irrel in SignedRiskSource; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [a measure](hyp:μ) and [a real loss function](hyp:f), [any two certificates that its signed expectation is defined](hyp:h,h') yield [the same signed expected-loss value](goal). -/
lemma signedExpectedLoss_proof_irrel (μ : Measure Ω) (f : Ω → ℝ)
    (h h' : SignedExpectationDefined μ f) :
    signedExpectedLoss μ f h = signedExpectedLoss μ f h' := rfl

/-- For [a measure](hyp:μ) and [a real loss function](hyp:f), [nonnegativity almost everywhere](hyp:hf) implies [its negative-part loss mass is zero](goal). -/
lemma negativeLossMass_eq_zero_of_nonnegative (μ : Measure Ω) (f : Ω → ℝ)
    (hf : ∀ᵐ o ∂μ, 0 ≤ f o) : negativeLossMass μ f = 0 := by
  unfold negativeLossMass
  calc
    (∫⁻ o, ENNReal.ofReal (-f o) ∂μ) = ∫⁻ _o, (0 : ℝ≥0∞) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hf] with o ho
      exact ENNReal.ofReal_of_nonpos (neg_nonpos.mpr ho)
    _ = 0 := by simp

/-- For [a measure](hyp:μ) and [a real loss function](hyp:f), [almost everywhere strong measurability](hyp:hm) and [nonnegativity almost everywhere](hyp:hf) imply [its signed expectation is defined](goal), even if its positive part has infinite mass. -/
lemma signedExpectationDefined_of_nonnegative (μ : Measure Ω) (f : Ω → ℝ)
    (hm : AEStronglyMeasurable f μ) (hf : ∀ᵐ o ∂μ, 0 ≤ f o) :
    SignedExpectationDefined μ f := by
  refine ⟨hm, Or.inr ?_⟩
  rw [negativeLossMass_eq_zero_of_nonnegative μ f hf]
  exact ENNReal.zero_ne_top

/-- For [a measure](hyp:μ) and [a real loss function](hyp:f), with [a defined signed expectation](hyp:hd), [nonnegativity almost everywhere](hyp:hf) implies [its signed expected loss is its extended positive-part mass](goal). -/
lemma signedExpectedLoss_of_nonnegative (μ : Measure Ω) (f : Ω → ℝ)
    (hd : SignedExpectationDefined μ f) (hf : ∀ᵐ o ∂μ, 0 ≤ f o) :
    signedExpectedLoss μ f hd = (positiveLossMass μ f : EReal) := by
  simp [signedExpectedLoss, negativeLossMass_eq_zero_of_nonnegative μ f hf]

/-- For [a measure](hyp:μ) and [a real loss function](hyp:f), [absolute integrability](hyp:hf) implies [both loss-part masses are finite](goal). -/
lemma signedExpectationFinite_of_integrable (μ : Measure Ω) (f : Ω → ℝ)
    (hf : Integrable f μ) : SignedExpectationFinite μ f := by
  constructor
  · exact ((lintegral_ofReal_le_lintegral_enorm f).trans_lt hf.2).ne
  · exact ((lintegral_ofReal_le_lintegral_enorm (fun o => -f o)).trans_lt hf.neg.2).ne

/-- For [a measure](hyp:μ) and [a real loss function](hyp:f), [absolute integrability](hyp:hf) implies [its signed expectation is defined](goal). -/
lemma signedExpectationDefined_of_integrable (μ : Measure Ω) (f : Ω → ℝ)
    (hf : Integrable f μ) : SignedExpectationDefined μ f :=
  ⟨hf.aestronglyMeasurable, Or.inl (signedExpectationFinite_of_integrable μ f hf).1⟩

/-- For [a measure](hyp:μ) and [a real loss function](hyp:f), [absolute integrability](hyp:hf) and [a defined signed expectation](hyp:hd) imply [the signed extended expected loss equals the ordinary real integral embedded in the extended reals](goal). -/
lemma signedExpectedLoss_eq_real_integral (μ : Measure Ω) (f : Ω → ℝ)
    (hf : Integrable f μ) (hd : SignedExpectationDefined μ f) :
    signedExpectedLoss μ f hd = (((∫ o, f o ∂μ) : ℝ) : EReal) := by
  have hfin := signedExpectationFinite_of_integrable μ f hf
  unfold signedExpectedLoss
  rw [← EReal.coe_ennreal_toReal hfin.1, ← EReal.coe_ennreal_toReal hfin.2,
    ← EReal.coe_sub]
  exact congrArg (fun x : ℝ => (x : EReal))
    (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf).symm

/-- For [a measure](hyp:μ) and [a real loss function](hyp:f), with [a defined signed expectation](hyp:hd) and [both parts finite](hyp:hf), [its signed expected loss equals some finite real number](goal). -/
lemma signedExpectedLoss_finite_real (μ : Measure Ω) (f : Ω → ℝ)
    (hd : SignedExpectationDefined μ f) (hf : SignedExpectationFinite μ f) :
    ∃ r : ℝ, signedExpectedLoss μ f hd = (r : EReal) := by
  refine ⟨(positiveLossMass μ f).toReal - (negativeLossMass μ f).toReal, ?_⟩
  unfold signedExpectedLoss
  rw [EReal.coe_sub, EReal.coe_ennreal_toReal hf.1, EReal.coe_ennreal_toReal hf.2]

-- keep: Currently unused saved-checkpoint/API compatibility endpoint undefined_two_infinite_parts_excluded in SignedRiskSource; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [a measure](hyp:μ) and [a real loss function](hyp:f), [infinite positive-part mass](hyp:hp) and [infinite negative-part mass](hyp:hn) imply [the signed-expectation domain condition fails](goal). -/
lemma undefined_two_infinite_parts_excluded (μ : Measure Ω) (f : Ω → ℝ)
    (hp : positiveLossMass μ f = ⊤) (hn : negativeLossMass μ f = ⊤) :
    ¬ SignedExpectationDefined μ f := by
  intro hd
  rcases hd.2 with h | h
  · exact h hp
  · exact h hn

-- keep: Currently unused saved-checkpoint/API compatibility endpoint signedExpectedLoss_eq_top_of_positive_infinite in SignedRiskSource; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [a measure](hyp:μ) and [a real loss function](hyp:f), with [a defined signed expectation](hyp:hd), [infinite positive-part mass](hyp:hp) implies [the signed expected loss is positive infinity](goal). -/
lemma signedExpectedLoss_eq_top_of_positive_infinite (μ : Measure Ω) (f : Ω → ℝ)
    (hd : SignedExpectationDefined μ f) (hp : positiveLossMass μ f = ⊤) :
    signedExpectedLoss μ f hd = ⊤ := by
  have hn : negativeLossMass μ f ≠ ⊤ := hd.2.resolve_left (by simp [hp])
  unfold signedExpectedLoss
  rw [hp, EReal.coe_ennreal_top]
  exact EReal.top_sub (fun h => hn (EReal.coe_ennreal_eq_top_iff.mp h))

/-- For [a measure](hyp:μ) and [a real loss function](hyp:f), with [a defined signed expectation](hyp:hd), [infinite negative-part mass](hyp:hn) implies [the signed expected loss is negative infinity](goal). -/
lemma signedExpectedLoss_eq_bot_of_negative_infinite (μ : Measure Ω) (f : Ω → ℝ)
    (hd : SignedExpectationDefined μ f) (hn : negativeLossMass μ f = ⊤) :
    signedExpectedLoss μ f hd = ⊥ := by
  simp [signedExpectedLoss, hn]

end Papers.GeneralFunctional.SignedRiskSource

namespace Papers.GeneralFunctional.SourceAssumptionReadings

open SignedRiskSource
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- For [a covariate reference](hyp:μZ), [a training probability law](hyp:P), [a loss evaluated on whole L2 functions](hyp:loss), and [well-defined signed expectations for every L2 competitor](hyp:hDomain), and [a specified nuisance L2 class](hyp:γ), [the signed-risk minimizing condition](goal) requires that this nuisance have finite positive and negative loss masses and signed expected loss no greater than that of every L2 competitor. Competitors with either positive or negative infinite risk remain in the comparison; existence and uniqueness of a minimizer are not asserted. -/
-- @node: ass:pin-107
def GeneralizedRegressionSignedPin82 (μZ : Measure Z) (P : ProbabilityMeasure (Z × W))
    (loss : (Z × W) → Lp ℝ 2 μZ → ℝ)
    (hDomain : ∀ h : Lp ℝ 2 μZ,
      SignedExpectationDefined (P : Measure (Z × W)) (fun o => loss o h))
    (γ : Lp ℝ 2 μZ) : Prop :=
  SignedExpectationFinite (P : Measure (Z × W)) (fun o => loss o γ) ∧
    ∀ h : Lp ℝ 2 μZ,
      signedExpectedLoss (P : Measure (Z × W)) (fun o => loss o γ) (hDomain γ) ≤
        signedExpectedLoss (P : Measure (Z × W)) (fun o => loss o h) (hDomain h)

end Papers.GeneralFunctional.SourceAssumptionReadings

namespace Papers.GeneralFunctional.Definitions

open SignedRiskSource SourceAssumptionReadings
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- For [a covariate reference](hyp:μZ), [a training probability law](hyp:P), [a loss evaluated on whole L2 functions](hyp:loss), and [well-defined signed expectations for every L2 competitor](hyp:hDomain), [the certified finite-risk minimizing L2 class](hyp:selected) gives [the specified generalized regression](goal). The constructor returns that class and asserts no independent existence or uniqueness theorem. -/
-- @node: def:generalized-regression
def GeneralizedRegressionSigned (μZ : Measure Z) (P : ProbabilityMeasure (Z × W))
    (loss : (Z × W) → Lp ℝ 2 μZ → ℝ)
    (hDomain : ∀ h : Lp ℝ 2 μZ,
      SignedExpectationDefined (P : Measure (Z × W)) (fun o => loss o h))
    (selected : {h : Lp ℝ 2 μZ // GeneralizedRegressionSignedPin82 μZ P loss hDomain h}) :
    Lp ℝ 2 μZ := selected.val

/-- For [a covariate reference](hyp:μZ), [a training probability law](hyp:P), [a loss evaluated on whole L2 functions](hyp:loss), and [well-defined signed expectations for every L2 competitor](hyp:hDomain), and [a certified finite-risk minimizer](hyp:selected), [the signed generalized-regression selector returns exactly its selected L2 value](goal). -/
@[simp] lemma generalizedRegressionSigned_eq_selected
    (μZ : Measure Z) (P : ProbabilityMeasure (Z × W))
    (loss : (Z × W) → Lp ℝ 2 μZ → ℝ)
    (hDomain : ∀ h : Lp ℝ 2 μZ,
      SignedExpectationDefined (P : Measure (Z × W)) (fun o => loss o h))
    (selected : {h : Lp ℝ 2 μZ // GeneralizedRegressionSignedPin82 μZ P loss hDomain h}) :
    GeneralizedRegressionSigned μZ P loss hDomain selected = selected.val := rfl

-- keep: Currently unused saved-checkpoint/API compatibility endpoint generalizedRegressionSigned_pin82 in SignedRiskSource; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [a covariate reference](hyp:μZ), [a training probability law](hyp:P), [a loss evaluated on whole L2 functions](hyp:loss), and [well-defined signed expectations for every L2 competitor](hyp:hDomain), and [a certified finite-risk minimizer](hyp:selected), [the selector output satisfies the complete signed-risk minimizing condition](goal). -/
lemma generalizedRegressionSigned_pin82
    (μZ : Measure Z) (P : ProbabilityMeasure (Z × W))
    (loss : (Z × W) → Lp ℝ 2 μZ → ℝ)
    (hDomain : ∀ h : Lp ℝ 2 μZ,
      SignedExpectationDefined (P : Measure (Z × W)) (fun o => loss o h))
    (selected : {h : Lp ℝ 2 μZ // GeneralizedRegressionSignedPin82 μZ P loss hDomain h}) :
    GeneralizedRegressionSignedPin82 μZ P loss hDomain
      (GeneralizedRegressionSigned μZ P loss hDomain selected) := selected.property

end Papers.GeneralFunctional.Definitions

namespace Papers.GeneralFunctional.SignedRiskSource

open SourceAssumptionReadings
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- For [a covariate reference](hyp:μZ), [a training probability law](hyp:P), [a loss evaluated on whole L2 functions](hyp:loss), and [well-defined signed expectations for every L2 competitor](hyp:hDomain), if [every candidate loss is nonnegative almost everywhere](hyp:hnn), then [a nuisance L2 class](hyp:γ) [minimizes signed risk exactly when its positive-part risk is finite and no greater than any competing positive-part risk](goal). Infinite competing positive risks are allowed. -/
lemma nonnegative_minimizer_iff
    (μZ : Measure Z) (P : ProbabilityMeasure (Z × W))
    (loss : (Z × W) → Lp ℝ 2 μZ → ℝ)
    (hDomain : ∀ h : Lp ℝ 2 μZ,
      SignedExpectationDefined (P : Measure (Z × W)) (fun o => loss o h))
    (hnn : ∀ h : Lp ℝ 2 μZ, ∀ᵐ o ∂(P : Measure (Z × W)), 0 ≤ loss o h)
    (γ : Lp ℝ 2 μZ) :
    GeneralizedRegressionSignedPin82 μZ P loss hDomain γ ↔
      positiveLossMass (P : Measure (Z × W)) (fun o => loss o γ) ≠ ⊤ ∧
        ∀ h : Lp ℝ 2 μZ,
          positiveLossMass (P : Measure (Z × W)) (fun o => loss o γ) ≤
            positiveLossMass (P : Measure (Z × W)) (fun o => loss o h) := by
  constructor
  · intro hmin
    refine ⟨hmin.1.1, fun h => ?_⟩
    have hh := hmin.2 h
    rw [signedExpectedLoss_of_nonnegative _ _ _ (hnn γ),
      signedExpectedLoss_of_nonnegative _ _ _ (hnn h)] at hh
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mp hh
  · intro hmin
    refine ⟨⟨hmin.1, ?_⟩, fun h => ?_⟩
    · rw [negativeLossMass_eq_zero_of_nonnegative _ _ (hnn γ)]
      exact ENNReal.zero_ne_top
    · rw [signedExpectedLoss_of_nonnegative _ _ _ (hnn γ),
        signedExpectedLoss_of_nonnegative _ _ _ (hnn h)]
      exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hmin.2 h)

/-- For [a covariate reference](hyp:μZ), [a training probability law](hyp:P), [a loss evaluated on whole L2 functions](hyp:loss), and [well-defined signed expectations for every L2 competitor](hyp:hDomain), if [every candidate loss is absolutely integrable](hyp:hi), then [a nuisance L2 class](hyp:γ) [minimizes signed risk exactly when its ordinary real expected loss is no greater than every competing real expected loss](goal). This equivalence is confined to the integrable-loss regime. -/
lemma integrable_minimizer_iff
    (μZ : Measure Z) (P : ProbabilityMeasure (Z × W))
    (loss : (Z × W) → Lp ℝ 2 μZ → ℝ)
    (hDomain : ∀ h : Lp ℝ 2 μZ,
      SignedExpectationDefined (P : Measure (Z × W)) (fun o => loss o h))
    (hi : ∀ h : Lp ℝ 2 μZ, Integrable (fun o => loss o h) (P : Measure (Z × W)))
    (γ : Lp ℝ 2 μZ) :
    GeneralizedRegressionSignedPin82 μZ P loss hDomain γ ↔
      ∀ h : Lp ℝ 2 μZ,
        (∫ o, loss o γ ∂(P : Measure (Z × W))) ≤
          ∫ o, loss o h ∂(P : Measure (Z × W)) := by
  constructor
  · intro hmin h
    have hh := hmin.2 h
    rw [signedExpectedLoss_eq_real_integral _ _ (hi γ),
      signedExpectedLoss_eq_real_integral _ _ (hi h)] at hh
    exact EReal.coe_le_coe_iff.mp hh
  · intro hmin
    refine ⟨signedExpectationFinite_of_integrable _ _ (hi γ), fun h => ?_⟩
    rw [signedExpectedLoss_eq_real_integral _ _ (hi γ),
      signedExpectedLoss_eq_real_integral _ _ (hi h)]
    exact EReal.coe_le_coe_iff.mpr (hmin h)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint no_finite_minimizer_with_negative_infinite_competitor in SignedRiskSource; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [a covariate reference](hyp:μZ), [a training probability law](hyp:P), [a loss evaluated on whole L2 functions](hyp:loss), and [well-defined signed expectations for every L2 competitor](hyp:hDomain), for [a proposed minimizer and a competing L2 class](hyp:γ,h), [infinite negative-part mass of the competing loss](hyp:hneg) implies [the proposed finite-risk minimizing condition is false](goal). -/
lemma no_finite_minimizer_with_negative_infinite_competitor
    (μZ : Measure Z) (P : ProbabilityMeasure (Z × W))
    (loss : (Z × W) → Lp ℝ 2 μZ → ℝ)
    (hDomain : ∀ h : Lp ℝ 2 μZ,
      SignedExpectationDefined (P : Measure (Z × W)) (fun o => loss o h))
    (γ h : Lp ℝ 2 μZ)
    (hneg : negativeLossMass (P : Measure (Z × W)) (fun o => loss o h) = ⊤) :
    ¬ GeneralizedRegressionSignedPin82 μZ P loss hDomain γ := by
  intro hmin
  obtain ⟨r, hr⟩ := signedExpectedLoss_finite_real _ _ (hDomain γ) hmin.1
  have hh := hmin.2 h
  rw [hr, signedExpectedLoss_eq_bot_of_negative_infinite _ _ (hDomain h) hneg] at hh
  exact EReal.coe_ne_bot r (le_bot_iff.mp hh)

/-- For [a covariate reference](hyp:μZ), [a training law](hyp:P), and [a whole-function loss](hyp:loss) with [measurable losses for every L2 competitor](hyp:hm) that [are nonnegative almost everywhere for every competitor](hyp:hnn), [a selected L2 class with finite positive risk no greater than any competing positive risk](hyp:selected) gives [the same L2 value with a signed-risk minimizing certificate](goal). Infinite positive competing risks are retained. -/
def nonnegativeSelectedToSigned
    (μZ : Measure Z) (P : ProbabilityMeasure (Z × W))
    (loss : (Z × W) → Lp ℝ 2 μZ → ℝ)
    (hm : ∀ h : Lp ℝ 2 μZ,
      AEStronglyMeasurable (fun o => loss o h) (P : Measure (Z × W)))
    (hnn : ∀ h : Lp ℝ 2 μZ, ∀ᵐ o ∂(P : Measure (Z × W)), 0 ≤ loss o h)
    (selected : {h : Lp ℝ 2 μZ //
      positiveLossMass (P : Measure (Z × W)) (fun o => loss o h) ≠ ⊤ ∧
        ∀ h' : Lp ℝ 2 μZ,
          positiveLossMass (P : Measure (Z × W)) (fun o => loss o h) ≤
            positiveLossMass (P : Measure (Z × W)) (fun o => loss o h')}) :
    {h : Lp ℝ 2 μZ // GeneralizedRegressionSignedPin82 μZ P loss
      (fun h => signedExpectationDefined_of_nonnegative _ _ (hm h) (hnn h)) h} :=
  ⟨selected.val, (nonnegative_minimizer_iff μZ P loss _ hnn selected.val).mpr
    selected.property⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint nonnegative_selector_compatibility in SignedRiskSource; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [a covariate reference](hyp:μZ), [a training law](hyp:P), and [a whole-function loss](hyp:loss) with [measurable losses for every L2 competitor](hyp:hm) that [are nonnegative almost everywhere for every competitor](hyp:hnn), and [a selected finite-positive-risk minimizer](hyp:selected), [conversion to the signed certificate leaves the generalized-regression selector value equal to the existing nonnegative selector value](goal). -/
lemma nonnegative_selector_compatibility
    (μZ : Measure Z) (P : ProbabilityMeasure (Z × W))
    (loss : (Z × W) → Lp ℝ 2 μZ → ℝ)
    (hm : ∀ h : Lp ℝ 2 μZ,
      AEStronglyMeasurable (fun o => loss o h) (P : Measure (Z × W)))
    (hnn : ∀ h : Lp ℝ 2 μZ, ∀ᵐ o ∂(P : Measure (Z × W)), 0 ≤ loss o h)
    (selected : {h : Lp ℝ 2 μZ //
      positiveLossMass (P : Measure (Z × W)) (fun o => loss o h) ≠ ⊤ ∧
        ∀ h' : Lp ℝ 2 μZ,
          positiveLossMass (P : Measure (Z × W)) (fun o => loss o h) ≤
            positiveLossMass (P : Measure (Z × W)) (fun o => loss o h')}) :
    Definitions.GeneralizedRegressionSigned μZ P loss
      (fun h => signedExpectationDefined_of_nonnegative _ _ (hm h) (hnn h))
      (nonnegativeSelectedToSigned μZ P loss hm hnn selected) =
      Definitions.GeneralizedRegression μZ P loss hm hnn selected := rfl

/-- For [a covariate reference](hyp:μZ), [a training law](hyp:P), and [an L2 candidate index](hyp:_h), [the constant loss −1 has a defined signed expectation](goal). -/
lemma constant_negative_one_defined
    (μZ : Measure Z) (P : ProbabilityMeasure (Z × W)) (_h : Lp ℝ 2 μZ) :
    SignedExpectationDefined (P : Measure (Z × W))
      (fun _o => (-1 : ℝ)) :=
  signedExpectationDefined_of_integrable _ _ (integrable_const (-1 : ℝ))

-- keep: Currently unused saved-checkpoint/API compatibility endpoint constant_negative_one_expected_loss in SignedRiskSource; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [a covariate reference](hyp:μZ), [a training law](hyp:P), and [an L2 candidate index](hyp:h), [the signed expected value of constant loss −1 is −1](goal). -/
lemma constant_negative_one_expected_loss
    (μZ : Measure Z) (P : ProbabilityMeasure (Z × W)) (h : Lp ℝ 2 μZ) :
    signedExpectedLoss (P : Measure (Z × W)) (fun _o => (-1 : ℝ))
      (constant_negative_one_defined μZ P h) = (-1 : EReal) := by
  rw [signedExpectedLoss_eq_real_integral _ _ (integrable_const (-1 : ℝ))]
  simp

-- keep: Currently unused saved-checkpoint/API compatibility endpoint constant_negative_one_minimizer in SignedRiskSource; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [a covariate reference](hyp:μZ), [a training law](hyp:P), and [any nuisance L2 class](hyp:γ), [that class satisfies the finite signed-risk minimizing condition for the constant loss −1](goal). -/
lemma constant_negative_one_minimizer
    (μZ : Measure Z) (P : ProbabilityMeasure (Z × W)) (γ : Lp ℝ 2 μZ) :
    GeneralizedRegressionSignedPin82 μZ P (fun _o _h => (-1 : ℝ))
      (constant_negative_one_defined μZ P) γ := by
  refine ⟨signedExpectationFinite_of_integrable _ _ (integrable_const (-1 : ℝ)), ?_⟩
  intro h
  exact le_refl _

-- keep: Currently unused saved-checkpoint/API compatibility endpoint constant_negative_one_not_nonnegative in SignedRiskSource; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [a training probability law](hyp:P), [the constant loss −1 fails the almost-everywhere nonnegativity condition](goal). -/
lemma constant_negative_one_not_nonnegative
    (P : ProbabilityMeasure (Z × W)) :
    ¬ (∀ᵐ _o ∂(P : Measure (Z × W)), 0 ≤ (-1 : ℝ)) := by
  simp

end Papers.GeneralFunctional.SignedRiskSource

namespace Papers.GeneralFunctional.SignedRiskSource

open SourceAssumptionReadings
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- For [a covariate reference](hyp:μZ), [a training law](hyp:P), [a real coefficient depending on the L2 candidate](hyp:κ), and [a nuisance L2 class](hyp:γ), [global minimization of the coefficient at this class](hyp:hκ) implies [finite signed-risk minimization for the corresponding loss constant in the observation](goal). -/
lemma constant_in_observation_minimizer
    (μZ : Measure Z) (P : ProbabilityMeasure (Z × W))
    (κ : Lp ℝ 2 μZ → ℝ) (γ : Lp ℝ 2 μZ)
    (hκ : ∀ h, κ γ ≤ κ h) :
    GeneralizedRegressionSignedPin82 μZ P (fun _o h => κ h)
      (fun h => signedExpectationDefined_of_integrable _ _ (integrable_const (κ h))) γ := by
  apply (integrable_minimizer_iff μZ P (fun _o h => κ h) _
    (fun h => integrable_const (κ h)) γ).mpr
  intro h
  simpa using hκ h

-- keep: Currently unused saved-checkpoint/API compatibility endpoint norm_sq_sub_one_zero_minimizer in SignedRiskSource; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [a covariate reference](hyp:μZ) and [a training law](hyp:P), [the zero L2 class satisfies the signed-risk minimizing condition for the loss equal to the squared L2 norm minus one](goal). -/
lemma norm_sq_sub_one_zero_minimizer
    (μZ : Measure Z) (P : ProbabilityMeasure (Z × W)) :
    GeneralizedRegressionSignedPin82 μZ P (fun _o h => ‖h‖ ^ 2 - 1)
      (fun h => signedExpectationDefined_of_integrable _ _
        (integrable_const (‖h‖ ^ 2 - 1))) (0 : Lp ℝ 2 μZ) := by
  apply constant_in_observation_minimizer
  intro h
  simp

end Papers.GeneralFunctional.SignedRiskSource

-- Exact declaration-scope axiom audit for the central serial checker.
