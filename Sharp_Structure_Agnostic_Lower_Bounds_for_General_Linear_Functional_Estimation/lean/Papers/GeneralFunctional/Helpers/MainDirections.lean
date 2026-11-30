module

public import Papers.GeneralFunctional.Helpers.NuisanceRegularity

/-!
# Shared witnesses for the lower-bound assumptions

A common four-direction tuple is used by feasibility, invariance, and both
mixed curvature conditions; the fifth direction supplies the parametric
term. Curvatures below are derivatives of the actual statistical target.
Source: `structure-agnostic-general.tex`, Assumption main.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Papers.GeneralFunctional

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- Assume [the function `ψ` of type `Z₁ → ℝ`](hyp:ψ); [the raw direction density pair `d`](hyp:d). Then [Apply the same covariate modulation to both raw signed densities](goal). -/
-- @realizes \psi(common covariate modulation of both densities)
def modulateRaw (ψ : Z₁ → ℝ) (d : RawDirection (Z₁ × Z₂) W) :
    RawDirection (Z₁ × Z₂) W :=
  (fun o => ψ o.1.1 * d.1 o, fun z => ψ z.1 * d.2 z)

/-- Assume [the reference measure `μ₁`](hyp:μ₁); [the reference measure `μ₂`](hyp:μ₂); [the reference measure `μW`](hyp:μW); [the raw direction density pair `d`](hyp:d). Then [The raw-centering condition requires zero total mass for both signed measures induced by the direction densities](goal).

Centering concerns the actual signed measures in both coordinates. -/
def RawCentered (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (d : RawDirection (Z₁ × Z₂) W) : Prop :=
  (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) Set.univ = 0 ∧
    ((μ₁.prod μ₂).withDensityᵥ d.2) Set.univ = 0

section Local

variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  -- @realizes G_0(signed training measure of d0 via directionMeasures)
  -- @realizes K_0(signed target measure of d0 via directionMeasures)
  -- @realizes G_1(signed training measure of d1 via directionMeasures)
  -- @realizes K_1(signed target measure of d1 via directionMeasures)
  -- @realizes H_0(signed training measure of e0 via directionMeasures)
  -- @realizes L_0(signed target measure of e0 via directionMeasures)
  -- @realizes H_1(signed training measure of e1 via directionMeasures)
  -- @realizes L_1(signed target companion of e1)
  -- @realizes G_{\mathrm{LC}}(signed training measure of dc via directionMeasures)
  -- @realizes K_{\mathrm{LC}}(signed target measure of dc via directionMeasures)
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W) (ct : ℝ)

/-- For [the pair of raw training and target direction densities `d`](hyp:d), [Take the first target derivative at the anchor law pair along the signed training and target measures represented by the two raw direction densities](goal).

The actual first target derivative along the signed measures of a raw direction. -/
noncomputable def targetFirstRaw (d : RawDirection (Z₁ × Z₂) W) : ℝ :=
  Definitions.TargetFirstDerivativeNotation χ Phat Qhat
    (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) ((μ₁.prod μ₂).withDensityᵥ d.2)

/-- For [the pair of raw direction densities `d, e`](hyp:d,e), [The actual mixed target derivative, with no independent Hessian supplied](goal). -/
noncomputable def targetSecondRaw (d e : RawDirection (Z₁ × Z₂) W) : ℝ :=
  Definitions.MixedSecondDerivativeNotation χ Phat Qhat
    (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) ((μ₁.prod μ₂).withDensityᵥ d.2)
    (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) ((μ₁.prod μ₂).withDensityᵥ e.2)

namespace Assumptions

/-- [A single tuple witnesses the four feasible finite-norm directions](goal);
all subsequent atoms refer to these same witnesses and the same ct. -/
def MainDirectionsAt : Prop :=
  0 < ct ∧ ∀ d ∈ ({d₀, d₁, e₀, e₁} : Set (RawDirection (Z₁ × Z₂) W)),
    FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d ∧
    Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q model Phat Qhat
      (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) ((μ₁.prod μ₂).withDensityᵥ d.2)

/-- [For every real time with `|t| ≤ ct`, the raw regression is pointwise unchanged along the affine path in direction `d₀`, and the raw auxiliary is pointwise unchanged along the affine path in direction `e₀`, using the same fixed base presentations.](goal) is evaluated with the fixed presentation versions,
using the same four witnesses as the existence and curvature atoms. -/
def InvariantDirections : Prop :=
  ∀ t : ℝ, |t| ≤ ct →
    (∀ z, rawGamma valueγ (Definitions.affineDensity phat d₀.1 t)
      (Definitions.affineDensity qhat d₀.2 t) z = rawGamma valueγ phat qhat z) ∧
    (∀ z, rawAlpha valueα (Definitions.affineDensity phat e₀.1 t)
      (Definitions.affineDensity qhat e₀.2 t) z = rawAlpha valueα phat qhat z)

/-- [Both pairs of directions admit the stated common centered-modulation
rectangles](goal); the actual laws realize the literal two-direction densities. -/
def TwoStepFeasibility : Prop :=
  ∀ ψ : Z₁ → ℝ, Measurable ψ → (∀ z, |ψ z| ≤ 1) →
    (RawCentered μ₁ μ₂ μW (modulateRaw ψ d₀) →
      RawCentered μ₁ μ₂ μW (modulateRaw ψ d₁) →
      PresentedRectangle μ₁ μ₂ μW M model Phat Qhat phat qhat
        (modulateRaw ψ d₀) (modulateRaw ψ d₁) ct ct) ∧
    (RawCentered μ₁ μ₂ μW (modulateRaw ψ e₀) →
      RawCentered μ₁ μ₂ μW (modulateRaw ψ e₁) →
      PresentedRectangle μ₁ μ₂ μW M model Phat Qhat phat qhat
        (modulateRaw ψ e₀) (modulateRaw ψ e₁) ct ct)

-- @node: ass:mixed-curvature-nonzero
/-- [Both mixed derivatives of the actual law target are nonzero](goal). -/
def MixedCurvatureNonzero : Prop :=
  targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d₀ d₁ ≠ 0 ∧
    targetSecondRaw μ₁ μ₂ μW Phat Qhat χ e₀ e₁ ≠ 0

/-- [The fifth shared witness is feasible, has finite norm, and changes the
actual target to first order](goal). The witness is fixed before sample size. -/
def ParametricDirectionAt : Prop :=
  FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK dc ∧
    Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q model Phat Qhat
      (((μ₁.prod μ₂).prod μW).withDensityᵥ dc.1) ((μ₁.prod μ₂).withDensityᵥ dc.2) ∧
    targetFirstRaw μ₁ μ₂ μW Phat Qhat χ dc ≠ 0

-- @node: ass:main-mixed-bias-modulation
/-- [All five fixed pairs are modulation closed, with their own positive radii](goal). -/
def MainMixedBiasModulation : Prop :=
  ∀ d ∈ ({d₀, d₁, e₀, e₁, dc} : Set (RawDirection (Z₁ × Z₂) W)),
    Z1ModulationPath μ₁ μ₂ μW model Phat Qhat d.1 d.2

-- @node: ass:main-modulation
/-- [The same five-direction closure in the general-score theorem](goal). -/
def MainModulation : Prop :=
  ∀ d ∈ ({d₀, d₁, e₀, e₁, dc} : Set (RawDirection (Z₁ × Z₂) W)),
    Z1ModulationPath μ₁ μ₂ μW model Phat Qhat d.1 d.2

-- @node: ass:nonaffine-extra-curvature
/-- [The actual diagonal target Hessian in the alpha-invariant direction](goal). -/
def NonaffineExtraCurvature : Prop :=
  targetSecondRaw μ₁ μ₂ μW Phat Qhat χ e₀ e₀ ≠ 0 -- @realizes I_3(nonzero computed diagonal target curvature in the original source direction)


/-- Assume [the Boolean selectors `modulated quadratic`](hyp:modulated,quadratic). Then [Joint conditions at one tuple and radius. Optional modulation and diagonal curvature refer to the same tuple; neither contains a rate conclusion](goal). -/
def MainDirectionsWith (modulated quadratic : Bool) : Prop :=
  ∃ (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W) (ctMain : ℝ),
    MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀ d₁ e₀ e₁ ctMain ∧
    InvariantDirections phat qhat valueγ valueα d₀ e₀ ctMain ∧
    TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat phat qhat d₀ d₁ e₀ e₁ ctMain ∧
    MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁ ∧
    ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG normK χ dc ∧
    (modulated = true → MainModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc) ∧
    (quadratic = true → NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀)

/-- [One existential tuple and positive radius satisfy all coupled clauses of
Assumption main, including its feasible parametric direction](goal). -/
def MainDirectionsExist : Prop :=
  MainDirectionsWith μ₁ μ₂ μW M model Phat Qhat p q phat qhat normG normK χ valueγ valueα
    false false

-- @node: ass:parametric-direction-nonzero
/-- [The feasible finite-norm direction with nonzero target derivative exists
before sample size and the tolerance sequences are chosen](goal). -/
def ParametricDirectionNonzero : Prop :=
  ∃ dc : RawDirection (Z₁ × Z₂) W,
    ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG normK χ dc

/-- Assume [positivity `0 < ct'`](hyp:hct'), and [the quantitative bound `ct' ≤ ct`](hyp:hct), and [one positive common path cap and finite, feasible perturbations for each of the four designated raw directions (`MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀ d₁ e₀ e₁ ct`)](hyp:hd), and [invariance of the specified regression and auxiliary paths in the designated directions (`InvariantDirections phat qhat valueγ valueα d₀ e₀ ct`)](hyp:hi), and [presented rectangles for both designated pairs under every unit-bounded measurable modulation that centers both members of the pair (`TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat phat qhat d₀ d₁ e₀ e₁ ct`)](hyp:hr). Then [Shrinking the positive common radius preserves the same four finite feasible main directions, designated raw-nuisance invariance and both centered-modulation rectangles](goal).

Shrink the common direction radius without changing any chosen direction.

The conclusion in notation is `Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀ d₁ e₀ e₁ ct' ∧ Assumptions.InvariantDirections phat qhat valueγ valueα d₀ e₀ ct' ∧ Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat phat qhat d₀ d₁ e₀ e₁ ct'`. -/
lemma main_directions_shrink
    (ct' : ℝ) (hct' : 0 < ct') (hct : ct' ≤ ct)
    (hd : MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀ d₁ e₀ e₁ ct)
    (hi : InvariantDirections phat qhat valueγ valueα d₀ e₀ ct)
    (hr : TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat phat qhat d₀ d₁ e₀ e₁ ct) :
    MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀ d₁ e₀ e₁ ct' ∧
    InvariantDirections phat qhat valueγ valueα d₀ e₀ ct' ∧
    TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat phat qhat d₀ d₁ e₀ e₁ ct' := by
  refine ⟨⟨hct', hd.2⟩, ?_, ?_⟩
  · intro t ht
    exact hi t (ht.trans hct)
  · intro ψ hψ hbound
    obtain ⟨hg, he⟩ := hr ψ hψ hbound
    constructor
    · intro hc₀ hc₁ s t hs ht
      exact hg hc₀ hc₁ s t (hs.trans hct) (ht.trans hct)
    · intro hc₀ hc₁ s t hs ht
      exact he hc₀ hc₁ s t (hs.trans hct) (ht.trans hct)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint main_directions_parametric in MainDirections; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [The jointly selected parametric direction realizes the standalone assumption](goal). -/
lemma main_directions_parametric (modulated quadratic : Bool)
    (h : MainDirectionsWith μ₁ μ₂ μW M model Phat Qhat p q phat qhat normG normK χ valueγ valueα
      modulated quadratic) :
    ParametricDirectionNonzero μ₁ μ₂ μW model Phat Qhat p q normG normK χ := by
  rcases h with ⟨_, _, _, _, dc, _, _, _, _, _, hp, _, _⟩
  exact ⟨dc, hp⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint main_directions_basic in MainDirections; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [Additional source clauses preserve the basic joint existential assumption](goal). -/
lemma main_directions_basic (modulated quadratic : Bool)
    (h : MainDirectionsWith μ₁ μ₂ μW M model Phat Qhat p q phat qhat normG normK χ valueγ valueα
      modulated quadratic) :
    MainDirectionsExist μ₁ μ₂ μW M model Phat Qhat p q phat qhat normG normK χ valueγ valueα := by
  rcases h with ⟨d₀, d₁, e₀, e₁, dc, ctMain, hd, hi, hr, hc, hp, _, _⟩
  refine ⟨d₀, d₁, e₀, e₁, dc, ctMain, hd, hi, hr, hc, hp, ?_, ?_⟩ <;>
    intro hFalse <;> cases hFalse

/-- Assume [positivity of `upper`](hyp:hupper). Then [Choose the same witnesses with a positive radius below any positive cap](goal).

In notation: `∃ d₀ d₁ e₀ e₁ dc, ∃ ctMain ≤ upper, Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀ d₁ e₀ e₁ ctMain ∧ Assumptions.InvariantDirections phat qhat valueγ valueα d₀ e₀ ctMain ∧ Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat phat qhat d₀ d₁ e₀ e₁ ctMain ∧ Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁ ∧ Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG normK χ dc ∧ (modulated = true → Assumptions.MainModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc) ∧ (quadratic = true → Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀)`. -/
lemma main_directions_bounded_radius (modulated quadratic : Bool)
    (h : MainDirectionsWith μ₁ μ₂ μW M model Phat Qhat p q phat qhat normG normK χ valueγ valueα
      modulated quadratic) (upper : ℝ) (hupper : 0 < upper) :
    ∃ (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W) (ctMain : ℝ),
      ctMain ≤ upper ∧
      MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀ d₁ e₀ e₁ ctMain ∧
      InvariantDirections phat qhat valueγ valueα d₀ e₀ ctMain ∧
      TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat phat qhat d₀ d₁ e₀ e₁ ctMain ∧
      MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁ ∧
      ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG normK χ dc ∧
      (modulated = true → MainModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc) ∧
      (quadratic = true → NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀) := by
  rcases h with ⟨d₀, d₁, e₀, e₁, dc, ctMain, hd, hi, hr, hc, hp, hm, hq⟩
  obtain ⟨hd', hi', hr'⟩ :
      MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀ d₁ e₀ e₁ (min ctMain upper) ∧
      InvariantDirections phat qhat valueγ valueα d₀ e₀ (min ctMain upper) ∧
      TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat phat qhat d₀ d₁ e₀ e₁ (min ctMain upper) := by
    apply main_directions_shrink
    · exact lt_min hd.1 hupper
    · exact min_le_left ctMain upper
    · exact hd
    · exact hi
    · exact hr
  exact ⟨d₀, d₁, e₀, e₁, dc, min ctMain upper, min_le_right _ _, hd', hi', hr', hc, hp, hm, hq⟩


end Assumptions
end Local
end Papers.GeneralFunctional
