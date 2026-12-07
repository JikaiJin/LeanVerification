module

public import Papers.GeneralFunctional.FixedKernelSourceComponents

/-! The source quadratic score remainder uses the stated nuisance domain H and existential constants. -/

@[expose] public section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
namespace Papers.GeneralFunctional.SourceUpperRemainder
open FixedSourceKernelCompatibilityDraft ConditionalFamilySourceDraft
-- @env: S1
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- For [the true law and its fixed conditional kernel](hyp:P,κ),
[the score, true regression and score derivative](hyp:ρ,γ,νρ), and
[the original nuisance function domain](hyp:H),
[one nonnegative quadratic constant and positive radius control every population-L2
comparison in H within that radius, including finite conditional remainder sections](goal).
H is the same domain used for the source true and fitted nuisances; there is no
separately selected comparison subset and finiteness is a required conclusion. -/
-- @node: ass:upper-score-second-order-remainder
def ScoreRemainderExists (P : ProbabilityMeasure (Z × W)) (κ : Kernel Z W)
    (ρ : Z × W → ℝ → ℝ) (γ νρ : Z → ℝ) (H : Set (Z → ℝ)) : Prop :=
  ∃ C2 r2 : ℝ, -- @realizes C_{\rho,2}(nonnegative) @realizes r_{\rho,2}(positive)
    FixedKernelScoreRemainder P κ ρ γ νρ H C2 r2

/-- [A fixed-constant remainder witness on the source nuisance domain](hyp:h)
[provides the existential source remainder condition](goal), for
[the same law, kernel, score, functions, domain and constants](hyp:P,κ,ρ,γ,νρ,H,C2,r2). -/
-- keep: Public fixed-constant to existential remainder adapter retained as the
-- companion API to its eliminator.
lemma scoreRemainderExists_intro
    (P : ProbabilityMeasure (Z × W)) (κ : Kernel Z W)
    (ρ : Z × W → ℝ → ℝ) (γ νρ : Z → ℝ) (H : Set (Z → ℝ)) (C2 r2 : ℝ)
    (h : FixedKernelScoreRemainder P κ ρ γ νρ H C2 r2) :
    ScoreRemainderExists P κ ρ γ νρ H := ⟨C2,r2,h⟩

/-- For [a training law with its fixed conditional kernel](hyp:P,κ), [the score, true regression and conditional score derivative](hyp:ρ,γ,νρ), and [the original nuisance comparison domain](hyp:H), assume [some nonnegative quadratic remainder constant and positive radius exist](hyp:h). If [every such fixed-constant witness proves a proposition](hyp:use), [that proposition follows from the existential remainder condition](goal). -/
-- keep: Public existential remainder eliminator retained as the companion API to its
-- introduction adapter.
lemma scoreRemainderExists_elim
    (P : ProbabilityMeasure (Z × W)) (κ : Kernel Z W)
    (ρ : Z × W → ℝ → ℝ) (γ νρ : Z → ℝ) (H : Set (Z → ℝ))
    {R : Prop} (h : ScoreRemainderExists P κ ρ γ νρ H)
    (use : ∀ C2 r2, FixedKernelScoreRemainder P κ ρ γ νρ H C2 r2 → R) : R := by
  obtain ⟨C2,r2,hFixed⟩ := h
  exact use C2 r2 hFixed

end Papers.GeneralFunctional.SourceUpperRemainder
