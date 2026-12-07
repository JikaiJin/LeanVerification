module

public import Papers.GeneralFunctional.Helpers.Directions
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Derivatives along the actual joint signed paths

The scalar derivatives below use the probability laws realizing each signed
path. Their local admissibility and differentiability belong to the paper's
regularity atoms; they are not assumed or supplied as independent derivative
objects. All nuisance L2 norms in this module use the fixed anchor marginal.
Source: `sections/main/structure-agnostic-general.tex:334–428` and
`sections/appendix/appendix_derivatives_updated.tex:2–78`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Papers.GeneralFunctional

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- For [a base probability law](hyp:P), [two signed directions](hyp:G₀,G₁), and [two real parameters](hyp:s,t), [the bivariate law construction](goal) first selects the signed path along the first direction and then along the second. Its realization as the affine sum is proved on feasible rectangles; the definition alone asserts no path existence. -/
noncomputable def signedTwoParameterLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (G₀ G₁ : SignedMeasure Ω) (s t : ℝ) : ProbabilityMeasure Ω :=
  signedPathLaw (signedPathLaw P G₀ s) G₁ t

namespace Definitions

-- @node: def:regularity-norm-convention
/-- For [the anchor training law](hyp:Phat), [a nuisance function](hyp:f), and [its finite L2 witness under the anchor marginal](hyp:hf), [the regularity norm convention](goal) returns that L2 norm and the extended essential-supremum norm, both under the fixed anchor marginal.

@realizes \hat P_Z(the measure used for the nuisance regularity norms) -/
noncomputable def RegularityNormConvention (Phat : ProbabilityMeasure (Z × W))
    (f : Z → ℝ) (hf : MemLp f 2 (trainingMarginal Phat : Measure Z)) : ℝ × ℝ≥0∞ :=
  (‖hf.toLp f‖, eLpNorm f ⊤ (trainingMarginal Phat : Measure Z))

-- @node: def:target-first-derivative-notation
/-- For [a law-pair functional](hyp:χ), [base training and target laws](hyp:P,Q), and [their signed directions](hyp:G,K), [the first derivative notation](goal) applies the scalar derivative construction at zero to the functional along the two simultaneously varying selected law paths. Existence of the derivative is asserted by separate regularity conditions. -/
noncomputable def TargetFirstDerivativeNotation
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (G : SignedMeasure (Z × W)) (K : SignedMeasure Z) : ℝ :=
  deriv (fun t => χ (signedPathLaw P G t) (signedPathLaw Q K t)) 0

-- @node: def:mixed-second-derivative-notation
/-- For [a law-pair functional](hyp:χ), [base laws](hyp:P,Q), [the outer training and target directions](hyp:G₀,K₀), and [the inner directions](hyp:G₁,K₁), [the mixed derivative notation](goal) differentiates the inner path at zero and then the outer path at zero. The same nested law constructions are used in both samples. The notation itself asserts no symmetry or derivative existence. -/
noncomputable def MixedSecondDerivativeNotation
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (G₀ : SignedMeasure (Z × W)) (K₀ : SignedMeasure Z)
    (G₁ : SignedMeasure (Z × W)) (K₁ : SignedMeasure Z) : ℝ :=
  deriv (fun s => deriv (fun t =>
    χ (signedTwoParameterLaw P G₀ G₁ s t) (signedTwoParameterLaw Q K₀ K₁ s t)) 0) 0

-- @node: def:target-derivative-definitions
/-- For [the functional and base laws](hyp:χ,P,Q), [a single direction pair](hyp:H,K), and [two ordered direction pairs](hyp:H₀,K₀,H₁,K₁), [the derivative package](goal) contains the first derivative, ordered mixed derivative, diagonal second derivative and a signed expectation. The last component uses [a reference and density](hyp:μZ,k) with [integrability and realization of K](hyp:_hk,_hK), and [an integrand with integrable density product](hyp:f,_hf). It is the reference integral of f times k. Derivative existence remains separate from these constructions. -/
noncomputable def TargetDerivativeDefinitions
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (H : SignedMeasure (Z × W)) (K : SignedMeasure Z)
    (H₀ : SignedMeasure (Z × W)) (K₀ : SignedMeasure Z)
    (H₁ : SignedMeasure (Z × W)) (K₁ : SignedMeasure Z)
    (μZ : Measure Z) (k : Z → ℝ) (_hk : Integrable k μZ)
    (_hK : μZ.withDensityᵥ k = K) (f : Z → ℝ) (_hf : Integrable (fun z => f z * k z) μZ) :=
  (TargetFirstDerivativeNotation χ P Q H K,
    MixedSecondDerivativeNotation χ P Q H₀ K₀ H₁ K₁,
    MixedSecondDerivativeNotation χ P Q H K H K,
    ∫ z, f z * k z ∂μZ)

end Definitions

/-- Assume [the two-direction signed affine sum is represented by a probability law throughout the closed parameter rectangle](hyp:hpath). For [first and second parameters within their caps](hyp:hs,ht), [the nested selected law has exactly that signed affine measure](goal). The rectangle includes the coordinate axis needed to identify the first selection before the second selection. -/
lemma signedTwoParameterLaw_realizes {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (G₀ G₁ : SignedMeasure Ω) (r : ℝ)
    (hpath : ∀ s t : ℝ, |s| ≤ r → |t| ≤ r →
      ∃ R : ProbabilityMeasure Ω, (R : Measure Ω).toSignedMeasure =
        (P : Measure Ω).toSignedMeasure + s • G₀ + t • G₁)
    (s t : ℝ) (hs : |s| ≤ r) (ht : |t| ≤ r) :
    (signedTwoParameterLaw P G₀ G₁ s t : Measure Ω).toSignedMeasure =
      (P : Measure Ω).toSignedMeasure + s • G₀ + t • G₁ := by
  have hr : 0 ≤ r := (abs_nonneg s).trans hs
  have hfirst : (signedPathLaw P G₀ s : Measure Ω).toSignedMeasure =
      (P : Measure Ω).toSignedMeasure + s • G₀ :=
    signedPathLaw_realizes P G₀ s (by simpa only [zero_smul, add_zero] using hpath s 0 hs (by simpa using hr))
  unfold signedTwoParameterLaw
  calc
    _ = (signedPathLaw P G₀ s : Measure Ω).toSignedMeasure + t • G₁ :=
      signedPathLaw_realizes _ G₁ t (by simpa only [hfirst] using hpath s t hs ht)
    _ = _ := by rw [hfirst]


end Papers.GeneralFunctional
