module

public import Papers.GeneralFunctional.Helpers.InvariantModel
public import Papers.GeneralFunctional.InvariantRatioComponents
public import Papers.GeneralFunctional.InvariantEssentialMarginalComponents

/-!
# Feasible nonzero ratio-invariant directions
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional


-- keep: Currently unused saved-checkpoint/API compatibility endpoint MainAsmpSuffCondPointwiseMarginal in T5; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat))`)](hyp:hanchor), and [existence of common positive ordered almost-everywhere bounds for both represented anchor densities (`Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat))`)](hyp:h_density), and [the no-shift feasible model and a common pair of bounded measurable square-integrable numerator and denominator functions representing the auxiliary, with a uniform nonzero conditional denominator and uniform auxiliary bound (`Assumptions.InvariantRatioRepresentation μ₁ μ₂ μW M p q model α F₀ F₁`)](hyp:hratio), and [a probability outcome reference and a uniformly bounded anchor marginal density (`Assumptions.InvariantAnchorMarginal μW (p Phat)`)](hyp:hmarginal), and [a positive uniform lower bound on squared L2 approximation error of the numerator function by affine combinations of the denominator function (`Assumptions.InvariantNonAffineRatio μW F₀ F₁ c`)](hyp:hnonaffine), and [outcome nondegeneracy and a positive common radius realizing every measurable uniformly bounded conditionally centered perturbation at the fixed training marginal (`Assumptions.InvariantInteriorNondegeneracy (μ₁.prod μ₂) μW model Phat (p Phat) ct`)](hyp:hinterior). Then [There is a nonzero signed training direction with target direction equal to its marginal, admitting joint model perturbations and preserving α almost everywhere at each fixed time in some positive window; if γ also has the indicated fixed ratio representation, there is such a nonzero direction and positive window preserving γ almost everywhere at each fixed allowed time](goal).

The conclusion in notation is `(∃ H₀, H₀ ≠ 0 ∧ Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q model Phat (trainingMarginal Phat) H₀ (VectorMeasure.map H₀ Prod.fst) ∧ ∃ a, 0 < a ∧ ∀ (t : ℝ), |t| ≤ a → α (signedPathLaw Phat H₀ t) (signedPathLaw (trainingMarginal Phat) (VectorMeasure.map H₀ Prod.fst) t) =ᵐ[μ₁.prod μ₂] α Phat (trainingMarginal Phat)) ∧ (Assumptions.InvariantRatioRepresentation μ₁ μ₂ μW M p q model γ F₀ F₁ → ∃ G₀, G₀ ≠ 0 ∧ Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q model Phat (trainingMarginal Phat) G₀ (VectorMeasure.map G₀ Prod.fst) ∧ ∃ a, 0 < a ∧ ∀ (t : ℝ), |t| ≤ a → γ (signedPathLaw Phat G₀ t) (signedPathLaw (trainingMarginal Phat) (VectorMeasure.map G₀ Prod.fst) t) =ᵐ[μ₁.prod μ₂] γ Phat (trainingMarginal Phat))`. -/
theorem MainAsmpSuffCondPointwiseMarginal {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (α γ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (F₀ F₁ : (Z₁ × Z₂) × W → ℝ) (c ct : ℝ)
    (hanchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat
      (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat)))
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
      Phat (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat)))
    (hratio : Assumptions.InvariantRatioRepresentation μ₁ μ₂ μW M p q model α F₀ F₁)
    (hmarginal : Assumptions.InvariantAnchorMarginal μW (p Phat))
    (hnonaffine : Assumptions.InvariantNonAffineRatio μW F₀ F₁ c)
    (hinterior : Assumptions.InvariantInteriorNondegeneracy
      (μ₁.prod μ₂) μW model Phat (p Phat) ct) :
    (∃ H₀ : SignedMeasure ((Z₁ × Z₂) × W), H₀ ≠ 0 ∧
      Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q model
        Phat (trainingMarginal Phat) H₀ (H₀.map Prod.fst) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| ≤ a →
        α (signedPathLaw Phat H₀ t)
          (signedPathLaw (trainingMarginal Phat) (H₀.map Prod.fst) t) =ᵐ[μ₁.prod μ₂]
            α Phat (trainingMarginal Phat)) ∧
    (Assumptions.InvariantRatioRepresentation μ₁ μ₂ μW M p q model γ F₀ F₁ →
      ∃ G₀ : SignedMeasure ((Z₁ × Z₂) × W), G₀ ≠ 0 ∧
      Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q model
        Phat (trainingMarginal Phat) G₀ (G₀.map Prod.fst) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| ≤ a →
        γ (signedPathLaw Phat G₀ t)
          (signedPathLaw (trainingMarginal Phat) (G₀.map Prod.fst) t) =ᵐ[μ₁.prod μ₂]
            γ Phat (trainingMarginal Phat)) := by
  exact InvariantMomentDirectionDraft.MainAsmpSuffCond_of_bounded_density
    μ₁ μ₂ μW M p q model Phat α γ F₀ F₁ c ct
    hanchor h_density hratio hmarginal hnonaffine hinterior

/-- Assume [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat))`)](hyp:hanchor); [existence of valid anchor density representations with a common positive lower bound and finite upper bound almost everywhere (`Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat))`)](hyp:h_density); [a fixed bounded measurable numerator and denominator moment pair representing the auxiliary on the exact feasible no-shift model, with a common denominator margin and auxiliary bound (`Assumptions.InvariantRatioRepresentation μ₁ μ₂ μW M p q model α F₀ F₁`)](hyp:hratio); [normalization of the indicated measure to a probability measure (`IsProbabilityMeasure μW`)](hyp:hNormalized); [the nonaffine ratio condition for the invariant auxiliary (`Assumptions.InvariantNonAffineRatio μW F₀ F₁ c`)](hyp:hnonaffine); [the interior nondegeneracy of the invariant auxiliary ratio (`Assumptions.InvariantInteriorNondegeneracy (μ₁.prod μ₂) μW model Phat (p Phat) ct`)](hyp:hinterior). Then [The original invariant-direction conclusions follow from normalized outcome reference and the approved standing density premise](goal).
The proof derives the required essential raw marginal bound from represented density classes; no pointwise bound on an arbitrary raw marginal is assumed.

In notation: `(∃ H₀, H₀ ≠ 0 ∧ Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q model Phat (trainingMarginal Phat) H₀ (VectorMeasure.map H₀ Prod.fst) ∧ ∃ a, 0 < a ∧ ∀ (t : ℝ), |t| ≤ a → α (signedPathLaw Phat H₀ t) (signedPathLaw (trainingMarginal Phat) (VectorMeasure.map H₀ Prod.fst) t) =ᵐ[μ₁.prod μ₂] α Phat (trainingMarginal Phat)) ∧ (Assumptions.InvariantRatioRepresentation μ₁ μ₂ μW M p q model γ F₀ F₁ → ∃ G₀, G₀ ≠ 0 ∧ Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q model Phat (trainingMarginal Phat) G₀ (VectorMeasure.map G₀ Prod.fst) ∧ ∃ a, 0 < a ∧ ∀ (t : ℝ), |t| ≤ a → γ (signedPathLaw Phat G₀ t) (signedPathLaw (trainingMarginal Phat) (VectorMeasure.map G₀ Prod.fst) t) =ᵐ[μ₁.prod μ₂] γ Phat (trainingMarginal Phat))`. -/
theorem MainAsmpSuffCond {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (α γ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (F₀ F₁ : (Z₁ × Z₂) × W → ℝ) (c ct : ℝ)
    (hanchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat
      (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat)))
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
      Phat (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat)))
    (hratio : Assumptions.InvariantRatioRepresentation μ₁ μ₂ μW M p q model α F₀ F₁)
    (hNormalized : IsProbabilityMeasure μW)
    (hnonaffine : Assumptions.InvariantNonAffineRatio μW F₀ F₁ c)
    (hinterior : Assumptions.InvariantInteriorNondegeneracy
      (μ₁.prod μ₂) μW model Phat (p Phat) ct) :
    (∃ H₀ : SignedMeasure ((Z₁ × Z₂) × W), H₀ ≠ 0 ∧
      Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q model
        Phat (trainingMarginal Phat) H₀ (H₀.map Prod.fst) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| ≤ a →
        α (signedPathLaw Phat H₀ t)
          (signedPathLaw (trainingMarginal Phat) (H₀.map Prod.fst) t) =ᵐ[μ₁.prod μ₂]
            α Phat (trainingMarginal Phat)) ∧
    (Assumptions.InvariantRatioRepresentation μ₁ μ₂ μW M p q model γ F₀ F₁ →
      ∃ G₀ : SignedMeasure ((Z₁ × Z₂) × W), G₀ ≠ 0 ∧
      Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q model
        Phat (trainingMarginal Phat) G₀ (G₀.map Prod.fst) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| ≤ a →
        γ (signedPathLaw Phat G₀ t)
          (signedPathLaw (trainingMarginal Phat) (G₀.map Prod.fst) t) =ᵐ[μ₁.prod μ₂]
            γ Phat (trainingMarginal Phat))  := by
  exact InvariantEssentialMarginalComponents.main_asmp_suff_cond_of_normalized_reference
    μ₁ μ₂ μW M p q model Phat α γ F₀ F₁ c ct
    hanchor h_density hratio hNormalized hnonaffine hinterior

end Papers.GeneralFunctional
