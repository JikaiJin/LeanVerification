module
public import Papers.GeneralFunctional.Helpers.PopulationLocalVersions

/-! Restrict admitted proof domains while preserving all original functions and errors. -/
@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.PopulationModelRestriction

/-- For [real modules and a function](hyp:E,F,f), [linearity on a larger domain](hyp:h)
implies [linearity on the smaller domain](goal) whenever [the domains are nested](hyp:S,T,hST).
No closure property is added to either domain. -/
lemma linearOnDomain_mono {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (S T : Set E) (f : E → F) (hST : S ⊆ T) (h : LinearOnDomain T f) :
    LinearOnDomain S f := by
  constructor
  · intro x hx y hy hxy
    exact h.1 x (hST hx) y (hST hy) (hST hxy)
  · intro c x hx hcx
    exact h.2 c x (hST hx) (hST hcx)

/-- For [a reference, raw nuisance and base densities](hyp:μ,η,p,q),
[the existing raw L2 regularity](hyp:h) also holds on [smaller direction and pair domains](hyp:S,T,R,U)
under [the two domain inclusions](hyp:hST,hRU), with [all original derivatives and linearity identities retained](goal).
-/
lemma rawC2At_mono_domains {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure Z) (η : (Z × W → ℝ) → (Z → ℝ) → Z → ℝ)
    (p : Z × W → ℝ) (q : Z → ℝ)
    (S T : Set (RawDirection Z W))
    (R U : RawDirection Z W → RawDirection Z W → Prop)
    (hST : S ⊆ T) (hRU : ∀ d e, R d e → U d e)
    (h : RawC2At μ η p q T U) : RawC2At μ η p q S R := by
  refine ⟨h.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    exact h.2.1 d (hST hd)
  · intro d hd e he hde
    exact h.2.2.1 d (hST hd) e (hST he) (hRU d e hde)
  · exact linearOnDomain_mono _ _ _ hST h.2.2.2.1
  · intro d hd
    exact linearOnDomain_mono {e | e ∈ S ∧ R d e} {e | e ∈ T ∧ U d e}
      (fun e => nuisanceSecond μ η p q d e)
      (fun e he => ⟨hST he.1, hRU d e he.2⟩) (h.2.2.2.2.1 d (hST hd))
  · intro e he
    exact linearOnDomain_mono {d | d ∈ S ∧ R d e} {d | d ∈ T ∧ U d e}
      (fun d => nuisanceSecond μ η p q d e)
      (fun d hd => ⟨hST hd.1, hRU d e hd.2⟩) (h.2.2.2.2.2 e (hST he))

/-- For [two nested law models](hyp:small,large,hsub), [the same nuisance functions and fits](hyp:γ,α,γhat,αhat),
and [the original error radii](hyp:εγ,εα), [the smaller norm-error class is contained in the larger one](goal).
Both errors remain measured under each candidate's actual training marginal. -/
lemma normFittedClass_mono_model {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (small large : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (γhat αhat : Z → ℝ) (εγ εα : ℝ≥0) (hsub : small ⊆ large) :
    LateOwnerSpaceCandidate.normFittedClass small γ α γhat αhat εγ εα ⊆
      LateOwnerSpaceCandidate.normFittedClass large γ α γhat αhat εγ εα := by
  intro PQ hPQ
  exact ⟨hsub hPQ.1, hPQ.2⟩
end Papers.GeneralFunctional.PopulationModelRestriction
