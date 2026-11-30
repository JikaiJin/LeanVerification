import Papers.GeneralFunctional.FullLawInvariantComponents
import Papers.GeneralFunctional.InvariantEssentialMarginalComponents

/-! checked source source-interface repair proposal. No global density lower/upper
bound is assumed; invariance is in the actual anchor marginal class. -/
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal
namespace Papers.GeneralFunctional.WeakerAnchorAndReferenceRepairs
open FullLawInvariantComponents

/-- For [coordinate and outcome references](hyp:μ₁,μ₂,μW), [an L1 slice class](hyp:C), [an anchor training law and its actual density](hyp:Phat,phat), [auxiliary and regression nuisance families](hyp:α,γ), and [fixed numerator and denominator functions](hyp:F₀,F₁), assume [anchor membership in the full feasible no-shift law model](hyp:hanchor), [the anchor density representation](hyp:hp), [a probability outcome reference and an essentially bounded represented anchor marginal](hyp:hMarginal), [the uniformly bounded auxiliary ratio with its common positive denominator margin and fixed bounded measurable square-integrable integrands](hyp:hratio), [uniform positive nonaffinity of the numerator relative to the denominator and constants](hyp:hnonaffine), and [outcome nondegeneracy with a positive common conditional-density interior radius](hyp:hinterior). Then [a nonzero jointly feasible signed training direction with its marginal companion keeps the auxiliary invariant under the actual anchor marginal throughout a positive closed time interval; if the regression has the same ratio representation, another such nonzero direction keeps the regression invariant](goal). The model is the entire original feasible no-shift law class, and each joint perturbation retains its zero masses, measurable integrable bounded signed densities and common feasible affine-law radius; no joint-density lower bound or reference-equivalence premise is added. -/
-- @node: prop:main-asmp-suff-cond
theorem MainAsmpSuffCondBoundedMarginal {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (C : Set (Lp ℝ 1 (μ₂.prod μW)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (phat : (Z₁ × Z₂) × W → ℝ)
    (α γ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (F₀ F₁ : (Z₁ × Z₂) × W → ℝ)
    (hanchor : (Phat,trainingMarginal Phat) ∈ fullNoShiftModel μ₁ μ₂ μW C)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) Phat phat)
    (hMarginal : NormalizedBoundedMarginal (μ₁.prod μ₂) μW Phat)
    (hratio : FullRatioRepresentation μ₁ μ₂ μW C (fullNoShiftModel μ₁ μ₂ μW C) α F₀ F₁)
    (hnonaffine : NonAffineRatioExists μW F₀ F₁)
    (hinterior : InteriorNondegeneracyExists (μ₁.prod μ₂) μW
      (fullNoShiftModel μ₁ μ₂ μW C) Phat phat) :
    let model := fullNoShiftModel μ₁ μ₂ μW C
    (∃ H₀ : SignedMeasure ((Z₁ × Z₂) × W), H₀ ≠ 0 ∧
      LawJointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) model
        Phat (trainingMarginal Phat) H₀ (H₀.map Prod.fst) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| ≤ a →
        α (signedPathLaw Phat H₀ t)
          (signedPathLaw (trainingMarginal Phat) (H₀.map Prod.fst) t) =ᵐ[(trainingMarginal Phat : Measure (Z₁ × Z₂))]
            α Phat (trainingMarginal Phat)) ∧
    (FullRatioRepresentation μ₁ μ₂ μW C model γ F₀ F₁ →
      ∃ G₀ : SignedMeasure ((Z₁ × Z₂) × W), G₀ ≠ 0 ∧
      LawJointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) model
        Phat (trainingMarginal Phat) G₀ (G₀.map Prod.fst) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| ≤ a →
        γ (signedPathLaw Phat G₀ t)
          (signedPathLaw (trainingMarginal Phat) (G₀.map Prod.fst) t) =ᵐ[(trainingMarginal Phat : Measure (Z₁ × Z₂))]
            γ Phat (trainingMarginal Phat)) := by
  classical
  let model := fullNoShiftModel μ₁ μ₂ μW C
  let M := rawL1Class (μ₂.prod μW) C
  let p := anchoredApplicationDensity ((μ₁.prod μ₂).prod μW) (fun _ => True) Phat phat
  obtain ⟨qhat,hq,B,hQBound⟩ := hMarginal.2
  let q := anchoredApplicationDensity (μ₁.prod μ₂) (fun _ => True) (trainingMarginal Phat) qhat
  have hpAnchor : p Phat = phat := by simp [p,anchoredApplicationDensity]
  have hModelEq : feasibleModel μ₁ μ₂ μW M p q
      (fun P Q => Q = trainingMarginal P) = model :=
    anchored_model_eq_law_model μ₁ μ₂ μW M (rawL1Class_saturated _ C)
      Phat (trainingMarginal Phat) phat qhat hp hq _
  have hAnchorSelected : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
      Phat (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat)) := by
    have hMem : (Phat,trainingMarginal Phat) ∈ feasibleModel μ₁ μ₂ μW M p q
        (fun P Q => Q = trainingMarginal P) := by
      rw [hModelEq]
      exact hanchor
    simpa only [hModelEq] using
      Case1FeasibilityComponents.feasibleModel_selected_admissible μ₁ μ₂ μW M p q
        (fun P Q => Q = trainingMarginal P) Phat (trainingMarginal Phat) hMem
  have hMarginalRaw : IsProbabilityMeasure μW ∧
      ∃ B : ℝ, ∀ᵐ z ∂μ₁.prod μ₂, |marginalDensity μW (p Phat) z| ≤ B := by
    refine ⟨hMarginal.1,B,?_⟩
    rw [hpAnchor]
    exact InvariantEssentialMarginalComponents.raw_marginal_essential_bound_of_selected
      (μ₁.prod μ₂) μW Phat phat qhat hp hq B hQBound
  have hRatioSelected := (full_ratio_iff_selected μ₁ μ₂ μW C p q model α F₀ F₁ hModelEq).1 hratio
  obtain ⟨c,hNonaffine⟩ := hnonaffine
  obtain ⟨ct,hInterior⟩ := hinterior
  have hInteriorSelected : Assumptions.InvariantInteriorNondegeneracy (μ₁.prod μ₂) μW
      model Phat (p Phat) ct := by
    simpa only [hpAnchor] using hInterior
  have hReps : ∀ PQ ∈ model, RepresentsDensity ((μ₁.prod μ₂).prod μW) PQ.1 (p PQ.1) ∧
      RepresentsDensity (μ₁.prod μ₂) PQ.2 (q PQ.2) := by
    intro PQ hMem
    have hOld : PQ ∈ feasibleModel μ₁ μ₂ μW M p q (fun P Q => Q = trainingMarginal P) := by
      rw [hModelEq]
      exact hMem
    obtain ⟨hpPQ,hqPQ,_hPair,_hCouple⟩ := hOld
    exact ⟨hpPQ,hqPQ⟩
  have toLaw (G : SignedMeasure ((Z₁ × Z₂) × W)) (K : SignedMeasure (Z₁ × Z₂))
      (hJoint : Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
        p q model Phat (trainingMarginal Phat) G K) :
      LawJointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
        model Phat (trainingMarginal Phat) G K :=
    (law_joint_iff_selected _ _ p q model Phat (trainingMarginal Phat)
      (hReps _ hanchor).1 (hReps _ hanchor).2
      (fun PQ hm => (hReps PQ hm).1) (fun PQ hm => (hReps PQ hm).2) G K).2 hJoint
  constructor
  · obtain ⟨H,hNonzero,_hMap,hJoint,hInv⟩ :=
      InvariantEssentialMarginalComponents.original_actual_marginal_invariant_direction
        μ₁ μ₂ μW M p q model Phat α F₀ F₁ ct
        hAnchorSelected hRatioSelected hMarginalRaw hInteriorSelected
    refine ⟨H,hNonzero,toLaw H _ hJoint,min ct c,
      lt_min hInteriorSelected.2.1 hNonaffine.1,?_⟩
    intro t ht
    exact hInv t (ht.trans (min_le_left ct c))
  · intro hGammaFull
    have hGammaSelected :=
      (full_ratio_iff_selected μ₁ μ₂ μW C p q model γ F₀ F₁ hModelEq).1 hGammaFull
    obtain ⟨G,hNonzero,_hMap,hJoint,hInv⟩ :=
      InvariantEssentialMarginalComponents.original_actual_marginal_invariant_direction
        μ₁ μ₂ μW M p q model Phat γ F₀ F₁ ct
        hAnchorSelected hGammaSelected hMarginalRaw hInteriorSelected
    refine ⟨G,hNonzero,toLaw G _ hJoint,min ct c,
      lt_min hInteriorSelected.2.1 hNonaffine.1,?_⟩
    intro t ht
    exact hInv t (ht.trans (min_le_left ct c))

end Papers.GeneralFunctional.WeakerAnchorAndReferenceRepairs

