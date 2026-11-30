module
public import Papers.GeneralFunctional.Helpers.PopulationJointClosure

public import Papers.GeneralFunctional.BumpSafeWitnessComponents
public import Papers.GeneralFunctional.Helpers.PopulationLocalOwner
public import Papers.GeneralFunctional.Helpers.PopulationRegularityBoundsRestriction
public import Papers.GeneralFunctional.Helpers.PopulationRectangleClosure
public import Papers.GeneralFunctional.Helpers.SourceRawRadius

/-! The selected common-radius proof needs only law-indexed L2 version agreements. -/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.PopulationRawRadius
open BumpCommonRadiusComponents BumpSafeWitnessComponents PopulationModelRestriction

section Port0

open MeasureTheory Filter
open scoped ENNReal

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : (A : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 A)
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (d : RawDirection (Z₁ × Z₂) W) (r ct L₁ L₂ b₀ b₁ rmod : ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling

/-- Assume [the anchor is admissible](hyp:hAnchor), [both direction gauges satisfy the norm axioms](hyp:hNormG,hNormK),
[bounded modulation satisfies the training and target norm inequalities](hyp:hModG,hModK),
[the anchor densities have the fixed positive lower and upper bounds](hyp:hDensity),
[the slice class is convex and integrable](hyp:hConvex),
[the nuisance versions agree for every admissible presentation](hyp:hOwner),
[the direction has finite norms](hyp:hd), [it generates a feasible joint perturbation](hyp:hJoint),
[its centered modulations are feasible at the fixed radius](hyp:hMod),
[the regularity radius and invariant time cap are positive](hyp:hr,hct),
[the first-derivative bound is nonnegative](hyp:hL₁),
[both nuisances are twice differentiable in square-integrable norm](hyp:hC2),
[their derivatives obey uniform bounds](hyp:hBounds), and
[the regression class is constant along the original path up to the time cap](hyp:hInv).
Then [one positive radius, bounded by the original time and modulation caps, guarantees regression
invariance for every bounded measurable bump: the zero bump works at every time, and each nonzero
centered bump works up to the radius divided by its supremum magnitude](goal). -/
lemma source_arbitrary_bump_common_radius_raw
    (hAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q (p P) (q Q))
    (hNormG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hNormK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (hModG : BumpPresentationComponents.Family.NormModulation
      ((μ₁.prod μ₂).prod μW) (fun o => o.1.1) normG)
    (hModK : BumpPresentationComponents.Family.NormModulation (μ₁.prod μ₂) Prod.fst normK)
    (hDensity : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
      P Q (p P) (q Q) b₀ b₁)
    (hConvex : Assumptions.SliceClassConvex μ₂ μW M)
    (hOwner : PopulationNuisanceVersions.RawOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (hJoint : Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q model P Q
      (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) ((μ₁.prod μ₂).withDensityᵥ d.2))
    (hMod : ModulationAtRadius μ₁ μ₂ μW model P Q d rmod)
    (hr : 0 < r) (hct : 0 < ct) (hL₁ : 0 ≤ L₁)
    (hC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p P) (q Q)
      normG normK r valueγ valueα)
    (hBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model P (p P) (q Q)
      normG normK r valueγ valueα L₁ L₂)
    (hInv : ∀ t : ℝ, |t| ≤ ct →
      γClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t) = γClass P) :
    ∃ b : ℝ, 0 < b ∧ b ≤ ct ∧ b ≤ rmod ∧
      ∀ ψ : Z₁ → ℝ, Assumptions.BumpInvariantFunction ψ →
        ((∀ x, ψ x = 0) → ∀ s : ℝ,
          γClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) s) = γClass P) ∧
        ((∃ x, ψ x ≠ 0) → RawCentered μ₁ μ₂ μW (modulateRaw ψ d) →
          ∀ s : ℝ, |s| ≤ (sSup (Set.range (fun x => |ψ x|)))⁻¹ * min b rmod →
            γClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) s) = γClass P) := by
  let η := min r (b₀ / 2)
  have hη : 0 < η := lt_min hr (half_pos hDensity.2.2.1)
  have hηr : η ≤ r := min_le_left _ _
  have hηb : η ≤ b₀ / 2 := min_le_right _ _
  have hpLower : ∀ᵐ o ∂(μ₁.prod μ₂).prod μW, b₀ ≤ p P o :=
    hDensity.2.2.2.2.1.mono fun _ h => h.1
  have hqLower : ∀ᵐ z ∂μ₁.prod μ₂, b₀ ≤ q Q z :=
    hDensity.2.2.2.2.2.mono fun _ h => h.1
  let smallCoupling := fun A B => coupling A B ∧
    (A,B) ∈ LawTube ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) (p P) (q Q) η
  let small := feasibleModel μ₁ μ₂ μW M p q smallCoupling
  have hEq : small = LocalModel ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) model (p P) (q Q) η := by
    ext PQ
    constructor
    · rintro ⟨hp,hq,hF,hC,hTube⟩
      exact ⟨⟨hp,hq,hF,hC⟩,hTube⟩
    · rintro ⟨⟨hp,hq,hF,hC⟩,hTube⟩
      exact ⟨hp,hq,hF,hC,hTube⟩
  have hSub : small ⊆ model := by
    rw [hEq]
    exact localModel_subset _ _ _ _ _ _
  have hSelected := Case1FeasibilityComponents.feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling
  let αRef := referenceAlphaShadow μ₁ μ₂ valueα p q
  have hOwnerSmall : AENuisanceVersions.RawOwner μ₁ μ₂ μW M small
      γClass αRef Γγ Γα valueγ valueα := by
    rw [hEq]
    exact population_owner_local_reference μ₁ μ₂ μW M model (p P) (q Q)
      η r b₀ normG normK γClass αClass Γγ Γα valueγ valueα p q
      hηr hDensity.2.2.1 hη.le hηb hpLower hC2 hOwner hSelected
  have hAnchorSmall : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M small P Q (p P) (q Q) := by
    refine ⟨?_,hAnchor.2⟩
    rw [hEq]
    exact localModel_anchor _ _ _ _ _ _ _ _ hAnchor.1 hDensity.1 hDensity.2.1
  let family : Fin 1 → RawDirection (Z₁ × Z₂) W := fun _ => d
  obtain ⟨B,hB,hBudget⟩ := finite_family_direction_budget ((μ₁.prod μ₂).prod μW)
    (μ₁.prod μ₂) normG normK hNormG hNormK family (fun _ => hd)
  have hD : DirectionDensityBudget ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d B :=
    ⟨hd.1,hd.2.1,hd.2.2.1,hd.2.2.2.1,(hBudget 0).1,(hBudget 0).2.1⟩
  have hJointSmall : Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
      p q small P Q (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) ((μ₁.prod μ₂).withDensityᵥ d.2) := by
    rw [hEq]
    exact jointPerturbation_local ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) model p q P Q
      (p P) (q Q) hDensity.1 hDensity.2.1 b₀ B η hDensity.2.2.1 hB.le hη hηb hpLower hqLower
      d hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hD.2.2.2.2.1 hD.2.2.2.2.2 hJoint
  have hZ : Assumptions.Z1ModulationPath μ₁ μ₂ μW model P Q d.1 d.2 := by
    refine ⟨rmod,hMod.1,?_⟩
    intro ψ hm hb
    dsimp only
    intro hcG hcK t ht
    simpa only [modulateRaw] using hMod.2 ψ hm hb ⟨hcG,hcK⟩ t ht
  obtain ⟨τ,hτ,hPath⟩ := z1ModulationPath_local μ₁ μ₂ μW model P Q (p P) (q Q)
    hDensity.1 hDensity.2.1 b₀ B η hDensity.2.2.1 hB.le hη hηb hpLower hqLower d hD hZ
  let ρ := min τ rmod
  have hρ : 0 < ρ := lt_min hτ hMod.1
  have hρτ : ρ ≤ τ := min_le_left _ _
  have hρmod : ρ ≤ rmod := min_le_right _ _
  have hModSmall : ModulationAtRadius μ₁ μ₂ μW small P Q d ρ := by
    refine ⟨hρ,?_⟩
    intro ψ hm hb hc t ht
    have hAt := hPath ψ hm hb hc.1 hc.2 t (ht.trans hρτ)
    simpa only [← hEq,modulateRaw] using hAt
  obtain ⟨b,hb,hbct,hbρ,hBump⟩ := Papers.GeneralFunctional.SourceRawRadius.source_arbitrary_bump_common_radius_raw
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q)
    (coupling := smallCoupling) (P := P) (Q := Q) (normG := normG) (normK := normK)
    (γClass := γClass) (αClass := αRef) (Γγ := Γγ) (Γα := Γα)
    (valueγ := valueγ) (valueα := valueα) (d := d) (r := r) (ct := ct)
    (L₁ := L₁) (L₂ := L₂) (b₀ := b₀) (b₁ := b₁) (rmod := ρ)
    hAnchorSmall hNormG hNormK hModG hModK hDensity hConvex hOwnerSmall hd hJointSmall hModSmall hr hct hL₁
    (nuisanceC2_restrict μ₁ μ₂ μW M small model (p P) (q Q) normG normK r valueγ valueα hSub hC2)
    (nuisanceBounds_restrict μ₁ μ₂ μW M small model (p P) (q Q) normG normK r valueγ valueα P L₁ L₂ hSub hBounds) hInv
  have hbmod : b ≤ rmod := hbρ.trans hρmod
  refine ⟨b,hb,hbct,hbmod,?_⟩
  intro ψ hψ
  obtain ⟨hZero,hNonzero⟩ := hBump ψ hψ
  refine ⟨hZero,?_⟩
  intro hNZ hc s hs
  apply hNonzero hNZ hc s
  simpa only [min_eq_left hbρ,min_eq_left hbmod] using hs
end Port0
end Papers.GeneralFunctional.PopulationRawRadius
