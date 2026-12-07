module

public import Papers.GeneralFunctional.SourceLocalModelDraft
public import Papers.GeneralFunctional.AEScopeSourceComponents
public import Papers.GeneralFunctional.FixedKernelSourceComponents
public import Papers.GeneralFunctional.TargetDomainSourceComponents
public import Papers.GeneralFunctional.EqdJointFamilyComponents
public import Papers.GeneralFunctional.Helpers.EQDPlanObjects

/-!
# AlignmentV2PredicateBindings

Existing source interfaces and checked proofs, exported through the module system.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.CurrentAlignmentPredicateBindingsV2
open Papers.GeneralFunctional

/-- For [the slicing reference](hyp:μ₁), [the second-coordinate reference](hyp:μ₂), [the outcome reference](hyp:μW), [the anchor density](hyp:phat), [the candidate laws](hyp:laws), [the raw slice class](hyp:slices), [the anchor lower bound](hyp:anchorLower), [the positive locality radius](hyp:r), and [the common density box](hyp:l,u), [the anchor has its positive lower bound, every candidate has a represented density in the fixed local neighborhood and common positive box, and every slice obeys that same box almost everywhere; no half-anchor radius inequality is required](goal). -/
def SourceExamplesLocalModelV2 {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (phat : (Z₁ × Z₂) × W → ℝ)
    (laws : Set (ProbabilityMeasure ((Z₁ × Z₂) × W)))
    (slices : Set (Z₂ × W → ℝ)) (anchorLower r l u : ℝ) : Prop :=
  0 < anchorLower ∧ (∀ᵐ o ∂(μ₁.prod μ₂).prod μW, anchorLower ≤ phat o) ∧
  Assumptions.ExamplesLocalModel ((μ₁.prod μ₂).prod μW) phat laws r l u ∧
  ∀ h ∈ slices, ∀ᵐ s ∂μ₂.prod μW, l ≤ h s ∧ h s ≤ u

-- keep: Currently unused saved-checkpoint/API compatibility endpoint source_local_model_of_legacy in AlignmentV2PredicateBindings; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Given [the stronger existing anchor-local certificate with its half-anchor cap](hyp:h), [its locality and identical law/slice density bounds satisfy the source predicate without requiring that cap](goal). -/
lemma source_local_model_of_legacy {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (phat : (Z₁ × Z₂) × W → ℝ)
    (laws : Set (ProbabilityMeasure ((Z₁ × Z₂) × W)))
    (slices : Set (Z₂ × W → ℝ)) (anchorLower r l u : ℝ)
    (h : SourceLocalModelDraft.SourceExamplesLocalModel μ₁ μ₂ μW phat laws slices anchorLower r l u) :
    SourceExamplesLocalModelV2 μ₁ μ₂ μW phat laws slices anchorLower r l u :=
  ⟨h.1,h.2.1,h.2.2.2.1,h.2.2.2.2⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint sourcePin94_iff in AlignmentV2PredicateBindings; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the fibre reference](hyp:μ₂), [the actual training slice class](hyp:M), and [the fibre nuisance map](hyp:Γ), [the new Pin94 name has exactly the complete training-member and integrable-target comparison domain, with almost-everywhere equality of the fibre values](goal). -/
lemma sourcePin94_iff {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₂ : Measure Z₂) (M : Set (Z₂ × W → ℝ))
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) :
    AEScopeSourcePredicatesDraft.CanonicalPin67AE μ₂ M Γ ↔
      ∀ z p q q', p ∈ M → Integrable q μ₂ → Integrable q' μ₂ →
        Γ z p q =ᵐ[μ₂] Γ z p q' := by
  constructor
  · intro h z p q q' hp hq hq'
    exact h z p q q' ⟨hp,hq⟩ ⟨hp,hq'⟩
  · intro h z p q q' hp hq
    exact h z p q q' hp.1 hp.2 hq.2

/-- For [the raw slice class](hyp:M), [the lower density parameter](hyp:l), and [the upper density parameter](hyp:u), [every member of M lies between l/2 and 2u at every dose-outcome point of the closed unit square](goal). Smoothness, integrability and derivative budgets remain in the separate definition of M. -/
-- @node: ass:pin-106
def SourcePin106 (M : Set (ℝ × ℝ → ℝ)) (l u : ℝ) : Prop :=
  ∀ h ∈ M, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
    l/2 ≤ h (t,y) ∧ h (t,y) ≤ 2*u

-- keep: Currently unused saved-checkpoint/API compatibility endpoint sourcePin106_joint_source_class in AlignmentV2PredicateBindings; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY₁), and [the second outcome-derivative budget](hyp:CY₂), [the entire literal joint source slice class satisfies the universal physical density box](goal). Joint continuity promotes its existing almost-everywhere box to the closed square; no extra membership condition is imposed on an unrestricted function. -/
lemma sourcePin106_joint_source_class (l u CX CY₁ CY₂ : ℝ) :
    SourcePin106 (EqdJointFamilyBridge.sourceJointSliceClass l u CX CY₁ CY₂) l u := by
  intro h hh
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  have hValue := EqdJointFamilyBridge.plan_slice_joint_value l u CX CY₁ CY₂ h hh.1
  exact EqdAnchorComponents.nested_interval_ae_bounds hValue (l/2) (2*u)
    (Measure.ae_ae_of_ae_prod hh.1.2.2.1)

/-- For [the actual training law](hyp:P), [the target covariate law](hyp:Q), [the integrated moment map](hyp:m), [the raw moment domain](hyp:H), [the statistical regression family](hyp:γ), [the fitted regression](hyp:γhat), and [the certified dense domain and extension including the true regression](hyp:D), [evaluate the integrated extension at the certified population-L2 class of γ(P), giving the covariate-shift target for the actual true regression](goal). The arbitrary-class evaluation remains a separate existing helper. -/
noncomputable def SourceCsTargetAtGamma {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (m : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ) (γhat : Z → ℝ)
    (D : CertifiedLinearDomainComponents.CertifiedLinearFunctionDomain P Q m H (γ P) γhat) : ℝ :=
  let hγ := (D.dense.2.2.2.1 (γ P) D.true_mem).2
  TargetDomainSourceRepairs.sourceCsTarget P Q m H (γ P) γhat D
    ⟨hγ.toLp (γ P),⟨γ P,D.true_mem,hγ,rfl⟩⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint sourceCsTargetAtGamma_eq_legacy in AlignmentV2PredicateBindings; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Given [the certified extension and true/fitted membership for the actual moment domain](hyp:D), [the new source target equals the unchanged Q-integral of m applied to γ(P), namely the original covariate-shift target functional](goal). -/
lemma sourceCsTargetAtGamma_eq_legacy {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (m : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ) (γhat : Z → ℝ)
    (D : CertifiedLinearDomainComponents.CertifiedLinearFunctionDomain P Q m H (γ P) γhat) :
    SourceCsTargetAtGamma P Q m H γ γhat D = Definitions.CsTargetFunctional m γ P Q :=
  TargetDomainSourceRepairs.sourceCsTarget_true_eq_legacy P Q m H γ γhat D

/-- For [the covariate reference](hyp:μX), [the density and three derivative parameters](hyp:l,u,CX,CY₁,CY₂), [positive density lower parameter](hyp:_hl), [a law admitting a represented density with literal joint source-M slices almost everywhere](hyp:P), [the quantile level](hyp:q), [its strict interior range](hyp:_hq), and [the covariate-dose weight](hyp:w), [return the same seven quantile, auxiliary, moment, score, Riesz and derivative objects for a source-M-feasible law](goal). The full weak domain remains the separate uncertainty-candidate domain. -/
noncomputable def SourceEqdScoreObjects {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (l u CX CY₁ CY₂ : ℝ) (_hl : 0 < l)
    (P : {P : ProbabilityMeasure ((X × ℝ) × ℝ) //
      ∃ p, RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p ∧
        EqdJointFamilyBridge.sourceJointDensityDomain μX l u CX CY₁ CY₂ p})
    (q : ℝ) (_hq : 0 < q ∧ q < 1) (w : X × ℝ → ℝ) :=
  let p := applicationDensity ((μX.prod intervalReference).prod intervalReference)
    EqdContinuousSections P.val
  let numerator := fun z : X × ℝ =>
    weakIntervalDerivative (fun t => w (z.1, t) * eqdMarginal p (z.1, t)) z.2
  (eqdQuantileRaw p q, -- @realizes \gamma(conditional lower quantile at q)
    eqdWeakAlphaRaw p q w, -- @realizes \alpha(weighted marginal derivative divided by quantile density)
    eqdLinearMap w, -- @realizes m_1(weight times the nuisance x1 derivative)
    (fun (o : (X × ℝ) × ℝ) (a : ℝ) => (if o.2 < a then (1 : ℝ) else 0) - q), -- @realizes \rho(strict conditional quantile score)
    (fun z : X × ℝ => -numerator z / eqdMarginal p z), -- @realizes \nu_m(negative weighted marginal derivative divided by marginal)
    (fun z : X × ℝ => p (z, eqdQuantileRaw p q z) / eqdMarginal p z), -- @realizes \nu_\rho(conditional density at the quantile)
    (fun z : X × ℝ =>
      weakIntervalDerivative (fun y => p (z, y)) (eqdQuantileRaw p q z) /
        eqdMarginal p z)) -- @realizes \upsilon_\rho(conditional y derivative at the quantile)

/-- Given [the positive density lower parameter](hyp:hl) and [a law with represented literal joint source slices almost everywhere](hyp:P), [that same law admits a density in the existing full weak EQD domain](goal). A compatible globally joint version is supplied by the existing source-version theorem. -/
lemma source_joint_law_has_weak_density {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (l u CX CY₁ CY₂ : ℝ) (hl : 0 < l)
    (P : {P : ProbabilityMeasure ((X × ℝ) × ℝ) //
      ∃ p, RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p ∧
        EqdJointFamilyBridge.sourceJointDensityDomain μX l u CX CY₁ CY₂ p}) :
    ∃ p, RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P.val p ∧
      EqdWeakDomain μX l u CX CY₁ CY₂ p := by
  obtain ⟨p,hp,hs⟩ := P.property
  obtain ⟨p',hp',hj,_heq⟩ := EqdJointFamilyBridge.law_with_ae_joint_slices_has_global_joint_version
    μX P.val p l u CX CY₁ CY₂ hl hp hs
  exact ⟨p',hp',eqd_smooth_domain_subset_weak μX l u CX CY₁ CY₂ p' hp'.1 hj.1⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint sourceEqdScoreObjects_eq_weak in AlignmentV2PredicateBindings; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Given [the positive density lower parameter](hyp:hl), [a law admitting represented literal joint source slices almost everywhere](hyp:P), and [an interior conditional quantile level](hyp:hq), [the public source-M score tuple is exactly the old weak-domain tuple on the same law after the proved domain inclusion](goal). No uncertainty candidate is removed by this public score-domain repair. -/
lemma sourceEqdScoreObjects_eq_weak {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (l u CX CY₁ CY₂ : ℝ) (hl : 0 < l)
    (P : {P : ProbabilityMeasure ((X × ℝ) × ℝ) //
      ∃ p, RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p ∧
        EqdJointFamilyBridge.sourceJointDensityDomain μX l u CX CY₁ CY₂ p})
    (q : ℝ) (hq : 0 < q ∧ q < 1) (w : X × ℝ → ℝ) :
    SourceEqdScoreObjects μX l u CX CY₁ CY₂ hl P q hq w =
      Definitions.EqdScoreObjects μX l u CX CY₁ CY₂ hl
        ⟨P.val,source_joint_law_has_weak_density μX l u CX CY₁ CY₂ hl P⟩ q hq w :=
  rfl

end Papers.GeneralFunctional.CurrentAlignmentPredicateBindingsV2

