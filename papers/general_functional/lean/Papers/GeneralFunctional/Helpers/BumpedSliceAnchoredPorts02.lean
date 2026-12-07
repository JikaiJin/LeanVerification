module
public import Papers.GeneralFunctional.Helpers.BumpedSliceAnchoredPorts01
public import Papers.GeneralFunctional.Helpers.SourceBumpedSliceOwner

/-!
Fixed-anchor compatible versions for the full bumped-slice invariance and derivative statements.
-/

public section
namespace Papers.GeneralFunctional.BumpedSliceAnchoredPorts
set_option autoImplicit false

section Port_owner_statistical_bump_invariance
open MeasureTheory Filter Set
open scoped ENNReal Topology
open MeasureTheory
open scoped ENNReal
open scoped ENNReal Topology BigOperators
open RawCommonVersionsProposal SupportScopeFollowup SourcePeanoFollowup
-- @env: S3
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
    ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γη : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
open Papers.GeneralFunctional.LawCoveredPeanoSourceRepair
open SourcePeanoRepair SourcePeanoFollowup RawCommonVersionsProposal SupportScopeFollowup
open BumpedSlicePublicScopeReviewProposal NormedBumpedSliceScopeReviewProposal
open LawCoveredPeanoSourceRepair DirectLawL2Transport BumpFiniteModulationComponents

/-- With [a fixed-anchor common-presentation owner](hyp:hOwner), [anchor model membership](hyp:_hMember), [represented raw anchor densities](hyp:hp,hq), [an essentially bounded measurable integrable raw direction](hyp:hd), and [a positive paired measurable partition](hyp:hm,hcells), [statistical nuisance-class invariance on the complete original closed interval implies admitted invariance under every paired-sign modulation for both the auxiliary and regression, retaining the original time cap including its nonpositive case](goal). -/
lemma owner_statistical_bump_invariance_anchored
    (hOwner : BumpedSliceAnchoredOwnerProposal.LocalOwner μ₁ μ₂ μW M model γClass ηClass Γγ Γη valueγ Γ P Q ps qs)
    (_hMember : (P,Q) ∈ model)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q q)
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d)
    (ct : ℝ) (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) :
    (StatisticalInvariantOnClosedInterval μ₁ μ₂ μW model P Q ηClass d ct →
      ∀ signs : Fin m → Bool, AdmittedStatisticalBumpInvariance μ₁ μ₂ μW model P Q
        ηClass d ct (Definitions.GeneralPairedBump m hm cells hcells signs)) ∧
    (StatisticalInvariantOnClosedInterval μ₁ μ₂ μW model P Q (fun R _S => γClass R) d ct →
      ∀ signs : Fin m → Bool, AdmittedStatisticalBumpInvariance μ₁ μ₂ μW model P Q
        (fun R _S => γClass R) d ct (Definitions.GeneralPairedBump m hm cells hcells signs)) := by
  have hRaw : Measurable d.1 ∧ Integrable d.1 ((μ₁.prod μ₂).prod μW) ∧
      Measurable d.2 ∧ Integrable d.2 (μ₁.prod μ₂) :=
    ⟨hd.1.1,hd.1.2.1,hd.2.1,hd.2.2.1⟩
  have hGeneral
      (C : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
        Lp ℝ 2 (μ₁.prod μ₂))
      (Γ0 : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
      (hVersion : ∀ R S f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model R S f g →
        Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (C R S) (rawAlpha Γ0 f g))
      (hInv : StatisticalInvariantOnClosedInterval μ₁ μ₂ μW model P Q C d ct) :
      ∀ signs : Fin m → Bool, AdmittedStatisticalBumpInvariance μ₁ μ₂ μW model P Q
        C d ct (Definitions.GeneralPairedBump m hm cells hcells signs) := by
    by_cases hct : 0 < ct
    · have hFull := (statisticalInvariant_iff_segment_and_class μ₁ μ₂ μW model P Q C d ct).mp hInv
      obtain ⟨p0,q0,u,hp0,hq0,huG,huK,hAll⟩ :=
        hOwner.original p q hp hq d hd ct hct hFull.1
      exact same_frame_statistical_bump_invariance μ₁ μ₂ μW M model P Q p p0 q q0 d u C Γ0 ct
        hp hq hRaw hp0 hq0 huG huK (fun s hs => (hAll s hs).1) hVersion hFull.2 m hm cells hcells
    · intro signs t ht R S hR hS _hMem
      have ht0 : t = 0 := abs_nonpos_iff.mp (ht.trans (le_of_not_gt hct))
      have hRP : R = P := Case1FeasibilityComponents.probability_eq_of_signed _ _ (by simpa [ht0] using hR)
      have hSQ : S = Q := Case1FeasibilityComponents.probability_eq_of_signed _ _ (by simpa [ht0] using hS)
      rw [hRP,hSQ]
  constructor
  · exact hGeneral ηClass Γ (fun R S f g hAd => (hOwner.raw R S f g hAd).2.1)
  · exact hGeneral (fun R _S => γClass R) (fun x f (_g : Z₂ → ℝ) => valueγ x f)
      (fun R S f g hAd => (hOwner.raw R S f g hAd).1)
end Port_owner_statistical_bump_invariance


section Port_owner_statistical_first_bump_transport
open MeasureTheory Filter Set
open scoped ENNReal Topology
open MeasureTheory
open scoped ENNReal
open scoped ENNReal Topology BigOperators
open RawCommonVersionsProposal SupportScopeFollowup SourcePeanoFollowup
-- @env: S3
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
    ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γη : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
open Papers.GeneralFunctional.LawCoveredPeanoSourceRepair
open SourcePeanoRepair SourcePeanoFollowup RawCommonVersionsProposal SupportScopeFollowup
open BumpedSlicePublicScopeReviewProposal NormedBumpedSliceScopeReviewProposal
open LawCoveredPeanoSourceRepair DirectLawL2Transport BumpFiniteModulationComponents

/-- Given [a fixed-anchor compatible owner](hyp:hOwner), [anchor model membership](hyp:_hMember), [represented anchor densities](hyp:hp,hq), and [a positive paired measurable partition](hyp:hm,hcells), [every first derivative of the actual statistical nuisance law curve along a bounded feasible direction transports to each admitted paired-sign modulation, with its L2 derivative multiplied almost everywhere by that sign function; this holds separately for the auxiliary and regression](goal). -/
lemma owner_statistical_first_bump_transport_anchored
    (hOwner : BumpedSliceAnchoredOwnerProposal.LocalOwner μ₁ μ₂ μW M model γClass ηClass Γγ Γη valueγ Γ P Q ps qs)
    (_hMember : (P, Q) ∈ model)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q q)
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) :
    FirstLawBumpTransport μ₁ μ₂ μW model P Q ηClass m hm cells hcells ∧
    FirstLawBumpTransport μ₁ μ₂ μW model P Q (fun R _S => γClass R) m hm cells hcells := by
  have hGeneral
      (C : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
        Lp ℝ 2 (μ₁.prod μ₂))
      (Γ0 : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
      (hVersion : ∀ R S f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model R S f g →
        Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (C R S) (rawAlpha Γ0 f g)) :
      FirstLawBumpTransport μ₁ μ₂ μW model P Q C m hm cells hcells := by
    intro d hd hSegment v hD
    obtain ⟨a,ha,hLaw⟩ := hSegment
    have hRaw := And.intro hd.1.1 (And.intro hd.1.2.1 (And.intro hd.2.1 hd.2.2.1))
    obtain ⟨p0,q0,u,hp0,hq0,huG,huK,hAll⟩ :=
      hOwner.original p q hp hq d hd a ha hLaw
    let F : ℝ → Z₁ × Z₂ → ℝ := fun t =>
      rawAlpha Γ0 (Definitions.affineDensity p0 u.1 t) (Definitions.affineDensity q0 u.2 t)
    have hAd (t : ℝ) (ht : |t| ≤ a) := (hAll t ht).1
    have hV (t : ℝ) (ht : |t| ≤ a) := hVersion _ _ _ _ (hAd t ht)
    have hEq : (fun t => presentationL2 (μ₁.prod μ₂) (F t)) =ᶠ[𝓝 (0 : ℝ)]
        (fun t : ℝ => C
          (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
          (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)) := by
      filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with t ht
      exact BumpLawComponents.Bridge.selected_class _ _ _ (hV t (abs_lt.mpr ht).le)
    have hMem : ∀ᶠ t in 𝓝 (0 : ℝ), MemLp (F t) 2 (μ₁.prod μ₂) := by
      filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with t ht
      exact (hV t (abs_lt.mpr ht).le).2.1
    have hDF : HasDerivAt (fun t => presentationL2 (μ₁.prod μ₂) (F t)) v 0 :=
      hEq.hasDerivAt_iff.mpr hD
    intro signs
    dsimp only
    intro hBumped
    let ψ := Definitions.GeneralPairedBump m hm cells hcells signs
    have hSign (x : Z₁) : ψ x = 1 ∨ ψ x = -1 :=
      sq_eq_one_iff.mp (PairedBumpComponents.bump_square_one hm cells hcells signs x)
    have hψm : Measurable ψ := PairedBumpComponents.bump_measurable hm cells hcells signs
    let ψS : SimpleFunc Z₁ ℝ :=
      ⟨ψ, fun c => hψm (measurableSet_singleton c),
        AEInvariantComponents.paired_bump_range_finite hm cells hcells signs⟩
    let ψZ : SimpleFunc (Z₁ × Z₂) ℝ := ψS.comp Prod.fst measurable_fst
    obtain ⟨_hModMem,vψ,hModD,hAE⟩ :=
      BumpFiniteModulationComponents.simple_time_path (μ₁.prod μ₂) F v hMem hDF ψZ
    obtain ⟨b,hb,hModLaw⟩ := hBumped
    have hModEq : (fun t => presentationL2 (μ₁.prod μ₂) (fun z => F (t*ψZ z) z))
        =ᶠ[𝓝 (0 : ℝ)] (fun t : ℝ => C
            (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) t)
            (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) t)) := by
      have hab : 0 < min a b := lt_min ha hb
      filter_upwards [Ioo_mem_nhds (show -min a b < (0 : ℝ) by linarith) hab] with t ht
      have ht' : |t| < min a b := abs_lt.mpr ht
      have hta : |t| ≤ a := ht'.le.trans (min_le_left _ _)
      have htb : |t| ≤ b := ht'.le.trans (min_le_right _ _)
      obtain ⟨R,S,hR,hS,hRS⟩ := hModLaw t htb
      have hplus := hAd t hta
      have hminus := hAd (-t) (by simpa only [abs_neg] using hta)
      have hRepR := sign_modulated_density_represents ((μ₁.prod μ₂).prod μW) P R _ _
        p p0 d.1 u.1 (fun o => ψ o.1.1) t hp hd.1.2.1 hp0 huG
        (hψm.comp (measurable_fst.comp measurable_fst)) (fun o => hSign o.1.1)
        hplus.2.1 hminus.2.1 (by simpa only [modulateRaw] using hR)
      have hRepS := sign_modulated_density_represents (μ₁.prod μ₂) Q S _ _
        q q0 d.2 u.2 (fun z => ψ z.1) t hq hd.2.2.1 hq0 huK
        (hψm.comp measurable_fst) (fun z => hSign z.1)
        hplus.2.2.1 hminus.2.2.1 (by simpa only [modulateRaw] using hS)
      have hModAd := sign_modulated_admissible μ₁ μ₂ μW M model R _ _ S _ _ p0 q0 u ψ t
        hSign hplus hminus hRepR hRepS hRS
      have hCurve : (fun z => F (t*ψZ z) z) =
          rawAlpha Γ0 (Definitions.affineDensity p0 (modulateRaw ψ u).1 t)
            (Definitions.affineDensity q0 (modulateRaw ψ u).2 t) := by
        funext z
        exact (modulated_alpha_path_eq Γ0 p0 u.1 q0 u.2 ψ t z).symm
      rw [hCurve]
      have hPR := signedPathLaw_realizes P
        (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) t ⟨R,hR⟩
      have hQS := signedPathLaw_realizes Q
        ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) t ⟨S,hS⟩
      have hRP := Case1FeasibilityComponents.probability_eq_of_signed _ _ (hPR.trans hR.symm)
      have hSQ := Case1FeasibilityComponents.probability_eq_of_signed _ _ (hQS.trans hS.symm)
      change _ = C _ _
      rw [hRP,hSQ]
      exact BumpLawComponents.Bridge.selected_class _ _ _ (hVersion R S _ _ hModAd)
    exact ⟨vψ,hModEq.hasDerivAt_iff.mp hModD,hAE⟩
  constructor
  · exact hGeneral ηClass Γ (fun R S f g hAd => (hOwner.raw R S f g hAd).2.1)
  · exact hGeneral (fun R _S => γClass R) (fun x f (_g : Z₂ → ℝ) => valueγ x f)
      (fun R S f g hAd => (hOwner.raw R S f g hAd).1)
end Port_owner_statistical_first_bump_transport


section Port_owner_sign_curve_eventually_eq
open MeasureTheory Filter Set
open scoped ENNReal Topology
open MeasureTheory
open scoped ENNReal
open scoped ENNReal Topology BigOperators
open scoped ENNReal NNReal Topology Classical
open RawCommonVersionsProposal SupportScopeFollowup SourcePeanoRepair
open BumpedSlicePublicScopeReviewProposal LawCoveredPeanoSourceRepair
open BumpFiniteModulationComponents
-- @env: S3
variable {X : Type*} [MeasurableSpace X]
-- @env: S3
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
    ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γη : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
open Papers.GeneralFunctional.DirectLawL2Transport
open SourcePeanoRepair SourcePeanoFollowup RawCommonVersionsProposal SupportScopeFollowup
open BumpedSlicePublicScopeReviewProposal NormedBumpedSliceScopeReviewProposal
open LawCoveredPeanoSourceRepair DirectLawL2Transport BumpFiniteModulationComponents

/-- Assume [the fixed-anchor compatible owner](hyp:hOwner), [anchor model membership](hyp:_hMember), [represented raw anchor densities](hyp:hp,hq), and [agreement of the raw nuisance evaluator with the same statistical L2 class on every admissible presentation](hyp:hVersion). For [an essentially bounded measurable integrable direction](hyp:hd) with [a positive feasible original segment](hyp:hSegment), [a measurable sign function](hyp:hψm) taking [only the values minus one and one](hyp:hSign), [a measurable positive-sign region](hyp:hS), and [a positive feasible modulated segment](hyp:hBumped), [the modulated law-class curve near zero is the original curve restricted to the positive-sign region plus its negative-time curve restricted to the complement](goal). -/
lemma owner_sign_curve_eventually_eq_anchored
    (hOwner : BumpedSliceAnchoredOwnerProposal.LocalOwner μ₁ μ₂ μW M model γClass ηClass Γγ Γη valueγ Γ P Q ps qs)
    (_hMember : (P,Q) ∈ model)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q q)
    (C : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂))
    (Γ0 : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hVersion : ∀ R S f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model R S f g →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (C R S) (rawAlpha Γ0 f g))
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d)
    (hSegment : ∃ a : ℝ, 0 < a ∧ LawSegment μ₁ μ₂ μW model P Q d a)
    (ψ : Z₁ → ℝ) (hψm : Measurable ψ) (hSign : ∀ x, ψ x = 1 ∨ ψ x = -1)
    (hS : MeasurableSet {z : Z₁ × Z₂ | ψ z.1 = 1})
    (hBumped : ∃ b : ℝ, 0 < b ∧
      LawSegment μ₁ μ₂ μW model P Q (modulateRaw ψ d) b) :
    (fun t => rawCurve μ₁ μ₂ μW C P Q (modulateRaw ψ d) t) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => cutOperator (μ₁.prod μ₂) {z : Z₁ × Z₂ | ψ z.1 = 1} hS
          (rawCurve μ₁ μ₂ μW C P Q d t) +
        cutOperator (μ₁.prod μ₂) {z : Z₁ × Z₂ | ψ z.1 = 1}ᶜ hS.compl
          (rawCurve μ₁ μ₂ μW C P Q d (-t))) := by
  obtain ⟨a,ha,hLaw⟩ := hSegment
  have hRaw := And.intro hd.1.1 (And.intro hd.1.2.1 (And.intro hd.2.1 hd.2.2.1))
  obtain ⟨p0,q0,u,hp0,hq0,huG,huK,hAll⟩ :=
    hOwner.original p q hp hq d hd a ha hLaw
  let F : ℝ → Z₁ × Z₂ → ℝ := fun t =>
    rawAlpha Γ0 (Definitions.affineDensity p0 u.1 t) (Definitions.affineDensity q0 u.2 t)
  have hAd (t : ℝ) (ht : |t| ≤ a) := (hAll t ht).1
  have hV (t : ℝ) (ht : |t| ≤ a) := hVersion _ _ _ _ (hAd t ht)
  obtain ⟨b,hb,hModLaw⟩ := hBumped
  have hModEq : (fun t => presentationL2 (μ₁.prod μ₂) (fun z => F (t*ψ z.1) z))
      =ᶠ[𝓝 (0 : ℝ)] (fun t : ℝ => C
          (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) t)
          (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) t)) := by
    have hab : 0 < min a b := lt_min ha hb
    filter_upwards [Ioo_mem_nhds (show -min a b < (0 : ℝ) by linarith) hab] with t ht
    have ht' : |t| < min a b := abs_lt.mpr ht
    have hta : |t| ≤ a := ht'.le.trans (min_le_left _ _)
    have htb : |t| ≤ b := ht'.le.trans (min_le_right _ _)
    obtain ⟨R,S,hR,hS,hRS⟩ := hModLaw t htb
    have hplus := hAd t hta
    have hminus := hAd (-t) (by simpa only [abs_neg] using hta)
    have hRepR := sign_modulated_density_represents ((μ₁.prod μ₂).prod μW) P R _ _
      p p0 d.1 u.1 (fun o => ψ o.1.1) t hp hd.1.2.1 hp0 huG
      (hψm.comp (measurable_fst.comp measurable_fst)) (fun o => hSign o.1.1)
      hplus.2.1 hminus.2.1 (by simpa only [modulateRaw] using hR)
    have hRepS := sign_modulated_density_represents (μ₁.prod μ₂) Q S _ _
      q q0 d.2 u.2 (fun z => ψ z.1) t hq hd.2.2.1 hq0 huK
      (hψm.comp measurable_fst) (fun z => hSign z.1)
      hplus.2.2.1 hminus.2.2.1 (by simpa only [modulateRaw] using hS)
    have hModAd := sign_modulated_admissible μ₁ μ₂ μW M model R _ _ S _ _ p0 q0 u ψ t
      hSign hplus hminus hRepR hRepS hRS
    have hCurve : (fun z => F (t*ψ z.1) z) =
        rawAlpha Γ0 (Definitions.affineDensity p0 (modulateRaw ψ u).1 t)
          (Definitions.affineDensity q0 (modulateRaw ψ u).2 t) := by
      funext z
      exact (modulated_alpha_path_eq Γ0 p0 u.1 q0 u.2 ψ t z).symm
    rw [hCurve]
    have hPR := signedPathLaw_realizes P
      (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) t ⟨R,hR⟩
    have hQS := signedPathLaw_realizes Q
      ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) t ⟨S,hS⟩
    have hRP := Case1FeasibilityComponents.probability_eq_of_signed _ _ (hPR.trans hR.symm)
    have hSQ := Case1FeasibilityComponents.probability_eq_of_signed _ _ (hQS.trans hS.symm)
    change _ = C _ _
    rw [hRP,hSQ]
    exact BumpLawComponents.Bridge.selected_class _ _ _ (hVersion R S _ _ hModAd)
  filter_upwards [hModEq,
    Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with t ht htA
  have hta : |t| ≤ a := (abs_lt.mpr htA).le
  have hPlus := BumpLawComponents.Bridge.selected_class _ _ _ (hV t hta)
  have hMinus := BumpLawComponents.Bridge.selected_class _ _ _
    (hV (-t) (by simpa only [abs_neg] using hta))
  let S : Set (Z₁ × Z₂) := {z | ψ z.1 = 1}
  have hFun : (fun z => F (t * ψ z.1) z) = S.piecewise (F t) (F (-t)) := by
    funext z
    by_cases hz : ψ z.1 = 1
    · simp [S,Set.piecewise,hz]
    · have hn : ψ z.1 = -1 := (hSign z.1).resolve_left hz
      simp only [Set.piecewise, if_neg (show z ∉ S from hz), hn, mul_neg_one]
  calc
    rawCurve μ₁ μ₂ μW C P Q (modulateRaw ψ d) t =
        presentationL2 (μ₁.prod μ₂) (fun z => F (t * ψ z.1) z) := ht.symm
    _ = cutOperator (μ₁.prod μ₂) S hS (presentationL2 (μ₁.prod μ₂) (F t)) +
        cutOperator (μ₁.prod μ₂) Sᶜ hS.compl
          (presentationL2 (μ₁.prod μ₂) (F (-t))) := by
      rw [hFun]
      exact presentation_piecewise _ S hS _ _ (hV t hta).2.1
        (hV (-t) (by simpa only [abs_neg] using hta)).2.1
    _ = _ := by rw [hPlus,hMinus]; rfl
end Port_owner_sign_curve_eventually_eq


section Port_owner_second_difference_transport
open MeasureTheory Filter Set
open scoped ENNReal Topology
open MeasureTheory
open scoped ENNReal
open scoped ENNReal Topology BigOperators
open scoped ENNReal NNReal Topology Classical
open RawCommonVersionsProposal SupportScopeFollowup SourcePeanoRepair
open BumpedSlicePublicScopeReviewProposal LawCoveredPeanoSourceRepair
open BumpFiniteModulationComponents
-- @env: S3
variable {X : Type*} [MeasurableSpace X]
-- @env: S3
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
    ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γη : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
open Papers.GeneralFunctional.DirectLawL2Transport
open SourcePeanoRepair SourcePeanoFollowup RawCommonVersionsProposal SupportScopeFollowup
open BumpedSlicePublicScopeReviewProposal NormedBumpedSliceScopeReviewProposal
open LawCoveredPeanoSourceRepair DirectLawL2Transport BumpFiniteModulationComponents

/-- Under [the fixed-anchor compatible owner](hyp:hOwner), [anchor model membership](hyp:hMember), [represented anchor densities](hyp:hp,hq), and [raw-to-statistical L2 agreement on every admissible presentation](hyp:hVersion), consider [a bounded feasible two-direction request](hyp:request). If [a measurable multiplier](hyp:hψm) has [only minus-one and one values](hyp:hSign), [its positive region is measurable](hyp:hS), [the modulated directions have the required actual law paths](hyp:hBumped), and [the original mixed second-difference quotient converges in L2 to the given coefficient](hyp:hLimit), [the modulated mixed quotient has the corresponding cut-operator limit](goal). -/
lemma owner_second_difference_transport_anchored
    (hOwner : BumpedSliceAnchoredOwnerProposal.LocalOwner μ₁ μ₂ μW M model γClass ηClass Γγ Γη valueγ Γ P Q ps qs)
    (hMember : (P,Q) ∈ model)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q q)
    (C : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂))
    (Γ0 : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hVersion : ∀ R S f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model R S f g →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (C R S) (rawAlpha Γ0 f g))
    (request : LawPairRequest μ₁ μ₂ μW model P Q)
    (ψ : Z₁ → ℝ) (hψm : Measurable ψ) (hSign : ∀ x, ψ x = 1 ∨ ψ x = -1)
    (hS : MeasurableSet {z : Z₁ × Z₂ | ψ z.1 = 1})
    (hBumped : SourceBk4Natural μ₁ μ₂ μW model P Q request.d (some request.e) ψ)
    (v : Lp ℝ 2 (μ₁.prod μ₂))
    (hLimit : LawSecondDifferenceLimit μ₁ μ₂ μW C P Q
      (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW request.d)
      (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW request.e) v) :
    LawSecondDifferenceLimit μ₁ μ₂ μW C P Q
      (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW (modulateRaw ψ request.d))
      (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW (modulateRaw ψ request.e)) v := by
  have hsquare (x : Z₁) : ψ x ^ 2 = 1 := by rcases hSign x with h|h <;> simp [h]
  have hbd := boundedRawPair_sign μ₁ μ₂ μW request.d request.bounded_d ψ hψm hsquare
  have hbe := boundedRawPair_sign μ₁ μ₂ μW request.e request.bounded_e ψ hψm hsquare
  have hde := boundedRawPair_add _ _ request.d request.e request.bounded_d request.bounded_e
  have hOriginal := rectangle_segments μ₁ μ₂ μW model P Q request.d request.e
    request.bounded_d request.bounded_e request.a request.b request.positive_a
    request.positive_b request.rectangle
  obtain ⟨r,hr,hRect⟩ := hBumped
  have hModified := rectangle_segments μ₁ μ₂ μW model P Q
    (modulateRaw ψ request.d) (modulateRaw ψ request.e) hbd hbe r r hr hr hRect
  have hdCurve := Papers.GeneralFunctional.BumpedSliceAnchoredPorts.owner_sign_curve_eventually_eq_anchored μ₁ μ₂ μW M model ps qs γClass ηClass
    Γγ Γη valueγ Γ P Q p q hOwner hMember hp hq C Γ0 hVersion request.d
    request.bounded_d ⟨request.a,request.positive_a,hOriginal.1⟩ ψ hψm hSign hS
    ⟨r,hr,hModified.1⟩
  have heCurve := Papers.GeneralFunctional.BumpedSliceAnchoredPorts.owner_sign_curve_eventually_eq_anchored μ₁ μ₂ μW M model ps qs γClass ηClass
    Γγ Γη valueγ Γ P Q p q hOwner hMember hp hq C Γ0 hVersion request.e
    request.bounded_e ⟨request.b,request.positive_b,hOriginal.2.1⟩ ψ hψm hSign hS
    ⟨r,hr,hModified.2.1⟩
  have hsumSegment : ∃ b : ℝ, 0 < b ∧ LawSegment μ₁ μ₂ μW model P Q
      (modulateRaw ψ (request.d+request.e)) b := by
    refine ⟨min r r,lt_min hr hr,?_⟩
    rw [modulateRaw_add]
    exact hModified.2.2
  have hsumCurve := Papers.GeneralFunctional.BumpedSliceAnchoredPorts.owner_sign_curve_eventually_eq_anchored μ₁ μ₂ μW M model ps qs γClass ηClass
    Γγ Γη valueγ Γ P Q p q hOwner hMember hp hq C Γ0 hVersion (request.d+request.e)
    hde ⟨min request.a request.b,lt_min request.positive_a request.positive_b,hOriginal.2.2⟩
    ψ hψm hSign hS hsumSegment
  have hNorm : Tendsto (mixedQ (μ₁.prod μ₂) (C P Q)
      (rawCurve μ₁ μ₂ μW C P Q (request.d+request.e))
      (rawCurve μ₁ μ₂ μW C P Q request.d)
      (rawCurve μ₁ μ₂ μW C P Q request.e)) (𝓝[≠] (0 : ℝ)) (𝓝 v) := by
    unfold mixedQ rawCurve
    simpa only [LawSecondDifferenceLimit,LawCoveredPeanoSourceRepair.directionMeasures,
      mixedQ,rawCurve,Prod.fst_add,Prod.snd_add,
      withDensityᵥ_add request.bounded_d.1.2.1 request.bounded_e.1.2.1,
      withDensityᵥ_add request.bounded_d.2.2.1 request.bounded_e.2.2.1] using hLimit
  have hResult := spliced_second_limit (μ₁.prod μ₂) _ hS (C P Q) v
    _ _ _ _ _ _ hsumCurve hdCurve heCurve hNorm
  unfold mixedQ rawCurve at hResult
  simpa only [LawSecondDifferenceLimit,LawCoveredPeanoSourceRepair.directionMeasures,
    mixedQ,rawCurve,modulateRaw_add,Prod.fst_add,Prod.snd_add,
    withDensityᵥ_add hbd.1.2.1 hbe.1.2.1,
    withDensityᵥ_add hbd.2.2.1 hbe.2.2.1] using hResult
end Port_owner_second_difference_transport


section Port_owner_statistical_second_bump_transport
open MeasureTheory Filter Set
open scoped ENNReal Topology
open MeasureTheory
open scoped ENNReal
open scoped ENNReal Topology BigOperators
open scoped ENNReal NNReal Topology Classical
open RawCommonVersionsProposal SupportScopeFollowup SourcePeanoRepair
open BumpedSlicePublicScopeReviewProposal LawCoveredPeanoSourceRepair
open BumpFiniteModulationComponents
-- @env: S3
variable {X : Type*} [MeasurableSpace X]
-- @env: S3
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
    ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γη : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
open Papers.GeneralFunctional.DirectLawL2Transport
open SourcePeanoRepair SourcePeanoFollowup RawCommonVersionsProposal SupportScopeFollowup
open BumpedSlicePublicScopeReviewProposal NormedBumpedSliceScopeReviewProposal
open LawCoveredPeanoSourceRepair DirectLawL2Transport BumpFiniteModulationComponents

/-- For [a fixed-anchor compatible owner](hyp:hOwner), [anchor model membership](hyp:hMember), [represented anchor densities](hyp:hp,hq), and [a positive paired measurable partition](hyp:hm,hcells), [each actual-law mixed second-difference L2 limit along bounded feasible directions transports directly to every admitted paired-sign modulation, and its coefficient agrees almost everywhere with the original coefficient because the squared sign equals one; the result holds for both auxiliary and regression classes](goal). -/
lemma owner_statistical_second_bump_transport_anchored
    (hOwner : BumpedSliceAnchoredOwnerProposal.LocalOwner μ₁ μ₂ μW M model γClass ηClass Γγ Γη valueγ Γ P Q ps qs)
    (hMember : (P,Q) ∈ model)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q q)
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) :
    DirectSecondLawBumpTransport μ₁ μ₂ μW model P Q ηClass m hm cells hcells ∧
    DirectSecondLawBumpTransport μ₁ μ₂ μW model P Q
      (fun R _S => γClass R) m hm cells hcells := by
  have hGeneral (C : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂))
      (Γ0 : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
      (hVersion : ∀ R S f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model R S f g →
        Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (C R S) (rawAlpha Γ0 f g)) :
      DirectSecondLawBumpTransport μ₁ μ₂ μW model P Q C m hm cells hcells := by
    intro request v hLimit signs
    dsimp only
    intro hBumped
    let ψ := Definitions.GeneralPairedBump m hm cells hcells signs
    have hψ : Measurable ψ := PairedBumpComponents.bump_measurable hm cells hcells signs
    have hsquare (x : Z₁) : ψ x ^ 2 = 1 :=
      PairedBumpComponents.bump_square_one hm cells hcells signs x
    have hSign (x : Z₁) : ψ x = 1 ∨ ψ x = -1 := sq_eq_one_iff.mp (hsquare x)
    have hS : MeasurableSet {z : Z₁ × Z₂ | ψ z.1 = 1} :=
      measurableSet_eq_fun (hψ.comp measurable_fst) measurable_const
    refine ⟨Papers.GeneralFunctional.BumpedSliceAnchoredPorts.owner_second_difference_transport_anchored μ₁ μ₂ μW M model ps qs γClass ηClass
      Γγ Γη valueγ Γ P Q p q hOwner hMember hp hq C Γ0 hVersion request ψ
      hψ hSign hS hBumped v hLimit,?_⟩
    exact Filter.Eventually.of_forall (fun z => by
      change v z = ψ z.1 ^ 2 * v z
      rw [hsquare z.1,one_mul])
  constructor
  · exact hGeneral ηClass Γ (fun R S f g hAd => (hOwner.raw R S f g hAd).2.1)
  · exact hGeneral (fun R _S => γClass R) (fun x f (_g : Z₂ → ℝ) => valueγ x f)
      (fun R S f g hAd => (hOwner.raw R S f g hAd).1)
end Port_owner_statistical_second_bump_transport


section Port_SourceBumpedSliceDirectL2
open MeasureTheory Filter Set
open scoped ENNReal Topology
open MeasureTheory
open scoped ENNReal
open scoped ENNReal Topology BigOperators
open scoped ENNReal NNReal Topology Classical
open DirectLawL2Transport
open SupportScopeFollowup SourcePeanoRepair SourcePeanoFollowup
open BumpedSlicePublicScopeReviewProposal NormedBumpedSliceScopeReviewProposal RawCommonVersionsProposal
-- @env: S3
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
    ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γη : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞) (r : ℝ)
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
open Papers.GeneralFunctional.LawCoveredPeanoSourceRepair
open SourcePeanoRepair SourcePeanoFollowup RawCommonVersionsProposal SupportScopeFollowup
open BumpedSlicePublicScopeReviewProposal NormedBumpedSliceScopeReviewProposal
open LawCoveredPeanoSourceRepair DirectLawL2Transport BumpFiniteModulationComponents

/-- Assume [convex integrable slices](hyp:h_sliceClass), [global and fibre nuisance slice dependence](hyp:h_slice), [the auxiliary's almost-everywhere dependence](hyp:h_dependence), [the accepted common-presentation owner at this anchor](hyp:h_owner), [both direction gauges and their axioms](hyp:h_normG,h_normK), [their bounded-modulation bounds](hyp:h_modG,h_modK), [anchor model membership](hyp:hMember), and [valid raw anchor representations](hyp:hp,hq). For [two bounded measurable integrable raw directions](hyp:hd,he), [the original feasible perturbation](hyp:hPerturbation), [positive rectangle radii](hyp:ha,hb), [the whole actual-law rectangle](hyp:hLaw), and [a positive paired measurable partition](hyp:hm,hcells), [one common frame retains the full raw and conditional Peano and derivative assertions and equivalent modulation guards, statistical invariance transports on its full cap, and actual first and mixed second-difference L2 limits transport directly for both nuisance classes, including the conditional target-section-zero specialization](goal). -/
-- keep: Earlier anchored direct-L2 bump interface retained with its complete
-- original-presentation hypotheses.
lemma SourceBumpedSliceDirectL2_anchored
    (h_sliceClass : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model
      γClass ηClass Γγ Γη valueγ Γ)
    (h_dependence : AEScopeSourcePredicatesDraft.SourceBumpedSliceDependenceAE
      μ₁ μ₂ μW M model ηClass Γ)
    (h_owner : Assumptions.SourceBkOwner1AtAnchorCompatible μ₁ μ₂ μW M model
      γClass ηClass Γγ Γη valueγ Γ (fun _ => p) (fun _ => q) P Q)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_modG : BumpPresentationComponents.Family.NormModulation
      ((μ₁.prod μ₂).prod μW) (fun o => o.1.1) normG)
    (h_modK : BumpPresentationComponents.Family.NormModulation (μ₁.prod μ₂) Prod.fst normK)
    (hMember : (P,Q)∈model)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q q)
    (d e : RawDirection (Z₁ × Z₂) W)
    (hd : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d)
    (he : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) e)
    (hPerturbation : Assumptions.BumpedSlicePerturbation
      ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) ps qs model P Q d)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hLaw : LawRectangle μ₁ μ₂ μW model P Q d e a b)
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) (ct : ℝ) :
    (∃ F : NaturalCompatiblePairFrame μ₁ μ₂ μW M model P Q p q d e,
      LegacyBumpedSliceConclusion
        (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (model := model)
        (ps := ps) (qs := qs) (γClass := γClass) (ηClass := ηClass)
        (valueγ := valueγ) (Γ := Γ) (normG := normG) (normK := normK)
        (phat := F.p0) (qhat := F.q0) (r := r) (P := P) (Q := Q) (p := F.p0) (q := F.q0)
        F.u F.v m hm cells hcells ct ∧
      FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 Γ F.u F.v m hm cells hcells ct ∧
      FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0
        (fun z f (_g : Z₂ → ℝ) => valueγ z f) F.u F.v m hm cells hcells ct ∧
      (AEScopeSourcePredicatesDraft.CanonicalPin67AE μ₂ M Γ →
        FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0
          (fun z f (_g : Z₂ → ℝ) => Γ z f (fun _ => 0)) F.u F.v m hm cells hcells ct) ∧
      (∀ ψ : Z₁ → ℝ, SourceBk4Natural μ₁ μ₂ μW model P Q d none ψ ↔
        SourceBk4Natural μ₁ μ₂ μW model P Q F.u none ψ) ∧
      (∀ ψ : Z₁ → ℝ, SourceBk4Natural μ₁ μ₂ μW model P Q d (some e) ψ ↔
        SourceBk4Natural μ₁ μ₂ μW model P Q F.u (some F.v) ψ)) ∧
    (StatisticalInvariantOnClosedInterval μ₁ μ₂ μW model P Q ηClass d ct →
      ∀ signs : Fin m → Bool, AdmittedStatisticalBumpInvariance μ₁ μ₂ μW model P Q
        ηClass d ct (Definitions.GeneralPairedBump m hm cells hcells signs)) ∧
    (StatisticalInvariantOnClosedInterval μ₁ μ₂ μW model P Q (fun R _S => γClass R) d ct →
      ∀ signs : Fin m → Bool, AdmittedStatisticalBumpInvariance μ₁ μ₂ μW model P Q
        (fun R _S => γClass R) d ct (Definitions.GeneralPairedBump m hm cells hcells signs)) ∧
    FirstLawBumpTransport μ₁ μ₂ μW model P Q ηClass m hm cells hcells ∧
    FirstLawBumpTransport μ₁ μ₂ μW model P Q (fun R _S => γClass R) m hm cells hcells ∧
    (AEScopeSourcePredicatesDraft.CanonicalPin67AE μ₂ M Γ →
      (∀ x f g, f ∈ M → Integrable g μ₂ →
        Γ x f (fun _ => 0) =ᵐ[μ₂] Γ x f g) ∧
      FirstLawBumpTransport μ₁ μ₂ μW model P Q ηClass m hm cells hcells) ∧
    DirectSecondLawBumpTransport μ₁ μ₂ μW model P Q ηClass m hm cells hcells ∧
    DirectSecondLawBumpTransport μ₁ μ₂ μW model P Q (fun R _S => γClass R) m hm cells hcells ∧
    (AEScopeSourcePredicatesDraft.CanonicalPin67AE μ₂ M Γ →
      (∀ x f g, f ∈ M → Integrable g μ₂ →
        Γ x f (fun _ => 0) =ᵐ[μ₂] Γ x f g) ∧
      DirectSecondLawBumpTransport μ₁ μ₂ μW model P Q ηClass m hm cells hcells) := by
  have hLocal := BumpedSliceAnchoredOwnerProposal.localOwner_of_source
    μ₁ μ₂ μW M model γClass ηClass Γγ Γη valueγ Γ P Q ps qs
    (fun _ => p) (fun _ => q) h_owner hMember hp hq
  have hFrame := Papers.GeneralFunctional.BumpedSliceAnchoredPorts.SourceBumpedSliceAnyLawPair_anchored
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (model := model)
    (ps := ps) (qs := qs) (γClass := γClass) (ηClass := ηClass)
    (Γγ := Γγ) (Γη := Γη) (valueγ := valueγ) (Γ := Γ)
    (normG := normG) (normK := normK) (r := r) (P := P) (Q := Q) (p := p) (q := q)
    h_sliceClass h_slice h_dependence hLocal h_normG h_normK h_modG h_modK
    hMember hp hq d e hd he hPerturbation a b ha hb hLaw m hm cells hcells ct
  have hInv := Papers.GeneralFunctional.BumpedSliceAnchoredPorts.owner_statistical_bump_invariance_anchored
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (model := model)
    (ps := ps) (qs := qs) (γClass := γClass) (ηClass := ηClass)
    (Γγ := Γγ) (Γη := Γη) (valueγ := valueγ) (Γ := Γ)
    (P := P) (Q := Q) (p := p) (q := q)
    hLocal hMember hp hq d hd ct m hm cells hcells
  have hFirst := Papers.GeneralFunctional.BumpedSliceAnchoredPorts.owner_statistical_first_bump_transport_anchored
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (model := model)
    (ps := ps) (qs := qs) (γClass := γClass) (ηClass := ηClass)
    (Γγ := Γγ) (Γη := Γη) (valueγ := valueγ) (Γ := Γ)
    (P := P) (Q := Q) (p := p) (q := q)
    hLocal hMember hp hq m hm cells hcells
  have hSecond := Papers.GeneralFunctional.BumpedSliceAnchoredPorts.owner_statistical_second_bump_transport_anchored
    μ₁ μ₂ μW M model ps qs γClass ηClass Γγ Γη valueγ Γ P Q p q
    hLocal hMember hp hq m hm cells hcells
  have hQFree (hPin : AEScopeSourcePredicatesDraft.CanonicalPin67AE μ₂ M Γ) :
      ∀ x f g, f ∈ M → Integrable g μ₂ →
        Γ x f (fun _ => 0) =ᵐ[μ₂] Γ x f g := by
    intro x f g hf hg
    exact hPin x f (fun _ => 0) g
      ⟨hf,integrable_zero Z₂ ℝ μ₂⟩ ⟨hf,hg⟩
  exact ⟨hFrame,hInv.1,hInv.2,hFirst.1,hFirst.2,
    (fun hPin => ⟨hQFree hPin,hFirst.1⟩),hSecond.1,hSecond.2,
    (fun hPin => ⟨hQFree hPin,hSecond.1⟩)⟩
end Port_SourceBumpedSliceDirectL2

end Papers.GeneralFunctional.BumpedSliceAnchoredPorts
