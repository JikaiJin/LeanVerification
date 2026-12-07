module
public import Papers.GeneralFunctional.Helpers.PopulationBumpedSliceOwner
public import Papers.GeneralFunctional.Helpers.PopulationBumpedSliceReadings
public import Papers.GeneralFunctional.Helpers.PopulationSecondTransport

/-! Compatible-owner sign splices and mixed limits in the actual anchor population space. -/
public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Papers.GeneralFunctional.PopulationBumpTransport
open RawCommonVersionsProposal SupportScopeFollowup LawCoveredPeanoSourceRepair
open DirectLawL2Transport BumpFiniteModulationComponents PopulationBumpedSliceReadings
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (ηClass : (R : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
    ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 R)
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γη : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)

/-- Suppose [a compatible local owner supplies common nuisance versions](hyp:hOwner), [the training and target densities represent the baseline laws](hyp:hp,hq), [the raw auxiliary evaluator represents the chosen population class at every admissible presentation](hyp:hVersion), [the direction pair is measurable, integrable, and essentially bounded](hyp:hd), and [it admits a positive two-sided model-law segment](hyp:hSegment). If [the multiplier is measurable](hyp:hψm), [takes only plus and minus one](hyp:hSign), [has a measurable positive-sign covariate cell](hyp:hS), and [the modulated direction admits a positive two-sided model-law segment](hyp:hBumped), then [near zero the modulated anchor nuisance equals the original nuisance at positive time on the positive cell and at negative time on its complement](goal). -/
-- @node: owner_population_sign_curve_eventually_eq
lemma owner_population_sign_curve_eventually_eq
    (hOwner : PopulationBumpedSliceOwner.LocalOwner μ₁ μ₂ μW M model
      γClass ηClass Γγ Γη valueγ Γ P Q ps qs)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q q)
    (C : (R : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) →
      PopulationL2 R)
    (Γ0 : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hVersion : ∀ R S f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model R S f g →
      Assumptions.IsSelectedL2Version (trainingMarginal R : Measure (Z₁ × Z₂))
        (C R S) (rawAlpha Γ0 f g))
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d)
    (hSegment : ∃ a : ℝ, 0 < a ∧ LawSegment μ₁ μ₂ μW model P Q d a)
    (ψ : Z₁ → ℝ) (hψm : Measurable ψ) (hSign : ∀ x, ψ x = 1 ∨ ψ x = -1)
    (hS : MeasurableSet {z : Z₁ × Z₂ | ψ z.1 = 1})
    (hBumped : ∃ b : ℝ, 0 < b ∧
      LawSegment μ₁ μ₂ μW model P Q (modulateRaw ψ d) b) :
    (fun t => anchorNuisance P C
      (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) t)
      (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) t)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => cutOperator (trainingMarginal P : Measure (Z₁ × Z₂))
          {z : Z₁ × Z₂ | ψ z.1 = 1} hS
          (anchorNuisance P C
            (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
            (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)) +
        cutOperator (trainingMarginal P : Measure (Z₁ × Z₂))
          {z : Z₁ × Z₂ | ψ z.1 = 1}ᶜ hS.compl
          (anchorNuisance P C
            (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) (-t))
            (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) (-t)))) := by
  obtain ⟨a,ha,hLaw⟩ := hSegment
  obtain ⟨p0,q0,u,hp0,hq0,huG,huK,hAll⟩ :=
    hOwner.original p q hp hq d hd a ha hLaw
  let F : ℝ → Z₁ × Z₂ → ℝ := fun t =>
    rawAlpha Γ0 (Definitions.affineDensity p0 u.1 t) (Definitions.affineDensity q0 u.2 t)
  have hAd (t : ℝ) (ht : |t| ≤ a) := (hAll t ht).1
  have hV (t : ℝ) (ht : |t| ≤ a) := hVersion _ _ _ _ (hAd t ht)
  obtain ⟨b,hb,hModLaw⟩ := hBumped
  have hModV (t : ℝ) (ht : |t| ≤ min a b) :
      Assumptions.IsSelectedL2Version
        (trainingMarginal (signedPathLaw P
          (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) t) : Measure (Z₁ × Z₂))
        (C (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) t)
          (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) t))
        (fun z => F (t * ψ z.1) z) := by
    have hta : |t| ≤ a := ht.trans (min_le_left _ _)
    have htb : |t| ≤ b := ht.trans (min_le_right _ _)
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
    rw [hRP,hSQ]
    exact hVersion R S _ _ hModAd
  exact PopulationAnchorTransport.sign_curve_eventually_eq P
    (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)
    (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1)
    (fun t => signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
    (fun t => signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) t)
    a (min a b) ha (lt_min ha hb)
    (fun t ht => by
      obtain ⟨R,S,hR,hQ,hMem⟩ := hLaw t ht
      exact signedPathLaw_realizes P _ t ⟨R,hR⟩)
    (fun t ht => by
      obtain ⟨R,S,hR,hQ,hMem⟩ := hModLaw t (ht.trans (min_le_right _ _))
      exact signedPathLaw_realizes P _ t ⟨R,hR⟩)
    (fun t => C (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
      (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t))
    (fun t => C (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) t)
      (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) t))
    F (fun z => ψ z.1) (fun z => hSign z.1) hS hV hModV

/-- Suppose [a compatible local owner supplies common nuisance versions](hyp:hOwner), [the baseline densities represent the training and target laws](hyp:hp,hq), [the raw evaluator represents the chosen population class at every admissible presentation](hyp:hVersion), [the direction is measurable, integrable, and essentially bounded](hyp:hd), and [the original path admits a positive two-sided model-law segment](hyp:hSegment). If [the multiplier is measurable](hyp:hψm), [takes only plus and minus one](hyp:hSign), [has a measurable positive-sign cell](hyp:hS), [its modulated path admits a positive two-sided model-law segment](hyp:hBumped), and [the original anchor nuisance has the proposed derivative at zero](hyp:hD), then [the modulated anchor nuisance has a derivative at zero equal almost everywhere to the multiplier times the original derivative](goal). -/
-- @node: owner_population_first_derivative_transport
lemma owner_population_first_derivative_transport
    (hOwner : PopulationBumpedSliceOwner.LocalOwner μ₁ μ₂ μW M model
      γClass ηClass Γγ Γη valueγ Γ P Q ps qs)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q q)
    (C : (R : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) →
      PopulationL2 R)
    (Γ0 : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hVersion : ∀ R S f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model R S f g →
      Assumptions.IsSelectedL2Version (trainingMarginal R : Measure (Z₁ × Z₂))
        (C R S) (rawAlpha Γ0 f g))
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d)
    (hSegment : ∃ a : ℝ, 0 < a ∧ LawSegment μ₁ μ₂ μW model P Q d a)
    (ψ : Z₁ → ℝ) (hψm : Measurable ψ) (hSign : ∀ x, ψ x = 1 ∨ ψ x = -1)
    (hS : MeasurableSet {z : Z₁ × Z₂ | ψ z.1 = 1})
    (hBumped : ∃ b : ℝ, 0 < b ∧ LawSegment μ₁ μ₂ μW model P Q (modulateRaw ψ d) b)
    (v : PopulationL2 P)
    (hD : HasDerivAt (fun t => anchorNuisance P C
      (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
      (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)) v 0) :
    ∃ vψ : PopulationL2 P,
      HasDerivAt (fun t => anchorNuisance P C
        (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) t)
        (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) t)) vψ 0 ∧
      (vψ : Z₁ × Z₂ → ℝ) =ᵐ[(trainingMarginal P : Measure (Z₁ × Z₂))]
        (fun z => ψ z.1 * v z) := by
  have hCurve := owner_population_sign_curve_eventually_eq μ₁ μ₂ μW M model ps qs
    γClass ηClass Γγ Γη valueγ Γ P Q p q hOwner hp hq C Γ0 hVersion
    d hd hSegment ψ hψm hSign hS hBumped
  let A := cutOperator (trainingMarginal P : Measure (Z₁ × Z₂)) _ hS
  let B := cutOperator (trainingMarginal P : Measure (Z₁ × Z₂)) _ hS.compl
  have hNeg : HasDerivAt (fun t => anchorNuisance P C
      (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) (-t))
      (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) (-t))) (-v) 0 := by
    simpa only [neg_zero, neg_smul, one_smul, Function.comp_def, Pi.neg_apply, id_eq] using
      hD.scomp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).neg) (by simp)
  refine ⟨A v + B (-v), ?_, ?_⟩
  · exact ((A.hasFDerivAt.comp_hasDerivAt 0 hD).add
      (B.hasFDerivAt.comp_hasDerivAt 0 hNeg)).congr_of_eventuallyEq hCurve
  · filter_upwards [Lp.coeFn_add (A v) (B (-v)),
      cut_coe (trainingMarginal P : Measure (Z₁ × Z₂)) _ hS v,
      cut_coe (trainingMarginal P : Measure (Z₁ × Z₂)) _ hS.compl (-v),
      Lp.coeFn_neg v] with z hz hA hB hV
    change (A v + B (-v)) z = ψ z.1 * v z
    rw [hz]
    change A v z + B (-v) z = ψ z.1 * v z
    change A v z = _ at hA
    change B (-v) z = _ at hB
    rw [hA, hB]
    by_cases hs : ψ z.1 = 1
    · simp [Set.indicator, hs]
    · have hn := (hSign z.1).resolve_left hs
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_compl_iff,
        hV, Pi.neg_apply, hn, neg_one_mul]
      norm_num

/-- Suppose [a compatible local owner supplies common nuisance versions](hyp:hOwner), [the baseline densities represent the training and target laws](hyp:hp,hq), and [the raw evaluator represents the chosen population class at every admissible presentation](hyp:hVersion). If [the multiplier is measurable](hyp:hψm), [takes only plus and minus one](hyp:hSign), [has a measurable positive-sign cell](hyp:hS), [the two modulated directions admit the required feasible model-law rectangle](hyp:hBumped), and [the original directions have the proposed mixed second-difference limit in the baseline population L2 space](hyp:hLimit), then [the modulated directions have that same mixed second-difference limit](goal). -/
-- @node: owner_population_second_difference_transport
lemma owner_population_second_difference_transport
    (hOwner : PopulationBumpedSliceOwner.LocalOwner μ₁ μ₂ μW M model
      γClass ηClass Γγ Γη valueγ Γ P Q ps qs)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q q)
    (C : (R : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) →
      PopulationL2 R)
    (Γ0 : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hVersion : ∀ R S f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model R S f g →
      Assumptions.IsSelectedL2Version (trainingMarginal R : Measure (Z₁ × Z₂))
        (C R S) (rawAlpha Γ0 f g))
    (request : LawPairRequest μ₁ μ₂ μW model P Q)
    (ψ : Z₁ → ℝ) (hψm : Measurable ψ) (hSign : ∀ x, ψ x = 1 ∨ ψ x = -1)
    (hS : MeasurableSet {z : Z₁ × Z₂ | ψ z.1 = 1})
    (hBumped : SourceBk4Natural μ₁ μ₂ μW model P Q request.d (some request.e) ψ)
    (v : PopulationL2 P)
    (hLimit : PopulationSecondDifferenceLimit P Q C
      (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW request.d)
      (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW request.e) v) :
    PopulationSecondDifferenceLimit P Q C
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
  have hdCurve := owner_population_sign_curve_eventually_eq μ₁ μ₂ μW M model ps qs γClass ηClass
    Γγ Γη valueγ Γ P Q p q hOwner hp hq C Γ0 hVersion request.d
    request.bounded_d ⟨request.a,request.positive_a,hOriginal.1⟩ ψ hψm hSign hS
    ⟨r,hr,hModified.1⟩
  have heCurve := owner_population_sign_curve_eventually_eq μ₁ μ₂ μW M model ps qs γClass ηClass
    Γγ Γη valueγ Γ P Q p q hOwner hp hq C Γ0 hVersion request.e
    request.bounded_e ⟨request.b,request.positive_b,hOriginal.2.1⟩ ψ hψm hSign hS
    ⟨r,hr,hModified.2.1⟩
  have hsumSegment : ∃ b : ℝ, 0 < b ∧ LawSegment μ₁ μ₂ μW model P Q
      (modulateRaw ψ (request.d+request.e)) b := by
    refine ⟨min r r,lt_min hr hr,?_⟩
    rw [modulateRaw_add]
    exact hModified.2.2
  have hsumCurve := owner_population_sign_curve_eventually_eq μ₁ μ₂ μW M model ps qs γClass ηClass
    Γγ Γη valueγ Γ P Q p q hOwner hp hq C Γ0 hVersion (request.d+request.e)
    hde ⟨min request.a request.b,lt_min request.positive_a request.positive_b,hOriginal.2.2⟩
    ψ hψm hSign hS hsumSegment
  have hNorm : Tendsto (mixedQ (trainingMarginal P : Measure (Z₁ × Z₂)) (anchorNuisance P C P Q)
      ((fun d t => anchorNuisance P C
        (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
        (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)) (request.d+request.e))
      ((fun d t => anchorNuisance P C
        (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
        (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)) request.d)
      ((fun d t => anchorNuisance P C
        (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
        (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)) request.e)) (𝓝[≠] (0 : ℝ)) (𝓝 v) := by
    unfold mixedQ
    simpa only [PopulationSecondDifferenceLimit,LawCoveredPeanoSourceRepair.directionMeasures,
      mixedQ,Prod.fst_add,Prod.snd_add,
      withDensityᵥ_add request.bounded_d.1.2.1 request.bounded_e.1.2.1,
      withDensityᵥ_add request.bounded_d.2.2.1 request.bounded_e.2.2.1] using hLimit
  have hResult := spliced_second_limit (trainingMarginal P : Measure (Z₁ × Z₂))
    _ hS (anchorNuisance P C P Q) v
    _ _ _ _ _ _ hsumCurve hdCurve heCurve hNorm
  unfold mixedQ at hResult
  simpa only [PopulationSecondDifferenceLimit,LawCoveredPeanoSourceRepair.directionMeasures,
    mixedQ,modulateRaw_add,Prod.fst_add,Prod.snd_add,
    withDensityᵥ_add hbd.1.2.1 hbe.1.2.1,
    withDensityᵥ_add hbd.2.2.1 hbe.2.2.1] using hResult

/-- If [the first density represents the first probability law](hyp:hf), [the second density represents the second probability law](hyp:hg), [the cell is measurable](hyp:hA), and [the densities agree at every point of the cell](hyp:heq), then [the two probability laws restricted to that cell are equal](goal). -/
-- @node: represented_law_restrict_eq
lemma represented_law_restrict_eq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (R S : ProbabilityMeasure X) (f g : X → ℝ)
    (hf : RepresentsDensity μ R f) (hg : RepresentsDensity μ S g)
    (A : Set X) (hA : MeasurableSet A) (heq : ∀ x ∈ A, f x = g x) :
    (R : Measure X).restrict A = (S : Measure X).restrict A := by
  rw [← hf.2.2, ← hg.2.2, restrict_withDensity hA, restrict_withDensity hA]
  apply withDensity_congr_ae
  exact (ae_restrict_iff' hA).mpr (Filter.Eventually.of_forall (fun x hx =>
    congrArg ENNReal.ofReal (heq x hx)))

/-- If [a covariate cell is measurable](hyp:hA), [the two joint laws agree when restricted to observations whose covariates lie in that cell](hyp:hLaw), and [two functions agree almost everywhere under the second law's covariate marginal](hyp:hfg), then [under the first law's covariate marginal they agree almost everywhere on the cell](goal). -/
-- @node: marginal_ae_on_cell_of_joint_restrict_eq
lemma marginal_ae_on_cell_of_joint_restrict_eq
    {Z V : Type*} [MeasurableSpace Z] [MeasurableSpace V]
    (R S : ProbabilityMeasure (Z × V)) (A : Set Z) (hA : MeasurableSet A)
    (hLaw : (R : Measure (Z × V)).restrict (Prod.fst ⁻¹' A) =
      (S : Measure (Z × V)).restrict (Prod.fst ⁻¹' A))
    (f g : Z → ℝ)
    (hfg : f =ᵐ[(trainingMarginal S : Measure Z)] g) :
    ∀ᵐ z ∂(trainingMarginal R : Measure Z), z ∈ A → f z = g z := by
  have hMarg : (trainingMarginal R : Measure Z).restrict A =
      (trainingMarginal S : Measure Z).restrict A := by
    simp only [trainingMarginal, ProbabilityMeasure.toMeasure_map]
    rw [Measure.restrict_map measurable_fst hA,
      Measure.restrict_map measurable_fst hA, hLaw]
  apply (ae_restrict_iff' hA).mp
  rw [hMarg]
  exact ae_restrict_of_ae hfg

/-- Suppose [a compatible local owner supplies common nuisance versions](hyp:hOwner), [the baseline densities represent the training and target laws](hyp:hp,hq), [the direction is measurable, integrable, and essentially bounded](hyp:hd), and [the auxiliary population class is invariant along the original model-law path throughout the closed interval](hyp:hInv). For [a measurable multiplier](hyp:hψm) that [takes only plus and minus one](hyp:hSign), [every model law pair on the modulated path within the same interval has an auxiliary representative equal almost everywhere to the baseline auxiliary representative under its own training marginal](goal). -/
-- @node: owner_population_bump_invariance
lemma owner_population_bump_invariance
    (hOwner : PopulationBumpedSliceOwner.LocalOwner μ₁ μ₂ μW M model
      γClass ηClass Γγ Γη valueγ Γ P Q ps qs)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q q)
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d)
    (ct : ℝ)
    (hInv : StatisticalInvariantOnClosedIntervalPopulation μ₁ μ₂ μW model P Q ηClass d ct)
    (ψ : Z₁ → ℝ) (hψm : Measurable ψ) (hSign : ∀ x, ψ x = 1 ∨ ψ x = -1) :
    ∀ t : ℝ, |t| ≤ ct →
      ∀ R : ProbabilityMeasure ((Z₁ × Z₂) × W), ∀ S : ProbabilityMeasure (Z₁ × Z₂),
        (R : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure +
          t • (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) →
        (S : Measure _).toSignedMeasure = (Q : Measure _).toSignedMeasure +
          t • ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) →
        (R, S) ∈ model →
        (ηClass R S : Z₁ × Z₂ → ℝ) =ᵐ[(trainingMarginal R : Measure (Z₁ × Z₂))]
          (ηClass P Q : Z₁ × Z₂ → ℝ) := by
  by_cases hct : 0 < ct
  · have hLaw : LawSegment μ₁ μ₂ μW model P Q d ct := by
      intro t ht
      obtain ⟨R,S,hR,hS,hMem,_⟩ := hInv t ht
      exact ⟨R,S,hR,hS,hMem⟩
    obtain ⟨p0,q0,u,hp0,hq0,huG,huK,hAll⟩ :=
      hOwner.original p q hp hq d hd ct hct hLaw
    have hAd (s : ℝ) (hs : |s| ≤ ct) := (hAll s hs).1
    have hRawInv (s : ℝ) (hs : |s| ≤ ct) :
        rawAlpha Γ (Definitions.affineDensity p0 u.1 s)
          (Definitions.affineDensity q0 u.2 s) =ᵐ[
            (trainingMarginal (signedPathLaw P
              (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) s) : Measure (Z₁ × Z₂))]
            (ηClass P Q : Z₁ × Z₂ → ℝ) := by
      have hVer := (hOwner.raw _ _ _ _ (hAd s hs)).2.1
      have hEq := selectedVersion_ae_eq _ _ hVer
      obtain ⟨R,S,hR,hS,hMem,hRS⟩ := hInv s hs
      have hRP := Case1FeasibilityComponents.probability_eq_of_signed _ _
        ((signedPathLaw_realizes P _ s ⟨R,hR⟩).trans hR.symm)
      have hSQ := Case1FeasibilityComponents.probability_eq_of_signed _ _
        ((signedPathLaw_realizes Q _ s ⟨S,hS⟩).trans hS.symm)
      rw [hRP,hSQ] at hEq
      rw [hRP]
      exact hEq.trans hRS
    intro t ht R S hR hS hMem
    have htneg : |(-t)| ≤ ct := by simpa only [abs_neg] using ht
    have hplus := hAd t ht
    have hminus := hAd (-t) htneg
    have hRepR := sign_modulated_density_represents ((μ₁.prod μ₂).prod μW) P R _ _
      p p0 d.1 u.1 (fun o => ψ o.1.1) t hp hd.1.2.1 hp0 huG
      (hψm.comp (measurable_fst.comp measurable_fst)) (fun o => hSign o.1.1)
      hplus.2.1 hminus.2.1 (by simpa only [modulateRaw] using hR)
    have hRepS := sign_modulated_density_represents (μ₁.prod μ₂) Q S _ _
      q q0 d.2 u.2 (fun z => ψ z.1) t hq hd.2.2.1 hq0 huK
      (hψm.comp measurable_fst) (fun z => hSign z.1)
      hplus.2.2.1 hminus.2.2.1 (by simpa only [modulateRaw] using hS)
    have hModAd := sign_modulated_admissible μ₁ μ₂ μW M model R _ _ S _ _ p0 q0 u ψ t
      hSign hplus hminus hRepR hRepS hMem
    have hPos : MeasurableSet {z : Z₁ × Z₂ | ψ z.1 = 1} :=
      (hψm.comp measurable_fst) (measurableSet_singleton 1)
    have hNeg : MeasurableSet {z : Z₁ × Z₂ | ψ z.1 = -1} :=
      (hψm.comp measurable_fst) (measurableSet_singleton (-1))
    have hTransfer (s : ℝ) (hs : |s| ≤ ct) (c : ℝ)
        (hc : s = t*c) (hCell : MeasurableSet {z : Z₁ × Z₂ | ψ z.1 = c}) :
        ∀ᵐ z ∂(trainingMarginal R : Measure (Z₁ × Z₂)), ψ z.1 = c →
          rawAlpha Γ (Definitions.affineDensity p0 u.1 s)
            (Definitions.affineDensity q0 u.2 s) z = ηClass P Q z := by
      apply marginal_ae_on_cell_of_joint_restrict_eq R _ _ hCell
        (represented_law_restrict_eq ((μ₁.prod μ₂).prod μW) R _ _ _
          hRepR (hAd s hs).2.1 _ (hCell.preimage measurable_fst) ?_)
        _ _ (hRawInv s hs)
      intro o ho
      change ψ o.1.1 = c at ho
      dsimp only [Definitions.affineDensity, modulateRaw]
      rw [ho,hc]
      ring
    have hP := hTransfer t ht 1 (by ring) hPos
    have hN := hTransfer (-t) htneg (-1) (by ring) hNeg
    have hV := selectedVersion_ae_eq _ _ ((hOwner.raw _ _ _ _ hModAd).2.1)
    filter_upwards [hP,hN,hV] with z hzP hzN hzV
    rw [← hzV]
    change rawAlpha Γ (Definitions.affineDensity p0 (fun o => ψ o.1.1 * u.1 o) t)
      (Definitions.affineDensity q0 (fun x => ψ x.1 * u.2 x) t) z = _
    have hPath : rawAlpha Γ (Definitions.affineDensity p0 (fun o => ψ o.1.1 * u.1 o) t)
        (Definitions.affineDensity q0 (fun x => ψ x.1 * u.2 x) t) z =
        rawAlpha Γ (Definitions.affineDensity p0 u.1 (t * ψ z.1))
          (Definitions.affineDensity q0 u.2 (t * ψ z.1)) z :=
      modulated_alpha_path_eq Γ p0 u.1 q0 u.2 ψ t z
    rw [hPath]
    rcases hSign z.1 with hz | hz
    · simpa only [hz,mul_one] using hzP hz
    · simpa only [hz,mul_neg_one] using hzN hz
  · intro t ht R S hR hS _hMem
    have ht0 : t = 0 := abs_nonpos_iff.mp (ht.trans (le_of_not_gt hct))
    have hRP : R = P := Case1FeasibilityComponents.probability_eq_of_signed _ _
      (by simpa [ht0] using hR)
    have hSQ : S = Q := Case1FeasibilityComponents.probability_eq_of_signed _ _
      (by simpa [ht0] using hS)
    rw [hRP,hSQ]

end Papers.GeneralFunctional.PopulationBumpTransport
