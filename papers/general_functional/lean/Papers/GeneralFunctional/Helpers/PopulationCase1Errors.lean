module
public import Papers.GeneralFunctional.Case1FeasibilityComponents
public import Papers.GeneralFunctional.Helpers.PopulationAlphaClasses

/-! Case 1 Taylor errors at the fixed anchor marginal, using only local regularity. -/
public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.PopulationCase1Ports
open Case1FeasibilityComponents
-- @env: S3
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W))
  (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (r ct L₁ L₂ : ℝ)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)

/-- If [the nuisances are twice differentiable](hyp:hC2), [their derivatives are bounded](hyp:hBounds), [their Taylor remainders obey the quadratic bound](hyp:hTaylor), [the anchor marginal is absolutely continuous with respect to the reference measure](hyp:hAC), and [both bound constants are nonnegative](hyp:hL₁,hL₂), then from [a regular starting presentation](hyp:hBase), along [an admitted regular step](hyp:hDom) whose [direction has norm at most one](hyp:hn), [both nuisance changes have anchor marginal square-integrable norm at most the first bound constant times absolute time plus the second bound constant times squared time](goal). -/
-- @node: population_case1_regular_step_errors
lemma population_case1_regular_step_errors
    (hC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model phat qhat
      normG normK r valueγ valueα)
    (hBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat phat qhat
      normG normK r valueγ valueα L₁ L₂)
    (hTaylor : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat phat qhat
      normG normK r ct valueγ valueα L₂)
    (hAC : (trainingMarginal Phat : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (a t : ℝ)
    (hBase : RegularBase μ₁ μ₂ μW M model phat qhat r P Q p q)
    (hDom : Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M model phat qhat
      normG normK r ct P Q p q d a t)
    (hn : rawDirectionNorm μ₁ μ₂ μW normG normK d ≤ 1) :
    eLpNorm (fun z => rawGamma valueγ (Definitions.affineDensity p d.1 t)
      (Definitions.affineDensity q d.2 t) z - rawGamma valueγ p q z) 2
      (trainingMarginal Phat : Measure (Z₁ × Z₂)) ≤ ENNReal.ofReal (L₁ * |t| + L₂ * t^2) ∧
    eLpNorm (fun z => rawAlpha valueα (Definitions.affineDensity p d.1 t)
      (Definitions.affineDensity q d.2 t) z - rawAlpha valueα p q z) 2
      (trainingMarginal Phat : Measure (Z₁ × Z₂)) ≤ ENNReal.ofReal (L₁ * |t| + L₂ * t^2) := by
  obtain ⟨R,S,_hR,_hS,hEnd⟩ := hDom.2.1 t hDom.2.2.1
  have hStart := hC2 P Q p q hBase
  have hFinish := hC2 R S _ _ hEnd
  have hDg : AEStronglyMeasurable (l2First (μ₁.prod μ₂) (rawGamma valueγ) p q d)
      (trainingMarginal Phat : Measure (Z₁ × Z₂)) := by
    exact (Lp.stronglyMeasurable
      (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) p q d)).aestronglyMeasurable
  have hDa : AEStronglyMeasurable (l2First (μ₁.prod μ₂) (rawAlpha valueα) p q d)
      (trainingMarginal Phat : Measure (Z₁ × Z₂)) := by
    exact (Lp.stronglyMeasurable
      (nuisanceFirst (μ₁.prod μ₂) (rawAlpha valueα) p q d)).aestronglyMeasurable
  exact paired_unit_step_error (trainingMarginal Phat) _ _ _ _ _ _
    (hStart.1.1.aestronglyMeasurable.mono_ac hAC)
    (hFinish.1.1.aestronglyMeasurable.mono_ac hAC)
    (hStart.2.1.aestronglyMeasurable.mono_ac hAC)
    (hFinish.2.1.aestronglyMeasurable.mono_ac hAC) hDg hDa
    t L₁ L₂ (rawDirectionNorm μ₁ μ₂ μW normG normK d) hL₁ hL₂
    ⟨ENNReal.toReal_nonneg,hn⟩ ((hBounds P Q p q hBase).1 d hDom.1)
    (hTaylor P Q p q hBase d a t hDom)

/-- Suppose [the nuisances are twice differentiable](hyp:hC2), [their derivatives are bounded](hyp:hBounds), [their Taylor remainders have the quadratic bound](hyp:hTaylor), [the anchor marginal is absolutely continuous with respect to the reference](hyp:hAC), and [the bound constants are nonnegative](hyp:hL₁,hL₂). For [nonnegative step lengths](hyp:ha,hb), [regular starting and intermediate presentations](hyp:hBase,hMid), [two admitted regular steps](hyp:hDom₀,hDom₁) with [direction norms at most one](hyp:hn₀,hn₁), and [regression invariance along the first step](hyp:hInv), [the final regression error is bounded by the linear-plus-quadratic bound for the second step, and the auxiliary error by that bound for the sum of the step lengths, under the anchor marginal](goal). -/
-- @node: population_case1_regular_two_step_errors
lemma population_case1_regular_two_step_errors
    (hC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model phat qhat
      normG normK r valueγ valueα)
    (hBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat phat qhat
      normG normK r valueγ valueα L₁ L₂)
    (hTaylor : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat phat qhat
      normG normK r ct valueγ valueα L₂)
    (hAC : (trainingMarginal Phat : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (P R : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (Q S : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W) (a b c₀ c₁ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hBase : RegularBase μ₁ μ₂ μW M model phat qhat r P Q p q)
    (hMid : RegularBase μ₁ μ₂ μW M model phat qhat r R S
      (Definitions.affineDensity p d₀.1 a) (Definitions.affineDensity q d₀.2 a))
    (hDom₀ : Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M model phat qhat
      normG normK r ct P Q p q d₀ c₀ a)
    (hDom₁ : Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M model phat qhat
      normG normK r ct R S (Definitions.affineDensity p d₀.1 a)
      (Definitions.affineDensity q d₀.2 a) d₁ c₁ b)
    (hn₀ : rawDirectionNorm μ₁ μ₂ μW normG normK d₀ ≤ 1)
    (hn₁ : rawDirectionNorm μ₁ μ₂ μW normG normK d₁ ≤ 1)
    (hInv : rawGamma valueγ (Definitions.affineDensity p d₀.1 a)
      (Definitions.affineDensity q d₀.2 a) =ᵐ[(trainingMarginal Phat : Measure (Z₁ × Z₂))]
        rawGamma valueγ p q) :
    eLpNorm (fun z => rawGamma valueγ (Definitions.twoParameterDensity p d₀.1 d₁.1 a b)
      (Definitions.twoParameterDensity q d₀.2 d₁.2 a b) z - rawGamma valueγ p q z) 2
      (trainingMarginal Phat : Measure (Z₁ × Z₂)) ≤ ENNReal.ofReal (L₁ * b + L₂ * b^2) ∧
    eLpNorm (fun z => rawAlpha valueα (Definitions.twoParameterDensity p d₀.1 d₁.1 a b)
      (Definitions.twoParameterDensity q d₀.2 d₁.2 a b) z - rawAlpha valueα p q z) 2
      (trainingMarginal Phat : Measure (Z₁ × Z₂)) ≤
        ENNReal.ofReal (L₁ * (a+b) + L₂ * (a+b)^2) := by
  have hStep₀ := population_case1_regular_step_errors μ₁ μ₂ μW M model Phat phat qhat
    normG normK r ct L₁ L₂ valueγ valueα hC2 hBounds hTaylor hAC hL₁ hL₂
    P Q p q d₀ c₀ a hBase hDom₀ hn₀
  have hStep₁ := population_case1_regular_step_errors μ₁ μ₂ μW M model Phat phat qhat
    normG normK r ct L₁ L₂ valueγ valueα hC2 hBounds hTaylor hAC hL₁ hL₂
    R S _ _ d₁ c₁ b hMid hDom₁ hn₁
  rw [abs_of_nonneg ha] at hStep₀
  rw [abs_of_nonneg hb] at hStep₁
  obtain ⟨T,U,_hT,_hU,hEnd⟩ := hDom₁.2.1 b hDom₁.2.2.1
  have hStart := hC2 P Q p q hBase
  have hMiddle := hC2 R S _ _ hMid
  have hFinish := hC2 T U _ _ hEnd
  constructor
  · apply (eLpNorm_congr_ae ?_).trans_le hStep₁.1
    filter_upwards [hInv] with z hz
    rw [← hz]
    rfl
  · have hTwo := two_step_error (trainingMarginal Phat : Measure (Z₁ × Z₂))
      (rawAlpha valueα p q)
      (rawAlpha valueα (Definitions.affineDensity p d₀.1 a)
        (Definitions.affineDensity q d₀.2 a))
      (rawAlpha valueα
        (Definitions.affineDensity (Definitions.affineDensity p d₀.1 a) d₁.1 b)
        (Definitions.affineDensity (Definitions.affineDensity q d₀.2 a) d₁.2 b))
      (hStart.2.1.aestronglyMeasurable.mono_ac hAC)
      (hMiddle.2.1.aestronglyMeasurable.mono_ac hAC)
      (hFinish.2.1.aestronglyMeasurable.mono_ac hAC)
      (L₁*a + L₂*a^2) (L₁*b + L₂*b^2) (by positivity) (by positivity)
      hStep₀.2 hStep₁.2
    apply hTwo.trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [mul_nonneg hL₂ (mul_nonneg ha hb)]


/-- Assume [twice differentiable nuisances](hyp:hC2), [bounded derivatives](hyp:hBounds), [quadratically bounded Taylor remainders](hyp:hTaylor), [absolute continuity of the anchor marginal](hyp:hAC), and [positive derivative constants](hyp:hL₁,hL₂). For [finite directions](hyp:hd₀,hd₁) with [component essential bounds at most one](hyp:hnd₀,hnd₁) and [direction norms at most one](hyp:hn₀,hn₁), suppose [the step cap and density floor are positive](hyp:ha₀,hb₀), [the cap is at most one](hyp:ha₀one), [four times the cap fits within both regularity radii](hyp:hr,hct), [twice the cap is at most the density floor](hyp:hab₀), and [the curvature bound and mixed curvature scale are positive](hyp:hLχ₂,hI). If [the whole rectangle has admissible presentations](hyp:hrect), [the anchor density represents its law](hyp:hRep), [that density is bounded below by the floor](hyp:hLower), and for [regression and auxiliary tolerances](hyp:εγ,εα) [the candidate law has the Case 1 scaled density](hyp:hAlt) with [regression invariance on the first step](hyp:hInv), then [both nuisance errors under the candidate marginal are bounded by their respective tolerances](goal). -/
-- @node: population_case1_rectangle_candidate_errors
lemma population_case1_rectangle_candidate_errors
    (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (hC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model phat qhat
      normG normK r valueγ valueα)
    (hBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat phat qhat
      normG normK r valueγ valueα L₁ L₂)
    (hTaylor : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat phat qhat
      normG normK r ct valueγ valueα L₂)
    (hAC : (trainingMarginal Phat : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W)
    (hd₀ : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d₀)
    (hd₁ : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d₁)
    (hnd₀ : eLpNorm d₀.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧
      eLpNorm d₀.2 ⊤ (μ₁.prod μ₂) ≤ 1)
    (hnd₁ : eLpNorm d₁.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧
      eLpNorm d₁.2 ⊤ (μ₁.prod μ₂) ≤ 1)
    (hn₀ : rawDirectionNorm μ₁ μ₂ μW normG normK d₀ ≤ 1)
    (hn₁ : rawDirectionNorm μ₁ μ₂ μW normG normK d₁ ≤ 1)
    (a₀ b₀ Lχ₂ I : ℝ) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (ha₀one : a₀ ≤ 1) (hr : 4 * a₀ ≤ r) (hct : 4 * a₀ ≤ ct)
    (hab₀ : 2 * a₀ ≤ b₀) (hLχ₂ : 0 < Lχ₂) (hI : 0 < I)
    (hrect : PresentedRectangle μ₁ μ₂ μW M model Phat Qhat phat qhat d₀ d₁ ct ct)
    (hRep : RepresentsDensity ((μ₁.prod μ₂).prod μW) Phat phat)
    (hLower : ∀ᵐ o ∂(μ₁.prod μ₂).prod μW, b₀ ≤ phat o)
    (εγ εα : ℝ≥0)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (hAlt : RepresentsDensity ((μ₁.prod μ₂).prod μW) P
      (Definitions.twoParameterDensity phat d₀.1 d₁.1
        (Definitions.Case1Scales εγ εα L₁ L₂ Lχ₂ I a₀).1
        (Definitions.Case1Scales εγ εα L₁ L₂ Lχ₂ I a₀).2))
    (hInv : rawGamma valueγ
      (Definitions.affineDensity phat d₀.1
        (Definitions.Case1Scales εγ εα L₁ L₂ Lχ₂ I a₀).1)
      (Definitions.affineDensity qhat d₀.2
        (Definitions.Case1Scales εγ εα L₁ L₂ Lχ₂ I a₀).1) =ᵐ[
          (trainingMarginal Phat : Measure (Z₁ × Z₂))] rawGamma valueγ phat qhat) :
    let ab := Definitions.Case1Scales εγ εα L₁ L₂ Lχ₂ I a₀
    eLpNorm (fun z => rawGamma valueγ
      (Definitions.twoParameterDensity phat d₀.1 d₁.1 ab.1 ab.2)
      (Definitions.twoParameterDensity qhat d₀.2 d₁.2 ab.1 ab.2) z -
        rawGamma valueγ phat qhat z) 2 (trainingMarginal P : Measure (Z₁ × Z₂)) ≤ εγ ∧
    eLpNorm (fun z => rawAlpha valueα
      (Definitions.twoParameterDensity phat d₀.1 d₁.1 ab.1 ab.2)
      (Definitions.twoParameterDensity qhat d₀.2 d₁.2 ab.1 ab.2) z -
        rawAlpha valueα phat qhat z) 2 (trainingMarginal P : Measure (Z₁ × Z₂)) ≤ εα := by
  let ab := Definitions.Case1Scales εγ εα L₁ L₂ Lχ₂ I a₀
  have hSc := scale_bounds εγ εα L₁ L₂ Lχ₂ I a₀ hL₁ hL₂ hLχ₂ hI ha₀
  have hDomains := two_coordinate_domains μ₁ μ₂ μW normG normK M model
    Phat Qhat phat qhat d₀ d₁ hd₀ hd₁ hnd₀ hnd₁ hn₀ hn₁
    r ct a₀ ab.1 ab.2 ha₀ hSc.1 hSc.2.1 hSc.2.2.2.1
    (hSc.2.2.1.trans hSc.2.2.2.1) hr hct hrect
  obtain ⟨R,S,_hR,_hS,hMid,hDom₀,hDom₁⟩ := hDomains.2
  have hErrors := population_case1_regular_two_step_errors μ₁ μ₂ μW M model
    Phat phat qhat normG normK r ct L₁ L₂ valueγ valueα
    hC2 hBounds hTaylor hAC hL₁.le hL₂.le Phat R Qhat S phat qhat d₀ d₁
    ab.1 ab.2 (2 * a₀) (2 * a₀) hSc.1 hSc.2.1 hDomains.1 hMid
    hDom₀ hDom₁ hn₀ hn₁ hInv
  have hDistance := two_parameter_distance ((μ₁.prod μ₂).prod μW)
    phat d₀.1 d₁.1 hd₀.1 hd₁.1 hnd₀.1 hnd₁.1 ab.1 ab.2
  have hSmall : densityDistance ((μ₁.prod μ₂).prod μW)
      (Definitions.twoParameterDensity phat d₀.1 d₁.1 ab.1 ab.2) phat ≤
        ENNReal.ofReal b₀ := by
    apply hDistance.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg hSc.1, abs_of_nonneg hSc.2.1]
    exact hSc.2.2.2.2.2.2.trans hab₀
  have hMarg := training_marginal_domination Phat P
    (measure_le_twice ((μ₁.prod μ₂).prod μW) Phat P phat _
      hRep hAlt b₀ hb₀ hLower hSmall)
  have hGamma := l2_transfer_twice _ _ hMarg _ _ hErrors.1
  have hAlpha := l2_transfer_twice _ _ hMarg _ _ hErrors.2
  have hCal := error_calibration ab.1 ab.2 L₁ L₂ hSc.1 hSc.2.1
    hSc.2.2.1 (hSc.2.2.2.1.trans ha₀one) hL₁.le hL₂.le
  constructor
  · apply hGamma.trans
    exact (ENNReal.ofReal_le_ofReal (hCal.1.trans hSc.2.2.2.2.2.1)).trans_eq
      (by simp)
  · apply hAlpha.trans
    exact (ENNReal.ofReal_le_ofReal (hCal.2.trans hSc.2.2.2.2.1)).trans_eq
      (by simp)

/-- For [regression and auxiliary error tolerances](hyp:εγ,εα), suppose [the candidate pair belongs to the model](hyp:hModel), [its training marginal is absolutely continuous with respect to the reference](hyp:hRef) and [to the anchor marginal](hyp:hForward), [the anchor and candidate regression functions represent their reference classes](hyp:hg₀,hg), and [the anchor and candidate auxiliary functions represent their population classes](hyp:ha₀,ha). If [the regression error](hyp:hG) and [the auxiliary error](hyp:hA) under the candidate marginal are within their respective tolerances, then [the candidate pair belongs to the full fitted class centered at the anchor regression and auxiliary](goal). -/
-- @node: population_case1_fitted_of_versions
lemma population_case1_fitted_of_versions
    {Z V : Type*} [MeasurableSpace Z] [MeasurableSpace V]
    (μ : Measure Z)
    (laws : Set (ProbabilityMeasure (Z × V) × ProbabilityMeasure Z))
    (γC : ProbabilityMeasure (Z × V) → Lp ℝ 2 μ)
    (αC : (R : ProbabilityMeasure (Z × V)) → ProbabilityMeasure Z → PopulationL2 R)
    (P₀ P : ProbabilityMeasure (Z × V)) (Q₀ Q : ProbabilityMeasure Z)
    (g₀ g a₀ a : Z → ℝ) (εγ εα : ℝ≥0)
    (hModel : (P,Q) ∈ laws)
    (hRef : (trainingMarginal P : Measure Z) ≪ μ)
    (hForward : (trainingMarginal P : Measure Z) ≪ (trainingMarginal P₀ : Measure Z))
    (hg₀ : Assumptions.IsSelectedL2Version μ (γC P₀) g₀)
    (hg : Assumptions.IsSelectedL2Version μ (γC P) g)
    (ha₀ : Assumptions.IsSelectedL2Version (trainingMarginal P₀ : Measure Z) (αC P₀ Q₀) a₀)
    (ha : Assumptions.IsSelectedL2Version (trainingMarginal P : Measure Z) (αC P Q) a)
    (hG : eLpNorm (fun z => g₀ z - g z) 2 (trainingMarginal P : Measure Z) ≤ εγ)
    (hA : eLpNorm (fun z => a₀ z - a z) 2 (trainingMarginal P : Measure Z) ≤ εα) :
    (P,Q) ∈ PopulationAlphaClasses.FittedClass μ laws γC αC P₀
      (γC P₀) (αC P₀ Q₀) εγ εα := by
  have hg₀ae := (selectedVersion_ae_eq (γC P₀) g₀ hg₀).filter_mono hRef.ae_le
  have hgae := (selectedVersion_ae_eq (γC P) g hg).filter_mono hRef.ae_le
  have ha₀ae := (selectedVersion_ae_eq (αC P₀ Q₀) a₀ ha₀).filter_mono hForward.ae_le
  have haae := selectedVersion_ae_eq (αC P Q) a ha
  refine ⟨hModel, ?_, ?_⟩
  · change eLpNorm _ 2 _ ≤ _
    apply (eLpNorm_congr_ae ?_).trans_le hG
    filter_upwards [hg₀ae, hgae] with z hz₀ hz
    rw [hz₀, hz]
  · change eLpNorm _ 2 _ ≤ _
    apply (eLpNorm_congr_ae ?_).trans_le hA
    filter_upwards [ha₀ae, haae] with z hz₀ hz
    rw [hz₀, hz]

/-- If [the nuisances are twice differentiable](hyp:hC2), [their derivatives are bounded](hyp:hBounds), [their Taylor remainders have the quadratic bound](hyp:hTaylor), [the anchor marginal is absolutely continuous with respect to the reference](hyp:hAC), and [both bound constants are nonnegative](hyp:hL₁,hL₂), then from [a regular base](hyp:hBase), along [an admitted regular step](hyp:hDom) of [direction norm at most one](hyp:hn), [square integrability of the starting regression under the anchor marginal](hyp:hStart) implies [square integrability of the endpoint regression under that same marginal](goal). -/
-- @node: population_case1_regular_step_gamma_memLp
lemma population_case1_regular_step_gamma_memLp
    (hC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model phat qhat
      normG normK r valueγ valueα)
    (hBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat phat qhat
      normG normK r valueγ valueα L₁ L₂)
    (hTaylor : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat phat qhat
      normG normK r ct valueγ valueα L₂)
    (hAC : (trainingMarginal Phat : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (a t : ℝ)
    (hBase : RegularBase μ₁ μ₂ μW M model phat qhat r P Q p q)
    (hDom : Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M model phat qhat
      normG normK r ct P Q p q d a t)
    (hn : rawDirectionNorm μ₁ μ₂ μW normG normK d ≤ 1)
    (hStart : MemLp (rawGamma valueγ p q) 2
      (trainingMarginal Phat : Measure (Z₁ × Z₂))) :
    MemLp (rawGamma valueγ (Definitions.affineDensity p d.1 t)
      (Definitions.affineDensity q d.2 t)) 2
      (trainingMarginal Phat : Measure (Z₁ × Z₂)) := by
  have hError := (population_case1_regular_step_errors μ₁ μ₂ μW M model Phat
    phat qhat normG normK r ct L₁ L₂ valueγ valueα hC2 hBounds hTaylor hAC hL₁ hL₂
    P Q p q d a t hBase hDom hn).1
  obtain ⟨R,S,_hR,_hS,hEnd⟩ := hDom.2.1 t hDom.2.2.1
  have hMeas := ((hC2 R S _ _ hEnd).1.1.aestronglyMeasurable.mono_ac hAC)
  have hDiff : MemLp (fun z => rawGamma valueγ (Definitions.affineDensity p d.1 t)
      (Definitions.affineDensity q d.2 t) z - rawGamma valueγ p q z) 2
      (trainingMarginal Phat : Measure (Z₁ × Z₂)) :=
    ⟨hMeas.sub hStart.aestronglyMeasurable,
      hError.trans_lt ENNReal.ofReal_lt_top⟩
  convert hDiff.add hStart using 1
  ext z
  simp

/-- If [all points of the two-sided law rectangle have admissible density presentations](hyp:hrect) and [both coordinate times lie within the rectangle's cap](hyp:hs,ht), then [the training marginal at that point is bounded above by twice the anchor training marginal](goal). -/
-- @node: population_case1_rectangle_marginal_domination
lemma population_case1_rectangle_marginal_domination
    (Q : ProbabilityMeasure (Z₁ × Z₂))
    (d e : RawDirection (Z₁ × Z₂) W) (s t : ℝ)
    (hrect : PresentedRectangle μ₁ μ₂ μW M model Phat Q phat qhat d e ct ct)
    (hs : |s| ≤ ct) (ht : |t| ≤ ct) :
    (trainingMarginal (signedTwoParameterLaw Phat
      (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)
      (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) s t) : Measure (Z₁ × Z₂)) ≤
      (2 : ℝ≥0∞) • (trainingMarginal Phat : Measure (Z₁ × Z₂)) := by
  let G := ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1
  let H := ((μ₁.prod μ₂).prod μW).withDensityᵥ e.1
  let R := signedTwoParameterLaw Phat G H s t
  let S := signedTwoParameterLaw Phat G H (-s) (-t)
  have hPaths (u v : ℝ) (hu : |u| ≤ ct) (hv : |v| ≤ ct) :
      ∃ T : ProbabilityMeasure ((Z₁ × Z₂) × W),
        (T : Measure ((Z₁ × Z₂) × W)).toSignedMeasure =
          (Phat : Measure ((Z₁ × Z₂) × W)).toSignedMeasure +
          u • G + v • H := by
    obtain ⟨T,U,hT,_hU,_hAd⟩ := hrect u v hu hv
    exact ⟨T,hT⟩
  have hR := signedTwoParameterLaw_realizes Phat G H ct hPaths s t hs ht
  have hS := signedTwoParameterLaw_realizes Phat G H ct hPaths (-s) (-t)
    (by simpa only [abs_neg] using hs) (by simpa only [abs_neg] using ht)
  have hPos : (0 : SignedMeasure ((Z₁ × Z₂) × W)) ≤
      (S : Measure ((Z₁ × Z₂) × W)).toSignedMeasure := by
    simpa only [Measure.toSignedMeasure_zero] using
      (Measure.toSignedMeasure_le_toSignedMeasure_iff _ _).mpr
        (show (0 : Measure ((Z₁ × Z₂) × W)) ≤ (S : Measure ((Z₁ × Z₂) × W)) from bot_le)
  apply training_marginal_domination Phat R
  change (R : Measure ((Z₁ × Z₂) × W)) ≤ (2 : ℝ≥0) • (Phat : Measure ((Z₁ × Z₂) × W))
  apply (Measure.toSignedMeasure_le_toSignedMeasure_iff _ _).mp
  rw [Measure.toSignedMeasure_smul]
  calc
    (R : Measure ((Z₁ × Z₂) × W)).toSignedMeasure ≤
        (R : Measure ((Z₁ × Z₂) × W)).toSignedMeasure +
          (S : Measure ((Z₁ × Z₂) × W)).toSignedMeasure :=
      le_add_of_nonneg_right hPos
    _ = (Phat : Measure ((Z₁ × Z₂) × W)).toSignedMeasure +
        (Phat : Measure ((Z₁ × Z₂) × W)).toSignedMeasure := by
      rw [hR,hS]
      module
    _ = (2 : ℝ≥0) • (Phat : Measure ((Z₁ × Z₂) × W)).toSignedMeasure := (two_smul ℝ≥0 _).symm

/-- Assume [twice differentiable nuisances](hyp:hC2), [bounded derivatives](hyp:hBounds), [quadratically bounded Taylor remainders](hyp:hTaylor), [absolute continuity of the anchor marginal](hyp:hAC), and [nonnegative bound constants](hyp:hL₁,hL₂). For [finite directions](hyp:hd,he) with [component essential bounds at most one](hyp:hnd,hne) and [direction norms at most one](hyp:hn₀,hn₁), suppose [the step cap is positive](hyp:ha₀), [both times are nonnegative](hyp:ha,hb) and [at most that cap](hyp:haa,hbb), [four times the cap fits within the regularity and path radii](hyp:hr,hct), [the rectangle has admissible presentations](hyp:hrect), and [the anchor regression is square integrable under the anchor marginal](hyp:hStart). Then [the rectangle's regression at those times is square integrable under both the anchor and the candidate training marginals](goal). -/
-- @node: population_case1_rectangle_gamma_memLp
lemma population_case1_rectangle_gamma_memLp
    (hC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model phat qhat
      normG normK r valueγ valueα)
    (hBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat phat qhat
      normG normK r valueγ valueα L₁ L₂)
    (hTaylor : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat phat qhat
      normG normK r ct valueγ valueα L₂)
    (hAC : (trainingMarginal Phat : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (Q : ProbabilityMeasure (Z₁ × Z₂))
    (d e : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (he : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e)
    (hnd : eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧
      eLpNorm d.2 ⊤ (μ₁.prod μ₂) ≤ 1)
    (hne : eLpNorm e.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧
      eLpNorm e.2 ⊤ (μ₁.prod μ₂) ≤ 1)
    (hn₀ : rawDirectionNorm μ₁ μ₂ μW normG normK d ≤ 1)
    (hn₁ : rawDirectionNorm μ₁ μ₂ μW normG normK e ≤ 1)
    (a₀ a b : ℝ) (ha₀ : 0 < a₀) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haa : a ≤ a₀) (hbb : b ≤ a₀) (hr : 4 * a₀ ≤ r) (hct : 4 * a₀ ≤ ct)
    (hrect : PresentedRectangle μ₁ μ₂ μW M model Phat Q phat qhat d e ct ct)
    (hStart : MemLp (rawGamma valueγ phat qhat) 2
      (trainingMarginal Phat : Measure (Z₁ × Z₂))) :
    let g := rawGamma valueγ (Definitions.twoParameterDensity phat d.1 e.1 a b)
      (Definitions.twoParameterDensity qhat d.2 e.2 a b)
    MemLp g 2 (trainingMarginal Phat : Measure (Z₁ × Z₂)) ∧
      MemLp g 2 (trainingMarginal (signedTwoParameterLaw Phat
        (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)
        (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) a b) : Measure (Z₁ × Z₂)) := by
  have hDomains := two_coordinate_domains μ₁ μ₂ μW normG normK M model
    Phat Q phat qhat d e hd he hnd hne hn₀ hn₁ r ct a₀ a b
    ha₀ ha hb haa hbb hr hct hrect
  obtain ⟨R,S,_hR,_hS,hMid,hDom₀,hDom₁⟩ := hDomains.2
  have hFirst := population_case1_regular_step_gamma_memLp μ₁ μ₂ μW M model Phat
    phat qhat normG normK r ct L₁ L₂ valueγ valueα hC2 hBounds hTaylor hAC hL₁ hL₂
    Phat Q phat qhat d (2 * a₀) a hDomains.1 hDom₀ hn₀ hStart
  have hSecond := population_case1_regular_step_gamma_memLp μ₁ μ₂ μW M model Phat
    phat qhat normG normK r ct L₁ L₂ valueγ valueα hC2 hBounds hTaylor hAC hL₁ hL₂
    R S _ _ e (2 * a₀) b hMid hDom₁ hn₁ hFirst
  change MemLp (rawGamma valueγ
    (Definitions.twoParameterDensity phat d.1 e.1 a b)
    (Definitions.twoParameterDensity qhat d.2 e.2 a b)) 2 _ at hSecond
  refine ⟨hSecond, hSecond.of_measure_le_smul (c := (2 : ℝ≥0∞)) (by norm_num) ?_⟩
  exact population_case1_rectangle_marginal_domination μ₁ μ₂ μW M model Phat
    phat qhat ct Q d e a b hrect
    (by rw [abs_of_nonneg ha]; linarith)
    (by rw [abs_of_nonneg hb]; linarith)

/-- If [the law pair has an admissible density presentation](hyp:hAd), [the raw regression is a selected version of its reference square-integrable class](hyp:hVersion), and [the raw regression is square integrable under the actual training marginal](hyp:hLocal), then [the reference class's representative is also square integrable under that training marginal](goal). -/
-- @node: population_case1_gamma_class_memLp
lemma population_case1_gamma_class_memLp
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (γC : Lp ℝ 2 (μ₁.prod μ₂))
    (hAd : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q p q)
    (hVersion : Assumptions.IsSelectedL2Version (μ₁.prod μ₂) γC (rawGamma valueγ p q))
    (hLocal : MemLp (rawGamma valueγ p q) 2
      (trainingMarginal P : Measure (Z₁ × Z₂))) :
    MemLp (γC : Z₁ × Z₂ → ℝ) 2 (trainingMarginal P : Measure (Z₁ × Z₂)) := by
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW P p hAd.2.1
  have hAC : (trainingMarginal P : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂ := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hAE := (selectedVersion_ae_eq γC _ hVersion).filter_mono hAC.ae_le
  exact (memLp_congr_ae hAE).mp hLocal

end Papers.GeneralFunctional.PopulationCase1Ports
