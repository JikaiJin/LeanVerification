module
public import Papers.GeneralFunctional.TargetDifferentialComponents
@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.TargetDifferentialLawComponents
open Case1GapComponents TargetDifferentialComponents
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ)
  (ρ : ((Z₁ × Z₂) × W) → ℝ → ℝ)
  (νm : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (νρ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
  (domain : Set (Z₁ × Z₂ → ℝ))
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod
    μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
  (r ct L₁ L₂ Lχ₂ Lχ₃ cmin ξ : ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- [The actual target has zero diagonal curvature when the regression class is invariant along the actual training-law path](goal). Assume [an admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG) and [the target direction-norm axioms](hyp:h_normK). Assume [the standing positive anchor density bounds](hyp:h_density), [positive neighborhood radii and smoothness constants](hyp:h_neighborhood) and [local L2 differentiability of both nuisance maps](hyp:h_nuisanceC2). Assume [the uniform nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor remainder bound](hyp:h_remainder) and [the first derivative-change bound](hyp:h_change). Assume [twice differentiability of the actual target](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian) and [convexity and integrability of the slice class](hyp:h_convex). Assume [the conditional-slice class factorization](hyp:h_slice), [the target-linked moment extensions and Riesz and score representations](hyp:h_riesz) and [integrability of the moments, scores and cross-law products](hyp:h_integrable). Assume [the integrated target slice formula](hyp:h_representation), [dominated differentiation of the target slices](hyp:h_dominated) and [selected nuisance versions on every admissible presentation](hyp:h_owner). Assume [an admitted finite local direction](hyp:hd) and [regression-class invariance along the actual training-law path](hyp:hInv). -/
lemma invariant_target_diagonal_zero
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat))
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p Phat) (q
      Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p Phat) (q Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Assumptions.LinearRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)

    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)

    (d : RawDirection (Z₁ × Z₂) W)
    (hd : LocalDirection μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Phat Qhat (p Phat) (q Qhat) d)
    (hInv : ∀ t : ℝ, |t| ≤ ct →
      γClass (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t) = γClass Phat) :
    targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d=0 := by
  classical
  obtain ⟨δ,hδ,hSeg⟩ := hd.2
  let b := min δ ct
  have hb : 0 < b := lt_min hδ h_neighborhood.2.1
  have hbδ : b ≤ δ := min_le_left _ _
  have hbct : b ≤ ct := min_le_right _ _
  let G := ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1
  let K := (μ₁.prod μ₂).withDensityᵥ d.2
  let PF := fun t => signedPathLaw Phat G t
  let QF := fun t => signedPathLaw Qhat K t
  have hBase := Case1FeasibilityComponents.regular_base_of_segment μ₁ μ₂ μW M model Phat Qhat
    (p Phat) (p Phat) (q Qhat) (q Qhat) d r δ hδ.le hSeg
  have hAt (t : ℝ) (ht : |t| ≤ b) : RegularBase μ₁ μ₂ μW M model (p Phat) (q Qhat) r
      (PF t) (QF t) (Definitions.affineDensity (p Phat) d.1 t) (Definitions.affineDensity (q Qhat) d.2 t) :=
    ParametricPathComponents.regular_segment_actual_base μ₁ μ₂ μW M model Phat Qhat
      (p Phat) (p Phat) (q Qhat) (q Qhat) d r δ t hSeg (ht.trans hbδ)
  have hInvAE (t : ℝ) (ht : |t| ≤ b) : γ (PF t) =ᵐ[(trainingMarginal (PF t) : Measure (Z₁ × Z₂))] γ Phat := by
    have hAd := (hAt t ht).1
    have hStat := Case1FeasibilityComponents.feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling
      (PF t) (QF t) hAd.1
    have hV := (h_owner (PF t) (QF t) (p (PF t)) (q (QF t)) hStat).1
    have hA := (h_owner Phat Qhat (p Phat) (q Qhat) h_anchor).1
    have hClass : γClass (PF t) = γClass Phat := hInv t (ht.trans hbct)
    rw [hClass] at hV
    have hRef := selectedVersions_ae_eq (γClass Phat) _ _ hV hA
    have hMarg := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW (PF t)
      (Definitions.affineDensity (p Phat) d.1 t) hAd.2.1
    have hAC : (trainingMarginal (PF t) : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂ := by
      rw [← hMarg.2.2]
      exact withDensity_absolutelyContinuous _ _
    exact hRef.filter_mono hAC.ae_le
  have hγAnchor : γ Phat ∈ domain := (h_riesz (Phat,Qhat) h_anchor.1).2.1
  have hFixed (t : ℝ) (ht : |t| ≤ b) : χ (PF t) (QF t)=∫ z, m₁ z (γ Phat) ∂(QF t : Measure (Z₁ × Z₂)) := by
    obtain ⟨_hDense,hγt,_hLin,_hMeas,_hNZ,_hNuEq,_hAeq,_hNu,L,_hLν,hExt⟩ := h_riesz (PF t,QF t) (hAt t ht).1.1
    exact target_integral_of_domain_ae (PF t) (QF t) m₁ γ (γ Phat) domain L hExt hγt hγAnchor (hInvAE t ht)
  have hP (t : ℝ) (ht : |t| ≤ b) : ∃ R : ProbabilityMeasure ((Z₁ × Z₂) × W),
      (R : Measure _).toSignedMeasure=(Phat : Measure _).toSignedMeasure+t • G := by
    obtain ⟨R,S,hR,_hS,_hBase⟩ := hSeg t (ht.trans hbδ)
    exact ⟨R,hR⟩
  have hQ (t : ℝ) (ht : |t| ≤ b) : ∃ S : ProbabilityMeasure (Z₁ × Z₂),
      (S : Measure _).toSignedMeasure=(Qhat : Measure _).toSignedMeasure+t • K := by
    obtain ⟨R,S,_hR,hS,_hBase⟩ := hSeg t (ht.trans hbδ)
    exact ⟨S,hS⟩
  have hm : |(-b)| ≤ b := by rw [abs_neg,abs_of_pos hb]
  have hp : |b| ≤ b := by rw [abs_of_pos hb]
  have hMinus : Integrable (fun z => m₁ z (γ Phat)) (QF (-b) : Measure (Z₁ × Z₂)) :=
    ((h_integrable (PF (-b),QF (-b)) (hAt (-b) hm).1.1).1 _ hγAnchor).1
  have hPlus : Integrable (fun z => m₁ z (γ Phat)) (QF b : Measure (Z₁ × Z₂)) :=
    ((h_integrable (PF b,QF b) (hAt b hp).1.1).1 _ hγAnchor).1
  let Eminus := ∫ z, m₁ z (γ Phat) ∂(QF (-b) : Measure (Z₁ × Z₂))
  let Eplus := ∫ z, m₁ z (γ Phat) ∂(QF b : Measure (Z₁ × Z₂))
  let A := (Eplus-Eminus)/(2*b)
  let B := (Eplus+Eminus)/2
  have hAffine (t : ℝ) (ht : |t| ≤ b) : χ (PF t) (QF t)=A*t+B := by
    rw [hFixed t ht,signed_path_expectation_affine Qhat K b hb hQ (fun z => m₁ z (γ Phat)) hMinus hPlus t ht]
    dsimp only [A,B,Eminus,Eplus,QF]
    field_simp
    ring
  have hDiag := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat
    (p Phat) (p Phat) (q Qhat) (q Qhat) d r δ hδ hSeg
  have hSecond := (h_targetC2 Phat Qhat (p Phat) (q Qhat) hBase).2 d hd d hd hDiag
  exact diagonal_second_zero_of_affine Phat Qhat G K χ b A B
    (targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d) hb hP hQ hAffine hSecond

omit [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW] in
set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- [The moment along the signed target direction has a continuous linear extension on the anchor population L2 space and is integrable throughout the common raw domain](goal). Assume [an admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG) and [the target direction-norm axioms](hyp:h_normK). Assume [the standing positive anchor density bounds](hyp:h_density), [positive neighborhood radii and smoothness constants](hyp:h_neighborhood) and [local L2 differentiability of both nuisance maps](hyp:h_nuisanceC2). Assume [the uniform nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor remainder bound](hyp:h_remainder) and [the first derivative-change bound](hyp:h_change). Assume [twice differentiability of the actual target](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian) and [convexity and integrability of the slice class](hyp:h_convex). Assume [the conditional-slice class factorization](hyp:h_slice), [the target-linked moment extensions and Riesz and score representations](hyp:h_riesz) and [integrability of the moments, scores and cross-law products](hyp:h_integrable). Assume [the integrated target slice formula](hyp:h_representation), [dominated differentiation of the target slices](hyp:h_dominated) and [selected nuisance versions on every admissible presentation](hyp:h_owner). Assume [an admitted finite local direction](hyp:hd). -/
lemma local_direction_integral_extension
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat))
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p Phat) (q
      Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p Phat) (q Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Assumptions.LinearRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)

    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)

    (d : RawDirection (Z₁ × Z₂) W)
    (hd : LocalDirection μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Phat Qhat (p Phat) (q Qhat) d) :
    ∃ L : StrongDual ℝ (PopulationL2 Phat),
      ExtendsDomainIntegral Phat domain (fun f => ∫ z, m₁ z f*d.2 z ∂μ₁.prod μ₂) L ∧
      ∀ f ∈ domain, Integrable (fun z => m₁ z f*d.2 z) (μ₁.prod μ₂) := by
  classical
  obtain ⟨b₀,b₁,hDens⟩ := h_density
  obtain ⟨δ,hδ,hSeg⟩ := hd.2
  let n := rawDirectionNorm μ₁ μ₂ μW normG normK d
  have hn : 0 ≤ n := ENNReal.toReal_nonneg
  let C := max 1 n
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let a := min δ (b₀/(2*C))
  have ha : 0 < a := lt_min hδ (div_pos hDens.2.2.1 (by positivity))
  have haδ : a ≤ δ := min_le_left _ _
  have haCap : a ≤ b₀/(2*C) := min_le_right _ _
  let G := ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1
  let K := (μ₁.prod μ₂).withDensityᵥ d.2
  let PF := fun t => signedPathLaw Phat G t
  let QF := fun t => signedPathLaw Qhat K t
  have hAt (t : ℝ) (ht : |t| ≤ a) : RegularBase μ₁ μ₂ μW M model (p Phat) (q Qhat) r
      (PF t) (QF t) (Definitions.affineDensity (p Phat) d.1 t) (Definitions.affineDensity (q Qhat) d.2 t) :=
    ParametricPathComponents.regular_segment_actual_base μ₁ μ₂ μW M model Phat Qhat
      (p Phat) (p Phat) (q Qhat) (q Qhat) d r δ t hSeg (ht.trans haδ)
  have hDir := finite_direction_density_le_norm μ₁ μ₂ μW normG normK h_normG h_normK d hd.1
  have hTrain (t : ℝ) (ht : |t| ≤ a) : (PF t : Measure ((Z₁ × Z₂) × W)) ≤ (2 : ℝ≥0∞) • (Phat : Measure _) := by
    have hStep := single_density_distance_le ((μ₁.prod μ₂).prod μW) (p Phat) d.1 n t hDir.1
    have htn : |t| *n ≤ b₀ := by
      have htC := mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) n) (abs_nonneg t)
      have haC := (le_div_iff₀ (by positivity : 0 < 2*C)).mp haCap
      have htt := mul_le_mul_of_nonneg_right ht hC.le
      change |t| *n ≤ |t| *C at htC
      nlinarith [hDens.2.2.1]
    exact Case1FeasibilityComponents.measure_le_twice ((μ₁.prod μ₂).prod μW) Phat (PF t) (p Phat)
      (Definitions.affineDensity (p Phat) d.1 t) hDens.1 (hAt t ht).1.2.1 b₀ hDens.2.2.1
      (hDens.2.2.2.2.1.mono fun _ hx => hx.1) (hStep.trans (ENNReal.ofReal_le_ofReal htn))
  have hm : |(-a)| ≤ a := by rw [abs_neg,abs_of_pos ha]
  have hp : |a| ≤ a := by rw [abs_of_pos ha]
  obtain ⟨_hDenseM,_hγM,_hLinearM,_hMeasM,_hNZM,_hEqM,_hAM,_hνM,Lm,_hRepM,hExtM⟩ :=
    h_riesz (PF (-a),QF (-a)) (hAt (-a) hm).1.1
  obtain ⟨_hDenseP,_hγP,_hLinearP,_hMeasP,_hNZP,_hEqP,_hAP,_hνP,Lp,_hRepP,hExtP⟩ :=
    h_riesz (PF a,QF a) (hAt a hp).1.1
  have hLm := extends_domain_of_witnesses (PF (-a)) domain (fun f => ∫ z, m₁ z f ∂(QF (-a) : Measure _)) Lm hExtM
  have hLp := extends_domain_of_witnesses (PF a) domain (fun f => ∫ z, m₁ z f ∂(QF a : Measure _)) Lp hExtP
  have hIm (f : Z₁ × Z₂ → ℝ) (hf : f ∈ domain) : Integrable (fun z => m₁ z f) (QF (-a) : Measure _) :=
    ((h_integrable (PF (-a),QF (-a)) (hAt (-a) hm).1.1).1 f hf).1
  have hIp (f : Z₁ × Z₂ → ℝ) (hf : f ∈ domain) : Integrable (fun z => m₁ z f) (QF a : Measure _) :=
    ((h_integrable (PF a,QF a) (hAt a hp).1.1).1 f hf).1
  have hQm := (hAt (-a) hm).1.2.2.1
  have hQp := (hAt a hp).1.2.2.1
  obtain ⟨L,hL⟩ := directional_extension_from_endpoints (μ₁.prod μ₂) Phat (PF (-a)) (PF a) (QF (-a)) (QF a)
    (q Qhat) d.2 a ha hQm hQp domain m₁ Lm Lp hLm hLp hIm hIp 2 2 (by norm_num) (by norm_num)
    (Case1FeasibilityComponents.training_marginal_domination Phat (PF (-a)) (hTrain (-a) hm))
    (Case1FeasibilityComponents.training_marginal_domination Phat (PF a) (hTrain a hp))
  refine ⟨L,hL,?_⟩
  intro f hf
  exact (endpoint_integral_difference (μ₁.prod μ₂) (QF (-a)) (QF a) (q Qhat) d.2 a ha hQm hQp
    (fun z => m₁ z f) (hIm f hf) (hIp f hf)).1

set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- [The actual first target derivative is the sum of the extended target moment of the nuisance derivative and the signed-target moment of the anchor nuisance](goal). Assume [an admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG) and [the target direction-norm axioms](hyp:h_normK). Assume [the standing positive anchor density bounds](hyp:h_density), [positive neighborhood radii and smoothness constants](hyp:h_neighborhood) and [local L2 differentiability of both nuisance maps](hyp:h_nuisanceC2). Assume [the uniform nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor remainder bound](hyp:h_remainder) and [the first derivative-change bound](hyp:h_change). Assume [twice differentiability of the actual target](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian) and [convexity and integrability of the slice class](hyp:h_convex). Assume [the conditional-slice class factorization](hyp:h_slice), [the target-linked moment extensions and Riesz and score representations](hyp:h_riesz) and [integrability of the moments, scores and cross-law products](hyp:h_integrable). Assume [the integrated target slice formula](hyp:h_representation), [dominated differentiation of the target slices](hyp:h_dominated) and [selected nuisance versions on every admissible presentation](hyp:h_owner). Assume [an admitted finite local direction](hyp:hd). -/
lemma actual_target_first
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat))
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p Phat) (q
      Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p Phat) (q Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Assumptions.LinearRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)

    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)

    (d : RawDirection (Z₁ × Z₂) W)
    (hd : LocalDirection μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Phat Qhat (p Phat) (q Qhat) d) :
    targetFirstRaw μ₁ μ₂ μW Phat Qhat χ d =
      extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f ∂(Qhat : Measure _))
        (l2First (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d)+
      ∫ z, m₁ z (γ Phat)*d.2 z ∂μ₁.prod μ₂ := by
  classical
  obtain ⟨δ,hδ,hSeg⟩ := hd.2
  have hBase := Case1FeasibilityComponents.regular_base_of_segment μ₁ μ₂ μW M model Phat Qhat
    (p Phat) (p Phat) (q Qhat) (q Qhat) d r δ hδ.le hSeg
  have hC2 := (h_nuisanceC2 Phat Qhat (p Phat) (q Qhat) hBase).1
  obtain ⟨⟨a,ha,hMem⟩,hg⟩ := hC2.2.1 d hd
  have hDensityCopy := h_density
  obtain ⟨b₀,b₁,hDens⟩ := hDensityCopy
  obtain ⟨C,hC,hBound⟩ := anchor_marginal_reference_domination (μ₁.prod μ₂) μW Phat Qhat
    (p Phat) (q Qhat) hDens.1 hDens.2.1 b₀ b₁ hDens.2.2.1
    (hDens.2.2.2.2.1.mono fun _ hz => hz.1) (hDens.2.2.2.2.1.mono fun _ hz => hz.2)
  obtain ⟨hDense,hγ₀,_hLin,_hMeas,_hNZ,_hNuEq,_hAeq,_hNu,L₀,_hLν,hExt₀⟩ := h_riesz (Phat,Qhat) h_anchor.1
  have hL₀ := extends_domain_of_witnesses Phat domain _ L₀ hExt₀
  obtain ⟨Ld,hLd,hIntd⟩ := local_direction_integral_extension μ₁ μ₂ μW M p q coupling Phat Qhat
    normG normK m₁ ρ νm νρ domain γClass αClass Γγ Γα valueγ valueα Φ r ct L₁ L₂ Lχ₂ Lχ₃
    h_anchor h_normG h_normK h_density h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder
    h_change h_targetC2 h_hessian h_convex h_slice h_riesz h_integrable h_representation h_dominated h_owner d hd
  let T : Lp ℝ 2 (μ₁.prod μ₂) →L[ℝ] PopulationL2 Phat := Lp.LpToLpOfMeasureLeSMul hC hBound
  let A := L₀.comp T
  let B := Ld.comp T
  let g := fun t => presentationL2 (μ₁.prod μ₂) (rawGamma valueγ
    (Definitions.affineDensity (p Phat) d.1 t) (Definitions.affineDensity (q Qhat) d.2 t))
  let G := ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1
  let K := (μ₁.prod μ₂).withDensityᵥ d.2
  let PF := fun t => signedPathLaw Phat G t
  let QF := fun t => signedPathLaw Qhat K t
  let b := min δ a
  have hb : 0 < b := lt_min hδ ha
  have hAt (t : ℝ) (ht : |t| < b) : RegularBase μ₁ μ₂ μW M model (p Phat) (q Qhat) r
      (PF t) (QF t) (Definitions.affineDensity (p Phat) d.1 t) (Definitions.affineDensity (q Qhat) d.2 t) :=
    ParametricPathComponents.regular_segment_actual_base μ₁ μ₂ μW M model Phat Qhat
      (p Phat) (p Phat) (q Qhat) (q Qhat) d r δ t hSeg (ht.le.trans (min_le_left _ _))
  have hEq (t : ℝ) (ht : |t| < b) : χ (PF t) (QF t)=A (g t)+t*B (g t) := by
    have hRaw := (hAt t ht).1
    have hγ : γ (PF t) ∈ domain := (h_riesz (PF t,QF t) hRaw.1).2.1
    have hAE := (Case1FeasibilityComponents.actual_nuisance_versions μ₁ μ₂ μW M p q coupling
      γClass αClass Γγ Γα valueγ valueα h_owner (PF t) (QF t) _ _ hRaw).2.2.2.2.1
    have hM := hMem t (ht.trans_le (min_le_right _ _))
    have hA := domain_operator_raw_presentation Phat domain _ hDense L₀ hL₀
      (μ₁.prod μ₂) C hC hBound _ (γ (PF t)) hM hγ hAE
    have hB := domain_operator_raw_presentation Phat domain _ hDense Ld hLd
      (μ₁.prod μ₂) C hC hBound _ (γ (PF t)) hM hγ hAE
    have hF := ((h_integrable (Phat,Qhat) h_anchor.1).1 _ hγ).1
    change (∫ z, m₁ z (γ (PF t)) ∂(QF t : Measure _))=A (g t)+t*B (g t)
    rw [affine_measure_integral (μ₁.prod μ₂) Qhat (QF t) (q Qhat) d.2 t hDens.2.1 hRaw.2.2.1
      _ hF (hIntd _ hγ)]
    exact congrArg₂ (fun x y : ℝ => x+t*y) hA.symm hB.symm
  have hProxy := affine_functional_first A B g _ hg
  have hActual : HasDerivAt (fun t => χ (PF t) (QF t))
      (A (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d)+B (g 0)) 0 := by
    apply hProxy.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (show -b < (0 : ℝ) by linarith) hb] with t ht
    exact hEq t (abs_lt.mpr ht)
  have hE := extended_integral_ref_class Phat domain _ hDense L₀ hL₀ (μ₁.prod μ₂) C hC hBound
    (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d)
  have hZero : rawGamma valueγ (Definitions.affineDensity (p Phat) d.1 0)
      (Definitions.affineDensity (q Qhat) d.2 0)=γ Phat := by
    have hpZero : Definitions.affineDensity (p Phat) d.1 0=p Phat := by
      funext o
      simp only [Definitions.affineDensity,zero_mul,add_zero]
    rw [hpZero]
    rfl
  have hB₀ : B (g 0)=∫ z, m₁ z (γ Phat)*d.2 z ∂μ₁.prod μ₂ := by
    apply domain_operator_raw_presentation Phat domain _ hDense Ld hLd (μ₁.prod μ₂) C hC hBound
      _ (γ Phat) (hMem 0 (by simpa using ha)) hγ₀
    exact Filter.EventuallyEq.of_eq hZero
  exact hActual.deriv.trans (congrArg₂ (fun x y : ℝ => x+y) hE.symm hB₀)

set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- [The actual mixed target derivative equals the extended target moment of the mixed nuisance derivative plus both signed-direction cross terms](goal). Assume [an admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG) and [the target direction-norm axioms](hyp:h_normK). Assume [the standing positive anchor density bounds](hyp:h_density), [positive neighborhood radii and smoothness constants](hyp:h_neighborhood) and [local L2 differentiability of both nuisance maps](hyp:h_nuisanceC2). Assume [the uniform nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor remainder bound](hyp:h_remainder) and [the first derivative-change bound](hyp:h_change). Assume [twice differentiability of the actual target](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian) and [convexity and integrability of the slice class](hyp:h_convex). Assume [the conditional-slice class factorization](hyp:h_slice), [the target-linked moment extensions and Riesz and score representations](hyp:h_riesz) and [integrability of the moments, scores and cross-law products](hyp:h_integrable). Assume [the integrated target slice formula](hyp:h_representation), [dominated differentiation of the target slices](hyp:h_dominated) and [selected nuisance versions on every admissible presentation](hyp:h_owner). Assume [an admitted finite local direction](hyp:hd), [a second admitted finite local direction](hyp:he) and [a regular two-direction rectangle](hyp:hReg). -/
lemma actual_target_mixed
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat))
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p Phat) (q
      Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p Phat) (q Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Assumptions.LinearRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)

    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)

    (d : RawDirection (Z₁ × Z₂) W)
    (hd : LocalDirection μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Phat Qhat (p Phat) (q Qhat) d)
    (e : RawDirection (Z₁ × Z₂) W)
    (he : LocalDirection μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Phat Qhat (p Phat) (q Qhat) e)
    (hReg : RegularRectangle μ₁ μ₂ μW M model (p Phat) (q Qhat) r Phat Qhat (p Phat) (q Qhat) d e) :
    targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d e =
      extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f ∂(Qhat : Measure _))
        (l2Second (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d e)+
      extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f*d.2 z ∂μ₁.prod μ₂)
        (l2First (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) e)+
      extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f*e.2 z ∂μ₁.prod μ₂)
        (l2First (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d) := by
  classical
  obtain ⟨δ,hδ,hSeg⟩ := hd.2
  have hBase := Case1FeasibilityComponents.regular_base_of_segment μ₁ μ₂ μW M model Phat Qhat
    (p Phat) (p Phat) (q Qhat) (q Qhat) d r δ hδ.le hSeg
  have hC2 := (h_nuisanceC2 Phat Qhat (p Phat) (q Qhat) hBase).1
  obtain ⟨⟨aG,bG,haG,hbG,hGamma⟩,hOuter⟩ := hC2.2.2.1 d hd e he hReg
  have hDensityCopy := h_density
  obtain ⟨b₀,b₁,hDens⟩ := hDensityCopy
  obtain ⟨C,hC,hBound⟩ := anchor_marginal_reference_domination (μ₁.prod μ₂) μW Phat Qhat
    (p Phat) (q Qhat) hDens.1 hDens.2.1 b₀ b₁ hDens.2.2.1
    (hDens.2.2.2.2.1.mono fun _ hz => hz.1) (hDens.2.2.2.2.1.mono fun _ hz => hz.2)
  obtain ⟨hDense,hγ₀,_hLin,_hMeas,_hNZ,_hNuEq,_hAeq,_hNu,L₀,_hLν,hExt₀⟩ := h_riesz (Phat,Qhat) h_anchor.1
  have hL₀ := extends_domain_of_witnesses Phat domain _ L₀ hExt₀
  obtain ⟨Ld,hLd,hIntd⟩ := local_direction_integral_extension μ₁ μ₂ μW M p q coupling Phat Qhat
    normG normK m₁ ρ νm νρ domain γClass αClass Γγ Γα valueγ valueα Φ r ct L₁ L₂ Lχ₂ Lχ₃
    h_anchor h_normG h_normK h_density h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder
    h_change h_targetC2 h_hessian h_convex h_slice h_riesz h_integrable h_representation h_dominated h_owner d hd
  obtain ⟨Le,hLe,hInte⟩ := local_direction_integral_extension μ₁ μ₂ μW M p q coupling Phat Qhat
    normG normK m₁ ρ νm νρ domain γClass αClass Γγ Γα valueγ valueα Φ r ct L₁ L₂ Lχ₂ Lχ₃
    h_anchor h_normG h_normK h_density h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder
    h_change h_targetC2 h_hessian h_convex h_slice h_riesz h_integrable h_representation h_dominated h_owner e he
  let T : Lp ℝ 2 (μ₁.prod μ₂) →L[ℝ] PopulationL2 Phat := Lp.LpToLpOfMeasureLeSMul hC hBound
  let A := L₀.comp T
  let B := Ld.comp T
  let COp := Le.comp T
  let g := fun s t => presentationL2 (μ₁.prod μ₂) (rawGamma valueγ
    (Definitions.twoParameterDensity (p Phat) d.1 e.1 s t)
    (Definitions.twoParameterDensity (q Qhat) d.2 e.2 s t))
  let u := fun s => nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ)
    (Definitions.affineDensity (p Phat) d.1 s) (Definitions.affineDensity (q Qhat) d.2 s) e
  let PF := fun s t => signedTwoParameterLaw Phat
    (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) s t
  let QF := fun s t => signedTwoParameterLaw Qhat
    ((μ₁.prod μ₂).withDensityᵥ d.2) ((μ₁.prod μ₂).withDensityᵥ e.2) s t
  obtain ⟨aR,bR,haR,hbR,hRect,_hDist⟩ := hReg
  let a := min aR aG
  let b := min bR bG
  have ha : 0 < a := lt_min haR haG
  have hb : 0 < b := lt_min hbR hbG
  have hAt (s t : ℝ) (hs : |s| < a) (ht : |t| < b) :
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model (PF s t) (QF s t)
        (Definitions.twoParameterDensity (p Phat) d.1 e.1 s t)
        (Definitions.twoParameterDensity (q Qhat) d.2 e.2 s t) :=
    Case1GapComponents.rectangle_actual_admissible μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
      d e aR bR s t hRect (hs.le.trans (min_le_left _ _)) (ht.le.trans (min_le_left _ _))
  have hEq (s t : ℝ) (hs : |s| < a) (ht : |t| < b) :
      χ (PF s t) (QF s t)=A (g s t)+s*B (g s t)+t*COp (g s t) := by
    have hRaw := hAt s t hs ht
    have hγ : γ (PF s t) ∈ domain := (h_riesz (PF s t,QF s t) hRaw.1).2.1
    have hAE := (Case1FeasibilityComponents.actual_nuisance_versions μ₁ μ₂ μW M p q coupling
      γClass αClass Γγ Γα valueγ valueα h_owner (PF s t) (QF s t) _ _ hRaw).2.2.2.2.1
    have hM := (hGamma s t (hs.trans_le (min_le_right _ _)) (ht.trans_le (min_le_right _ _))).1
    have hA := domain_operator_raw_presentation Phat domain _ hDense L₀ hL₀
      (μ₁.prod μ₂) C hC hBound _ (γ (PF s t)) hM hγ hAE
    have hB := domain_operator_raw_presentation Phat domain _ hDense Ld hLd
      (μ₁.prod μ₂) C hC hBound _ (γ (PF s t)) hM hγ hAE
    have hE := domain_operator_raw_presentation Phat domain _ hDense Le hLe
      (μ₁.prod μ₂) C hC hBound _ (γ (PF s t)) hM hγ hAE
    have hF := ((h_integrable (Phat,Qhat) h_anchor.1).1 _ hγ).1
    change (∫ z, m₁ z (γ (PF s t)) ∂(QF s t : Measure _))=A (g s t)+s*B (g s t)+t*COp (g s t)
    rw [rectangle_measure_integral (μ₁.prod μ₂) Qhat (QF s t) (q Qhat) d.2 e.2 s t
      hDens.2.1 hRaw.2.2.1 _ hF (hIntd _ hγ) (hInte _ hγ)]
    rw [show A (g s t)=_ from hA,show B (g s t)=_ from hB,show COp (g s t)=_ from hE]
  have hInner (s : ℝ) (hs : |s| < a) : HasDerivAt (g s) (u s) 0 := by
    have h := (hGamma s 0 (hs.trans_le (min_le_right _ _)) (by simpa using hbG)).2
    convert h using 1
    rfl
  have hBaseG : HasDerivAt (fun s => g s 0)
      (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d) 0 := by
    have hpZero (s : ℝ) : Definitions.twoParameterDensity (p Phat) d.1 e.1 s 0=
        Definitions.affineDensity (p Phat) d.1 s := by
      funext o
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    have hqZero (s : ℝ) : Definitions.twoParameterDensity (q Qhat) d.2 e.2 s 0=
        Definitions.affineDensity (q Qhat) d.2 s := by
      funext z
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    have hCurve : (fun s => g s 0)=(fun s => presentationL2 (μ₁.prod μ₂) (rawGamma valueγ
        (Definitions.affineDensity (p Phat) d.1 s) (Definitions.affineDensity (q Qhat) d.2 s))) := by
      funext s
      dsimp only [g]
      rw [hpZero,hqZero]
    rw [hCurve]
    exact (hC2.2.1 d hd).2
  have hProxy := affine_functional_mixed A B COp g u _ _ a ha hInner hOuter hBaseG
  have hActual : HasDerivAt (fun s => deriv (fun t => χ (PF s t) (QF s t)) 0)
      (A (nuisanceSecond (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d e)+
        B (u 0)+COp (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d)) 0 := by
    apply hProxy.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with s hs
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds (show -b < (0 : ℝ) by linarith) hb] with t ht
    exact hEq s t (abs_lt.mpr hs) (abs_lt.mpr ht)
  have hA := extended_integral_ref_class Phat domain _ hDense L₀ hL₀ (μ₁.prod μ₂) C hC hBound
    (nuisanceSecond (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d e)
  have hB := extended_integral_ref_class Phat domain _ hDense Ld hLd (μ₁.prod μ₂) C hC hBound
    (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) e)
  have hE := extended_integral_ref_class Phat domain _ hDense Le hLe (μ₁.prod μ₂) C hC hBound
    (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d)
  have hu : u 0=nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) e := by
    have hpZero : Definitions.affineDensity (p Phat) d.1 0=p Phat := by
      funext o
      simp only [Definitions.affineDensity,zero_mul,add_zero]
    have hqZero : Definitions.affineDensity (q Qhat) d.2 0=q Qhat := by
      funext z
      simp only [Definitions.affineDensity,zero_mul,add_zero]
    dsimp only [u]
    rw [hpZero,hqZero]
  rw [hu] at hActual
  exact hActual.deriv.trans (congrArg₂ (fun x y : ℝ => x+y) (congrArg₂ (fun x y : ℝ => x+y) hA.symm hB.symm) hE.symm)

end Papers.GeneralFunctional.TargetDifferentialLawComponents
