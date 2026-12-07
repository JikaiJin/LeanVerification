module

public import Papers.GeneralFunctional.GeneralFeasibleBumpReviewProposal
public import Papers.GeneralFunctional.Helpers.PresentationBridges
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Convert
public import Papers.GeneralFunctional.LawInvariantComponents
public import Papers.GeneralFunctional.Helpers.TargetRegularity
public import Papers.GeneralFunctional.Helpers.Representation
public import Papers.GeneralFunctional.ParametricPathComponents
public import Papers.GeneralFunctional.Helpers.Alternatives
public import Papers.GeneralFunctional.BumpPresentationComponents
public import Papers.GeneralFunctional.FixedKernelLowerSourceComponents
public import Papers.GeneralFunctional.NormedBumpedSliceScopeReviewProposal
public import Papers.GeneralFunctional.FixedKernelCanonicalSourceComponents
public import Papers.GeneralFunctional.AlignmentV2CommonMainComponents
public import Papers.GeneralFunctional.AlignmentV2SourceOwnerComponents
public import Papers.GeneralFunctional.AlignmentV2WeakOwnerBump

/-!
# AlignmentV2NaturalDifferentialComponents

Existing source interfaces and checked proofs, exported through the module system.
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory Filter
open scoped ENNReal NNReal
open MeasureTheory Filter
open scoped ENNReal
open MeasureTheory Filter
open scoped ENNReal
namespace Papers.GeneralFunctional.RawCommonVersionsProposal


section Reference
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (phat p0 : (Z₁ × Z₂) × W → ℝ) (qhat q0 : Z₁ × Z₂ → ℝ) (r : ℝ)
  (hp : p0 =ᵐ[((μ₁.prod μ₂).prod μW)] phat) (hq : q0 =ᵐ[μ₁.prod μ₂] qhat)

include hp hq




variable (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)









end Reference

end Papers.GeneralFunctional.RawCommonVersionsProposal

open MeasureTheory Filter
open scoped ENNReal
open MeasureTheory Filter
open scoped ENNReal NNReal
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.NaturalDifferentialProposal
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

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in

/-- [The target’s diagonal second derivative vanishes along the admitted invariant direction. The nuisance invariance is interpreted on the same statistical classes and fixed path presentations used by the stated interface.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the fixed-version and class-compatibility owner](hyp:h_owner), [the raw signed-density direction](hyp:d), [the finite raw-direction certificate](hyp:hd), [the actual fixed-time invariance](hyp:hInv). -/
lemma generic_invariant_target_diagonal_zero
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat p0 q0)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat p0 q0)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model p0 q0
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat p0 q0 normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat p0 q0
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat p0 q0 normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model p0 q0 normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model p0 q0 normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model p0 q0 normG normK r Φ)

    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)

    (d : RawDirection (Z₁ × Z₂) W)
    (hd : LocalDirection μ₁ μ₂ μW M model p0 q0 normG normK r Phat Qhat p0 q0 d)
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
    p0 p0 q0 q0 d r δ hδ.le hSeg
  have hAt (t : ℝ) (ht : |t| ≤ b) : RegularBase μ₁ μ₂ μW M model p0 q0 r
      (PF t) (QF t) (Definitions.affineDensity p0 d.1 t) (Definitions.affineDensity q0 d.2 t) :=
    ParametricPathComponents.regular_segment_actual_base μ₁ μ₂ μW M model Phat Qhat
      p0 p0 q0 q0 d r δ t hSeg (ht.trans hbδ)
  have hInvAE (t : ℝ) (ht : |t| ≤ b) : γ (PF t) =ᵐ[(trainingMarginal (PF t) : Measure (Z₁ × Z₂))] γ Phat := by
    have hAd := (hAt t ht).1
    have hStat := Case1FeasibilityComponents.feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling
      (PF t) (QF t) hAd.1
    have hV := (h_owner (PF t) (QF t) (p (PF t)) (q (QF t)) hStat).1
    have hStatAnchor := Case1FeasibilityComponents.feasibleModel_selected_admissible
      μ₁ μ₂ μW M p q coupling Phat Qhat h_anchor.1
    have hA := (h_owner Phat Qhat (p Phat) (q Qhat) hStatAnchor).1
    have hClass : γClass (PF t) = γClass Phat := hInv t (ht.trans hbct)
    rw [hClass] at hV
    have hRef := selectedVersions_ae_eq (γClass Phat) _ _ hV hA
    have hMarg := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW (PF t)
      (Definitions.affineDensity p0 d.1 t) hAd.2.1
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
    p0 p0 q0 q0 d r δ hδ hSeg
  have hSecond := (h_targetC2 Phat Qhat p0 q0 hBase).2 d hd d hd hDiag
  exact Papers.GeneralFunctional.TargetDifferentialComponents.diagonal_second_zero_of_affine Phat Qhat G K χ b A B
    (targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d) hb hP hQ hAffine hSecond

omit [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW] in
set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in

/-- [An admitted local direction has a bounded extension of its directional target-moment integral on the actual population L2 space.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the fixed-version and class-compatibility owner](hyp:h_owner), [the raw signed-density direction](hyp:d), [the finite raw-direction certificate](hyp:hd). -/
lemma generic_local_direction_integral_extension
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat p0 q0)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat p0 q0)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model p0 q0
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat p0 q0 normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat p0 q0
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat p0 q0 normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model p0 q0 normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model p0 q0 normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model p0 q0 normG normK r Φ)

    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)

    (d : RawDirection (Z₁ × Z₂) W)
    (hd : LocalDirection μ₁ μ₂ μW M model p0 q0 normG normK r Phat Qhat p0 q0 d) :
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
  have hAt (t : ℝ) (ht : |t| ≤ a) : RegularBase μ₁ μ₂ μW M model p0 q0 r
      (PF t) (QF t) (Definitions.affineDensity p0 d.1 t) (Definitions.affineDensity q0 d.2 t) :=
    ParametricPathComponents.regular_segment_actual_base μ₁ μ₂ μW M model Phat Qhat
      p0 p0 q0 q0 d r δ t hSeg (ht.trans haδ)
  have hDir := Papers.GeneralFunctional.TargetDifferentialComponents.finite_direction_density_le_norm μ₁ μ₂ μW normG normK h_normG h_normK d hd.1
  have hTrain (t : ℝ) (ht : |t| ≤ a) : (PF t : Measure ((Z₁ × Z₂) × W)) ≤ (2 : ℝ≥0∞) • (Phat : Measure _) := by
    have hStep := Papers.GeneralFunctional.TargetDifferentialComponents.single_density_distance_le ((μ₁.prod μ₂).prod μW) p0 d.1 n t hDir.1
    have htn : |t| *n ≤ b₀ := by
      have htC := mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) n) (abs_nonneg t)
      have haC := (le_div_iff₀ (by positivity : 0 < 2*C)).mp haCap
      have htt := mul_le_mul_of_nonneg_right ht hC.le
      change |t| *n ≤ |t| *C at htC
      nlinarith [hDens.2.2.1]
    exact Case1FeasibilityComponents.measure_le_twice ((μ₁.prod μ₂).prod μW) Phat (PF t) p0
      (Definitions.affineDensity p0 d.1 t) hDens.1 (hAt t ht).1.2.1 b₀ hDens.2.2.1
      (hDens.2.2.2.2.1.mono fun _ hx => hx.1) (hStep.trans (ENNReal.ofReal_le_ofReal htn))
  have hm : |(-a)| ≤ a := by rw [abs_neg,abs_of_pos ha]
  have hp : |a| ≤ a := by rw [abs_of_pos ha]
  obtain ⟨_hDenseM,_hγM,_hLinearM,_hMeasM,_hNZM,_hEqM,_hAM,_hνM,Lm,_hRepM,hExtM⟩ :=
    h_riesz (PF (-a),QF (-a)) (hAt (-a) hm).1.1
  obtain ⟨_hDenseP,_hγP,_hLinearP,_hMeasP,_hNZP,_hEqP,_hAP,_hνP,Lp,_hRepP,hExtP⟩ :=
    h_riesz (PF a,QF a) (hAt a hp).1.1
  have hLm := Papers.GeneralFunctional.TargetDifferentialComponents.extends_domain_of_witnesses (PF (-a)) domain (fun f => ∫ z, m₁ z f ∂(QF (-a) : Measure _)) Lm hExtM
  have hLp := Papers.GeneralFunctional.TargetDifferentialComponents.extends_domain_of_witnesses (PF a) domain (fun f => ∫ z, m₁ z f ∂(QF a : Measure _)) Lp hExtP
  have hIm (f : Z₁ × Z₂ → ℝ) (hf : f ∈ domain) : Integrable (fun z => m₁ z f) (QF (-a) : Measure _) :=
    ((h_integrable (PF (-a),QF (-a)) (hAt (-a) hm).1.1).1 f hf).1
  have hIp (f : Z₁ × Z₂ → ℝ) (hf : f ∈ domain) : Integrable (fun z => m₁ z f) (QF a : Measure _) :=
    ((h_integrable (PF a,QF a) (hAt a hp).1.1).1 f hf).1
  have hQm := (hAt (-a) hm).1.2.2.1
  have hQp := (hAt a hp).1.2.2.1
  obtain ⟨L,hL⟩ := Papers.GeneralFunctional.TargetDifferentialComponents.directional_extension_from_endpoints (μ₁.prod μ₂) Phat (PF (-a)) (PF a) (QF (-a)) (QF a)
    q0 d.2 a ha hQm hQp domain m₁ Lm Lp hLm hLp hIm hIp 2 2 (by norm_num) (by norm_num)
    (Case1FeasibilityComponents.training_marginal_domination Phat (PF (-a)) (hTrain (-a) hm))
    (Case1FeasibilityComponents.training_marginal_domination Phat (PF a) (hTrain a hp))
  refine ⟨L,hL,?_⟩
  intro f hf
  exact (Papers.GeneralFunctional.TargetDifferentialComponents.endpoint_integral_difference (μ₁.prod μ₂) (QF (-a)) (QF a) q0 d.2 a ha hQm hQp
    (fun z => m₁ z f) (hIm f hf) (hIp f hf)).1

set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in

/-- [The actual first target derivative equals the target-law pairing with the regression derivative plus the target-direction moment term, on the declared support and domain.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the fixed-version and class-compatibility owner](hyp:h_owner), [the raw signed-density direction](hyp:d), [the finite raw-direction certificate](hyp:hd). -/
lemma generic_actual_target_first
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat p0 q0)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat p0 q0)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model p0 q0
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat p0 q0 normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat p0 q0
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat p0 q0 normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model p0 q0 normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model p0 q0 normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model p0 q0 normG normK r Φ)

    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)

    (d : RawDirection (Z₁ × Z₂) W)
    (hd : LocalDirection μ₁ μ₂ μW M model p0 q0 normG normK r Phat Qhat p0 q0 d) :
    targetFirstRaw μ₁ μ₂ μW Phat Qhat χ d =
      extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f ∂(Qhat : Measure _))
        (l2First (μ₁.prod μ₂) (rawGamma valueγ) p0 q0 d)+
      ∫ z, m₁ z (γ Phat)*d.2 z ∂μ₁.prod μ₂ := by
  classical
  obtain ⟨δ,hδ,hSeg⟩ := hd.2
  have hBase := Case1FeasibilityComponents.regular_base_of_segment μ₁ μ₂ μW M model Phat Qhat
    p0 p0 q0 q0 d r δ hδ.le hSeg
  have hC2 := (h_nuisanceC2 Phat Qhat p0 q0 hBase).1
  obtain ⟨⟨a,ha,hMem⟩,hg⟩ := hC2.2.1 d hd
  have hDensityCopy := h_density
  obtain ⟨b₀,b₁,hDens⟩ := hDensityCopy
  obtain ⟨C,hC,hBound⟩ := Papers.GeneralFunctional.TargetDifferentialComponents.anchor_marginal_reference_domination (μ₁.prod μ₂) μW Phat Qhat
    p0 q0 hDens.1 hDens.2.1 b₀ b₁ hDens.2.2.1
    (hDens.2.2.2.2.1.mono fun _ hz => hz.1) (hDens.2.2.2.2.1.mono fun _ hz => hz.2)
  obtain ⟨hDense,hγ₀,_hLin,_hMeas,_hNZ,_hNuEq,_hAeq,_hNu,L₀,_hLν,hExt₀⟩ := h_riesz (Phat,Qhat) h_anchor.1
  have hL₀ := Papers.GeneralFunctional.TargetDifferentialComponents.extends_domain_of_witnesses Phat domain _ L₀ hExt₀
  obtain ⟨Ld,hLd,hIntd⟩ := generic_local_direction_integral_extension μ₁ μ₂ μW M p q coupling Phat Qhat
    normG normK m₁ ρ νm νρ domain γClass αClass Γγ Γα valueγ valueα Φ r ct L₁ L₂ Lχ₂ Lχ₃ p0 q0
    h_anchor h_normG h_normK h_density h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder
    h_change h_targetC2 h_hessian h_convex h_slice h_riesz h_integrable h_representation h_dominated h_owner d hd
  let T : Lp ℝ 2 (μ₁.prod μ₂) →L[ℝ] PopulationL2 Phat := Lp.LpToLpOfMeasureLeSMul hC hBound
  let A := L₀.comp T
  let B := Ld.comp T
  let g := fun t => presentationL2 (μ₁.prod μ₂) (rawGamma valueγ
    (Definitions.affineDensity p0 d.1 t) (Definitions.affineDensity q0 d.2 t))
  let G := ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1
  let K := (μ₁.prod μ₂).withDensityᵥ d.2
  let PF := fun t => signedPathLaw Phat G t
  let QF := fun t => signedPathLaw Qhat K t
  let b := min δ a
  have hb : 0 < b := lt_min hδ ha
  have hAt (t : ℝ) (ht : |t| < b) : RegularBase μ₁ μ₂ μW M model p0 q0 r
      (PF t) (QF t) (Definitions.affineDensity p0 d.1 t) (Definitions.affineDensity q0 d.2 t) :=
    ParametricPathComponents.regular_segment_actual_base μ₁ μ₂ μW M model Phat Qhat
      p0 p0 q0 q0 d r δ t hSeg (ht.le.trans (min_le_left _ _))
  have hEq (t : ℝ) (ht : |t| < b) : χ (PF t) (QF t)=A (g t)+t*B (g t) := by
    have hRaw := (hAt t ht).1
    have hγ : γ (PF t) ∈ domain := (h_riesz (PF t,QF t) hRaw.1).2.1
    have hAE := (Case1FeasibilityComponents.actual_nuisance_versions μ₁ μ₂ μW M p q coupling
      γClass αClass Γγ Γα valueγ valueα h_owner (PF t) (QF t) _ _ hRaw).2.2.2.2.1
    have hM := hMem t (ht.trans_le (min_le_right _ _))
    have hA := Papers.GeneralFunctional.TargetDifferentialComponents.domain_operator_raw_presentation Phat domain _ hDense L₀ hL₀
      (μ₁.prod μ₂) C hC hBound _ (γ (PF t)) hM hγ hAE
    have hB := Papers.GeneralFunctional.TargetDifferentialComponents.domain_operator_raw_presentation Phat domain _ hDense Ld hLd
      (μ₁.prod μ₂) C hC hBound _ (γ (PF t)) hM hγ hAE
    have hF := ((h_integrable (Phat,Qhat) h_anchor.1).1 _ hγ).1
    change (∫ z, m₁ z (γ (PF t)) ∂(QF t : Measure _))=A (g t)+t*B (g t)
    rw [Papers.GeneralFunctional.TargetDifferentialComponents.affine_measure_integral (μ₁.prod μ₂) Qhat (QF t) q0 d.2 t hDens.2.1 hRaw.2.2.1
      _ hF (hIntd _ hγ)]
    exact congrArg₂ (fun x y : ℝ => x+t*y) hA.symm hB.symm
  have hProxy := Papers.GeneralFunctional.TargetDifferentialComponents.affine_functional_first A B g _ hg
  have hActual : HasDerivAt (fun t => χ (PF t) (QF t))
      (A (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) p0 q0 d)+B (g 0)) 0 := by
    apply hProxy.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (show -b < (0 : ℝ) by linarith) hb] with t ht
    exact hEq t (abs_lt.mpr ht)
  have hE := Papers.GeneralFunctional.TargetDifferentialComponents.extended_integral_ref_class Phat domain _ hDense L₀ hL₀ (μ₁.prod μ₂) C hC hBound
    (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) p0 q0 d)
  have hZero : rawGamma valueγ (Definitions.affineDensity p0 d.1 0)
      (Definitions.affineDensity q0 d.2 0) =ᵐ[μ₁.prod μ₂] γ Phat := by
    have hpZero : Definitions.affineDensity p0 d.1 0=p0 := by
      funext o
      simp only [Definitions.affineDensity,zero_mul,add_zero]
    rw [hpZero]
    exact (Case1FeasibilityComponents.actual_nuisance_versions μ₁ μ₂ μW M p q coupling
      γClass αClass Γγ Γα valueγ valueα h_owner Phat Qhat p0 q0 h_anchor).2.2.2.2.1
  have hB₀ : B (g 0)=∫ z, m₁ z (γ Phat)*d.2 z ∂μ₁.prod μ₂ := by
    apply Papers.GeneralFunctional.TargetDifferentialComponents.domain_operator_raw_presentation Phat domain _ hDense Ld hLd (μ₁.prod μ₂) C hC hBound
      _ (γ Phat) (hMem 0 (by simpa using ha)) hγ₀
    exact hZero
  exact hActual.deriv.trans (congrArg₂ (fun x y : ℝ => x+y) hE.symm hB₀)

set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in

/-- [The actual mixed target derivative equals the regression mixed-derivative pairing plus both target-direction cross terms on the admitted rectangle and domain.](goal) Use [the admissible anchor presentation](hyp:h_anchor), [the training direction-norm axioms](hyp:h_normG), [the target direction-norm axioms](hyp:h_normK), [the anchor density bounds](hyp:h_density), [the positive local radii and regularity constants](hyp:h_neighborhood), [the nuisance path differentiability](hyp:h_nuisanceC2), [the nuisance derivative bounds](hyp:h_nuisanceBounds), [the nuisance Taylor bounds](hyp:h_remainder), [the first-derivative variation bound](hyp:h_change), [the target path differentiability](hyp:h_targetC2), [the target Hessian and variation bounds](hyp:h_hessian), [the convex integrable slice class](hyp:h_convex), [the nuisance slice-class dependence](hyp:h_slice), [the fixed-kernel source Riesz data](hyp:h_riesz), [the actual target, score and cross-law integrability](hyp:h_integrable), [the target slice-integral identity](hyp:h_representation), [the justified differentiation of the slice integral](hyp:h_dominated), [the fixed-version and class-compatibility owner](hyp:h_owner), [the raw signed-density direction](hyp:d), [the finite raw-direction certificate](hyp:hd), [the second raw direction](hyp:e), [the companion finite-direction certificate](hyp:he), [the regularity of the stated local path](hyp:hReg). -/
lemma generic_actual_target_mixed
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat p0 q0)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat p0 q0)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model p0 q0
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat p0 q0 normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat p0 q0
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat p0 q0 normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model p0 q0 normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model p0 q0 normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model p0 q0 normG normK r Φ)

    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)

    (d : RawDirection (Z₁ × Z₂) W)
    (hd : LocalDirection μ₁ μ₂ μW M model p0 q0 normG normK r Phat Qhat p0 q0 d)
    (e : RawDirection (Z₁ × Z₂) W)
    (he : LocalDirection μ₁ μ₂ μW M model p0 q0 normG normK r Phat Qhat p0 q0 e)
    (hReg : RegularRectangle μ₁ μ₂ μW M model p0 q0 r Phat Qhat p0 q0 d e) :
    targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d e =
      extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f ∂(Qhat : Measure _))
        (l2Second (μ₁.prod μ₂) (rawGamma valueγ) p0 q0 d e)+
      extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f*d.2 z ∂μ₁.prod μ₂)
        (l2First (μ₁.prod μ₂) (rawGamma valueγ) p0 q0 e)+
      extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f*e.2 z ∂μ₁.prod μ₂)
        (l2First (μ₁.prod μ₂) (rawGamma valueγ) p0 q0 d) := by
  classical
  obtain ⟨δ,hδ,hSeg⟩ := hd.2
  have hBase := Case1FeasibilityComponents.regular_base_of_segment μ₁ μ₂ μW M model Phat Qhat
    p0 p0 q0 q0 d r δ hδ.le hSeg
  have hC2 := (h_nuisanceC2 Phat Qhat p0 q0 hBase).1
  obtain ⟨⟨aG,bG,haG,hbG,hGamma⟩,hOuter⟩ := hC2.2.2.1 d hd e he hReg
  have hDensityCopy := h_density
  obtain ⟨b₀,b₁,hDens⟩ := hDensityCopy
  obtain ⟨C,hC,hBound⟩ := Papers.GeneralFunctional.TargetDifferentialComponents.anchor_marginal_reference_domination (μ₁.prod μ₂) μW Phat Qhat
    p0 q0 hDens.1 hDens.2.1 b₀ b₁ hDens.2.2.1
    (hDens.2.2.2.2.1.mono fun _ hz => hz.1) (hDens.2.2.2.2.1.mono fun _ hz => hz.2)
  obtain ⟨hDense,hγ₀,_hLin,_hMeas,_hNZ,_hNuEq,_hAeq,_hNu,L₀,_hLν,hExt₀⟩ := h_riesz (Phat,Qhat) h_anchor.1
  have hL₀ := Papers.GeneralFunctional.TargetDifferentialComponents.extends_domain_of_witnesses Phat domain _ L₀ hExt₀
  obtain ⟨Ld,hLd,hIntd⟩ := generic_local_direction_integral_extension μ₁ μ₂ μW M p q coupling Phat Qhat
    normG normK m₁ ρ νm νρ domain γClass αClass Γγ Γα valueγ valueα Φ r ct L₁ L₂ Lχ₂ Lχ₃ p0 q0
    h_anchor h_normG h_normK h_density h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder
    h_change h_targetC2 h_hessian h_convex h_slice h_riesz h_integrable h_representation h_dominated h_owner d hd
  obtain ⟨Le,hLe,hInte⟩ := generic_local_direction_integral_extension μ₁ μ₂ μW M p q coupling Phat Qhat
    normG normK m₁ ρ νm νρ domain γClass αClass Γγ Γα valueγ valueα Φ r ct L₁ L₂ Lχ₂ Lχ₃ p0 q0
    h_anchor h_normG h_normK h_density h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder
    h_change h_targetC2 h_hessian h_convex h_slice h_riesz h_integrable h_representation h_dominated h_owner e he
  let T : Lp ℝ 2 (μ₁.prod μ₂) →L[ℝ] PopulationL2 Phat := Lp.LpToLpOfMeasureLeSMul hC hBound
  let A := L₀.comp T
  let B := Ld.comp T
  let COp := Le.comp T
  let g := fun s t => presentationL2 (μ₁.prod μ₂) (rawGamma valueγ
    (Definitions.twoParameterDensity p0 d.1 e.1 s t)
    (Definitions.twoParameterDensity q0 d.2 e.2 s t))
  let u := fun s => nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ)
    (Definitions.affineDensity p0 d.1 s) (Definitions.affineDensity q0 d.2 s) e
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
        (Definitions.twoParameterDensity p0 d.1 e.1 s t)
        (Definitions.twoParameterDensity q0 d.2 e.2 s t) :=
    Case1GapComponents.rectangle_actual_admissible μ₁ μ₂ μW M model Phat Qhat p0 q0
      d e aR bR s t hRect (hs.le.trans (min_le_left _ _)) (ht.le.trans (min_le_left _ _))
  have hEq (s t : ℝ) (hs : |s| < a) (ht : |t| < b) :
      χ (PF s t) (QF s t)=A (g s t)+s*B (g s t)+t*COp (g s t) := by
    have hRaw := hAt s t hs ht
    have hγ : γ (PF s t) ∈ domain := (h_riesz (PF s t,QF s t) hRaw.1).2.1
    have hAE := (Case1FeasibilityComponents.actual_nuisance_versions μ₁ μ₂ μW M p q coupling
      γClass αClass Γγ Γα valueγ valueα h_owner (PF s t) (QF s t) _ _ hRaw).2.2.2.2.1
    have hM := (hGamma s t (hs.trans_le (min_le_right _ _)) (ht.trans_le (min_le_right _ _))).1
    have hA := Papers.GeneralFunctional.TargetDifferentialComponents.domain_operator_raw_presentation Phat domain _ hDense L₀ hL₀
      (μ₁.prod μ₂) C hC hBound _ (γ (PF s t)) hM hγ hAE
    have hB := Papers.GeneralFunctional.TargetDifferentialComponents.domain_operator_raw_presentation Phat domain _ hDense Ld hLd
      (μ₁.prod μ₂) C hC hBound _ (γ (PF s t)) hM hγ hAE
    have hE := Papers.GeneralFunctional.TargetDifferentialComponents.domain_operator_raw_presentation Phat domain _ hDense Le hLe
      (μ₁.prod μ₂) C hC hBound _ (γ (PF s t)) hM hγ hAE
    have hF := ((h_integrable (Phat,Qhat) h_anchor.1).1 _ hγ).1
    change (∫ z, m₁ z (γ (PF s t)) ∂(QF s t : Measure _))=A (g s t)+s*B (g s t)+t*COp (g s t)
    rw [Papers.GeneralFunctional.TargetDifferentialComponents.rectangle_measure_integral (μ₁.prod μ₂) Qhat (QF s t) q0 d.2 e.2 s t
      hDens.2.1 hRaw.2.2.1 _ hF (hIntd _ hγ) (hInte _ hγ)]
    rw [show A (g s t)=_ from hA,show B (g s t)=_ from hB,show COp (g s t)=_ from hE]
  have hInner (s : ℝ) (hs : |s| < a) : HasDerivAt (g s) (u s) 0 := by
    have h := (hGamma s 0 (hs.trans_le (min_le_right _ _)) (by simpa using hbG)).2
    convert h using 1
    rfl
  have hBaseG : HasDerivAt (fun s => g s 0)
      (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) p0 q0 d) 0 := by
    have hpZero (s : ℝ) : Definitions.twoParameterDensity p0 d.1 e.1 s 0=
        Definitions.affineDensity p0 d.1 s := by
      funext o
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    have hqZero (s : ℝ) : Definitions.twoParameterDensity q0 d.2 e.2 s 0=
        Definitions.affineDensity q0 d.2 s := by
      funext z
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    have hCurve : (fun s => g s 0)=(fun s => presentationL2 (μ₁.prod μ₂) (rawGamma valueγ
        (Definitions.affineDensity p0 d.1 s) (Definitions.affineDensity q0 d.2 s))) := by
      funext s
      dsimp only [g]
      rw [hpZero,hqZero]
    rw [hCurve]
    exact (hC2.2.1 d hd).2
  have hProxy := Papers.GeneralFunctional.TargetDifferentialComponents.affine_functional_mixed A B COp g u _ _ a ha hInner hOuter hBaseG
  have hActual : HasDerivAt (fun s => deriv (fun t => χ (PF s t) (QF s t)) 0)
      (A (nuisanceSecond (μ₁.prod μ₂) (rawGamma valueγ) p0 q0 d e)+
        B (u 0)+COp (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) p0 q0 d)) 0 := by
    apply hProxy.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with s hs
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds (show -b < (0 : ℝ) by linarith) hb] with t ht
    exact hEq s t (abs_lt.mpr hs) (abs_lt.mpr ht)
  have hA := Papers.GeneralFunctional.TargetDifferentialComponents.extended_integral_ref_class Phat domain _ hDense L₀ hL₀ (μ₁.prod μ₂) C hC hBound
    (nuisanceSecond (μ₁.prod μ₂) (rawGamma valueγ) p0 q0 d e)
  have hB := Papers.GeneralFunctional.TargetDifferentialComponents.extended_integral_ref_class Phat domain _ hDense Ld hLd (μ₁.prod μ₂) C hC hBound
    (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) p0 q0 e)
  have hE := Papers.GeneralFunctional.TargetDifferentialComponents.extended_integral_ref_class Phat domain _ hDense Le hLe (μ₁.prod μ₂) C hC hBound
    (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) p0 q0 d)
  have hu : u 0=nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) p0 q0 e := by
    have hpZero : Definitions.affineDensity p0 d.1 0=p0 := by
      funext o
      simp only [Definitions.affineDensity,zero_mul,add_zero]
    have hqZero : Definitions.affineDensity q0 d.2 0=q0 := by
      funext z
      simp only [Definitions.affineDensity,zero_mul,add_zero]
    dsimp only [u]
    rw [hpZero,hqZero]
  rw [hu] at hActual
  exact hActual.deriv.trans (congrArg₂ (fun x y : ℝ => x+y) (congrArg₂ (fun x y : ℝ => x+y) hA.symm hB.symm) hE.symm)


end Papers.GeneralFunctional.NaturalDifferentialProposal



open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.NaturalDifferentialProposal

/-- Use [the covariate reference measure](hyp:μ), [the law-indexed regression L2 class map](hyp:γClass), [the base training probability law](hyp:P), [the actual signed training-law direction](hyp:G). [This L2 value is the totalized derivative at zero of the actual law-indexed regression-class path along the signed training direction; derivative existence is proved separately where the formula is used](goal). -/
noncomputable def lawRegressionFirst {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (μ : Measure Z) (γClass : ProbabilityMeasure Ω → Lp ℝ 2 μ)
    (P : ProbabilityMeasure Ω) (G : SignedMeasure Ω) : Lp ℝ 2 μ :=
  deriv (fun t => γClass (signedPathLaw P G t)) 0

/-- Use [the covariate reference measure](hyp:μ), [the law-indexed regression L2 class map](hyp:γClass), [the base training probability law](hyp:P), [the two actual signed training-law directions](hyp:G,H). [This L2 value is the totalized outer derivative at zero of the inner derivative at zero of the actual two-parameter training-law regression-class map, in the supplied direction order](goal). -/
noncomputable def lawRegressionSecond {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (μ : Measure Z) (γClass : ProbabilityMeasure Ω → Lp ℝ 2 μ)
    (P : ProbabilityMeasure Ω) (G H : SignedMeasure Ω) : Lp ℝ 2 μ :=
  deriv (fun s => deriv (fun t => γClass (signedTwoParameterLaw P G H s t)) 0) 0

section Bridge
variable {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞) (r : ℝ)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (hVersion : ∀ A B f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model A B f g →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (γClass A) (rawGamma valueγ f g))

include hVersion in
/-- Use [the first direction’s required local or finite-direction condition](hyp:hd), [the first raw nuisance path regularity](hyp:hFirst). [The actual regression L2 law path is differentiable at zero, with derivative equal to the first nuisance coefficient of the compatible raw presentation](goal). -/
lemma law_regression_first_of_compatible_direction
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p0 q0 d)
    (hFirst : BumpedSlicePublicScopeReviewProposal.FirstPathRegularity μ₁ μ₂
      (fun x f _g => valueγ x f) p0 q0 d) :
    HasDerivAt (fun t => γClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t))
      (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) p0 q0 d) 0 := by
  have h := NormedBumpedSliceScopeReviewProposal.law_first_of_local_direction
    μ₁ μ₂ μW M model phat qhat normG normK r P Q p0 q0
    (fun x f _g => valueγ x f) (fun A _B => γClass A) hVersion d hd hFirst
  have hCurve : BumpedSlicePublicScopeReviewProposal.lawCurve μ₁ μ₂ μW P Q
      (fun A _B => γClass A) d =
      (fun t => γClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)) := rfl
  have hEta : rawEta (fun x f _g => valueγ x f) = rawGamma valueγ := rfl
  rw [hCurve,hEta] at h
  exact h

include hVersion in
/-- Use [the full second raw nuisance L2 path regularity](hyp:hSecond), [the first direction’s required local or finite-direction condition](hyp:hd), [the second direction’s required local or finite-direction condition](hyp:he), [the required regular raw or feasible actual-law rectangle](hyp:hPair). [On a positive neighborhood of the outer time, the actual regression L2 map has the inner derivative given by the shifted raw first coefficient, and that derivative has outer derivative at zero equal to the raw mixed nuisance coefficient](goal). -/
lemma law_regression_mixed_of_compatible_rectangle
    (hSecond : NormedBumpedSliceScopeReviewProposal.NormedFullSecond μ₁ μ₂ μW M model
      phat qhat normG normK r P Q p0 q0 (fun x f _g => valueγ x f))
    (d e : RawDirection (Z₁ × Z₂) W)
    (hd : LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p0 q0 d)
    (he : LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p0 q0 e)
    (hPair : RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p0 q0 d e) :
    ∃ a : ℝ, 0 < a ∧
      (∀ s : ℝ, |s| < a → HasDerivAt (fun t => γClass
        (signedTwoParameterLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)
          (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) s t))
        (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ)
          (Definitions.affineDensity p0 d.1 s) (Definitions.affineDensity q0 d.2 s) e) 0) ∧
      HasDerivAt (fun s => deriv (fun t => γClass
        (signedTwoParameterLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)
          (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) s t)) 0)
        (nuisanceSecond (μ₁.prod μ₂) (rawGamma valueγ) p0 q0 d e) 0 := by
  have h := NormedBumpedSliceScopeReviewProposal.law_mixed_of_normed_reading
    μ₁ μ₂ μW M model phat qhat normG normK r P Q p0 q0
    (fun x f _g => valueγ x f) (fun A _B => γClass A) hVersion hSecond d e hd he hPair
  have hSurface : BumpedSlicePublicScopeReviewProposal.lawSurface μ₁ μ₂ μW P Q
      (fun A _B => γClass A) d e =
      (fun s t => γClass (signedTwoParameterLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)
        (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) s t)) := rfl
  have hEta : rawEta (fun x f _g => valueγ x f) = rawGamma valueγ := rfl
  rw [hSurface,hEta] at h
  exact h

end Bridge
end Papers.GeneralFunctional.NaturalDifferentialProposal


open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.NaturalDifferentialProposal
open RawCommonVersionsProposal

section LawDomain
variable {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- Use [the slicing reference measure](hyp:μ₁), [the second-coordinate reference measure](hyp:μ₂), [the outcome reference measure](hyp:μW), [the candidate law-pair model](hyp:model), [the base training probability law](hyp:P), [the target anchor law](hyp:Q), [the paired raw density direction](hyp:d), [the common endpoint amplitude](hyp:a). [Every time in the supplied interval gives actual training and target probability laws in the model with the exact signed affine identities along the paired direction](goal). -/
def FeasibleLawPath (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (d : RawDirection (Z₁ × Z₂) W) (a : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ a → ∃ R : ProbabilityMeasure ((Z₁ × Z₂) × W),
    ∃ S : ProbabilityMeasure (Z₁ × Z₂),
      (R : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure+
        t • ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1 ∧
      (S : Measure _).toSignedMeasure = (Q : Measure _).toSignedMeasure+
        t • (μ₁.prod μ₂).withDensityᵥ d.2 ∧ (R,S) ∈ model

/-- Use [the slicing reference measure](hyp:μ₁), [the second-coordinate reference measure](hyp:μ₂), [the outcome reference measure](hyp:μW), [the candidate law-pair model](hyp:model), [the base training probability law](hyp:P), [the target anchor law](hyp:Q), [the training signed-direction size function](hyp:normG), [the target signed-direction size function](hyp:normK), [the paired raw density direction](hyp:d). [The direction densities are measurable and integrable with finite direction sizes, and some positive interval supports their actual probability-law path in the model](goal). -/
def FiniteLawDirection (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞) (d : RawDirection (Z₁ × Z₂) W) : Prop :=
  FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d ∧
    ∃ a : ℝ, 0 < a ∧ FeasibleLawPath μ₁ μ₂ μW model P Q d a

/-- Use [the slicing reference measure](hyp:μ₁), [the second-coordinate reference measure](hyp:μ₂), [the outcome reference measure](hyp:μW), [the candidate law-pair model](hyp:model), [the base training probability law](hyp:P), [the target anchor law](hyp:Q), [the two paired training and target density directions](hyp:d,e). [Some two positive radii give an actual two-direction law rectangle in the model, with both signed affine identities and no raw-slice membership requirement](goal). -/
def FeasibleLawPair (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (d e : RawDirection (Z₁ × Z₂) W) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ LawRectangle μ₁ μ₂ μW model P Q d e a b

/-- Use [positivity of the path radius](hyp:ha). [A positive-radius law path supplies a feasible diagonal two-direction law pair by restricting both coordinate times to a smaller interval](goal). -/
lemma law_path_diagonal_pair (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (d : RawDirection (Z₁ × Z₂) W) (a : ℝ) (ha : 0 < a)
    (h : FeasibleLawPath μ₁ μ₂ μW model P Q d a) : FeasibleLawPair μ₁ μ₂ μW model P Q d d := by
  refine ⟨a/2,a/2,half_pos ha,half_pos ha,?_⟩
  intro s t hs ht
  obtain ⟨R,S,hR,hS,hM⟩ := h (s+t) ((abs_add_le s t).trans (by linarith))
  exact ⟨R,S,by simpa only [add_smul,add_assoc] using hR,
    by simpa only [add_smul,add_assoc] using hS,hM⟩
end LawDomain

/-- Use [nonnegativity of the first essential-supremum bound](hyp:hng), [nonnegativity of the second essential-supremum bound](hyp:hnh), [measurability of the first density direction](hyp:hg), [measurability of the second density direction](hyp:hh), [the first density direction’s essential supremum bounded by ng](hyp:hgn), [the second density direction’s essential supremum bounded by nh](hyp:hhn). [The essential-supremum density distance of the two-parameter affine density from its base is at most |s| ng + |t| nh](goal). -/
lemma two_parameter_distance_bounded {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p g h : X → ℝ) (ng nh s t : ℝ)
    (hng : 0 ≤ ng) (hnh : 0 ≤ nh) (hg : Measurable g) (hh : Measurable h)
    (hgn : eLpNorm g ⊤ μ ≤ ENNReal.ofReal ng) (hhn : eLpNorm h ⊤ μ ≤ ENNReal.ofReal nh) :
    densityDistance μ (Definitions.twoParameterDensity p g h s t) p ≤
      ENNReal.ofReal (|s| * ng+|t| * nh) := by
  have hEq : (fun x => Definitions.twoParameterDensity p g h s t x-p x)=s • g+t • h := by
    funext x
    simp only [Definitions.twoParameterDensity,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  unfold densityDistance
  rw [hEq]
  apply (eLpNorm_add_le (hg.const_mul s).aestronglyMeasurable
    (hh.const_mul t).aestronglyMeasurable (by simp)).trans
  change eLpNorm (s • g) ⊤ μ+eLpNorm (t • h) ⊤ μ ≤ _
  rw [eLpNorm_const_smul,eLpNorm_const_smul,Real.enorm_eq_ofReal_abs,Real.enorm_eq_ofReal_abs]
  calc
    _ ≤ ENNReal.ofReal |s| * ENNReal.ofReal ng+ENNReal.ofReal |t| * ENNReal.ofReal nh := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul (abs_nonneg s),← ENNReal.ofReal_mul (abs_nonneg t),
      ← ENNReal.ofReal_add (mul_nonneg (abs_nonneg s) hng) (mul_nonneg (abs_nonneg t) hnh)]

section Geometry
variable {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞) (r : ℝ)

/-- Use [the training direction-size axioms](hyp:hG), [the target direction-size axioms](hyp:hK), [positivity of the density radius](hyp:hr), [the first direction’s required local or finite-direction condition](hyp:hd), [the second direction’s required local or finite-direction condition](hyp:he), [positivity of the path radius](hyp:ha), [the given admissible or regular two-direction rectangle](hyp:hRect). [The finite directions and a positive admissible raw rectangle give a regular rectangle relative to its own anchor densities and the positive density radius](goal). -/
lemma regular_rectangle_of_finite_presented
    (hG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG) (hK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (hr : 0 < r) (d e : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (he : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e)
    (a : ℝ) (ha : 0 < a) (hRect : PresentedRectangle μ₁ μ₂ μW M model P Q p0 q0 d e a a) :
    RegularRectangle μ₁ μ₂ μW M model p0 q0 r P Q p0 q0 d e := by
  let nd := rawDirectionNorm μ₁ μ₂ μW normG normK d
  let ne := rawDirectionNorm μ₁ μ₂ μW normG normK e
  let C := max 1 (nd+ne)
  have hnd : 0 ≤ nd := ENNReal.toReal_nonneg
  have hne : 0 ≤ ne := ENNReal.toReal_nonneg
  have hC : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _)
  let b := min a (r/(4*C))
  have hb : 0 < b := lt_min ha (div_pos hr (by positivity))
  have hba : b ≤ a := min_le_left _ _
  have hbr : b ≤ r/(4*C) := min_le_right _ _
  have hdB := TargetDifferentialComponents.finite_direction_density_le_norm μ₁ μ₂ μW normG normK hG hK d hd
  have heB := TargetDifferentialComponents.finite_direction_density_le_norm μ₁ μ₂ μW normG normK hG hK e he
  refine ⟨b,b,hb,hb,(fun s t hs ht => hRect s t (hs.trans hba) (ht.trans hba)),?_⟩
  intro s t hs ht
  have hBudget : |s| * nd+|t| * ne ≤ r := by
    have hndC : nd ≤ C := (le_add_of_nonneg_right hne).trans (le_max_right _ _)
    have hneC : ne ≤ C := (le_add_of_nonneg_left hnd).trans (le_max_right _ _)
    have hBound := (le_div_iff₀ (by positivity : 0 < 4*C)).mp hbr
    nlinarith [mul_le_mul_of_nonneg_left hndC (abs_nonneg s),
      mul_le_mul_of_nonneg_left hneC (abs_nonneg t),
      mul_le_mul_of_nonneg_right hs hC.le,mul_le_mul_of_nonneg_right ht hC.le,
      mul_nonneg hb.le hC.le]
  exact ⟨(two_parameter_distance_bounded ((μ₁.prod μ₂).prod μW) p0 d.1 e.1 nd ne s t hnd hne hd.1 he.1 hdB.1 heB.1).trans
    (ENNReal.ofReal_le_ofReal hBudget),
    (two_parameter_distance_bounded (μ₁.prod μ₂) q0 d.2 e.2 nd ne s t hnd hne hd.2.2.1 he.2.2.1 hdB.2 heB.2).trans
      (ENNReal.ofReal_le_ofReal hBudget)⟩

/-- Use [the first direction’s required local or finite-direction condition](hyp:hd), [the second direction’s required local or finite-direction condition](hyp:he), [the given admissible or regular two-direction rectangle](hyp:hRect). [Each of the two finite directions is a local direction at the regular rectangle’s anchor](goal). -/
lemma local_directions_of_regular_rectangle (d e : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (he : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e)
    (hRect : RegularRectangle μ₁ μ₂ μW M model p0 q0 r P Q p0 q0 d e) :
    LocalDirection μ₁ μ₂ μW M model p0 q0 normG normK r P Q p0 q0 d ∧
      LocalDirection μ₁ μ₂ μW M model p0 q0 normG normK r P Q p0 q0 e := by
  obtain ⟨a,b,ha,hb,hPresented,hDist⟩ := hRect
  constructor
  · refine ⟨hd,a,ha,?_⟩
    intro s hs
    obtain ⟨R,S,hR,hS,hAd⟩ := hPresented s 0 hs (by simpa using hb.le)
    have hP : Definitions.twoParameterDensity p0 d.1 e.1 s 0 = Definitions.affineDensity p0 d.1 s := by
      funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    have hQ : Definitions.twoParameterDensity q0 d.2 e.2 s 0 = Definitions.affineDensity q0 d.2 s := by
      funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    have hD := hDist s 0 hs (by simpa using hb.le)
    rw [hP,hQ] at hAd hD
    exact ⟨R,S,by simpa only [zero_smul,add_zero] using hR,
      by simpa only [zero_smul,add_zero] using hS,hAd,hD⟩
  · refine ⟨he,b,hb,?_⟩
    intro t ht
    obtain ⟨R,S,hR,hS,hAd⟩ := hPresented 0 t (by simpa using ha.le) ht
    have hP : Definitions.twoParameterDensity p0 d.1 e.1 0 t = Definitions.affineDensity p0 e.1 t := by
      funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    have hQ : Definitions.twoParameterDensity q0 d.2 e.2 0 t = Definitions.affineDensity q0 e.2 t := by
      funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    have hD := hDist 0 t (by simpa using ha.le) ht
    rw [hP,hQ] at hAd hD
    exact ⟨R,S,by simpa only [zero_smul,add_zero] using hR,
      by simpa only [zero_smul,add_zero] using hS,hAd,hD⟩

end Geometry

/-- Use [the slicing reference measure](hyp:μ₁), [the second-coordinate reference measure](hyp:μ₂), [the outcome reference measure](hyp:μW), [the raw training slice class](hyp:M), [the statistical training-density selector](hyp:ps), [the statistical target-density selector](hyp:qs), [the training-target law coupling](hyp:coupling), [the base training probability law](hyp:P), [the target anchor law](hyp:Q), [the training signed-direction size function](hyp:normG), [the target signed-direction size function](hyp:normK), [the density-neighborhood radius](hyp:r), [the two paired training and target density directions](hyp:d,e). [A compatible frame consists of one admissible pair of anchor density versions and two direction versions equal almost everywhere to the originals, with both directions local and the two-parameter rectangle regular at the same anchor](goal). -/
structure CompatibleLawPairFrame {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞) (r : ℝ) (d e : RawDirection (Z₁ × Z₂) W) where
  p0 : (Z₁ × Z₂) × W → ℝ
  q0 : Z₁ × Z₂ → ℝ
  d0 : RawDirection (Z₁ × Z₂) W
  e0 : RawDirection (Z₁ × Z₂) W
  p_ae : p0 =ᵐ[((μ₁.prod μ₂).prod μW)] ps P
  q_ae : q0 =ᵐ[μ₁.prod μ₂] qs Q
  d_ae : d0.1 =ᵐ[((μ₁.prod μ₂).prod μW)] d.1 ∧ d0.2 =ᵐ[μ₁.prod μ₂] d.2
  e_ae : e0.1 =ᵐ[((μ₁.prod μ₂).prod μW)] e.1 ∧ e0.2 =ᵐ[μ₁.prod μ₂] e.2
  anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M ps qs coupling) P Q p0 q0
  local_d : LocalDirection μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M ps qs coupling) p0 q0 normG normK r P Q p0 q0 d0
  local_e : LocalDirection μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M ps qs coupling) p0 q0 normG normK r P Q p0 q0 e0
  rectangle : RegularRectangle μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M ps qs coupling) p0 q0 r P Q p0 q0 d0 e0

/-- Use [convexity of the raw slice class](hyp:hM), [membership of the actual anchor law pair in the feasible model](hyp:hMember), [the training signed-direction size function](hyp:normG), [the target signed-direction size function](hyp:normK), [the training direction-size axioms](hyp:hG), [the target direction-size axioms](hyp:hK), [positivity of the density radius](hyp:hr), [the first direction’s required local or finite-direction condition](hyp:hd), [the second direction’s required local or finite-direction condition](hyp:he), [the required regular raw or feasible actual-law rectangle](hyp:hPair). [Every finite actual-law-feasible direction pair at an actual model anchor has an inhabited compatible raw frame, constructed internally from the finite law paths and convex slice class](goal). -/
lemma compatible_frame_of_natural_pair {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite μ₁] [SigmaFinite μ₂]
    (M : Set (Z₂ × W → ℝ)) (hM : Convex ℝ M)
    (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (hMember : (P,Q) ∈ feasibleModel μ₁ μ₂ μW M ps qs coupling)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG) (hK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (r : ℝ) (hr : 0 < r) (d e : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (he : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e)
    (hPair : FeasibleLawPair μ₁ μ₂ μW (feasibleModel μ₁ μ₂ μW M ps qs coupling) P Q d e) :
    Nonempty (CompatibleLawPairFrame μ₁ μ₂ μW M ps qs coupling P Q normG normK r d e) := by
  classical
  obtain ⟨a,b,ha,hb,hLaw⟩ := hPair
  let c := min a b
  have hc : 0 < c := lt_min ha hb
  let ds : Fin 2 → RawDirection (Z₁ × Z₂) W := ![d,e]
  have hRaw : ∀ i, Measurable (ds i).1 ∧ Integrable (ds i).1 ((μ₁.prod μ₂).prod μW) ∧
      Measurable (ds i).2 ∧ Integrable (ds i).2 (μ₁.prod μ₂) := by
    intro i
    fin_cases i
    · exact ⟨hd.1,hd.2.1,hd.2.2.1,hd.2.2.2.1⟩
    · exact ⟨he.1,he.2.1,he.2.2.1,he.2.2.2.1⟩
  have hPaths : ∀ i (t : ℝ), |t| ≤ c →
      ∃ R : ProbabilityMeasure ((Z₁ × Z₂) × W), ∃ S : ProbabilityMeasure (Z₁ × Z₂),
        (R : Measure _).toSignedMeasure=(P : Measure _).toSignedMeasure+t • ((μ₁.prod μ₂).prod μW).withDensityᵥ (ds i).1 ∧
        (S : Measure _).toSignedMeasure=(Q : Measure _).toSignedMeasure+t • (μ₁.prod μ₂).withDensityᵥ (ds i).2 ∧
        (R,S) ∈ feasibleModel μ₁ μ₂ μW M ps qs coupling := by
    intro i t ht
    fin_cases i
    · simpa [ds,zero_smul,add_zero] using hLaw t 0 (ht.trans (min_le_left _ _)) (by simpa using hb.le)
    · simpa [ds,zero_smul,add_zero] using hLaw 0 t (by simpa using ha.le) (ht.trans (min_le_right _ _))
  let C := commonFiniteLawPresentation_of_law_paths μ₁ μ₂ μW M hM ps qs coupling P Q hMember 2 (by decide) c hc ds hRaw hPaths
  have hLawSmall : ∀ s t : ℝ, |s| ≤ c/(2 : ℝ) → |t| ≤ c/(2 : ℝ) →
      ∃ R : ProbabilityMeasure ((Z₁ × Z₂) × W), ∃ S : ProbabilityMeasure (Z₁ × Z₂),
        (R : Measure _).toSignedMeasure=(P : Measure _).toSignedMeasure+
          s • ((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw (fun _ => 1) (ds 0)).1+
          t • ((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw (fun _ => 1) (ds 1)).1 ∧
        (S : Measure _).toSignedMeasure=(Q : Measure _).toSignedMeasure+
          s • (μ₁.prod μ₂).withDensityᵥ (modulateRaw (fun _ => 1) (ds 0)).2+
          t • (μ₁.prod μ₂).withDensityᵥ (modulateRaw (fun _ => 1) (ds 1)).2 ∧
        (R,S) ∈ feasibleModel μ₁ μ₂ μW M ps qs coupling := by
    intro s t hs ht
    simpa [ds,modulateRaw,one_mul] using hLaw s t
      (hs.trans ((half_le_self hc.le).trans (min_le_left a b)))
      (ht.trans ((half_le_self hc.le).trans (min_le_right a b)))
  have hRawRect := commonFinite_pair_presented_rectangle μ₁ μ₂ μW M ps qs coupling P Q 2 ds c C
    0 1 (by decide) (fun _ => (1 : ℝ)) measurable_const (fun _ => by norm_num) hLawSmall
  have hPresented : PresentedRectangle μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M ps qs coupling)
      P Q C.p0 C.q0 (C.e 0) (C.e 1) (c/2) (c/2) := by
    have hCast : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    simpa only [Case1GapComponents.modulateRaw_one,hCast] using hRawRect
  have hD := ParametricPathComponents.finite_direction_congr_ae ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    normG normK d (C.e 0) hd (C.e_measurable 0).1 (C.e_measurable 0).2
    (by simpa [ds] using (C.e_ae 0).1) (by simpa [ds] using (C.e_ae 0).2)
  have hE := ParametricPathComponents.finite_direction_congr_ae ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    normG normK e (C.e 1) he (C.e_measurable 1).1 (C.e_measurable 1).2
    (by simpa [ds] using (C.e_ae 1).1) (by simpa [ds] using (C.e_ae 1).2)
  have hRegular := regular_rectangle_of_finite_presented μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M ps qs coupling)
    P Q C.p0 C.q0 normG normK r hG hK hr (C.e 0) (C.e 1) hD.1 hE.1 (c/2) (half_pos hc) hPresented
  have hLocal := local_directions_of_regular_rectangle μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M ps qs coupling)
    P Q C.p0 C.q0 normG normK r (C.e 0) (C.e 1) hD.1 hE.1 hRegular
  have hdAE : (C.e 0).1 =ᵐ[((μ₁.prod μ₂).prod μW)] d.1 ∧
      (C.e 0).2 =ᵐ[μ₁.prod μ₂] d.2 := by simpa [ds] using C.e_ae 0
  have heAE : (C.e 1).1 =ᵐ[((μ₁.prod μ₂).prod μW)] e.1 ∧
      (C.e 1).2 =ᵐ[μ₁.prod μ₂] e.2 := by simpa [ds] using C.e_ae 1
  exact ⟨⟨C.p0,C.q0,C.e 0,C.e 1,C.p0_ae,C.q0_ae,hdAE,heAE,
    C.anchor_admissible,hLocal.1,hLocal.2,hRegular⟩⟩


end Papers.GeneralFunctional.NaturalDifferentialProposal


open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.NaturalDifferentialProposal

section Fields
variable {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (γ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ) (domain : Set (Z₁ × Z₂ → ℝ))

/-- Use [the paired raw density direction](hyp:d). [The first target derivative is the continuous extension of the target-moment integral evaluated at the actual regression L2 law derivative, plus the original regression’s target moment weighted by the target-direction density](goal). -/
def NaturalFirstFormula (d : RawDirection (Z₁ × Z₂) W) : Prop :=
  targetFirstRaw μ₁ μ₂ μW P Q χ d =
    extendedDomainIntegral P domain (fun f => ∫ z, m₁ z f ∂(Q : Measure _))
      (lawRegressionFirst (μ₁.prod μ₂) γClass P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1))+
    ∫ z, m₁ z (γ P)*d.2 z ∂μ₁.prod μ₂

/-- Use [the two paired training and target density directions](hyp:d,e). [The mixed target derivative is the extended target integral of the actual mixed regression L2 law derivative, plus two extended cross integrals pairing each first regression law derivative with the other direction’s target density](goal). -/
def NaturalMixedFormula (d e : RawDirection (Z₁ × Z₂) W) : Prop :=
  targetSecondRaw μ₁ μ₂ μW P Q χ d e =
    extendedDomainIntegral P domain (fun f => ∫ z, m₁ z f ∂(Q : Measure _))
      (lawRegressionSecond (μ₁.prod μ₂) γClass P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)
        (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1))+
    extendedDomainIntegral P domain (fun f => ∫ z, m₁ z f*d.2 z ∂μ₁.prod μ₂)
      (lawRegressionFirst (μ₁.prod μ₂) γClass P (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1))+
    extendedDomainIntegral P domain (fun f => ∫ z, m₁ z f*e.2 z ∂μ₁.prod μ₂)
      (lawRegressionFirst (μ₁.prod μ₂) γClass P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1))

/-- Use [the paired raw density direction](hyp:d). [The diagonal target second derivative is the extended target integral of the actual diagonal regression L2 law derivative, plus twice the cross integral of the first regression law derivative weighted by its own target-direction density](goal). -/
def NaturalDiagonalFormula (d : RawDirection (Z₁ × Z₂) W) : Prop :=
  targetSecondRaw μ₁ μ₂ μW P Q χ d d =
    extendedDomainIntegral P domain (fun f => ∫ z, m₁ z f ∂(Q : Measure _))
      (lawRegressionSecond (μ₁.prod μ₂) γClass P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)
        (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1))+
    2*extendedDomainIntegral P domain (fun f => ∫ z, m₁ z f*d.2 z ∂μ₁.prod μ₂)
      (lawRegressionFirst (μ₁.prod μ₂) γClass P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1))

/-- [The mixed target formula with both arguments equal entails the diagonal formula, combining its two equal cross terms into a factor of two](goal). -/
lemma diagonal_formula_of_mixed (d : RawDirection (Z₁ × Z₂) W)
    (h : NaturalMixedFormula μ₁ μ₂ μW P Q χ γClass m₁ domain d d) :
    NaturalDiagonalFormula μ₁ μ₂ μW P Q χ γClass m₁ domain d := by
  dsimp only [NaturalMixedFormula] at h
  dsimp only [NaturalDiagonalFormula]
  rw [h]
  ring

end Fields
end Papers.GeneralFunctional.NaturalDifferentialProposal


open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.NaturalDifferentialProposal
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
/-- Use [the represented anchor laws and their admissible raw slices](hyp:h_anchor), [the training direction-size axioms](hyp:h_normG), [the target direction-size axioms](hyp:h_normK), [the represented anchor densities and their common positive lower and upper bounds](hyp:h_density), [the positive density/path radii and regularity constants](hyp:h_neighborhood), [the first and mixed second nuisance differentiability with linear derivative maps](hyp:h_nuisanceC2), [the uniform first and second nuisance derivative bounds](hyp:h_nuisanceBounds), [the quadratic nuisance Taylor remainder bounds](hyp:h_remainder), [the nuisance first-derivative variation bound](hyp:h_change), [the target first and mixed second path differentiability](hyp:h_targetC2), [the bilinear target Hessian and its variation bound](hyp:h_hessian), [convexity and integrability of the raw slice class](hyp:h_convex), [the global-to-fibre nuisance-class dependence](hyp:h_slice), [the dense-domain source lower Riesz and moment identities](hyp:h_riesz), [absolute integrability of the source moments, Riesz products and cross-law score differences](hyp:h_integrable), [the target identity as an integrable slice integral](hyp:h_representation), [the local integrable envelopes justifying first and mixed differentiation of that slice integral](hyp:h_dominated), [the fixed global/fibre L2-version agreement and measurable statistical-selector compatibility](hyp:h_owner). [The compatible frame gives both first target formulas and the mixed formula using actual regression L2 law derivatives; statistical regression-class invariance along the first direction implies its diagonal target curvature is zero](goal). -/
lemma differential_on_compatible_frame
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)

    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (d e : RawDirection (Z₁ × Z₂) W)
    (F : CompatibleLawPairFrame μ₁ μ₂ μW M p q coupling Phat Qhat normG normK r d e) :
    NaturalFirstFormula μ₁ μ₂ μW Phat Qhat χ γ γClass m₁ domain d ∧
    NaturalFirstFormula μ₁ μ₂ μW Phat Qhat χ γ γClass m₁ domain e ∧
    NaturalMixedFormula μ₁ μ₂ μW Phat Qhat χ γClass m₁ domain d e ∧
    ((∀ t : ℝ, |t| ≤ ct → γClass (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)=γClass Phat) →
      targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d=0)
 := by
  classical
  have hDensity : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
      Phat Qhat F.p0 F.q0 := by
    obtain ⟨b₀,b₁,hD⟩ := h_density
    exact ⟨b₀,b₁,RawCommonVersionsProposal.anchorDensityBounds_of_ae _ _ Phat Qhat
      (p Phat) F.p0 (q Qhat) F.q0 b₀ b₁ hD F.anchor.2.1 F.anchor.2.2.1 F.p_ae F.q_ae⟩
  have hC2 := h_nuisanceC2
  rw [← RawCommonVersionsProposal.nuisanceTwiceDifferentiable_anchor_congr μ₁ μ₂ μW M model (p Phat) F.p0 (q Qhat) F.q0 r F.p_ae F.q_ae normG normK valueγ valueα] at hC2
  have hBounds := h_nuisanceBounds
  rw [← RawCommonVersionsProposal.nuisanceDerivativesBounded_anchor_congr μ₁ μ₂ μW M model (p Phat) F.p0 (q Qhat) F.q0 r F.p_ae F.q_ae normG normK Phat valueγ valueα L₁ L₂] at hBounds
  have hRemainder := h_remainder
  rw [← RawCommonVersionsProposal.nuisanceTaylorRemainders_anchor_congr μ₁ μ₂ μW M model (p Phat) F.p0 (q Qhat) F.q0 r F.p_ae F.q_ae normG normK Phat valueγ valueα ct L₂] at hRemainder
  have hChange := h_change
  rw [← RawCommonVersionsProposal.firstDerivativeChanges_anchor_congr μ₁ μ₂ μW M model (p Phat) F.p0 (q Qhat) F.q0 r F.p_ae F.q_ae normG normK Phat valueγ valueα ct L₁] at hChange
  have hTarget := h_targetC2
  rw [← RawCommonVersionsProposal.targetTwiceDifferentiable_anchor_congr μ₁ μ₂ μW M model (p Phat) F.p0 (q Qhat) F.q0 r F.p_ae F.q_ae normG normK χ] at hTarget
  have hHessian := h_hessian
  rw [← RawCommonVersionsProposal.targetHessianBounds_anchor_congr μ₁ μ₂ μW M model (p Phat) F.p0 (q Qhat) F.q0 r F.p_ae F.q_ae normG normK χ ct Lχ₂ Lχ₃] at hHessian
  have hDominated := h_dominated
  rw [← RawCommonVersionsProposal.sliceDifferentiationUnderIntegral_anchor_congr μ₁ μ₂ μW M model (p Phat) F.p0 (q Qhat) F.q0 r F.p_ae F.q_ae normG normK Φ] at hDominated

  have hBase : RegularBase μ₁ μ₂ μW M model F.p0 F.q0 r Phat Qhat F.p0 F.q0 :=
    ⟨F.anchor,
      (ParametricPathComponents.density_distance_zero_of_ae _ F.p0 F.p0 Filter.EventuallyEq.rfl).trans_le (bot_le),
      (ParametricPathComponents.density_distance_zero_of_ae _ F.q0 F.q0 Filter.EventuallyEq.rfl).trans_le (bot_le)⟩
  have hGamma := (hC2 Phat Qhat F.p0 F.q0 hBase).1
  have hVersion : ∀ A B f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model A B f g →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (γClass A) (rawGamma valueγ f g) := by
    intro A B f g hAd
    exact (h_owner A B f g hAd).1
  have hLawD := law_regression_first_of_compatible_direction μ₁ μ₂ μW M model F.p0 F.q0
    normG normK r Phat Qhat F.p0 F.q0 valueγ γClass hVersion F.d0 F.local_d
    (hGamma.2.1 F.d0 F.local_d)
  have hLawE := law_regression_first_of_compatible_direction μ₁ μ₂ μW M model F.p0 F.q0
    normG normK r Phat Qhat F.p0 F.q0 valueγ γClass hVersion F.e0 F.local_e
    (hGamma.2.1 F.e0 F.local_e)
  have hFull : NormedBumpedSliceScopeReviewProposal.NormedFullSecond μ₁ μ₂ μW M model
      F.p0 F.q0 normG normK r Phat Qhat F.p0 F.q0 (fun x f _g => valueγ x f) := hGamma
  obtain ⟨_a,_ha,_hInner,hLawDE⟩ := law_regression_mixed_of_compatible_rectangle
    μ₁ μ₂ μW M model F.p0 F.q0 normG normK r Phat Qhat F.p0 F.q0 valueγ γClass
    hVersion hFull F.d0 F.e0 F.local_d F.local_e F.rectangle
  have hDG : ((μ₁.prod μ₂).prod μW).withDensityᵥ F.d0.1 =
      ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1 := WithDensityᵥEq.congr_ae F.d_ae.1
  have hDK : (μ₁.prod μ₂).withDensityᵥ F.d0.2 =
      (μ₁.prod μ₂).withDensityᵥ d.2 := WithDensityᵥEq.congr_ae F.d_ae.2
  have hEG : ((μ₁.prod μ₂).prod μW).withDensityᵥ F.e0.1 =
      ((μ₁.prod μ₂).prod μW).withDensityᵥ e.1 := WithDensityᵥEq.congr_ae F.e_ae.1
  have hEK : (μ₁.prod μ₂).withDensityᵥ F.e0.2 =
      (μ₁.prod μ₂).withDensityᵥ e.2 := WithDensityᵥEq.congr_ae F.e_ae.2
  have hNd : nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) F.p0 F.q0 F.d0 =
      lawRegressionFirst (μ₁.prod μ₂) γClass Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) := by
    unfold lawRegressionFirst
    simpa only [hDG] using hLawD.deriv.symm
  have hNe : nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) F.p0 F.q0 F.e0 =
      lawRegressionFirst (μ₁.prod μ₂) γClass Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) := by
    unfold lawRegressionFirst
    simpa only [hEG] using hLawE.deriv.symm
  have hNde : nuisanceSecond (μ₁.prod μ₂) (rawGamma valueγ) F.p0 F.q0 F.d0 F.e0 =
      lawRegressionSecond (μ₁.prod μ₂) γClass Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)
        (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) := by
    unfold lawRegressionSecond
    simpa only [hDG,hEG] using hLawDE.deriv.symm
  have hIDAt (f : Z₁ × Z₂ → ℝ) : (∫ z, m₁ z f*F.d0.2 z ∂μ₁.prod μ₂)=
      ∫ z, m₁ z f*d.2 z ∂μ₁.prod μ₂ := by
    apply integral_congr_ae
    filter_upwards [F.d_ae.2] with z hz
    rw [hz]
  have hIEAt (f : Z₁ × Z₂ → ℝ) : (∫ z, m₁ z f*F.e0.2 z ∂μ₁.prod μ₂)=
      ∫ z, m₁ z f*e.2 z ∂μ₁.prod μ₂ := by
    apply integral_congr_ae
    filter_upwards [F.e_ae.2] with z hz
    rw [hz]
  have hID : (fun f : Z₁ × Z₂ → ℝ => ∫ z, m₁ z f*F.d0.2 z ∂μ₁.prod μ₂)=
      (fun f => ∫ z, m₁ z f*d.2 z ∂μ₁.prod μ₂) := funext hIDAt
  have hIE : (fun f : Z₁ × Z₂ → ℝ => ∫ z, m₁ z f*F.e0.2 z ∂μ₁.prod μ₂)=
      (fun f => ∫ z, m₁ z f*e.2 z ∂μ₁.prod μ₂) := funext hIEAt
  have hTD : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ F.d0 = targetFirstRaw μ₁ μ₂ μW Phat Qhat χ d := by
    unfold targetFirstRaw
    rw [hDG,hDK]
  have hTE : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ F.e0 = targetFirstRaw μ₁ μ₂ μW Phat Qhat χ e := by
    unfold targetFirstRaw
    rw [hEG,hEK]
  have hTDE : targetSecondRaw μ₁ μ₂ μW Phat Qhat χ F.d0 F.e0 = targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d e := by
    unfold targetSecondRaw
    rw [hDG,hDK,hEG,hEK]
  have hFD := generic_actual_target_first
    (Z₁ := Z₁)
    (Z₂ := Z₂)
    (W := W)
    (μ₁ := μ₁)
    (μ₂ := μ₂)
    (μW := μW)
    (M := M)
    (p := p)
    (q := q)
    (coupling := coupling)
    (Phat := Phat)
    (Qhat := Qhat)
    (normG := normG)
    (normK := normK)
    (m₁ := m₁)
    (ρ := ρ)
    (νm := νm)
    (νρ := νρ)
    (domain := domain)
    (γClass := γClass)
    (αClass := αClass)
    (Γγ := Γγ)
    (Γα := Γα)
    (valueγ := valueγ)
    (valueα := valueα)
    (Φ := Φ)
    (r := r)
    (ct := ct)
    (L₁ := L₁)
    (L₂ := L₂)
    (Lχ₂ := Lχ₂)
    (Lχ₃ := Lχ₃)
    (p0 := F.p0)
    (q0 := F.q0)
    (h_anchor := F.anchor)
    (h_normG := h_normG)
    (h_normK := h_normK)
    (h_density := hDensity)
    (h_neighborhood := h_neighborhood)
    (h_nuisanceC2 := hC2)
    (h_nuisanceBounds := hBounds)
    (h_remainder := hRemainder)
    (h_change := hChange)
    (h_targetC2 := hTarget)
    (h_hessian := hHessian)
    (h_convex := h_convex)
    (h_slice := h_slice)
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
    (h_representation := h_representation)
    (h_dominated := hDominated)
    (h_owner := h_owner)
    (d := F.d0)
    (hd := F.local_d)

  have hFE := generic_actual_target_first
    (Z₁ := Z₁)
    (Z₂ := Z₂)
    (W := W)
    (μ₁ := μ₁)
    (μ₂ := μ₂)
    (μW := μW)
    (M := M)
    (p := p)
    (q := q)
    (coupling := coupling)
    (Phat := Phat)
    (Qhat := Qhat)
    (normG := normG)
    (normK := normK)
    (m₁ := m₁)
    (ρ := ρ)
    (νm := νm)
    (νρ := νρ)
    (domain := domain)
    (γClass := γClass)
    (αClass := αClass)
    (Γγ := Γγ)
    (Γα := Γα)
    (valueγ := valueγ)
    (valueα := valueα)
    (Φ := Φ)
    (r := r)
    (ct := ct)
    (L₁ := L₁)
    (L₂ := L₂)
    (Lχ₂ := Lχ₂)
    (Lχ₃ := Lχ₃)
    (p0 := F.p0)
    (q0 := F.q0)
    (h_anchor := F.anchor)
    (h_normG := h_normG)
    (h_normK := h_normK)
    (h_density := hDensity)
    (h_neighborhood := h_neighborhood)
    (h_nuisanceC2 := hC2)
    (h_nuisanceBounds := hBounds)
    (h_remainder := hRemainder)
    (h_change := hChange)
    (h_targetC2 := hTarget)
    (h_hessian := hHessian)
    (h_convex := h_convex)
    (h_slice := h_slice)
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
    (h_representation := h_representation)
    (h_dominated := hDominated)
    (h_owner := h_owner)
    (d := F.e0)
    (hd := F.local_e)

  have hFDE := generic_actual_target_mixed
    (Z₁ := Z₁)
    (Z₂ := Z₂)
    (W := W)
    (μ₁ := μ₁)
    (μ₂ := μ₂)
    (μW := μW)
    (M := M)
    (p := p)
    (q := q)
    (coupling := coupling)
    (Phat := Phat)
    (Qhat := Qhat)
    (normG := normG)
    (normK := normK)
    (m₁ := m₁)
    (ρ := ρ)
    (νm := νm)
    (νρ := νρ)
    (domain := domain)
    (γClass := γClass)
    (αClass := αClass)
    (Γγ := Γγ)
    (Γα := Γα)
    (valueγ := valueγ)
    (valueα := valueα)
    (Φ := Φ)
    (r := r)
    (ct := ct)
    (L₁ := L₁)
    (L₂ := L₂)
    (Lχ₂ := Lχ₂)
    (Lχ₃ := Lχ₃)
    (p0 := F.p0)
    (q0 := F.q0)
    (h_anchor := F.anchor)
    (h_normG := h_normG)
    (h_normK := h_normK)
    (h_density := hDensity)
    (h_neighborhood := h_neighborhood)
    (h_nuisanceC2 := hC2)
    (h_nuisanceBounds := hBounds)
    (h_remainder := hRemainder)
    (h_change := hChange)
    (h_targetC2 := hTarget)
    (h_hessian := hHessian)
    (h_convex := h_convex)
    (h_slice := h_slice)
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
    (h_representation := h_representation)
    (h_dominated := hDominated)
    (h_owner := h_owner)
    (d := F.d0)
    (hd := F.local_d)
    (e := F.e0)
    (he := F.local_e)
    (hReg := F.rectangle)

  simp only [l2First,hNd] at hFD
  rw [hTD,hIDAt] at hFD
  simp only [l2First,hNe] at hFE
  rw [hTE,hIEAt] at hFE
  simp only [l2First,l2Second,hNd,hNe,hNde] at hFDE
  rw [hTDE,hID,hIE] at hFDE
  refine ⟨hFD,hFE,hFDE,?_⟩
  intro hInv
  have hInv0 (t : ℝ) (ht : |t| ≤ ct) :
      γClass (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ F.d0.1) t)=γClass Phat := by
    rw [hDG]
    exact hInv t ht
  have hZero := generic_invariant_target_diagonal_zero
    (Z₁ := Z₁)
    (Z₂ := Z₂)
    (W := W)
    (μ₁ := μ₁)
    (μ₂ := μ₂)
    (μW := μW)
    (M := M)
    (p := p)
    (q := q)
    (coupling := coupling)
    (Phat := Phat)
    (Qhat := Qhat)
    (normG := normG)
    (normK := normK)
    (m₁ := m₁)
    (ρ := ρ)
    (νm := νm)
    (νρ := νρ)
    (domain := domain)
    (γClass := γClass)
    (αClass := αClass)
    (Γγ := Γγ)
    (Γα := Γα)
    (valueγ := valueγ)
    (valueα := valueα)
    (Φ := Φ)
    (r := r)
    (ct := ct)
    (L₁ := L₁)
    (L₂ := L₂)
    (Lχ₂ := Lχ₂)
    (Lχ₃ := Lχ₃)
    (p0 := F.p0)
    (q0 := F.q0)
    (h_anchor := F.anchor)
    (h_normG := h_normG)
    (h_normK := h_normK)
    (h_density := hDensity)
    (h_neighborhood := h_neighborhood)
    (h_nuisanceC2 := hC2)
    (h_nuisanceBounds := hBounds)
    (h_remainder := hRemainder)
    (h_change := hChange)
    (h_targetC2 := hTarget)
    (h_hessian := hHessian)
    (h_convex := h_convex)
    (h_slice := h_slice)
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
    (h_representation := h_representation)
    (h_dominated := hDominated)
    (h_owner := h_owner)
    (d := F.d0)
    (hd := F.local_d)
    (hInv := hInv0)

  unfold targetSecondRaw at hZero ⊢
  simpa only [hDG,hDK] using hZero

end Papers.GeneralFunctional.NaturalDifferentialProposal


open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.NaturalDifferentialProposal
open Case1GapComponents TargetDifferentialComponents
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityTheory.Kernel (Z₁ × Z₂) W)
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
-- keep: Saved declaration SourceCompute2ndOrderDifferentialNaturalLaw retained for earlier verified endpoint/API comparison under the explicit old-proof preservation instruction; no current production caller is claimed.
/-- Use [the represented anchor laws and their admissible raw slices](hyp:h_anchor), [the training direction-size axioms](hyp:h_normG), [the target direction-size axioms](hyp:h_normK), [the represented anchor densities and their common positive lower and upper bounds](hyp:h_density), [the positive density/path radii and regularity constants](hyp:h_neighborhood), [the first and mixed second nuisance differentiability with linear derivative maps](hyp:h_nuisanceC2), [the uniform first and second nuisance derivative bounds](hyp:h_nuisanceBounds), [the quadratic nuisance Taylor remainder bounds](hyp:h_remainder), [the nuisance first-derivative variation bound](hyp:h_change), [the target first and mixed second path differentiability](hyp:h_targetC2), [the bilinear target Hessian and its variation bound](hyp:h_hessian), [convexity and integrability of the raw slice class](hyp:h_convex), [the global-to-fibre nuisance-class dependence](hyp:h_slice), [the proper fixed-kernel dense-domain Riesz and moment identities](hyp:h_riesz), [absolute integrability of the source moments, Riesz products and cross-law score differences](hyp:h_integrable), [the target identity as an integrable slice integral](hyp:h_representation), [the local integrable envelopes justifying first and mixed differentiation of that slice integral](hyp:h_dominated), [the fixed global/fibre L2-version agreement and measurable statistical-selector compatibility](hyp:h_owner). [Every finite actual-law-feasible direction satisfies the first and diagonal target formulas under the target-support condition, and every feasible finite law pair satisfies the mixed formula under its support condition; regression-class invariance on the supplied cap implies zero diagonal target curvature. The support condition means positivity of the anchor training marginal density under the target law and vanishing target-direction densities where that marginal is nonpositive](goal). -/
theorem SourceCompute2ndOrderDifferentialNaturalLaw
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
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)

    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    :
    let S := {d | FiniteLawDirection μ₁ μ₂ μW model Phat Qhat normG normK d}
    (∀ d ∈ S,
      Assumptions.TargetDerivativeSupport μ₁ μ₂ Qhat (marginalDensity μW (p Phat)) {d} →
      NaturalFirstFormula μ₁ μ₂ μW Phat Qhat χ γ γClass m₁ domain d) ∧
    (∀ d ∈ S, ∀ e ∈ S,
      FeasibleLawPair μ₁ μ₂ μW model Phat Qhat d e →
      Assumptions.TargetDerivativeSupport μ₁ μ₂ Qhat (marginalDensity μW (p Phat)) {d,e} →
      NaturalMixedFormula μ₁ μ₂ μW Phat Qhat χ γClass m₁ domain d e) ∧
    (∀ d ∈ S,
      Assumptions.TargetDerivativeSupport μ₁ μ₂ Qhat (marginalDensity μW (p Phat)) {d} →
      NaturalDiagonalFormula μ₁ μ₂ μW Phat Qhat χ γClass m₁ domain d) ∧
    (∀ d ∈ S,
      (∀ t : ℝ, |t| ≤ ct → γClass
        (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)=γClass Phat) →
      targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d=0) := by
  have hLowerRiesz := FixedKernelLowerConsumerProposal.fixed_source_riesz_to_lower
    μW model p κ γ α νm νρ m₁ ρ domain h_riesz
  have hPairFormulas (d e : RawDirection (Z₁ × Z₂) W)
      (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
      (he : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e)
      (hPair : FeasibleLawPair μ₁ μ₂ μW model Phat Qhat d e) :
      NaturalFirstFormula μ₁ μ₂ μW Phat Qhat χ γ γClass m₁ domain d ∧
      NaturalFirstFormula μ₁ μ₂ μW Phat Qhat χ γ γClass m₁ domain e ∧
      NaturalMixedFormula μ₁ μ₂ μW Phat Qhat χ γClass m₁ domain d e ∧
      ((∀ t : ℝ, |t| ≤ ct → γClass
        (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)=γClass Phat) →
        targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d=0) := by
    obtain ⟨F⟩ := compatible_frame_of_natural_pair μ₁ μ₂ μW M h_convex.1
      p q coupling Phat Qhat h_anchor.1 normG normK h_normG h_normK r h_neighborhood.1 d e hd he hPair
    exact differential_on_compatible_frame
      (Z₁ := Z₁)
      (Z₂ := Z₂)
      (W := W)
      (μ₁ := μ₁)
      (μ₂ := μ₂)
      (μW := μW)
      (M := M)
      (p := p)
      (q := q)
      (coupling := coupling)
      (Phat := Phat)
      (Qhat := Qhat)
      (normG := normG)
      (normK := normK)
      (m₁ := m₁)
      (ρ := ρ)
      (νm := νm)
      (νρ := νρ)
      (domain := domain)
      (γClass := γClass)
      (αClass := αClass)
      (Γγ := Γγ)
      (Γα := Γα)
      (valueγ := valueγ)
      (valueα := valueα)
      (Φ := Φ)
      (r := r)
      (ct := ct)
      (L₁ := L₁)
      (L₂ := L₂)
      (Lχ₂ := Lχ₂)
      (Lχ₃ := Lχ₃)
      (h_anchor := h_anchor)
      (h_normG := h_normG)
      (h_normK := h_normK)
      (h_density := h_density)
      (h_neighborhood := h_neighborhood)
      (h_nuisanceC2 := h_nuisanceC2)
      (h_nuisanceBounds := h_nuisanceBounds)
      (h_remainder := h_remainder)
      (h_change := h_change)
      (h_targetC2 := h_targetC2)
      (h_hessian := h_hessian)
      (h_convex := h_convex)
      (h_slice := h_slice)
      (h_riesz := hLowerRiesz)
      (h_integrable := h_integrable)
      (h_representation := h_representation)
      (h_dominated := h_dominated)
      (h_owner := h_owner)
      (d := d) (e := e) (F := F)
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro d hd _hSupport
    obtain ⟨a,ha,hPath⟩ := hd.2
    have hDiag := law_path_diagonal_pair μ₁ μ₂ μW model Phat Qhat d a ha hPath
    exact (hPairFormulas d d hd.1 hd.1 hDiag).1
  · intro d hd e he hPair _hSupport
    exact (hPairFormulas d e hd.1 he.1 hPair).2.2.1
  · intro d hd _hSupport
    obtain ⟨a,ha,hPath⟩ := hd.2
    have hDiag := law_path_diagonal_pair μ₁ μ₂ μW model Phat Qhat d a ha hPath
    exact diagonal_formula_of_mixed μ₁ μ₂ μW Phat Qhat χ γClass m₁ domain d
      (hPairFormulas d d hd.1 hd.1 hDiag).2.2.1
  · intro d hd hInv
    obtain ⟨a,ha,hPath⟩ := hd.2
    have hDiag := law_path_diagonal_pair μ₁ μ₂ μW model Phat Qhat d a ha hPath
    exact (hPairFormulas d d hd.1 hd.1 hDiag).2.2.2 hInv

end Papers.GeneralFunctional.NaturalDifferentialProposal

