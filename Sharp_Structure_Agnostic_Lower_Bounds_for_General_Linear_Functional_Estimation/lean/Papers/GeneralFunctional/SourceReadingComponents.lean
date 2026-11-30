import Papers.GeneralFunctional.Helpers.ConcreteModels
import Papers.GeneralFunctional.GeneralUpperBiasComponents
import Mathlib.Analysis.Calculus.Deriv.Slope
import Papers.GeneralFunctional.Helpers.Representation
import Papers.GeneralFunctional.AttScoreComponents
import Papers.GeneralFunctional.LodScoreComponents
import Papers.GeneralFunctional.EqdVerificationComponents
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Papers.GeneralFunctional.LawOverview
import Papers.GeneralFunctional.ExampleWitnessComponents
import Papers.GeneralFunctional.Helpers.Regression


set_option autoImplicit false
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace Papers.GeneralFunctional.ShiftedScoreFiberIntegrabilityDraft

/-- Assume [f having scalar derivative c at zero](hyp:hD), [f(0)=0](hyp:h0), and [c≠0](hyp:hc). Then [f(a) is nonzero for every nonzero a in some neighborhood of zero](goal). -/
lemma nonzero_near_simple_root (f : ℝ → ℝ) (c : ℝ)
    (hD : HasDerivAt f c 0) (h0 : f 0 = 0) (hc : c ≠ 0) :
    ∀ᶠ a : ℝ in 𝓝 0, a ≠ 0 → f a ≠ 0 := by
  have hs := hD.tendsto_slope_zero.eventually (eventually_ne_nhds hc)
  have hn : ∀ᶠ a : ℝ in 𝓝[≠] 0, f a ≠ 0 := by
    filter_upwards [hs] with a ha
    intro hfa
    apply ha
    simp [h0, hfa]
  simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using
    (eventually_nhdsWithin_iff.mp hn)

/-- Assume [the density-defined score-mean expression at γ z being zero](hyp:h0), [integrability of the unshifted score times p(z,·) under the outcome reference](hyp:hBase), [the scalar shifted mean a ↦ conditionalScoreMean μW p ρ z (γ z+a) having derivative c at zero](hyp:hD), and [c being nonzero](hyp:hc). Then [the weighted outcome-fibre score is integrable under μW for every sufficiently small real shift](goal). -/
lemma conditional_fiber_integrable_near_root {Z W : Type*}
    [MeasurableSpace W] (μW : Measure W) (p : Z × W → ℝ)
    (ρ : Z × W → ℝ → ℝ) (γ : Z → ℝ) (z : Z) (c : ℝ)
    (h0 : conditionalScoreMean μW p ρ z (γ z) = 0)
    (hBase : Integrable (fun w => ρ (z,w) (γ z) * p (z,w)) μW)
    (hD : HasDerivAt (fun a => conditionalScoreMean μW p ρ z (γ z+a)) c 0)
    (hc : c ≠ 0) :
    ∀ᶠ a : ℝ in 𝓝 0,
      Integrable (fun w => ρ (z,w) (γ z+a) * p (z,w)) μW := by
  have hZero : (fun a => conditionalScoreMean μW p ρ z (γ z+a)) 0 = 0 := by
    simpa only [add_zero] using h0
  have hn := nonzero_near_simple_root _ c hD hZero hc
  filter_upwards [hn] with a ha
  by_cases hz : a=0
  · simpa only [hz,add_zero] using hBase
  · apply Integrable.of_integral_ne_zero
    intro hInt
    apply ha hz
    simp only [conditionalScoreMean,hInt,zero_div]

-- keep: Currently unused saved-checkpoint/API compatibility endpoint conditional_fiber_integrable_of_nonzero_deriv in SourceReadingComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [the normalized conditional score mean vanishing at the base regression](hyp:h0), and [absolute integrability of the unshifted score times the density on the outcome fiber](hyp:hBase), and [the defined conditional-score derivative being nonzero](hyp:hNe). Then [the nonzero defined score derivative gives a neighborhood of weighted fiber-score integrability](goal). -/
lemma conditional_fiber_integrable_of_nonzero_deriv {Z W : Type*}
    [MeasurableSpace W] (μW : Measure W) (p : Z × W → ℝ)
    (ρ : Z × W → ℝ → ℝ) (γ : Z → ℝ) (z : Z)
    (h0 : conditionalScoreMean μW p ρ z (γ z) = 0)
    (hBase : Integrable (fun w => ρ (z,w) (γ z) * p (z,w)) μW)
    (hNe : conditionalScoreDerivative μW p ρ γ z ≠ 0) :
    ∀ᶠ a : ℝ in 𝓝 0,
      Integrable (fun w => ρ (z,w) (γ z+a) * p (z,w)) μW := by
  have hDiff : DifferentiableAt ℝ (fun a => conditionalScoreMean μW p ρ z (γ z+a)) 0 :=
    differentiableAt_of_deriv_ne_zero hNe
  exact conditional_fiber_integrable_near_root μW p ρ γ z
    (conditionalScoreDerivative μW p ρ γ z) h0 hBase hDiff.hasDerivAt hNe

/-- Assume [representation of the actual training probability law by the joint density](hyp:hp), and [absolute integrability of the unshifted score under the joint training law](hyp:hScore), and [the actual conditional expectation of the unshifted score being zero almost everywhere](hyp:hMoment), and [existence and nonvanishing of the defined conditional-score derivative at almost every covariate](hyp:hDerivative). Then [for training-marginal almost every covariate, weighted score fibers are integrable for all sufficiently small shifts](goal). -/
lemma actual_score_fibers_integrable_near_zero {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (p : Z × W → ℝ)
    (ρ : Z × W → ℝ → ℝ) (γ : Z → ℝ)
    (hp : RepresentsDensity (μZ.prod μW) P p)
    (hScore : Integrable (fun o => ρ o (γ o.1)) (P : Measure (Z × W)))
    (hMoment : (P : Measure (Z × W))[fun o => ρ o (γ o.1) |
      MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)] =ᵐ[(P : Measure (Z × W))] 0)
    (hDerivative : Assumptions.ScoreDerivativeNonzero P μZ μW p hp ρ γ) :
    ∀ᵐ z ∂(trainingMarginal P : Measure Z),
      ∀ᶠ a : ℝ in 𝓝 0,
        Integrable (fun w => ρ (z,w) (γ z+a) * p (z,w)) μW := by
  obtain ⟨g,hgm,_hgi,hFactor,hWeighted⟩ :=
    GeneralUpperBiasComponents.density_conditional_factor μZ μW P p
      (fun o => ρ o (γ o.1)) hp hScore
  have hGzero : ∀ᵐ z ∂(trainingMarginal P : Measure Z), g z=0 := by
    change ∀ᵐ z ∂Measure.map Prod.fst (P : Measure (Z × W)), g z=0
    apply (ae_map_iff measurable_fst.aemeasurable (measurableSet_eq_fun hgm measurable_const)).mpr
    rw [hFactor] at hMoment
    exact hMoment
  have hMarg := GeneralUpperBiasComponents.marginal_represents μZ μW P p hp
  have hAC : (trainingMarginal P : Measure Z) ≪ μZ := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hZero : ∀ᵐ z ∂(trainingMarginal P : Measure Z),
      conditionalScoreMean μW p ρ z (γ z)=0 := by
    filter_upwards [hGzero,hWeighted.filter_mono hAC.ae_le] with z hz hEq
    unfold conditionalScoreMean
    rw [← hEq,hz,zero_mul,zero_div]
  have hWeightedInt := (GeneralUpperBiasComponents.represented_integrable_iff (μZ.prod μW) P p
    (fun o => ρ o (γ o.1)) hp).mp hScore
  have hFibers := hWeightedInt.prod_right_ae.filter_mono hAC.ae_le
  filter_upwards [hZero,hFibers,hDerivative] with z hz hBase hD
  exact conditional_fiber_integrable_near_root μW p ρ γ z
    (conditionalScoreDerivative μW p ρ γ z) hz hBase hD.1 hD.2

/-- Assume [representation of the actual training probability law by the joint density](hyp:hp), and [absolute integrability of the unshifted score under the joint training law](hyp:hScore), and [the actual conditional expectation of the unshifted score being zero almost everywhere](hyp:hMoment), and [existence and nonvanishing of the defined conditional-score derivative at almost every covariate](hyp:hDerivative). Then [for training-marginal almost every covariate there is a positive shift radius with integrable weighted scores; this radius may depend on the covariate](goal). -/
lemma actual_score_fibers_have_positive_radius {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (p : Z × W → ℝ)
    (ρ : Z × W → ℝ → ℝ) (γ : Z → ℝ)
    (hp : RepresentsDensity (μZ.prod μW) P p)
    (hScore : Integrable (fun o => ρ o (γ o.1)) (P : Measure (Z × W)))
    (hMoment : (P : Measure (Z × W))[fun o => ρ o (γ o.1) |
      MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)] =ᵐ[(P : Measure (Z × W))] 0)
    (hDerivative : Assumptions.ScoreDerivativeNonzero P μZ μW p hp ρ γ) :
    ∀ᵐ z ∂(trainingMarginal P : Measure Z),
      ∃ r : ℝ, 0 < r ∧ ∀ a : ℝ, |a| < r →
        Integrable (fun w => ρ (z,w) (γ z+a) * p (z,w)) μW := by
  filter_upwards [actual_score_fibers_integrable_near_zero μZ μW P p ρ γ
    hp hScore hMoment hDerivative] with z hz
  obtain ⟨r,hr,hBall⟩ := Metric.eventually_nhds_iff.mp hz
  refine ⟨r,hr,?_⟩
  intro a ha
  exact hBall (by simpa only [Real.dist_eq,sub_zero] using ha)

/-- Assume [measurability of the section density](hyp:hq), and [absolute integrability of the section density](hyp:hqi), and [nonnegativity of the section density almost everywhere](hyp:hqn), and [strict positivity of the section mass](hyp:hpos). Then [one probability law has the normalized section as its density, with normalized integral and integrability identities for every real observable](goal). -/
lemma normalized_section_probability {W : Type*} [MeasurableSpace W]
    (μW : Measure W) (q : W → ℝ) (hq : Measurable q)
    (hqi : Integrable q μW) (hqn : ∀ᵐ w ∂μW, 0 ≤ q w)
    (hpos : 0 < ∫ w, q w ∂μW) :
    ∃ R : ProbabilityMeasure W,
      RepresentsDensity μW R (fun w => q w / (∫ v, q v ∂μW)) ∧
      (∀ F : W → ℝ, (∫ w, F w ∂(R : Measure W)) =
        (∫ w, F w * q w ∂μW) / (∫ v, q v ∂μW)) ∧
      (∀ F : W → ℝ, Integrable F (R : Measure W) ↔
        Integrable (fun w => F w * q w) μW) := by
  let d := ∫ w, q w ∂μW
  let k := fun w => q w / d
  have hkm : Measurable k := hq.div_const d
  have hki : Integrable k μW := hqi.div_const d
  have hkn : ∀ᵐ w ∂μW, 0 ≤ k w := by
    filter_upwards [hqn] with w hw
    exact div_nonneg hw hpos.le
  have hmass : (∫ w, k w ∂μW) = 1 := by
    rw [show k = (fun w => q w / d) from rfl,integral_div]
    exact div_self hpos.ne'
  have hprob : IsProbabilityMeasure (μW.withDensity (fun w => ENNReal.ofReal (k w))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hki hkn,hmass]
    norm_num
  let R : ProbabilityMeasure W := ⟨μW.withDensity (fun w => ENNReal.ofReal (k w)),hprob⟩
  have hR : RepresentsDensity μW R k := ⟨hkm,hkn,rfl⟩
  refine ⟨R,hR,?_,?_⟩
  · intro F
    rw [GeneralUpperBiasComponents.represented_integral μW R k F hR]
    simp only [k,← mul_div_assoc,integral_div,d]
  · intro F
    rw [GeneralUpperBiasComponents.represented_integrable_iff μW R k F hR]
    simpa only [k,d,div_eq_mul_inv,mul_assoc] using
      (integrable_mul_const_iff (isUnit_iff_ne_zero.mpr (inv_ne_zero hpos.ne'))
        (fun w => F w*q w) :
        Integrable (fun w => (F w*q w)*d⁻¹) μW ↔ Integrable (fun w => F w*q w) μW)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint actual_fiber_probability_and_score_derivative in SourceReadingComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [p representing the actual training law P under the product reference](hyp:hp), [absolute integrability of the unshifted score under P](hyp:hScore), [zero actual conditional expectation of that score given covariates almost everywhere](hyp:hMoment), and [the shifted density-defined score mean having its genuine nonzero derivative at zero for training-marginal almost every covariate](hyp:hDerivative). Then [for training-marginal almost every z one normalized outcome law R_z, independent of the shift, gives the defined score-integral formula at every real shift. Integrability of those scores is guaranteed on a positive z-dependent neighborhood, and the expectation curve has the defined conditional-score derivative at zero](goal). -/
lemma actual_fiber_probability_and_score_derivative {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (p : Z × W → ℝ)
    (ρ : Z × W → ℝ → ℝ) (γ : Z → ℝ)
    (hp : RepresentsDensity (μZ.prod μW) P p)
    (hScore : Integrable (fun o => ρ o (γ o.1)) (P : Measure (Z × W)))
    (hMoment : (P : Measure (Z × W))[fun o => ρ o (γ o.1) |
      MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)] =ᵐ[(P : Measure (Z × W))] 0)
    (hDerivative : Assumptions.ScoreDerivativeNonzero P μZ μW p hp ρ γ) :
    ∀ᵐ z ∂(trainingMarginal P : Measure Z),
      ∃ R : ProbabilityMeasure W,
        RepresentsDensity μW R (fun w => p (z,w) / marginalDensity μW p z) ∧
        (∀ a : ℝ, (∫ w, ρ (z,w) (γ z+a) ∂(R : Measure W)) =
          conditionalScoreMean μW p ρ z (γ z+a)) ∧
        (∃ r : ℝ, 0 < r ∧ ∀ a : ℝ, |a| < r →
          Integrable (fun w => ρ (z,w) (γ z+a)) (R : Measure W)) ∧
        HasDerivAt (fun a => ∫ w, ρ (z,w) (γ z+a) ∂(R : Measure W))
          (conditionalScoreDerivative μW p ρ γ z) 0 := by
  have hm := GeneralUpperBiasComponents.marginal_represents μZ μW P p hp
  have hAC : (trainingMarginal P : Measure Z) ≪ μZ := by
    rw [← hm.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hpi := DensityPresentationComponents.represented_density_integrable (μZ.prod μW) P p hp
  have hFibers := hpi.prod_right_ae.filter_mono hAC.ae_le
  have hNonneg := (Measure.ae_ae_of_ae_prod hp.2.1).filter_mono hAC.ae_le
  filter_upwards [hFibers,hNonneg,
    GeneralUpperBiasComponents.marginal_density_positive μZ μW P p hp,
    actual_score_fibers_have_positive_radius μZ μW P p ρ γ hp hScore hMoment hDerivative,
    hDerivative] with z hzInt hzNonneg hzPos hzRadius hzD
  have hzMeas : Measurable (fun w => p (z,w)) :=
    hp.1.comp (measurable_const.prodMk measurable_id)
  obtain ⟨R,hR,hEq,hInt⟩ := normalized_section_probability μW (fun w => p (z,w))
    hzMeas hzInt hzNonneg hzPos
  have hMeans : ∀ a : ℝ, (∫ w, ρ (z,w) (γ z+a) ∂(R : Measure W)) =
      conditionalScoreMean μW p ρ z (γ z+a) := by
    intro a
    exact hEq (fun w => ρ (z,w) (γ z+a))
  refine ⟨R,hR,hMeans,?_,?_⟩
  · obtain ⟨r,hr,hAll⟩ := hzRadius
    exact ⟨r,hr,fun a ha => (hInt (fun w => ρ (z,w) (γ z+a))).mpr (hAll a ha)⟩
  · rw [show (fun a => ∫ w, ρ (z,w) (γ z+a) ∂(R : Measure W)) =
        (fun a => conditionalScoreMean μW p ρ z (γ z+a)) from funext hMeans]
    exact hzD.1

/-- Assume [p representing the actual joint training law P](hyp:hp) and [F being absolutely integrable under P](hyp:hF). Then [there is a measurable integrable covariate function g whose pullback is the actual conditional expectation of F given covariates. For training-marginal almost every z, every outcome probability law represented by p(z,·) divided by its marginal mass has F(z,·) expectation g(z). The full set is for this fixed F](goal). -/
lemma normalized_fiber_expectation_conditional_factor {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (p F : Z × W → ℝ)
    (hp : RepresentsDensity (μZ.prod μW) P p)
    (hF : Integrable F (P : Measure (Z × W))) :
    ∃ g : Z → ℝ, Measurable g ∧ Integrable g (trainingMarginal P : Measure Z) ∧
      ((P : Measure (Z × W))[F |
        MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)]) = g ∘ Prod.fst ∧
      ∀ᵐ z ∂(trainingMarginal P : Measure Z),
        ∀ R : ProbabilityMeasure W,
          RepresentsDensity μW R (fun w => p (z,w) / marginalDensity μW p z) →
          (∫ w, F (z,w) ∂(R : Measure W)) = g z := by
  obtain ⟨g,hgm,hgi,hFactor,hWeighted⟩ :=
    GeneralUpperBiasComponents.density_conditional_factor μZ μW P p F hp hF
  have hm := GeneralUpperBiasComponents.marginal_represents μZ μW P p hp
  have hAC : (trainingMarginal P : Measure Z) ≪ μZ := by
    rw [← hm.2.2]
    exact withDensity_absolutelyContinuous _ _
  refine ⟨g,hgm,hgi,hFactor,?_⟩
  filter_upwards [hWeighted.filter_mono hAC.ae_le,
    GeneralUpperBiasComponents.marginal_density_positive μZ μW P p hp] with z hz hpos
  intro R hR
  rw [GeneralUpperBiasComponents.represented_integral μW R _ (fun w => F (z,w)) hR]
  simp_rw [← mul_div_assoc]
  rw [integral_div,← hz,mul_div_cancel_right₀ _ hpos.ne']

end Papers.GeneralFunctional.ShiftedScoreFiberIntegrabilityDraft






/-!
Source expectation domains, actual conditional-score laws, complete law-indexed readings, and certified canonical carriers.
-/

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Papers.GeneralFunctional.ShiftedScoresJointL1Draft

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- Assume [the training probability law](hyp:P), and [the score function](hyp:ρ), and [the fixed regression function](hyp:g). Then [the shifted score is jointly absolutely integrable under the training law throughout one positive real neighborhood of zero](goal). -/
def JointShiftedScoresNearZero (P : ProbabilityMeasure (Z × W))
    (ρ : Z × W → ℝ → ℝ) (g : Z → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℝ, |a| < δ →
    Integrable (fun o => ρ o (g o.1 + a)) (P : Measure (Z × W))

/-- Assume [the training probability law](hyp:P), and [the score function](hyp:ρ), and [the fixed regression function](hyp:g). Then [the shifted score is jointly absolutely integrable under the training law for every real shift](goal). -/
def AllRealShiftedScoresIntegrable (P : ProbabilityMeasure (Z × W))
    (ρ : Z × W → ℝ → ℝ) (g : Z → ℝ) : Prop :=
  ∀ a : ℝ, Integrable (fun o => ρ o (g o.1 + a)) (P : Measure (Z × W))

/-- For [the model set of training-target law pairs](hyp:model), [the law-indexed regression γ](hyp:γ), [the law-pair-indexed auxiliary functions α](hyp:α), [the function family νm used in the Riesz-product clause](hyp:νm), [the target moment map m₁](hyp:m₁), [the score ρ](hyp:ρ), and [the raw function domain H](hyp:H), [retain every original moment, Riesz-product, unshifted-score and ordered weighted cross-score integrability clause, and additionally require each model pair to admit its own positive radius δ on which every fixed shift |a|<δ has score integrable over the joint training law. This is the conjunction defining the source-qualified condition, not a consequence claimed from the old condition for an arbitrary score](goal). -/
def SourceExpectationsIntegrable
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ)
    (H : Set (Z → ℝ)) : Prop :=
  Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ H ∧
    ∀ PQ ∈ model, JointShiftedScoresNearZero PQ.1 ρ (γ PQ.1)

/-- Assume [joint integrability of every real score shift](hyp:h). Then [all-real-shift score integrability gives the required positive local neighborhood by taking radius one](goal). -/
lemma all_shifts_to_near_zero (P : ProbabilityMeasure (Z × W))
    (ρ : Z × W → ℝ → ℝ) (g : Z → ℝ)
    (h : AllRealShiftedScoresIntegrable P ρ g) :
    JointShiftedScoresNearZero P ρ g :=
  ⟨1, by norm_num, fun a _ha => h a⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint source_to_legacy in SourceReadingComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [the source-qualified expectation condition, including its joint shift neighborhood](hyp:h). Then [the source-qualified expectation condition implies every clause of the original expectation condition](goal). -/
lemma source_to_legacy
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (H : Set (Z → ℝ))
    (h : SourceExpectationsIntegrable model γ α νm m₁ ρ H) :
    Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ H := h.1

/-- Assume [all existing moment, Riesz-product, unshifted-score and weighted cross-score integrability clauses throughout the model](hyp:hOld), and [joint score integrability at every real shift and every model law pair](hyp:hAll). Then [the original integrability clauses and model-wide all-shift closure give the source-qualified expectation condition](goal). -/
lemma source_of_all_shifts
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (H : Set (Z → ℝ))
    (hOld : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ H)
    (hAll : ∀ PQ ∈ model, AllRealShiftedScoresIntegrable PQ.1 ρ (γ PQ.1)) :
    SourceExpectationsIntegrable model γ α νm m₁ ρ H :=
  ⟨hOld, fun PQ hPQ => all_shifts_to_near_zero PQ.1 ρ (γ PQ.1) (hAll PQ hPQ)⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint affine_shift_integrable in SourceReadingComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [joint absolute integrability of the unshifted score](hyp:h0), and [absolute integrability of the affine score-shift slope](hyp:hb), and [the exact score-shift formula: the shifted score is the base score plus the slope times the shift](hyp:hEq). Then [an affine score-shift identity with integrable base and slope gives integrable scores at every real shift](goal). -/
lemma affine_shift_integrable (P : ProbabilityMeasure (Z × W))
    (ρ : Z × W → ℝ → ℝ) (g : Z → ℝ) (b : Z × W → ℝ)
    (h0 : Integrable (fun o => ρ o (g o.1)) (P : Measure (Z × W)))
    (hb : Integrable b (P : Measure (Z × W)))
    (hEq : ∀ o a, ρ o (g o.1 + a) = ρ o (g o.1) + b o * a) :
    AllRealShiftedScoresIntegrable P ρ g := by
  intro a
  apply (h0.add (hb.mul_const a)).congr
  exact ae_of_all _ fun o => (hEq o a).symm

/-- Assume [joint absolute integrability of the unshifted score](hyp:h0). Then [a residual score remains jointly integrable after every real constant shift of the regression](goal). -/
lemma residual_all_shifts (P : ProbabilityMeasure (Z × W))
    (Y : Z × W → ℝ) (g : Z → ℝ)
    (h0 : Integrable (fun o => Y o - g o.1) (P : Measure (Z × W))) :
    AllRealShiftedScoresIntegrable P (fun o a => Y o - a) g := by
  intro a
  apply (h0.sub (integrable_const a)).congr
  exact ae_of_all _ fun o => by
    change (Y o - g o.1) - a = Y o - (g o.1 + a)
    ring

-- keep: Currently unused saved-checkpoint/API compatibility endpoint binary_all_shifts in SourceReadingComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [joint absolute integrability of the unshifted score](hyp:h0). Then [the actual binary mean score remains jointly integrable after every real constant shift](goal). -/
lemma binary_all_shifts (P : ProbabilityMeasure (Z × Bool)) (g : Z → ℝ)
    (h0 : Integrable (fun o => binaryMeanScore o (g o.1)) (P : Measure (Z × Bool))) :
    AllRealShiftedScoresIntegrable P binaryMeanScore g := by
  exact residual_all_shifts P (fun o => if o.2 then (1 : ℝ) else 0) g h0

/-- Assume [joint absolute integrability of the unshifted score](hyp:h0). Then [the actual control-arm ATT score remains jointly integrable after every real constant shift](goal). -/
lemma att_all_shifts (P : ProbabilityMeasure (Z × (Bool × Bool))) (g : Z → ℝ)
    (h0 : Integrable (fun o => AttScoreComponents.attMeanScore o (g o.1))
      (P : Measure (Z × (Bool × Bool)))) :
    AllRealShiftedScoresIntegrable P AttScoreComponents.attMeanScore g := by
  let k : Z × (Bool × Bool) → ℝ := fun o => if o.2.1 then 0 else 1
  have hBool : Measurable (fun b : Bool => if b then (0 : ℝ) else 1) :=
    measurable_of_countable _
  have hkMeas : Measurable k := hBool.comp (measurable_fst.comp measurable_snd)
  have hk : Integrable k (P : Measure (Z × (Bool × Bool))) := by
    apply Integrable.of_bound hkMeas.aestronglyMeasurable 1
    exact ae_of_all _ fun o => by cases ho : o.2.1 <;> simp [k, ho]
  intro a
  apply (h0.sub (hk.const_mul a)).congr
  exact ae_of_all _ fun o => by dsimp [AttScoreComponents.attMeanScore, k]; ring

/-- Assume [measurability of the fixed regression function](hyp:hg). Then [the measurable bounded threshold score is jointly integrable at every real shift](goal). -/
lemma eqd_all_shifts (P : ProbabilityMeasure (Z × ℝ))
    (g : Z → ℝ) (hg : Measurable g) (q : ℝ) :
    AllRealShiftedScoresIntegrable P
      (fun o a => (if o.2 < a then (1 : ℝ) else 0) - q) g := by
  intro a
  exact EqdLawScoreMomentDraft.score_integrable P (fun z => g z + a) (hg.add_const a) q

/-- For [an observation o with Boolean outcome](hyp:o), [a base scalar b](hyp:b), and [a constant shift a](hyp:a), [the normalized log-odds score at b+a equals exp(−a) times the score at b plus 1−exp(−a) for outcome true; for outcome false it equals exp(a) times the score at b plus exp(a)−1](goal). -/
lemma lod_shift_formula {X : Type*} [MeasurableSpace X]
    (o : (X × Bool) × Bool) (b a : ℝ) :
    lodScore o (b+a) =
      if o.2 then Real.exp (-a) * lodScore o b + (1-Real.exp (-a))
      else Real.exp a * lodScore o b + (Real.exp a-1) := by
  obtain ⟨z,y⟩ := o
  cases y <;>
    simp only [LodScoreComponents.score_true, LodScoreComponents.score_false,
      Bool.false_eq_true, ite_false, ite_true, neg_add, Real.exp_add] <;> ring

/-- Assume [joint absolute integrability of the unshifted score](hyp:h0). Then [the actual log-odds score remains jointly integrable after every real shift by its two exponential rescaling identities](goal). -/
lemma lod_all_shifts {X : Type*} [MeasurableSpace X]
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (g : X × Bool → ℝ)
    (h0 : Integrable (fun o => lodScore o (g o.1))
      (P : Measure ((X × Bool) × Bool))) :
    AllRealShiftedScoresIntegrable P lodScore g := by
  classical
  intro a
  let T : Set ((X × Bool) × Bool) := {o | o.2 = true}
  let F : Set ((X × Bool) × Bool) := {o | o.2 = false}
  have hT : MeasurableSet T := measurableSet_eq_fun measurable_snd measurable_const
  have hF : MeasurableSet F := measurableSet_eq_fun measurable_snd measurable_const
  have ht := (h0.const_mul (Real.exp (-a))).indicator hT
  have hf := (h0.const_mul (Real.exp a)).indicator hF
  have hct : Integrable (T.indicator (fun _ => 1-Real.exp (-a)))
      (P : Measure ((X × Bool) × Bool)) := (integrable_const _).indicator hT
  have hcf : Integrable (F.indicator (fun _ => Real.exp a-1))
      (P : Measure ((X × Bool) × Bool)) := (integrable_const _).indicator hF
  apply (((ht.add hf).add hct).add hcf).congr
  exact ae_of_all _ fun o => by
    obtain ⟨z,y⟩ := o
    cases y <;>
      simp [T,F,Set.indicator,lod_shift_formula,
        LodScoreComponents.score_true,LodScoreComponents.score_false]

/-- Assume [all existing moment, Riesz-product, unshifted-score and weighted cross-score integrability clauses throughout the model](hyp:hOld), and [the score-family rule deriving all-real-shift integrability from unshifted joint integrability](hyp:hClosure). Then [a score-family closure rule upgrades every existing model integrability certificate to the source-qualified one](goal). -/
lemma source_of_base_shift_closure
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (H : Set (Z → ℝ))
    (hOld : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ H)
    (hClosure : ∀ (P : ProbabilityMeasure (Z × W)) (g : Z → ℝ),
      Integrable (fun o => ρ o (g o.1)) (P : Measure (Z × W)) →
      AllRealShiftedScoresIntegrable P ρ g) :
    SourceExpectationsIntegrable model γ α νm m₁ ρ H := by
  apply source_of_all_shifts model γ α νm m₁ ρ H hOld
  intro PQ hPQ
  exact hClosure PQ.1 (γ PQ.1) ((hOld PQ hPQ).2.1)

end Papers.GeneralFunctional.ShiftedScoresJointL1Draft


namespace Papers.GeneralFunctional.ShiftedScoresJointL1Draft
open MeasureTheory
open scoped ENNReal
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

-- keep: Currently unused saved-checkpoint/API compatibility endpoint source_residual_model in SourceReadingComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [all existing moment, Riesz-product, unshifted-score and weighted cross-score integrability clauses throughout the model](hyp:hOld). Then [the existing residual-score model certificate also satisfies the full shifted-score expectation condition](goal). -/
lemma source_residual_model
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (Y : Z × W → ℝ) (H : Set (Z → ℝ))
    (hOld : Assumptions.ExpectationsIntegrable model γ α νm m₁ (fun o a => Y o-a) H) :
    SourceExpectationsIntegrable model γ α νm m₁ (fun o a => Y o-a) H := by
  apply source_of_base_shift_closure model γ α νm m₁ _ H hOld
  intro P g hBase
  exact residual_all_shifts P Y g hBase

-- keep: Currently unused saved-checkpoint/API compatibility endpoint source_att_model in SourceReadingComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [all existing moment, Riesz-product, unshifted-score and weighted cross-score integrability clauses throughout the model](hyp:hOld). Then [the existing ATT model certificate also satisfies the full shifted-score expectation condition](goal). -/
lemma source_att_model
    (model : Set (ProbabilityMeasure (Z × (Bool × Bool)) × ProbabilityMeasure Z))
    (γ : ProbabilityMeasure (Z × (Bool × Bool)) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × (Bool × Bool)) → ProbabilityMeasure Z → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ))
    (hOld : Assumptions.ExpectationsIntegrable model γ α νm m₁ AttScoreComponents.attMeanScore H) :
    SourceExpectationsIntegrable model γ α νm m₁ AttScoreComponents.attMeanScore H := by
  apply source_of_base_shift_closure model γ α νm m₁ _ H hOld
  intro P g hBase
  exact att_all_shifts P g hBase

-- keep: Currently unused saved-checkpoint/API compatibility endpoint source_lod_model in SourceReadingComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [all existing moment, Riesz-product, unshifted-score and weighted cross-score integrability clauses throughout the model](hyp:hOld). Then [the existing log-odds model certificate also satisfies the full shifted-score expectation condition](goal). -/
lemma source_lod_model {X : Type*} [MeasurableSpace X]
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (γ : ProbabilityMeasure ((X × Bool) × Bool) → X × Bool → ℝ)
    (α νm : ProbabilityMeasure ((X × Bool) × Bool) → ProbabilityMeasure (X × Bool) → X × Bool → ℝ)
    (m₁ : X × Bool → (X × Bool → ℝ) → ℝ) (H : Set (X × Bool → ℝ))
    (hOld : Assumptions.ExpectationsIntegrable model γ α νm m₁ lodScore H) :
    SourceExpectationsIntegrable model γ α νm m₁ lodScore H := by
  apply source_of_base_shift_closure model γ α νm m₁ _ H hOld
  intro P g hBase
  exact lod_all_shifts P g hBase

/-- Assume [at every model pair, H is a dense raw domain of measurable training-L2 functions containing γ(P), m₁ is pointwise linear on H, νρ is measurable and nonzero almost everywhere and equals its density-defined derivative almost everywhere, α is the negative Riesz quotient almost everywhere, and νm lies in training L2 and represents one continuous extension agreeing with the domain target moments](hyp:hR). Then [for every pair in the model, its training-law regression γ(P) is measurable because it belongs to that measurable raw domain](goal). -/
lemma measurable_gamma_of_riesz
    (μW : Measure W)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (νρ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (H : Set (Z → ℝ))
    (hR : Assumptions.LinearRieszObjects μW model p γ α νm νρ m₁ ρ H) :
    ∀ PQ ∈ model, Measurable (γ PQ.1) := by
  intro PQ hPQ
  have h := hR PQ hPQ
  exact (h.1.2.2.2.1 _ h.2.1).1

/-- Assume [at every model pair, H is a dense measurable training-L2 domain containing the regression, m₁ is pointwise linear on H, the measurable score derivative is nonzero and equals the density-defined expression almost everywhere, the auxiliary is its negative Riesz quotient almost everywhere, and one training-L2 representer gives a continuous extension agreeing with the domain target moments](hyp:hR), and [all original domain-moment, Riesz-product, unshifted-score and ordered weighted cross-score integrability clauses](hyp:hOld). Then [for the actual EQD threshold score, each model pair additionally has a positive joint-training-law neighborhood of integrable shifted scores, so the same objects satisfy SourceExpectationsIntegrable](goal). -/
lemma source_eqd_model
    (μW : Measure ℝ)
    (model : Set (ProbabilityMeasure (Z × ℝ) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × ℝ) → Z × ℝ → ℝ)
    (γ : ProbabilityMeasure (Z × ℝ) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × ℝ) → ProbabilityMeasure Z → Z → ℝ)
    (νρ : ProbabilityMeasure (Z × ℝ) → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (q : ℝ) (H : Set (Z → ℝ))
    (hR : Assumptions.LinearRieszObjects μW model p γ α νm νρ m₁
      (fun o a => (if o.2 < a then (1 : ℝ) else 0)-q) H)
    (hOld : Assumptions.ExpectationsIntegrable model γ α νm m₁
      (fun o a => (if o.2 < a then (1 : ℝ) else 0)-q) H) :
    SourceExpectationsIntegrable model γ α νm m₁
      (fun o a => (if o.2 < a then (1 : ℝ) else 0)-q) H := by
  apply source_of_all_shifts model γ α νm m₁ _ H hOld
  intro PQ hPQ
  exact eqd_all_shifts PQ.1 (γ PQ.1)
    (measurable_gamma_of_riesz μW model p γ α νm νρ m₁ _ H hR PQ hPQ) q

end Papers.GeneralFunctional.ShiftedScoresJointL1Draft


namespace Papers.GeneralFunctional.CanonicalWeightCarrier

/-- For [a fixed real weight together with its continuous differentiability on the closed unit interval, unit-interval probability-density condition, and zero endpoint values](hyp:ω), [return that same weight function](goal). No choice of weight or change to any target functional is made.
-/
-- @realizes \omega(the fixed C1 unit-interval probability weight with zero endpoint values)
def weight (ω : {ω : ℝ → ℝ // WadWeight ω}) : ℝ → ℝ := ω.1

-- keep: Currently unused saved-checkpoint/API compatibility endpoint weight_properties in SourceReadingComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [a weight carrying the source WAD weight conditions](hyp:ω), [the projected function satisfies exactly those same conditions](goal). -/
theorem weight_properties (ω : {ω : ℝ → ℝ // WadWeight ω}) :
    WadWeight (weight ω) := ω.2

-- keep: Currently unused saved-checkpoint/API compatibility endpoint weight_value in SourceReadingComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [a source WAD weight](hyp:ω), [its subtype projection is literally its underlying function](goal). -/
theorem weight_value (ω : {ω : ℝ → ℝ // WadWeight ω}) :
    weight ω = ω.1 := rfl

end Papers.GeneralFunctional.CanonicalWeightCarrier


namespace Papers.GeneralFunctional.ShiftedScoreFiberIntegrabilityDraft
open MeasureTheory Filter Set
open scoped Topology ENNReal

/-- Assume [integrability of the unshifted score times p(z,·) under the outcome reference](hyp:hBase), [the scalar map a ↦ conditionalScoreMean μW p ρ z (γ z+a) having derivative c at zero](hyp:hD), and [c being nonzero](hyp:hc). Then [the shifted score times p(z,·) is integrable over the outcome reference for every sufficiently small real shift, including zero; no vanishing base mean is required](goal). -/
lemma conditional_fiber_integrable_near_derivative {Z W : Type*}
    [MeasurableSpace W] (μW : Measure W) (p : Z × W → ℝ)
    (ρ : Z × W → ℝ → ℝ) (γ : Z → ℝ) (z : Z) (c : ℝ)
    (hBase : Integrable (fun w => ρ (z,w) (γ z) * p (z,w)) μW)
    (hD : HasDerivAt (fun a => conditionalScoreMean μW p ρ z (γ z+a)) c 0)
    (hc : c ≠ 0) :
    ∀ᶠ a : ℝ in 𝓝 0,
      Integrable (fun w => ρ (z,w) (γ z+a) * p (z,w)) μW := by
  by_cases hz : conditionalScoreMean μW p ρ z (γ z) = 0
  · exact conditional_fiber_integrable_near_root μW p ρ γ z c hz hBase hD hc
  · have hn : ∀ᶠ a : ℝ in 𝓝 0, conditionalScoreMean μW p ρ z (γ z+a) ≠ 0 := by
      have h0 : conditionalScoreMean μW p ρ z (γ z+0) ≠ 0 := by simpa only [add_zero] using hz
      exact hD.continuousAt.eventually (eventually_ne_nhds h0)
    filter_upwards [hn] with a ha
    apply Integrable.of_integral_ne_zero
    intro hInt
    apply ha
    simp only [conditionalScoreMean,hInt,zero_div]

/-- Assume [p representing the actual training law P under the product reference](hyp:hp), [absolute integrability of the unshifted score under P](hyp:hScore), and [for training-marginal almost every covariate, the shifted density-defined score mean having its genuine nonzero defined derivative at zero](hyp:hDerivative). Then [for training-marginal almost every z there is one outcome probability law R_z with density p(z,·) divided by its marginal mass. For every real shift its defined real score integral equals conditionalScoreMean. Its shifted scores are integrable on a positive neighborhood that may depend on z, and the resulting expectation curve has derivative conditionalScoreDerivative at zero. No zero-score-mean premise is needed](goal). -/
lemma actual_fiber_probability_and_derivative_no_moment {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (p : Z × W → ℝ)
    (ρ : Z × W → ℝ → ℝ) (γ : Z → ℝ)
    (hp : RepresentsDensity (μZ.prod μW) P p)
    (hScore : Integrable (fun o => ρ o (γ o.1)) (P : Measure (Z × W)))
    (hDerivative : Assumptions.ScoreDerivativeNonzero P μZ μW p hp ρ γ) :
    ∀ᵐ z ∂(trainingMarginal P : Measure Z),
      ∃ R : ProbabilityMeasure W,
        RepresentsDensity μW R (fun w => p (z,w) / marginalDensity μW p z) ∧
        (∀ a : ℝ, (∫ w, ρ (z,w) (γ z+a) ∂(R : Measure W)) =
          conditionalScoreMean μW p ρ z (γ z+a)) ∧
        (∃ r : ℝ, 0 < r ∧ ∀ a : ℝ, |a| < r →
          Integrable (fun w => ρ (z,w) (γ z+a)) (R : Measure W)) ∧
        HasDerivAt (fun a => ∫ w, ρ (z,w) (γ z+a) ∂(R : Measure W))
          (conditionalScoreDerivative μW p ρ γ z) 0 := by
  have hm := GeneralUpperBiasComponents.marginal_represents μZ μW P p hp
  have hAC : (trainingMarginal P : Measure Z) ≪ μZ := by
    rw [← hm.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hpi := DensityPresentationComponents.represented_density_integrable (μZ.prod μW) P p hp
  have hFibers := hpi.prod_right_ae.filter_mono hAC.ae_le
  have hNonneg := (Measure.ae_ae_of_ae_prod hp.2.1).filter_mono hAC.ae_le
  have hScoreWeighted := (GeneralUpperBiasComponents.represented_integrable_iff
    (μZ.prod μW) P p (fun o => ρ o (γ o.1)) hp).mp hScore
  have hScoreFibers := hScoreWeighted.prod_right_ae.filter_mono hAC.ae_le
  filter_upwards [hFibers,hNonneg,
    GeneralUpperBiasComponents.marginal_density_positive μZ μW P p hp,
    hScoreFibers,hDerivative] with z hzInt hzNonneg hzPos hzBase hzD
  have hzEvent := conditional_fiber_integrable_near_derivative μW p ρ γ z
    (conditionalScoreDerivative μW p ρ γ z) hzBase hzD.1 hzD.2
  obtain ⟨rad,hrad,hBall⟩ := Metric.eventually_nhds_iff.mp hzEvent
  have hzRadius : ∃ r : ℝ, 0 < r ∧ ∀ a : ℝ, |a| < r →
      Integrable (fun w => ρ (z,w) (γ z+a) * p (z,w)) μW :=
    ⟨rad,hrad,fun a ha => hBall (by simpa only [Real.dist_eq,sub_zero] using ha)⟩
  have hzMeas : Measurable (fun w => p (z,w)) :=
    hp.1.comp (measurable_const.prodMk measurable_id)
  obtain ⟨R,hR,hEq,hInt⟩ := normalized_section_probability μW (fun w => p (z,w))
    hzMeas hzInt hzNonneg hzPos
  have hMeans : ∀ a : ℝ, (∫ w, ρ (z,w) (γ z+a) ∂(R : Measure W)) =
      conditionalScoreMean μW p ρ z (γ z+a) := by
    intro a
    exact hEq (fun w => ρ (z,w) (γ z+a))
  refine ⟨R,hR,hMeans,?_,?_⟩
  · obtain ⟨r,hr,hAll⟩ := hzRadius
    exact ⟨r,hr,fun a ha => (hInt (fun w => ρ (z,w) (γ z+a))).mpr (hAll a ha)⟩
  · rw [show (fun a => ∫ w, ρ (z,w) (γ z+a) ∂(R : Measure W)) =
        (fun a => conditionalScoreMean μW p ρ z (γ z+a)) from funext hMeans]
    exact hzD.1


-- keep: Currently unused saved-checkpoint/API compatibility endpoint joint_score_conditional_mean_bridge in SourceReadingComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [p representing the actual joint training law P](hyp:hp), [absolute integrability of the unshifted score under P](hyp:hScore), [the shifted density-defined mean having a genuine nonzero derivative at zero for training-marginal almost every covariate](hyp:hDerivative), and [one positive joint-law shift radius chosen before the shift, with every score at a shift in that neighborhood integrable under P](hyp:hJoint). Then [there is a positive δ retaining that joint integrability. For each fixed |a|<δ there is a measurable training-marginal-integrable factor of the actual covariate conditional expectation; on a full set that may depend on a, every outcome law with the specified normalized density has that factor as its score expectation. Separately, for almost every z one normalized outcome law works in every defined real score-integral formula, has a positive z-dependent integrability neighborhood and realizes the genuine derivative at zero](goal). -/
lemma joint_score_conditional_mean_bridge {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (p : Z × W → ℝ)
    (ρ : Z × W → ℝ → ℝ) (γ : Z → ℝ)
    (hp : RepresentsDensity (μZ.prod μW) P p)
    (hScore : Integrable (fun o => ρ o (γ o.1)) (P : Measure (Z × W)))
    (hDerivative : Assumptions.ScoreDerivativeNonzero P μZ μW p hp ρ γ)
    (hJoint : ShiftedScoresJointL1Draft.JointShiftedScoresNearZero P ρ γ) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ a : ℝ, |a| < δ → Integrable (fun o => ρ o (γ o.1+a)) (P : Measure (Z × W))) ∧
      (∀ a : ℝ, |a| < δ →
        ∃ g : Z → ℝ, Measurable g ∧ Integrable g (trainingMarginal P : Measure Z) ∧
          ((P : Measure (Z × W))[fun o => ρ o (γ o.1+a) |
            MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)]) = g ∘ Prod.fst ∧
          ∀ᵐ z ∂(trainingMarginal P : Measure Z), ∀ R : ProbabilityMeasure W,
            RepresentsDensity μW R (fun w => p (z,w) / marginalDensity μW p z) →
            (∫ w, ρ (z,w) (γ z+a) ∂(R : Measure W)) = g z) ∧
      (∀ᵐ z ∂(trainingMarginal P : Measure Z), ∃ R : ProbabilityMeasure W,
        RepresentsDensity μW R (fun w => p (z,w) / marginalDensity μW p z) ∧
        (∀ a : ℝ, (∫ w, ρ (z,w) (γ z+a) ∂(R : Measure W)) =
          conditionalScoreMean μW p ρ z (γ z+a)) ∧
        (∃ r : ℝ, 0 < r ∧ ∀ a : ℝ, |a| < r →
          Integrable (fun w => ρ (z,w) (γ z+a)) (R : Measure W)) ∧
        HasDerivAt (fun a => ∫ w, ρ (z,w) (γ z+a) ∂(R : Measure W))
          (conditionalScoreDerivative μW p ρ γ z) 0) := by
  obtain ⟨δ,hδ,hAll⟩ := hJoint
  refine ⟨δ,hδ,hAll,?_,actual_fiber_probability_and_derivative_no_moment
    μZ μW P p ρ γ hp hScore hDerivative⟩
  intro a ha
  exact normalized_fiber_expectation_conditional_factor μZ μW P p
    (fun o => ρ o (γ o.1+a)) hp (hAll a ha)

end Papers.GeneralFunctional.ShiftedScoreFiberIntegrabilityDraft

set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.SourceLawReadings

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


-- keep: Currently unused saved-checkpoint/API compatibility endpoint MainDirectionsExistLaw in SourceReadingComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [first-coordinate reference ma](hyp:ma), [second-coordinate reference mb](hyp:mb), [outcome reference mv](hyp:mv), [slice class slices](hyp:slices), [the model set of training-target pairs](hyp:models), [anchor training law P](hyp:P), [anchor target law Q](hyp:Q), [training selector ps](hyp:ps), [target selector qs](hyp:qs), [raw anchor training density pa](hyp:pa), [raw anchor target density qa](hyp:qa), [training size function ng](hyp:ng), [target size function nk](hyp:nk), [actual target functional target](hyp:target), [law-indexed regression L2 classes gc](hyp:gc), and [law-pair-indexed auxiliary L2 classes ac](hyp:ac), [one jointly selected tuple d₀,d₁,e₀,e₁,dc and positive ct satisfies the coupled clauses: the first four directions have finite size and individually feasible local joint paths; regression along d₀ and auxiliary along e₀ preserve their statistical L2 classes for every |t|≤ct; both centered-modulation two-step rectangles share ct; both mixed target curvatures are nonzero; and dc is finite, jointly feasible and has nonzero first target derivative. The optional five-direction modulation and nonzero diagonal-curvature clauses are not required, because both flags are fixed to false](goal). -/
def MainDirectionsExistLaw
    {A B V : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace V]
    (ma : Measure A) (mb : Measure B) (mv : Measure V)
    (slices : Set (B × V → ℝ))
    (models : Set (ProbabilityMeasure ((A × B) × V) × ProbabilityMeasure (A × B)))
    (P : ProbabilityMeasure ((A × B) × V)) (Q : ProbabilityMeasure (A × B))
    (ps : ProbabilityMeasure ((A × B) × V) → (A × B) × V → ℝ)
    (qs : ProbabilityMeasure (A × B) → A × B → ℝ)
    (pa : (A × B) × V → ℝ) (qa : A × B → ℝ)
    (ng : SignedMeasure ((A × B) × V) → ℝ≥0∞)
    (nk : SignedMeasure (A × B) → ℝ≥0∞)
    (target : ProbabilityMeasure ((A × B) × V) → ProbabilityMeasure (A × B) → ℝ)
    (gc : ProbabilityMeasure ((A × B) × V) → Lp ℝ 2 (ma.prod mb))
    (ac : ProbabilityMeasure ((A × B) × V) → ProbabilityMeasure (A × B) → Lp ℝ 2 (ma.prod mb)) : Prop :=
  Assumptions.MainDirectionsWithLaw ma mb mv slices models P Q ps qs pa qa ng nk target gc ac false false

/-- [The full affine and nonaffine overview branches each retain their original lower-rate quantifiers and the complete universal upper assertion, using the approved statistical L2 main-direction witnesses](goal). -/
def Pin51Law : Prop :=
  ((∀ (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat))
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Assumptions.LinearRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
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
    (h_directions : Assumptions.MainDirectionsWithLaw μ₁ μ₂ μW M model Phat Qhat p q
      (p Phat) (q Qhat) normG normK χ γClass αClass true false)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_affine : Assumptions.MixedBiasAffineScore ρ)
    (h_score : ∀ PQ ∈ model, Definitions.ScoreMoment PQ.1 γ ρ),
∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainMixedBiasToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)))
              ∧ OverviewUpperStatement (Z₁ × Z₂) W) ∧
  ((∀ (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat))
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Assumptions.LinearRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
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
    (h_directions : Assumptions.MainDirectionsWithLaw μ₁ μ₂ μW M model Phat Qhat p q
      (p Phat) (q Qhat) normG normK χ γClass αClass true true)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin),
∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)))
              ∧ OverviewUpperStatement (Z₁ × Z₂) W)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint pin51Law_verified in SourceReadingComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [Both complete overview branches follow from the existing proved law-indexed overview, without assuming the overview reading as a hypothesis](goal). -/
theorem pin51Law_verified : Pin51Law (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) := by
  exact Theorem1Law (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ)

end Papers.GeneralFunctional.SourceLawReadings



universe u v

namespace Papers.GeneralFunctional.CanonicalSourceCarrierAliases

/-- [The Pin38 carrier is exactly the existing existential LOD overlap predicate, preserving all arguments and universe polymorphism](goal). -/
-- @node: ass:pin-38
abbrev LodOverlapExistsPin38 :=
  @Papers.GeneralFunctional.ExampleWitnessComponents.LodOverlapExists.{u}

/-- [The Pin13 carrier is exactly the existing conditional-score derivative existence and almost-everywhere nonvanishing predicate, preserving all arguments and universe polymorphism](goal). -/
abbrev ScoreDerivativeNonzeroPin13 :=
  @Papers.GeneralFunctional.Assumptions.ScoreDerivativeNonzero.{u, v}

end Papers.GeneralFunctional.CanonicalSourceCarrierAliases


