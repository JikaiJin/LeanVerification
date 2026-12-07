import Mathlib.MeasureTheory.Measure.Count
import Papers.GeneralFunctional.Helpers.PLMModel
import Papers.GeneralFunctional.Helpers.ConcreteModels
import Papers.GeneralFunctional.CompactUniformReferenceComponents
import Causalean.Stat.Minimax.SharpHellinger
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Papers.GeneralFunctional.ApeBoundedApplicationComponents
import Papers.GeneralFunctional.Case1RiskComponents
import Papers.GeneralFunctional.HypercubeMGFComponents



open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.ExperimentReferenceRepairs

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- For [a two-law target](hyp:χ), [sample count including zero](hyp:n), [quantile level](hyp:ξ), and [candidate law pairs](hyp:classOfLaws), [the two-sample quantile minimax value uses the unchanged independent IID experiment, extended to every sample count](goal). -/
noncomputable def twoSampleQuantileRisk
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (n : ℕ) (ξ : ℝ)
    (classOfLaws : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z)) : ℝ≥0∞ :=
  Causalean.Stat.minimaxValueENNRealOfReal
    (fun (f : {f : JointSample Z W n → ℝ // Measurable f}) (PQ : classOfLaws) =>
      absoluteErrorQuantile (jointSampleLaw PQ.val.1 PQ.val.2 n) f.val
        (χ PQ.val.1 PQ.val.2) ξ)

/-- For [a target](hyp:χ), [sample count](hyp:n), [quantile level](hyp:ξ), and [law-pair class](hyp:classOfLaws), [the original one-sample experiment has only n IID training observations while retaining the same pair-indexed targets and candidate class](goal). -/
noncomputable def oneSamplePairQuantileRisk
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (n : ℕ) (ξ : ℝ)
    (classOfLaws : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z)) : ℝ≥0∞ :=
  ⨅ f : {f : (Fin n → Z × W) → ℝ // Measurable f},
    ⨆ PQ : classOfLaws, ENNReal.ofReal (absoluteErrorQuantile
      (Measure.pi (fun _ : Fin n => (PQ.val.1 : Measure (Z × W)))) f.val
      (χ PQ.val.1 PQ.val.2) ξ)

/-- For [training and target laws](hyp:P,Q), [sample count](hyp:n), [an estimator](hyp:f) with [measurability](hyp:hf), [target value](hyp:τ), and [threshold](hyp:t), [ignoring the extra sample preserves the complete absolute-error CDF exactly](goal). -/
lemma ignore_extra_cdf
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z) (n : ℕ)
    (f : (Fin n → Z × W) → ℝ) (hf : Measurable f) (τ t : ℝ) :
    (jointSampleLaw P Q n).real {s | |f s.1 - τ| ≤ t} =
      (Measure.pi (fun _ : Fin n => (P : Measure (Z × W)))).real
        {s | |f s - τ| ≤ t} := by
  have hm : MeasurableSet {s : Fin n → Z × W | |f s - τ| ≤ t} :=
    measurableSet_le (continuous_abs.measurable.comp (hf.sub measurable_const)) measurable_const
  have hp := measurePreserving_fst
    (μ := Measure.pi (fun _ : Fin n => (P : Measure (Z × W))))
    (ν := Measure.pi (fun _ : Fin n => (Q : Measure Z)))
  have heq := congrArg
    (fun μ : Measure (Fin n → Z × W) => μ {s | |f s - τ| ≤ t}) hp.map_eq
  rw [Measure.map_apply measurable_fst hm] at heq
  change ((jointSampleLaw P Q n) {s | |f s.1 - τ| ≤ t}).toReal =
    ((Measure.pi (fun _ : Fin n => (P : Measure (Z × W)))) {s | |f s - τ| ≤ t}).toReal
  exact congrArg ENNReal.toReal heq

/-- For [the two laws](hyp:P,Q), [sample count](hyp:n), [one-sample estimator](hyp:f) with [measurability](hyp:hf), [target](hyp:τ), and [level](hyp:ξ), [ignoring the independent extra sample preserves the exact lower quantile, including atoms and zero samples](goal). -/
lemma ignore_extra_quantile
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z) (n : ℕ)
    (f : (Fin n → Z × W) → ℝ) (hf : Measurable f) (τ ξ : ℝ) :
    absoluteErrorQuantile (jointSampleLaw P Q n) (fun s => f s.1) τ ξ =
      absoluteErrorQuantile (Measure.pi (fun _ : Fin n => (P : Measure (Z × W)))) f τ ξ := by
  unfold absoluteErrorQuantile
  have hcdf : (fun t => (jointSampleLaw P Q n).real {s | |f s.1 - τ| ≤ t}) =
      (fun t => (Measure.pi (fun _ : Fin n => (P : Measure (Z × W)))).real
        {s | |f s - τ| ≤ t}) := by
    funext t
    exact ignore_extra_cdf P Q n f hf τ t
  rw [hcdf]

/-- For [the target](hyp:χ), [sample count](hyp:n), [quantile level](hyp:ξ), and [the unchanged law-pair class](hyp:classOfLaws), [the independent two-sample minimax quantile risk is at most the one-sample risk with constant one and no change of level or sample count](goal). -/
theorem two_sample_quantile_le_one_sample
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (n : ℕ) (ξ : ℝ)
    (classOfLaws : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z)) :
    twoSampleQuantileRisk χ n ξ classOfLaws ≤
      oneSamplePairQuantileRisk χ n ξ classOfLaws := by
  apply le_iInf
  intro f
  let g : {g : JointSample Z W n → ℝ // Measurable g} :=
    ⟨fun s => f.val s.1, f.property.comp measurable_fst⟩
  have hRisk : twoSampleQuantileRisk χ n ξ classOfLaws ≤
      ⨆ PQ : classOfLaws, ENNReal.ofReal (absoluteErrorQuantile
        (jointSampleLaw PQ.val.1 PQ.val.2 n) g.val (χ PQ.val.1 PQ.val.2) ξ) :=
    iInf_le _ g
  apply hRisk.trans_eq
  apply iSup_congr
  intro PQ
  exact congrArg ENNReal.ofReal
    (ignore_extra_quantile PQ.val.1 PQ.val.2 n f.val f.property
      (χ PQ.val.1 PQ.val.2) ξ)

/-- For [a target](hyp:χ), [a positive sample count](hyp:n,hn), [a level in (0,1)](hyp:ξ,hξ), and [candidate pairs](hyp:classOfLaws), [the all-count experiment agrees exactly with the existing canonical positive-count risk](goal). -/
lemma two_sample_eq_canonical
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (n : ℕ) (hn : 0 < n) (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1)
    (classOfLaws : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z)) :
    twoSampleQuantileRisk χ n ξ classOfLaws =
      Definitions.CsMinimaxRisk χ n hn ξ hξ classOfLaws := rfl

/-- For [the target](hyp:χ), [sample count](hyp:n), [level](hyp:ξ), and [training-law class](hyp:laws), [the pair-indexed one-sample risk on the actual no-shift graph is bounded by the existing law-indexed one-sample risk with exactly the same target](goal). -/
lemma one_sample_no_shift_le_existing
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (n : ℕ) (ξ : ℝ) (laws : Set (ProbabilityMeasure (Z × W))) :
    oneSamplePairQuantileRisk χ n ξ (noShiftLocalModel laws) ≤
      singleSampleQuantileRisk (fun P => χ P (trainingMarginal P)) n ξ laws := by
  unfold oneSamplePairQuantileRisk singleSampleQuantileRisk
  apply iInf_mono
  intro f
  apply iSup_le
  intro PQ
  have hm : PQ.val.1 ∈ laws ∧ PQ.val.2 = trainingMarginal PQ.val.1 := PQ.property
  let P : laws := ⟨PQ.val.1, hm.1⟩
  rw [hm.2]
  exact le_iSup (fun R : laws => ENNReal.ofReal (absoluteErrorQuantile
    (Measure.pi (fun _ : Fin n => (R.val : Measure (Z × W)))) f.val
    (χ R.val (trainingMarginal R.val)) ξ)) P

/-- For [the exact target](hyp:χ), [sample count](hyp:n), [level](hyp:ξ) in [the original range](hyp:hξ), and [the original training-law class](hyp:laws), [the canonical no-shift two-sample risk is no larger than the original one-sample quantile risk, with no factor or level change](goal). At zero, csRiskAt retains its existing zero convention. -/
theorem cs_no_shift_le_one_sample
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1)
    (laws : Set (ProbabilityMeasure (Z × W))) :
    csRiskAt χ ξ hξ n (noShiftLocalModel laws) ≤
      singleSampleQuantileRisk (fun P => χ P (trainingMarginal P)) n ξ laws := by
  by_cases hn : 0 < n
  · rw [csRiskAt, dif_pos hn]
    rw [← two_sample_eq_canonical χ n hn ξ hξ]
    exact (two_sample_quantile_le_one_sample χ n ξ (noShiftLocalModel laws)).trans
      (one_sample_no_shift_le_existing χ n ξ laws)
  · rw [csRiskAt, dif_neg hn]
    exact bot_le

-- keep: Currently unused saved-checkpoint/API compatibility endpoint no_shift_lower_bound_transfer in AlignmentV2ExperimentReferences; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the exact target](hyp:χ), [sample count](hyp:n), [level and its range](hyp:ξ,hξ), [the original training-law class](hyp:laws), and [any lower-bound value](hyp:L) with [the actual two-sample lower bound](hyp:hLower), [the identical lower bound transfers to the original one-sample quantile experiment](goal). -/
lemma no_shift_lower_bound_transfer
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1)
    (laws : Set (ProbabilityMeasure (Z × W))) (L : ℝ≥0∞)
    (hLower : L ≤ csRiskAt χ ξ hξ n (noShiftLocalModel laws)) :
    L ≤ singleSampleQuantileRisk (fun P => χ P (trainingMarginal P)) n ξ laws :=
  hLower.trans (cs_no_shift_le_one_sample χ n ξ hξ laws)

/-- For [the training law](hyp:P) and [signed training direction](hyp:G), [the no-shift source object](goal) carries the actual marginal law/direction and the proved constant-one experiment comparison for every original no-shift class. It assumes no risk comparison. -/
structure NoShiftSourceBinding (P : ProbabilityMeasure (Z × W)) (G : SignedMeasure (Z × W)) where
  targetLaw : ProbabilityMeasure Z
  targetDirection : SignedMeasure Z
  targetLaw_eq : targetLaw = trainingMarginal P
  targetDirection_eq : targetDirection = G.map Prod.fst
  experiment_comparison : ∀ (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1) (laws : Set (ProbabilityMeasure (Z × W))),
    csRiskAt χ ξ hξ n (noShiftLocalModel laws) ≤
      singleSampleQuantileRisk (fun R => χ R (trainingMarginal R)) n ξ laws

/-- For [the actual training law](hyp:P) and [signed direction](hyp:G), [the no-shift construction returns Q=PZ and K=GZ together with the proved comparison between the exact two-sample and original one-sample quantile experiments](goal). -/
-- @node: def:examples-no-shift-convention
noncomputable def SourceExamplesNoShiftConvention
    (P : ProbabilityMeasure (Z × W)) (G : SignedMeasure (Z × W)) :
    NoShiftSourceBinding P G where
  targetLaw := trainingMarginal P
  targetDirection := G.map Prod.fst
  targetLaw_eq := rfl
  targetDirection_eq := rfl
  experiment_comparison := cs_no_shift_le_one_sample

/-- For [a literal compact covariate support](hyp:S) and [its probability reference](hyp:μX) satisfying [the uniform-reference condition](hyp:_hreference), [the complete reference tuple retains both existing products and adds continuous-continuous and binary-continuous treatment/response geometries](goal). Binary coordinates remain counting measures, not normalized binary probability measures. -/
-- @node: def:examples-reference-measures
noncomputable def SourceAllExamplesReferenceMeasures {K : ℕ} (S : Set (Fin K → ℝ))
    (μX : ProbabilityMeasure S)
    (_hreference : CompactUniformReferenceComponents.CompactUniformReference S (μX : Measure S)) :=
  (Definitions.ExamplesReferenceMeasures μX,
    (((μX : Measure S).prod intervalReference).prod intervalReference),
    (((μX : Measure S).prod (Measure.count : Measure Bool)).prod intervalReference))

-- keep: Currently unused saved-checkpoint/API compatibility endpoint reference_old_pair_preserved in AlignmentV2ExperimentReferences; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [literal support](hyp:S), [uniform covariate probability](hyp:μX), and [its source certificate](hyp:hreference), [the original continuous-binary and binary-binary references are preserved exactly](goal). -/
lemma reference_old_pair_preserved {K : ℕ} (S : Set (Fin K → ℝ))
    (μX : ProbabilityMeasure S)
    (hreference : CompactUniformReferenceComponents.CompactUniformReference S (μX : Measure S)) :
    (SourceAllExamplesReferenceMeasures S μX hreference).1 =
      Definitions.ExamplesReferenceMeasures μX := rfl

-- keep: Currently unused saved-checkpoint/API compatibility endpoint reference_eqd_preserved in AlignmentV2ExperimentReferences; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the source support](hyp:S), [its probability reference](hyp:μX), and [uniformity](hyp:hreference), [the continuous-response EQD product is exactly covariate reference times two interval references](goal). -/
lemma reference_eqd_preserved {K : ℕ} (S : Set (Fin K → ℝ))
    (μX : ProbabilityMeasure S)
    (hreference : CompactUniformReferenceComponents.CompactUniformReference S (μX : Measure S)) :
    (SourceAllExamplesReferenceMeasures S μX hreference).2.1 =
      (((μX : Measure S).prod intervalReference).prod intervalReference) := rfl

/-- [The continuous scalar reference has mass one, while the binary counting reference has mass two](goal); binary normalization is never changed. -/
lemma scalar_reference_masses :
    intervalReference Set.univ = 1 ∧ (Measure.count : Measure Bool) Set.univ = 2 := by
  constructor
  · simp [intervalReference]
  · calc
      (Measure.count : Measure Bool) Set.univ =
          (Measure.count : Measure Bool) (↑(Finset.univ : Finset Bool) : Set Bool) := by rw [Finset.coe_univ]
      _ = ((Finset.univ : Finset Bool).card : ℝ≥0∞) := Measure.count_apply_finset _
      _ = 2 := by norm_num

/-- For [two finite reference measures](hyp:μ,ν), [the total product mass is the product of the coordinate masses](goal). -/
lemma reference_product_mass {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SigmaFinite μ] [SigmaFinite ν] :
    (μ.prod ν) Set.univ = μ Set.univ * ν Set.univ := by
  rw [← Set.univ_prod_univ, Measure.prod_prod]

/-- For [the literal covariate support](hyp:S), [its probability reference](hyp:μX), and [the source uniformity certificate](hyp:hreference), [the four products have masses one for continuous-continuous, two for each mixed geometry, and four for binary-binary](goal). Counting measure on Bool is never renormalized. -/
lemma complete_reference_masses {K : ℕ} (S : Set (Fin K → ℝ))
    (μX : ProbabilityMeasure S)
    (hreference : CompactUniformReferenceComponents.CompactUniformReference S (μX : Measure S)) :
    let refs := SourceAllExamplesReferenceMeasures S μX hreference
    refs.2.1 Set.univ = 1 ∧ refs.1.1 Set.univ = 2 ∧
      refs.2.2 Set.univ = 2 ∧ refs.1.2 Set.univ = 4 := by
  let : IsProbabilityMeasure intervalReference := ⟨scalar_reference_masses.1⟩
  simp only [SourceAllExamplesReferenceMeasures, Definitions.ExamplesReferenceMeasures,
    reference_product_mass, measure_univ, scalar_reference_masses.2]
  norm_num

end Papers.GeneralFunctional.ExperimentReferenceRepairs


section Current10SymbolAppend
set_option autoImplicit true
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.SymbolDomainRepairs

-- keep: Currently unused saved-checkpoint/API compatibility endpoint policy_maps_interval in AlignmentV2ExperimentReferences; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the policy](hyp:τ), [its derivative bounds](hyp:lower,upper) and [the original interval-bijection regularity](hyp:h), [the policy maps every admitted treatment back into the closed unit interval](goal). -/
-- @realizes \tau(interval preservation supplied by the original policy regularity)
lemma policy_maps_interval {τ : ℝ → ℝ} {lower upper : ℝ}
    (h : Assumptions.ApePolicyRegularity τ lower upper) :
    Set.MapsTo τ (Set.Icc 0 1) (Set.Icc 0 1) := h.2.1.1

/-- For [the scalar function](hyp:f), [integration under the interval reference equals the ordinary integral from zero to one](goal). -/
lemma interval_integral_eq_reference (f : ℝ → ℝ) :
    (∫ d in (0 : ℝ)..1, f d) = ∫ d, f d ∂intervalReference := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact integral_Icc_eq_integral_Ioc.symm

/-- For [a scalar treatment density](hyp:f), [the interval-density condition requires measurability, nonnegativity almost everywhere, integrability, and unit mass under the fixed interval reference](goal). -/
def IntervalConditionalDensity (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∀ᵐ d ∂intervalReference, 0 ≤ f d) ∧
    Integrable f intervalReference ∧ (∫ d, f d ∂intervalReference) = 1

/-- For [the joint density](hyp:p), [a fixed covariate](hyp:x), [the policy and its derivative bounds](hyp:τ,lower,upper), and [the original policy regularity](hyp:hτ), assume [measurable and integrable treatment mass](hyp:hm,hi), [its almost-everywhere nonnegativity](hyp:hn) and [strictly positive section mass](hyp:hM). Then [the unchanged inverse-Jacobian formula using the policy's actual inverse is a normalized conditional interval density](goal). -/
-- @realizes p_\tau(normalized conditional density on every admitted candidate section)
lemma transported_conditional_density_of_section {X : Type*}
    (p : (X × ℝ) × Bool → ℝ) (x : X) {τ : ℝ → ℝ} {lower upper : ℝ}
    (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (hm : Measurable (continuousMass p x))
    (hi : Integrable (continuousMass p x) intervalReference)
    (hn : ∀ᵐ d ∂intervalReference, 0 ≤ continuousMass p x d)
    (hM : 0 < ∫ d, continuousMass p x d ∂intervalReference) :
    IntervalConditionalDensity
      (transportedConditionalDensity p τ (policyInverse τ) x) := by
  let M := ∫ d, continuousMass p x d ∂intervalReference
  have hM0 : M ≠ 0 := ne_of_gt hM
  have hformula : transportedConditionalDensity p τ (policyInverse τ) x =
      fun d => (continuousMass p x (policyInverse τ d) / M) /
        |derivWithin τ (Set.Icc 0 1) (policyInverse τ d)| := by
    funext d
    simp only [transportedConditionalDensity, interval_integral_eq_reference]
    simp [M, div_div, mul_comm]
  rw [hformula]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((hm.comp (ApeBoundedApplication.Policy.inverse_measurable hτ)).div_const M).div
      ((ApeBoundedApplication.PopulationTransport.absolute_derivative_measurable hτ).comp
        (ApeBoundedApplication.Policy.inverse_measurable hτ))
  · filter_upwards [(ApeBoundedApplication.PopulationTransport.inverse_quasiMeasurePreserving hτ).ae hn]
      with d hd
    exact div_nonneg (div_nonneg hd hM.le) (abs_nonneg _)
  · have ht := (ApeBoundedApplication.Policy.policy_transport_integrability hτ
        (fun _ => 1) (fun d => continuousMass p x d / M)).mpr
        (by simpa only [one_mul, IntegrableOn, intervalReference] using hi.div_const M)
    simpa only [one_mul, IntegrableOn, intervalReference] using ht
  · have ht := ApeBoundedApplication.Policy.policy_transport_integral hτ
        (fun _ => 1) (fun d => continuousMass p x d / M)
    have hnorm : (∫ d, continuousMass p x d / M ∂intervalReference) = 1 := by
      rw [integral_div]
      exact div_self hM0
    have htrans : (∫ d, (continuousMass p x (policyInverse τ d) / M) /
        |derivWithin τ (Set.Icc 0 1) (policyInverse τ d)| ∂intervalReference) =
        ∫ d, continuousMass p x d / M ∂intervalReference := by
      simpa only [one_mul, intervalReference] using ht.symm
    exact htrans.trans hnorm

-- keep: Currently unused saved-checkpoint/API compatibility endpoint transported_conditional_density_pairing in AlignmentV2ExperimentReferences; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the joint density](hyp:p), [a fixed covariate](hyp:x), [a scalar test function](hyp:g), [the policy and derivative bounds](hyp:τ,lower,upper), and [the original policy regularity](hyp:hτ), [integration of the test function at the transformed treatment under the normalized original section equals integration against the unchanged inverse-Jacobian conditional-density formula](goal). Together with the normalized-density theorem, this identifies the actual transported conditional law. -/
-- @realizes p_\tau(the exact test-function transport identity for the source formula)
lemma transported_conditional_density_pairing {X : Type*}
    (p : (X × ℝ) × Bool → ℝ) (x : X) (g : ℝ → ℝ)
    {τ : ℝ → ℝ} {lower upper : ℝ}
    (hτ : Assumptions.ApePolicyRegularity τ lower upper) :
    (∫ d in Set.Icc (0 : ℝ) 1, g (τ d) *
      (continuousMass p x d / (∫ u in (0 : ℝ)..1, continuousMass p x u))) =
      ∫ d in Set.Icc (0 : ℝ) 1, g d *
        transportedConditionalDensity p τ (policyInverse τ) x d := by
  simpa [transportedConditionalDensity, div_div, mul_comm, mul_left_comm] using
    ApeBoundedApplication.Policy.policy_transport_integral hτ g
      (fun d => continuousMass p x d / (∫ u in (0 : ℝ)..1, continuousMass p x u))

-- keep: Currently unused saved-checkpoint/API compatibility endpoint transported_conditional_density_of_candidate in AlignmentV2ExperimentReferences; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the covariate reference](hyp:μX), [a represented candidate law and its density](hyp:P,p,hp), and [the positive source lower bound and upper parameter](hyp:l,u,hl), assume [the source candidate box almost everywhere](hyp:hb) and [the original policy regularity](hyp:hτ). Then [the unchanged transported formula defines a conditional probability density for almost every covariate section](goal). No exceptional section version is required pointwise. -/
lemma transported_conditional_density_of_candidate {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (p : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p)
    (l u : ℝ) (hl : 0 < l)
    (hb : ∀ᵐ o ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u)
    {τ : ℝ → ℝ} {lower upper : ℝ}
    (hτ : Assumptions.ApePolicyRegularity τ lower upper) :
    ∀ᵐ x ∂μX, IntervalConditionalDensity
      (transportedConditionalDensity p τ (policyInverse τ) x) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  have hbounds := Measure.ae_ae_of_ae_prod
    (ApeBoundedApplication.PopulationTransport.continuous_mass_bounds μX p l u hb)
  filter_upwards [hbounds] with x hx
  have hm : Measurable (continuousMass p x) := by
    exact (hp.1.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)).add
      (hp.1.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const))
  have hn : ∀ᵐ d ∂intervalReference, 0 ≤ continuousMass p x d :=
    hx.mono fun d hd => hl.le.trans hd.1
  have hi : Integrable (continuousMass p x) intervalReference :=
    (integrable_const (4 * u)).mono' hm.aestronglyMeasurable
      (hx.mono fun d hd => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hl.le.trans hd.1)]
        exact hd.2)
  have hlow := integral_mono_ae (integrable_const l) hi (hx.mono fun d hd => hd.1)
  have hc : (∫ _d : ℝ, l ∂intervalReference) = l := by simp [intervalReference]
  rw [hc] at hlow
  exact transported_conditional_density_of_section p x hτ hm hi hn (hl.trans_le hlow)

/-- For [an arbitrary dominating measure](hyp:μ), [a probability law](hyp:P) and [its nonnegative measurable density representative](hyp:p,hp), [the density is integrable and has unit integral](goal). Normalization is derived from the represented probability law. -/
lemma probability_density_normalized {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : ProbabilityMeasure Ω) (p : Ω → ℝ)
    (hp : DensityRepresentative μ P p) :
    Integrable p μ ∧ (∫ x, p x ∂μ) = 1 := by
  have hmass : (∫⁻ x, ENNReal.ofReal (p x) ∂μ) = 1 := by
    have h := congrArg (fun ν : Measure Ω => ν Set.univ) hp.2.2
    simpa [withDensity_apply _ MeasurableSet.univ] using h
  have hn : 0 ≤ᵐ[μ] p := Filter.Eventually.of_forall hp.2.1
  refine ⟨⟨hp.1.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩, ?_⟩
  · rw [hmass]; exact ENNReal.one_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hn hp.1.aestronglyMeasurable, hmass]; simp

/-- For [a common dominating reference](hyp:μ), [two probability laws](hyp:P,Q), and [their original nonnegative density representatives](hyp:p,q,hp,hq), [the existing unhalved squared Hellinger formula lies between zero and two](goal). -/
-- @realizes H^2(range certified for the original pair of represented probability laws)
lemma hellinger_probability_range {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P Q : ProbabilityMeasure Ω) (p q : Ω → ℝ)
    (hp : DensityRepresentative μ P p) (hq : DensityRepresentative μ Q q) :
    0 ≤ Definitions.HellingerDistance μ p q ∧ Definitions.HellingerDistance μ p q ≤ 2 := by
  obtain ⟨hpi,hp1⟩ := probability_density_normalized μ P p hp
  obtain ⟨hqi,hq1⟩ := probability_density_normalized μ Q q hq
  exact Causalean.Stat.Minimax.hellingerSqDensity_bounds μ p q hpi hqi hp.2.1 hq.2.1 hp1 hq1

-- keep: Currently unused saved-checkpoint/API compatibility endpoint maximum_cell_probability_range in AlignmentV2ExperimentReferences; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the population references and laws](hyp:μ,P,Q), [the two density families](hyp:p,q), [the source cells](hyp:B), [sample counts](hyp:n), [positive population and cell counts](hyp:hS,hm), and [the original strict cell-probability condition](hyp:hcell), [the unchanged finite maximum of baseline cell probabilities is strictly between zero and one](goal). Empty samples are retained. -/
-- @realizes p_{\max}(strict range derived from the original cell-probability assumptions)
lemma maximum_cell_probability_range {S m : ℕ} {Ω : Fin S → Type*}
    {Λ : Fin m → Type*} [∀ s, MeasurableSpace (Ω s)] [∀ j, MeasurableSpace (Λ j)]
    (μ : ∀ s, Measure (Ω s)) (P : ∀ s, ProbabilityMeasure (Ω s))
    (Q : (∀ j, Λ j) → ∀ s, ProbabilityMeasure (Ω s))
    (p : ∀ s, Ω s → ℝ) (q : (∀ j, Λ j) → ∀ s, Ω s → ℝ)
    (B : ∀ s, Fin m → Set (Ω s)) (n : Fin S → ℕ) (hS : 0 < S) (hm : 0 < m)
    (hcell : Assumptions.HypercubeCellProbabilities P Q B) :
    0 < (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).2.1 ∧
      (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).2.1 < 1 := by
  classical
  let : Nonempty (Fin S) := ⟨⟨0,hS⟩⟩
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  refine ⟨((hcell ⟨0,hS⟩ ⟨0,hm⟩).1).trans_le
    ((HypercubeMGFComponents.source_cell_mass_bounds μ P Q p q B n hS hm hcell).2 _ _), ?_⟩
  change (⨆ s, ⨆ j, (P s : Measure (Ω s)).real (B s j)) < 1
  obtain ⟨s,hs⟩ := exists_eq_ciSup_of_finite
    (f := fun s : Fin S => ⨆ j : Fin m, (P s : Measure (Ω s)).real (B s j))
  obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite
    (f := fun j : Fin m => (P s : Measure (Ω s)).real (B s j))
  rw [← hs, ← hj]
  exact (hcell s j).2.1

/-- For [the two nonnegative radii](hyp:εγ,εα) and [the strict Case2 inequality at the current sample index](hyp:horder), [the regression radius is strictly positive](goal). No sequence-wide order or condition on a different sample index is imposed. -/
lemma case2_regression_radius_pos (εγ εα : ℝ≥0)
    (horder : εα < εγ) : 0 < (εγ : ℝ) := by
  exact lt_of_le_of_lt (show (0 : ℝ) ≤ (εα : ℝ) from εα.coe_nonneg)
    (show (εα : ℝ) < (εγ : ℝ) from horder)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint case2_step_and_cap_positive in AlignmentV2ExperimentReferences; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the two current nonnegative radii and their strict Case2 comparison](hyp:εγ,εα,horder), [the positive regularity parameters](hyp:r,ct,L₁,L₂,Lχ₂,Lχ₃,hreg), and [the actual positive caller cap](hyp:t₀,ht₀), [the existing minimum-form Case2 step and its same fixed cap are strictly positive](goal). Other sample indices and generic zero-radius formulas remain unrestricted. -/
-- @realizes t_N(positivity in the actual Case2 branch at the current sample index)
-- @realizes t_0(the same positive caller cap in that branch)
lemma case2_step_and_cap_positive (εγ εα : ℝ≥0) (horder : εα < εγ)
    (r ct L₁ L₂ Lχ₂ Lχ₃ : ℝ)
    (hreg : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (t₀ : ℝ) (ht₀ : 0 < t₀) :
    0 < min ((εγ : ℝ)/(8*(L₁+L₂+1))) t₀ ∧ 0 < t₀ := by
  have hL₁ : 0 < L₁ := hreg.2.2.1
  have hL₂ : 0 < L₂ := hreg.2.2.2.1
  refine ⟨lt_min (div_pos (case2_regression_radius_pos εγ εα horder) ?_) ht₀, ht₀⟩
  positivity
end Papers.GeneralFunctional.SymbolDomainRepairs

end Current10SymbolAppend
