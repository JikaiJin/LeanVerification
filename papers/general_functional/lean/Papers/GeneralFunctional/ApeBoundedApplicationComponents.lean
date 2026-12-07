module

public import Papers.GeneralFunctional.Helpers.ConcreteModels
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Papers.GeneralFunctional.WadTargetHessianComponents
public import Papers.GeneralFunctional.DsRawDirectionComponents
public import Papers.GeneralFunctional.DsFlatFeasibilityComponents
public import Papers.GeneralFunctional.DsLiftedFeasibilityComponents
public import Papers.GeneralFunctional.DsMainDirectionComponents
public import Papers.GeneralFunctional.AttRateTransportComponents

/-! Support for the proposed bounded APE presentation; staged and unapplied. -/
public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.ApeBoundedApplication.Policy

/-- Assume [membership `d ∈ Set.Icc 0 1`](hyp:hd). Then [The source bijection makes the actual chosen inverse an interval preimage](goal).

In notation: `policyInverse τ d ∈ Set.Icc 0 1 ∧ τ (policyInverse τ d) = d`. -/
lemma inverse_spec {τ : ℝ → ℝ} {lower upper : ℝ}
    (h : Assumptions.ApePolicyRegularity τ lower upper)
    {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    policyInverse τ d ∈ Set.Icc (0 : ℝ) 1 ∧ τ (policyInverse τ d) = d := by
  classical
  have hex : ∃ t ∈ Set.Icc (0 : ℝ) 1, τ t = d := h.2.1.2.2 hd
  simpa only [policyInverse, dif_pos hex] using Classical.choose_spec hex

/-- Assume [`d` belongs to `Set.Icc (0 : ℝ) 1`](hyp:hd). Then [Injectivity identifies the chosen inverse at every original dose, including endpoints](goal). -/
lemma inverse_policy {τ : ℝ → ℝ} {lower upper : ℝ}
    (h : Assumptions.ApePolicyRegularity τ lower upper)
    {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) : policyInverse τ (τ d) = d := by
  have hi := inverse_spec h (h.2.1.1 hd)
  exact h.2.1.2.1 hi.1 hd hi.2

/-- [Both inverse identities in the original T11 conclusion follow from its policy premise](goal). -/
lemma original_inverse_conjunct {τ : ℝ → ℝ} {lower upper : ℝ}
    (h : Assumptions.ApePolicyRegularity τ lower upper) :
    ∀ d ∈ Set.Icc (0 : ℝ) 1, τ (policyInverse τ d) = d ∧
      policyInverse τ (τ d) = d := by
  intro d hd
  exact ⟨(inverse_spec h hd).2, inverse_policy h hd⟩

/-- With [`d` lying outside `Icc 0 1`](hyp:hd), [The selected inverse uses its existing zero branch outside the policy range](goal). -/
lemma inverse_outside {τ : ℝ → ℝ} {lower upper : ℝ}
    (h : Assumptions.ApePolicyRegularity τ lower upper)
    {d : ℝ} (hd : d ∉ Set.Icc (0 : ℝ) 1) : policyInverse τ d = 0 := by
  classical
  have hn : ¬ ∃ t ∈ Set.Icc (0 : ℝ) 1, τ t = d := by
    rintro ⟨t, ht, rfl⟩
    exact hd (h.2.1.1 ht)
  simp only [policyInverse, dif_neg hn]

/-- [A continuous bijection on the compact interval gives continuity of this exact inverse](goal). -/
lemma inverse_continuousOn {τ : ℝ → ℝ} {lower upper : ℝ}
    (h : Assumptions.ApePolicyRegularity τ lower upper) :
    ContinuousOn (policyInverse τ) (Set.Icc (0 : ℝ) 1) := by
  let e : Set.Icc (0 : ℝ) 1 ≃ Set.Icc (0 : ℝ) 1 :=
    { toFun := fun d => ⟨τ d, h.2.1.1 d.property⟩
      invFun := fun d => ⟨policyInverse τ d, (inverse_spec h d.property).1⟩
      left_inv := fun d => Subtype.ext (inverse_policy h d.property)
      right_inv := fun d => Subtype.ext (inverse_spec h d.property).2 }
  have hc : Continuous e := h.1.continuousOn.domRestrict.subtype_mk _
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp hc.continuous_symm_of_equiv_compact_to_t2

/-- [The actual total inverse remains measurable despite its separate outside-interval branch](goal). -/
lemma inverse_measurable {τ : ℝ → ℝ} {lower upper : ℝ}
    (h : Assumptions.ApePolicyRegularity τ lower upper) : Measurable (policyInverse τ) := by
  classical
  have hm := (inverse_continuousOn h).measurable_piecewise
    (f := policyInverse τ) (g := fun _ => (0 : ℝ)) continuousOn_const
    isClosed_Icc.measurableSet
  convert hm using 1
  ext d
  by_cases hd : d ∈ Set.Icc (0 : ℝ) 1
  · simp [Set.piecewise, hd]
  · simp [Set.piecewise, hd, inverse_outside h hd]

/-- Assume [membership `d ∈ Set.Icc 0 1`](hyp:hd). Then [The original derivative bounds apply at the actual inverse argument](goal).

In notation: `lower ≤ |derivWithin τ (Set.Icc 0 1) (policyInverse τ d)| ∧ |derivWithin τ (Set.Icc 0 1) (policyInverse τ d)| ≤ upper`. -/
lemma inverse_jacobian_bounds {τ : ℝ → ℝ} {lower upper : ℝ}
    (h : Assumptions.ApePolicyRegularity τ lower upper)
    {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    lower ≤ |derivWithin τ (Set.Icc 0 1) (policyInverse τ d)| ∧
      |derivWithin τ (Set.Icc 0 1) (policyInverse τ d)| ≤ upper := by
  exact h.2.2.2.2 _ (inverse_spec h hd).1

/-- Assume [membership or inclusion `d ∈ Set.Icc (0 : ℝ) 1`](hyp:hd). Then [Every inverse-policy Jacobian is strictly positive under the existing source premise](goal).

The conclusion in notation is `0 < |derivWithin τ (Set.Icc 0 1) (policyInverse τ d)|`. -/
lemma inverse_jacobian_pos {τ : ℝ → ℝ} {lower upper : ℝ}
    (h : Assumptions.ApePolicyRegularity τ lower upper)
    {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    0 < |derivWithin τ (Set.Icc 0 1) (policyInverse τ d)| := by
  exact lt_of_lt_of_le h.2.2.1 (inverse_jacobian_bounds h hd).1

-- keep: Currently unused saved-checkpoint/API compatibility endpoint policy_displacement_bound in ApeBoundedApplicationComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [membership or inclusion `a ∈ Set.Icc (0 : ℝ) 1`](hyp:ha), and [membership or inclusion `b ∈ Set.Icc (0 : ℝ) 1`](hyp:hb). Then [The upper derivative bound controls policy displacement on the entire closed interval](goal).

The conclusion in notation is `|τ b - τ a| ≤ upper * |b - a|`. -/
lemma policy_displacement_bound {τ : ℝ → ℝ} {lower upper : ℝ}
    (h : Assumptions.ApePolicyRegularity τ lower upper)
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |τ b - τ a| ≤ upper * |b - a| := by
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_derivWithin_le
      (h.1.differentiableOn (by norm_num))
      (fun d hd => by simpa only [Real.norm_eq_abs] using (h.2.2.2.2 d hd).2)
      (convex_Icc (0 : ℝ) 1) ha hb

/-- Unlike integral-valued maps, [the APE difference map is literally linear on every domain](goal). -/
lemma linearMap_on_any_domain {X : Type*} (τ : ℝ → ℝ)
    (H : Set (X × ℝ → ℝ)) (z : X × ℝ) :
    LinearOnDomain H (fun f => apeLinearMap τ z f) := by
  constructor
  · intro f _ g _ _
    simp only [apeLinearMap, Pi.add_apply]
    ring
  · intro a f _ _
    simp only [apeLinearMap, Pi.smul_apply, smul_eq_mul]
    ring

/-- With [membership of `d` in `Icc 0 1`](hyp:hd), [Pulling back the transported numerator cancels the absolute Jacobian at each dose](goal). -/
lemma transported_integrand_pullback {τ : ℝ → ℝ} {lower upper : ℝ}
    (h : Assumptions.ApePolicyRegularity τ lower upper) (g mass : ℝ → ℝ)
    {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    |derivWithin τ (Set.Icc 0 1) d| *
      (g (τ d) * (mass (policyInverse τ (τ d)) /
        |derivWithin τ (Set.Icc 0 1) (policyInverse τ (τ d))|)) =
      g (τ d) * mass d := by
  rw [inverse_policy h hd]
  have hj : |derivWithin τ (Set.Icc 0 1) d| ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le h.2.2.1 (h.2.2.2.2 d hd).1)
  field_simp

/-- [Change of variables proves the source's transported density formula with the exact inverse](goal). -/
lemma policy_transport_integral {τ : ℝ → ℝ} {lower upper : ℝ}
    (h : Assumptions.ApePolicyRegularity τ lower upper) (g mass : ℝ → ℝ) :
    (∫ d in Set.Icc (0 : ℝ) 1, g (τ d) * mass d) =
      ∫ d in Set.Icc (0 : ℝ) 1, g d *
        (mass (policyInverse τ d) /
          |derivWithin τ (Set.Icc 0 1) (policyInverse τ d)|) := by
  have hc := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Icc
    (fun d hd => (h.1.differentiableOn (by norm_num) d hd).hasDerivWithinAt)
    h.2.1.2.1
    (fun d => g d * (mass (policyInverse τ d) /
      |derivWithin τ (Set.Icc 0 1) (policyInverse τ d)|))
  rw [h.2.1.image_eq] at hc
  refine (setIntegral_congr_fun measurableSet_Icc ?_).trans hc.symm
  intro d hd
  exact (transported_integrand_pullback h g mass hd).symm

/-- [The transport formula also preserves integrability, avoiding totalized-integral shortcuts](goal). -/
lemma policy_transport_integrability {τ : ℝ → ℝ} {lower upper : ℝ}
    (h : Assumptions.ApePolicyRegularity τ lower upper) (g mass : ℝ → ℝ) :
    IntegrableOn (fun d => g d * (mass (policyInverse τ d) /
      |derivWithin τ (Set.Icc 0 1) (policyInverse τ d)|)) (Set.Icc (0 : ℝ) 1) ↔
    IntegrableOn (fun d => g (τ d) * mass d) (Set.Icc (0 : ℝ) 1) := by
  have hc := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Icc
    (fun d hd => (h.1.differentiableOn (by norm_num) d hd).hasDerivWithinAt)
    h.2.1.2.1
    (fun d => g d * (mass (policyInverse τ d) /
      |derivWithin τ (Set.Icc 0 1) (policyInverse τ d)|))
  rw [h.2.1.image_eq] at hc
  refine hc.trans (integrable_congr ?_)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with d hd
  exact transported_integrand_pullback h g mass hd

end Papers.GeneralFunctional.ApeBoundedApplication.Policy

namespace Papers.GeneralFunctional.ApeBoundedApplication.PopulationTransport
open ApeBoundedApplication.Policy

/-- For [the function `τ` with type `ℝ → ℝ`](hyp:τ), [Extend the policy to the real line by setting it to zero outside the closed unit interval](goal).

A measurable extension used only to express reference-measure pushforwards. -/
noncomputable def intervalPolicy (τ : ℝ → ℝ) : ℝ → ℝ :=
  (Set.Icc (0 : ℝ) 1).piecewise τ (fun _ => 0)

/-- With [membership of `d` in `Icc 0 1`](hyp:hd), [The extension agrees with the exact source policy at every admitted dose](goal). -/
lemma intervalPolicy_eq {τ : ℝ → ℝ} {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    intervalPolicy τ d = τ d := by
  classical
  simp only [intervalPolicy, Set.piecewise_eq_of_mem _ _ _ hd]

/-- [The interval-clamped policy is measurable](goal).

No measurability of the source policy outside the treatment interval is assumed. -/
lemma intervalPolicy_measurable {τ : ℝ → ℝ} {lower upper : ℝ}
    (h : Assumptions.ApePolicyRegularity τ lower upper) :
    Measurable (intervalPolicy τ) := by
  classical
  exact h.1.continuousOn.measurable_piecewise continuousOn_const measurableSet_Icc

/-- [The actual within-interval policy derivative is measurable, with its zero outside branch](goal). -/
lemma jacobian_measurable {τ : ℝ → ℝ} {lower upper : ℝ}
    (h : Assumptions.ApePolicyRegularity τ lower upper) :
    Measurable (fun d => ENNReal.ofReal |derivWithin τ (Set.Icc 0 1) d|) := by
  classical
  have hc : ContinuousOn (derivWithin τ (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1) :=
    ((contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mp h.1).2
  have hm := hc.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Icc
  have heq : (Set.Icc (0 : ℝ) 1).piecewise
      (derivWithin τ (Set.Icc 0 1)) (fun _ => (0 : ℝ)) = derivWithin τ (Set.Icc 0 1) := by
    ext d
    by_cases hd : d ∈ Set.Icc (0 : ℝ) 1
    · simp [hd]
    · simp [hd, derivWithin_zero_of_notMem_closure
        (by simpa only [isClosed_Icc.closure_eq] using hd : d ∉ closure (Set.Icc (0 : ℝ) 1))]
  rw [heq] at hm
  exact hm.abs.ennreal_ofReal

/-- [The Jacobian density is positive almost everywhere under the original interval reference](goal). -/
lemma jacobian_positive_ae {τ : ℝ → ℝ} {lower upper : ℝ}
    (h : Assumptions.ApePolicyRegularity τ lower upper) :
    ∀ᵐ d ∂intervalReference, ENNReal.ofReal |derivWithin τ (Set.Icc 0 1) d| ≠ 0 := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with d hd
  exact ne_of_gt (ENNReal.ofReal_pos.mpr (lt_of_lt_of_le h.2.2.1 (h.2.2.2.2 d hd).1))

/-- [The policy pushes the Jacobian-weighted interval reference to the exact original reference](goal). -/
lemma policy_map_weighted_reference {τ : ℝ → ℝ} {lower upper : ℝ}
    (h : Assumptions.ApePolicyRegularity τ lower upper) :
    Measure.map (intervalPolicy τ) (intervalReference.withDensity
      (fun d => ENNReal.ofReal |derivWithin τ (Set.Icc 0 1) d|)) = intervalReference := by
  have hm := MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar volume
    measurableSet_Icc.nullMeasurableSet
    (fun d hd => (h.1.differentiableOn (by norm_num) d hd).hasDerivWithinAt.hasFDerivWithinAt)
    h.2.1.2.1
  simp only [ContinuousLinearMap.det_toSpanSingleton, h.2.1.image_eq] at hm
  refine (Measure.map_congr ?_).trans hm
  apply (withDensity_absolutelyContinuous intervalReference _).ae_eq
  filter_upwards [ae_restrict_mem measurableSet_Icc] with d hd
  exact intervalPolicy_eq hd

/-- [The exact inverse pushes interval reference to its Jacobian-weighted original-dose measure](goal). -/
lemma inverse_map_reference {τ : ℝ → ℝ} {lower upper : ℝ}
    (h : Assumptions.ApePolicyRegularity τ lower upper) :
    Measure.map (policyInverse τ) intervalReference = intervalReference.withDensity
      (fun d => ENNReal.ofReal |derivWithin τ (Set.Icc 0 1) d|) := by
  conv_lhs => rw [← policy_map_weighted_reference h]
  rw [Measure.map_map (inverse_measurable h) (intervalPolicy_measurable h)]
  have heq : (policyInverse τ ∘ intervalPolicy τ) =ᵐ[intervalReference.withDensity
      (fun d => ENNReal.ofReal |derivWithin τ (Set.Icc 0 1) d|)] id := by
    apply (withDensity_absolutelyContinuous intervalReference _).ae_eq
    filter_upwards [ae_restrict_mem measurableSet_Icc] with d hd
    simp only [Function.comp_apply, intervalPolicy_eq hd, inverse_policy h hd, id_eq]
  rw [Measure.map_congr heq, Measure.map_id]

/-- [Policy composition preserves reference-almost-everywhere assertions on admitted doses](goal). -/
lemma policy_quasiMeasurePreserving {τ : ℝ → ℝ} {lower upper : ℝ}
    (h : Assumptions.ApePolicyRegularity τ lower upper) :
    Measure.QuasiMeasurePreserving (intervalPolicy τ) intervalReference intervalReference := by
  have hac := withDensity_absolutelyContinuous' (jacobian_measurable h).aemeasurable
    (jacobian_positive_ae h)
  refine ⟨intervalPolicy_measurable h, ?_⟩
  have hmap := hac.map (intervalPolicy_measurable h)
  rwa [policy_map_weighted_reference h] at hmap

/-- [Inverse-policy composition also preserves reference-almost-everywhere assertions](goal). -/
lemma inverse_quasiMeasurePreserving {τ : ℝ → ℝ} {lower upper : ℝ}
    (h : Assumptions.ApePolicyRegularity τ lower upper) :
    Measure.QuasiMeasurePreserving (policyInverse τ) intervalReference intervalReference := by
  refine ⟨inverse_measurable h, ?_⟩
  rw [inverse_map_reference h]
  exact withDensity_absolutelyContinuous _ _

/-- [Both dose transformations preserve null sets for the joint covariate-dose reference](goal). -/
lemma joint_quasiMeasurePreserving {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [SFinite μX] {τ : ℝ → ℝ} {lower upper : ℝ}
    (h : Assumptions.ApePolicyRegularity τ lower upper) :
    Measure.QuasiMeasurePreserving (fun z : X × ℝ => (z.1, intervalPolicy τ z.2))
      (μX.prod intervalReference) (μX.prod intervalReference) ∧
    Measure.QuasiMeasurePreserving (fun z : X × ℝ => (z.1, policyInverse τ z.2))
      (μX.prod intervalReference) (μX.prod intervalReference) := by
  let : SFinite intervalReference := by unfold intervalReference; infer_instance
  exact ⟨MeasureTheory.QuasiMeasurePreserving.prodMap
      (Measure.QuasiMeasurePreserving.id μX) (policy_quasiMeasurePreserving h),
    MeasureTheory.QuasiMeasurePreserving.prodMap
      (Measure.QuasiMeasurePreserving.id μX) (inverse_quasiMeasurePreserving h)⟩

/-- [Reference Jacobian transport also holds jointly with an arbitrary unchanged covariate law](goal). -/
lemma joint_policy_map_weighted_reference {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [SFinite μX] {τ : ℝ → ℝ} {lower upper : ℝ}
    (h : Assumptions.ApePolicyRegularity τ lower upper) :
    Measure.map (fun z : X × ℝ => (z.1, intervalPolicy τ z.2))
      ((μX.prod intervalReference).withDensity
        (fun z => ENNReal.ofReal |derivWithin τ (Set.Icc 0 1) z.2|)) =
      μX.prod intervalReference := by
  let : SFinite intervalReference := by unfold intervalReference; infer_instance
  let J := fun d => ENNReal.ofReal |derivWithin τ (Set.Icc 0 1) d|
  change Measure.map (Prod.map id (intervalPolicy τ))
    ((μX.prod intervalReference).withDensity (fun z => J z.2)) = _
  rw [← prod_withDensity_right (μ := μX) (jacobian_measurable h),
    ← Measure.map_prod_map μX (intervalReference.withDensity J) measurable_id (intervalPolicy_measurable h),
    Measure.map_id, policy_map_weighted_reference h]

/-- Assume [the quantitative bound `B → ℝ≥0∞`](hyp:w), and [measurability of `T`](hyp:hT), and [measurability of `w`](hyp:hw). Then [A measurable map transports a measure weighted by a pulled-back measurable density](goal).

The conclusion in notation is `Measure.map T (μ.withDensity (w ∘ T)) = (Measure.map T μ).withDensity w`. -/
lemma map_withDensity_pullback {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (T : A → B) (w : B → ℝ≥0∞) (hT : Measurable T) (hw : Measurable w) :
    Measure.map T (μ.withDensity (w ∘ T)) = (Measure.map T μ).withDensity w := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hT hs, withDensity_apply _ (hT hs), withDensity_apply _ hs,
    ← lintegral_indicator (hT hs), ← lintegral_indicator hs,
    lintegral_map (hw.indicator hs) hT]
  apply lintegral_congr
  intro a
  rfl

/-- Assume [measurability (`Measurable m`)](hyp:hm). Then [The exact inverse and absolute Jacobian transport any measurable candidate marginal density](goal).

In notation: `Measure.map (fun z => (z.1, ApeBoundedApplication.PopulationTransport.intervalPolicy τ z.2)) ((μX.prod intervalReference).withDensity fun z => ENNReal.ofReal (m z)) = (μX.prod intervalReference).withDensity fun z => ENNReal.ofReal (m (z.1, policyInverse τ z.2) / |derivWithin τ (Set.Icc 0 1) (policyInverse τ z.2)|)`. -/
lemma joint_candidate_density_transport {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [SFinite μX] {τ : ℝ → ℝ} {lower upper : ℝ}
    (h : Assumptions.ApePolicyRegularity τ lower upper)
    (m : X × ℝ → ℝ) (hm : Measurable m) :
    Measure.map (fun z : X × ℝ => (z.1, intervalPolicy τ z.2))
      ((μX.prod intervalReference).withDensity (fun z => ENNReal.ofReal (m z))) =
      (μX.prod intervalReference).withDensity (fun z => ENNReal.ofReal
        (m (z.1, policyInverse τ z.2) /
          |derivWithin τ (Set.Icc 0 1) (policyInverse τ z.2)|)) := by
  let ν := μX.prod intervalReference
  let T := fun z : X × ℝ => (z.1, intervalPolicy τ z.2)
  let J := fun z : X × ℝ => ENNReal.ofReal |derivWithin τ (Set.Icc 0 1) z.2|
  let w := fun z : X × ℝ => ENNReal.ofReal
    (m (z.1, policyInverse τ z.2) /
      |derivWithin τ (Set.Icc 0 1) (policyInverse τ z.2)|)
  have hT : Measurable T := measurable_fst.prodMk ((intervalPolicy_measurable h).comp measurable_snd)
  have hJ : Measurable J := (jacobian_measurable h).comp measurable_snd
  have hDeriv : Measurable (derivWithin τ (Set.Icc (0 : ℝ) 1)) := by
    classical
    have hc := ((contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mp h.1).2
    have hcMeas := hc.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Icc
    convert hcMeas using 1
    ext d
    by_cases hd : d ∈ Set.Icc (0 : ℝ) 1
    · simp [hd]
    · simp [hd, derivWithin_zero_of_notMem_closure
        (by simpa only [isClosed_Icc.closure_eq] using hd : d ∉ closure (Set.Icc (0 : ℝ) 1))]
  have hw : Measurable w :=
    ((hm.comp (measurable_fst.prodMk ((inverse_measurable h).comp measurable_snd))).div
      ((hDeriv.comp ((inverse_measurable h).comp measurable_snd)).abs)).ennreal_ofReal
  have hEq : J * (w ∘ T) =ᵐ[ν] (fun z => ENNReal.ofReal (m z)) := by
    have hd := (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).ae
      (ae_restrict_mem measurableSet_Icc : ∀ᵐ d ∂intervalReference, d ∈ Set.Icc (0 : ℝ) 1)
    filter_upwards [hd] with z hz
    simp only [Pi.mul_apply, Function.comp_apply, J, w, T, intervalPolicy_eq hz,
      inverse_policy h hz]
    rw [← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1
    have hj : |derivWithin τ (Set.Icc 0 1) z.2| ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le h.2.2.1 (h.2.2.2.2 z.2 hz).1)
    field_simp
  change Measure.map T (ν.withDensity _) = ν.withDensity w
  calc
    Measure.map T (ν.withDensity (fun z => ENNReal.ofReal (m z))) =
        Measure.map T ((ν.withDensity J).withDensity (w ∘ T)) := by
      rw [← withDensity_mul ν hJ (hw.comp hT), withDensity_congr_ae hEq]
    _ = (Measure.map T (ν.withDensity J)).withDensity w :=
      map_withDensity_pullback _ T w hT hw
    _ = ν.withDensity w := by rw [joint_policy_map_weighted_reference μX h]

/-- [The absolute policy derivative is globally measurable without global smoothness of the policy](goal). -/
lemma absolute_derivative_measurable {τ : ℝ → ℝ} {lower upper : ℝ}
    (h : Assumptions.ApePolicyRegularity τ lower upper) :
    Measurable (fun d => |derivWithin τ (Set.Icc 0 1) d|) := by
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using
    (jacobian_measurable h).ennreal_toReal

/-- Assume [measurability (`Measurable m`)](hyp:hm). Then [Measurable candidate marginal densities give measurable transported marginal densities](goal).

In notation: `Measurable fun z => m (z.1, policyInverse τ z.2) / |derivWithin τ (Set.Icc 0 1) (policyInverse τ z.2)|`. -/
lemma transported_mass_measurable {X : Type*} [MeasurableSpace X]
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper)
    (m : X × ℝ → ℝ) (hm : Measurable m) :
    Measurable (fun z : X × ℝ => m (z.1, policyInverse τ z.2) /
      |derivWithin τ (Set.Icc 0 1) (policyInverse τ z.2)|) := by
  exact (hm.comp (measurable_fst.prodMk ((inverse_measurable h).comp measurable_snd))).div
    ((absolute_derivative_measurable h).comp ((inverse_measurable h).comp measurable_snd))

/-- Assume [`U` is nonnegative](hyp:hU); [for almost every `z ∂μX.prod intervalReference`, `m z` is nonnegative and `m z` is at most `U`](hyp:hb). Then [Original almost-everywhere density bounds survive inverse evaluation and division by the Jacobian](goal). -/
lemma transported_mass_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [SFinite μX] {τ : ℝ → ℝ} {lower upper : ℝ}
    (h : Assumptions.ApePolicyRegularity τ lower upper) (m : X × ℝ → ℝ) (U : ℝ)
    (hU : 0 ≤ U) (hb : ∀ᵐ z ∂μX.prod intervalReference, 0 ≤ m z ∧ m z ≤ U) :
    ∀ᵐ z ∂μX.prod intervalReference,
      0 ≤ m (z.1, policyInverse τ z.2) /
        |derivWithin τ (Set.Icc 0 1) (policyInverse τ z.2)| ∧
      m (z.1, policyInverse τ z.2) /
        |derivWithin τ (Set.Icc 0 1) (policyInverse τ z.2)| ≤ U / lower := by
  have hi := (joint_quasiMeasurePreserving μX h).2.ae hb
  have hd := (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).ae
    (ae_restrict_mem measurableSet_Icc : ∀ᵐ d ∂intervalReference, d ∈ Set.Icc (0 : ℝ) 1)
  filter_upwards [hi,hd] with z hz hzin
  have hj := inverse_jacobian_pos h hzin
  refine ⟨div_nonneg hz.1 hj.le, ?_⟩
  exact (div_le_div_of_nonneg_right hz.2 hj.le).trans
    (div_le_div_of_nonneg_left hU h.2.2.1 (inverse_jacobian_bounds h hzin).1)

/-- With [`m` representing the density of `Q` relative to `(μX.prod intervalReference)`](hyp:hm); [strict positivity of `l`](hyp:hl); [nonnegativity of `U`](hyp:hU); [for almost every `z` under `μX.prod intervalReference`, the bound `l ≤ m z` and the bound `m z ≤ U`](hyp:hb); [measurability of `g`](hyp:hg); [absolute integrability of `g` under `(μX.prod intervalReference)`](hyp:hgi), [The actual candidate marginal satisfies the APE pairing after proving both sides integrable](goal). -/
lemma population_pairing {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Q : ProbabilityMeasure (X × ℝ)) (m : X × ℝ → ℝ)
    (hm : RepresentsDensity (μX.prod intervalReference) Q m)
    (l U : ℝ) (hl : 0 < l) (hU : 0 ≤ U)
    (hb : ∀ᵐ z ∂μX.prod intervalReference, l ≤ m z ∧ m z ≤ U)
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper)
    (g : X × ℝ → ℝ) (hg : Measurable g) (hgi : Integrable g (μX.prod intervalReference)) :
    let t := fun z : X × ℝ => m (z.1, policyInverse τ z.2) /
      |derivWithin τ (Set.Icc 0 1) (policyInverse τ z.2)|
    Integrable (fun z => g (z.1, τ z.2) - g z) (Q : Measure _) ∧
    Integrable (fun z => g z * (t z / m z - 1)) (Q : Measure _) ∧
    (∫ z, g (z.1, τ z.2) - g z ∂(Q : Measure _)) =
      ∫ z, g z * (t z / m z - 1) ∂(Q : Measure _) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  let ν := μX.prod intervalReference
  let T := fun z : X × ℝ => (z.1, intervalPolicy τ z.2)
  let t := fun z : X × ℝ => m (z.1, policyInverse τ z.2) /
    |derivWithin τ (Set.Icc 0 1) (policyInverse τ z.2)|
  have hT : Measurable T := measurable_fst.prodMk ((intervalPolicy_measurable h).comp measurable_snd)
  let R := ProbabilityMeasure.map Q hT.aemeasurable
  have htMeas : Measurable t := transported_mass_measurable h m hm.1
  have htB := transported_mass_bounds μX h m U hU
    (hb.mono fun z hz => ⟨hl.le.trans hz.1, hz.2⟩)
  have htRep : RepresentsDensity ν R t := by
    refine ⟨htMeas, htB.mono fun _ hz => hz.1, ?_⟩
    change ν.withDensity (fun z => ENNReal.ofReal (t z)) = Measure.map T (Q : Measure _)
    rw [← hm.2.2]
    exact (joint_candidate_density_transport μX h m hm.1).symm
  have hmi : Integrable (fun z => g z * m z) ν := by
    apply hgi.mul_bdd hm.1.aestronglyMeasurable
    exact hb.mono fun z hz => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hl.le.trans hz.1)]
      exact hz.2
  have hti : Integrable (fun z => g z * t z) ν := by
    apply hgi.mul_bdd htMeas.aestronglyMeasurable
    exact htB.mono fun z hz => by
      rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
      exact hz.2
  have hgQ := (GeneralUpperBiasComponents.represented_integrable_iff ν Q m g hm).mpr hmi
  have hgR := (GeneralUpperBiasComponents.represented_integrable_iff ν R t g htRep).mpr hti
  have hgT : Integrable (fun z => g (T z)) (Q : Measure _) := hgR.comp_measurable hT
  have hAC : (Q : Measure (X × ℝ)) ≪ ν := by
    rw [← hm.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hd := (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).ae
    (ae_restrict_mem measurableSet_Icc : ∀ᵐ d ∂intervalReference, d ∈ Set.Icc (0 : ℝ) 1)
  have hEq : (fun z => g (T z)) =ᵐ[(Q : Measure (X × ℝ))] (fun z => g (z.1, τ z.2)) :=
    (hd.filter_mono hAC.ae_le).mono fun z hz => by
      change g (z.1, intervalPolicy τ z.2) = _
      rw [intervalPolicy_eq hz]
  have hgRaw : Integrable (fun z : X × ℝ => g (z.1, τ z.2)) (Q : Measure _) := hgT.congr hEq
  have hPair : (fun z => (g z * (t z / m z - 1)) * m z) =ᵐ[ν]
      (fun z => g z * t z - g z * m z) := by
    filter_upwards [hb] with z hz
    have hn : m z ≠ 0 := ne_of_gt (hl.trans_le hz.1)
    field_simp
  have hPairI := (GeneralUpperBiasComponents.represented_integrable_iff ν Q m
    (fun z => g z * (t z / m z - 1)) hm).mpr ((hti.sub hmi).congr hPair.symm)
  refine ⟨hgRaw.sub hgQ, hPairI, ?_⟩
  have hMap : (∫ z : X × ℝ, g (z.1, τ z.2) ∂(Q : Measure (X × ℝ))) =
      ∫ z, g z ∂(R : Measure (X × ℝ)) := by
    exact (integral_congr_ae hEq).symm.trans
      (integral_map hT.aemeasurable hg.aestronglyMeasurable).symm
  rw [integral_sub hgRaw hgQ, hMap,
    GeneralUpperBiasComponents.represented_integral ν R t g htRep,
    GeneralUpperBiasComponents.represented_integral ν Q m g hm,
    GeneralUpperBiasComponents.represented_integral ν Q m (fun z => g z * (t z / m z - 1)) hm,
    ← integral_sub hti hmi]
  exact (integral_congr_ae hPair).symm

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) P p`)](hyp:hp). Then [The candidate marginal has the original binary joint-density sum as its actual density](goal).

In notation: `RepresentsDensity (μX.prod intervalReference) (trainingMarginal P) fun z => continuousMass p z.1 z.2`. -/
lemma continuous_mass_represents {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (p : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p) :
    RepresentsDensity (μX.prod intervalReference) (trainingMarginal P)
      (fun z => continuousMass p z.1 z.2) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  have heq : marginalDensity (Measure.count : Measure Bool) p =
      (fun z => continuousMass p z.1 z.2) := by
    ext z
    exact WadTargetComponents.binary_marginal_formula p z
  rw [← heq]
  exact GeneralUpperBiasComponents.marginal_represents (μX.prod intervalReference)
    (Measure.count : Measure Bool) P p hp

/-- Assume [for almost every `o ∂continuousReference μX`, `l / 2` is at most `p o` and `p o` is at most `2 * u`](hyp:hb). Then [Original joint almost-everywhere bounds give marginal bounds without pointwise strengthening](goal). -/
lemma continuous_mass_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (p : (X × ℝ) × Bool → ℝ) (l u : ℝ)
    (hb : ∀ᵐ o ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u) :
    ∀ᵐ z ∂μX.prod intervalReference,
      l ≤ continuousMass p z.1 z.2 ∧ continuousMass p z.1 z.2 ≤ 4 * u := by
  have hz := (Measure.ae_ae_of_ae_prod hb).mono fun z hz => Measure.ae_count_iff.mp hz
  filter_upwards [hz] with z hzy
  dsimp only [continuousMass]
  constructor <;> linarith [(hzy false).1, (hzy true).1, (hzy false).2, (hzy true).2]

/-- With [`p` representing the density of `P` relative to `(continuousReference μX)`](hyp:hp); [strict positivity of `l`](hyp:hl); [nonnegativity of `u`](hyp:hu); [for almost every `o` under `continuousReference μX`, the bound `l / 2 ≤ p o` and the bound `p o ≤ 2 * u`](hyp:hb); [measurability of `g`](hyp:hg); [square integrability of `g` under `(μX.prod intervalReference)`](hyp:hLp), [The original selected APE representer pairs with every measurable reference-L2 test under the actual candidate marginal](goal). -/
lemma actual_population_riesz_pairing {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (p : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p) (q : X × ℝ → ℝ)
    (l u : ℝ) (hl : 0 < l) (hu : 0 ≤ u)
    (hb : ∀ᵐ o ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper)
    (g : X × ℝ → ℝ) (hg : Measurable g) (hLp : MemLp g 2 (μX.prod intervalReference)) :
    Integrable (fun z => apeLinearMap τ z g) (trainingMarginal P : Measure (X × ℝ)) ∧
    Integrable (fun z => g z * Definitions.selectedAlpha (apeAlphaSlice τ) p q z)
      (trainingMarginal P : Measure (X × ℝ)) ∧
    (∫ z, apeLinearMap τ z g ∂(trainingMarginal P : Measure (X × ℝ))) =
      ∫ z, g z * Definitions.selectedAlpha (apeAlphaSlice τ) p q z
        ∂(trainingMarginal P : Measure (X × ℝ)) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  have hRep := continuous_mass_represents μX P p hp
  have hB := continuous_mass_bounds μX p l u hb
  have hAlpha : Definitions.selectedAlpha (apeAlphaSlice τ) p q =
      (fun z : X × ℝ =>
        (continuousMass p z.1 (policyInverse τ z.2) /
          |derivWithin τ (Set.Icc 0 1) (policyInverse τ z.2)|) /
          continuousMass p z.1 z.2 - 1) := by
    ext z
    simp only [Definitions.selectedAlpha, apeAlphaSlice, continuousMass, div_div]
  rw [hAlpha]
  exact population_pairing μX (trainingMarginal P) _ hRep l (4 * u) hl
    (by positivity) hB h g hg (hLp.integrable (by norm_num))

end Papers.GeneralFunctional.ApeBoundedApplication.PopulationTransport

namespace Papers.GeneralFunctional.ApeBoundedApplication.Riesz
open ApeBoundedApplication.Policy ApeBoundedApplication.PopulationTransport

/-- [The original selected representer is the transported marginal-density ratio minus one](goal). -/
lemma alpha_formula {X : Type*} (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (τ : ℝ → ℝ) (z : X × ℝ) :
    Definitions.selectedAlpha (apeAlphaSlice τ) p q z =
      (continuousMass p z.1 (policyInverse τ z.2) /
        |derivWithin τ (Set.Icc 0 1) (policyInverse τ z.2)|) /
        continuousMass p z.1 z.2 - 1 := by
  simp only [Definitions.selectedAlpha, apeAlphaSlice, continuousMass, div_div]

/-- Assume [`p` is measurable](hyp:hp). Then [Both original APE nuisance versions are measurable from measurable density data](goal). -/
lemma nuisance_measurable {X : Type*} [MeasurableSpace X]
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ) (hp : Measurable p)
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper) :
    Measurable (Definitions.selectedGamma continuousGammaSlice p) ∧
    Measurable (Definitions.selectedAlpha (apeAlphaSlice τ) p q) := by
  have hm : Measurable (fun z : X × ℝ => continuousMass p z.1 z.2) :=
    (hp.comp (measurable_id.prodMk measurable_const)).add
      (hp.comp (measurable_id.prodMk measurable_const))
  refine ⟨WadTargetComponents.regression_measurable p hp, ?_⟩
  have hEq : Definitions.selectedAlpha (apeAlphaSlice τ) p q =
      (fun z : X × ℝ => (continuousMass p z.1 (policyInverse τ z.2) /
        |derivWithin τ (Set.Icc 0 1) (policyInverse τ z.2)|) /
        continuousMass p z.1 z.2 - 1) := funext (alpha_formula p q τ)
  rw [hEq]
  exact ((transported_mass_measurable h _ hm).div hm).sub measurable_const

/-- With [strict positivity of `l`](hyp:hl); [nonnegativity of `u`](hyp:hu); [for almost every `o` under `continuousReference μX`, the bound `l / 2 ≤ p o` and the bound `p o ≤ 2 * u`](hyp:hb), [Both nuisance versions have finite reference bounds using only original almost-everywhere density bounds](goal). -/
lemma nuisance_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (l u : ℝ) (hl : 0 < l) (hu : 0 ≤ u)
    (hb : ∀ᵐ o ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper) :
    ∀ᵐ z ∂μX.prod intervalReference,
      |Definitions.selectedGamma continuousGammaSlice p z| ≤ 1 ∧
      |Definitions.selectedAlpha (apeAlphaSlice τ) p q z| ≤ 1 + (4 * u / lower) / l := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  have hLower : 0 < lower := h.2.2.1
  have hMass := continuous_mass_bounds μX p l u hb
  have hTransport := transported_mass_bounds μX h (fun z => continuousMass p z.1 z.2)
    (4 * u) (by positivity) (hMass.mono fun z hz => ⟨hl.le.trans hz.1, hz.2⟩)
  have hCells := (Measure.ae_ae_of_ae_prod hb).mono fun z hz => Measure.ae_count_iff.mp hz
  filter_upwards [hMass, hTransport, hCells] with z hm ht hc
  have hMpos : 0 < continuousMass p z.1 z.2 := hl.trans_le hm.1
  have hGamma : 0 ≤ Definitions.selectedGamma continuousGammaSlice p z ∧
      Definitions.selectedGamma continuousGammaSlice p z ≤ 1 := by
    change 0 ≤ p (z,true) / (p (z,false) + p (z,true)) ∧
      p (z,true) / (p (z,false) + p (z,true)) ≤ 1
    refine ⟨div_nonneg (by linarith [(hc true).1]) hMpos.le, ?_⟩
    exact (div_le_one hMpos).mpr (by dsimp only [continuousMass]; linarith [(hc false).1])
  refine ⟨by rw [abs_of_nonneg hGamma.1]; exact hGamma.2, ?_⟩
  rw [alpha_formula]
  have htRatio : 0 ≤ (continuousMass p z.1 (policyInverse τ z.2) /
      |derivWithin τ (Set.Icc 0 1) (policyInverse τ z.2)|) / continuousMass p z.1 z.2 :=
    div_nonneg ht.1 hMpos.le
  have hRatioBound := (div_le_div_of_nonneg_right ht.2 hMpos.le).trans
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * u / lower) hl hm.1)
  calc
    _ ≤ |(continuousMass p z.1 (policyInverse τ z.2) /
        |derivWithin τ (Set.Icc 0 1) (policyInverse τ z.2)|) / continuousMass p z.1 z.2| + |(1 : ℝ)| := abs_sub _ _
    _ ≤ 1 + (4 * u / lower) / l := by
      rw [abs_of_nonneg htRatio, abs_one]
      linarith

/-- Assume [measurability (`Measurable p`)](hyp:hp); [positivity of `l`](hyp:hl); [nonnegativity of `u`](hyp:hu); [the almost-everywhere bounds `∀ᵐ (o : (X × ℝ) × Bool) ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u`](hyp:hb). Then [Both original nuisance functions lie in the same reference-L2 function space](goal).

In notation: `MemLp (Definitions.selectedGamma continuousGammaSlice p) 2 (μX.prod intervalReference) ∧ MemLp (Definitions.selectedAlpha (apeAlphaSlice τ) p q) 2 (μX.prod intervalReference)`. -/
lemma reference_nuisance_memLp {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : Measurable p) (l u : ℝ) (hl : 0 < l) (hu : 0 ≤ u)
    (hb : ∀ᵐ o ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper) :
    MemLp (Definitions.selectedGamma continuousGammaSlice p) 2 (μX.prod intervalReference) ∧
    MemLp (Definitions.selectedAlpha (apeAlphaSlice τ) p q) 2 (μX.prod intervalReference) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  have hm := nuisance_measurable p q hp h
  have hbN := nuisance_bounds μX p q l u hl hu hb h
  exact ⟨MemLp.of_bound hm.1.aestronglyMeasurable 1
      (hbN.mono fun z hz => by simpa only [Real.norm_eq_abs] using hz.1),
    MemLp.of_bound hm.2.aestronglyMeasurable (1 + (4 * u / lower) / l)
      (hbN.mono fun z hz => by simpa only [Real.norm_eq_abs] using hz.2)⟩

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) P p`](hyp:hp), and [positivity `0 < l`](hyp:hl), and [the almost-everywhere bounds `∀ᵐ o ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u`](hyp:hb). Then [Original candidate marginal bounds give finite two-sided domination by the unchanged reference](goal).

The conclusion in notation is `↑(trainingMarginal P) ≤ ENNReal.ofReal (4 * u) • μX.prod intervalReference ∧ ∃ D, D ≠ ⊤ ∧ μX.prod intervalReference ≤ D • ↑(trainingMarginal P)`. -/
lemma candidate_measure_domination {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (p : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p) (l u : ℝ) (hl : 0 < l)
    (hb : ∀ᵐ o ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u) :
    (trainingMarginal P : Measure (X × ℝ)) ≤ ENNReal.ofReal (4 * u) • (μX.prod intervalReference) ∧
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ μX.prod intervalReference ≤ D • (trainingMarginal P : Measure (X × ℝ)) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  have hRep := continuous_mass_represents μX P p hp
  have hBounds := continuous_mass_bounds μX p l u hb
  exact ⟨TargetDifferentialComponents.measure_domination_of_density_upper _ _ _ hRep (4 * u)
    (hBounds.mono fun _ hz => hz.2),
    AteRieszComponents.reference_domination_of_density_lower _ _ _ hRep l hl
      (hBounds.mono fun _ hz => hz.1)⟩

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) P p`)](hyp:hp); [positivity of `l`](hyp:hl); [the almost-everywhere bounds `∀ᵐ (o : (X × ℝ) × Bool) ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u`](hyp:hb). Then [One reference function domain is dense for every original admitted candidate marginal](goal).

In notation: `Assumptions.IsDenseFunctionDomain P (AteRieszComponents.referenceFunctionDomain (μX.prod intervalReference))`. -/
lemma candidate_domain_dense {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (p : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p) (l u : ℝ) (hl : 0 < l)
    (hb : ∀ᵐ o ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u) :
    Assumptions.IsDenseFunctionDomain P (AteRieszComponents.referenceFunctionDomain (μX.prod intervalReference)) := by
  obtain ⟨hUpper, D, hD, hLower⟩ := candidate_measure_domination μX P p hp l u hl hb
  exact AteRieszComponents.reference_domain_dense _ P _ D ENNReal.ofReal_ne_top hD hUpper hLower

/-- With [`p` representing the density of `P` relative to `(continuousReference μX)`](hyp:hp); [strict positivity of `l`](hyp:hl); [nonnegativity of `u`](hyp:hu); [for almost every `o` under `continuousReference μX`, the bound `l / 2 ≤ p o` and the bound `p o ≤ 2 * u`](hyp:hb), [The original nuisances also lie in L2 under each actual candidate marginal](goal). -/
lemma candidate_nuisance_memLp {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p) (l u : ℝ) (hl : 0 < l) (hu : 0 ≤ u)
    (hb : ∀ᵐ o ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper) :
    MemLp (Definitions.selectedGamma continuousGammaSlice p) 2 (trainingMarginal P : Measure (X × ℝ)) ∧
    MemLp (Definitions.selectedAlpha (apeAlphaSlice τ) p q) 2 (trainingMarginal P : Measure (X × ℝ)) := by
  have hRef := reference_nuisance_memLp μX p q hp.1 l u hl hu hb h
  have hUpper := (candidate_measure_domination μX P p hp l u hl hb).1
  exact ⟨hRef.1.of_measure_le_smul ENNReal.ofReal_ne_top hUpper,
    hRef.2.of_measure_le_smul ENNReal.ofReal_ne_top hUpper⟩

/-- Assume [positivity `0 < l`](hyp:hl), and [nonnegativity `0 ≤ u`](hyp:hu), and [the quantified bounds and implications `∀ PQ ∈ model, RepresentsDensity (continuousReference μX) PQ.1 (p PQ.1) ∧ (∀ᵐ o ∂continuousReference μX, l / 2 ≤ p PQ.1 o ∧ p PQ.1 o ≤ 2 * u) ∧ PQ.2 = trainingMarginal PQ.1`](hyp:hAll). Then [The complete original Riesz predicate holds on one common domain for any original bounded coupled family](goal).

The conclusion in notation is `have γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P); have α := fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (p P) (q Q); have νρ := fun P => conditionalScoreDerivative Measure.count (p P) binaryMeanScore (γ P); have νm := fun P Q z => -α P Q z * νρ P z; Assumptions.LinearRieszObjects Measure.count model p γ α νm νρ (apeLinearMap τ) binaryMeanScore (AteRieszComponents.referenceFunctionDomain (μX.prod intervalReference))`. -/
lemma linear_riesz_objects {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u : ℝ) (hl : 0 < l) (hu : 0 ≤ u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (p : ProbabilityMeasure ((X × ℝ) × Bool) → (X × ℝ) × Bool → ℝ)
    (q : ProbabilityMeasure (X × ℝ) → X × ℝ → ℝ)
    (hAll : ∀ PQ ∈ model, RepresentsDensity (continuousReference μX) PQ.1 (p PQ.1) ∧
      (∀ᵐ o ∂continuousReference μX, l / 2 ≤ p PQ.1 o ∧ p PQ.1 o ≤ 2 * u) ∧
      PQ.2 = trainingMarginal PQ.1) :
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (p P) (q Q)
    let νρ := fun P => conditionalScoreDerivative (Measure.count : Measure Bool) (p P) binaryMeanScore (γ P)
    let νm := fun P Q z => -α P Q z * νρ P z
    Assumptions.LinearRieszObjects (Measure.count : Measure Bool) model p γ α νm νρ
      (apeLinearMap τ) binaryMeanScore (AteRieszComponents.referenceFunctionDomain (μX.prod intervalReference)) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  dsimp only
  let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
  let α := fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (p P) (q Q)
  let νρ := fun P => conditionalScoreDerivative (Measure.count : Measure Bool) (p P) binaryMeanScore (γ P)
  let νm := fun P Q z => -α P Q z * νρ P z
  intro PQ hPQ
  obtain ⟨hRep, hBounds, hQ⟩ := hAll PQ hPQ
  have hDense := candidate_domain_dense μX PQ.1 (p PQ.1) hRep l u hl hBounds
  have hNMeas := nuisance_measurable (p PQ.1) (q PQ.2) hRep.1 h
  have hRef := reference_nuisance_memLp μX (p PQ.1) (q PQ.2) hRep.1 l u hl hu hBounds h
  have hDer := WadTargetComponents.population_score_derivatives (μX.prod intervalReference)
    PQ.1 (p PQ.1) hRep (γ PQ.1)
  have hNZ : ∀ᵐ z ∂(trainingMarginal PQ.1 : Measure (X × ℝ)), νρ PQ.1 z ≠ 0 :=
    hDer.mono fun z hz => by change conditionalScoreDerivative _ _ _ _ z ≠ 0; rw [hz.1]; norm_num
  have hWAE : νm PQ.1 PQ.2 =ᵐ[(trainingMarginal PQ.1 : Measure (X × ℝ))] α PQ.1 PQ.2 := by
    filter_upwards [hDer] with z hz
    change -α PQ.1 PQ.2 z * νρ PQ.1 z = α PQ.1 PQ.2 z
    have hz' : νρ PQ.1 z = -1 := hz.1
    rw [hz']
    ring
  have hAlpha := (candidate_nuisance_memLp μX PQ.1 (p PQ.1) (q PQ.2) hRep l u hl hu hBounds h).2
  have hW := hAlpha.ae_eq hWAE.symm
  obtain ⟨L, hPair⟩ := AteRieszComponents.population_pairing_dual PQ.1 (νm PQ.1 PQ.2) hW
  refine ⟨hDense, ⟨hNMeas.1, hRef.1⟩, (fun z => linearMap_on_any_domain τ _ z),
    WadTargetComponents.score_derivative_measurable (p PQ.1) hRep.1 (γ PQ.1), hNZ,
    EventuallyEq.rfl, ?_, hW, L, hPair, ?_⟩
  · filter_upwards [hNZ] with z hz
    change α PQ.1 PQ.2 z = -(-α PQ.1 PQ.2 z * νρ PQ.1 z) / νρ PQ.1 z
    field_simp [hz]
  · intro f hf
    have hPop := (hDense.2.2.2.1 f hf).2
    have hI := actual_population_riesz_pairing μX PQ.1 (p PQ.1) hRep (q PQ.2)
      l u hl hu hBounds h f hf.1 hf.2
    refine ⟨hPop, ?_⟩
    rw [hPair]
    calc
      (∫ z, (hPop.toLp f : X × ℝ → ℝ) z * νm PQ.1 PQ.2 z ∂(trainingMarginal PQ.1 : Measure (X × ℝ))) =
          ∫ z, f z * νm PQ.1 PQ.2 z ∂(trainingMarginal PQ.1 : Measure (X × ℝ)) := by
        apply integral_congr_ae
        filter_upwards [hPop.coeFn_toLp] with z hz
        rw [hz]
      _ = ∫ z, f z * α PQ.1 PQ.2 z ∂(trainingMarginal PQ.1 : Measure (X × ℝ)) :=
        integral_congr_ae (hWAE.mono fun z hz => congrArg (fun a => f z * a) hz)
      _ = ∫ z, apeLinearMap τ z f ∂(trainingMarginal PQ.1 : Measure (X × ℝ)) := hI.2.2.symm
      _ = ∫ z, apeLinearMap τ z f ∂(PQ.2 : Measure (X × ℝ)) := by rw [hQ]

/-- Assume [`phat` represents the density of `Phat` relative to `(continuousReference μX)`](hyp:hp); [`phat` lies almost everywhere between `l` and `u` under the continuous reference based on `μX`, with `l` positive and no greater than `u`](hyp:hb). Then [The original raw anchor is a genuine member of its unchanged full local law class](goal). -/
lemma anchor_in_original_laws {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u r : ℝ)
    (hb : Assumptions.ApeAnchorBounded μX phat l u) :
    Phat ∈ applicationLawClass (continuousReference μX) (fun _ => True) phat r (l / 2) (2 * u) := by
  refine ⟨phat, hp, trivial, ?_, ?_⟩
  · change eLpNorm (fun o => phat o - phat o) ⊤ _ ≤ _
    simp only [sub_self]
    change eLpNorm (0 : ((X × ℝ) × Bool) → ℝ) ⊤ _ ≤ _
    rw [eLpNorm_zero]
    exact bot_le
  · exact hb.2.2.mono fun o ho =>
      ⟨by linarith [ho.1,hb.1], by linarith [ho.2,hb.2.1,hb.1]⟩

/-- With [`phat` representing the density of `Phat` relative to `(continuousReference μX)`](hyp:hp); [membership of `P` in `applicationLawClass (continuousReference μX) (fun x => True) phat r (l / 2) (2 * u)`](hyp:hP), [Original full local candidates retain representation and bounds under the exact anchored selector](goal). -/
lemma selected_candidate {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u r : ℝ)
    (P : ProbabilityMeasure ((X × ℝ) × Bool))
    (hP : P ∈ applicationLawClass (continuousReference μX) (fun _ => True) phat r (l / 2) (2 * u)) :
    let p := anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat P
    RepresentsDensity (continuousReference μX) P p ∧
      densityDistance (continuousReference μX) p phat ≤ ENNReal.ofReal r ∧
      ∀ᵐ o ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  let : SigmaFinite (continuousReference μX) := by unfold continuousReference; infer_instance
  let p := anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat P
  obtain ⟨p₀, hRep, _, hDist, hBounds⟩ := hP
  have hAE : p =ᵐ[continuousReference μX] p₀ :=
    AteApplicationComponents.anchored_application_density_ae _ (fun _ => True) Phat phat hp P p₀ hRep
  refine ⟨AteApplicationComponents.anchored_application_density_represents _ (fun _ => True)
    Phat phat hp P p₀ hRep, ?_, ?_⟩
  · have hEq := hAE.sub (EventuallyEq.rfl : phat =ᵐ[continuousReference μX] phat)
    exact (eLpNorm_congr_ae hEq).trans_le hDist
  · exact (hAE.and hBounds).mono fun o ho => by
      change l / 2 ≤ p o ∧ p o ≤ 2 * u
      rw [ho.1]
      exact ho.2

/-- With [`phat` representing the density of `Phat` relative to `(continuousReference μX)`](hyp:hp); [a positive ordered pair of bounds containing the anchor density almost everywhere for `μX phat l u`](hyp:hb), [For every radius and every pair in the original local model, the reference function domain is dense in the actual training L2 space, contains the regression and supports moment linearity; the score derivative is measurable, nonzero almost everywhere and agrees with the density-defined derivative; the auxiliary is its negative Riesz quotient almost everywhere; an L2 representer supplies a continuous extension agreeing with every domain moment](goal).

The full Riesz predicate holds on T11's unchanged full weak local law class and selector for every radius. -/
lemma original_model_linear_riesz_objects {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u r : ℝ)
    (hb : Assumptions.ApeAnchorBounded μX phat l u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper) :
    let p := anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let laws := applicationLawClass (continuousReference μX) (fun _ => True) phat r (l / 2) (2 * u)
    let model := noShiftLocalModel laws
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (p P) (q Q)
    let νρ := fun P => conditionalScoreDerivative (Measure.count : Measure Bool) (p P) binaryMeanScore (γ P)
    let νm := fun P Q z => -α P Q z * νρ P z
    Assumptions.LinearRieszObjects (Measure.count : Measure Bool) model p γ α νm νρ
      (apeLinearMap τ) binaryMeanScore (AteRieszComponents.referenceFunctionDomain (μX.prod intervalReference)) := by
  dsimp only
  apply linear_riesz_objects μX l u hb.1 (hb.1.le.trans hb.2.1) h
  intro PQ hPQ
  have hSel := selected_candidate μX Phat phat hp l u r PQ.1 hPQ.1
  exact ⟨hSel.1, hSel.2.2, hPQ.2⟩

/-- Assume [measurability of `g`](hyp:hg). Then [The binary residual score is jointly measurable for every measurable regression version](goal).

The conclusion in notation is `Measurable fun o => binaryMeanScore o (g o.1)`. -/
lemma score_measurable {Z : Type*} [MeasurableSpace Z]
    (g : Z → ℝ) (hg : Measurable g) :
    Measurable (fun o : Z × Bool => binaryMeanScore o (g o.1)) := by
  have hY : Measurable (fun y : Bool => if y then (1 : ℝ) else 0) := measurable_of_countable _
  exact (hY.comp measurable_snd).sub (hg.comp measurable_fst)

/-- Assume [`p` represents the density of `P` relative to `(continuousReference μX)`](hyp:hp); [`l` is positive](hyp:hl); [`u` is nonnegative](hyp:hu); [for almost every `o ∂continuousReference μX`, `l / 2` is at most `p o` and `p o` is at most `2 * u`](hyp:hb). Then [The actual selected APE regression gives an integrable residual under each actual candidate law](goal). -/
lemma candidate_score_integrable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (p : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p) (l u : ℝ) (hl : 0 < l) (hu : 0 ≤ u)
    (hb : ∀ᵐ o ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper) :
    Integrable (fun o => binaryMeanScore o (Definitions.selectedGamma continuousGammaSlice p o.1))
      (P : Measure ((X × ℝ) × Bool)) := by
  have hGamma := (candidate_nuisance_memLp μX P p (fun _ => 0) hp l u hl hu hb h).1
  have hGI := hGamma.integrable (by norm_num)
  have hPull : Integrable (fun o => Definitions.selectedGamma continuousGammaSlice p o.1)
      (P : Measure ((X × ℝ) × Bool)) := hGI.comp_measurable measurable_fst
  have hY : Measurable (fun y : Bool => if y then (1 : ℝ) else 0) := measurable_of_countable _
  have hYI : Integrable (fun o : (X × ℝ) × Bool => if o.2 then (1 : ℝ) else 0) (P : Measure _) := by
    apply Integrable.of_bound (hY.comp measurable_snd).aestronglyMeasurable 1
    exact ae_of_all _ fun o => by
      by_cases hy : o.2 = true <;> simp [hy]
  exact hYI.sub hPull

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) P p`)](hyp:hp); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) R r`)](hyp:hr); [positivity of `l`](hyp:hl); [nonnegativity of `u`](hyp:hu); [the almost-everywhere bounds `∀ᵐ (o : (X × ℝ) × Bool) ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u`](hyp:hP); [the almost-everywhere bounds `∀ᵐ (o : (X × ℝ) × Bool) ∂continuousReference μX, l / 2 ≤ r o ∧ r o ≤ 2 * u`](hyp:hR). Then [Every second candidate's mixed-bias integrand is integrable under the first actual law](goal).

In notation: `Integrable (fun o => Definitions.selectedAlpha (apeAlphaSlice τ) r q o.1 * (binaryMeanScore o (Definitions.selectedGamma continuousGammaSlice r o.1) - binaryMeanScore o (Definitions.selectedGamma continuousGammaSlice p o.1))) ↑P`. -/
lemma ordered_mixed_integrable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P R : ProbabilityMeasure ((X × ℝ) × Bool)) (p r : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p) (hr : RepresentsDensity (continuousReference μX) R r)
    (q : X × ℝ → ℝ) (l u : ℝ) (hl : 0 < l) (hu : 0 ≤ u)
    (hP : ∀ᵐ o ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u)
    (hR : ∀ᵐ o ∂continuousReference μX, l / 2 ≤ r o ∧ r o ≤ 2 * u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper) :
    Integrable (fun o => Definitions.selectedAlpha (apeAlphaSlice τ) r q o.1 *
      (binaryMeanScore o (Definitions.selectedGamma continuousGammaSlice r o.1) -
        binaryMeanScore o (Definitions.selectedGamma continuousGammaSlice p o.1)))
      (P : Measure ((X × ℝ) × Bool)) := by
  have hNP := nuisance_measurable p q hp.1 h
  have hNR := nuisance_measurable r q hr.1 h
  have hBP := nuisance_bounds μX p q l u hl hu hP h
  have hBR := nuisance_bounds μX r q l u hl hu hR h
  have hAC := Measure.absolutelyContinuous_of_le_smul (candidate_measure_domination μX P p hp l u hl hP).1
  have hPullA := ae_of_ae_map measurable_fst.aemeasurable ((hBR.mono fun _ hz => hz.2).filter_mono hAC.ae_le)
  have hPullP := ae_of_ae_map measurable_fst.aemeasurable ((hBP.mono fun _ hz => hz.1).filter_mono hAC.ae_le)
  have hPullR := ae_of_ae_map measurable_fst.aemeasurable ((hBR.mono fun _ hz => hz.1).filter_mono hAC.ae_le)
  have hMeas := (hNR.2.comp measurable_fst).mul
    ((score_measurable _ hNR.1).sub (score_measurable _ hNP.1))
  apply Integrable.of_bound hMeas.aestronglyMeasurable ((1 + (4 * u / lower) / l) * 2)
  filter_upwards [hPullA,hPullP,hPullR] with o ha hp hr
  change |Definitions.selectedAlpha (apeAlphaSlice τ) r q o.1 *
    (binaryMeanScore o (Definitions.selectedGamma continuousGammaSlice r o.1) -
      binaryMeanScore o (Definitions.selectedGamma continuousGammaSlice p o.1))| ≤ _
  have hDiffEq : binaryMeanScore o (Definitions.selectedGamma continuousGammaSlice r o.1) -
      binaryMeanScore o (Definitions.selectedGamma continuousGammaSlice p o.1) =
      Definitions.selectedGamma continuousGammaSlice p o.1 - Definitions.selectedGamma continuousGammaSlice r o.1 := by
    unfold binaryMeanScore
    ring
  have hDiff : |binaryMeanScore o (Definitions.selectedGamma continuousGammaSlice r o.1) -
      binaryMeanScore o (Definitions.selectedGamma continuousGammaSlice p o.1)| ≤ 2 := by
    rw [hDiffEq]
    exact (abs_sub _ _).trans (by linarith)
  rw [abs_mul]
  exact mul_le_mul ha hDiff (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- Assume [positivity of `l`](hyp:hl); [nonnegativity of `u`](hyp:hu); [every model pair having its indicated density representation, density bounds, and training-marginal target (`∀ PQ ∈ model, RepresentsDensity (continuousReference μX) PQ.1 (p PQ.1) ∧ (∀ᵐ (o : (X × ℝ) × Bool) ∂continuousReference μX, l / 2 ≤ p PQ.1 o ∧ p PQ.1 o ≤ 2 * u) ∧ PQ.2 = trainingMarginal PQ.1`)](hyp:hAll). Then [The complete original integrability predicate holds for every ordered pair in a bounded coupled model](goal).

In notation: `have γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P); have α := fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (p P) (q Q); have νρ := fun P => conditionalScoreDerivative Measure.count (p P) binaryMeanScore (γ P); have νm := fun P Q z => -α P Q z * νρ P z; Assumptions.ExpectationsIntegrable model γ α νm (apeLinearMap τ) binaryMeanScore (AteRieszComponents.referenceFunctionDomain (μX.prod intervalReference))`. -/
lemma expectations_integrable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u : ℝ) (hl : 0 < l) (hu : 0 ≤ u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (p : ProbabilityMeasure ((X × ℝ) × Bool) → (X × ℝ) × Bool → ℝ)
    (q : ProbabilityMeasure (X × ℝ) → X × ℝ → ℝ)
    (hAll : ∀ PQ ∈ model, RepresentsDensity (continuousReference μX) PQ.1 (p PQ.1) ∧
      (∀ᵐ o ∂continuousReference μX, l / 2 ≤ p PQ.1 o ∧ p PQ.1 o ≤ 2 * u) ∧
      PQ.2 = trainingMarginal PQ.1) :
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (p P) (q Q)
    let νρ := fun P => conditionalScoreDerivative (Measure.count : Measure Bool) (p P) binaryMeanScore (γ P)
    let νm := fun P Q z => -α P Q z * νρ P z
    Assumptions.ExpectationsIntegrable model γ α νm (apeLinearMap τ) binaryMeanScore
      (AteRieszComponents.referenceFunctionDomain (μX.prod intervalReference)) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  dsimp only
  let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
  let α := fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (p P) (q Q)
  let νρ := fun P => conditionalScoreDerivative (Measure.count : Measure Bool) (p P) binaryMeanScore (γ P)
  let νm := fun P Q z => -α P Q z * νρ P z
  intro PQ hPQ
  obtain ⟨hRep,hBounds,hQ⟩ := hAll PQ hPQ
  have hDer := WadTargetComponents.population_score_derivatives (μX.prod intervalReference)
    PQ.1 (p PQ.1) hRep (γ PQ.1)
  have hWAE : α PQ.1 PQ.2 =ᵐ[(trainingMarginal PQ.1 : Measure (X × ℝ))] νm PQ.1 PQ.2 := by
    filter_upwards [hDer] with z hz
    change α PQ.1 PQ.2 z = -α PQ.1 PQ.2 z * νρ PQ.1 z
    have hz' : νρ PQ.1 z = -1 := hz.1
    rw [hz']
    ring
  refine ⟨?_, candidate_score_integrable μX PQ.1 (p PQ.1) hRep l u hl hu hBounds h, ?_⟩
  · intro f hf
    have hI := actual_population_riesz_pairing μX PQ.1 (p PQ.1) hRep (q PQ.2)
      l u hl hu hBounds h f hf.1 hf.2
    refine ⟨?_, hI.2.1.congr (hWAE.mono fun z hz => congrArg (fun a => f z * a) hz)⟩
    rw [hQ]
    exact hI.1
  · intro RS hRS
    obtain ⟨hRepR,hBoundsR,_⟩ := hAll RS hRS
    exact ordered_mixed_integrable μX PQ.1 RS.1 (p PQ.1) (p RS.1) hRep hRepR
      (q RS.2) l u hl hu hBounds hBoundsR h

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hp), and [a positive ordered density box holding almost everywhere for the anchor presentation (`Assumptions.ApeAnchorBounded μX phat l u`)](hyp:hb). Then [The full expectation predicate holds on the exact unchanged APE model for every radius](goal).

The conclusion in notation is `have p := anchoredApplicationDensity (continuousReference μX) (fun x => True) Phat phat; have q := applicationDensity (μX.prod intervalReference) fun x => True; have laws := applicationLawClass (continuousReference μX) (fun x => True) phat r (l / 2) (2 * u); have model := noShiftLocalModel laws; have γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P); have α := fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (p P) (q Q); have νρ := fun P => conditionalScoreDerivative Measure.count (p P) binaryMeanScore (γ P); have νm := fun P Q z => -α P Q z * νρ P z; Assumptions.ExpectationsIntegrable model γ α νm (apeLinearMap τ) binaryMeanScore (AteRieszComponents.referenceFunctionDomain (μX.prod intervalReference))`. -/
lemma original_model_expectations_integrable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u r : ℝ)
    (hb : Assumptions.ApeAnchorBounded μX phat l u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper) :
    let p := anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let laws := applicationLawClass (continuousReference μX) (fun _ => True) phat r (l / 2) (2 * u)
    let model := noShiftLocalModel laws
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (p P) (q Q)
    let νρ := fun P => conditionalScoreDerivative (Measure.count : Measure Bool) (p P) binaryMeanScore (γ P)
    let νm := fun P Q z => -α P Q z * νρ P z
    Assumptions.ExpectationsIntegrable model γ α νm (apeLinearMap τ) binaryMeanScore
      (AteRieszComponents.referenceFunctionDomain (μX.prod intervalReference)) := by
  dsimp only
  apply expectations_integrable μX l u hb.1 (hb.1.le.trans hb.2.1) h
  intro PQ hPQ
  have hSel := selected_candidate μX Phat phat hp l u r PQ.1 hPQ.1
  exact ⟨hSel.1, hSel.2.2, hPQ.2⟩

/-- Assume [`phat` represents the density of `Phat` relative to `(continuousReference μX)`](hyp:hp); [`l` is positive](hyp:hl). Then [Every candidate in the original APE model satisfies the actual conditional residual moment equation](goal). -/
lemma original_model_score_moment {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u r : ℝ) (hl : 0 < l) :
    let p := anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat
    let laws := applicationLawClass (continuousReference μX) (fun _ => True) phat r (l / 2) (2 * u)
    ∀ P ∈ laws, Definitions.ScoreMoment P
      (fun R => Definitions.selectedGamma continuousGammaSlice (p R)) binaryMeanScore := by
  dsimp only
  intro P hP
  have hSel := selected_candidate μX Phat phat hp l u r P hP
  exact WadTargetComponents.raw_score_moment μX P _ hSel.1 l u hl hSel.2.2

end Papers.GeneralFunctional.ApeBoundedApplication.Riesz

namespace Papers.GeneralFunctional.ApeBoundedApplication.Target
open ApeBoundedApplication.Policy ApeBoundedApplication.PopulationTransport ApeBoundedApplication.Riesz

/-- With [the assertion `pred z` holding almost everywhere under `μX.prod intervalReference`](hyp:hp), [The original policy preserves joint reference-almost-everywhere assertions at admitted doses](goal). -/
lemma policy_ae {X : Type*} [MeasurableSpace X] (μX : Measure X) [SFinite μX]
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper)
    {pred : X × ℝ → Prop} (hp : ∀ᵐ z ∂μX.prod intervalReference, pred z) :
    ∀ᵐ z ∂μX.prod intervalReference, pred (z.1, τ z.2) := by
  have hPull := (joint_quasiMeasurePreserving μX h).1.ae hp
  have hd := (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).ae
    (ae_restrict_mem measurableSet_Icc : ∀ᵐ d ∂intervalReference, d ∈ Set.Icc (0 : ℝ) 1)
  filter_upwards [hPull,hd] with z hz hzin
  change pred (z.1, intervalPolicy τ z.2) at hz
  rwa [intervalPolicy_eq hzin] at hz

/-- Assume [`f` equals `g` almost everywhere under `μX.prod intervalReference`](hyp:hfg). Then [Policy evaluation preserves equality of arbitrary reference-almost-everywhere function versions](goal). -/
lemma policy_comp_congr_ae {X : Type*} [MeasurableSpace X] (μX : Measure X) [SFinite μX]
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper)
    (f g : X × ℝ → ℝ) (hfg : f =ᵐ[μX.prod intervalReference] g) :
    (fun z : X × ℝ => f (z.1, τ z.2)) =ᵐ[μX.prod intervalReference]
      (fun z => g (z.1, τ z.2)) := policy_ae μX h hfg

/-- With [almost-everywhere equality of `p` and `p'` under `continuousReference μX`](hyp:heq), [Both original nuisances respect density-version equality,including the inverse-policy density evaluations](goal). -/
lemma nuisance_congr_ae {X : Type*} [MeasurableSpace X] (μX : Measure X) [SFinite μX]
    (p p' : (X × ℝ) × Bool → ℝ) (q q' : X × ℝ → ℝ)
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper)
    (heq : p =ᵐ[continuousReference μX] p') :
    Definitions.selectedGamma continuousGammaSlice p =ᵐ[μX.prod intervalReference]
      Definitions.selectedGamma continuousGammaSlice p' ∧
    Definitions.selectedAlpha (apeAlphaSlice τ) p q =ᵐ[μX.prod intervalReference]
      Definitions.selectedAlpha (apeAlphaSlice τ) p' q' := by
  have hz := (Measure.ae_ae_of_ae_prod heq).mono fun z hz => Measure.ae_count_iff.mp hz
  have hi := (joint_quasiMeasurePreserving μX h).2.ae hz
  constructor
  · filter_upwards [hz] with z hz
    change p (z,true) / (p (z,false) + p (z,true)) = p' (z,true) / (p' (z,false) + p' (z,true))
    rw [hz false,hz true]
  · filter_upwards [hz,hi] with z hz hi
    rw [alpha_formula,alpha_formula]
    dsimp only [continuousMass]
    rw [hz false,hz true,hi false,hi true]

/-- Assume [almost-everywhere equality `f =ᵐ[μX.prod intervalReference] g`](hyp:hfg). Then [The original policy-difference map respects reference-almost-everywhere regression equality](goal).

In notation: `(fun z => apeLinearMap τ z f) =ᵐ[μX.prod intervalReference] fun z => apeLinearMap τ z g`. -/
lemma linear_map_congr_ae {X : Type*} [MeasurableSpace X] (μX : Measure X) [SFinite μX]
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper)
    (f g : X × ℝ → ℝ) (hfg : f =ᵐ[μX.prod intervalReference] g) :
    (fun z => apeLinearMap τ z f) =ᵐ[μX.prod intervalReference] (fun z => apeLinearMap τ z g) := by
  have hc := policy_comp_congr_ae μX h f g hfg
  filter_upwards [hc,hfg] with z hc hz
  exact congrArg₂ (· - ·) hc hz

/-- Assume [measurability of `p`](hyp:hp), and [positivity `0 < l`](hyp:hl), and [nonnegativity `0 ≤ u`](hyp:hu), and [the almost-everywhere bounds `∀ᵐ o ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u`](hyp:hb). Then [The raw policy-difference integrand is reference-integrable and bounded without global policy measurability](goal).

The conclusion in notation is `Integrable (fun z => apeLinearMap τ z (Definitions.selectedGamma continuousGammaSlice p)) (μX.prod intervalReference) ∧ ∀ᵐ (z : X × ℝ) ∂μX.prod intervalReference, |apeLinearMap τ z (Definitions.selectedGamma continuousGammaSlice p)| ≤ 2`. -/
lemma linear_map_reference_data {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × Bool → ℝ)
    (hp : Measurable p) (l u : ℝ) (hl : 0 < l) (hu : 0 ≤ u)
    (hb : ∀ᵐ o ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper) :
    Integrable (fun z => apeLinearMap τ z (Definitions.selectedGamma continuousGammaSlice p))
      (μX.prod intervalReference) ∧
    ∀ᵐ z ∂μX.prod intervalReference,
      |apeLinearMap τ z (Definitions.selectedGamma continuousGammaSlice p)| ≤ 2 := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  let g := Definitions.selectedGamma continuousGammaSlice p
  let T := fun z : X × ℝ => (z.1, intervalPolicy τ z.2)
  have hg : Measurable g := (nuisance_measurable p (fun _ => 0) hp h).1
  have hB := (nuisance_bounds μX p (fun _ => 0) l u hl hu hb h).mono fun z hz => hz.1
  have hBT := policy_ae μX h hB
  have hBound : ∀ᵐ z ∂μX.prod intervalReference, |apeLinearMap τ z g| ≤ 2 := by
    filter_upwards [hB,hBT] with z hz ht
    exact (abs_sub _ _).trans (by linarith)
  have hMeas : Measurable (fun z => g (T z) - g z) :=
    (hg.comp (measurable_fst.prodMk ((intervalPolicy_measurable h).comp measurable_snd))).sub hg
  have hd := (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).ae
    (ae_restrict_mem measurableSet_Icc : ∀ᵐ d ∂intervalReference, d ∈ Set.Icc (0 : ℝ) 1)
  have hEq : (fun z => g (T z) - g z) =ᵐ[μX.prod intervalReference] (fun z => apeLinearMap τ z g) :=
    hd.mono fun z hz => by change g (z.1, intervalPolicy τ z.2) - g z = _; rw [intervalPolicy_eq hz]; rfl
  exact ⟨Integrable.of_bound (hMeas.aestronglyMeasurable.congr hEq) 2
    (hBound.mono fun z hz => by simpa only [Real.norm_eq_abs] using hz),hBound⟩

/-- Assume [`p` represents the density of `P` relative to `(continuousReference μX)`](hyp:hp); [`l` is positive](hyp:hl); [`u` is nonnegative](hyp:hu); [for almost every `o ∂continuousReference μX`, `l / 2` is at most `p o` and `p o` is at most `2 * u`](hyp:hb). Then [The fixed statistical target equals the raw candidate's framework integral after establishing integrability](goal). -/
lemma actual_target_raw_agreement {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (p : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p) (l u : ℝ) (hl : 0 < l) (hu : 0 ≤ u)
    (hb : ∀ᵐ o ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper) :
    let p₀ := applicationDensity (continuousReference μX) (fun _ => True) P
    Integrable (fun o => apeLinearMap τ o.1 (Definitions.selectedGamma continuousGammaSlice p))
      (P : Measure ((X × ℝ) × Bool)) ∧
    Integrable (fun o => apeLinearMap τ o.1 (Definitions.selectedGamma continuousGammaSlice p₀))
      (P : Measure ((X × ℝ) × Bool)) ∧
    Definitions.ApeTarget μX P τ =
      ∫ z, apeLinearMap τ z (Definitions.selectedGamma continuousGammaSlice p)
        ∂(trainingMarginal P : Measure (X × ℝ)) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  let : SigmaFinite (continuousReference μX) := by unfold continuousReference; infer_instance
  let p₀ := applicationDensity (continuousReference μX) (fun _ => True) P
  let g₀ := Definitions.selectedGamma continuousGammaSlice p₀
  let g := Definitions.selectedGamma continuousGammaSlice p
  have hAE := ApplicationDensityComponents.application_density_ae (continuousReference μX) (fun _ => True) P p hp
  have hGamma := (nuisance_congr_ae μX p₀ p (fun _ => 0) (fun _ => 0) h hAE).1
  have hMapAE := linear_map_congr_ae μX h g₀ g hGamma
  have hMRep := continuous_mass_represents μX P p hp
  have hAC : (trainingMarginal P : Measure (X × ℝ)) ≪ μX.prod intervalReference := by
    rw [← hMRep.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hEqQ := hMapAE.filter_mono hAC.ae_le
  have hEqP : (fun o : (X × ℝ) × Bool => apeLinearMap τ o.1 g₀) =ᵐ[(P : Measure ((X × ℝ) × Bool))]
      (fun o => apeLinearMap τ o.1 g) := ae_of_ae_map measurable_fst.aemeasurable hEqQ
  have hRefLp := (reference_nuisance_memLp μX p (fun _ => 0) hp.1 l u hl hu hb h).1
  have hgMeas := (nuisance_measurable p (fun _ => 0) hp.1 h).1
  have hIZ := (actual_population_riesz_pairing μX P p hp (fun _ => 0) l u hl hu hb h g hgMeas hRefLp).1
  have hIP : Integrable (fun o => apeLinearMap τ o.1 g) (P : Measure ((X × ℝ) × Bool)) :=
    hIZ.comp_measurable measurable_fst
  have hMap : (∫ z, apeLinearMap τ z g ∂(trainingMarginal P : Measure (X × ℝ))) =
      ∫ o, apeLinearMap τ o.1 g ∂(P : Measure ((X × ℝ) × Bool)) :=
    integral_map measurable_fst.aemeasurable hIZ.aestronglyMeasurable
  refine ⟨hIP,hIP.congr hEqP.symm,?_⟩
  change (∫ o, apeLinearMap τ o.1 g₀ ∂(P : Measure ((X × ℝ) × Bool))) = _
  exact (integral_congr_ae hEqP).trans hMap.symm

/-- Assume [`phat` represents the density of `Phat` relative to `(continuousReference μX)`](hyp:hp); [`phat` lies almost everywhere between `l` and `u` under the continuous reference based on `μX`, with `l` positive and no greater than `u`](hyp:hb). Then [The actual fixed APE target agrees with Cs on the exact unchanged original coupled model](goal). -/
lemma original_model_actual_target_agreement {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u r : ℝ)
    (hb : Assumptions.ApeAnchorBounded μX phat l u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper) :
    let p := anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat
    let laws := applicationLawClass (continuousReference μX) (fun _ => True) phat r (l / 2) (2 * u)
    let model := noShiftLocalModel laws
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    ∀ PQ ∈ model, Definitions.ApeTarget μX PQ.1 τ =
      Definitions.CsTargetFunctional (apeLinearMap τ) γ PQ.1 PQ.2 := by
  dsimp only
  intro PQ hPQ
  have hSel := selected_candidate μX Phat phat hp l u r PQ.1 hPQ.1
  have hAgree := (actual_target_raw_agreement μX PQ.1 _ hSel.1 l u hb.1
    (hb.1.le.trans hb.2.1) hSel.2.2 h).2.2
  simpa only [Definitions.CsTargetFunctional,hPQ.2] using hAgree

/-- Assume [measurability of `p`](hyp:hp), and [the density representation `RepresentsDensity (μX.prod intervalReference) Q q`](hyp:hq), and [positivity `0 < l`](hyp:hl), and [nonnegativity `0 ≤ u`](hyp:hu), and [the almost-everywhere bounds `∀ᵐ o ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u`](hyp:hb). Then [Physical target density remains inside the absolutely integrable slice formula for any represented target law](goal).

The conclusion in notation is `have F := fun z => apeLinearMap τ z (Definitions.selectedGamma continuousGammaSlice p); Integrable F ↑Q ∧ Integrable (fun x => ∫ (d : ℝ), F (x, d) * q (x, d) ∂intervalReference) μX ∧ ∫ (z : X × ℝ), F z ∂↑Q = ∫ (x : X), ∫ (d : ℝ), F (x, d) * q (x, d) ∂intervalReference ∂μX`. -/
lemma physical_slice_formula {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × Bool → ℝ) (hp : Measurable p)
    (Q : ProbabilityMeasure (X × ℝ)) (q : X × ℝ → ℝ)
    (hq : RepresentsDensity (μX.prod intervalReference) Q q)
    (l u : ℝ) (hl : 0 < l) (hu : 0 ≤ u)
    (hb : ∀ᵐ o ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper) :
    let F := fun z => apeLinearMap τ z (Definitions.selectedGamma continuousGammaSlice p)
    Integrable F (Q : Measure (X × ℝ)) ∧
    Integrable (fun x => ∫ d, F (x,d) * q (x,d) ∂intervalReference) μX ∧
    (∫ z, F z ∂(Q : Measure (X × ℝ))) =
      ∫ x, (∫ d, F (x,d) * q (x,d) ∂intervalReference) ∂μX := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  dsimp only
  let F := fun z => apeLinearMap τ z (Definitions.selectedGamma continuousGammaSlice p)
  have hF := linear_map_reference_data μX p hp l u hl hu hb h
  have hAC : (Q : Measure (X × ℝ)) ≪ μX.prod intervalReference := by
    rw [← hq.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hFQ : Integrable F (Q : Measure (X × ℝ)) := Integrable.of_bound
    (hF.1.aestronglyMeasurable.mono_ac hAC) 2
    ((hF.2.filter_mono hAC.ae_le).mono fun z hz => by simpa only [Real.norm_eq_abs] using hz)
  have hFI := (GeneralUpperBiasComponents.represented_integrable_iff _ Q q F hq).mp hFQ
  refine ⟨hFQ,hFI.integral_prod_left,?_⟩
  rw [GeneralUpperBiasComponents.represented_integral _ Q q F hq]
  exact integral_prod _ hFI

/-- For [the dose policy `τ`](hyp:τ), [the covariate evaluation point `x`](hyp:x), [the raw training density `p`](hyp:p), [the raw target density `q`](hyp:q), define [the interval integral of the regression at policy dose τ d minus the regression at dose d, weighted by the raw target section q](goal).

The physical APE slice integral keeps the actual target density on the dose fibre. -/
noncomputable def slicePhi {X : Type*} (τ : ℝ → ℝ) (x : X)
    (p : ℝ × Bool → ℝ) (q : ℝ → ℝ) : ℝ :=
  ∫ d, (continuousGammaSlice x p (τ d) - continuousGammaSlice x p d) * q d ∂intervalReference

/-- Assume [the almost-everywhere identities `∀ᵐ x ∂μX, (fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ continuousSliceClass l u`](hyp:hSlices). Then [Admitted continuous slices give joint almost-everywhere bounds without changing the raw presentation](goal).

The conclusion in notation is `∀ᵐ (o : (X × ℝ) × Bool) ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u`. -/
lemma slice_bounds_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × Bool → ℝ) (l u : ℝ)
    (hSlices : ∀ᵐ x ∂μX, (fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ continuousSliceClass l u) :
    ∀ᵐ o ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  have hx := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae hSlices
  have hd := (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).ae
    (ae_restrict_mem measurableSet_Icc : ∀ᵐ d ∂intervalReference, d ∈ Set.Icc (0 : ℝ) 1)
  have hz : ∀ᵐ z ∂μX.prod intervalReference, ∀ y : Bool, l / 2 ≤ p (z,y) ∧ p (z,y) ≤ 2 * u := by
    filter_upwards [hx,hd] with z hz hdin
    exact hz.2 z.2 hdin
  have ho := (Measure.quasiMeasurePreserving_fst (μ := μX.prod intervalReference)
    (ν := (Measure.count : Measure Bool))).ae hz
  exact ho.mono fun o ho => ho o.2

/-- With [strict positivity of `l`](hyp:hl); [nonnegativity of `u`](hyp:hu); [for every `PQ ∈ model`, `(p PQ.1)` representing the density of `PQ.1` relative to `(continuousReference μX)`](hyp:hAll), [Every admitted density presentation has an absolutely integrable slice-target integrand, and the actual target equals its integral over the first-coordinate reference using the same raw density sections](goal).

The complete original target-slice predicate holds for every admitted presentation of any represented model. -/
lemma target_slice_integral {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u : ℝ) (hl : 0 < l) (hu : 0 ≤ u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (p : ProbabilityMeasure ((X × ℝ) × Bool) → (X × ℝ) × Bool → ℝ)
    (hAll : ∀ PQ ∈ model, RepresentsDensity (continuousReference μX) PQ.1 (p PQ.1)) :
    Assumptions.TargetSliceIntegral μX intervalReference (Measure.count : Measure Bool)
      (continuousSliceClass l u) model (apeLinearMap τ)
      (fun P => Definitions.selectedGamma continuousGammaSlice (p P)) (slicePhi τ) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  let : SigmaFinite (continuousReference μX) := by unfold continuousReference; infer_instance
  intro P Q pr qr hAdm
  have hRep := hAll (P,Q) hAdm.1
  have hRaw : RepresentsDensity (continuousReference μX) P pr := hAdm.2.1
  have hQRaw := hAdm.2.2.1
  have hSlices := hAdm.2.2.2.mono fun x hx => hx.1
  have hBounds := slice_bounds_ae μX pr l u hSlices
  have hAE : p P =ᵐ[continuousReference μX] pr :=
    (ApplicationDensityComponents.density_rn_toReal_ae _ P _ hRep).symm.trans
      (ApplicationDensityComponents.density_rn_toReal_ae _ P pr hRaw)
  have hGamma := (nuisance_congr_ae μX (p P) pr (fun _ => 0) qr h hAE).1
  have hMap := linear_map_congr_ae μX h _ _ hGamma
  have hAC : (Q : Measure (X × ℝ)) ≪ μX.prod intervalReference := by
    rw [← hQRaw.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hPhys := physical_slice_formula μX pr hRaw.1 Q qr hQRaw l u hl hu hBounds h
  refine ⟨hPhys.2.1,?_⟩
  exact (integral_congr_ae (hMap.filter_mono hAC.ae_le)).trans hPhys.2.2

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) Phat phat`)](hyp:hp); [the APE anchor density lower and upper bounds (`Assumptions.ApeAnchorBounded μX phat l u`)](hyp:hb). Then [The full physical target-slice predicate holds on T11's exact original selector and coupled model](goal).

In notation: `have p := anchoredApplicationDensity (continuousReference μX) (fun x => True) Phat phat; have laws := applicationLawClass (continuousReference μX) (fun x => True) phat r (l / 2) (2 * u); have model := noShiftLocalModel laws; Assumptions.TargetSliceIntegral μX intervalReference Measure.count (continuousSliceClass l u) model (apeLinearMap τ) (fun P => Definitions.selectedGamma continuousGammaSlice (p P)) (ApeBoundedApplication.Target.slicePhi τ)`. -/
lemma original_model_target_slice_integral {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u r : ℝ)
    (hb : Assumptions.ApeAnchorBounded μX phat l u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper) :
    let p := anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat
    let laws := applicationLawClass (continuousReference μX) (fun _ => True) phat r (l / 2) (2 * u)
    let model := noShiftLocalModel laws
    Assumptions.TargetSliceIntegral μX intervalReference (Measure.count : Measure Bool)
      (continuousSliceClass l u) model (apeLinearMap τ)
      (fun P => Definitions.selectedGamma continuousGammaSlice (p P)) (slicePhi τ) := by
  dsimp only
  apply target_slice_integral μX l u hb.1 (hb.1.le.trans hb.2.1) h
  intro PQ hPQ
  exact (selected_candidate μX Phat phat hp l u r PQ.1 hPQ.1).1

end Papers.GeneralFunctional.ApeBoundedApplication.Target

namespace Papers.GeneralFunctional.ApeBoundedApplication.OwnerSlice
open ApeBoundedApplication.Policy ApeBoundedApplication.PopulationTransport ApeBoundedApplication.Riesz ApeBoundedApplication.Target

/-- Assume [positivity of `l`](hyp:hl); [nonnegativity of `u`](hyp:hu); [membership `p ∈ continuousSliceClass l u`](hyp:hp); [membership `d ∈ Set.Icc 0 1`](hyp:hd). Then [Every original admitted dose slice gives finite bounds for both unchanged nuisance versions](goal).

In notation: `|continuousGammaSlice x p d| ≤ 1 ∧ |apeAlphaSlice τ x p q d| ≤ 1 + 4 * u / lower / l`. -/
lemma slice_nuisance_bounds {X : Type*} (x : X) (p : ℝ × Bool → ℝ) (q : ℝ → ℝ)
    (l u : ℝ) (hl : 0 < l) (hu : 0 ≤ u) (hp : p ∈ continuousSliceClass l u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper)
    (d : ℝ) (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    |continuousGammaSlice x p d| ≤ 1 ∧
    |apeAlphaSlice τ x p q d| ≤ 1 + (4 * u / lower) / l := by
  have hLower : 0 < lower := h.2.2.1
  have hdInv := (inverse_spec h hd).1
  have hMass : l ≤ p (d,false) + p (d,true) := by
    linarith [(hp.2 d hd false).1,(hp.2 d hd true).1]
  have hPos : 0 < p (d,false) + p (d,true) := hl.trans_le hMass
  have hInvPos : 0 ≤ p (policyInverse τ d,false) + p (policyInverse τ d,true) := by
    linarith [(hp.2 _ hdInv false).1,(hp.2 _ hdInv true).1]
  have hInvUpper : p (policyInverse τ d,false) + p (policyInverse τ d,true) ≤ 4 * u := by
    linarith [(hp.2 _ hdInv false).2,(hp.2 _ hdInv true).2]
  have hJ := inverse_jacobian_pos h hd
  have hRatioNonneg : 0 ≤ (p (policyInverse τ d,false) + p (policyInverse τ d,true)) /
      |derivWithin τ (Set.Icc 0 1) (policyInverse τ d)| / (p (d,false) + p (d,true)) :=
    div_nonneg (div_nonneg hInvPos hJ.le) hPos.le
  have hTBound := (div_le_div_of_nonneg_right hInvUpper hJ.le).trans
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * u) hLower (inverse_jacobian_bounds h hd).1)
  have hRatioBound := (div_le_div_of_nonneg_right hTBound hPos.le).trans
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * u / lower) hl hMass)
  constructor
  · change |p (d,true) / (p (d,false) + p (d,true))| ≤ 1
    rw [abs_of_nonneg (div_nonneg (by linarith [(hp.2 d hd true).1]) hPos.le)]
    exact (div_le_one hPos).mpr (by linarith [(hp.2 d hd false).1])
  · unfold apeAlphaSlice
    rw [← div_div]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hRatioNonneg,abs_one]; linarith)

/-- Assume [measurability of `p`](hyp:hp). Then [Both local nuisance versions are globally measurable from the supplied measurable raw slice](goal).

The conclusion in notation is `Measurable (continuousGammaSlice x p) ∧ Measurable (apeAlphaSlice τ x p q)`. -/
lemma slice_nuisance_measurable {X : Type*} (x : X) (p : ℝ × Bool → ℝ) (q : ℝ → ℝ)
    (hp : Measurable p) {τ : ℝ → ℝ} {lower upper : ℝ}
    (h : Assumptions.ApePolicyRegularity τ lower upper) :
    Measurable (continuousGammaSlice x p) ∧ Measurable (apeAlphaSlice τ x p q) := by
  have hF := hp.comp (measurable_id.prodMk (measurable_const : Measurable (fun _ : ℝ => false)))
  have hT := hp.comp (measurable_id.prodMk (measurable_const : Measurable (fun _ : ℝ => true)))
  have hIF := hp.comp ((inverse_measurable h).prodMk (measurable_const : Measurable (fun _ : ℝ => false)))
  have hIT := hp.comp ((inverse_measurable h).prodMk (measurable_const : Measurable (fun _ : ℝ => true)))
  exact ⟨hT.div (hF.add hT), ((hIF.add hIT).div
    (((absolute_derivative_measurable h).comp (inverse_measurable h)).mul (hF.add hT))).sub measurable_const⟩

/-- With [strict positivity of `l`](hyp:hl); [nonnegativity of `u`](hyp:hu); [membership of `p` in `continuousSliceClass l u`](hyp:hp); [measurability of `p`](hyp:hm), [Both measurable local nuisance versions lie in L2 on the original treatment interval](goal). -/
lemma slice_nuisance_memLp {X : Type*} (x : X) (p : ℝ × Bool → ℝ) (q : ℝ → ℝ)
    (l u : ℝ) (hl : 0 < l) (hu : 0 ≤ u) (hp : p ∈ continuousSliceClass l u) (hm : Measurable p)
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper) :
    MemLp (continuousGammaSlice x p) 2 intervalReference ∧
    MemLp (apeAlphaSlice τ x p q) 2 intervalReference := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  have hMeas := slice_nuisance_measurable x p q hm h
  have hBound : ∀ᵐ d ∂intervalReference,
      |continuousGammaSlice x p d| ≤ 1 ∧ |apeAlphaSlice τ x p q d| ≤ 1 + (4 * u / lower) / l := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with d hd
    exact slice_nuisance_bounds x p q l u hl hu hp h d hd
  exact ⟨MemLp.of_bound hMeas.1.aestronglyMeasurable 1
      (hBound.mono fun d hd => by simpa only [Real.norm_eq_abs] using hd.1),
    MemLp.of_bound hMeas.2.aestronglyMeasurable (1 + (4 * u / lower) / l)
      (hBound.mono fun d hd => by simpa only [Real.norm_eq_abs] using hd.2)⟩

/-- Assume [`l` is positive](hyp:hl); [`u` is nonnegative](hyp:hu); [`p` belongs to `continuousSliceClass l u`](hyp:hp); [`p` is measurable](hyp:hm). Then [The same local selected L2 classes admit the exact original raw nuisance versions](goal). -/
lemma selected_slice_versions {X : Type*} (x : X) (p : ℝ × Bool → ℝ) (q : ℝ → ℝ)
    (l u : ℝ) (hl : 0 < l) (hu : 0 ≤ u) (hp : p ∈ continuousSliceClass l u) (hm : Measurable p)
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper) :
    Assumptions.IsSelectedL2Version intervalReference
      (selectedFunctionClass intervalReference (continuousGammaSlice x p)) (continuousGammaSlice x p) ∧
    Assumptions.IsSelectedL2Version intervalReference
      (selectedFunctionClass intervalReference (apeAlphaSlice τ x p q)) (apeAlphaSlice τ x p q) := by
  have hMeas := slice_nuisance_measurable x p q hm h
  have hLp := slice_nuisance_memLp x p q l u hl hu hp hm h
  exact ⟨AteOwnerSliceComponents.selected_class_version _ _ hMeas.1 hLp.1,
    AteOwnerSliceComponents.selected_class_version _ _ hMeas.2 hLp.2⟩

/-- Assume [positivity `0 < l`](hyp:hl), and [nonnegativity `0 ≤ u`](hyp:hu), and [the quantified bounds and implications `∀ PQ ∈ model, RepresentsDensity (continuousReference μX) PQ.1 (p PQ.1) ∧ ∀ᵐ o ∂continuousReference μX, l / 2 ≤ p PQ.1 o ∧ p PQ.1 o ≤ 2 * u`](hyp:hAll). Then [Every admissible raw density presentation gives selected versions of the global and fibre L2 regression and auxiliary classes, and both nuisances at the statistical density selectors are measurable on the full original model](goal).

The full original owner predicate holds without requiring selected densities to obey pointwise slice bounds.

The conclusion in notation is `Assumptions.BkOwner1 μX intervalReference Measure.count (continuousSliceClass l u) model (fun P => selectedFunctionClass (μX.prod intervalReference) (Definitions.selectedGamma continuousGammaSlice (p P))) (fun P Q => selectedFunctionClass (μX.prod intervalReference) (Definitions.selectedAlpha (apeAlphaSlice τ) (p P) (q Q))) (fun x h => selectedFunctionClass intervalReference (continuousGammaSlice x h)) (fun x h k => selectedFunctionClass intervalReference (apeAlphaSlice τ x h k)) continuousGammaSlice (apeAlphaSlice τ) p q`. -/
lemma owner {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u : ℝ) (hl : 0 < l) (hu : 0 ≤ u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (p : ProbabilityMeasure ((X × ℝ) × Bool) → (X × ℝ) × Bool → ℝ)
    (q : ProbabilityMeasure (X × ℝ) → X × ℝ → ℝ)
    (hAll : ∀ PQ ∈ model, RepresentsDensity (continuousReference μX) PQ.1 (p PQ.1) ∧
      ∀ᵐ o ∂continuousReference μX, l / 2 ≤ p PQ.1 o ∧ p PQ.1 o ≤ 2 * u) :
    Assumptions.BkOwner1 μX intervalReference (Measure.count : Measure Bool)
      (continuousSliceClass l u) model
      (fun P => selectedFunctionClass (μX.prod intervalReference) (Definitions.selectedGamma continuousGammaSlice (p P)))
      (fun P Q => selectedFunctionClass (μX.prod intervalReference) (Definitions.selectedAlpha (apeAlphaSlice τ) (p P) (q Q)))
      (fun x h => selectedFunctionClass intervalReference (continuousGammaSlice x h))
      (fun x h k => selectedFunctionClass intervalReference (apeAlphaSlice τ x h k))
      continuousGammaSlice (apeAlphaSlice τ) p q := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  constructor
  · intro P Q pr qr hRaw
    have hLaw := hAll (P,Q) hRaw.1
    have heq : pr =ᵐ[continuousReference μX] p P :=
      (ApplicationDensityComponents.density_rn_toReal_ae _ P pr hRaw.2.1).symm.trans
        (ApplicationDensityComponents.density_rn_toReal_ae _ P (p P) hLaw.1)
    have hN := ApeBoundedApplication.Target.nuisance_congr_ae μX pr (p P) qr (q Q) h heq
    have hMeas := nuisance_measurable pr qr hRaw.2.1.1 h
    have hLp := reference_nuisance_memLp μX (p P) (q Q) hLaw.1.1 l u hl hu hLaw.2 h
    refine ⟨AteOwnerSliceComponents.selected_class_version_of_ae _ _ _ hMeas.1 hLp.1 hN.1,
      AteOwnerSliceComponents.selected_class_version_of_ae _ _ _ hMeas.2 hLp.2 hN.2, ?_⟩
    filter_upwards [hRaw.2.2.2] with x hx
    exact selected_slice_versions x _ (fun d => qr (x,d)) l u hl hu hx.1
      (hRaw.2.1.1.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)) h
  · intro P Q hAd
    exact nuisance_measurable (p P) (q Q) (hAll (P,Q) hAd.1).1.1 h

-- keep: Currently unused saved-checkpoint/API compatibility endpoint original_model_owner_and_slice in ApeBoundedApplicationComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hp), and [a positive ordered density box holding almost everywhere for the anchor presentation (`Assumptions.ApeAnchorBounded μX phat l u`)](hyp:hb). Then [Both full owner and conditional-slice predicates hold for T11's unchanged selector and full coupled model](goal).

The conclusion in notation is `have p := anchoredApplicationDensity (continuousReference μX) (fun x => True) Phat phat; have q := applicationDensity (μX.prod intervalReference) fun x => True; have laws := applicationLawClass (continuousReference μX) (fun x => True) phat r (l / 2) (2 * u); have model := noShiftLocalModel laws; have γC := fun P => selectedFunctionClass (μX.prod intervalReference) (Definitions.selectedGamma continuousGammaSlice (p P)); have αC := fun P Q => selectedFunctionClass (μX.prod intervalReference) (Definitions.selectedAlpha (apeAlphaSlice τ) (p P) (q Q)); have Γγ := fun x h => selectedFunctionClass intervalReference (continuousGammaSlice x h); have Γα := fun x h k => selectedFunctionClass intervalReference (apeAlphaSlice τ x h k); Assumptions.BkOwner1 μX intervalReference Measure.count (continuousSliceClass l u) model γC αC Γγ Γα continuousGammaSlice (apeAlphaSlice τ) p q ∧ Assumptions.ConditionalSliceDependence μX intervalReference Measure.count (continuousSliceClass l u) model γC αC Γγ Γα continuousGammaSlice (apeAlphaSlice τ)`. -/
lemma original_model_owner_and_slice {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u r : ℝ)
    (hb : Assumptions.ApeAnchorBounded μX phat l u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper) :
    let p := anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let laws := applicationLawClass (continuousReference μX) (fun _ => True) phat r (l / 2) (2 * u)
    let model := noShiftLocalModel laws
    let γC := fun P => selectedFunctionClass (μX.prod intervalReference) (Definitions.selectedGamma continuousGammaSlice (p P))
    let αC := fun P Q => selectedFunctionClass (μX.prod intervalReference) (Definitions.selectedAlpha (apeAlphaSlice τ) (p P) (q Q))
    let Γγ := fun x h => selectedFunctionClass intervalReference (continuousGammaSlice x h)
    let Γα := fun x h k => selectedFunctionClass intervalReference (apeAlphaSlice τ x h k)
    Assumptions.BkOwner1 μX intervalReference (Measure.count : Measure Bool)
      (continuousSliceClass l u) model γC αC Γγ Γα continuousGammaSlice (apeAlphaSlice τ) p q ∧
    Assumptions.ConditionalSliceDependence μX intervalReference (Measure.count : Measure Bool)
      (continuousSliceClass l u) model γC αC Γγ Γα continuousGammaSlice (apeAlphaSlice τ) := by
  dsimp only
  have hOwner := owner μX l u hb.1 (hb.1.le.trans hb.2.1) h
    (noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l / 2) (2 * u)))
    (anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat)
    (applicationDensity (μX.prod intervalReference) (fun _ => True)) (by
      intro PQ hPQ
      have hSel := selected_candidate μX Phat phat hp l u r PQ.1 hPQ.1
      exact ⟨hSel.1,hSel.2.2⟩)
  exact ⟨hOwner, WadOwnerComponents.slice_dependence_of_owner μX (Measure.count : Measure Bool)
    _ _ _ _ _ _ _ _ hOwner⟩

/-- [The original continuous slice class is convex and contains only integrable slices](goal). -/
lemma slice_class_convex (l u : ℝ) :
    Assumptions.SliceClassConvex intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u) := by
  refine ⟨?_,fun f hf => hf.1⟩
  intro f hf g hg a b ha hb hab
  refine ⟨(hf.1.const_mul a).add (hg.1.const_mul b), ?_⟩
  intro d hd y
  have hF := hf.2 d hd y
  have hG := hg.2 d hd y
  have hL : a * (l / 2) + b * (l / 2) = l / 2 := by rw [← add_mul,hab,one_mul]
  have hU : a * (2 * u) + b * (2 * u) = 2 * u := by rw [← add_mul,hab,one_mul]
  change l / 2 ≤ a * f (d,y) + b * g (d,y) ∧ a * f (d,y) + b * g (d,y) ≤ 2 * u
  constructor
  · linarith [mul_le_mul_of_nonneg_left hF.1 ha,mul_le_mul_of_nonneg_left hG.1 hb]
  · linarith [mul_le_mul_of_nonneg_left hF.2 ha,mul_le_mul_of_nonneg_left hG.2 hb]

end Papers.GeneralFunctional.ApeBoundedApplication.OwnerSlice

namespace Papers.GeneralFunctional.ApeBoundedApplication.BoundedPresentation
open ApeBoundedApplication.Policy ApeBoundedApplication.PopulationTransport ApeBoundedApplication.Riesz ApeBoundedApplication.Target

/-- For [the real parameter `lower, upper`](hyp:lower,upper); [the function `p` with input and output type `E → ℝ`](hyp:p), [The clipped function has value max lower (min upper (p o)) at each argument o; the formula itself does not require positivity or ordering of the endpoints](goal). -/
noncomputable def clipDensity {E : Type*} (lower upper : ℝ) (p : E → ℝ) : E → ℝ :=
  fun o => max lower (min upper (p o))

/-- For [the measure `μX` on `X`](hyp:μX); [the probability law `Phat` on `((X × ℝ) × Bool)`](hyp:Phat); [the function `phat` with input and output type `(X × ℝ) × Bool → ℝ`](hyp:phat); [the real parameter `l, u`](hyp:l,u); [the probability law `P` on `((X × ℝ) × Bool)`](hyp:P), [At the anchor law, select the anchor density clipped to the bounds l and u; at any other law, select its application density and clip it to l/2 and 2u](goal). -/
noncomputable def presentation {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (Phat : ProbabilityMeasure ((X × ℝ) × Bool))
    (phat : (X × ℝ) × Bool → ℝ) (l u : ℝ)
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) : (X × ℝ) × Bool → ℝ := by
  classical
  exact if P = Phat then clipDensity l u phat else
    clipDensity (l / 2) (2 * u) (applicationDensity (continuousReference μX) (fun _ => True) P)

/-- With [measurability of `p`](hyp:hp), [Clipping preserves measurability of the raw density function](goal). -/
lemma clip_measurable {E : Type*} [MeasurableSpace E]
    (lower upper : ℝ) (p : E → ℝ) (hp : Measurable p) : Measurable (clipDensity lower upper p) :=
  measurable_const.max (measurable_const.min hp)

/-- Assume [the numerical bounds `lower ≤ upper`](hyp:hlu). Then [Clipping enforces both supplied bounds at every raw input](goal).

In notation: `lower ≤ ApeBoundedApplication.BoundedPresentation.clipDensity lower upper p o ∧ ApeBoundedApplication.BoundedPresentation.clipDensity lower upper p o ≤ upper`. -/
lemma clip_bounds {E : Type*} (lower upper : ℝ) (p : E → ℝ) (hlu : lower ≤ upper) (o : E) :
    lower ≤ clipDensity lower upper p o ∧ clipDensity lower upper p o ≤ upper := by
  exact ⟨le_max_left _ _,max_le hlu (min_le_left _ _)⟩

/-- Assume [the quantitative bound `lower ≤ p o ∧ p o ≤ upper`](hyp:hb). Then [Values already between the supplied bounds are unchanged by clipping](goal).

The conclusion in notation is `ApeBoundedApplication.BoundedPresentation.clipDensity lower upper p o = p o`. -/
lemma clip_eq {E : Type*} (lower upper : ℝ) (p : E → ℝ) (o : E)
    (hb : lower ≤ p o ∧ p o ≤ upper) : clipDensity lower upper p o = p o := by
  simp only [clipDensity,min_eq_right hb.2,max_eq_right hb.1]

/-- Assume [for almost every `o ∂μ`, `lower` is at most `p o` and `p o` is at most `upper`](hyp:hb). Then [Almost-everywhere bounded density functions agree almost everywhere with their clipped versions](goal). -/
lemma clip_ae {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (lower upper : ℝ) (p : E → ℝ) (hb : ∀ᵐ o ∂μ, lower ≤ p o ∧ p o ≤ upper) :
    clipDensity lower upper p =ᵐ[μ] p := hb.mono fun o ho => clip_eq lower upper p o ho

/-- Assume [`p` represents the density of `P` relative to `μ`](hyp:hp); [for almost every `o ∂μ`, `lower` is at most `p o` and `p o` is at most `upper`](hyp:hb). Then [Clipping an almost-everywhere bounded represented density preserves the exact probability law](goal). -/
lemma clip_represents {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (P : ProbabilityMeasure E) (p : E → ℝ) (hp : RepresentsDensity μ P p) (lower upper : ℝ)
    (hb : ∀ᵐ o ∂μ, lower ≤ p o ∧ p o ≤ upper) :
    RepresentsDensity μ P (clipDensity lower upper p) := by
  have heq := clip_ae μ lower upper p hb
  refine ⟨clip_measurable lower upper p hp.1,?_,?_⟩
  · exact (heq.and hp.2.1).mono fun o ho => by rw [ho.1]; exact ho.2
  · exact (withDensity_congr_ae (heq.fun_comp ENNReal.ofReal)).trans hp.2.2

/-- [At the anchor law, the bounded presentation is exactly the anchor density clipped to l and u](goal). -/
lemma presentation_anchor {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (Phat : ProbabilityMeasure ((X × ℝ) × Bool))
    (phat : (X × ℝ) × Bool → ℝ) (l u : ℝ) :
    presentation μX Phat phat l u Phat = clipDensity l u phat := by
  classical
  simp [presentation]

/-- Assume [`phat` is measurable](hyp:hp). Then [The bounded selected density presentation is measurable for every candidate law when the anchor density is measurable](goal). -/
lemma presentation_measurable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (Phat : ProbabilityMeasure ((X × ℝ) × Bool))
    (phat : (X × ℝ) × Bool → ℝ) (hp : Measurable phat) (l u : ℝ)
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) : Measurable (presentation μX Phat phat l u P) := by
  classical
  by_cases hP : P = Phat
  · simp only [presentation,if_pos hP]
    exact clip_measurable l u phat hp
  · simp only [presentation,if_neg hP]
    exact clip_measurable _ _ _ (ApplicationDensityComponents.application_density_measurable _ _ P)

/-- Assume [positivity `0 < l`](hyp:hl), and [the quantitative bound `l ≤ u`](hyp:hlu). Then [Every selected raw density satisfies the original local box at all covariates,doses,and outcomes](goal).

The conclusion in notation is `l / 2 ≤ ApeBoundedApplication.BoundedPresentation.presentation μX Phat phat l u P o ∧ ApeBoundedApplication.BoundedPresentation.presentation μX Phat phat l u P o ≤ 2 * u`. -/
lemma presentation_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (Phat : ProbabilityMeasure ((X × ℝ) × Bool))
    (phat : (X × ℝ) × Bool → ℝ) (l u : ℝ) (hl : 0 < l) (hlu : l ≤ u)
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (o : (X × ℝ) × Bool) :
    l / 2 ≤ presentation μX Phat phat l u P o ∧ presentation μX Phat phat l u P o ≤ 2 * u := by
  classical
  by_cases hP : P = Phat
  · simp only [presentation,if_pos hP]
    have hb := clip_bounds l u phat hlu o
    exact ⟨by linarith [hb.1],by linarith [hb.2]⟩
  · simp only [presentation,if_neg hP]
    exact clip_bounds _ _ _ (by linarith) o

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) Phat phat`)](hyp:hp); [the APE anchor density lower and upper bounds (`Assumptions.ApeAnchorBounded μX phat l u`)](hyp:hb); [membership `P ∈ applicationLawClass (continuousReference μX) (fun x => True) phat r (l / 2) (2 * u)`](hyp:hP). Then [On every original candidate law,the hypothetical and original anchored selectors agree almost everywhere](goal).

In notation: `ApeBoundedApplication.BoundedPresentation.presentation μX Phat phat l u P =ᵐ[continuousReference μX] anchoredApplicationDensity (continuousReference μX) (fun x => True) Phat phat P`. -/
lemma presentation_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u r : ℝ)
    (hb : Assumptions.ApeAnchorBounded μX phat l u)
    (P : ProbabilityMeasure ((X × ℝ) × Bool))
    (hP : P ∈ applicationLawClass (continuousReference μX) (fun _ => True) phat r (l / 2) (2 * u)) :
    presentation μX Phat phat l u P =ᵐ[continuousReference μX]
      anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat P := by
  classical
  by_cases hSelf : P = Phat
  · subst P
    simpa [presentation,anchoredApplicationDensity] using clip_ae (continuousReference μX) l u phat hb.2.2
  · have hSel := selected_candidate μX Phat phat hp l u r P hP
    have hClip := clip_ae (continuousReference μX) (l / 2) (2 * u)
      (anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat P) hSel.2.2
    simpa [presentation,anchoredApplicationDensity,hSelf] using hClip

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) Phat phat`)](hyp:hp); [the APE anchor density lower and upper bounds (`Assumptions.ApeAnchorBounded μX phat l u`)](hyp:hb); [membership `P ∈ applicationLawClass (continuousReference μX) (fun x => True) phat r (l / 2) (2 * u)`](hyp:hP). Then [Every original candidate law is represented by the hypothetical bounded presentation](goal).

In notation: `RepresentsDensity (continuousReference μX) P (ApeBoundedApplication.BoundedPresentation.presentation μX Phat phat l u P)`. -/
lemma presentation_represents {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u r : ℝ)
    (hb : Assumptions.ApeAnchorBounded μX phat l u)
    (P : ProbabilityMeasure ((X × ℝ) × Bool))
    (hP : P ∈ applicationLawClass (continuousReference μX) (fun _ => True) phat r (l / 2) (2 * u)) :
    RepresentsDensity (continuousReference μX) P (presentation μX Phat phat l u P) := by
  have hSel := selected_candidate μX Phat phat hp l u r P hP
  have heq := presentation_ae μX Phat phat hp l u r hb P hP
  refine ⟨presentation_measurable μX Phat phat hp.1 l u P,?_,?_⟩
  · exact (heq.and hSel.1.2.1).mono fun o ho => by rw [ho.1]; exact ho.2
  · exact (withDensity_congr_ae (heq.fun_comp ENNReal.ofReal)).trans hSel.1.2.2

-- keep: Currently unused saved-checkpoint/API compatibility endpoint presentation_distance_eq in ApeBoundedApplicationComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- With [`phat` representing the density of `Phat` relative to `(continuousReference μX)`](hyp:hp); [a positive ordered pair of bounds containing the anchor density almost everywhere for `μX phat l u`](hyp:hb); [membership of `P` in `applicationLawClass (continuousReference μX) (fun x => True) phat r (l / 2) (2 * u)`](hyp:hP), [The original raw-anchor density distance is exactly unchanged on every original candidate law](goal). -/
lemma presentation_distance_eq {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u r : ℝ)
    (hb : Assumptions.ApeAnchorBounded μX phat l u)
    (P : ProbabilityMeasure ((X × ℝ) × Bool))
    (hP : P ∈ applicationLawClass (continuousReference μX) (fun _ => True) phat r (l / 2) (2 * u)) :
    densityDistance (continuousReference μX) (presentation μX Phat phat l u P) phat =
      densityDistance (continuousReference μX)
        (anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat P) phat := by
  exact eLpNorm_congr_ae ((presentation_ae μX Phat phat hp l u r hb P hP).sub Filter.EventuallyEq.rfl)

/-- Assume [`phat` lies almost everywhere between `l` and `u` under the continuous reference based on `μX`, with `l` positive and no greater than `u`](hyp:hb). Then [Replacing the anchor center by its clipped version leaves the entire original local law class unchanged](goal). -/
lemma anchor_center_law_class_eq {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (phat : (X × ℝ) × Bool → ℝ) (l u r : ℝ)
    (hb : Assumptions.ApeAnchorBounded μX phat l u) :
    applicationLawClass (continuousReference μX) (fun _ => True) phat r (l / 2) (2 * u) =
      applicationLawClass (continuousReference μX) (fun _ => True) (clipDensity l u phat) r (l / 2) (2 * u) := by
  have hAE := clip_ae (continuousReference μX) l u phat hb.2.2
  have hD (p : (X × ℝ) × Bool → ℝ) :
      densityDistance (continuousReference μX) p (clipDensity l u phat) =
        densityDistance (continuousReference μX) p phat :=
    eLpNorm_congr_ae ((Filter.EventuallyEq.rfl : p =ᵐ[continuousReference μX] p).sub hAE)
  ext P
  constructor
  · rintro ⟨p,hRep,hReg,hDist,hBounds⟩
    exact ⟨p,hRep,hReg,by rw [hD]; exact hDist,hBounds⟩
  · rintro ⟨p,hRep,hReg,hDist,hBounds⟩
    exact ⟨p,hRep,hReg,by rw [hD] at hDist; exact hDist,hBounds⟩

/-- Assume [measurability of `p`](hyp:hp), and [positivity `0 < l`](hyp:hl), and [the quantified bounds and implications `∀ o, l / 2 ≤ p o ∧ p o ≤ 2 * u`](hyp:hb). Then [A globally bounded measurable presentation gives an original admitted slice at every covariate](goal).

The conclusion in notation is `(fun dy => p ((x, dy.1), dy.2)) ∈ continuousSliceClass l u`. -/
lemma bounded_slices {X : Type*} [MeasurableSpace X]
    (p : (X × ℝ) × Bool → ℝ) (hp : Measurable p) (l u : ℝ) (hl : 0 < l)
    (hb : ∀ o, l / 2 ≤ p o ∧ p o ≤ 2 * u) (x : X) :
    (fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ continuousSliceClass l u := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  refine ⟨?_,fun d hd y => hb ((x,d),y)⟩
  have hm : Measurable (fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) :=
    hp.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  apply Integrable.of_bound hm.aestronglyMeasurable (2 * u)
  exact ae_of_all _ fun dy => by
    rw [Real.norm_eq_abs,abs_of_nonneg (by linarith [(hb ((x,dy.1),dy.2)).1])]
    exact (hb ((x,dy.1),dy.2)).2

/-- Assume [measurability of `phat`](hyp:hp), and [positivity `0 < l`](hyp:hl), and [the quantitative bound `l ≤ u`](hyp:hlu). Then [Every bounded selected presentation has the original admitted slice at every covariate](goal).

The conclusion in notation is `(fun dy => ApeBoundedApplication.BoundedPresentation.presentation μX Phat phat l u P ((x, dy.1), dy.2)) ∈ continuousSliceClass l u`. -/
lemma presentation_slices {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (Phat : ProbabilityMeasure ((X × ℝ) × Bool))
    (phat : (X × ℝ) × Bool → ℝ) (hp : Measurable phat) (l u : ℝ) (hl : 0 < l) (hlu : l ≤ u)
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (x : X) :
    (fun dy : ℝ × Bool => presentation μX Phat phat l u P ((x,dy.1),dy.2)) ∈ continuousSliceClass l u :=
  bounded_slices _ (presentation_measurable μX Phat phat hp l u P) l u hl
    (presentation_bounds μX Phat phat l u hl hlu P) x

/-- Assume [`phat` represents the density of `Phat` relative to `(continuousReference μX)`](hyp:hp); [`phat` lies almost everywhere between `l` and `u` under the continuous reference based on `μX`, with `l` positive and no greater than `u`](hyp:hb). Then [The hypothetical bounded selector satisfies mandatory raw admissibility on every original coupled candidate](goal). -/
lemma presentation_admissible {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u r : ℝ)
    (hb : Assumptions.ApeAnchorBounded μX phat l u) :
    let p := presentation μX Phat phat l u
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let model := noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l / 2) (2 * u))
    ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool)
      (continuousSliceClass l u) model PQ.1 PQ.2 (p PQ.1) (q PQ.2) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  dsimp only
  intro PQ hPQ
  have hSel := selected_candidate μX Phat phat hp l u r PQ.1 hPQ.1
  have hNew := presentation_represents μX Phat phat hp l u r hb PQ.1 hPQ.1
  have hM := continuous_mass_represents μX PQ.1 _ hSel.1
  have hQ : RepresentsDensity (μX.prod intervalReference) PQ.2
      (applicationDensity (μX.prod intervalReference) (fun _ => True) PQ.2) := by
    rw [hPQ.2]
    exact ApplicationDensityComponents.application_density_represents _ _ _ _ hM
  have hQI := DensityPresentationComponents.represented_density_integrable _ PQ.2 _ hQ
  have hQFib := ((integrable_prod_iff hQ.1.aestronglyMeasurable).mp hQI).1
  refine ⟨hPQ,hNew,hQ,?_⟩
  filter_upwards [hQFib] with x hx
  have hSlice := presentation_slices μX Phat phat hp.1 l u hb.1 hb.2.1 PQ.1 x
  exact ⟨hSlice,hSlice.1,hx⟩

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hp), and [a positive ordered density box holding almost everywhere for the anchor presentation (`Assumptions.ApeAnchorBounded μX phat l u`)](hyp:hb), and [the identity `P ∈ applicationLawClass (continuousReference μX) (fun _ => True) phat r (l / 2) (2 * u)`](hyp:hP). Then [Both original and hypothetical nuisance versions agree almost everywhere on every original candidate law](goal).

The conclusion in notation is `have old := anchoredApplicationDensity (continuousReference μX) (fun x => True) Phat phat P; have new := ApeBoundedApplication.BoundedPresentation.presentation μX Phat phat l u P; Definitions.selectedGamma continuousGammaSlice old =ᵐ[μX.prod intervalReference] Definitions.selectedGamma continuousGammaSlice new ∧ Definitions.selectedAlpha (apeAlphaSlice τ) old q =ᵐ[μX.prod intervalReference] Definitions.selectedAlpha (apeAlphaSlice τ) new q'`. -/
lemma old_new_nuisances_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u r : ℝ)
    (hb : Assumptions.ApeAnchorBounded μX phat l u)
    (P : ProbabilityMeasure ((X × ℝ) × Bool))
    (hP : P ∈ applicationLawClass (continuousReference μX) (fun _ => True) phat r (l / 2) (2 * u))
    (q q' : X × ℝ → ℝ) {τ : ℝ → ℝ} {lower upper : ℝ}
    (h : Assumptions.ApePolicyRegularity τ lower upper) :
    let old := anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat P
    let new := presentation μX Phat phat l u P
    Definitions.selectedGamma continuousGammaSlice old =ᵐ[μX.prod intervalReference]
      Definitions.selectedGamma continuousGammaSlice new ∧
    Definitions.selectedAlpha (apeAlphaSlice τ) old q =ᵐ[μX.prod intervalReference]
      Definitions.selectedAlpha (apeAlphaSlice τ) new q' := by
  exact ApeBoundedApplication.Target.nuisance_congr_ae μX _ _ q q' h
    (presentation_ae μX Phat phat hp l u r hb P hP).symm

/-- With [`phat` representing the density of `Phat` relative to `(continuousReference μX)`](hyp:hp); [a positive ordered pair of bounds containing the anchor density almost everywhere for `μX phat l u`](hyp:hb); [membership of `P` in `applicationLawClass (continuousReference μX) (fun x => True) phat r (l / 2) (2 * u)`](hyp:hP), [Both nuisance errors are exactly unchanged under the actual candidate marginal for arbitrary supplied fits](goal). -/
lemma actual_marginal_error_eq {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u r : ℝ)
    (hb : Assumptions.ApeAnchorBounded μX phat l u)
    (P : ProbabilityMeasure ((X × ℝ) × Bool))
    (hP : P ∈ applicationLawClass (continuousReference μX) (fun _ => True) phat r (l / 2) (2 * u))
    (q q' : X × ℝ → ℝ) {τ : ℝ → ℝ} {lower upper : ℝ}
    (h : Assumptions.ApePolicyRegularity τ lower upper) (γfit αfit : X × ℝ → ℝ) :
    let old := anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat P
    let new := presentation μX Phat phat l u P
    l2Error (trainingMarginal P) γfit (Definitions.selectedGamma continuousGammaSlice old) =
      l2Error (trainingMarginal P) γfit (Definitions.selectedGamma continuousGammaSlice new) ∧
    l2Error (trainingMarginal P) αfit (Definitions.selectedAlpha (apeAlphaSlice τ) old q) =
      l2Error (trainingMarginal P) αfit (Definitions.selectedAlpha (apeAlphaSlice τ) new q') := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  have hN := old_new_nuisances_ae μX Phat phat hp l u r hb P hP q q' h
  have hSel := selected_candidate μX Phat phat hp l u r P hP
  have hM := continuous_mass_represents μX P _ hSel.1
  have hAC : (trainingMarginal P : Measure (X × ℝ)) ≪ μX.prod intervalReference := by
    rw [← hM.2.2]
    exact withDensity_absolutelyContinuous _ _
  constructor
  · apply eLpNorm_congr_ae
    exact (hN.1.filter_mono hAC.ae_le).mono fun z hz => congrArg (fun a => γfit z - a) hz
  · apply eLpNorm_congr_ae
    exact (hN.2.filter_mono hAC.ae_le).mono fun z hz => congrArg (fun a => αfit z - a) hz

-- keep: Currently unused saved-checkpoint/API compatibility endpoint full_fitted_class_eq in ApeBoundedApplicationComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) Phat phat`)](hyp:hp); [the APE anchor density lower and upper bounds (`Assumptions.ApeAnchorBounded μX phat l u`)](hyp:hb); [the nonnegative real parameter `εγ`](hyp:εγ,εα). Then [The entire original fitted class is unchanged for every supplied fit and both nuisance radii](goal).

In notation: `have old := anchoredApplicationDensity (continuousReference μX) (fun x => True) Phat phat; have new := ApeBoundedApplication.BoundedPresentation.presentation μX Phat phat l u; have model := noShiftLocalModel (applicationLawClass (continuousReference μX) (fun x => True) phat r (l / 2) (2 * u)); fittedUncertaintyClass model (fun P => Definitions.selectedGamma continuousGammaSlice (old P)) (fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (old P) (q Q)) γfit αfit εγ εα = fittedUncertaintyClass model (fun P => Definitions.selectedGamma continuousGammaSlice (new P)) (fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (new P) (q' Q)) γfit αfit εγ εα`. -/
lemma full_fitted_class_eq {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u r : ℝ)
    (hb : Assumptions.ApeAnchorBounded μX phat l u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper)
    (q q' : ProbabilityMeasure (X × ℝ) → X × ℝ → ℝ)
    (γfit αfit : X × ℝ → ℝ) (εγ εα : ℝ≥0) :
    let old := anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat
    let new := presentation μX Phat phat l u
    let model := noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l / 2) (2 * u))
    fittedUncertaintyClass model (fun P => Definitions.selectedGamma continuousGammaSlice (old P))
      (fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (old P) (q Q)) γfit αfit εγ εα =
    fittedUncertaintyClass model (fun P => Definitions.selectedGamma continuousGammaSlice (new P))
      (fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (new P) (q' Q)) γfit αfit εγ εα := by
  let old := anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat
  let new := presentation μX Phat phat l u
  let model := noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l / 2) (2 * u))
  change fittedUncertaintyClass model _ _ γfit αfit εγ εα = fittedUncertaintyClass model _ _ γfit αfit εγ εα
  ext PQ
  by_cases hM : PQ ∈ model
  · have hOldRep := (selected_candidate μX Phat phat hp l u r PQ.1 hM.1).1
    have hNewRep := presentation_represents μX Phat phat hp l u r hb PQ.1 hM.1
    have hOld := nuisance_measurable (old PQ.1) (q PQ.2) hOldRep.1 h
    have hNew := nuisance_measurable (new PQ.1) (q' PQ.2) hNewRep.1 h
    dsimp only [old] at hOld
    dsimp only [new] at hNew
    have hE := actual_marginal_error_eq μX Phat phat hp l u r hb PQ.1 hM.1
      (q PQ.2) (q' PQ.2) h γfit αfit
    change l2Error _ _ _ = l2Error _ _ _ ∧ l2Error _ _ _ = l2Error _ _ _ at hE
    simp only [fittedUncertaintyClass,Set.mem_ofPred_eq,hM,hOld.1,hOld.2,hNew.1,hNew.2,hE.1,hE.2]
  · simp only [fittedUncertaintyClass,Set.mem_ofPred_eq,hM,false_and]

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) Phat phat`)](hyp:hp); [the APE anchor density lower and upper bounds (`Assumptions.ApeAnchorBounded μX phat l u`)](hyp:hb). Then [All original representation predicates coexist on the same hypothetical bounded presentation and unchanged law model](goal). -/
lemma bounded_model_representations {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u r : ℝ)
    (hb : Assumptions.ApeAnchorBounded μX phat l u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper) :
    let p := presentation μX Phat phat l u
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let model := noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l / 2) (2 * u))
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (p P) (q Q)
    let νρ := fun P => conditionalScoreDerivative (Measure.count : Measure Bool) (p P) binaryMeanScore (γ P)
    let νm := fun P Q z => -α P Q z * νρ P z
    let γC := fun P => selectedFunctionClass (μX.prod intervalReference) (γ P)
    let αC := fun P Q => selectedFunctionClass (μX.prod intervalReference) (α P Q)
    let Γγ := fun x h => selectedFunctionClass intervalReference (continuousGammaSlice x h)
    let Γα := fun x h k => selectedFunctionClass intervalReference (apeAlphaSlice τ x h k)
    (∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool)
      (continuousSliceClass l u) model PQ.1 PQ.2 (p PQ.1) (q PQ.2)) ∧
    Assumptions.SliceClassConvex intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u) ∧
    Assumptions.BkOwner1 μX intervalReference (Measure.count : Measure Bool)
      (continuousSliceClass l u) model γC αC Γγ Γα continuousGammaSlice (apeAlphaSlice τ) p q ∧
    Assumptions.ConditionalSliceDependence μX intervalReference (Measure.count : Measure Bool)
      (continuousSliceClass l u) model γC αC Γγ Γα continuousGammaSlice (apeAlphaSlice τ) ∧
    Assumptions.LinearRieszObjects (Measure.count : Measure Bool) model p γ α νm νρ (apeLinearMap τ)
      binaryMeanScore (AteRieszComponents.referenceFunctionDomain (μX.prod intervalReference)) ∧
    Assumptions.ExpectationsIntegrable model γ α νm (apeLinearMap τ) binaryMeanScore
      (AteRieszComponents.referenceFunctionDomain (μX.prod intervalReference)) ∧
    Assumptions.TargetSliceIntegral μX intervalReference (Measure.count : Measure Bool)
      (continuousSliceClass l u) model (apeLinearMap τ) γ (slicePhi τ) ∧
    (∀ PQ ∈ model, Definitions.ApeTarget μX PQ.1 τ =
      Definitions.CsTargetFunctional (apeLinearMap τ) γ PQ.1 PQ.2) ∧
    ∀ PQ ∈ model, Definitions.ScoreMoment PQ.1 γ binaryMeanScore := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  dsimp only
  let p := presentation μX Phat phat l u
  let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
  let model := noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l / 2) (2 * u))
  have hAll : ∀ PQ ∈ model, RepresentsDensity (continuousReference μX) PQ.1 (p PQ.1) ∧
      (∀ᵐ o ∂continuousReference μX, l / 2 ≤ p PQ.1 o ∧ p PQ.1 o ≤ 2 * u) ∧
      PQ.2 = trainingMarginal PQ.1 := by
    intro PQ hPQ
    exact ⟨presentation_represents μX Phat phat hp l u r hb PQ.1 hPQ.1,
      ae_of_all _ (presentation_bounds μX Phat phat l u hb.1 hb.2.1 PQ.1),hPQ.2⟩
  have hOwner := ApeBoundedApplication.OwnerSlice.owner μX l u hb.1 (hb.1.le.trans hb.2.1) h model p q
    (fun PQ hPQ => ⟨(hAll PQ hPQ).1,(hAll PQ hPQ).2.1⟩)
  refine ⟨presentation_admissible μX Phat phat hp l u r hb,
    ApeBoundedApplication.OwnerSlice.slice_class_convex l u,hOwner,
    WadOwnerComponents.slice_dependence_of_owner μX (Measure.count : Measure Bool) _ _ _ _ _ _ _ _ hOwner,
    ApeBoundedApplication.Riesz.linear_riesz_objects μX l u hb.1 (hb.1.le.trans hb.2.1) h model p q hAll,
    ApeBoundedApplication.Riesz.expectations_integrable μX l u hb.1 (hb.1.le.trans hb.2.1) h model p q hAll,
    ApeBoundedApplication.Target.target_slice_integral μX l u hb.1 (hb.1.le.trans hb.2.1) h model p
      (fun PQ hPQ => (hAll PQ hPQ).1),?_,?_⟩
  · intro PQ hPQ
    have hData := hAll PQ hPQ
    have hAgree := (actual_target_raw_agreement μX PQ.1 _ hData.1 l u hb.1
      (hb.1.le.trans hb.2.1) hData.2.1 h).2.2
    simpa only [Definitions.CsTargetFunctional,hData.2.2] using hAgree
  · intro PQ hPQ
    have hData := hAll PQ hPQ
    exact WadTargetComponents.raw_score_moment μX PQ.1 _ hData.1 l u hb.1 hData.2.1

end Papers.GeneralFunctional.ApeBoundedApplication.BoundedPresentation


namespace Papers.GeneralFunctional.ApeBoundedApplication.NuisanceShift

/-- With [square integrability of `f` under `μ`](hyp:hf); [square integrability of `k` under `μ`](hyp:hk), [Subtracting a fixed L2 function subtracts its class whenever both raw functions are admitted](goal). -/
lemma presentationL2_sub {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (f k : Z → ℝ) (hf : MemLp f 2 μ) (hk : MemLp k 2 μ) :
    presentationL2 μ (fun z => f z - k z) = presentationL2 μ f - presentationL2 μ k := by
  have heq : (fun z => f z - k z) = f + (-1 : ℝ) • k := by
    ext z
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,neg_one_mul,sub_eq_add_neg]
  rw [heq]
  rw [AteApplicationComponents.presentationL2_add μ f ((-1 : ℝ) • k) hf (hk.const_smul (-1)),
    AteApplicationComponents.presentationL2_smul μ k (-1) hk]
  simp only [neg_one_smul,sub_eq_add_neg]

/-- Assume [finite Lp membership (`MemLp k 2 μ`)](hyp:hk); [the numerical bounds `∃ a, 0 < a ∧ ∀ (t : ℝ), |t| < a → MemLp (η (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)) 2 μ`](hyp:hMem). Then [Local raw L2 membership makes the first statistical derivative invariant under a fixed function offset](goal).

In notation: `nuisanceFirst μ (fun p q z => η p q z - k z) p q d = nuisanceFirst μ η p q d`. -/
lemma first_sub_eq {Z W : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (η : (Z × W → ℝ) → (Z → ℝ) → Z → ℝ)
    (p : Z × W → ℝ) (q : Z → ℝ) (d : RawDirection Z W)
    (k : Z → ℝ) (hk : MemLp k 2 μ)
    (hMem : ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| < a →
      MemLp (η (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)) 2 μ) :
    nuisanceFirst μ (fun p q z => η p q z - k z) p q d = nuisanceFirst μ η p q d := by
  obtain ⟨a,ha,hm⟩ := hMem
  unfold nuisanceFirst
  calc
    _ = deriv (fun t => presentationL2 μ
        (η (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)) - presentationL2 μ k) 0 := by
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with t ht
      exact presentationL2_sub μ _ k (hm t (abs_lt.mpr ht)) hk
    _ = _ := deriv_sub_const _

/-- Assume [finite Lp membership (`MemLp k 2 μ`)](hyp:hk); [the numerical bounds `∃ a b, 0 < a ∧ 0 < b ∧ ∀ (s t : ℝ), |s| < a → |t| < b → MemLp (η (Definitions.twoParameterDensity p d.1 e.1 s t) (Definitions.twoParameterDensity q d.2 e.2 s t)) 2 μ`](hyp:hMem). Then [A raw L2 rectangle makes the mixed statistical derivative invariant under the same fixed offset](goal).

In notation: `nuisanceSecond μ (fun p q z => η p q z - k z) p q d e = nuisanceSecond μ η p q d e`. -/
lemma second_sub_eq {Z W : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (η : (Z × W → ℝ) → (Z → ℝ) → Z → ℝ)
    (p : Z × W → ℝ) (q : Z → ℝ) (d e : RawDirection Z W)
    (k : Z → ℝ) (hk : MemLp k 2 μ)
    (hMem : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ s t : ℝ, |s| < a → |t| < b →
      MemLp (η (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t)) 2 μ) :
    nuisanceSecond μ (fun p q z => η p q z - k z) p q d e = nuisanceSecond μ η p q d e := by
  obtain ⟨a,b,ha,hb,hm⟩ := hMem
  unfold nuisanceSecond
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with s hs
  apply first_sub_eq μ η _ _ e k hk
  exact ⟨b,hb,fun t ht => hm s t (abs_lt.mpr hs) ht⟩

/-- Assume [finite Lp membership `MemLp k 2 μ`](hyp:hk), and [eventual Lp membership `∀ᶠ t in 𝓝 x, MemLp (F t) 2 μ`](hyp:hMem), and [the derivative identity `HasDerivAt (fun t => presentationL2 μ (F t)) D x`](hyp:hD). Then [A locally admitted L2 curve retains its derivative after subtracting one fixed L2 function](goal).

The conclusion in notation is `HasDerivAt (fun t => presentationL2 μ fun z => F t z - k z) D x`. -/
lemma hasDerivAt_shift_curve {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (F : ℝ → Z → ℝ) (k : Z → ℝ) (hk : MemLp k 2 μ) (x : ℝ) (D : Lp ℝ 2 μ)
    (hMem : ∀ᶠ t in 𝓝 x, MemLp (F t) 2 μ)
    (hD : HasDerivAt (fun t => presentationL2 μ (F t)) D x) :
    HasDerivAt (fun t => presentationL2 μ (fun z => F t z - k z)) D x := by
  apply (hD.sub_const (presentationL2 μ k)).congr_of_eventuallyEq
  exact hMem.mono fun t ht => presentationL2_sub μ (F t) k ht hk

/-- With [`k` belongs to L`2` under `μ`](hyp:hk); [L2 membership at the base and on positive local segments and rectangles, genuine first and mixed second derivatives of the L2-valued affine paths, and linearity of those derivatives on the specified domains and admitted pairs](hyp:hC2), [Subtracting the same fixed L2 function k from the raw nuisance preserves base and local L2 membership, genuine first and mixed second L2 derivatives and all their required linearity properties on exactly the same direction and rectangle domains](goal).

The complete original raw C2 predicate survives a fixed L2 function offset on its unchanged domains. -/
lemma rawC2At_sub {Z W : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (η : (Z × W → ℝ) → (Z → ℝ) → Z → ℝ)
    (p : Z × W → ℝ) (q : Z → ℝ) (S : Set (RawDirection Z W))
    (rel : RawDirection Z W → RawDirection Z W → Prop)
    (k : Z → ℝ) (hk : MemLp k 2 μ) (hC2 : RawC2At μ η p q S rel) :
    RawC2At μ (fun p q z => η p q z - k z) p q S rel := by
  obtain ⟨hBase,hFirst,hMixed,hLin,hRight,hLeft⟩ := hC2
  have hF (d : RawDirection Z W) (hd : d ∈ S) :
      nuisanceFirst μ (fun p q z => η p q z - k z) p q d = nuisanceFirst μ η p q d :=
    first_sub_eq μ η p q d k hk (hFirst d hd).1
  have hS (d : RawDirection Z W) (hd : d ∈ S) (e : RawDirection Z W) (he : e ∈ S) (hr : rel d e) :
      nuisanceSecond μ (fun p q z => η p q z - k z) p q d e = nuisanceSecond μ η p q d e := by
    obtain ⟨a,b,ha,hb,hm⟩ := (hMixed d hd e he hr).1
    exact second_sub_eq μ η p q d e k hk ⟨a,b,ha,hb,fun s t hs ht => (hm s t hs ht).1⟩
  refine ⟨hBase.sub hk,?_,?_,LinearRatioRegularityComponents.linear_on_congr S _ _ hF hLin,?_,?_⟩
  · intro d hd
    obtain ⟨a,ha,hm⟩ := (hFirst d hd).1
    refine ⟨⟨a,ha,fun t ht => (hm t ht).sub hk⟩,?_⟩
    rw [hF d hd]
    apply hasDerivAt_shift_curve μ _ k hk 0 _ _ (hFirst d hd).2
    filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with t ht
    exact hm t (abs_lt.mpr ht)
  · intro d hd e he hr
    obtain ⟨a,b,ha,hb,hm⟩ := (hMixed d hd e he hr).1
    refine ⟨⟨a,b,ha,hb,?_⟩,?_⟩
    · intro s t hs ht
      refine ⟨(hm s t hs ht).1.sub hk,?_⟩
      have hMem : ∀ᶠ v in 𝓝 t,
          MemLp (η (Definitions.twoParameterDensity p d.1 e.1 s v)
            (Definitions.twoParameterDensity q d.2 e.2 s v)) 2 μ := by
        filter_upwards [Ioo_mem_nhds (abs_lt.mp ht).1 (abs_lt.mp ht).2] with v hv
        exact (hm s v hs (abs_lt.mpr hv)).1
      have hShift := hasDerivAt_shift_curve μ _ k hk t _ hMem (hm s t hs ht).2
      exact hShift.differentiableAt.hasDerivAt
    · rw [hS d hd e he hr]
      apply (hMixed d hd e he hr).2.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with s hs
      apply first_sub_eq μ η _ _ e k hk
      exact ⟨b,hb,fun t ht => (hm s t (abs_lt.mpr hs) ht).1⟩
  · intro d hd
    exact LinearRatioRegularityComponents.linear_on_congr _ _ _
      (fun e he => hS d hd e he.1 he.2) (hRight d hd)
  · intro e he
    exact LinearRatioRegularityComponents.linear_on_congr _ _ _
      (fun d hd => hS d hd.1 e he hd.2) (hLeft e he)

end Papers.GeneralFunctional.ApeBoundedApplication.NuisanceShift

namespace Papers.GeneralFunctional.ApeBoundedApplication.NuisanceC2
open ApeBoundedApplication.Policy ApeBoundedApplication.PopulationTransport ApeBoundedApplication.Riesz ApeBoundedApplication.Target
open WadCoefficientComponents

/-- Assume [the function `τ` of type `ℝ → ℝ`](hyp:τ). Then [The transported APE numerator is a genuine linear map of the original raw direction pair](goal). -/
noncomputable def alphaNumeratorMap {X : Type*} (τ : ℝ → ℝ) :
    RawDirection (X × ℝ) Bool →ₗ[ℝ] (X × ℝ → ℝ) where
  toFun d := fun z => (d.1 ((z.1,policyInverse τ z.2),false) +
    d.1 ((z.1,policyInverse τ z.2),true)) /
    |derivWithin τ (Set.Icc 0 1) (policyInverse τ z.2)|
  map_add' := by
    intro d e
    ext z
    change ((d.1 ((z.1,policyInverse τ z.2),false) + e.1 ((z.1,policyInverse τ z.2),false)) +
      (d.1 ((z.1,policyInverse τ z.2),true) + e.1 ((z.1,policyInverse τ z.2),true))) / _ = _
    simp only [Pi.add_apply]
    ring
  map_smul' := by
    intro a d
    ext z
    simp only [Prod.smul_fst,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

/-- [The original auxiliary is the exact transported ratio minus one,including zero-denominator values](goal). -/
lemma alpha_ratio_formula {X : Type*} (τ : ℝ → ℝ) :
    rawAlpha (apeAlphaSlice (X := X) τ) =
      (fun p q z => LinearRatioRegularityComponents.ratioValue (alphaNumeratorMap τ) denominatorMap p q z - 1) := by
  funext p q z
  change
    (p ((z.1,policyInverse τ z.2),false) + p ((z.1,policyInverse τ z.2),true)) /
      ((|derivWithin τ (Set.Icc 0 1) (policyInverse τ z.2)|) * (p (z,false) + p (z,true))) - 1 =
    ((p ((z.1,policyInverse τ z.2),false) + p ((z.1,policyInverse τ z.2),true)) /
      (|derivWithin τ (Set.Icc 0 1) (policyInverse τ z.2)|)) / (p (z,false) + p (z,true)) - 1
  rw [div_div]

/-- Assume [measurability (`Measurable d.1`)](hyp:hd). Then [Both raw ratio coefficient maps preserve measurability with the exact inverse-policy evaluation](goal).

In notation: `Measurable ((ApeBoundedApplication.NuisanceC2.alphaNumeratorMap τ) d) ∧ Measurable (WadCoefficientComponents.denominatorMap d)`. -/
lemma coefficient_measurable {X : Type*} [MeasurableSpace X]
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper)
    (d : RawDirection (X × ℝ) Bool) (hd : Measurable d.1) :
    Measurable (alphaNumeratorMap τ d) ∧ Measurable (denominatorMap d) := by
  have hm : Measurable (fun z : X × ℝ => continuousMass d.1 z.1 z.2) :=
    (hd.comp (measurable_id.prodMk measurable_const)).add
      (hd.comp (measurable_id.prodMk measurable_const))
  exact ⟨transported_mass_measurable h _ hm,hm⟩

/-- With [measurability of `p`](hyp:hp); [strict positivity of `l`](hyp:hl); [for almost every `o` under `continuousReference μX`, the bound `l / 2 ≤ p o` and the bound `p o ≤ 2 * u`](hyp:hb), [Original almost-everywhere density bounds supply positive bounded coefficients for the raw regression ratio](goal). -/
lemma gamma_base_coefficients {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : Measurable p) (l u : ℝ) (hl : 0 < l)
    (hb : ∀ᵐ o ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u) :
    ∃ R : ℝ, 0 < R ∧ Measurable (gammaNumerator (p,q)) ∧ Measurable (denominatorMap (p,q)) ∧
      ∀ᵐ z ∂μX.prod intervalReference, l ≤ denominatorMap (p,q) z ∧
        |gammaNumerator (p,q) z| ≤ R ∧ |denominatorMap (p,q) z| ≤ R := by
  have hc := (Measure.ae_ae_of_ae_prod hb).mono fun z hz => Measure.ae_count_iff.mp hz
  refine ⟨1 + 4 * |u|,by positivity,hp.comp (measurable_id.prodMk measurable_const),
    (hp.comp (measurable_id.prodMk measurable_const)).add
      (hp.comp (measurable_id.prodMk measurable_const)),?_⟩
  filter_upwards [hc] with z hz
  have hM : l ≤ p (z,false) + p (z,true) := by linarith [(hz false).1,(hz true).1]
  refine ⟨hM,?_,?_⟩
  · change |p (z,true)| ≤ _
    rw [abs_of_nonneg (by linarith [(hz true).1])]
    linarith [(hz true).2,le_abs_self u,abs_nonneg u]
  · change |p (z,false) + p (z,true)| ≤ _
    rw [abs_of_nonneg (hl.le.trans hM)]
    linarith [(hz false).2,(hz true).2,le_abs_self u,abs_nonneg u]

/-- Assume [measurability of `p`](hyp:hp), and [positivity `0 < l`](hyp:hl), and [the almost-everywhere bounds `∀ᵐ o ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u`](hyp:hb). Then [Original density bounds and inverse-null-set stability bound the actual transported ratio base coefficients](goal).

The conclusion in notation is `∃ R, 0 < R ∧ Measurable ((ApeBoundedApplication.NuisanceC2.alphaNumeratorMap τ) (p, q)) ∧ Measurable (WadCoefficientComponents.denominatorMap (p, q)) ∧ ∀ᵐ (z : X × ℝ) ∂μX.prod intervalReference, l ≤ WadCoefficientComponents.denominatorMap (p, q) z ∧ |(ApeBoundedApplication.NuisanceC2.alphaNumeratorMap τ) (p, q) z| ≤ R ∧ |WadCoefficientComponents.denominatorMap (p, q) z| ≤ R`. -/
lemma alpha_base_coefficients {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : Measurable p) (l u : ℝ) (hl : 0 < l)
    (hb : ∀ᵐ o ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper) :
    ∃ R : ℝ, 0 < R ∧ Measurable (alphaNumeratorMap τ (p,q)) ∧ Measurable (denominatorMap (p,q)) ∧
      ∀ᵐ z ∂μX.prod intervalReference, l ≤ denominatorMap (p,q) z ∧
        |alphaNumeratorMap τ (p,q) z| ≤ R ∧ |denominatorMap (p,q) z| ≤ R := by
  have hLower : 0 < lower := h.2.2.1
  have hM := continuous_mass_bounds μX p l u hb
  have hT := transported_mass_bounds μX h (fun z => continuousMass p z.1 z.2) (4 * |u|)
    (by positivity) (hM.mono fun z hz => ⟨hl.le.trans hz.1,hz.2.trans (by linarith [le_abs_self u])⟩)
  have hm := coefficient_measurable h (p,q) hp
  refine ⟨1 + 4 * |u| + 4 * |u| / lower,by positivity,hm.1,hm.2,?_⟩
  filter_upwards [hM,hT] with z hz ht
  refine ⟨hz.1,?_,?_⟩
  · change |continuousMass p z.1 (policyInverse τ z.2) /
      (|derivWithin τ (Set.Icc 0 1) (policyInverse τ z.2)|)| ≤ _
    rw [abs_of_nonneg ht.1]
    linarith [ht.2,abs_nonneg u]
  · change |continuousMass p z.1 z.2| ≤ _
    rw [abs_of_nonneg (hl.le.trans hz.1)]
    have hNonneg : 0 ≤ 4 * |u| / lower := by positivity
    linarith [hz.2,le_abs_self u]

/-- With [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(continuousReference μX) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod intervalReference) normK`](hyp:hK); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `(continuousReference μX) (μX.prod intervalReference) normG normK d`](hyp:hd), [Both transported-numerator and raw-denominator direction coefficients are bounded by their stated multiples of the raw direction norm almost everywhere under `μX.prod intervalReference`.](goal). -/
lemma alpha_direction_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d) :
    ∀ᵐ z ∂μX.prod intervalReference,
      |alphaNumeratorMap τ d z| ≤ (2 + 2 / lower) * rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d ∧
      |denominatorMap d z| ≤ (2 + 2 / lower) * rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  let N := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hLower : 0 < lower := h.2.2.1
  have hNorm := TargetDifferentialComponents.finite_direction_density_le_norm μX intervalReference
    (Measure.count : Measure Bool) normG normK hG hK d hd
  have hD := Case1FeasibilityComponents.ae_abs_of_top_bound (continuousReference μX) d.1 N hN hNorm.1
  have hCells := (Measure.ae_ae_of_ae_prod hD).mono fun z hz => Measure.ae_count_iff.mp hz
  have hSum : ∀ᵐ z ∂μX.prod intervalReference, |d.1 (z,false) + d.1 (z,true)| ≤ 2 * N :=
    hCells.mono fun z hz => (abs_add_le _ _).trans (by linarith [hz false,hz true])
  have hInv := (joint_quasiMeasurePreserving μX h).2.ae hSum
  have hDose := (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).ae
    (ae_restrict_mem measurableSet_Icc : ∀ᵐ v ∂intervalReference, v ∈ Set.Icc (0 : ℝ) 1)
  filter_upwards [hSum,hInv,hDose] with z hz hi hzin
  have hJ := inverse_jacobian_pos h hzin
  have hScale : 0 ≤ 2 / lower := by positivity
  have hBound : (2 * N) / lower ≤ (2 + 2 / lower) * N := by
    have hEq : (2 * N) / lower = (2 / lower) * N := by ring
    rw [hEq]
    nlinarith
  constructor
  · change |(d.1 ((z.1,policyInverse τ z.2),false) + d.1 ((z.1,policyInverse τ z.2),true)) /
      (|derivWithin τ (Set.Icc 0 1) (policyInverse τ z.2)|)| ≤ _
    rw [abs_div,abs_abs]
    exact ((div_le_div_of_nonneg_right hi hJ.le).trans
      (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * N) hLower
        (inverse_jacobian_bounds h hzin).1)).trans hBound
  · exact hz.trans (by nlinarith)

/-- Assume [measurability of `p`](hyp:hp), and [positivity `0 < l`](hyp:hl), and [the almost-everywhere bounds `∀ᵐ o ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u`](hyp:hb), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK), and [the quantified membership and closure requirements `∀ d ∈ S, FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d`](hyp:hS). Then [The original regression satisfies full raw C2 on every original finite direction set and rectangle relation](goal).

The conclusion in notation is `RawC2At (μX.prod intervalReference) (rawGamma continuousGammaSlice) p q S rel`. -/
lemma gamma_RawC2At {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : Measurable p) (l u : ℝ) (hl : 0 < l)
    (hb : ∀ᵐ o ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (S : Set (RawDirection (X × ℝ) Bool))
    (hS : ∀ d ∈ S, FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d)
    (rel : RawDirection (X × ℝ) Bool → RawDirection (X × ℝ) Bool → Prop) :
    RawC2At (μX.prod intervalReference) (rawGamma continuousGammaSlice) p q S rel := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  obtain ⟨R,hR,hn,hm,hBase⟩ := gamma_base_coefficients μX p q hp l u hl hb
  have hRaw := LinearRatioRegularityComponents.raw_ratio_C2 (μX.prod intervalReference)
    gammaNumerator denominatorMap p q l R hl hR hn hm hBase S
    (fun d hd => WadCoefficientComponents.gamma_direction_coefficients μX normG normK hG hK d (hS d hd)) rel
  rw [gamma_ratio_formula] at hRaw
  exact hRaw

/-- Assume [measurability (`Measurable p`)](hyp:hp); [positivity of `l`](hyp:hl); [the almost-everywhere bounds `∀ᵐ (o : (X × ℝ) × Bool) ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u`](hyp:hb); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × ℝ) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × ℝ) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK); [the quantified membership requirements `∀ d ∈ S, FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d`](hyp:hS). Then [The exact original auxiliary satisfies full raw C2 while retaining its minus-one convention at zero denominators](goal).

In notation: `RawC2At (μX.prod intervalReference) (rawAlpha (apeAlphaSlice τ)) p q S rel`. -/
lemma alpha_RawC2At {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : Measurable p) (l u : ℝ) (hl : 0 < l)
    (hb : ∀ᵐ o ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (S : Set (RawDirection (X × ℝ) Bool))
    (hS : ∀ d ∈ S, FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d)
    (rel : RawDirection (X × ℝ) Bool → RawDirection (X × ℝ) Bool → Prop) :
    RawC2At (μX.prod intervalReference) (rawAlpha (apeAlphaSlice τ)) p q S rel := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  obtain ⟨R,hR,hn,hm,hBase⟩ := alpha_base_coefficients μX p q hp l u hl hb h
  have hRaw := LinearRatioRegularityComponents.raw_ratio_C2 (μX.prod intervalReference)
    (alphaNumeratorMap τ) denominatorMap p q l R hl hR hn hm hBase S (by
      intro d hd
      have hFinite := hS d hd
      have hMeas := coefficient_measurable h d hFinite.1
      have hBounds := alpha_direction_bounds μX h normG normK hG hK d hFinite
      let D := (2 + 2 / lower) * rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
      have hLower : 0 < lower := h.2.2.1
      have hN : 0 ≤ rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d :=
        ENNReal.toReal_nonneg
      have hD : 0 ≤ D := by dsimp only [D]; positivity
      refine ⟨1 + D,by positivity,hMeas.1,hMeas.2,?_⟩
      exact hBounds.mono fun z hz => ⟨hz.1.trans (by linarith),hz.2.trans (by linarith)⟩) rel
  have hShift := ApeBoundedApplication.NuisanceShift.rawC2At_sub (μX.prod intervalReference)
    (LinearRatioRegularityComponents.ratioValue (alphaNumeratorMap τ) denominatorMap)
    p q S rel (fun _ => (1 : ℝ)) (memLp_const (1 : ℝ)) hRaw
  change RawC2At (μX.prod intervalReference)
    (fun p q z => LinearRatioRegularityComponents.ratioValue (alphaNumeratorMap τ) denominatorMap p q z - 1) p q S rel at hShift
  rw [← alpha_ratio_formula τ] at hShift
  exact hShift

/-- Assume [`l` is positive](hyp:hl); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(continuousReference μX)`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod intervalReference)`](hyp:hK). Then [Both complete original nuisance C2 predicates hold at every original regular base with unchanged path domains](goal). -/
lemma nuisances_twice_differentiable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u r : ℝ) (hl : 0 < l)
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (phat : (X × ℝ) × Bool → ℝ) (qhat : X × ℝ → ℝ)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK) :
    Assumptions.NuisanceTwiceDifferentiable μX intervalReference (Measure.count : Measure Bool)
      (continuousSliceClass l u) model phat qhat normG normK r continuousGammaSlice (apeAlphaSlice τ) := by
  intro P Q p q hBase
  have hBounds := slice_bounds_ae μX p l u (hBase.1.2.2.2.mono fun x hx => hx.1)
  exact ⟨gamma_RawC2At μX p q hBase.1.2.1.1 l u hl hBounds normG normK hG hK _ (fun d hd => hd.1) _,
    alpha_RawC2At μX p q hBase.1.2.1.1 l u hl hBounds h normG normK hG hK _ (fun d hd => hd.1) _⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint bounded_model_nuisances_twice_differentiable in ApeBoundedApplicationComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [`l` is positive](hyp:hl); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(continuousReference μX)`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod intervalReference)`](hyp:hK). Then [The same bounded APE presentation satisfies the full original twice-differentiability predicate at every local radius](goal). -/
lemma bounded_model_nuisances_twice_differentiable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (l u r : ℝ) (hl : 0 < l)
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK) :
    let p := ApeBoundedApplication.BoundedPresentation.presentation μX Phat phat l u
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let model := noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l / 2) (2 * u))
    Assumptions.NuisanceTwiceDifferentiable μX intervalReference (Measure.count : Measure Bool)
      (continuousSliceClass l u) model (p Phat) (q (trainingMarginal Phat)) normG normK r
      continuousGammaSlice (apeAlphaSlice τ) := by
  dsimp only
  exact nuisances_twice_differentiable μX l u r hl h _ _ _ normG normK hG hK

end Papers.GeneralFunctional.ApeBoundedApplication.NuisanceC2


namespace Papers.GeneralFunctional.ApeBoundedApplication.RatioOffsetUniform
open LinearRatioRegularityComponents
variable {Z W : Type*} [MeasurableSpace Z]

/-- Assume [measurability of `(A (p,q))`](hyp:hn), and [measurability of `(B (p,q))`](hyp:hm), and [measurability of `(A d)`](hyp:ha), and [measurability of `(B d)`](hyp:hb), and [positivity `0 < l`](hyp:hl), and [nonnegativity `0 ≤ C`](hyp:hC), and [nonnegativity `0 ≤ D`](hyp:hD), and [the almost-everywhere bounds `∀ᵐ z ∂μ,l ≤ B (p,q) z ∧ |A (p,q) z| ≤ C ∧ |B (p,q) z| ≤ C`](hyp:hBase), and [the almost-everywhere bounds `∀ᵐ z ∂μ,|A d z| ≤ D ∧ |B d z| ≤ D`](hyp:hDir). Then [Bounded ratio coefficients identify the exact first derivative class after a fixed scalar offset](goal).

The conclusion in notation is `nuisanceFirst μ (fun p q z => LinearRatioRegularityComponents.ratioValue A B p q z - c) p q d = nuisanceFirst μ (LinearRatioRegularityComponents.ratioValue A B) p q d`. -/
lemma first_eq (μ : Measure Z) [IsFiniteMeasure μ]
    (A B : RawDirection Z W →ₗ[ℝ] (Z → ℝ)) (p : Z × W → ℝ) (q : Z → ℝ) (d : RawDirection Z W)
    (hn : Measurable (A (p,q))) (hm : Measurable (B (p,q))) (ha : Measurable (A d)) (hb : Measurable (B d))
    (l C D c : ℝ) (hl : 0 < l) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hBase : ∀ᵐ z ∂μ,l ≤ B (p,q) z ∧ |A (p,q) z| ≤ C ∧ |B (p,q) z| ≤ C)
    (hDir : ∀ᵐ z ∂μ,|A d z| ≤ D ∧ |B d z| ≤ D) :
    nuisanceFirst μ (fun p q z => ratioValue A B p q z - c) p q d = nuisanceFirst μ (ratioValue A B) p q d := by
  have hR : 0 < 1 + C + D := by positivity
  have hc : ∀ᵐ z ∂μ,l ≤ B (p,q) z ∧ |A (p,q) z| ≤ 1+C+D ∧ |B (p,q) z| ≤ 1+C+D ∧
      |A d z| ≤ 1+C+D ∧ |B d z| ≤ 1+C+D := by
    filter_upwards [hBase,hDir] with z hz hd
    exact ⟨hz.1,hz.2.1.trans (by linarith),hz.2.2.trans (by linarith),hd.1.trans (by linarith),hd.2.trans (by linarith)⟩
  exact ApeBoundedApplication.NuisanceShift.first_sub_eq μ (ratioValue A B) p q d (fun _ => c) (memLp_const c)
    (first_regular μ A B p q d hn hm ha hb l (1+C+D) hl hR hc).1

/-- Assume [`(A (p,q))` is measurable](hyp:hn); [`(B (p,q))` is measurable](hyp:hm); [`(A d)` is measurable](hyp:had); [`(B d)` is measurable](hyp:hbd); [`(A e)` is measurable](hyp:hae); [`(B e)` is measurable](hyp:hbe); [`l` is positive](hyp:hl); [`C` is nonnegative](hyp:hC); [`D` is nonnegative](hyp:hD); [`E` is nonnegative](hyp:hE); [for almost every `z ∂μ`, `l` is at most `B (p,q) z` and `|A (p,q) z|` is at most `C` and `|B (p,q) z|` is at most `C`](hyp:hBase); [for almost every `z ∂μ`, `|A d z|` is at most `D` and `|B d z|` is at most `D`](hyp:hDir); [for almost every `z ∂μ`, `|A e z|` is at most `E` and `|B e z|` is at most `E`](hyp:hComp). Then [Bounded ratio rectangles identify the exact mixed derivative class after the same scalar offset](goal). -/
lemma second_eq (μ : Measure Z) [IsFiniteMeasure μ]
    (A B : RawDirection Z W →ₗ[ℝ] (Z → ℝ)) (p : Z × W → ℝ) (q : Z → ℝ) (d e : RawDirection Z W)
    (hn : Measurable (A (p,q))) (hm : Measurable (B (p,q)))
    (had : Measurable (A d)) (hbd : Measurable (B d)) (hae : Measurable (A e)) (hbe : Measurable (B e))
    (l C D E c : ℝ) (hl : 0 < l) (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hBase : ∀ᵐ z ∂μ,l ≤ B (p,q) z ∧ |A (p,q) z| ≤ C ∧ |B (p,q) z| ≤ C)
    (hDir : ∀ᵐ z ∂μ,|A d z| ≤ D ∧ |B d z| ≤ D)
    (hComp : ∀ᵐ z ∂μ,|A e z| ≤ E ∧ |B e z| ≤ E) :
    nuisanceSecond μ (fun p q z => ratioValue A B p q z - c) p q d e = nuisanceSecond μ (ratioValue A B) p q d e := by
  have hR : 0 < 1+C+D+E := by positivity
  have hc : ∀ᵐ z ∂μ,l ≤ B (p,q) z ∧ |A (p,q) z| ≤ 1+C+D+E ∧ |B (p,q) z| ≤ 1+C+D+E ∧
      |A d z| ≤ 1+C+D+E ∧ |B d z| ≤ 1+C+D+E ∧ |A e z| ≤ 1+C+D+E ∧ |B e z| ≤ 1+C+D+E := by
    filter_upwards [hBase,hDir,hComp] with z hz hd he
    exact ⟨hz.1,hz.2.1.trans (by linarith),hz.2.2.trans (by linarith),hd.1.trans (by linarith),
      hd.2.trans (by linarith),he.1.trans (by linarith),he.2.trans (by linarith)⟩
  obtain ⟨a,b,ha,hb,hr⟩ := (mixed_regular μ A B p q d e hn hm had hbd hae hbe l (1+C+D+E) hl hR hc).1
  exact ApeBoundedApplication.NuisanceShift.second_sub_eq μ (ratioValue A B) p q d e (fun _ => c) (memLp_const c)
    ⟨a,b,ha,hb,fun s t hs ht => (hr s t hs ht).1⟩

/-- Assume [`ν` is absolutely continuous with respect to `μ`](hyp:hAC); [`(A (p,q))` is measurable](hyp:hn); [`(B (p,q))` is measurable](hyp:hm); [`(A d)` is measurable](hyp:ha); [`(B d)` is measurable](hyp:hb); [`l` is positive](hyp:hl); [`C` is nonnegative](hyp:hC); [`D` is nonnegative](hyp:hD); [for almost every `z ∂μ`, `l` is at most `B (p,q) z` and `|A (p,q) z|` is at most `C` and `|B (p,q) z|` is at most `C`](hyp:hBase); [for almost every `z ∂μ`, `|A d z|` is at most `D` and `|B d z|` is at most `D`](hyp:hDir). Then [Fixed offsets retain the original first derivative bound under every dominated measure](goal). -/
lemma first_bound (μ ν : Measure Z) [IsFiniteMeasure μ] (hAC : ν ≪ μ)
    (A B : RawDirection Z W →ₗ[ℝ] (Z → ℝ)) (p : Z × W → ℝ) (q : Z → ℝ) (d : RawDirection Z W)
    (hn : Measurable (A (p,q))) (hm : Measurable (B (p,q))) (ha : Measurable (A d)) (hb : Measurable (B d))
    (l C D c : ℝ) (hl : 0 < l) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hBase : ∀ᵐ z ∂μ,l ≤ B (p,q) z ∧ |A (p,q) z| ≤ C ∧ |B (p,q) z| ≤ C)
    (hDir : ∀ᵐ z ∂μ,|A d z| ≤ D ∧ |B d z| ≤ D) :
    eLpNorm (l2First μ (fun p q z => ratioValue A B p q z - c) p q d) ⊤ ν ≤ ENNReal.ofReal ((2*C/l^2)*D) := by
  have heq := first_eq μ A B p q d hn hm ha hb l C D c hl hC hD hBase hDir
  simpa only [l2First,heq] using LinearRatioUniformComponents.first_bound μ ν hAC A B p q d hn hm ha hb l C D hl hC hD hBase hDir

/-- With [absolute continuity of `ν` with respect to `μ`](hyp:hAC); [measurability of `(A (p, q))`](hyp:hn); [measurability of `(B (p, q))`](hyp:hm); [measurability of `(A d)`](hyp:had); [measurability of `(B d)`](hyp:hbd); [measurability of `(A e)`](hyp:hae); [measurability of `(B e)`](hyp:hbe); [strict positivity of `l`](hyp:hl); [nonnegativity of `C`](hyp:hC); [nonnegativity of `D`](hyp:hD); [nonnegativity of `E`](hyp:hE); [for almost every `z` under `μ`, the bound `l ≤ B (p, q) z` and the bound `|A (p, q) z| ≤ C` and the bound `|B (p, q) z| ≤ C`](hyp:hBase); [for almost every `z` under `μ`, the bound `|A d z| ≤ D` and the bound `|B d z| ≤ D`](hyp:hDir); [for almost every `z` under `μ`, the bound `|A e z| ≤ E` and the bound `|B e z| ≤ E`](hyp:hComp), [Fixed offsets retain the original mixed derivative bound and both independent direction factors](goal). -/
lemma second_bound (μ ν : Measure Z) [IsFiniteMeasure μ] (hAC : ν ≪ μ)
    (A B : RawDirection Z W →ₗ[ℝ] (Z → ℝ)) (p : Z × W → ℝ) (q : Z → ℝ) (d e : RawDirection Z W)
    (hn : Measurable (A (p,q))) (hm : Measurable (B (p,q)))
    (had : Measurable (A d)) (hbd : Measurable (B d)) (hae : Measurable (A e)) (hbe : Measurable (B e))
    (l C D E c : ℝ) (hl : 0 < l) (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hBase : ∀ᵐ z ∂μ,l ≤ B (p,q) z ∧ |A (p,q) z| ≤ C ∧ |B (p,q) z| ≤ C)
    (hDir : ∀ᵐ z ∂μ,|A d z| ≤ D ∧ |B d z| ≤ D)
    (hComp : ∀ᵐ z ∂μ,|A e z| ≤ E ∧ |B e z| ≤ E) :
    eLpNorm (l2Second μ (fun p q z => ratioValue A B p q z - c) p q d e) ⊤ ν ≤ ENNReal.ofReal ((4*C/l^3)*D*E) := by
  have heq := second_eq μ A B p q d e hn hm had hbd hae hbe l C D E c hl hC hD hE hBase hDir hComp
  simpa only [l2Second,heq] using LinearRatioUniformComponents.second_bound μ ν hAC A B p q d e
    hn hm had hbd hae hbe l C D E hl hC hD hE hBase hDir hComp

/-- Assume [absolute continuity of the indicated measures (`(↑ν).AbsolutelyContinuous μ`)](hyp:hAC); [measurability (`Measurable (A (p, q))`)](hyp:hn); [measurability (`Measurable (B (p, q))`)](hyp:hm); [measurability (`Measurable (A d)`)](hyp:ha); [measurability (`Measurable (B d)`)](hyp:hb); [positivity of `l`](hyp:hl); [nonnegativity of `C`](hyp:hC); [nonnegativity of `D`](hyp:hD); [the almost-everywhere bounds `∀ᵐ (z : Z) ∂μ, l ≤ B (p, q) z ∧ |A (p, q) z| ≤ C ∧ |B (p, q) z| ≤ C`](hyp:hBase); [the almost-everywhere bounds `∀ᵐ (z : Z) ∂μ, |A d z| ≤ D ∧ |B d z| ≤ D`](hyp:hDir); [the almost-everywhere bounds `∀ᵐ (z : Z) ∂μ, l ≤ B (p, q) z + t * B d z`](hyp:hStep). Then [Fixed offsets cancel exactly in the original Taylor remainder under the actual dominated probability law](goal).

In notation: `eLpNorm (fun z => LinearRatioRegularityComponents.ratioValue A B (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z - c - (LinearRatioRegularityComponents.ratioValue A B p q z - c) - t * l2First μ (fun p q z => LinearRatioRegularityComponents.ratioValue A B p q z - c) p q d z) 2 ↑ν ≤ ENNReal.ofReal (4 * C / l ^ 3 * t ^ 2 * D ^ 2)`. -/
lemma taylor_bound (μ : Measure Z) [IsFiniteMeasure μ] (ν : ProbabilityMeasure Z) (hAC : (ν : Measure Z) ≪ μ)
    (A B : RawDirection Z W →ₗ[ℝ] (Z → ℝ)) (p : Z × W → ℝ) (q : Z → ℝ) (d : RawDirection Z W)
    (hn : Measurable (A (p,q))) (hm : Measurable (B (p,q))) (ha : Measurable (A d)) (hb : Measurable (B d))
    (l C D t c : ℝ) (hl : 0 < l) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hBase : ∀ᵐ z ∂μ,l ≤ B (p,q) z ∧ |A (p,q) z| ≤ C ∧ |B (p,q) z| ≤ C)
    (hDir : ∀ᵐ z ∂μ,|A d z| ≤ D ∧ |B d z| ≤ D)
    (hStep : ∀ᵐ z ∂μ,l ≤ B (p,q) z+t*B d z) :
    eLpNorm (fun z => (ratioValue A B (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z - c) -
      (ratioValue A B p q z - c) - t*l2First μ (fun p q z => ratioValue A B p q z - c) p q d z) 2 (ν : Measure Z) ≤
        ENNReal.ofReal ((4*C/l^3)*t^2*D^2) := by
  have heq := first_eq μ A B p q d hn hm ha hb l C D c hl hC hD hBase hDir
  have hFn : (fun z => (ratioValue A B (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z - c) -
      (ratioValue A B p q z - c) - t*l2First μ (fun p q z => ratioValue A B p q z - c) p q d z) =
      (fun z => ratioValue A B (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z -
        ratioValue A B p q z - t*l2First μ (ratioValue A B) p q d z) := by
    ext z
    simp only [l2First,heq]
    ring
  rw [hFn]
  exact LinearRatioUniformComponents.taylor_bound μ ν hAC A B p q d hn hm ha hb l C D t hl hC hD hBase hDir hStep

/-- Assume [absolute continuity of the indicated measures (`ν.AbsolutelyContinuous μ`)](hyp:hAC); [measurability (`Measurable (A (p, q))`)](hyp:hn); [measurability (`Measurable (B (p, q))`)](hyp:hm); [measurability (`Measurable (A d)`)](hyp:had); [measurability (`Measurable (B d)`)](hyp:hbd); [measurability (`Measurable (A e)`)](hyp:hae); [measurability (`Measurable (B e)`)](hyp:hbe); [positivity of `l`](hyp:hl); [nonnegativity of `C`](hyp:hC); [nonnegativity of `D`](hyp:hD); [nonnegativity of `E`](hyp:hE); [the almost-everywhere bounds `∀ᵐ (z : Z) ∂μ, l ≤ B (p, q) z ∧ |A (p, q) z| ≤ C ∧ |B (p, q) z| ≤ C`](hyp:hBase); [the almost-everywhere bounds `∀ᵐ (z : Z) ∂μ, |A d z| ≤ D ∧ |B d z| ≤ D`](hyp:hDir); [the almost-everywhere bounds `∀ᵐ (z : Z) ∂μ, |A e z| ≤ E ∧ |B e z| ≤ E`](hyp:hComp); [the almost-everywhere bounds `∀ᵐ (z : Z) ∂μ, l ≤ B (Definitions.affineDensity p d.1 t, Definitions.affineDensity q d.2 t) z ∧ |A (Definitions.affineDensity p d.1 t, Definitions.affineDensity q d.2 t) z| ≤ C ∧ |B (Definitions.affineDensity p d.1 t, Definitions.affineDensity q d.2 t) z| ≤ C`](hyp:hStep). Then [Fixed offsets retain first-derivative change bounds with both endpoint bounds and direction factors](goal).

In notation: `eLpNorm (fun z => l2First μ (fun p q z => LinearRatioRegularityComponents.ratioValue A B p q z - c) (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) e z - l2First μ (fun p q z => LinearRatioRegularityComponents.ratioValue A B p q z - c) p q e z) ⊤ ν ≤ ENNReal.ofReal ((2 / l ^ 2 + 2 * C ^ 2 / l ^ 4) * E * (|t| * D))`. -/
lemma first_change_bound (μ ν : Measure Z) [IsFiniteMeasure μ] (hAC : ν ≪ μ)
    (A B : RawDirection Z W →ₗ[ℝ] (Z → ℝ)) (p : Z × W → ℝ) (q : Z → ℝ) (d e : RawDirection Z W)
    (hn : Measurable (A (p,q))) (hm : Measurable (B (p,q)))
    (had : Measurable (A d)) (hbd : Measurable (B d)) (hae : Measurable (A e)) (hbe : Measurable (B e))
    (l C D E t c : ℝ) (hl : 0 < l) (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hBase : ∀ᵐ z ∂μ,l ≤ B (p,q) z ∧ |A (p,q) z| ≤ C ∧ |B (p,q) z| ≤ C)
    (hDir : ∀ᵐ z ∂μ,|A d z| ≤ D ∧ |B d z| ≤ D)
    (hComp : ∀ᵐ z ∂μ,|A e z| ≤ E ∧ |B e z| ≤ E)
    (hStep : ∀ᵐ z ∂μ,l ≤ B (Definitions.affineDensity p d.1 t,Definitions.affineDensity q d.2 t) z ∧
      |A (Definitions.affineDensity p d.1 t,Definitions.affineDensity q d.2 t) z| ≤ C ∧
      |B (Definitions.affineDensity p d.1 t,Definitions.affineDensity q d.2 t) z| ≤ C) :
    eLpNorm (fun z => l2First μ (fun p q z => ratioValue A B p q z - c) (Definitions.affineDensity p d.1 t)
      (Definitions.affineDensity q d.2 t) e z - l2First μ (fun p q z => ratioValue A B p q z - c) p q e z) ⊤ ν ≤
        ENNReal.ofReal ((2/l^2+2*C^2/l^4)*E*(|t| * D)) := by
  have hnStep : Measurable (A (Definitions.affineDensity p d.1 t,Definitions.affineDensity q d.2 t)) := by
    rw [LinearRatioUniformComponents.map_affine]
    exact hn.add (had.const_mul t)
  have hmStep : Measurable (B (Definitions.affineDensity p d.1 t,Definitions.affineDensity q d.2 t)) := by
    rw [LinearRatioUniformComponents.map_affine]
    exact hm.add (hbd.const_mul t)
  have h0 := first_eq μ A B p q e hn hm hae hbe l C E c hl hC hE hBase hComp
  have ht := first_eq μ A B _ _ e hnStep hmStep hae hbe l C E c hl hC hE hStep hComp
  simpa only [l2First,h0,ht] using LinearRatioUniformComponents.first_change_bound μ ν hAC A B p q d e
    hn hm had hbd hae hbe l C D E t hl hC hD hE hBase hDir hComp hStep

end Papers.GeneralFunctional.ApeBoundedApplication.RatioOffsetUniform

namespace Papers.GeneralFunctional.ApeBoundedApplication.UniformDerivative
open ApeBoundedApplication.Policy ApeBoundedApplication.PopulationTransport ApeBoundedApplication.Target ApeBoundedApplication.NuisanceC2
open WadCoefficientComponents

/-- Assume [measurability of `p`](hyp:hp), and [positivity `0 < l`](hyp:hl), and [the almost-everywhere bounds `∀ᵐ o ∂continuousReference μX,l / 2 ≤ p o ∧ p o ≤ 2 * u`](hyp:hBox), and [a C1 bijection of the closed unit interval with positive lower and finite upper absolute derivative bounds (`Assumptions.ApePolicyRegularity τ lower upper`)](hyp:hτ), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d`)](hyp:hd). Then [One base-only cap and separate homogeneous direction caps control both original nuisance ratios](goal).

The conclusion in notation is `have C := 1 + 4 * |u| + 4 * |u| / lower; have D := (2 + 2 / lower) * rawDirectionNorm μX intervalReference Measure.count normG normK d; Measurable (WadCoefficientComponents.gammaNumerator (p, q)) ∧ Measurable ((ApeBoundedApplication.NuisanceC2.alphaNumeratorMap τ) (p, q)) ∧ Measurable (WadCoefficientComponents.denominatorMap (p, q)) ∧ Measurable (WadCoefficientComponents.gammaNumerator d) ∧ Measurable ((ApeBoundedApplication.NuisanceC2.alphaNumeratorMap τ) d) ∧ Measurable (WadCoefficientComponents.denominatorMap d) ∧ (∀ᵐ (z : X × ℝ) ∂μX.prod intervalReference, l ≤ WadCoefficientComponents.denominatorMap (p, q) z ∧ |WadCoefficientComponents.gammaNumerator (p, q) z| ≤ C ∧ |(ApeBoundedApplication.NuisanceC2.alphaNumeratorMap τ) (p, q) z| ≤ C ∧ |WadCoefficientComponents.denominatorMap (p, q) z| ≤ C) ∧ ∀ᵐ (z : X × ℝ) ∂μX.prod intervalReference, |WadCoefficientComponents.gammaNumerator d z| ≤ D ∧ |(ApeBoundedApplication.NuisanceC2.alphaNumeratorMap τ) d z| ≤ D ∧ |WadCoefficientComponents.denominatorMap d z| ≤ D`. -/
lemma coefficient_data {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : Measurable p) (l u : ℝ) (hl : 0 < l)
    (hBox : ∀ᵐ o ∂continuousReference μX,l / 2 ≤ p o ∧ p o ≤ 2 * u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d) :
    let C := 1 + 4 * |u| + 4 * |u| / lower
    let D := (2 + 2 / lower) * rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
    Measurable (gammaNumerator (p,q)) ∧ Measurable (alphaNumeratorMap τ (p,q)) ∧ Measurable (denominatorMap (p,q)) ∧
    Measurable (gammaNumerator d) ∧ Measurable (alphaNumeratorMap τ d) ∧ Measurable (denominatorMap d) ∧
    (∀ᵐ z ∂μX.prod intervalReference,l ≤ denominatorMap (p,q) z ∧ |gammaNumerator (p,q) z| ≤ C ∧
      |alphaNumeratorMap τ (p,q) z| ≤ C ∧ |denominatorMap (p,q) z| ≤ C) ∧
    ∀ᵐ z ∂μX.prod intervalReference,|gammaNumerator d z| ≤ D ∧ |alphaNumeratorMap τ d z| ≤ D ∧ |denominatorMap d z| ≤ D := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  dsimp only
  let C := 1 + 4 * |u| + 4 * |u| / lower
  let N := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
  let D := (2 + 2 / lower) * N
  have hLower : 0 < lower := hτ.2.2.1
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hExtra : 0 ≤ 4 * |u| / lower := by positivity
  have hScale : 1 ≤ 2 + 2 / lower := by
    have hNonneg : 0 ≤ 2 / lower := by positivity
    linarith
  have hND : N ≤ D := by
    dsimp only [D]
    calc
      N = 1 * N := by ring
      _ ≤ (2 + 2 / lower) * N := mul_le_mul_of_nonneg_right hScale hN
  have hBaseM := continuous_mass_bounds μX p l u hBox
  have hBaseA := transported_mass_bounds μX hτ (fun z => continuousMass p z.1 z.2) (4 * |u|)
    (by positivity) (hBaseM.mono fun z hz => ⟨hl.le.trans hz.1,hz.2.trans (by linarith [le_abs_self u])⟩)
  have hCells := (Measure.ae_ae_of_ae_prod hBox).mono fun z hz => Measure.ae_count_iff.mp hz
  have hNorm := TargetDifferentialComponents.finite_direction_density_le_norm μX intervalReference
    (Measure.count : Measure Bool) normG normK hG hK d hd
  have hAbs := Case1FeasibilityComponents.ae_abs_of_top_bound (continuousReference μX) d.1 N hN hNorm.1
  have hDirCells := (Measure.ae_ae_of_ae_prod hAbs).mono fun z hz => Measure.ae_count_iff.mp hz
  have hDirA := alpha_direction_bounds μX hτ normG normK hG hK d hd
  have hBaseMeas := coefficient_measurable hτ (p,q) hp
  have hDirMeas := coefficient_measurable hτ d hd.1
  refine ⟨hp.comp (measurable_id.prodMk measurable_const),hBaseMeas.1,hBaseMeas.2,
    hd.1.comp (measurable_id.prodMk measurable_const),hDirMeas.1,hDirMeas.2,?_,?_⟩
  · filter_upwards [hBaseM,hBaseA,hCells] with z hm ha hc
    refine ⟨hm.1,?_,?_,?_⟩
    · change |p (z,true)| ≤ C
      rw [abs_of_nonneg (by linarith [(hc true).1])]
      dsimp only [C]
      linarith [(hc true).2,le_abs_self u,abs_nonneg u]
    · change |continuousMass p z.1 (policyInverse τ z.2) /
        (|derivWithin τ (Set.Icc 0 1) (policyInverse τ z.2)|)| ≤ C
      rw [abs_of_nonneg ha.1]
      dsimp only [C]
      linarith [ha.2,abs_nonneg u]
    · change |continuousMass p z.1 z.2| ≤ C
      rw [abs_of_nonneg (hl.le.trans hm.1)]
      dsimp only [C]
      linarith [hm.2,le_abs_self u,abs_nonneg u]
  · filter_upwards [hDirCells,hDirA] with z hc ha
    exact ⟨(hc true).trans hND,ha.1,ha.2⟩

/-- Assume [`p` is measurable](hyp:hp); [`l` is positive](hyp:hl); [for almost every `o ∂continuousReference μX`, `l / 2` is at most `p o` and `p o` is at most `2 * u`](hyp:hBox); [`τ` is a C1 bijection of the closed unit interval with absolute derivative between the positive lower bound `lower` and `upper`](hyp:hτ); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(continuousReference μX)`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod intervalReference)`](hyp:hK); [`d` has measurable integrable component densities and finite total signed-direction size for `(continuousReference μX) (μX.prod intervalReference) normG normK`](hyp:hd); [`ν` is absolutely continuous with respect to `μX.prod intervalReference`](hyp:hAC). Then [The sum of both actual first derivative norms keeps the original direction factor under any dominated measure](goal). -/
lemma first_derivative_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : Measurable p) (l u : ℝ) (hl : 0 < l)
    (hBox : ∀ᵐ o ∂continuousReference μX,l / 2 ≤ p o ∧ p o ≤ 2 * u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d)
    (ν : Measure (X × ℝ)) (hAC : ν ≪ μX.prod intervalReference) :
    let C := 1 + 4 * |u| + 4 * |u| / lower
    let K := 2 + 2 / lower
    let N := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
    eLpNorm (l2First (μX.prod intervalReference) (rawGamma continuousGammaSlice) p q d) ⊤ ν +
      eLpNorm (l2First (μX.prod intervalReference) (rawAlpha (apeAlphaSlice τ)) p q d) ⊤ ν ≤
        ENNReal.ofReal ((4 * C * K / l^2) * N) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  dsimp only
  let C := 1 + 4 * |u| + 4 * |u| / lower
  let K := 2 + 2 / lower
  let N := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
  let D := K * N
  have hLower : 0 < lower := hτ.2.2.1
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hD : 0 ≤ D := by dsimp only [D,K]; positivity
  obtain ⟨hnG,hnA,hm,hdG,hdA,hdB,hBase,hDir⟩ := coefficient_data μX p q hp l u hl hBox hτ normG normK hG hK d hd
  have hγ := LinearRatioUniformComponents.first_bound (μX.prod intervalReference) ν hAC
    gammaNumerator denominatorMap p q d hnG hm hdG hdB l C D hl hC hD
    (hBase.mono fun z hz => ⟨hz.1,hz.2.1,hz.2.2.2⟩) (hDir.mono fun z hz => ⟨hz.1,hz.2.2⟩)
  rw [gamma_ratio_formula] at hγ
  have hα := ApeBoundedApplication.RatioOffsetUniform.first_bound (μX.prod intervalReference) ν hAC
    (alphaNumeratorMap τ) denominatorMap p q d hnA hm hdA hdB l C D 1 hl hC hD
    (hBase.mono fun z hz => ⟨hz.1,hz.2.2.1,hz.2.2.2⟩) (hDir.mono fun z hz => ⟨hz.2.1,hz.2.2⟩)
  rw [← ApeBoundedApplication.NuisanceC2.alpha_ratio_formula τ] at hα
  apply (add_le_add hγ hα).trans_eq
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  dsimp only [D]
  ring

/-- Assume [measurability (`Measurable p`)](hyp:hp); [positivity of `l`](hyp:hl); [the almost-everywhere bounds `∀ᵐ (o : (X × ℝ) × Bool) ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u`](hyp:hBox); [the APE policy interval bijection, smoothness, and Jacobian bounds (`Assumptions.ApePolicyRegularity τ lower upper`)](hyp:hτ); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × ℝ) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × ℝ) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d`)](hyp:hd); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e`)](hyp:he); [absolute continuity of the indicated measures (`ν.AbsolutelyContinuous (μX.prod intervalReference)`)](hyp:hAC). Then [The sum of both actual mixed derivative norms keeps both independent original direction factors](goal).

In notation: `have C := 1 + 4 * |u| + 4 * |u| / lower; have K := 2 + 2 / lower; have N := rawDirectionNorm μX intervalReference Measure.count normG normK d; have M := rawDirectionNorm μX intervalReference Measure.count normG normK e; eLpNorm (l2Second (μX.prod intervalReference) (rawGamma continuousGammaSlice) p q d e) ⊤ ν + eLpNorm (l2Second (μX.prod intervalReference) (rawAlpha (apeAlphaSlice τ)) p q d e) ⊤ ν ≤ ENNReal.ofReal (8 * C * K ^ 2 / l ^ 3 * N * M)`. -/
lemma second_derivative_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : Measurable p) (l u : ℝ) (hl : 0 < l)
    (hBox : ∀ᵐ o ∂continuousReference μX,l / 2 ≤ p o ∧ p o ≤ 2 * u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d e : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d)
    (he : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e)
    (ν : Measure (X × ℝ)) (hAC : ν ≪ μX.prod intervalReference) :
    let C := 1 + 4 * |u| + 4 * |u| / lower
    let K := 2 + 2 / lower
    let N := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
    let M := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK e
    eLpNorm (l2Second (μX.prod intervalReference) (rawGamma continuousGammaSlice) p q d e) ⊤ ν +
      eLpNorm (l2Second (μX.prod intervalReference) (rawAlpha (apeAlphaSlice τ)) p q d e) ⊤ ν ≤
        ENNReal.ofReal ((8 * C * K^2 / l^3) * N * M) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  dsimp only
  let C := 1 + 4 * |u| + 4 * |u| / lower
  let K := 2 + 2 / lower
  let N := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
  let M := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK e
  let D := K * N
  let E := K * M
  have hLower : 0 < lower := hτ.2.2.1
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hD : 0 ≤ D := by dsimp only [D,K]; positivity
  have hE : 0 ≤ E := by dsimp only [E,K]; positivity
  obtain ⟨hnG,hnA,hm,hdG,hdA,hdB,hBase,hDir⟩ := coefficient_data μX p q hp l u hl hBox hτ normG normK hG hK d hd
  obtain ⟨_,_,_,heG,heA,heB,_,hComp⟩ := coefficient_data μX p q hp l u hl hBox hτ normG normK hG hK e he
  have hγ := LinearRatioUniformComponents.second_bound (μX.prod intervalReference) ν hAC
    gammaNumerator denominatorMap p q d e hnG hm hdG hdB heG heB l C D E hl hC hD hE
    (hBase.mono fun z hz => ⟨hz.1,hz.2.1,hz.2.2.2⟩) (hDir.mono fun z hz => ⟨hz.1,hz.2.2⟩)
    (hComp.mono fun z hz => ⟨hz.1,hz.2.2⟩)
  rw [gamma_ratio_formula] at hγ
  have hα := ApeBoundedApplication.RatioOffsetUniform.second_bound (μX.prod intervalReference) ν hAC
    (alphaNumeratorMap τ) denominatorMap p q d e hnA hm hdA hdB heA heB l C D E 1 hl hC hD hE
    (hBase.mono fun z hz => ⟨hz.1,hz.2.2.1,hz.2.2.2⟩) (hDir.mono fun z hz => ⟨hz.2.1,hz.2.2⟩)
    (hComp.mono fun z hz => ⟨hz.2.1,hz.2.2⟩)
  rw [← ApeBoundedApplication.NuisanceC2.alpha_ratio_formula τ] at hα
  apply (add_le_add hγ hα).trans_eq
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  dsimp only [D,E]
  ring

/-- With [strict positivity of `l`](hyp:hl); [a C1 bijection of the unit interval onto itself with positive lower and finite upper absolute derivative bounds for `τ lower upper`](hyp:hτ); [`phat` representing the density of `Phat` relative to `(continuousReference μX)`](hyp:hAnchor); [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(continuousReference μX) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod intervalReference) normK`](hyp:hK), [Uniformly at every regular base, both nuisance first-derivative essential norms have their sum bounded by the first coefficient times direction size; on every admitted regular rectangle, the second-derivative norms have their sum bounded by the second coefficient times both direction sizes, all under the fixed anchor marginal](goal).

The full original derivative-bound predicate holds uniformly over every regular base and admitted direction pair. -/
lemma derivatives_bounded {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u : ℝ) (hl : 0 < l)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ) (qhat : X × ℝ → ℝ)
    (hAnchor : RepresentsDensity (continuousReference μX) Phat phat)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK) :
    let C := 1 + 4 * |u| + 4 * |u| / lower
    let K := 2 + 2 / lower
    ∀ r : ℝ, Assumptions.NuisanceDerivativesBounded μX intervalReference (Measure.count : Measure Bool)
      (continuousSliceClass l u) model Phat phat qhat normG normK r continuousGammaSlice (apeAlphaSlice τ)
      (4 * C * K / l^2) (8 * C * K^2 / l^3) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  have hMarg := continuous_mass_represents μX Phat phat hAnchor
  have hAC : (trainingMarginal Phat : Measure (X × ℝ)) ≪ μX.prod intervalReference := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  dsimp only
  intro r P Q p q hBase
  have hBox := slice_bounds_ae μX p l u (hBase.1.2.2.2.mono fun x hx => hx.1)
  constructor
  · intro d hd
    exact first_derivative_bounds μX p q hBase.1.2.1.1 l u hl hBox hτ normG normK hG hK d hd.1 _ hAC
  · intro d e hd he _hRel
    exact second_derivative_bounds μX p q hBase.1.2.1.1 l u hl hBox hτ normG normK hG hK d e hd.1 he.1 _ hAC

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) Phat phat`)](hyp:hp); [the APE anchor density lower and upper bounds (`Assumptions.ApeAnchorBounded μX phat l u`)](hyp:hb); [the APE policy interval bijection, smoothness, and Jacobian bounds (`Assumptions.ApePolicyRegularity τ lower upper`)](hyp:hτ); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × ℝ) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × ℝ) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK). Then [One positive constant pair above any floor gives full original derivative bounds before all model and regularity radii](goal). -/
lemma bounded_model_derivative_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u : ℝ)
    (hb : Assumptions.ApeAnchorBounded μX phat l u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (floor : ℝ) :
    let C := 1 + 4 * |u| + 4 * |u| / lower
    let K := 2 + 2 / lower
    let F1 := 4 * C * K / l^2
    let F2 := 8 * C * K^2 / l^3
    let Fdelta := K^2 * (2 / l^2 + 2 * C^2 / l^4)
    let L1 := 1 + |floor| + F1 + Fdelta
    let L2 := 1 + |floor| + F2
    0 < L1 ∧ 0 < L2 ∧ floor ≤ min L1 L2 ∧ ∀ rModel rReg : ℝ,
      let p := ApeBoundedApplication.BoundedPresentation.presentation μX Phat phat l u
      let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
      let model := noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat rModel (l / 2) (2 * u))
      Assumptions.NuisanceTwiceDifferentiable μX intervalReference (Measure.count : Measure Bool)
        (continuousSliceClass l u) model (p Phat) (q (trainingMarginal Phat)) normG normK rReg continuousGammaSlice (apeAlphaSlice τ) ∧
      Assumptions.NuisanceDerivativesBounded μX intervalReference (Measure.count : Measure Bool)
        (continuousSliceClass l u) model Phat (p Phat) (q (trainingMarginal Phat)) normG normK rReg
        continuousGammaSlice (apeAlphaSlice τ) L1 L2 := by
  dsimp only
  let C := 1 + 4 * |u| + 4 * |u| / lower
  let K := 2 + 2 / lower
  let F1 := 4 * C * K / l^2
  let F2 := 8 * C * K^2 / l^3
  let Fdelta := K^2 * (2 / l^2 + 2 * C^2 / l^4)
  let L1 := 1 + |floor| + F1 + Fdelta
  let L2 := 1 + |floor| + F2
  have hLower : 0 < lower := hτ.2.2.1
  have hl : 0 < l := hb.1
  have hF1 : 0 ≤ F1 := by dsimp only [F1,C,K]; positivity
  have hF2 : 0 ≤ F2 := by dsimp only [F2,C,K]; positivity
  have hFd : 0 ≤ Fdelta := by dsimp only [Fdelta,C,K]; positivity
  have h1 : F1 ≤ L1 := by dsimp only [L1]; linarith [abs_nonneg floor]
  have h2 : F2 ≤ L2 := by dsimp only [L2]; linarith [abs_nonneg floor]
  have hAnchor : RepresentsDensity (continuousReference μX) Phat
      (ApeBoundedApplication.BoundedPresentation.presentation μX Phat phat l u Phat) := by
    rw [ApeBoundedApplication.BoundedPresentation.presentation_anchor]
    exact ApeBoundedApplication.BoundedPresentation.clip_represents _ Phat phat hp l u hb.2.2
  have hL1 : 0 < L1 := by dsimp only [L1]; positivity
  have hL2 : 0 < L2 := by dsimp only [L2]; positivity
  have hFloor : floor ≤ min L1 L2 := le_min
    (by dsimp only [L1]; linarith [le_abs_self floor])
    (by dsimp only [L2]; linarith [le_abs_self floor])
  refine ⟨hL1,hL2,hFloor,?_⟩
  intro rModel rReg
  refine ⟨ApeBoundedApplication.NuisanceC2.nuisances_twice_differentiable μX l u rReg hb.1 hτ _ _ _ normG normK hG hK,?_⟩
  intro P Q p q hBase
  obtain ⟨hFirst,hSecond⟩ := derivatives_bounded μX l u hb.1 hτ _ Phat _ _ hAnchor normG normK hG hK rReg P Q p q hBase
  constructor
  · intro d hd
    exact (hFirst d hd).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h1 ENNReal.toReal_nonneg))
  · intro d e hd he hRel
    exact (hSecond d e hd he hRel).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 ENNReal.toReal_nonneg) ENNReal.toReal_nonneg))

end Papers.GeneralFunctional.ApeBoundedApplication.UniformDerivative

namespace Papers.GeneralFunctional.ApeBoundedApplication.UniformNuisance
open ApeBoundedApplication.Policy ApeBoundedApplication.PopulationTransport ApeBoundedApplication.Target ApeBoundedApplication.NuisanceC2 ApeBoundedApplication.UniformDerivative
open WadCoefficientComponents

/-- Assume [measurability (`Measurable p`)](hyp:hp); [positivity of `l`](hyp:hl); [the almost-everywhere bounds `∀ᵐ (o : (X × ℝ) × Bool) ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u`](hyp:hBox); [the APE policy interval bijection, smoothness, and Jacobian bounds (`Assumptions.ApePolicyRegularity τ lower upper`)](hyp:hτ); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × ℝ) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × ℝ) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d`)](hyp:hd); [the almost-everywhere bounds `∀ᵐ (o : (X × ℝ) × Bool) ∂continuousReference μX, l / 2 ≤ Definitions.affineDensity p d.1 t o ∧ Definitions.affineDensity p d.1 t o ≤ 2 * u`](hyp:hStep); [absolute continuity of the indicated measures (`(↑ν).AbsolutelyContinuous (μX.prod intervalReference)`)](hyp:hAC). Then [The original sum of both Taylor remainders retains its time-square and original direction-norm-square factors](goal).

In notation: `have C := 1 + 4 * |u| + 4 * |u| / lower; have K := 2 + 2 / lower; have N := rawDirectionNorm μX intervalReference Measure.count normG normK d; eLpNorm (fun z => rawGamma continuousGammaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z - rawGamma continuousGammaSlice p q z - t * l2First (μX.prod intervalReference) (rawGamma continuousGammaSlice) p q d z) 2 ↑ν + eLpNorm (fun z => rawAlpha (apeAlphaSlice τ) (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z - rawAlpha (apeAlphaSlice τ) p q z - t * l2First (μX.prod intervalReference) (rawAlpha (apeAlphaSlice τ)) p q d z) 2 ↑ν ≤ ENNReal.ofReal (8 * C * K ^ 2 / l ^ 3 * t ^ 2 * N ^ 2)`. -/
lemma taylor_remainder_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : Measurable p) (l u : ℝ) (hl : 0 < l)
    (hBox : ∀ᵐ o ∂continuousReference μX,l / 2 ≤ p o ∧ p o ≤ 2 * u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d)
    (t : ℝ) (hStep : ∀ᵐ o ∂continuousReference μX,
      l / 2 ≤ Definitions.affineDensity p d.1 t o ∧ Definitions.affineDensity p d.1 t o ≤ 2 * u)
    (ν : ProbabilityMeasure (X × ℝ)) (hAC : (ν : Measure (X × ℝ)) ≪ μX.prod intervalReference) :
    let C := 1 + 4 * |u| + 4 * |u| / lower
    let K := 2 + 2 / lower
    let N := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
    eLpNorm (fun z => rawGamma continuousGammaSlice (Definitions.affineDensity p d.1 t)
      (Definitions.affineDensity q d.2 t) z - rawGamma continuousGammaSlice p q z -
      t * l2First (μX.prod intervalReference) (rawGamma continuousGammaSlice) p q d z) 2 (ν : Measure (X × ℝ)) +
    eLpNorm (fun z => rawAlpha (apeAlphaSlice τ) (Definitions.affineDensity p d.1 t)
      (Definitions.affineDensity q d.2 t) z - rawAlpha (apeAlphaSlice τ) p q z -
      t * l2First (μX.prod intervalReference) (rawAlpha (apeAlphaSlice τ)) p q d z) 2 (ν : Measure (X × ℝ)) ≤
      ENNReal.ofReal ((8 * C * K^2 / l^3) * t^2 * N^2) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  dsimp only
  let C := 1 + 4 * |u| + 4 * |u| / lower
  let K := 2 + 2 / lower
  let N := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
  let D := K * N
  have hLower : 0 < lower := hτ.2.2.1
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hD : 0 ≤ D := by dsimp only [D,K]; positivity
  obtain ⟨hnG,hnA,hm,hdG,hdA,hdB,hBase,hDir⟩ := coefficient_data μX p q hp l u hl hBox hτ normG normK hG hK d hd
  have hpStep : Measurable (Definitions.affineDensity p d.1 t) := hp.add (hd.1.const_mul t)
  obtain ⟨_,_,_,_,_,_,hBaseStep,_⟩ := coefficient_data μX _ (Definitions.affineDensity q d.2 t)
    hpStep l u hl hStep hτ normG normK hG hK d hd
  have hDen : ∀ᵐ z ∂μX.prod intervalReference,l ≤ denominatorMap (p,q) z + t * denominatorMap d z := by
    filter_upwards [hBaseStep] with z hz
    have h := hz.1
    rw [LinearRatioUniformComponents.map_affine] at h
    exact h
  have hγ := LinearRatioUniformComponents.taylor_bound (μX.prod intervalReference) ν hAC
    gammaNumerator denominatorMap p q d hnG hm hdG hdB l C D t hl hC hD
    (hBase.mono fun z hz => ⟨hz.1,hz.2.1,hz.2.2.2⟩) (hDir.mono fun z hz => ⟨hz.1,hz.2.2⟩) hDen
  rw [gamma_ratio_formula] at hγ
  have hα : eLpNorm (fun z => rawAlpha (apeAlphaSlice τ) (Definitions.affineDensity p d.1 t)
      (Definitions.affineDensity q d.2 t) z - rawAlpha (apeAlphaSlice τ) p q z -
      t * l2First (μX.prod intervalReference) (rawAlpha (apeAlphaSlice τ)) p q d z) 2 (ν : Measure (X × ℝ)) ≤
      ENNReal.ofReal ((4 * C / l^3) * t^2 * D^2) := by
    simpa only [ApeBoundedApplication.NuisanceC2.alpha_ratio_formula] using
      ApeBoundedApplication.RatioOffsetUniform.taylor_bound (μX.prod intervalReference) ν hAC
        (alphaNumeratorMap τ) denominatorMap p q d hnA hm hdA hdB l C D t 1 hl hC hD
        (hBase.mono fun z hz => ⟨hz.1,hz.2.2.1,hz.2.2.2⟩) (hDir.mono fun z hz => ⟨hz.2.1,hz.2.2⟩) hDen
  apply (add_le_add hγ hα).trans_eq
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  dsimp only [D]
  ring

/-- With [measurability of `p`](hyp:hp); [strict positivity of `l`](hyp:hl); [for almost every `o` under `continuousReference μX`, the bound `l / 2 ≤ p o` and the bound `p o ≤ 2 * u`](hyp:hBox); [a C1 bijection of the unit interval onto itself with positive lower and finite upper absolute derivative bounds for `τ lower upper`](hyp:hτ); [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(continuousReference μX) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod intervalReference) normK`](hyp:hK); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `(continuousReference μX) (μX.prod intervalReference) normG normK d`](hyp:hd); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `(continuousReference μX) (μX.prod intervalReference) normG normK e`](hyp:he); [for almost every `o` under `continuousReference μX`, the bound `l / 2 ≤ Definitions.affineDensity p d.1 t o` and the bound `Definitions.affineDensity p d.1 t o ≤ 2 * u`](hyp:hStep); [absolute continuity of `ν` with respect to `(μX.prod intervalReference)`](hyp:hAC), [The original maximum of both first-derivative changes retains the time and both original direction factors](goal). -/
lemma first_derivative_change_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : Measurable p) (l u : ℝ) (hl : 0 < l)
    (hBox : ∀ᵐ o ∂continuousReference μX,l / 2 ≤ p o ∧ p o ≤ 2 * u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d e : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d)
    (he : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e)
    (t : ℝ) (hStep : ∀ᵐ o ∂continuousReference μX,
      l / 2 ≤ Definitions.affineDensity p d.1 t o ∧ Definitions.affineDensity p d.1 t o ≤ 2 * u)
    (ν : Measure (X × ℝ)) (hAC : ν ≪ μX.prod intervalReference) :
    let C := 1 + 4 * |u| + 4 * |u| / lower
    let K := 2 + 2 / lower
    let Nd := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
    let Ne := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK e
    max (eLpNorm (fun z => l2First (μX.prod intervalReference) (rawGamma continuousGammaSlice)
      (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) e z -
      l2First (μX.prod intervalReference) (rawGamma continuousGammaSlice) p q e z) ⊤ ν)
      (eLpNorm (fun z => l2First (μX.prod intervalReference) (rawAlpha (apeAlphaSlice τ))
      (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) e z -
      l2First (μX.prod intervalReference) (rawAlpha (apeAlphaSlice τ)) p q e z) ⊤ ν) ≤
      ENNReal.ofReal ((K^2 * (2 / l^2 + 2 * C^2 / l^4)) * |t| * Nd * Ne) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  dsimp only
  let C := 1 + 4 * |u| + 4 * |u| / lower
  let K := 2 + 2 / lower
  let Nd := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
  let Ne := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK e
  let D := K * Nd
  let E := K * Ne
  have hLower : 0 < lower := hτ.2.2.1
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hNd : 0 ≤ Nd := ENNReal.toReal_nonneg
  have hNe : 0 ≤ Ne := ENNReal.toReal_nonneg
  have hD : 0 ≤ D := by dsimp only [D,K]; positivity
  have hE : 0 ≤ E := by dsimp only [E,K]; positivity
  obtain ⟨hnG,hnA,hm,hdG,hdA,hdB,hBase,hDir⟩ := coefficient_data μX p q hp l u hl hBox hτ normG normK hG hK d hd
  obtain ⟨_,_,_,heG,heA,heB,_,hComp⟩ := coefficient_data μX p q hp l u hl hBox hτ normG normK hG hK e he
  have hpStep : Measurable (Definitions.affineDensity p d.1 t) := hp.add (hd.1.const_mul t)
  obtain ⟨_,_,_,_,_,_,hBaseStep,_⟩ := coefficient_data μX _ (Definitions.affineDensity q d.2 t)
    hpStep l u hl hStep hτ normG normK hG hK e he
  have hγ := LinearRatioUniformComponents.first_change_bound (μX.prod intervalReference) ν hAC
    gammaNumerator denominatorMap p q d e hnG hm hdG hdB heG heB l C D E t hl hC hD hE
    (hBase.mono fun z hz => ⟨hz.1,hz.2.1,hz.2.2.2⟩) (hDir.mono fun z hz => ⟨hz.1,hz.2.2⟩)
    (hComp.mono fun z hz => ⟨hz.1,hz.2.2⟩) (hBaseStep.mono fun z hz => ⟨hz.1,hz.2.1,hz.2.2.2⟩)
  rw [gamma_ratio_formula] at hγ
  have hα := ApeBoundedApplication.RatioOffsetUniform.first_change_bound (μX.prod intervalReference) ν hAC
    (alphaNumeratorMap τ) denominatorMap p q d e hnA hm hdA hdB heA heB l C D E t 1 hl hC hD hE
    (hBase.mono fun z hz => ⟨hz.1,hz.2.2.1,hz.2.2.2⟩) (hDir.mono fun z hz => ⟨hz.2.1,hz.2.2⟩)
    (hComp.mono fun z hz => ⟨hz.2.1,hz.2.2⟩) (hBaseStep.mono fun z hz => ⟨hz.1,hz.2.2.1,hz.2.2.2⟩)
  rw [← ApeBoundedApplication.NuisanceC2.alpha_ratio_formula τ] at hα
  apply max_le
  · exact hγ.trans_eq (congrArg ENNReal.ofReal (by dsimp only [D,E]; ring))
  · exact hα.trans_eq (congrArg ENNReal.ofReal (by dsimp only [D,E]; ring))

/-- Assume [positivity `0 < l`](hyp:hl), and [a C1 bijection of the closed unit interval with positive lower and finite upper absolute derivative bounds (`Assumptions.ApePolicyRegularity τ lower upper`)](hyp:hτ), and [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hAnchor), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK). Then [The complete original Taylor predicate holds under the fixed actual anchor marginal for all radii and windows](goal).

The conclusion in notation is `have C := 1 + 4 * |u| + 4 * |u| / lower; have K := 2 + 2 / lower; ∀ (r ct : ℝ), Assumptions.NuisanceTaylorRemainders μX intervalReference Measure.count (continuousSliceClass l u) model Phat phat qhat normG normK r ct continuousGammaSlice (apeAlphaSlice τ) (8 * C * K ^ 2 / l ^ 3)`. -/
lemma taylor_remainders {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u : ℝ) (hl : 0 < l)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ) (qhat : X × ℝ → ℝ)
    (hAnchor : RepresentsDensity (continuousReference μX) Phat phat)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK) :
    let C := 1 + 4 * |u| + 4 * |u| / lower
    let K := 2 + 2 / lower
    ∀ r ct : ℝ, Assumptions.NuisanceTaylorRemainders μX intervalReference (Measure.count : Measure Bool)
      (continuousSliceClass l u) model Phat phat qhat normG normK r ct continuousGammaSlice (apeAlphaSlice τ)
      (8 * C * K^2 / l^3) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  have hMarg := continuous_mass_represents μX Phat phat hAnchor
  have hAC : (trainingMarginal Phat : Measure (X × ℝ)) ≪ μX.prod intervalReference := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  dsimp only
  intro r ct P Q p q hBase d a t hPath
  obtain ⟨Pt,Qt,_hPt,_hQt,hAt⟩ := hPath.2.1 t hPath.2.2.1
  have hBox := slice_bounds_ae μX p l u (hBase.1.2.2.2.mono fun x hx => hx.1)
  have hStep := slice_bounds_ae μX (Definitions.affineDensity p d.1 t) l u (hAt.1.2.2.2.mono fun x hx => hx.1)
  exact taylor_remainder_bounds μX p q hBase.1.2.1.1 l u hl hBox hτ normG normK hG hK
    d hPath.1.1 t hStep (trainingMarginal Phat) hAC

/-- Assume [`l` is positive](hyp:hl); [`τ` is a C1 bijection of the closed unit interval with absolute derivative between the positive lower bound `lower` and `upper`](hyp:hτ); [`phat` represents the density of `Phat` relative to `(continuousReference μX)`](hyp:hAnchor); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(continuousReference μX)`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod intervalReference)`](hyp:hK). Then [The complete original derivative-change predicate retains its maximum and both endpoint feasibility hypotheses](goal). -/
lemma first_derivative_changes {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u : ℝ) (hl : 0 < l)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ) (qhat : X × ℝ → ℝ)
    (hAnchor : RepresentsDensity (continuousReference μX) Phat phat)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK) :
    let C := 1 + 4 * |u| + 4 * |u| / lower
    let K := 2 + 2 / lower
    ∀ r ct : ℝ, Assumptions.FirstDerivativeChanges μX intervalReference (Measure.count : Measure Bool)
      (continuousSliceClass l u) model Phat phat qhat normG normK r ct continuousGammaSlice (apeAlphaSlice τ)
      (K^2 * (2 / l^2 + 2 * C^2 / l^4)) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  have hMarg := continuous_mass_represents μX Phat phat hAnchor
  have hAC : (trainingMarginal Phat : Measure (X × ℝ)) ≪ μX.prod intervalReference := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  dsimp only
  intro r ct P Q p q hBase d e a t hPath he _heEnd
  obtain ⟨Pt,Qt,_hPt,_hQt,hAt⟩ := hPath.2.1 t hPath.2.2.1
  have hBox := slice_bounds_ae μX p l u (hBase.1.2.2.2.mono fun x hx => hx.1)
  have hStep := slice_bounds_ae μX (Definitions.affineDensity p d.1 t) l u (hAt.1.2.2.2.mono fun x hx => hx.1)
  exact first_derivative_change_bounds μX p q hBase.1.2.1.1 l u hl hBox hτ normG normK hG hK
    d e hPath.1.1 he.1 t hStep (trainingMarginal Phat : Measure (X × ℝ)) hAC

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hp), and [a positive ordered density box holding almost everywhere for the anchor presentation (`Assumptions.ApeAnchorBounded μX phat l u`)](hyp:hb), and [a C1 bijection of the closed unit interval with positive lower and finite upper absolute derivative bounds (`Assumptions.ApePolicyRegularity τ lower upper`)](hyp:hτ), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK). Then [One shared positive pair above any floor proves all four original nuisance predicates before all radii and windows](goal).

The conclusion in notation is `have C := 1 + 4 * |u| + 4 * |u| / lower; have K := 2 + 2 / lower; have F1 := 4 * C * K / l ^ 2; have F2 := 8 * C * K ^ 2 / l ^ 3; have Fdelta := K ^ 2 * (2 / l ^ 2 + 2 * C ^ 2 / l ^ 4); have L1 := 1 + |floor| + F1 + Fdelta; have L2 := 1 + |floor| + F2; 0 < L1 ∧ 0 < L2 ∧ floor ≤ min L1 L2 ∧ ∀ (rModel rReg ct : ℝ), have p := ApeBoundedApplication.BoundedPresentation.presentation μX Phat phat l u; have q := applicationDensity (μX.prod intervalReference) fun x => True; have model := noShiftLocalModel (applicationLawClass (continuousReference μX) (fun x => True) phat rModel (l / 2) (2 * u)); Assumptions.NuisanceTwiceDifferentiable μX intervalReference Measure.count (continuousSliceClass l u) model (p Phat) (q (trainingMarginal Phat)) normG normK rReg continuousGammaSlice (apeAlphaSlice τ) ∧ Assumptions.NuisanceDerivativesBounded μX intervalReference Measure.count (continuousSliceClass l u) model Phat (p Phat) (q (trainingMarginal Phat)) normG normK rReg continuousGammaSlice (apeAlphaSlice τ) L1 L2 ∧ Assumptions.NuisanceTaylorRemainders μX intervalReference Measure.count (continuousSliceClass l u) model Phat (p Phat) (q (trainingMarginal Phat)) normG normK rReg ct continuousGammaSlice (apeAlphaSlice τ) L2 ∧ Assumptions.FirstDerivativeChanges μX intervalReference Measure.count (continuousSliceClass l u) model Phat (p Phat) (q (trainingMarginal Phat)) normG normK rReg ct continuousGammaSlice (apeAlphaSlice τ) L1`. -/
lemma bounded_model_uniform_nuisance_regularity {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u : ℝ)
    (hb : Assumptions.ApeAnchorBounded μX phat l u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (floor : ℝ) :
    let C := 1 + 4 * |u| + 4 * |u| / lower
    let K := 2 + 2 / lower
    let F1 := 4 * C * K / l^2
    let F2 := 8 * C * K^2 / l^3
    let Fdelta := K^2 * (2 / l^2 + 2 * C^2 / l^4)
    let L1 := 1 + |floor| + F1 + Fdelta
    let L2 := 1 + |floor| + F2
    0 < L1 ∧ 0 < L2 ∧ floor ≤ min L1 L2 ∧ ∀ rModel rReg ct : ℝ,
      let p := ApeBoundedApplication.BoundedPresentation.presentation μX Phat phat l u
      let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
      let model := noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat rModel (l / 2) (2 * u))
      Assumptions.NuisanceTwiceDifferentiable μX intervalReference (Measure.count : Measure Bool)
        (continuousSliceClass l u) model (p Phat) (q (trainingMarginal Phat)) normG normK rReg continuousGammaSlice (apeAlphaSlice τ) ∧
      Assumptions.NuisanceDerivativesBounded μX intervalReference (Measure.count : Measure Bool)
        (continuousSliceClass l u) model Phat (p Phat) (q (trainingMarginal Phat)) normG normK rReg
        continuousGammaSlice (apeAlphaSlice τ) L1 L2 ∧
      Assumptions.NuisanceTaylorRemainders μX intervalReference (Measure.count : Measure Bool)
        (continuousSliceClass l u) model Phat (p Phat) (q (trainingMarginal Phat)) normG normK rReg ct
        continuousGammaSlice (apeAlphaSlice τ) L2 ∧
      Assumptions.FirstDerivativeChanges μX intervalReference (Measure.count : Measure Bool)
        (continuousSliceClass l u) model Phat (p Phat) (q (trainingMarginal Phat)) normG normK rReg ct
        continuousGammaSlice (apeAlphaSlice τ) L1 := by
  dsimp only
  let C := 1 + 4 * |u| + 4 * |u| / lower
  let K := 2 + 2 / lower
  let F1 := 4 * C * K / l^2
  let F2 := 8 * C * K^2 / l^3
  let Fdelta := K^2 * (2 / l^2 + 2 * C^2 / l^4)
  let L1 := 1 + |floor| + F1 + Fdelta
  let L2 := 1 + |floor| + F2
  have hLower : 0 < lower := hτ.2.2.1
  have hl : 0 < l := hb.1
  have hF1 : 0 ≤ F1 := by dsimp only [F1,C,K]; positivity
  have hF2 : 0 ≤ F2 := by dsimp only [F2,C,K]; positivity
  have hFd : 0 ≤ Fdelta := by dsimp only [Fdelta,C,K]; positivity
  have h2 : F2 ≤ L2 := by dsimp only [L2]; linarith [abs_nonneg floor]
  have hdelta : Fdelta ≤ L1 := by dsimp only [L1]; linarith [abs_nonneg floor]
  obtain ⟨hL1,hL2,hFloor,hBounds⟩ := bounded_model_derivative_bounds μX Phat phat hp l u hb hτ normG normK hG hK floor
  have hAnchor : RepresentsDensity (continuousReference μX) Phat
      (ApeBoundedApplication.BoundedPresentation.presentation μX Phat phat l u Phat) := by
    rw [ApeBoundedApplication.BoundedPresentation.presentation_anchor]
    exact ApeBoundedApplication.BoundedPresentation.clip_represents _ Phat phat hp l u hb.2.2
  refine ⟨hL1,hL2,hFloor,?_⟩
  intro rModel rReg ct
  refine ⟨(hBounds rModel rReg).1,(hBounds rModel rReg).2,?_,?_⟩
  · intro P Q p q hBase d a t hPath
    have ht := taylor_remainders μX l u hb.1 hτ _ Phat _ _ hAnchor normG normK hG hK
      rReg ct P Q p q hBase d a t hPath
    exact ht.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (sq_nonneg t)) (sq_nonneg _)))
  · intro P Q p q hBase d e a t hPath he heEnd
    have hd := first_derivative_changes μX l u hb.1 hτ _ Phat _ _ hAnchor normG normK hG hK
      rReg ct P Q p q hBase d e a t hPath he heEnd
    exact hd.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        hdelta (abs_nonneg t)) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg))

end Papers.GeneralFunctional.ApeBoundedApplication.UniformNuisance

namespace Papers.GeneralFunctional.ApeBoundedApplication.TargetCoefficient
open ApeBoundedApplication.Policy ApeBoundedApplication.PopulationTransport ApeBoundedApplication.Riesz ApeBoundedApplication.Target
open WadCoefficientComponents

/-- Assume [the function `τ` of type `ℝ → ℝ`](hyp:τ); [the Boolean selector `b`](hyp:b); [the evaluation point `z`](hyp:z). Then [Tags original and forward-policy dose evaluations using the checked measurable interval extension](goal). -/
@[expose]
noncomputable def doseMap {X : Type*} (τ : ℝ → ℝ) (b : Bool) (z : X × ℝ) : X × ℝ :=
  (z.1,if b then intervalPolicy τ z.2 else z.2)

/-- For [the dose policy `τ`](hyp:τ), [the Boolean dose-evaluation tag `b`](hyp:b), define [the linear map sending a raw density direction to its outcome numerator evaluated at the policy-tagged dose](goal).

Each tagged regression numerator is a genuine pointwise linear map of raw density directions. -/
@[expose]
noncomputable def taggedNumerator {X : Type*} (τ : ℝ → ℝ) (b : Bool) :
    RawDirection (X × ℝ) Bool →ₗ[ℝ] (X × ℝ → ℝ) where
  toFun d := fun z => gammaNumerator d (doseMap τ b z)
  map_add' := by intro d e; funext z; exact congrFun (gammaNumerator.map_add d e) (doseMap τ b z)
  map_smul' := by intro a d; funext z; exact congrFun (gammaNumerator.map_smul a d) (doseMap τ b z)

/-- Assume [the function `τ` of type `ℝ → ℝ`](hyp:τ); [the Boolean selector `b`](hyp:b). Then [Each tagged marginal denominator is the same raw linear map evaluated at the tagged dose](goal). -/
@[expose]
noncomputable def taggedDenominator {X : Type*} (τ : ℝ → ℝ) (b : Bool) :
    RawDirection (X × ℝ) Bool →ₗ[ℝ] (X × ℝ → ℝ) where
  toFun d := fun z => denominatorMap d (doseMap τ b z)
  map_add' := by intro d e; funext z; exact congrFun (denominatorMap.map_add d e) (doseMap τ b z)
  map_smul' := by intro a d; funext z; exact congrFun (denominatorMap.map_smul a d) (doseMap τ b z)

/-- For [the dose policy `τ`](hyp:τ), [the raw training density `p`](hyp:p), [the raw target density `q`](hyp:q), [the training-and-target raw direction pair `d` and the second raw direction pair `e`](hyp:d,e), [the first path time `s` and the second path time `t`](hyp:s,t), [the covariate-and-dose evaluation point `z`](hyp:z), define [the two-parameter target-density value multiplied by the difference between the policy-evaluated and original-dose regression ratios at the same perturbed joint density](goal).

The physical target integrand retains the changing target density and both tagged regression ratios. -/
@[expose]
noncomputable def jointIntegrand {X : Type*} (τ : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ) (d e : RawDirection (X × ℝ) Bool)
    (s t : ℝ) (z : X × ℝ) : ℝ :=
  let ps := Definitions.twoParameterDensity p d.1 e.1 s t
  let qs := Definitions.twoParameterDensity q d.2 e.2 s t
  qs z * LinearRatioRegularityComponents.ratioValue (taggedNumerator τ true) (taggedDenominator τ true) ps qs z -
    qs z * LinearRatioRegularityComponents.ratioValue (taggedNumerator τ false) (taggedDenominator τ false) ps qs z

/-- [Both dose tags are globally measurable without global measurability of the raw policy](goal). -/
lemma dose_map_measurable {X : Type*} [MeasurableSpace X]
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper) (b : Bool) :
    Measurable (doseMap (X := X) τ b) := by
  cases b
  · exact measurable_id
  · exact measurable_fst.prodMk ((intervalPolicy_measurable h).comp measurable_snd)

/-- [Both dose tags preserve joint reference null sets under the original policy assumptions](goal). -/
lemma dose_map_quasiMeasurePreserving {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [SFinite μX] {τ : ℝ → ℝ} {lower upper : ℝ}
    (h : Assumptions.ApePolicyRegularity τ lower upper) (b : Bool) :
    Measure.QuasiMeasurePreserving (doseMap (X := X) τ b)
      (μX.prod intervalReference) (μX.prod intervalReference) := by
  cases b
  · exact Measure.QuasiMeasurePreserving.id _
  · exact (joint_quasiMeasurePreserving μX h).1

/-- With [measurability of `d.1`](hyp:hd), [Tagged numerator and denominator coefficients are measurable for every measurable raw joint density](goal). -/
lemma tagged_coefficient_measurable {X : Type*} [MeasurableSpace X]
    {τ : ℝ → ℝ} {lower upper : ℝ} (h : Assumptions.ApePolicyRegularity τ lower upper)
    (d : RawDirection (X × ℝ) Bool) (hd : Measurable d.1) (b : Bool) :
    Measurable (taggedNumerator τ b d) ∧ Measurable (taggedDenominator τ b d) := by
  have hT := dose_map_measurable (X := X) h b
  have hf := hd.comp (hT.prodMk (measurable_const : Measurable (fun _ : X × ℝ => false)))
  have ht := hd.comp (hT.prodMk (measurable_const : Measurable (fun _ : X × ℝ => true)))
  exact ⟨ht,hf.add ht⟩

/-- [The tagged ratio is exactly the original regression evaluated at that dose tag](goal). -/
lemma tagged_ratio_value {X : Type*} (τ : ℝ → ℝ) (b : Bool)
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ) (z : X × ℝ) :
    LinearRatioRegularityComponents.ratioValue (taggedNumerator τ b) (taggedDenominator τ b) p q z =
      rawGamma continuousGammaSlice p q (doseMap τ b z) := rfl

-- keep: Currently unused saved-checkpoint/API compatibility endpoint integrand_two_parameter_curve in ApeBoundedApplicationComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [The actual raw two-parameter target integrand has the literal weighted two-ratio coefficient form](goal). -/
lemma integrand_two_parameter_curve {X : Type*} (τ : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ) (d e : RawDirection (X × ℝ) Bool) (s t : ℝ) :
    jointIntegrand τ p q d e s t = fun z =>
      (q z+s*d.2 z+t*e.2 z) *
        ((taggedNumerator τ true (p,q) z+s*taggedNumerator τ true d z+t*taggedNumerator τ true e z) /
         (taggedDenominator τ true (p,q) z+s*taggedDenominator τ true d z+t*taggedDenominator τ true e z)) -
      (q z+s*d.2 z+t*e.2 z) *
        ((taggedNumerator τ false (p,q) z+s*taggedNumerator τ false d z+t*taggedNumerator τ false e z) /
         (taggedDenominator τ false (p,q) z+s*taggedDenominator τ false d z+t*taggedDenominator τ false e z)) := by
  funext z
  dsimp only [jointIntegrand]
  rw [LinearRatioRegularityComponents.two_parameter_curve,LinearRatioRegularityComponents.two_parameter_curve]
  rfl

/-- [The original physical slice equals its tagged joint-dose integral for every raw parameter pair](goal). -/
lemma slice_integral_eq {X : Type*} (τ : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ) (d e : RawDirection (X × ℝ) Bool)
    (x : X) (s t : ℝ) :
    slicePhi τ x
      (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t) x).1
      (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t) x).2 =
      ∫ v,jointIntegrand τ p q d e s t (x,v) ∂intervalReference := by
  unfold slicePhi
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
  simp only [jointIntegrand,tagged_ratio_value]
  have ht : doseMap τ true (x,v) = (x,τ v) := by simp [doseMap,intervalPolicy_eq hv]
  have hf : doseMap τ false (x,v) = (x,v) := rfl
  rw [ht,hf]
  let ps := Definitions.twoParameterDensity p d.1 e.1 s t
  let qs := Definitions.twoParameterDensity q d.2 e.2 s t
  change (continuousRegression ps x (τ v) - continuousRegression ps x v) * qs (x,v) =
    qs (x,v) * continuousRegression ps x (τ v) - qs (x,v) * continuousRegression ps x v
  ring

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) P p`)](hyp:hp); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod intervalReference) Q q`)](hyp:hq); [the equality `Q = trainingMarginal P`](hyp:hQ); [positivity of `l`](hyp:hl); [the almost-everywhere bounds `∀ᵐ (o : (X × ℝ) × Bool) ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u`](hyp:hBox). Then [Coupled represented laws bound the physical target density without fixing their covariate marginal](goal).

In notation: `∀ᵐ (z : X × ℝ) ∂μX.prod intervalReference, l ≤ q z ∧ |q z| ≤ 4 * |u|`. -/
lemma target_density_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p)
    (hq : RepresentsDensity (μX.prod intervalReference) Q q) (hQ : Q = trainingMarginal P)
    (l u : ℝ) (hl : 0 < l)
    (hBox : ∀ᵐ o ∂continuousReference μX,l / 2 ≤ p o ∧ p o ≤ 2 * u) :
    ∀ᵐ z ∂μX.prod intervalReference,l ≤ q z ∧ |q z| ≤ 4 * |u| := by
  have heq := WadTargetCoefficientComponents.target_density_eq_marginal μX P Q p q hp hq hQ
  have hm := continuous_mass_bounds μX p l u hBox
  filter_upwards [heq,hm] with z hz hb
  change q z = continuousMass p z.1 z.2 at hz
  rw [hz]
  exact ⟨hb.1,by rw [abs_of_nonneg (hl.le.trans hb.1)]; linarith [hb.2,le_abs_self u]⟩

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) P p`](hyp:hp), and [the density representation `RepresentsDensity (μX.prod intervalReference) Q q`](hyp:hq), and [the identity `Q = trainingMarginal P`](hyp:hQ), and [positivity `0 < l`](hyp:hl), and [the almost-everywhere bounds `∀ᵐ o ∂continuousReference μX,l / 2 ≤ p o ∧ p o ≤ 2 * u`](hyp:hBox), and [a C1 bijection of the closed unit interval with positive lower and finite upper absolute derivative bounds (`Assumptions.ApePolicyRegularity τ lower upper`)](hyp:hτ). Then [Both original and forward-policy evaluations share one full-measure set of base coefficient bounds](goal).

The conclusion in notation is `∀ᵐ (z : X × ℝ) ∂μX.prod intervalReference, ∀ (b : Bool), l ≤ (ApeBoundedApplication.TargetCoefficient.taggedDenominator τ b) (p, q) z ∧ |(ApeBoundedApplication.TargetCoefficient.taggedNumerator τ b) (p, q) z| ≤ 2 * |u| ∧ |(ApeBoundedApplication.TargetCoefficient.taggedDenominator τ b) (p, q) z| ≤ 4 * |u| ∧ |q z| ≤ 4 * |u|`. -/
lemma tagged_base_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p)
    (hq : RepresentsDensity (μX.prod intervalReference) Q q) (hQ : Q = trainingMarginal P)
    (l u : ℝ) (hl : 0 < l)
    (hBox : ∀ᵐ o ∂continuousReference μX,l / 2 ≤ p o ∧ p o ≤ 2 * u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper) :
    ∀ᵐ z ∂μX.prod intervalReference,∀ b : Bool,
      l ≤ taggedDenominator τ b (p,q) z ∧ |taggedNumerator τ b (p,q) z| ≤ 2 * |u| ∧
      |taggedDenominator τ b (p,q) z| ≤ 4 * |u| ∧ |q z| ≤ 4 * |u| := by
  have hCells := (Measure.ae_ae_of_ae_prod hBox).mono fun z hz => Measure.ae_count_iff.mp hz
  have hRaw : ∀ᵐ z ∂μX.prod intervalReference,l ≤ denominatorMap (p,q) z ∧
      |gammaNumerator (p,q) z| ≤ 2 * |u| ∧ |denominatorMap (p,q) z| ≤ 4 * |u| := by
    filter_upwards [hCells] with z hz
    have hm : l ≤ p (z,false) + p (z,true) := by linarith [(hz false).1,(hz true).1]
    refine ⟨hm,?_,?_⟩
    · change |p (z,true)| ≤ _
      rw [abs_of_nonneg (by linarith [(hz true).1])]
      linarith [(hz true).2,le_abs_self u]
    · change |p (z,false) + p (z,true)| ≤ _
      rw [abs_of_nonneg (hl.le.trans hm)]
      linarith [(hz false).2,(hz true).2,le_abs_self u]
  have hFalse := (dose_map_quasiMeasurePreserving μX hτ false).ae hRaw
  have hTrue := (dose_map_quasiMeasurePreserving μX hτ true).ae hRaw
  have hTarget := target_density_bounds μX P Q p q hp hq hQ l u hl hBox
  filter_upwards [hFalse,hTrue,hTarget] with z hf ht hqz
  intro b
  cases b
  · exact ⟨hf.1,hf.2.1,hf.2.2,hqz.2⟩
  · exact ⟨ht.1,ht.2.1,ht.2.2,hqz.2⟩

/-- Assume [`τ` is a C1 bijection of the closed unit interval with absolute derivative between the positive lower bound `lower` and `upper`](hyp:hτ); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(continuousReference μX)`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod intervalReference)`](hyp:hK); [`d` has measurable integrable component densities and finite total signed-direction size for `(continuousReference μX) (μX.prod intervalReference) normG normK`](hyp:hd). Then [Original finite-direction gauges bound both dose tags and the unshifted physical target-density direction](goal). -/
lemma tagged_direction_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d) :
    let N := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
    ∀ᵐ z ∂μX.prod intervalReference,∀ b : Bool,
      |taggedNumerator τ b d z| ≤ N ∧ |taggedDenominator τ b d z| ≤ 2 * N ∧ |d.2 z| ≤ N := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  dsimp only
  let N := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hNorm := TargetDifferentialComponents.finite_direction_density_le_norm μX intervalReference
    (Measure.count : Measure Bool) normG normK hG hK d hd
  have hJoint := Case1FeasibilityComponents.ae_abs_of_top_bound (continuousReference μX) d.1 N hN hNorm.1
  have hTarget := Case1FeasibilityComponents.ae_abs_of_top_bound (μX.prod intervalReference) d.2 N hN hNorm.2
  have hCells := (Measure.ae_ae_of_ae_prod hJoint).mono fun z hz => Measure.ae_count_iff.mp hz
  have hRaw : ∀ᵐ z ∂μX.prod intervalReference,|gammaNumerator d z| ≤ N ∧ |denominatorMap d z| ≤ 2 * N :=
    hCells.mono fun z hz => ⟨hz true,(abs_add_le _ _).trans (by linarith [hz false,hz true])⟩
  have hFalse := (dose_map_quasiMeasurePreserving μX hτ false).ae hRaw
  have hTrue := (dose_map_quasiMeasurePreserving μX hτ true).ae hRaw
  filter_upwards [hFalse,hTrue,hTarget] with z hf ht hq
  intro b
  cases b
  · exact ⟨hf.1,hf.2,hq⟩
  · exact ⟨ht.1,ht.2,hq⟩

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) P p`](hyp:hp), and [the density representation `RepresentsDensity (μX.prod intervalReference) Q q`](hyp:hq), and [the identity `Q = trainingMarginal P`](hyp:hQ), and [positivity `0 < l`](hyp:hl), and [the almost-everywhere bounds `∀ᵐ o ∂continuousReference μX,l / 2 ≤ p o ∧ p o ≤ 2 * u`](hyp:hBox), and [a C1 bijection of the closed unit interval with positive lower and finite upper absolute derivative bounds (`Assumptions.ApePolicyRegularity τ lower upper`)](hyp:hτ), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d`)](hyp:hd), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e`)](hyp:he). Then [Actual coupled raw presentations supply all measurable weighted-ratio coefficients on one common full-measure set](goal).

The conclusion in notation is `∃ R, 0 < R ∧ (∀ (b : Bool), Measurable ((ApeBoundedApplication.TargetCoefficient.taggedNumerator τ b) (p, q))) ∧ (∀ (b : Bool), Measurable ((ApeBoundedApplication.TargetCoefficient.taggedDenominator τ b) (p, q))) ∧ (∀ (b : Bool), Measurable ((ApeBoundedApplication.TargetCoefficient.taggedNumerator τ b) d)) ∧ (∀ (b : Bool), Measurable ((ApeBoundedApplication.TargetCoefficient.taggedDenominator τ b) d)) ∧ (∀ (b : Bool), Measurable ((ApeBoundedApplication.TargetCoefficient.taggedNumerator τ b) e)) ∧ (∀ (b : Bool), Measurable ((ApeBoundedApplication.TargetCoefficient.taggedDenominator τ b) e)) ∧ Measurable q ∧ Measurable d.2 ∧ Measurable e.2 ∧ ∀ᵐ (z : X × ℝ) ∂μX.prod intervalReference, ∀ (b : Bool), l ≤ (ApeBoundedApplication.TargetCoefficient.taggedDenominator τ b) (p, q) z ∧ |(ApeBoundedApplication.TargetCoefficient.taggedNumerator τ b) (p, q) z| ≤ R ∧ |(ApeBoundedApplication.TargetCoefficient.taggedDenominator τ b) (p, q) z| ≤ R ∧ |q z| ≤ R ∧ |(ApeBoundedApplication.TargetCoefficient.taggedNumerator τ b) d z| ≤ R ∧ |(ApeBoundedApplication.TargetCoefficient.taggedDenominator τ b) d z| ≤ R ∧ |(ApeBoundedApplication.TargetCoefficient.taggedNumerator τ b) e z| ≤ R ∧ |(ApeBoundedApplication.TargetCoefficient.taggedDenominator τ b) e z| ≤ R ∧ |d.2 z| ≤ R ∧ |e.2 z| ≤ R`. -/
lemma joint_coefficients {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p)
    (hq : RepresentsDensity (μX.prod intervalReference) Q q) (hQ : Q = trainingMarginal P)
    (l u : ℝ) (hl : 0 < l)
    (hBox : ∀ᵐ o ∂continuousReference μX,l / 2 ≤ p o ∧ p o ≤ 2 * u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d e : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d)
    (he : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e) :
    ∃ R : ℝ,0 < R ∧ (∀ b,Measurable (taggedNumerator τ b (p,q))) ∧
      (∀ b,Measurable (taggedDenominator τ b (p,q))) ∧
      (∀ b,Measurable (taggedNumerator τ b d)) ∧ (∀ b,Measurable (taggedDenominator τ b d)) ∧
      (∀ b,Measurable (taggedNumerator τ b e)) ∧ (∀ b,Measurable (taggedDenominator τ b e)) ∧
      Measurable q ∧ Measurable d.2 ∧ Measurable e.2 ∧
      ∀ᵐ z ∂μX.prod intervalReference,∀ b : Bool,
        l ≤ taggedDenominator τ b (p,q) z ∧ |taggedNumerator τ b (p,q) z| ≤ R ∧
        |taggedDenominator τ b (p,q) z| ≤ R ∧ |q z| ≤ R ∧
        |taggedNumerator τ b d z| ≤ R ∧ |taggedDenominator τ b d z| ≤ R ∧
        |taggedNumerator τ b e z| ≤ R ∧ |taggedDenominator τ b e z| ≤ R ∧ |d.2 z| ≤ R ∧ |e.2 z| ≤ R := by
  let Nd := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
  let Ne := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK e
  let R := 1 + 4 * |u| + 2 * Nd + 2 * Ne
  have hNd : 0 ≤ Nd := ENNReal.toReal_nonneg
  have hNe : 0 ≤ Ne := ENNReal.toReal_nonneg
  have hRC : 4 * |u| ≤ R := by dsimp only [R]; linarith
  have hRN : Nd ≤ R := by dsimp only [R]; linarith [abs_nonneg u]
  have hR2N : 2 * Nd ≤ R := by dsimp only [R]; linarith [abs_nonneg u]
  have hRM : Ne ≤ R := by dsimp only [R]; linarith [abs_nonneg u]
  have hR2M : 2 * Ne ≤ R := by dsimp only [R]; linarith [abs_nonneg u]
  have hBase := tagged_base_bounds μX P Q p q hp hq hQ l u hl hBox hτ
  have hDir := tagged_direction_bounds μX hτ normG normK hG hK d hd
  have hComp := tagged_direction_bounds μX hτ normG normK hG hK e he
  refine ⟨R,by dsimp only [R]; positivity,
    (fun b => (tagged_coefficient_measurable hτ (p,q) hp.1 b).1),
    (fun b => (tagged_coefficient_measurable hτ (p,q) hp.1 b).2),
    (fun b => (tagged_coefficient_measurable hτ d hd.1 b).1),
    (fun b => (tagged_coefficient_measurable hτ d hd.1 b).2),
    (fun b => (tagged_coefficient_measurable hτ e he.1 b).1),
    (fun b => (tagged_coefficient_measurable hτ e he.1 b).2),hq.1,hd.2.2.1,he.2.2.1,?_⟩
  filter_upwards [hBase,hDir,hComp] with z hz hd he
  intro b
  have hb := hz b
  have hdb := hd b
  have heb := he b
  exact ⟨hb.1,hb.2.1.trans ((by linarith [abs_nonneg u] : 2 * |u| ≤ 4 * |u|).trans hRC),
    hb.2.2.1.trans hRC,hb.2.2.2.trans hRC,hdb.1.trans hRN,hdb.2.1.trans hR2N,
    heb.1.trans hRM,heb.2.1.trans hR2M,hdb.2.2.trans hRN,heb.2.2.trans hRM⟩

/-- With [`p` representing the density of `P` relative to `(continuousReference μX)`](hyp:hp); [`q` representing the density of `Q` relative to `(μX.prod intervalReference)`](hyp:hq); [the equality `Q = trainingMarginal P`](hyp:hQ); [strict positivity of `l`](hyp:hl); [for almost every `o` under `continuousReference μX`, the bound `l / 2 ≤ p o` and the bound `p o ≤ 2 * u`](hyp:hBox); [a C1 bijection of the unit interval onto itself with positive lower and finite upper absolute derivative bounds for `τ lower upper`](hyp:hτ); [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(continuousReference μX) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod intervalReference) normK`](hyp:hK); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `(continuousReference μX) (μX.prod intervalReference) normG normK d`](hyp:hd); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `(continuousReference μX) (μX.prod intervalReference) normG normK e`](hyp:he), [The actual physical joint-dose integrand has a common differentiated rectangle with integrable parameter-independent envelopes](goal). -/
lemma joint_integrand_rectangle_data {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p)
    (hq : RepresentsDensity (μX.prod intervalReference) Q q) (hQ : Q = trainingMarginal P)
    (l u : ℝ) (hl : 0 < l)
    (hBox : ∀ᵐ o ∂continuousReference μX,l / 2 ≤ p o ∧ p o ≤ 2 * u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d e : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d)
    (he : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e) :
    let F := fun s t z => jointIntegrand τ p q d e s t z
    ∃ δ : ℝ,0 < δ ∧ ∃ B0 B1 B2 : X × ℝ → ℝ,
      Integrable B0 (μX.prod intervalReference) ∧ Integrable B1 (μX.prod intervalReference) ∧ Integrable B2 (μX.prod intervalReference) ∧
      (∀ s t : ℝ,|s| ≤ δ → |t| ≤ δ →
        AEStronglyMeasurable (F s t) (μX.prod intervalReference) ∧
        AEStronglyMeasurable (fun z => deriv (fun v => F s v z) t) (μX.prod intervalReference) ∧
        AEStronglyMeasurable (fun z => deriv (fun a => deriv (fun v => F a v z) t) s) (μX.prod intervalReference)) ∧
      ∀ᵐ z ∂μX.prod intervalReference,∀ s t : ℝ,|s| ≤ δ → |t| ≤ δ →
        HasDerivAt (fun v => F s v z) (deriv (fun v => F s v z) t) t ∧
        HasDerivAt (fun a => deriv (fun v => F a v z) t) (deriv (fun a => deriv (fun v => F a v z) t) s) s ∧
        |F s t z| ≤ B0 z ∧ |deriv (fun v => F s v z) t| ≤ B1 z ∧
        |deriv (fun a => deriv (fun v => F a v z) t) s| ≤ B2 z := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  obtain ⟨R,hR,hn,hm,had,hbd,hae,hbe,hw,hkd,hke,hCoeff⟩ :=
    joint_coefficients μX P Q p q hp hq hQ l u hl hBox hτ normG normK hG hK d e hd he
  simpa only [jointIntegrand,LinearRatioRegularityComponents.two_parameter_curve,Definitions.twoParameterDensity] using
    AteTargetRegularityComponents.weighted_binary_rectangle_data (μX.prod intervalReference)
      (fun b => taggedNumerator τ b (p,q)) (fun b => taggedDenominator τ b (p,q))
      (fun b => taggedNumerator τ b d) (fun b => taggedDenominator τ b d)
      (fun b => taggedNumerator τ b e) (fun b => taggedDenominator τ b e)
      q d.2 e.2 hn hm had hbd hae hbe hw hkd hke R l hR hl hCoeff

end Papers.GeneralFunctional.ApeBoundedApplication.TargetCoefficient

namespace Papers.GeneralFunctional.ApeBoundedApplication.TargetRegularity
open ApeBoundedApplication.Policy ApeBoundedApplication.PopulationTransport ApeBoundedApplication.Target ApeBoundedApplication.TargetCoefficient

/-- Assume [for every `b`, `(n b)` is measurable](hyp:hn); [for every `b`, `(m b)` is measurable](hyp:hm); [for every `b`, `(ad b)` is measurable](hyp:had); [for every `b`, `(bd b)` is measurable](hyp:hbd); [for every `b`, `(ae b)` is measurable](hyp:hae); [for every `b`, `(be b)` is measurable](hyp:hbe); [`w` is measurable](hyp:hw); [`kd` is measurable](hyp:hkd); [`ke` is measurable](hyp:hke); [for almost every `y ∂μ`, for every `tag : Bool`, for every `s t : ℝ`, `|s|` is at most `a` implies `|t|` is at most `b` implies `m tag y+s*bd tag y+t*be tag y` differs from `0`](hyp:hPos). Then [Two weighted ratios have measurable fibre derivatives on one common nonzero-denominator set for all parameters](goal). -/
lemma weighted_binary_fibre_measurable {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (n m ad bd ae be : Bool → Y → ℝ) (w kd ke : Y → ℝ)
    (hn : ∀ b,Measurable (n b)) (hm : ∀ b,Measurable (m b))
    (had : ∀ b,Measurable (ad b)) (hbd : ∀ b,Measurable (bd b))
    (hae : ∀ b,Measurable (ae b)) (hbe : ∀ b,Measurable (be b))
    (hw : Measurable w) (hkd : Measurable kd) (hke : Measurable ke) (a b : ℝ)
    (hPos : ∀ᵐ y ∂μ,∀ tag : Bool,∀ s t : ℝ,|s| ≤ a → |t| ≤ b →
      m tag y+s*bd tag y+t*be tag y ≠ 0) :
    let W := fun tag s t y => (w y+s*kd y+t*ke y)*
      ((n tag y+s*ad tag y+t*ae tag y)/(m tag y+s*bd tag y+t*be tag y))
    let F := fun s t y => W true s t y-W false s t y
    ∀ s t : ℝ,|s| ≤ a → |t| ≤ b →
      AEStronglyMeasurable (F s t) μ ∧
      AEStronglyMeasurable (fun y => deriv (fun v => F s v y) t) μ ∧
      AEStronglyMeasurable (fun y => deriv (fun u => deriv (fun v => F u v y) t) s) μ := by
  dsimp only
  let W := fun tag s t y => (w y+s*kd y+t*ke y)*
    ((n tag y+s*ad tag y+t*ae tag y)/(m tag y+s*bd tag y+t*be tag y))
  have hSingle (tag : Bool) := WadTargetRegularityComponents.weighted_ratio_fibre_measurable μ
    (n tag) (m tag) w (ad tag) (bd tag) (ae tag) (be tag) kd ke
    (hn tag) (hm tag) hw (had tag) (hbd tag) (hae tag) (hbe tag) hkd hke a b
    (hPos.mono fun y hy => hy tag)
  intro s t hs ht
  have hTrue := hSingle true s t hs ht
  have hFalse := hSingle false s t hs ht
  have hEq1 : (fun y => deriv (fun v => W true s v y-W false s v y) t) =ᵐ[μ]
      (fun y => deriv (fun v => W true s v y) t-deriv (fun v => W false s v y) t) := by
    filter_upwards [hPos] with y hy
    exact deriv_sub
      (AteTargetRegularityComponents.weighted_affine_ratio_partial (n true y) (m true y)
        (ad true y) (bd true y) (ae true y) (be true y) (w y) (kd y) (ke y) s t (hy true s t hs ht)).differentiableAt
      (AteTargetRegularityComponents.weighted_affine_ratio_partial (n false y) (m false y)
        (ad false y) (bd false y) (ae false y) (be false y) (w y) (kd y) (ke y) s t (hy false s t hs ht)).differentiableAt
  have hEq2 : (fun y => deriv (fun u => deriv (fun v => W true u v y-W false u v y) t) s) =ᵐ[μ]
      (fun y => deriv (fun u => deriv (fun v => W true u v y) t) s -
        deriv (fun u => deriv (fun v => W false u v y) t) s) := by
    filter_upwards [hPos] with y hy
    have hBinary := (AteTargetRegularityComponents.weighted_binary_ratio_partials
      (fun tag => n tag y) (fun tag => m tag y) (fun tag => ad tag y) (fun tag => bd tag y)
      (fun tag => ae tag y) (fun tag => be tag y) (w y) (kd y) (ke y) s t
      (fun tag => hy tag s t hs ht)).2.deriv
    have hT := (AteTargetRegularityComponents.weighted_affine_ratio_mixed_partial
      (n true y) (m true y) (ad true y) (bd true y) (ae true y) (be true y)
      (w y) (kd y) (ke y) s t (hy true s t hs ht)).deriv
    have hF := (AteTargetRegularityComponents.weighted_affine_ratio_mixed_partial
      (n false y) (m false y) (ad false y) (bd false y) (ae false y) (be false y)
      (w y) (kd y) (ke y) s t (hy false s t hs ht)).deriv
    exact hBinary.trans (congrArg₂ (· - ·) hT.symm hF.symm)
  exact ⟨hTrue.1.sub hFalse.1,(hTrue.2.1.sub hFalse.2.1).congr hEq1.symm,
    (hTrue.2.2.sub hFalse.2.2).congr hEq2.symm⟩

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) P p`)](hyp:hp); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod intervalReference) Q q`)](hyp:hq); [the equality `Q = trainingMarginal P`](hyp:hQ); [positivity of `l`](hyp:hl); [the almost-everywhere bounds `∀ᵐ (o : (X × ℝ) × Bool) ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u`](hyp:hBox); [the APE policy interval bijection, smoothness, and Jacobian bounds (`Assumptions.ApePolicyRegularity τ lower upper`)](hyp:hτ); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × ℝ) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × ℝ) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d`)](hyp:hd); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e`)](hyp:he). Then [Actual APE coefficients give one full-measure covariate set supporting all-parameter fibre derivative measurability](goal).

In notation: `∃ δ, 0 < δ ∧ ∀ᵐ (x : X) ∂μX, ∀ (s t : ℝ), |s| ≤ δ → |t| ≤ δ → AEStronglyMeasurable (fun v => ApeBoundedApplication.TargetCoefficient.jointIntegrand τ p q d e s t (x, v)) intervalReference ∧ AEStronglyMeasurable (fun v => deriv (fun b => ApeBoundedApplication.TargetCoefficient.jointIntegrand τ p q d e s b (x, v)) t) intervalReference ∧ AEStronglyMeasurable (fun v => deriv (fun a => deriv (fun b => ApeBoundedApplication.TargetCoefficient.jointIntegrand τ p q d e a b (x, v)) t) s) intervalReference`. -/
lemma fibre_measurable_data {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p)
    (hq : RepresentsDensity (μX.prod intervalReference) Q q) (hQ : Q = trainingMarginal P)
    (l u : ℝ) (hl : 0 < l)
    (hBox : ∀ᵐ o ∂continuousReference μX,l / 2 ≤ p o ∧ p o ≤ 2 * u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d e : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d)
    (he : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e) :
    ∃ δ : ℝ,0 < δ ∧ ∀ᵐ x ∂μX,∀ s t : ℝ,|s| ≤ δ → |t| ≤ δ →
      AEStronglyMeasurable (fun v => jointIntegrand τ p q d e s t (x,v)) intervalReference ∧
      AEStronglyMeasurable (fun v => deriv (fun b => jointIntegrand τ p q d e s b (x,v)) t) intervalReference ∧
      AEStronglyMeasurable (fun v => deriv (fun a => deriv (fun b => jointIntegrand τ p q d e a b (x,v)) t) s) intervalReference := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  obtain ⟨R,hR,hn,hm,had,hbd,hae,hbe,hw,hkd,hke,hCoeff⟩ :=
    joint_coefficients μX P Q p q hp hq hQ l u hl hBox hτ normG normK hG hK d e hd he
  let δ := min 1 (l / (4 * R))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hPos : ∀ᵐ z ∂μX.prod intervalReference,∀ tag : Bool,∀ s t : ℝ,|s| ≤ δ → |t| ≤ δ →
      taggedDenominator τ tag (p,q) z+s*taggedDenominator τ tag d z+t*taggedDenominator τ tag e z ≠ 0 := by
    filter_upwards [hCoeff] with z hz
    intro tag s t hs ht
    obtain ⟨hml,hnB,hmB,hqB,hadB,hbdB,haeB,hbeB,hkdB,hkeB⟩ := hz tag
    have h := AteTargetRegularityComponents.affine_rectangle_coefficient_bounds _ _ _ _ _ _ _ _ _ R l s t
      hl hR hml hnB hmB hqB hadB hbdB haeB hbeB hkdB hkeB hs ht
    exact ne_of_gt ((half_pos hl).trans_le h.1)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hPos] with x hx
  have hSection : Measurable (fun v : ℝ => (x,v)) := measurable_const.prodMk measurable_id
  have hF := weighted_binary_fibre_measurable intervalReference
    (fun tag v => taggedNumerator τ tag (p,q) (x,v)) (fun tag v => taggedDenominator τ tag (p,q) (x,v))
    (fun tag v => taggedNumerator τ tag d (x,v)) (fun tag v => taggedDenominator τ tag d (x,v))
    (fun tag v => taggedNumerator τ tag e (x,v)) (fun tag v => taggedDenominator τ tag e (x,v))
    (fun v => q (x,v)) (fun v => d.2 (x,v)) (fun v => e.2 (x,v))
    (fun tag => (hn tag).comp hSection) (fun tag => (hm tag).comp hSection)
    (fun tag => (had tag).comp hSection) (fun tag => (hbd tag).comp hSection)
    (fun tag => (hae tag).comp hSection) (fun tag => (hbe tag).comp hSection)
    (hw.comp hSection) (hkd.comp hSection) (hke.comp hSection) δ δ hx
  simpa only [jointIntegrand,LinearRatioRegularityComponents.two_parameter_curve,Definitions.twoParameterDensity] using hF

/-- With [`p` representing the density of `P` relative to `(continuousReference μX)`](hyp:hp); [`q` representing the density of `Q` relative to `(μX.prod intervalReference)`](hyp:hq); [the equality `Q = trainingMarginal P`](hyp:hQ); [strict positivity of `l`](hyp:hl); [for almost every `o` under `continuousReference μX`, the bound `l / 2 ≤ p o` and the bound `p o ≤ 2 * u`](hyp:hBox); [a C1 bijection of the unit interval onto itself with positive lower and finite upper absolute derivative bounds for `τ lower upper`](hyp:hτ); [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(continuousReference μX) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod intervalReference) normK`](hyp:hK); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `(continuousReference μX) (μX.prod intervalReference) normG normK d`](hyp:hd); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `(continuousReference μX) (μX.prod intervalReference) normG normK e`](hyp:he), [The original physical slice has outer integrable envelopes and genuine first/mixed derivatives on one common rectangle](goal). -/
lemma slice_rectangle_data {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p)
    (hq : RepresentsDensity (μX.prod intervalReference) Q q) (hQ : Q = trainingMarginal P)
    (l u : ℝ) (hl : 0 < l)
    (hBox : ∀ᵐ o ∂continuousReference μX,l / 2 ≤ p o ∧ p o ≤ 2 * u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d e : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d)
    (he : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e) :
    let f := fun s t x => slicePhi τ x
      (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t) x).1
      (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t) x).2
    ∃ δ : ℝ,0 < δ ∧ ∃ C0 C1 C2 : X → ℝ,Integrable C0 μX ∧ Integrable C1 μX ∧ Integrable C2 μX ∧
      (∀ s t : ℝ,|s| ≤ δ → |t| ≤ δ →
        AEStronglyMeasurable (f s t) μX ∧
        AEStronglyMeasurable (fun x => deriv (fun v => f s v x) t) μX ∧
        AEStronglyMeasurable (fun x => deriv (fun a => deriv (fun v => f a v x) t) s) μX) ∧
      ∀ᵐ x ∂μX,∀ s t : ℝ,|s| ≤ δ → |t| ≤ δ →
        HasDerivAt (fun v => f s v x) (deriv (fun v => f s v x) t) t ∧
        HasDerivAt (fun a => deriv (fun v => f a v x) t) (deriv (fun a => deriv (fun v => f a v x) t) s) s ∧
        |f s t x| ≤ C0 x ∧ |deriv (fun v => f s v x) t| ≤ C1 x ∧
        |deriv (fun a => deriv (fun v => f a v x) t) s| ≤ C2 x := by
  dsimp only
  let F := jointIntegrand τ p q d e
  let f := fun s t x => slicePhi τ x
    (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
      (Definitions.twoParameterDensity q d.2 e.2 s t) x).1
    (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
      (Definitions.twoParameterDensity q d.2 e.2 s t) x).2
  obtain ⟨δ0,hδ0,B0,B1,B2,hB0,hB1,hB2,hJM,hJA⟩ :=
    joint_integrand_rectangle_data μX P Q p q hp hq hQ l u hl hBox hτ normG normK hG hK d e hd he
  obtain ⟨δ1,hδ1,hFM⟩ := fibre_measurable_data μX P Q p q hp hq hQ l u hl hBox hτ normG normK hG hK d e hd he
  let a := min δ0 δ1
  have ha : 0 < a := lt_min hδ0 hδ1
  refine ⟨a / 2,half_pos ha,?_⟩
  refine WadTargetRegularityComponents.fibre_integrated_rectangle_data μX F f B0 B1 B2 a ha hB0 hB1 hB2 ?_ ?_ ?_ ?_
  · intro s t hs ht
    exact hJM s t (hs.trans (min_le_left _ _)) (ht.trans (min_le_left _ _))
  · exact hJA.mono fun z hz => fun s t hs ht => hz s t (hs.trans (min_le_left _ _)) (ht.trans (min_le_left _ _))
  · exact hFM.mono fun x hx => fun s t hs ht => hx s t (hs.trans (min_le_right _ _)) (ht.trans (min_le_right _ _))
  · exact ae_of_all _ fun x s t => slice_integral_eq τ p q d e x s t

/-- Assume [positivity `0 < l`](hyp:hl), and [a C1 bijection of the closed unit interval with positive lower and finite upper absolute derivative bounds (`Assumptions.ApePolicyRegularity τ lower upper`)](hyp:hτ), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK), and [the quantified identities and implications `∀ PQ ∈ model,PQ.2 = trainingMarginal PQ.1`](hyp:hNoShift). Then [The complete original slice-differentiation predicate holds on unchanged feasible directions and presented rectangles](goal).

The conclusion in notation is `Assumptions.SliceDifferentiationUnderIntegral μX intervalReference Measure.count (continuousSliceClass l u) model phat qhat normG normK r (ApeBoundedApplication.Target.slicePhi τ)`. -/
lemma slice_differentiation_under_integral {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u : ℝ) (hl : 0 < l)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (phat : (X × ℝ) × Bool → ℝ) (qhat : X × ℝ → ℝ)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (r : ℝ) (hNoShift : ∀ PQ ∈ model,PQ.2 = trainingMarginal PQ.1) :
    Assumptions.SliceDifferentiationUnderIntegral μX intervalReference (Measure.count : Measure Bool)
      (continuousSliceClass l u) model phat qhat normG normK r (slicePhi τ) := by
  intro P Q p q hBase d e hd he hRect
  have hBox := slice_bounds_ae μX p l u (hBase.1.2.2.2.mono fun x hx => hx.1)
  obtain ⟨δ,hδ,B0,B1,B2,hB0,hB1,hB2,hMeas,hAE⟩ :=
    slice_rectangle_data μX P Q p q hBase.1.2.1 hBase.1.2.2.1
      (hNoShift (P,Q) hBase.1.1) l u hl hBox hτ normG normK hG hK d e hd.1 he.1
  obtain ⟨a,b,ha,hb,hPresented,_hNeighborhood⟩ := hRect
  refine ⟨min a δ,min b δ,lt_min ha hδ,lt_min hb hδ,?_,B0,B1,B2,hB0,hB1,hB2,?_,?_⟩
  · intro s t hs ht
    exact hPresented s t (hs.trans (min_le_left _ _)) (ht.trans (min_le_left _ _))
  · intro s t hs ht
    exact hMeas s t (hs.trans (min_le_right _ _)) (ht.trans (min_le_right _ _))
  · exact hAE.mono fun x hx => fun s t hs ht => hx s t (hs.trans (min_le_right _ _)) (ht.trans (min_le_right _ _))

/-- Assume [`phat` represents the density of `Phat` relative to `(continuousReference μX)`](hyp:hp); [`phat` lies almost everywhere between `l` and `u` under the continuous reference based on `μX`, with `l` positive and no greater than `u`](hyp:hb); [`τ` is a C1 bijection of the closed unit interval with absolute derivative between the positive lower bound `lower` and `upper`](hyp:hτ); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(continuousReference μX)`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod intervalReference)`](hyp:hK). Then [The same bounded APE model satisfies full slice differentiation and genuine C2 for both integral and actual fixed targets](goal). -/
lemma bounded_model_slice_and_actual_target_C2 {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u rModel rReg : ℝ)
    (hb : Assumptions.ApeAnchorBounded μX phat l u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK) :
    let p := ApeBoundedApplication.BoundedPresentation.presentation μX Phat phat l u
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let model := noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat rModel (l / 2) (2 * u))
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let χIntegral := Definitions.CsTargetFunctional (apeLinearMap τ) γ
    let χActual := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.ApeTarget μX P τ
    Assumptions.SliceDifferentiationUnderIntegral μX intervalReference (Measure.count : Measure Bool)
      (continuousSliceClass l u) model (p Phat) (q (trainingMarginal Phat)) normG normK rReg (slicePhi τ) ∧
    Assumptions.TargetTwiceDifferentiable μX intervalReference (Measure.count : Measure Bool)
      (continuousSliceClass l u) model (p Phat) (q (trainingMarginal Phat)) normG normK χIntegral rReg ∧
    Assumptions.TargetTwiceDifferentiable μX intervalReference (Measure.count : Measure Bool)
      (continuousSliceClass l u) model (p Phat) (q (trainingMarginal Phat)) normG normK χActual rReg := by
  dsimp only
  let p := ApeBoundedApplication.BoundedPresentation.presentation μX Phat phat l u
  let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
  let model := noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat rModel (l / 2) (2 * u))
  let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
  let χIntegral := Definitions.CsTargetFunctional (apeLinearMap τ) γ
  let χActual := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.ApeTarget μX P τ
  obtain ⟨_,_,_,_,_,_,hRep,hEq,_⟩ :=
    ApeBoundedApplication.BoundedPresentation.bounded_model_representations μX Phat phat hp l u rModel hb hτ
  have hNoShift : ∀ PQ ∈ model,PQ.2 = trainingMarginal PQ.1 := by intro PQ hPQ; exact hPQ.2
  have hDom := slice_differentiation_under_integral μX l u hb.1 hτ model
    (p Phat) (q (trainingMarginal Phat)) normG normK hG hK rReg hNoShift
  have hC2 := TargetSliceRegularityComponents.target_C2_from_slice_hypotheses μX intervalReference
    (Measure.count : Measure Bool) (continuousSliceClass l u) model (p Phat) (q (trainingMarginal Phat))
    normG normK rReg (apeLinearMap τ) γ (slicePhi τ) hRep hDom
  exact ⟨hDom,hC2,DsTargetRegularityComponents.target_C2_congr_on_model μX intervalReference
    (Measure.count : Measure Bool) (continuousSliceClass l u) model (p Phat) (q (trainingMarginal Phat))
    normG normK rReg χActual χIntegral hEq hC2⟩

end Papers.GeneralFunctional.ApeBoundedApplication.TargetRegularity

namespace Papers.GeneralFunctional.ApeBoundedApplication.HessianIntegral
open ApeBoundedApplication.Policy ApeBoundedApplication.PopulationTransport ApeBoundedApplication.Target ApeBoundedApplication.TargetCoefficient ApeBoundedApplication.TargetRegularity

/-- For [the real parameter `n, m, ad, bd, ae, be, w, kd, ke`](hyp:n,m,ad,bd,ae,be,w,kd,ke), [The weighted mixed coefficient is kd*((ae*m-n*be)/m^2)+ke*((ad*m-n*bd)/m^2)+w*((2*n*bd*be-ad*m*be-ae*m*bd)/m^3), retaining both changes of target weight](goal). -/
@[expose]
noncomputable def weightedMixed (n m ad bd ae be w kd ke : ℝ) : ℝ :=
  kd*((ae*m-n*be)/m^2)+ke*((ad*m-n*bd)/m^2)+w*((2*n*bd*be-ad*m*be-ae*m*bd)/m^3)

/-- For [the function `τ` with input and output type `ℝ → ℝ`](hyp:τ); [the function `p` with input and output type `(X × ℝ) × Bool → ℝ`](hyp:p); [the function `q` with input and output type `X × ℝ → ℝ`](hyp:q); [the pair of raw direction densities `d, e`](hyp:d,e); [the parameter `z` in `X × ℝ`](hyp:z), [The full physical APE mixed integrand is the forward-policy coefficient minus the original-dose coefficient](goal). -/
@[expose]
noncomputable def mixedIntegrand {X : Type*} (τ : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ) (d e : RawDirection (X × ℝ) Bool) (z : X × ℝ) : ℝ :=
  weightedMixed (taggedNumerator τ true (p,q) z) (taggedDenominator τ true (p,q) z)
    (taggedNumerator τ true d z) (taggedDenominator τ true d z)
    (taggedNumerator τ true e z) (taggedDenominator τ true e z) (q z) (d.2 z) (e.2 z) -
  weightedMixed (taggedNumerator τ false (p,q) z) (taggedDenominator τ false (p,q) z)
    (taggedNumerator τ false d z) (taggedDenominator τ false d z)
    (taggedNumerator τ false e z) (taggedDenominator τ false e z) (q z) (d.2 z) (e.2 z)

/-- Assume [the pointwise nonvanishing `∀ tag : Bool,taggedDenominator τ tag (p,q) z ≠ 0`](hyp:hm). Then [The genuine joint mixed derivative at zero equals the complete physical mixed integrand on nonzero tagged marginals](goal).

The conclusion in notation is `deriv (fun s => deriv (fun t => ApeBoundedApplication.TargetCoefficient.jointIntegrand τ p q d e s t z) 0) 0 = ApeBoundedApplication.HessianIntegral.mixedIntegrand τ p q d e z`. -/
lemma joint_target_second_formula {X : Type*} (τ : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ) (d e : RawDirection (X × ℝ) Bool) (z : X × ℝ)
    (hm : ∀ tag : Bool,taggedDenominator τ tag (p,q) z ≠ 0) :
    deriv (fun s => deriv (fun t => jointIntegrand τ p q d e s t z) 0) 0 = mixedIntegrand τ p q d e z := by
  have h := AteTargetRegularityComponents.weighted_binary_ratio_partials
    (fun tag => taggedNumerator τ tag (p,q) z) (fun tag => taggedDenominator τ tag (p,q) z)
    (fun tag => taggedNumerator τ tag d z) (fun tag => taggedDenominator τ tag d z)
    (fun tag => taggedNumerator τ tag e z) (fun tag => taggedDenominator τ tag e z)
    (q z) (d.2 z) (e.2 z) 0 0 (by simpa only [zero_mul,add_zero] using hm)
  simpa only [jointIntegrand,LinearRatioRegularityComponents.two_parameter_curve,
    Definitions.twoParameterDensity,mixedIntegrand,weightedMixed,zero_mul,add_zero] using h.2.deriv

/-- Assume [`p` represents the density of `P` relative to `(continuousReference μX)`](hyp:hp); [`q` represents the density of `Q` relative to `(μX.prod intervalReference)`](hyp:hq); [`Q` equals `trainingMarginal P`](hyp:hQ); [`l` is positive](hyp:hl); [for almost every `o ∂continuousReference μX`, `l / 2` is at most `p o` and `p o` is at most `2 * u`](hyp:hBox); [`τ` is a C1 bijection of the closed unit interval with absolute derivative between the positive lower bound `lower` and `upper`](hyp:hτ); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(continuousReference μX)`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod intervalReference)`](hyp:hK); [`d` has measurable integrable component densities and finite total signed-direction size for `(continuousReference μX) (μX.prod intervalReference) normG normK`](hyp:hd); [`e` has measurable integrable component densities and finite total signed-direction size for `(continuousReference μX) (μX.prod intervalReference) normG normK`](hyp:he). Then [The genuine mixed derivative and physical mixed integrand are absolutely integrable before any Fubini step](goal). -/
lemma mixed_integrand_integrable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p)
    (hq : RepresentsDensity (μX.prod intervalReference) Q q) (hQ : Q = trainingMarginal P)
    (l u : ℝ) (hl : 0 < l)
    (hBox : ∀ᵐ o ∂continuousReference μX,l / 2 ≤ p o ∧ p o ≤ 2 * u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d e : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d)
    (he : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e) :
    Integrable (fun z => deriv (fun s => deriv (fun t => jointIntegrand τ p q d e s t z) 0) 0) (μX.prod intervalReference) ∧
    Integrable (mixedIntegrand τ p q d e) (μX.prod intervalReference) ∧
    (fun z => deriv (fun s => deriv (fun t => jointIntegrand τ p q d e s t z) 0) 0) =ᵐ[μX.prod intervalReference]
      mixedIntegrand τ p q d e := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  obtain ⟨δ,hδ,B0,B1,B2,_hB0,_hB1,hB2,hMeas,hAE⟩ :=
    joint_integrand_rectangle_data μX P Q p q hp hq hQ l u hl hBox hτ normG normK hG hK d e hd he
  have h0 : |(0 : ℝ)| ≤ δ := by simpa using hδ.le
  have hI : Integrable (fun z => deriv (fun s => deriv (fun t => jointIntegrand τ p q d e s t z) 0) 0)
      (μX.prod intervalReference) := hB2.mono' (hMeas 0 0 h0 h0).2.2
    (hAE.mono fun z hz => by simpa only [Real.norm_eq_abs] using (hz 0 0 h0 h0).2.2.2.2)
  have hBase := tagged_base_bounds μX P Q p q hp hq hQ l u hl hBox hτ
  have hEq : (fun z => deriv (fun s => deriv (fun t => jointIntegrand τ p q d e s t z) 0) 0) =ᵐ[μX.prod intervalReference]
      mixedIntegrand τ p q d e := hBase.mono fun z hz =>
    joint_target_second_formula τ p q d e z (fun tag => ne_of_gt (hl.trans_le (hz tag).1))
  exact ⟨hI,hI.congr hEq,hEq⟩

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) P p`)](hyp:hp); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod intervalReference) Q q`)](hyp:hq); [the equality `Q = trainingMarginal P`](hyp:hQ); [positivity of `l`](hyp:hl); [the almost-everywhere bounds `∀ᵐ (o : (X × ℝ) × Bool) ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u`](hyp:hBox); [the APE policy interval bijection, smoothness, and Jacobian bounds (`Assumptions.ApePolicyRegularity τ lower upper`)](hyp:hτ); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × ℝ) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × ℝ) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d`)](hyp:hd); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e`)](hyp:he). Then [The genuine physical slice mixed derivative equals the dose integral of the full mixed integrand almost everywhere](goal).

In notation: `sliceTargetSecond (ApeBoundedApplication.Target.slicePhi τ) p q d e =ᵐ[μX] fun x => ∫ (v : ℝ), ApeBoundedApplication.HessianIntegral.mixedIntegrand τ p q d e (x, v) ∂intervalReference`. -/
lemma slice_target_second_integral {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p)
    (hq : RepresentsDensity (μX.prod intervalReference) Q q) (hQ : Q = trainingMarginal P)
    (l u : ℝ) (hl : 0 < l)
    (hBox : ∀ᵐ o ∂continuousReference μX,l / 2 ≤ p o ∧ p o ≤ 2 * u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d e : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d)
    (he : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e) :
    sliceTargetSecond (slicePhi τ) p q d e =ᵐ[μX]
      (fun x => ∫ v,mixedIntegrand τ p q d e (x,v) ∂intervalReference) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  obtain ⟨δ0,hδ0,B0,B1,B2,hB0,hB1,hB2,_hJM,hJA⟩ :=
    joint_integrand_rectangle_data μX P Q p q hp hq hQ l u hl hBox hτ normG normK hG hK d e hd he
  obtain ⟨δ1,hδ1,hFM⟩ := fibre_measurable_data μX P Q p q hp hq hQ l u hl hBox hτ normG normK hG hK d e hd he
  have hMixed := mixed_integrand_integrable μX P Q p q hp hq hQ l u hl hBox hτ normG normK hG hK d e hd he
  let a := min δ0 δ1
  have ha : 0 < a := lt_min hδ0 hδ1
  filter_upwards [hB0.prod_right_ae,hB1.prod_right_ae,hB2.prod_right_ae,Measure.ae_ae_of_ae_prod hJA,
    hFM,Measure.ae_ae_of_ae_prod hMixed.2.2] with x hB0x hB1x hB2x hAx hMx hEqx
  have hMeas : ∀ s t : ℝ,|s| ≤ a → |t| ≤ a →
      AEStronglyMeasurable (fun v => jointIntegrand τ p q d e s t (x,v)) intervalReference ∧
      AEStronglyMeasurable (fun v => deriv (fun b => jointIntegrand τ p q d e s b (x,v)) t) intervalReference ∧
      AEStronglyMeasurable (fun v => deriv (fun c => deriv (fun b => jointIntegrand τ p q d e c b (x,v)) t) s) intervalReference := by
    intro s t hs ht
    exact hMx s t (hs.trans (min_le_right _ _)) (ht.trans (min_le_right _ _))
  have hAE := hAx.mono fun v hv => fun (s t : ℝ) (hs : |s| ≤ a) (ht : |t| ≤ a) =>
    hv s t (hs.trans (min_le_left _ _)) (ht.trans (min_le_left _ _))
  obtain ⟨_hI0,_hI1,_hI2,_hD,hDD,_hN0,_hN1,_hN2⟩ := WadTargetRegularityComponents.rectangle_integral_data intervalReference
    (fun s t v => jointIntegrand τ p q d e s t (x,v)) (fun v => B0 (x,v)) (fun v => B1 (x,v)) (fun v => B2 (x,v)) a a
    hB0x hB1x hB2x hMeas hAE 0 0 (by simpa using ha) (by simpa using ha)
  have hOuterEq : (fun s => deriv (fun t => slicePhi τ x
      (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t) x).1
      (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t) x).2) 0) =ᶠ[𝓝 (0 : ℝ)]
      (fun s => deriv (fun t => ∫ v,jointIntegrand τ p q d e s t (x,v) ∂intervalReference) 0) :=
    Eventually.of_forall (fun s => congrArg (fun g : ℝ → ℝ => deriv g 0)
      (funext fun t => slice_integral_eq τ p q d e x s t))
  have hActual := hDD.congr_of_eventuallyEq hOuterEq
  exact hActual.deriv.trans (integral_congr_ae hEqx)

/-- Assume [positivity `0 < l`](hyp:hl), and [a C1 bijection of the closed unit interval with positive lower and finite upper absolute derivative bounds (`Assumptions.ApePolicyRegularity τ lower upper`)](hyp:hτ), and [the quantified identities and implications `∀ PQ ∈ model,PQ.2 = trainingMarginal PQ.1`](hyp:hNoShift), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK), and [integrability of the actual raw target slice and equality of the target with its first-coordinate integral for every admissible presentation (`Assumptions.TargetSliceIntegral μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u) model (apeLinearMap τ) γ (slicePhi τ)`)](hyp:hRep), and [admissibility and both essential density distances lying within the anchor cap (`RegularBase μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u) model phat qhat r P Q p q`)](hyp:hBase), and [finite direction size together with a positive feasible regular segment (`LocalDirection μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u) model phat qhat normG normK r P Q p q d`)](hyp:hd), and [finite direction size together with a positive feasible regular segment (`LocalDirection μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u) model phat qhat normG normK r P Q p q e`)](hyp:he), and [a positive presented rectangle whose raw densities stay within the anchor neighborhood (`RegularRectangle μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u) model phat qhat r P Q p q d e`)](hyp:hRect). Then [The genuine integral-target Hessian equals the joint physical mixed integral after absolute integrability and fibre differentiation](goal).

The conclusion in notation is `Integrable (ApeBoundedApplication.HessianIntegral.mixedIntegrand τ p q d e) (μX.prod intervalReference) ∧ targetSecondRaw μX intervalReference Measure.count P Q (Definitions.CsTargetFunctional (apeLinearMap τ) γ) d e = ∫ (z : X × ℝ), ApeBoundedApplication.HessianIntegral.mixedIntegrand τ p q d e z ∂μX.prod intervalReference`. -/
lemma target_second_integral {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u : ℝ) (hl : 0 < l)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (hNoShift : ∀ PQ ∈ model,PQ.2 = trainingMarginal PQ.1)
    (phat : (X × ℝ) × Bool → ℝ) (qhat : X × ℝ → ℝ)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK) (r : ℝ)
    (γ : ProbabilityMeasure ((X × ℝ) × Bool) → X × ℝ → ℝ)
    (hRep : Assumptions.TargetSliceIntegral μX intervalReference (Measure.count : Measure Bool)
      (continuousSliceClass l u) model (apeLinearMap τ) γ (slicePhi τ))
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hBase : RegularBase μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u) model phat qhat r P Q p q)
    (d e : RawDirection (X × ℝ) Bool)
    (hd : LocalDirection μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u) model phat qhat normG normK r P Q p q d)
    (he : LocalDirection μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u) model phat qhat normG normK r P Q p q e)
    (hRect : RegularRectangle μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u) model phat qhat r P Q p q d e) :
    Integrable (mixedIntegrand τ p q d e) (μX.prod intervalReference) ∧
    targetSecondRaw μX intervalReference (Measure.count : Measure Bool) P Q
      (Definitions.CsTargetFunctional (apeLinearMap τ) γ) d e =
        ∫ z,mixedIntegrand τ p q d e z ∂μX.prod intervalReference := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  have hQ := hNoShift (P,Q) hBase.1.1
  have hBox := slice_bounds_ae μX p l u (hBase.1.2.2.2.mono fun x hx => hx.1)
  have hI := (mixed_integrand_integrable μX P Q p q hBase.1.2.1 hBase.1.2.2.1 hQ l u hl hBox hτ normG normK hG hK d e hd.1 he.1).2.1
  have hSlice := slice_target_second_integral μX P Q p q hBase.1.2.1 hBase.1.2.2.1 hQ l u hl hBox hτ normG normK hG hK d e hd.1 he.1
  have hDom := slice_differentiation_under_integral μX l u hl hτ model phat qhat normG normK hG hK r hNoShift
  have hSecond := Case1GapComponents.target_second_as_slice_integral μX intervalReference (Measure.count : Measure Bool)
    (continuousSliceClass l u) model phat qhat normG normK r (apeLinearMap τ) γ (slicePhi τ)
    hRep hDom P Q p q d e hBase hd he hRect
  exact ⟨hI,hSecond.trans ((integral_congr_ae hSlice).trans (integral_prod _ hI).symm)⟩

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) Phat phat`)](hyp:hp); [the APE anchor density lower and upper bounds (`Assumptions.ApeAnchorBounded μX phat l u`)](hyp:hb); [the APE policy interval bijection, smoothness, and Jacobian bounds (`Assumptions.ApePolicyRegularity τ lower upper`)](hyp:hτ); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × ℝ) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × ℝ) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK). Then [The actual fixed APE target Hessian equals the full physical mixed integral on the same bounded coupled model](goal). -/
lemma bounded_actual_target_second_integral {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u rModel rReg : ℝ)
    (hb : Assumptions.ApeAnchorBounded μX phat l u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK) :
    let pSelected := ApeBoundedApplication.BoundedPresentation.presentation μX Phat phat l u
    let qSelected := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let model := noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat rModel (l / 2) (2 * u))
    let χActual := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.ApeTarget μX P τ
    ∀ P Q p q,RegularBase μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u) model
      (pSelected Phat) (qSelected (trainingMarginal Phat)) rReg P Q p q →
    ∀ d e,LocalDirection μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u) model
      (pSelected Phat) (qSelected (trainingMarginal Phat)) normG normK rReg P Q p q d →
      LocalDirection μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u) model
        (pSelected Phat) (qSelected (trainingMarginal Phat)) normG normK rReg P Q p q e →
      RegularRectangle μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u) model
        (pSelected Phat) (qSelected (trainingMarginal Phat)) rReg P Q p q d e →
      Integrable (mixedIntegrand τ p q d e) (μX.prod intervalReference) ∧
      targetSecondRaw μX intervalReference (Measure.count : Measure Bool) P Q χActual d e =
        ∫ z,mixedIntegrand τ p q d e z ∂μX.prod intervalReference := by
  dsimp only
  let pSelected := ApeBoundedApplication.BoundedPresentation.presentation μX Phat phat l u
  let qSelected := applicationDensity (μX.prod intervalReference) (fun _ => True)
  let model := noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat rModel (l / 2) (2 * u))
  let γ := fun P => Definitions.selectedGamma continuousGammaSlice (pSelected P)
  let χActual := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.ApeTarget μX P τ
  have hNoShift : ∀ PQ ∈ model,PQ.2 = trainingMarginal PQ.1 := by intro PQ hPQ; exact hPQ.2
  obtain ⟨_,_,_,_,_,_,hRep,hEq,_⟩ :=
    ApeBoundedApplication.BoundedPresentation.bounded_model_representations μX Phat phat hp l u rModel hb hτ
  intro P Q p q hBase d e hd he hRect
  have hIntegral := target_second_integral μX l u hb.1 hτ model hNoShift
    (pSelected Phat) (qSelected (trainingMarginal Phat)) normG normK hG hK rReg γ hRep P Q p q hBase d e hd he hRect
  have hActual := DsTargetHessianComponents.target_second_congr_on_rectangle μX intervalReference (Measure.count : Measure Bool)
    (continuousSliceClass l u) model (pSelected Phat) (qSelected (trainingMarginal Phat)) rReg χActual
    (Definitions.CsTargetFunctional (apeLinearMap τ) γ) hEq P Q p q d e hRect
  exact ⟨hIntegral.1,hActual.trans hIntegral.2⟩

end Papers.GeneralFunctional.ApeBoundedApplication.HessianIntegral

namespace Papers.GeneralFunctional.ApeBoundedApplication.TargetHessian
open ApeBoundedApplication.Policy ApeBoundedApplication.PopulationTransport ApeBoundedApplication.Target ApeBoundedApplication.TargetCoefficient ApeBoundedApplication.TargetRegularity ApeBoundedApplication.HessianIntegral

/-- Assume [`p` represents the density of `P` relative to `(continuousReference μX)`](hyp:hp); [`q` represents the density of `Q` relative to `(μX.prod intervalReference)`](hyp:hq); [`Q` equals `trainingMarginal P`](hyp:hQ); [`l` is positive](hyp:hl); [for almost every `o ∂continuousReference μX`, `l / 2` is at most `p o` and `p o` is at most `2 * u`](hyp:hBox); [`τ` is a C1 bijection of the closed unit interval with absolute derivative between the positive lower bound `lower` and `upper`](hyp:hτ); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(continuousReference μX)`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod intervalReference)`](hyp:hK); [`d` has measurable integrable component densities and finite total signed-direction size for `(continuousReference μX) (μX.prod intervalReference) normG normK`](hyp:hd); [`e` has measurable integrable component densities and finite total signed-direction size for `(continuousReference μX) (μX.prod intervalReference) normG normK`](hyp:he). Then [The full physical mixed integrand has a base-only cap times both independent original direction norms](goal). -/
lemma mixed_integrand_bound {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p)
    (hq : RepresentsDensity (μX.prod intervalReference) Q q) (hQ : Q = trainingMarginal P)
    (l u : ℝ) (hl : 0 < l)
    (hBox : ∀ᵐ o ∂continuousReference μX,l / 2 ≤ p o ∧ p o ≤ 2 * u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d e : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d)
    (he : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e) :
    let B := 1 + 4 * |u|
    let Nd := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
    let Ne := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK e
    ∀ᵐ z ∂μX.prod intervalReference,|mixedIntegrand τ p q d e z| ≤
      (8 * (4 * B / l^2 + 4 * B^2 / l^3)) * Nd * Ne := by
  dsimp only
  let B := 1 + 4 * |u|
  let Nd := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
  let Ne := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK e
  let D := 2 * Nd
  let E := 2 * Ne
  let K := 4 * B / l^2 + 4 * B^2 / l^3
  have hNd : 0 ≤ Nd := ENNReal.toReal_nonneg
  have hNe : 0 ≤ Ne := ENNReal.toReal_nonneg
  have hB2 : 2 * |u| ≤ B := by dsimp only [B]; linarith [abs_nonneg u]
  have hB4 : 4 * |u| ≤ B := by dsimp only [B]; linarith
  have hND : Nd ≤ D := by dsimp only [D]; linarith
  have hNE : Ne ≤ E := by dsimp only [E]; linarith
  have hBase := tagged_base_bounds μX P Q p q hp hq hQ l u hl hBox hτ
  have hDir := tagged_direction_bounds μX hτ normG normK hG hK d hd
  have hComp := tagged_direction_bounds μX hτ normG normK hG hK e he
  filter_upwards [hBase,hDir,hComp] with z hz hdz hez
  let J := fun tag => weightedMixed (taggedNumerator τ tag (p,q) z) (taggedDenominator τ tag (p,q) z)
    (taggedNumerator τ tag d z) (taggedDenominator τ tag d z)
    (taggedNumerator τ tag e z) (taggedDenominator τ tag e z) (q z) (d.2 z) (e.2 z)
  have hTerm (tag : Bool) : |J tag| ≤ K * D * E :=
    AteTargetHessianComponents.weighted_mixed_homogeneous_bound _ _ _ _ _ _ _ _ _ B D E l hl
      (hz tag).1 ((hz tag).2.1.trans hB2) ((hz tag).2.2.1.trans hB4) ((hz tag).2.2.2.trans hB4)
      ((hdz tag).1.trans hND) (hdz tag).2.1 ((hez tag).1.trans hNE) (hez tag).2.1
      ((hdz tag).2.2.trans hND) ((hez tag).2.2.trans hNE)
  change |J true-J false| ≤ _
  calc
    _ ≤ |J true| + |J false| := abs_sub _ _
    _ ≤ K * D * E + K * D * E := add_le_add (hTerm true) (hTerm false)
    _ = _ := by dsimp only [D,E,K]; ring

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) P p`)](hyp:hp); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod intervalReference) Q q`)](hyp:hq); [the equality `Q = trainingMarginal P`](hyp:hQ); [positivity of `l`](hyp:hl); [the almost-everywhere bounds `∀ᵐ (o : (X × ℝ) × Bool) ∂continuousReference μX, l / 2 ≤ p o ∧ p o ≤ 2 * u`](hyp:hBox); [the APE policy interval bijection, smoothness, and Jacobian bounds (`Assumptions.ApePolicyRegularity τ lower upper`)](hyp:hτ); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × ℝ) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × ℝ) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK a`)](hyp:ha); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d`)](hyp:hd); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e`)](hyp:he); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) Pt (Definitions.affineDensity p a.1 t)`)](hyp:hpT); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod intervalReference) Qt (Definitions.affineDensity q a.2 t)`)](hyp:hqT); [the equality `Qt = trainingMarginal Pt`](hyp:hQT); [the almost-everywhere bounds `∀ᵐ (o : (X × ℝ) × Bool) ∂continuousReference μX, l / 2 ≤ Definitions.affineDensity p a.1 t o ∧ Definitions.affineDensity p a.1 t o ≤ 2 * u`](hyp:hBoxT). Then [Actual endpoint bounds and affine coefficient differences control the mixed integrand change with all three norm factors](goal).

In notation: `have B := 1 + 4 * |u|; have K := 2 * (2 / l ^ 2 + 2 * B ^ 2 / l ^ 4) + 4 * B / l ^ 3 + B * (2 / l ^ 3 + 6 * B ^ 3 / l ^ 6 + 4 * B / l ^ 4); have Na := rawDirectionNorm μX intervalReference Measure.count normG normK a; have Nd := rawDirectionNorm μX intervalReference Measure.count normG normK d; have Ne := rawDirectionNorm μX intervalReference Measure.count normG normK e; ∀ᵐ (z : X × ℝ) ∂μX.prod intervalReference, |ApeBoundedApplication.HessianIntegral.mixedIntegrand τ (Definitions.affineDensity p a.1 t) (Definitions.affineDensity q a.2 t) d e z - ApeBoundedApplication.HessianIntegral.mixedIntegrand τ p q d e z| ≤ 16 * K * |t| * Na * Nd * Ne`. -/
lemma mixed_integrand_change_bound {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p)
    (hq : RepresentsDensity (μX.prod intervalReference) Q q) (hQ : Q = trainingMarginal P)
    (l u : ℝ) (hl : 0 < l)
    (hBox : ∀ᵐ o ∂continuousReference μX,l / 2 ≤ p o ∧ p o ≤ 2 * u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (a d e : RawDirection (X × ℝ) Bool)
    (ha : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK a)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d)
    (he : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e)
    (Pt : ProbabilityMeasure ((X × ℝ) × Bool)) (Qt : ProbabilityMeasure (X × ℝ)) (t : ℝ)
    (hpT : RepresentsDensity (continuousReference μX) Pt (Definitions.affineDensity p a.1 t))
    (hqT : RepresentsDensity (μX.prod intervalReference) Qt (Definitions.affineDensity q a.2 t))
    (hQT : Qt = trainingMarginal Pt)
    (hBoxT : ∀ᵐ o ∂continuousReference μX,l / 2 ≤ Definitions.affineDensity p a.1 t o ∧
      Definitions.affineDensity p a.1 t o ≤ 2 * u) :
    let B := 1 + 4 * |u|
    let K := 2 * (2 / l^2 + 2 * B^2 / l^4) + 4 * B / l^3 + B * (2 / l^3 + 6 * B^3 / l^6 + 4 * B / l^4)
    let Na := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK a
    let Nd := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
    let Ne := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK e
    ∀ᵐ z ∂μX.prod intervalReference,
      |mixedIntegrand τ (Definitions.affineDensity p a.1 t) (Definitions.affineDensity q a.2 t) d e z -
        mixedIntegrand τ p q d e z| ≤ (16 * K) * |t| * Na * Nd * Ne := by
  dsimp only
  let B := 1 + 4 * |u|
  let K := 2 * (2 / l^2 + 2 * B^2 / l^4) + 4 * B / l^3 + B * (2 / l^3 + 6 * B^3 / l^6 + 4 * B / l^4)
  let Na := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK a
  let Nd := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
  let Ne := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK e
  let D := 2 * Nd
  let E := 2 * Ne
  let pt := Definitions.affineDensity p a.1 t
  let qt := Definitions.affineDensity q a.2 t
  have hNa : 0 ≤ Na := ENNReal.toReal_nonneg
  have hNd : 0 ≤ Nd := ENNReal.toReal_nonneg
  have hNe : 0 ≤ Ne := ENNReal.toReal_nonneg
  have hB2 : 2 * |u| ≤ B := by dsimp only [B]; linarith [abs_nonneg u]
  have hB4 : 4 * |u| ≤ B := by dsimp only [B]; linarith
  have hNA : Na ≤ 2 * Na := by linarith
  have hND : Nd ≤ D := by dsimp only [D]; linarith
  have hNE : Ne ≤ E := by dsimp only [E]; linarith
  have hBase := tagged_base_bounds μX P Q p q hp hq hQ l u hl hBox hτ
  have hStep := tagged_base_bounds μX Pt Qt pt qt hpT hqT hQT l u hl hBoxT hτ
  have hPerturb := tagged_direction_bounds μX hτ normG normK hG hK a ha
  have hDir := tagged_direction_bounds μX hτ normG normK hG hK d hd
  have hComp := tagged_direction_bounds μX hτ normG normK hG hK e he
  filter_upwards [hBase,hStep,hPerturb,hDir,hComp] with z hz htz haz hdz hez
  let J0 := fun tag => weightedMixed (taggedNumerator τ tag (p,q) z) (taggedDenominator τ tag (p,q) z)
    (taggedNumerator τ tag d z) (taggedDenominator τ tag d z)
    (taggedNumerator τ tag e z) (taggedDenominator τ tag e z) (q z) (d.2 z) (e.2 z)
  let JT := fun tag => weightedMixed (taggedNumerator τ tag (pt,qt) z) (taggedDenominator τ tag (pt,qt) z)
    (taggedNumerator τ tag d z) (taggedDenominator τ tag d z)
    (taggedNumerator τ tag e z) (taggedDenominator τ tag e z) (qt z) (d.2 z) (e.2 z)
  have hNdiff (tag : Bool) : |taggedNumerator τ tag (pt,qt) z-taggedNumerator τ tag (p,q) z| ≤ |t| * (2 * Na) := by
    change |taggedNumerator τ tag (Definitions.affineDensity p a.1 t,Definitions.affineDensity q a.2 t) z - _| ≤ _
    rw [LinearRatioUniformComponents.map_affine,add_sub_cancel_left,abs_mul]
    exact mul_le_mul_of_nonneg_left ((haz tag).1.trans hNA) (abs_nonneg t)
  have hMdiff (tag : Bool) : |taggedDenominator τ tag (pt,qt) z-taggedDenominator τ tag (p,q) z| ≤ |t| * (2 * Na) := by
    change |taggedDenominator τ tag (Definitions.affineDensity p a.1 t,Definitions.affineDensity q a.2 t) z - _| ≤ _
    rw [LinearRatioUniformComponents.map_affine,add_sub_cancel_left,abs_mul]
    exact mul_le_mul_of_nonneg_left (haz tag).2.1 (abs_nonneg t)
  have hQdiff : |qt z-q z| ≤ |t| * (2 * Na) := by
    change |(q z+t*a.2 z)-q z| ≤ _
    rw [add_sub_cancel_left,abs_mul]
    exact mul_le_mul_of_nonneg_left ((haz false).2.2.trans hNA) (abs_nonneg t)
  have hTerm (tag : Bool) : |JT tag-J0 tag| ≤ K * D * E * (|t| * (2 * Na)) :=
    AteTargetHessianComponents.weighted_mixed_change_bound _ _ _ _ _ _ _ _ _ _ _ _ l B D E (|t| * (2 * Na))
      hl (hz tag).1 (htz tag).1 ((hz tag).2.1.trans hB2) ((htz tag).2.1.trans hB2)
      ((hz tag).2.2.1.trans hB4) ((htz tag).2.2.1.trans hB4) ((hz tag).2.2.2.trans hB4)
      ((hdz tag).1.trans hND) (hdz tag).2.1 ((hez tag).1.trans hNE) (hez tag).2.1
      ((hdz tag).2.2.trans hND) ((hez tag).2.2.trans hNE) (hNdiff tag) (hMdiff tag) hQdiff
  change |(JT true-JT false)-(J0 true-J0 false)| ≤ _
  have heq : (JT true-JT false)-(J0 true-J0 false) = (JT true-J0 true)-(JT false-J0 false) := by ring
  rw [heq]
  calc
    _ ≤ |JT true-J0 true| + |JT false-J0 false| := abs_sub _ _
    _ ≤ K * D * E * (|t| * (2 * Na)) + K * D * E * (|t| * (2 * Na)) := add_le_add (hTerm true) (hTerm false)
    _ = _ := by dsimp only [D,E]; ring

/-- Assume [positivity `0 < l`](hyp:hl), and [a C1 bijection of the closed unit interval with positive lower and finite upper absolute derivative bounds (`Assumptions.ApePolicyRegularity τ lower upper`)](hyp:hτ), and [the quantified identities and implications `∀ PQ ∈ model,PQ.2 = trainingMarginal PQ.1`](hyp:hNoShift), and [integrability of the actual raw target slice and equality of the target with its first-coordinate integral for every admissible presentation (`Assumptions.TargetSliceIntegral μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u) model (apeLinearMap τ) γ (slicePhi τ)`)](hyp:hRep), and [the quantified identities and implications `∀ PQ ∈ model,χ PQ.1 PQ.2 = Definitions.CsTargetFunctional (apeLinearMap τ) γ PQ.1 PQ.2`](hyp:hEq), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK). Then [Both complete original Hessian clauses hold with actual endpoint rectangles and all original direction factors](goal).

The conclusion in notation is `have B := 1 + 4 * |u|; have H2 := 8 * (4 * B / l ^ 2 + 4 * B ^ 2 / l ^ 3); have H3 := 16 * (2 * (2 / l ^ 2 + 2 * B ^ 2 / l ^ 4) + 4 * B / l ^ 3 + B * (2 / l ^ 3 + 6 * B ^ 3 / l ^ 6 + 4 * B / l ^ 4)); ∀ (r ct : ℝ), Assumptions.TargetHessianBounds μX intervalReference Measure.count (continuousSliceClass l u) model phat qhat normG normK χ r ct (1 + H2) (1 + H3)`. -/
lemma target_hessian_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u : ℝ) (hl : 0 < l)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (hNoShift : ∀ PQ ∈ model,PQ.2 = trainingMarginal PQ.1)
    (γ : ProbabilityMeasure ((X × ℝ) × Bool) → X × ℝ → ℝ)
    (hRep : Assumptions.TargetSliceIntegral μX intervalReference (Measure.count : Measure Bool)
      (continuousSliceClass l u) model (apeLinearMap τ) γ (slicePhi τ))
    (χ : ProbabilityMeasure ((X × ℝ) × Bool) → ProbabilityMeasure (X × ℝ) → ℝ)
    (hEq : ∀ PQ ∈ model,χ PQ.1 PQ.2 = Definitions.CsTargetFunctional (apeLinearMap τ) γ PQ.1 PQ.2)
    (phat : (X × ℝ) × Bool → ℝ) (qhat : X × ℝ → ℝ)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK) :
    let B := 1 + 4 * |u|
    let H2 := 8 * (4 * B / l^2 + 4 * B^2 / l^3)
    let H3 := 16 * (2 * (2 / l^2 + 2 * B^2 / l^4) + 4 * B / l^3 + B * (2 / l^3 + 6 * B^3 / l^6 + 4 * B / l^4))
    ∀ r ct : ℝ,Assumptions.TargetHessianBounds μX intervalReference (Measure.count : Measure Bool)
      (continuousSliceClass l u) model phat qhat normG normK χ r ct (1 + H2) (1 + H3) := by
  let : IsProbabilityMeasure intervalReference := ⟨by simp [intervalReference,Real.volume_Icc]⟩
  dsimp only
  let B := 1 + 4 * |u|
  let H2 := 8 * (4 * B / l^2 + 4 * B^2 / l^3)
  let H3 := 16 * (2 * (2 / l^2 + 2 * B^2 / l^4) + 4 * B / l^3 + B * (2 / l^3 + 6 * B^3 / l^6 + 4 * B / l^4))
  intro r ct P Q p q hBase
  have hBox := slice_bounds_ae μX p l u (hBase.1.2.2.2.mono fun x hx => hx.1)
  constructor
  · intro d e hd he hRect
    let Nd := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
    let Ne := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK e
    have hNd : 0 ≤ Nd := ENNReal.toReal_nonneg
    have hNe : 0 ≤ Ne := ENNReal.toReal_nonneg
    have hI := target_second_integral μX l u hl hτ model hNoShift phat qhat normG normK hG hK r γ hRep P Q p q hBase d e hd he hRect
    have hActual := DsTargetHessianComponents.target_second_congr_on_rectangle μX intervalReference (Measure.count : Measure Bool)
      (continuousSliceClass l u) model phat qhat r χ (Definitions.CsTargetFunctional (apeLinearMap τ) γ) hEq P Q p q d e hRect
    rw [hActual,hI.2]
    have hBound := mixed_integrand_bound μX P Q p q hBase.1.2.1 hBase.1.2.2.1
      (hNoShift (P,Q) hBase.1.1) l u hl hBox hτ normG normK hG hK d e hd.1 he.1
    have hAbs : |∫ z,mixedIntegrand τ p q d e z ∂μX.prod intervalReference| ≤ H2 * Nd * Ne := by
      have hn := norm_integral_le_of_norm_le_const (μ := μX.prod intervalReference)
        (f := mixedIntegrand τ p q d e) (C := H2 * Nd * Ne)
        (hBound.mono fun z hz => by simpa only [Real.norm_eq_abs] using hz)
      simpa [Real.norm_eq_abs] using hn
    exact hAbs.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show H2 ≤ 1 + H2 by linarith) hNd) hNe)
  · intro a d e b t hPath hd he hRect
    dsimp only
    intro hRectT
    let Pt := signedPathLaw P ((continuousReference μX).withDensityᵥ a.1) t
    let Qt := signedPathLaw Q ((μX.prod intervalReference).withDensityᵥ a.2) t
    let pt := Definitions.affineDensity p a.1 t
    let qt := Definitions.affineDensity q a.2 t
    let Na := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK a
    let Nd := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
    let Ne := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK e
    have hNa : 0 ≤ Na := ENNReal.toReal_nonneg
    have hNd : 0 ≤ Nd := ENNReal.toReal_nonneg
    have hNe : 0 ≤ Ne := ENNReal.toReal_nonneg
    have hDirsT := Case1GapComponents.regular_rectangle_local_directions μX intervalReference (Measure.count : Measure Bool)
      (continuousSliceClass l u) model Pt Qt phat pt qhat qt normG normK d e r hd.1 he.1 hRectT
    obtain ⟨ρ,hρ,hSeg⟩ := hDirsT.1.2
    have hBaseT := Case1FeasibilityComponents.regular_base_of_segment μX intervalReference (Measure.count : Measure Bool)
      (continuousSliceClass l u) model Pt Qt phat pt qhat qt d r ρ hρ.le hSeg
    have hBoxT := slice_bounds_ae μX pt l u (hBaseT.1.2.2.2.mono fun x hx => hx.1)
    have hI0 := target_second_integral μX l u hl hτ model hNoShift phat qhat normG normK hG hK r γ hRep P Q p q hBase d e hd he hRect
    have hIt := target_second_integral μX l u hl hτ model hNoShift phat qhat normG normK hG hK r γ hRep Pt Qt pt qt hBaseT d e hDirsT.1 hDirsT.2 hRectT
    have hActual0 := DsTargetHessianComponents.target_second_congr_on_rectangle μX intervalReference (Measure.count : Measure Bool)
      (continuousSliceClass l u) model phat qhat r χ (Definitions.CsTargetFunctional (apeLinearMap τ) γ) hEq P Q p q d e hRect
    have hActualT := DsTargetHessianComponents.target_second_congr_on_rectangle μX intervalReference (Measure.count : Measure Bool)
      (continuousSliceClass l u) model phat qhat r χ (Definitions.CsTargetFunctional (apeLinearMap τ) γ) hEq Pt Qt pt qt d e hRectT
    change |targetSecondRaw μX intervalReference (Measure.count : Measure Bool) Pt Qt χ d e -
      targetSecondRaw μX intervalReference (Measure.count : Measure Bool) P Q χ d e| ≤ (1 + H3) * |t| * Na * Nd * Ne
    rw [hActualT,hActual0,hIt.2,hI0.2,← integral_sub hIt.1 hI0.1]
    have hBound := mixed_integrand_change_bound μX P Q p q hBase.1.2.1 hBase.1.2.2.1
      (hNoShift (P,Q) hBase.1.1) l u hl hBox hτ normG normK hG hK a d e hPath.1.1 hd.1 he.1
      Pt Qt t hBaseT.1.2.1 hBaseT.1.2.2.1 (hNoShift (Pt,Qt) hBaseT.1.1) hBoxT
    have hAbs : |∫ z,mixedIntegrand τ pt qt d e z-mixedIntegrand τ p q d e z ∂μX.prod intervalReference| ≤
        H3 * |t| * Na * Nd * Ne := by
      have hn := norm_integral_le_of_norm_le_const (μ := μX.prod intervalReference)
        (f := fun z => mixedIntegrand τ pt qt d e z-mixedIntegrand τ p q d e z)
        (C := H3 * |t| * Na * Nd * Ne)
        (hBound.mono fun z hz => by simpa only [Real.norm_eq_abs] using hz)
      simpa [Real.norm_eq_abs] using hn
    exact hAbs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show H3 ≤ 1 + H3 by linarith) (abs_nonneg t)) hNa) hNd) hNe)

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hp), and [a positive ordered density box holding almost everywhere for the anchor presentation (`Assumptions.ApeAnchorBounded μX phat l u`)](hyp:hb), and [a C1 bijection of the closed unit interval with positive lower and finite upper absolute derivative bounds (`Assumptions.ApePolicyRegularity τ lower upper`)](hyp:hτ), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK). Then [One positive constant pair proves both actual APE Hessian clauses before every model radius,regularity radius,and window](goal).

The conclusion in notation is `∃ Lchi2 Lchi3, 0 < Lchi2 ∧ 0 < Lchi3 ∧ ∀ (rModel rReg ct : ℝ), have pSelected := ApeBoundedApplication.BoundedPresentation.presentation μX Phat phat l u; have qSelected := applicationDensity (μX.prod intervalReference) fun x => True; have model := noShiftLocalModel (applicationLawClass (continuousReference μX) (fun x => True) phat rModel (l / 2) (2 * u)); have χActual := fun P _Q => Definitions.ApeTarget μX P τ; Assumptions.TargetHessianBounds μX intervalReference Measure.count (continuousSliceClass l u) model (pSelected Phat) (qSelected (trainingMarginal Phat)) normG normK χActual rReg ct Lchi2 Lchi3`. -/
lemma bounded_actual_target_hessian_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u : ℝ)
    (hb : Assumptions.ApeAnchorBounded μX phat l u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK) :
    ∃ Lchi2 Lchi3 : ℝ,0 < Lchi2 ∧ 0 < Lchi3 ∧ ∀ rModel rReg ct : ℝ,
      let pSelected := ApeBoundedApplication.BoundedPresentation.presentation μX Phat phat l u
      let qSelected := applicationDensity (μX.prod intervalReference) (fun _ => True)
      let model := noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat rModel (l / 2) (2 * u))
      let χActual := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.ApeTarget μX P τ
      Assumptions.TargetHessianBounds μX intervalReference (Measure.count : Measure Bool)
        (continuousSliceClass l u) model (pSelected Phat) (qSelected (trainingMarginal Phat))
        normG normK χActual rReg ct Lchi2 Lchi3 := by
  let B := 1 + 4 * |u|
  let H2 := 8 * (4 * B / l^2 + 4 * B^2 / l^3)
  let H3 := 16 * (2 * (2 / l^2 + 2 * B^2 / l^4) + 4 * B / l^3 + B * (2 / l^3 + 6 * B^3 / l^6 + 4 * B / l^4))
  have hl : 0 < l := hb.1
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hH2 : 0 ≤ H2 := by dsimp only [H2]; positivity
  have hH3 : 0 ≤ H3 := by dsimp only [H3]; positivity
  refine ⟨1 + H2,1 + H3,by positivity,by positivity,?_⟩
  intro rModel rReg ct
  dsimp only
  let pSelected := ApeBoundedApplication.BoundedPresentation.presentation μX Phat phat l u
  let qSelected := applicationDensity (μX.prod intervalReference) (fun _ => True)
  let model := noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat rModel (l / 2) (2 * u))
  let γ := fun P => Definitions.selectedGamma continuousGammaSlice (pSelected P)
  let χActual := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.ApeTarget μX P τ
  have hNoShift : ∀ PQ ∈ model,PQ.2 = trainingMarginal PQ.1 := by intro PQ hPQ; exact hPQ.2
  obtain ⟨_,_,_,_,_,_,hRep,hEq,_⟩ :=
    ApeBoundedApplication.BoundedPresentation.bounded_model_representations μX Phat phat hp l u rModel hb hτ
  exact target_hessian_bounds μX l u hb.1 hτ model hNoShift γ hRep χActual hEq
    (pSelected Phat) (qSelected (trainingMarginal Phat)) normG normK hG hK rReg ct

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hp), and [a positive ordered density box holding almost everywhere for the anchor presentation (`Assumptions.ApeAnchorBounded μX phat l u`)](hyp:hb), and [a C1 bijection of the closed unit interval with positive lower and finite upper absolute derivative bounds (`Assumptions.ApePolicyRegularity τ lower upper`)](hyp:hτ), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK). Then [There is one positive tuple L1,L2,Lchi2,Lchi3 with min(L1,L2) at least floor such that, for every model radius and every positive regularity radius and path window, the bounded APE presentation satisfies the positive regularity neighborhood, nuisance raw C2 regularity, first and mixed nuisance derivative bounds, quadratic remainders, first-derivative change bounds, differentiation of the slice integrals, target first and mixed differentiability, and target Hessian magnitude and variation bounds](goal).

One shared positive constant tuple proves all seven original analytic predicates before every independent model radius and window. -/
lemma bounded_model_analytic_regularity {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u : ℝ)
    (hb : Assumptions.ApeAnchorBounded μX phat l u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (floor : ℝ) :
    ∃ L1 L2 Lchi2 Lchi3 : ℝ,0 < L1 ∧ 0 < L2 ∧ 0 < Lchi2 ∧ 0 < Lchi3 ∧ floor ≤ min L1 L2 ∧
      ∀ rModel rReg ct : ℝ,0 < rReg → 0 < ct →
      let p := ApeBoundedApplication.BoundedPresentation.presentation μX Phat phat l u
      let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
      let model := noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat rModel (l / 2) (2 * u))
      let χActual := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.ApeTarget μX P τ
      Assumptions.RegularityNeighborhood rReg ct L1 L2 Lchi2 Lchi3 ∧
      Assumptions.NuisanceTwiceDifferentiable μX intervalReference (Measure.count : Measure Bool)
        (continuousSliceClass l u) model (p Phat) (q (trainingMarginal Phat)) normG normK rReg continuousGammaSlice (apeAlphaSlice τ) ∧
      Assumptions.NuisanceDerivativesBounded μX intervalReference (Measure.count : Measure Bool)
        (continuousSliceClass l u) model Phat (p Phat) (q (trainingMarginal Phat)) normG normK rReg
        continuousGammaSlice (apeAlphaSlice τ) L1 L2 ∧
      Assumptions.NuisanceTaylorRemainders μX intervalReference (Measure.count : Measure Bool)
        (continuousSliceClass l u) model Phat (p Phat) (q (trainingMarginal Phat)) normG normK rReg ct
        continuousGammaSlice (apeAlphaSlice τ) L2 ∧
      Assumptions.FirstDerivativeChanges μX intervalReference (Measure.count : Measure Bool)
        (continuousSliceClass l u) model Phat (p Phat) (q (trainingMarginal Phat)) normG normK rReg ct
        continuousGammaSlice (apeAlphaSlice τ) L1 ∧
      Assumptions.SliceDifferentiationUnderIntegral μX intervalReference (Measure.count : Measure Bool)
        (continuousSliceClass l u) model (p Phat) (q (trainingMarginal Phat)) normG normK rReg (slicePhi τ) ∧
      Assumptions.TargetTwiceDifferentiable μX intervalReference (Measure.count : Measure Bool)
        (continuousSliceClass l u) model (p Phat) (q (trainingMarginal Phat)) normG normK χActual rReg ∧
      Assumptions.TargetHessianBounds μX intervalReference (Measure.count : Measure Bool)
        (continuousSliceClass l u) model (p Phat) (q (trainingMarginal Phat)) normG normK χActual rReg ct Lchi2 Lchi3 := by
  obtain ⟨hL1,hL2,hFloor,hNuis⟩ :=
    ApeBoundedApplication.UniformNuisance.bounded_model_uniform_nuisance_regularity μX Phat phat hp l u hb hτ normG normK hG hK floor
  obtain ⟨Lchi2,Lchi3,hChi2,hChi3,hHess⟩ :=
    bounded_actual_target_hessian_bounds μX Phat phat hp l u hb hτ normG normK hG hK
  refine ⟨_,_,Lchi2,Lchi3,hL1,hL2,hChi2,hChi3,hFloor,?_⟩
  intro rModel rReg ct hR hCt
  have hNuisance := hNuis rModel rReg ct
  have hTarget := bounded_model_slice_and_actual_target_C2 μX Phat phat hp l u rModel rReg hb hτ normG normK hG hK
  exact ⟨⟨hR,hCt,hL1,hL2,hChi2,hChi3⟩,hNuisance.1,hNuisance.2.1,hNuisance.2.2.1,
    hNuisance.2.2.2,hTarget.1,hTarget.2.2,hHess rModel rReg ct⟩

end Papers.GeneralFunctional.ApeBoundedApplication.TargetHessian

namespace Papers.GeneralFunctional.ApeBoundedApplication.BumpWindow
open Set
/-- Assume [`a` is strictly less than `b`](hyp:hab). Then [An explicit Mathlib C-infinity bump is compactly supported strictly inside any nonempty dose interval](goal). -/
lemma interior_bump (a b : ℝ) (hab : a < b) :
    ∃ f : ℝ → ℝ,ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ Set.Ioo a b ∧ (∀ d,0 ≤ f d) ∧ f ((a+b)/2)=1 := by
  let c := (a+b)/2
  let F : ContDiffBump c := ⟨(b-a)/8,(b-a)/4,by linarith,by linarith⟩
  refine ⟨F,F.contDiff,F.hasCompactSupport,?_,fun d => F.nonneg,?_⟩
  · rw [F.tsupport_eq]
    intro d hd
    have hDist : |d-c| ≤ (b-a)/4 := by simpa only [Metric.mem_closedBall,Real.dist_eq,F] using hd
    have hh := abs_le.mp hDist
    dsimp only [c] at hh
    constructor <;> linarith [hh.1,hh.2]
  · exact F.one_of_mem_closedBall (by change dist c c ≤ F.rIn;simp only [dist_self];exact F.rIn_pos.le)


/-- With [strict positivity of `a`](hyp:ha); [the strict bound `a < b`](hyp:hab); [the strict bound `b < 1`](hyp:hb); [continuous differentiability to order `(↑⊤)` of `f`](hyp:hC); [compact support of `f`](hyp:hK); [inclusion of `tsupport f` in `Ioo a b`](hyp:hs); [the equality `f ((a + b) / 2) = 1`](hyp:hCenter), [The conclusion gives continuous differentiability to order `(↑⊤)` of `(deriv f)` and compact support of `(deriv f)` and inclusion of `Function.support (deriv f)` in `Ioo a b` and the equality `∫ (d : ℝ) in 0..1, deriv f d = 0` and existence of `c ∈ Ioo a b` such that strict positivity of `deriv f c`](goal). -/
lemma bump_derivative_data (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (f : ℝ → ℝ) (hC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hK : HasCompactSupport f) (hs : tsupport f ⊆ Set.Ioo a b) (hCenter : f ((a+b)/2)=1) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv f) ∧ HasCompactSupport (deriv f) ∧
    Function.support (deriv f) ⊆ Set.Ioo a b ∧ (∫ d in (0 : ℝ)..1,deriv f d)=0 ∧
    ∃ c ∈ Set.Ioo a b,0 < deriv f c := by
  have hDiff := (contDiff_infty_iff_deriv.mp hC).1
  have hDer := (contDiff_infty_iff_deriv.mp hC).2
  have h0 : f 0=0 := by
    by_contra hn
    have hmem := hs (subset_closure (Function.mem_support.mpr hn))
    linarith [hmem.1]
  have h1 : f 1=0 := by
    by_contra hn
    have hmem := hs (subset_closure (Function.mem_support.mpr hn))
    linarith [hmem.2]
  have hSupport : Function.support (deriv f) ⊆ Set.Ioo a b := support_deriv_subset.trans hs
  refine ⟨hDer,hK.deriv,hSupport,?_,?_⟩
  · rw [intervalIntegral.integral_deriv_eq_sub (fun d _ => hDiff d) (hDer.continuous.intervalIntegrable 0 1),h1,h0,sub_self]
  · have hcPos : (0 : ℝ) < (a+b)/2 := by linarith
    obtain ⟨c,hc,hSlope⟩ := exists_deriv_eq_slope f hcPos hC.continuous.continuousOn hDiff.differentiableOn
    have hPos : 0 < deriv f c := by rw [hSlope,hCenter,h0,sub_zero,sub_zero];exact div_pos zero_lt_one hcPos
    exact ⟨c,hSupport (Function.mem_support.mpr hPos.ne'),hPos⟩


end Papers.GeneralFunctional.ApeBoundedApplication.BumpWindow

namespace Papers.GeneralFunctional.ApeBoundedApplication.PolicyWindow
open Set ApeBoundedApplication.BumpWindow

/-- With [continuity of `τ` on `(Icc 0 1)`](hyp:hC); [a point in the closed unit interval moved by the policy for `τ`](hyp:hNot), [Continuous source nonidentity always has an interior witness,even when the supplied witness is an endpoint](goal). -/
lemma interior_nonfixed_point (τ : ℝ → ℝ)
    (hC : ContinuousOn τ (Icc (0 : ℝ) 1)) (hNot : Assumptions.ApePolicyNonidentity τ) :
    ∃ c ∈ Ioo (0 : ℝ) 1,τ c ≠ c := by
  classical
  by_contra hn
  push Not at hn
  have hOpen : EqOn τ id (Ioo (0 : ℝ) 1) := fun d hd => hn d hd
  have hClosed : EqOn τ id (Icc (0 : ℝ) 1) := hOpen.of_subset_closure hC continuousOn_id
    Ioo_subset_Icc_self (by rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)])
  obtain ⟨d,hd,hne⟩ := hNot
  exact hne (hClosed hd)

/-- Assume [continuity on the indicated set (`ContinuousOn τ (Set.Icc 0 1)`)](hyp:hC); [failure of the APE policy to equal the identity everywhere on the dose interval (`Assumptions.ApePolicyNonidentity τ`)](hyp:hNot). Then [The original continuous nonidentity policy displaces one closed interior interval entirely away from itself](goal).

In notation: `∃ a b, 0 < a ∧ a < b ∧ b < 1 ∧ ∀ d ∈ Set.Icc a b, τ d ∉ Set.Icc a b`. -/
lemma displaced_closed_window (τ : ℝ → ℝ)
    (hC : ContinuousOn τ (Icc (0 : ℝ) 1)) (hNot : Assumptions.ApePolicyNonidentity τ) :
    ∃ a b : ℝ,0 < a ∧ a < b ∧ b < 1 ∧ ∀ d ∈ Icc a b,τ d ∉ Icc a b := by
  obtain ⟨c,hc,hne⟩ := interior_nonfixed_point τ hC hNot
  let ε := |τ c-c| / 4
  have hGap : 0 < |τ c-c| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hAt : ContinuousAt τ c := (hC c ⟨hc.1.le,hc.2.le⟩).continuousAt (Icc_mem_nhds hc.1 hc.2)
  have hNear : ∀ᶠ d in 𝓝 c,|τ d-τ c| < ε := by
    simpa only [Metric.mem_ball,Real.dist_eq] using hAt.eventually (Metric.ball_mem_nhds (τ c) hε)
  have hId : ∀ᶠ d in 𝓝 c,|d-c| < ε := by
    have hDist : ∀ᶠ d in 𝓝 c,dist d c < ε := Metric.ball_mem_nhds c hε
    exact hDist.mono fun d hd => by simpa only [Real.dist_eq] using hd
  have hWindow : {d : ℝ | d ∈ Ioo 0 1 ∧ |d-c| < ε ∧ |τ d-τ c| < ε} ∈ 𝓝 c :=
    Filter.inter_mem (Ioo_mem_nhds hc.1 hc.2) (Filter.inter_mem hId hNear)
  obtain ⟨a0,b0,hc0,hSub0⟩ := mem_nhds_iff_exists_Ioo_subset.mp hWindow
  let a := (a0+c)/2
  let b := (c+b0)/2
  have hab : a < b := by dsimp only [a,b]; linarith [hc0.1,hc0.2]
  have hSub : Icc a b ⊆ {d : ℝ | d ∈ Ioo 0 1 ∧ |d-c| < ε ∧ |τ d-τ c| < ε} := by
    intro d hd
    apply hSub0
    dsimp only [a,b] at hd
    constructor <;> linarith [hd.1,hd.2,hc0.1,hc0.2]
  refine ⟨a,b,(hSub (left_mem_Icc.mpr hab.le)).1.1,hab,(hSub (right_mem_Icc.mpr hab.le)).1.2,?_⟩
  intro d hd hImage
  have hD := hSub hd
  have hT := hSub hImage
  have hTri := abs_sub_le (τ c) (τ d) c
  rw [abs_sub_comm (τ c) (τ d)] at hTri
  dsimp only [ε] at hD hT
  linarith [hD.2.2,hT.2.1]

/-- Assume [`τ` is continuous on `(Icc (0 : ℝ) 1)`](hyp:hC); [`τ` differs from the identity at some point of the closed unit interval](hyp:hNot). Then [The derivative of a compact smooth bump gives the source's centered nonzero dose profile inside a displaced interval](goal). -/
lemma centered_dose_witness (τ : ℝ → ℝ)
    (hC : ContinuousOn τ (Icc (0 : ℝ) 1)) (hNot : Assumptions.ApePolicyNonidentity τ) :
    ∃ a b : ℝ,∃ φ : ℝ → ℝ,0 < a ∧ a < b ∧ b < 1 ∧
      (∀ d ∈ Icc a b,τ d ∉ Icc a b) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧
      Function.support φ ⊆ Ioo a b ∧ (∫ d,φ d ∂intervalReference) = 0 ∧
      (∃ c ∈ Ioo a b,0 < φ c) ∧ ∃ B : ℝ,0 < B ∧ ∀ d,|φ d| ≤ B := by
  obtain ⟨a,b,ha,hab,hb,hAvoid⟩ := displaced_closed_window τ hC hNot
  obtain ⟨f,hCf,hKf,hsf,_hNN,hCenter⟩ := interior_bump a b hab
  obtain ⟨hCφ,hKφ,hsφ,hMean,hSome⟩ := bump_derivative_data a b ha hab hb f hCf hKf hsf hCenter
  obtain ⟨C,hBound⟩ := hKφ.exists_bound_of_continuous hCφ.continuous
  refine ⟨a,b,deriv f,ha,hab,hb,hAvoid,hCφ,hKφ,hsφ,?_,hSome,1 + |C|,by positivity,?_⟩
  · rw [← WadCoefficientComponents.interval_integral_reference]
    exact hMean
  · intro d
    have h := hBound d
    rw [Real.norm_eq_abs] at h
    linarith [le_abs_self C]

/-- Assume [the set inclusion `Function.support φ ⊆ Set.Ioo a b`](hyp:hs); [exclusion from the indicated set (`∀ d ∈ Set.Icc a b, τ d ∉ Set.Icc a b`)](hyp:hAvoid). Then [A profile supported in the displaced interval vanishes at every policy image of that interval](goal).

In notation: `φ (τ d) = 0`. -/
lemma profile_image_zero (τ φ : ℝ → ℝ) (a b : ℝ)
    (hs : Function.support φ ⊆ Ioo a b) (hAvoid : ∀ d ∈ Icc a b,τ d ∉ Icc a b) :
    ∀ d ∈ Icc a b,φ (τ d) = 0 := by
  intro d hd
  by_contra hn
  exact hAvoid d hd (Ioo_subset_Icc_self (hs (Function.mem_support.mpr hn)))

/-- Assume [continuity expressed by `Continuous φ`](hyp:hC), and [positivity `0 < a`](hyp:ha), and [the quantitative bound `b < 1`](hyp:hb), and [the quantitative bound `∃ c ∈ Ioo a b,0 < φ c`](hyp:hPos). Then [Every continuous profile with a positive interior value has strictly positive dose-square integral](goal).

The conclusion in notation is `0 < ∫ (d : ℝ), φ d ^ 2 ∂intervalReference`. -/
lemma profile_square_integral_pos (φ : ℝ → ℝ) (hC : Continuous φ) (a b : ℝ)
    (ha : 0 < a) (hb : b < 1) (hPos : ∃ c ∈ Ioo a b,0 < φ c) :
    0 < ∫ d,(φ d)^2 ∂intervalReference := by
  obtain ⟨c,hc,hφc⟩ := hPos
  have hSquareCont : Continuous (fun d : ℝ => (φ d)^2) := hC.pow 2
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (0 : ℝ) < 1) (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Icc 0 1))
    hSquareCont.continuousOn (fun d hd => sq_nonneg (φ d))
    ⟨c,⟨by linarith [hc.1],by linarith [hc.2]⟩,sq_pos_of_pos hφc⟩
  rw [← WadCoefficientComponents.interval_integral_reference]
  simpa only [intervalIntegral.integral_zero] using h

/-- Assume [`Function.support φ` is contained in `Ioo a b`](hyp:hs); [`∀ d ∈ Icc a b,τ d` lies outside `Icc a b`](hyp:hAvoid); [for every `x d`, `m x d` differs from `0`](hyp:hm). Then [For every positive raw marginal,the paper's mixed square dominates the profile square without density continuity assumptions](goal). -/
lemma mixed_square_domination {X : Type*} (τ φ : ℝ → ℝ) (a b : ℝ)
    (hs : Function.support φ ⊆ Ioo a b) (hAvoid : ∀ d ∈ Icc a b,τ d ∉ Icc a b)
    (m : X → ℝ → ℝ) (hm : ∀ x d,m x d ≠ 0) (x : X) (d : ℝ) :
    (φ d)^2 ≤ ((φ d * m x (τ d) - φ (τ d) * m x d) / m x (τ d))^2 := by
  by_cases hd : φ d = 0
  · rw [hd,zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    exact sq_nonneg _
  · have hdin := Ioo_subset_Icc_self (hs (Function.mem_support.mpr hd))
    have hZero := profile_image_zero τ φ a b hs hAvoid d hdin
    rw [hZero,zero_mul,sub_zero,mul_div_cancel_right₀ _ (hm x (τ d))]

/-- Assume [a C1 bijection of the closed unit interval with positive lower and finite upper absolute derivative bounds (`Assumptions.ApePolicyRegularity τ lower upper`)](hyp:hPolicy), and [the policy differing from the identity at some point of the closed unit interval (`Assumptions.ApePolicyNonidentity τ`)](hyp:hNot). Then [Original policy regularity and nonidentity supply one bounded centered smooth profile with positive square and separated images](goal).

The conclusion in notation is `∃ a b φ B, 0 < a ∧ a < b ∧ b < 1 ∧ (∀ d ∈ Set.Icc a b, τ d ∉ Set.Icc a b) ∧ ContDiff ℝ (↑⊤) φ ∧ HasCompactSupport φ ∧ Function.support φ ⊆ Set.Ioo a b ∧ ∫ (d : ℝ), φ d ∂intervalReference = 0 ∧ 0 < B ∧ (∀ (d : ℝ), |φ d| ≤ B) ∧ (∃ c ∈ Set.Ioo a b, 0 < φ c) ∧ (∀ d ∈ Set.Icc a b, φ (τ d) = 0) ∧ 0 < ∫ (d : ℝ), φ d ^ 2 ∂intervalReference`. -/
lemma dose_witness (τ : ℝ → ℝ) (lower upper : ℝ)
    (hPolicy : Assumptions.ApePolicyRegularity τ lower upper) (hNot : Assumptions.ApePolicyNonidentity τ) :
    ∃ a b : ℝ,∃ φ : ℝ → ℝ,∃ B : ℝ,
      0 < a ∧ a < b ∧ b < 1 ∧ (∀ d ∈ Icc a b,τ d ∉ Icc a b) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧
      Function.support φ ⊆ Ioo a b ∧ (∫ d,φ d ∂intervalReference) = 0 ∧
      0 < B ∧ (∀ d,|φ d| ≤ B) ∧ (∃ c ∈ Ioo a b,0 < φ c) ∧
      (∀ d ∈ Icc a b,φ (τ d) = 0) ∧ 0 < ∫ d,(φ d)^2 ∂intervalReference := by
  obtain ⟨a,b,φ,ha,hab,hb,hAvoid,hC,hK,hs,hMean,hSome,B,hB,hBound⟩ :=
    centered_dose_witness τ hPolicy.1.continuousOn hNot
  exact ⟨a,b,φ,B,ha,hab,hb,hAvoid,hC,hK,hs,hMean,hB,hBound,hSome,
    profile_image_zero τ φ a b hs hAvoid,profile_square_integral_pos φ hC.continuous a b ha hb hSome⟩

end Papers.GeneralFunctional.ApeBoundedApplication.PolicyWindow

namespace Papers.GeneralFunctional.ApeBoundedApplication.RawGeometry
open DsRawDirectionComponents ApeBoundedApplication.Policy

/-- For [the function `p` with type `(X × ℝ) × Bool → ℝ`](hyp:p), and [the function `f` with type `X × ℝ → ℝ`](hyp:f), and [the object of type `X × ℝ` `z`](hyp:z), [Divide the prescribed marginal profile by the sum of the two outcome-cell densities](goal).

A prescribed marginal profile becomes a proportional or mean direction through this normalized amplitude. -/
@[expose] noncomputable def amplitude {X : Type*} (p : (X × ℝ) × Bool → ℝ)
    (f : X × ℝ → ℝ) (z : X × ℝ) : ℝ := f z / (p (z,false)+p (z,true))

/-- For [the scalar inputs `τ, φ`](hyp:τ,φ), and [the function `p` with type `(X × ℝ) × Bool → ℝ`](hyp:p), and [the object of type `X × ℝ` `z`](hyp:z), [Define the policy detector as the inverse-policy evaluation of the profile times the current mass, minus the current profile times the mass evaluated at the policy inverse](goal).

This is the frozen paper's mean-density detector using the actual selected policy inverse. -/
@[expose] noncomputable def detector {X : Type*} (τ φ : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (z : X × ℝ) : ℝ :=
  φ (policyInverse τ z.2) * continuousMass p z.1 z.2 -
    φ z.2 * continuousMass p z.1 (policyInverse τ z.2)

/-- Assume [the quantified bounds `∀ (o : (X × ℝ) × Bool), l ≤ p o ∧ p o ≤ u`](hyp:hb). Then [The sum of the two binary density cells lies between twice their common lower bound and twice their common upper bound](goal).

In notation: `2 * l ≤ p (z, false) + p (z, true) ∧ p (z, false) + p (z, true) ≤ 2 * u`. -/
lemma marginal_bounds {X : Type*} (p : (X × ℝ) × Bool → ℝ) (l u : ℝ)
    (hb : ∀ o,l ≤ p o ∧ p o ≤ u) (z : X × ℝ) :
    2*l ≤ p (z,false)+p (z,true) ∧ p (z,false)+p (z,true) ≤ 2*u := by
  constructor <;> linarith [(hb (z,false)).1,(hb (z,true)).1,(hb (z,false)).2,(hb (z,true)).2]

/-- Assume [`p` is measurable](hyp:hp); [`f` is measurable](hyp:hf). Then [The normalized profile is measurable whenever the two raw cells and the prescribed profile are measurable](goal). -/
lemma amplitude_measurable {X : Type*} [MeasurableSpace X]
    (p : (X × ℝ) × Bool → ℝ) (f : X × ℝ → ℝ)
    (hp : Measurable p) (hf : Measurable f) : Measurable (amplitude p f) :=
  hf.div ((hp.comp (measurable_id.prodMk measurable_const)).add
    (hp.comp (measurable_id.prodMk measurable_const)))

/-- With [strict positivity of `l`](hyp:hl); [nonnegativity of `B`](hyp:hB); [for every `(o : (X × ℝ) × Bool)`, the bound `l ≤ p o` and the bound `p o ≤ u`](hyp:hp); [for every `(z : X × ℝ)`, the bound `|f z| ≤ B`](hyp:hf), [A positive global cell floor controls the normalized profile at every real dose](goal). -/
lemma amplitude_bound {X : Type*} (p : (X × ℝ) × Bool → ℝ) (f : X × ℝ → ℝ)
    (l u B : ℝ) (hl : 0 < l) (hB : 0 ≤ B)
    (hp : ∀ o,l ≤ p o ∧ p o ≤ u) (hf : ∀ z,|f z| ≤ B) :
    ∀ z,|amplitude p f z| ≤ B/(2*l) := by
  intro z
  have hm := (marginal_bounds p l u hp z).1
  have hPos : 0 < p (z,false)+p (z,true) := lt_of_lt_of_le (by positivity : 0 < 2*l) hm
  rw [amplitude,abs_div,abs_of_pos hPos]
  apply (div_le_iff₀ hPos).mpr
  calc
    |f z| ≤ B := hf z
    _ = (B/(2*l))*(2*l) := by field_simp
    _ ≤ (B/(2*l))*(p (z,false)+p (z,true)) := mul_le_mul_of_nonneg_left hm (by positivity)

/-- Assume [the APE policy interval bijection, smoothness, and Jacobian bounds (`Assumptions.ApePolicyRegularity τ lower upper`)](hyp:hτ); [measurability (`Measurable φ`)](hyp:hφ); [measurability (`Measurable p`)](hyp:hp). Then [The detector is globally measurable using the checked inverse extension and no off-interval policy measurability](goal).

In notation: `Measurable (ApeBoundedApplication.RawGeometry.detector τ φ p)`. -/
lemma detector_measurable {X : Type*} [MeasurableSpace X]
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (φ : ℝ → ℝ) (hφ : Measurable φ) (p : (X × ℝ) × Bool → ℝ) (hp : Measurable p) :
    Measurable (detector τ φ p) := by
  have hi : Measurable (fun z : X × ℝ => policyInverse τ z.2) :=
    (inverse_measurable hτ).comp measurable_snd
  have hm : Measurable (fun z : X × ℝ => continuousMass p z.1 z.2) :=
    (hp.comp (measurable_id.prodMk measurable_const)).add
      (hp.comp (measurable_id.prodMk measurable_const))
  exact ((hφ.comp hi).mul hm).sub ((hφ.comp measurable_snd).mul (hm.comp (measurable_fst.prodMk hi)))

/-- Assume [`U` is nonnegative](hyp:_hU); [`B` is nonnegative](hyp:hB); [for every `o`, `|p o|` is at most `U`](hyp:hp); [for every `d`, `|φ d|` is at most `B`](hyp:hφ). Then [The paper detector has a global bound from cell and profile bounds alone](goal). -/
lemma detector_bound {X : Type*} (τ φ : ℝ → ℝ) (p : (X × ℝ) × Bool → ℝ)
    (U B : ℝ) (_hU : 0 ≤ U) (hB : 0 ≤ B)
    (hp : ∀ o,|p o| ≤ U) (hφ : ∀ d,|φ d| ≤ B) :
    ∀ z,|detector τ φ p z| ≤ 4*B*U := by
  intro z
  have hm (x : X) (d : ℝ) : |continuousMass p x d| ≤ 2*U :=
    (abs_add_le _ _).trans (by linarith [hp ((x,d),false),hp ((x,d),true)])
  have h1 := mul_le_mul (hφ (policyInverse τ z.2)) (hm z.1 z.2) (abs_nonneg _) hB
  have h2 := mul_le_mul (hφ z.2) (hm z.1 (policyInverse τ z.2)) (abs_nonneg _) hB
  change |φ (policyInverse τ z.2)*continuousMass p z.1 z.2-φ z.2*continuousMass p z.1 (policyInverse τ z.2)| ≤ _
  calc
    _ ≤ |φ (policyInverse τ z.2)*continuousMass p z.1 z.2|+|φ z.2*continuousMass p z.1 (policyInverse τ z.2)| := abs_sub _ _
    _ ≤ 4*B*U := by simp only [abs_mul]; nlinarith

/-- With [a C1 bijection of the unit interval onto itself with positive lower and finite upper absolute derivative bounds for `τ lower upper`](hyp:hτ); [membership of `d` in `Icc 0 1`](hyp:hd), [Evaluating the actual detector at a policy image gives exactly the numerator of the frozen paper's mixed square](goal). -/
lemma detector_at_policy {X : Type*} {τ : ℝ → ℝ} {lower upper : ℝ}
    (hτ : Assumptions.ApePolicyRegularity τ lower upper) (φ : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (x : X) {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    detector τ φ p (x,τ d) = φ d*continuousMass p x (τ d)-φ (τ d)*continuousMass p x d := by
  simp only [detector,inverse_policy hτ hd]

/-- With [for every `(z : X × ℝ)`, nonvanishing of `p (z, false) + p (z, true)`](hyp:hm), [The physical target companion of the normalized proportional direction equals the prescribed profile pointwise](goal). -/
lemma proportional_target {X : Type*} (p : (X × ℝ) × Bool → ℝ) (f : X × ℝ → ℝ)
    (hm : ∀ z,p (z,false)+p (z,true) ≠ 0) :
    (proportionalDirection p (amplitude p f)).2=f := by
  funext z
  exact div_mul_cancel₀ (f z) (hm z)

/-- Assume [the pointwise nonvanishing `∀ z,p (z,false)+p (z,true) ≠ 0`](hyp:hm). Then [Normalized mean directions change the true cell by the prescribed detector and the false cell by its negative](goal).

The conclusion in notation is `(DsRawDirectionComponents.meanDirection p (ApeBoundedApplication.RawGeometry.amplitude p f)).1 (z, true) = f z ∧ (DsRawDirectionComponents.meanDirection p (ApeBoundedApplication.RawGeometry.amplitude p f)).1 (z, false) = -f z ∧ (DsRawDirectionComponents.meanDirection p (ApeBoundedApplication.RawGeometry.amplitude p f)).2 z = 0`. -/
lemma mean_cells {X : Type*} (p : (X × ℝ) × Bool → ℝ) (f : X × ℝ → ℝ)
    (hm : ∀ z,p (z,false)+p (z,true) ≠ 0) (z : X × ℝ) :
    (meanDirection p (amplitude p f)).1 (z,true)=f z ∧
    (meanDirection p (amplitude p f)).1 (z,false)= -f z ∧
    (meanDirection p (amplitude p f)).2 z=0 := by
  constructor
  · change (1 : ℝ)*(f z/(p (z,false)+p (z,true)))*(p (z,false)+p (z,true))=f z
    rw [one_mul,div_mul_cancel₀ _ (hm z)]
  · constructor
    · change (-1 : ℝ)*(f z/(p (z,false)+p (z,true)))*(p (z,false)+p (z,true))= -f z
      rw [neg_one_mul,neg_mul,div_mul_cancel₀ _ (hm z)]
    · rfl

/-- Assume [for every `z`, `1+t*amplitude p f z` differs from `0`](hyp:hs). Then [The actual regression is pointwise invariant along the proportional direction whenever its scale is nonzero](goal). -/
lemma gamma_invariant {X : Type*} (p : (X × ℝ) × Bool → ℝ) (q f : X × ℝ → ℝ) (t : ℝ)
    (hs : ∀ z,1+t*amplitude p f z ≠ 0) :
    rawGamma continuousGammaSlice (Definitions.affineDensity p (proportionalDirection p (amplitude p f)).1 t)
      (Definitions.affineDensity q (proportionalDirection p (amplitude p f)).2 t)=rawGamma continuousGammaSlice p q := by
  funext z
  exact binary_mean_proportional_invariant p (amplitude p f) t z (hs z)

/-- [The actual APE auxiliary is pointwise invariant under every mean direction at every real time and dose](goal). -/
lemma alpha_invariant {X : Type*} (τ : ℝ → ℝ) (p : (X × ℝ) × Bool → ℝ)
    (q f : X × ℝ → ℝ) (t : ℝ) :
    rawAlpha (apeAlphaSlice τ) (Definitions.affineDensity p (meanDirection p (amplitude p f)).1 t)
      (Definitions.affineDensity q (meanDirection p (amplitude p f)).2 t)=rawAlpha (apeAlphaSlice τ) p q := by
  funext z
  have hSum (v : ℝ) : Definitions.affineDensity p (meanDirection p (amplitude p f)).1 t ((z.1,v),false)+
    Definitions.affineDensity p (meanDirection p (amplitude p f)).1 t ((z.1,v),true)=p ((z.1,v),false)+p ((z.1,v),true) :=
    mean_marginal_curve p (amplitude p f) t (z.1,v)
  change _ / (_ * _) - 1 = _
  simp only [hSum]
  rfl

/-- Assume [positivity of `l`](hyp:hl); [the numerical bounds `l ≤ u`](hyp:hlu). Then [Global clipped cell bounds discharge every raw marginal nonzero premise without adding an assumption on original density versions](goal).

In notation: `ApeBoundedApplication.BoundedPresentation.clipDensity l u p (z, false) + ApeBoundedApplication.BoundedPresentation.clipDensity l u p (z, true) ≠ 0`. -/
lemma clipped_marginal_nonzero {X : Type*} (p : (X × ℝ) × Bool → ℝ) (l u : ℝ)
    (hl : 0 < l) (hlu : l ≤ u) :
    ∀ z,ApeBoundedApplication.BoundedPresentation.clipDensity l u p (z,false)+ApeBoundedApplication.BoundedPresentation.clipDensity l u p (z,true) ≠ 0 := by
  intro z
  have h := marginal_bounds (ApeBoundedApplication.BoundedPresentation.clipDensity l u p) l u
    (ApeBoundedApplication.BoundedPresentation.clip_bounds l u p hlu) z
  exact (lt_of_lt_of_le (by positivity : 0 < 2*l) h.1).ne'


/-- With [measurability of `p`](hyp:hpM); [measurability of `f`](hyp:hfM); [strict positivity of `l`](hyp:hl); [nonnegativity of `B`](hyp:hB); [for every `(o : (X × ℝ) × Bool)`, the bound `l ≤ p o` and the bound `p o ≤ u`](hyp:hp); [for every `(z : X × ℝ)`, the bound `|f z| ≤ B`](hyp:hf); [nonnegativity of `u`](hyp:hu), [Both normalized direction profiles have finite actual reference density gauges under global measurable cell and profile bounds](goal). -/
lemma finite_profile_directions {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (p : (X × ℝ) × Bool → ℝ) (f : X × ℝ → ℝ)
    (hpM : Measurable p) (hfM : Measurable f) (l u B : ℝ)
    (hl : 0 < l) (hB : 0 ≤ B) (hp : ∀ o,l ≤ p o ∧ p o ≤ u) (hf : ∀ z,|f z| ≤ B)
    (hu : 0 ≤ u) :
    FiniteRawDirection (continuousReference μX) (μX.prod intervalReference)
      (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX))
      (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference))
      (proportionalDirection p (amplitude p f)) ∧
    FiniteRawDirection (continuousReference μX) (μX.prod intervalReference)
      (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX))
      (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference))
      (meanDirection p (amplitude p f)) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  apply directions_finite_gauge (μX.prod intervalReference) p (amplitude p f) hpM
    (amplitude_measurable p f hpM hfM) u (B/(2*l)) hu (by positivity)
  · exact ae_of_all _ fun o => (abs_le.mpr ⟨by linarith [(hp o).1],(hp o).2⟩)
  · exact ae_of_all _ (amplitude_bound p f l u B hl hB hp hf)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint detector_product_domination in ApeBoundedApplicationComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [a C1 bijection of the closed unit interval with positive lower and finite upper absolute derivative bounds (`Assumptions.ApePolicyRegularity τ lower upper`)](hyp:hτ), and [membership or inclusion `Function.support φ ⊆ Set.Ioo a b`](hyp:hs), and [the quantified membership and closure requirements `∀ d ∈ Set.Icc a b,τ d ∉ Set.Icc a b`](hyp:hAvoid), and [the pointwise nonvanishing `∀ x d,continuousMass p x d ≠ 0`](hyp:hm), and [membership or inclusion `d ∈ Set.Icc (0 : ℝ) 1`](hyp:hd). Then [The actual detector product in the paper's mixed coefficient dominates the profile square at every admitted dose](goal).

The conclusion in notation is `φ d ^ 2 ≤ ApeBoundedApplication.RawGeometry.detector τ φ p (x, τ d) * (φ d * continuousMass p x (τ d) - φ (τ d) * continuousMass p x d) / continuousMass p x (τ d) ^ 2`. -/
lemma detector_product_domination {X : Type*} {τ : ℝ → ℝ} {lower upper : ℝ}
    (hτ : Assumptions.ApePolicyRegularity τ lower upper) (φ : ℝ → ℝ) (a b : ℝ)
    (hs : Function.support φ ⊆ Set.Ioo a b) (hAvoid : ∀ d ∈ Set.Icc a b,τ d ∉ Set.Icc a b)
    (p : (X × ℝ) × Bool → ℝ) (hm : ∀ x d,continuousMass p x d ≠ 0)
    (x : X) {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    (φ d)^2 ≤ detector τ φ p (x,τ d)*
      (φ d*continuousMass p x (τ d)-φ (τ d)*continuousMass p x d)/(continuousMass p x (τ d))^2 := by
  rw [detector_at_policy hτ φ p x hd]
  have h := ApeBoundedApplication.PolicyWindow.mixed_square_domination τ φ a b hs hAvoid (continuousMass p) hm x d
  rw [div_pow] at h
  convert h using 1; ring

end Papers.GeneralFunctional.ApeBoundedApplication.RawGeometry

namespace Papers.GeneralFunctional.ApeBoundedApplication.ProbabilityRectangle
open ApeBoundedApplication.BoundedPresentation

/-- Assume [positivity of `r`](hyp:hr); [positivity of `K`](hyp:hK); [the almost-everywhere bounds `∀ᵐ (z : Z) ∂μ, |k z| ≤ K`](hyp:hk); [the almost-everywhere bounds `∀ᵐ (z : Z) ∂μ, |j z| ≤ K`](hyp:hj); [the numerical bounds `|s| ≤ r / (4 * K)`](hyp:hs); [the numerical bounds `|t| ≤ r / (4 * K)`](hyp:ht). Then [Raw target density distance needs only bounds on the direction companions,with NO positivity or pointwise marginal equality of q](goal).

In notation: `densityDistance μ (Definitions.twoParameterDensity q k j s t) q ≤ ENNReal.ofReal r`. -/
lemma two_parameter_distance {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (q k j : Z → ℝ)
    (r K : ℝ) (hr : 0 < r) (hK : 0 < K)
    (hk : ∀ᵐ z ∂μ,|k z| ≤ K) (hj : ∀ᵐ z ∂μ,|j z| ≤ K)
    (s t : ℝ) (hs : |s| ≤ r/(4*K)) (ht : |t| ≤ r/(4*K)) :
    densityDistance μ (Definitions.twoParameterDensity q k j s t) q ≤ ENNReal.ofReal r := by
  apply AteDirectionFeasibilityComponents.density_distance_le_of_ae_abs_bound
  have hDen : 0 < 4*K := by positivity
  have hsM := (le_div_iff₀ hDen).mp hs
  have htM := (le_div_iff₀ hDen).mp ht
  filter_upwards [hk,hj] with z hzk hzj
  have hS : |s*k z| ≤ |s| * K := by rw [abs_mul];exact mul_le_mul_of_nonneg_left hzk (abs_nonneg _)
  have hT : |t*j z| ≤ |t| * K := by rw [abs_mul];exact mul_le_mul_of_nonneg_left hzj (abs_nonneg _)
  have hEq : Definitions.twoParameterDensity q k j s t z-q z=s*k z+t*j z := by unfold Definitions.twoParameterDensity;ring
  rw [hEq]
  nlinarith [abs_add_le (s*k z) (t*j z)]


/-- With [membership of `(R, S)` in `model`](hyp:hModel); [`p` representing the density of `R` relative to `(continuousReference μX)`](hyp:hp); [`q` representing the density of `S` relative to `(μX.prod intervalReference)`](hyp:hq); [strict positivity of `l`](hyp:hl); [for every `(o : (X × ℝ) × Bool)`, the bound `l / 2 ≤ p o` and the bound `p o ≤ 2 * u`](hyp:hBox), [Every globally bounded represented joint law has the original APE slice admissibility with any represented target density](goal). -/
lemma bounded_raw_admissible {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (R : ProbabilityMeasure ((X × ℝ) × Bool)) (S : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hModel : (R,S) ∈ model) (hp : RepresentsDensity (continuousReference μX) R p)
    (hq : RepresentsDensity (μX.prod intervalReference) S q) (l u : ℝ) (hl : 0 < l)
    (hBox : ∀ o,l/2 ≤ p o ∧ p o ≤ 2*u) :
    Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool)
      (continuousSliceClass l u) model R S p q := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  have hQI := DensityPresentationComponents.represented_density_integrable _ S q hq
  have hFib := ((integrable_prod_iff hq.1.aestronglyMeasurable).mp hQI).1
  refine ⟨hModel,hp,hq,?_⟩
  filter_upwards [hFib] with x hx
  have hs := bounded_slices p hp.1 l u hl hBox x
  exact ⟨hs,hs.1,hx⟩

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) P p`](hyp:hp), and [the density representation `RepresentsDensity (μX.prod intervalReference) (trainingMarginal P) q`](hyp:hq), and [positivity `0 < l`](hyp:hl), and [positivity `0 < r`](hyp:hr), and [positivity `0 < B`](hyp:hB), and [the quantified bounds and implications `∀ o,l ≤ p o ∧ p o ≤ u`](hyp:hBox), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX)) (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)) d`)](hyp:hd), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX)) (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)) e`)](hyp:he), and [the identity `((continuousReference μX).withDensityᵥ d.1).map Prod.fst=(μX.prod intervalReference).withDensityᵥ d.2`](hyp:hD), and [the identity `((continuousReference μX).withDensityᵥ e.1).map Prod.fst=(μX.prod intervalReference).withDensityᵥ e.2`](hyp:hE), and [zero integral of both raw direction densities (`RawCentered μX intervalReference (Measure.count : Measure Bool) d`)](hyp:hd0), and [zero integral of both raw direction densities (`RawCentered μX intervalReference (Measure.count : Measure Bool) e`)](hyp:he0), and [the quantified bounds and implications `∀ o,|d.1 o| ≤ B`](hyp:hdB), and [the quantified bounds and implications `∀ o,|e.1 o| ≤ B`](hyp:heB), and [the quantified bounds and implications `∀ z,|d.2 z| ≤ B`](hyp:hkB), and [the quantified bounds and implications `∀ z,|e.2 z| ≤ B`](hyp:hjB). Then [Centered bounded raw directions with matching physical marginals produce an actual APE rectangle and both density-distance bounds](goal).

The conclusion in notation is `have ct := min (l / 2) r / (4 * B); PresentedRectangle μX intervalReference Measure.count (continuousSliceClass l u) (noShiftLocalModel (applicationLawClass (continuousReference μX) (fun x => True) p r (l / 2) (2 * u))) P (trainingMarginal P) p q d e ct ct ∧ ∀ (s t : ℝ), |s| ≤ ct → |t| ≤ ct → densityDistance (continuousReference μX) (Definitions.twoParameterDensity p d.1 e.1 s t) p ≤ ENNReal.ofReal r ∧ densityDistance (μX.prod intervalReference) (Definitions.twoParameterDensity q d.2 e.2 s t) q ≤ ENNReal.ofReal r`. -/
lemma bounded_presented_rectangle {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p)
    (hq : RepresentsDensity (μX.prod intervalReference) (trainingMarginal P) q)
    (l u r B : ℝ) (hl : 0 < l) (hr : 0 < r) (hB : 0 < B)
    (hBox : ∀ o,l ≤ p o ∧ p o ≤ u)
    (d e : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference)
      (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX))
      (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)) d)
    (he : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference)
      (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX))
      (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)) e)
    (hD : ((continuousReference μX).withDensityᵥ d.1).map Prod.fst=(μX.prod intervalReference).withDensityᵥ d.2)
    (hE : ((continuousReference μX).withDensityᵥ e.1).map Prod.fst=(μX.prod intervalReference).withDensityᵥ e.2)
    (hd0 : RawCentered μX intervalReference (Measure.count : Measure Bool) d)
    (he0 : RawCentered μX intervalReference (Measure.count : Measure Bool) e)
    (hdB : ∀ o,|d.1 o| ≤ B) (heB : ∀ o,|e.1 o| ≤ B)
    (hkB : ∀ z,|d.2 z| ≤ B) (hjB : ∀ z,|e.2 z| ≤ B) :
    let ct := min (l/2) r/(4*B)
    PresentedRectangle μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u)
      (noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) p r (l/2) (2*u)))
      P (trainingMarginal P) p q d e ct ct ∧
    ∀ s t : ℝ,|s| ≤ ct → |t| ≤ ct →
      densityDistance (continuousReference μX) (Definitions.twoParameterDensity p d.1 e.1 s t) p ≤ ENNReal.ofReal r ∧
      densityDistance (μX.prod intervalReference) (Definitions.twoParameterDensity q d.2 e.2 s t) q ≤ ENNReal.ofReal r := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  dsimp only
  have hEP (s t : ℝ) (hs : |s| ≤ min (l/2) r/(4*B)) (ht : |t| ≤ min (l/2) r/(4*B)) :=
    DsFlatFeasibilityComponents.no_shift_rectangle_endpoint (μX.prod intervalReference) P (trainingMarginal P) rfl
      p d.1 e.1 q d.2 e.2 hp hq hd.1 hd.2.1 he.1 he.2.1 hd.2.2.1 hd.2.2.2.1 he.2.2.1 he.2.2.2.1
      hD hE hd0.1 he0.1 l u r B hl hr hB (ae_of_all _ hBox) (ae_of_all _ hdB) (ae_of_all _ heB) s t hs ht
  constructor
  · intro s t hs ht
    obtain ⟨R,S,hM,_hS,hR,hST,hRp,hSq,_hDist⟩ := hEP s t hs ht
    refine ⟨R,S,hR,hST,?_⟩
    apply bounded_raw_admissible μX _ R S _ _ hM hRp hSq l u hl
    intro o
    have h := AteDirectionFeasibilityComponents.two_parameter_density_box l u r B (p o) (d.1 o) (e.1 o) s t
      hl hr hB (hBox o) (hdB o) (heB o) hs ht
    exact ⟨h.1,h.2.1⟩
  · intro s t hs ht
    obtain ⟨_R,_S,_hM,_hS,_hR,_hST,_hRp,_hSq,hDist⟩ := hEP s t hs ht
    refine ⟨hDist,?_⟩
    have hCap : min (l/2) r/(4*B) ≤ r/(4*B) :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
    exact two_parameter_distance (μX.prod intervalReference) q d.2 e.2 r B hr hB
      (ae_of_all _ hkB) (ae_of_all _ hjB) s t (hs.trans hCap) (ht.trans hCap)

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) P phat`](hyp:hp), and [the density representation `RepresentsDensity (μX.prod intervalReference) (trainingMarginal P) q`](hyp:hq), and [a positive ordered density box holding almost everywhere for the anchor presentation (`Assumptions.ApeAnchorBounded μX phat l u`)](hyp:hb), and [positivity `0 < r`](hyp:hr), and [positivity `0 < B`](hyp:hB), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX)) (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)) d`)](hyp:hd), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX)) (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)) e`)](hyp:he), and [the identity `((continuousReference μX).withDensityᵥ d.1).map Prod.fst=(μX.prod intervalReference).withDensityᵥ d.2`](hyp:hD), and [the identity `((continuousReference μX).withDensityᵥ e.1).map Prod.fst=(μX.prod intervalReference).withDensityᵥ e.2`](hyp:hE), and [zero integral of both raw direction densities (`RawCentered μX intervalReference (Measure.count : Measure Bool) d`)](hyp:hd0), and [zero integral of both raw direction densities (`RawCentered μX intervalReference (Measure.count : Measure Bool) e`)](hyp:he0), and [the quantified bounds and implications `∀ o,|d.1 o| ≤ B`](hyp:hdB), and [the quantified bounds and implications `∀ o,|e.1 o| ≤ B`](hyp:heB), and [the quantified bounds and implications `∀ z,|d.2 z| ≤ B`](hyp:hkB), and [the quantified bounds and implications `∀ z,|e.2 z| ≤ B`](hyp:hjB). Then [At the explicit common time cap min(l/2,r)/(4B), the clipped joint anchor and raw target density admit a presented rectangle in the original no-shift local model; every pair of times in that rectangle gives joint and target density distances from their respective bases at most r](goal).

The conclusion in notation is `have p0 := ApeBoundedApplication.BoundedPresentation.clipDensity l u phat; have ct := min (l / 2) r / (4 * B); PresentedRectangle μX intervalReference Measure.count (continuousSliceClass l u) (noShiftLocalModel (applicationLawClass (continuousReference μX) (fun x => True) phat r (l / 2) (2 * u))) P (trainingMarginal P) p0 q d e ct ct ∧ ∀ (s t : ℝ), |s| ≤ ct → |t| ≤ ct → densityDistance (continuousReference μX) (Definitions.twoParameterDensity p0 d.1 e.1 s t) p0 ≤ ENNReal.ofReal r ∧ densityDistance (μX.prod intervalReference) (Definitions.twoParameterDensity q d.2 e.2 s t) q ≤ ENNReal.ofReal r`. -/
lemma clipped_presented_rectangle {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P phat)
    (hq : RepresentsDensity (μX.prod intervalReference) (trainingMarginal P) q)
    (l u r B : ℝ) (hb : Assumptions.ApeAnchorBounded μX phat l u) (hr : 0 < r) (hB : 0 < B)
    (d e : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference)
      (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX))
      (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)) d)
    (he : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference)
      (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX))
      (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)) e)
    (hD : ((continuousReference μX).withDensityᵥ d.1).map Prod.fst=(μX.prod intervalReference).withDensityᵥ d.2)
    (hE : ((continuousReference μX).withDensityᵥ e.1).map Prod.fst=(μX.prod intervalReference).withDensityᵥ e.2)
    (hd0 : RawCentered μX intervalReference (Measure.count : Measure Bool) d)
    (he0 : RawCentered μX intervalReference (Measure.count : Measure Bool) e)
    (hdB : ∀ o,|d.1 o| ≤ B) (heB : ∀ o,|e.1 o| ≤ B)
    (hkB : ∀ z,|d.2 z| ≤ B) (hjB : ∀ z,|e.2 z| ≤ B) :
    let p0 := clipDensity l u phat
    let ct := min (l/2) r/(4*B)
    PresentedRectangle μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u)
      (noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l/2) (2*u)))
      P (trainingMarginal P) p0 q d e ct ct ∧
    ∀ s t : ℝ,|s| ≤ ct → |t| ≤ ct →
      densityDistance (continuousReference μX) (Definitions.twoParameterDensity p0 d.1 e.1 s t) p0 ≤ ENNReal.ofReal r ∧
      densityDistance (μX.prod intervalReference) (Definitions.twoParameterDensity q d.2 e.2 s t) q ≤ ENNReal.ofReal r := by
  dsimp only
  rw [anchor_center_law_class_eq μX phat l u r hb]
  exact bounded_presented_rectangle μX P (clipDensity l u phat) q
    (clip_represents _ P phat hp l u hb.2.2) hq l u r B hb.1 hr hB
    (clip_bounds l u phat hb.2.1) d e hd he hD hE hd0 he0 hdB heB hkB hjB


/-- With [for every `(x : X)`, the bound `|ψ x| ≤ 1`](hyp:hψ); [for every `(o : (X × ℝ) × Bool)`, the bound `|d.1 o| ≤ B`](hyp:hd); [for every `(z : X × ℝ)`, the bound `|d.2 z| ≤ B`](hyp:hk), [Covariate modulation bounded by one preserves the common global bound on both raw direction coordinates](goal). -/
lemma modulation_bounds {X : Type*} (ψ : X → ℝ) (hψ : ∀ x,|ψ x| ≤ 1)
    (d : RawDirection (X × ℝ) Bool) (B : ℝ)
    (hd : ∀ o,|d.1 o| ≤ B) (hk : ∀ z,|d.2 z| ≤ B) :
    (∀ o,|(modulateRaw ψ d).1 o| ≤ B) ∧ (∀ z,|(modulateRaw ψ d).2 z| ≤ B) := by
  have hMul (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ B) : |a*b| ≤ B := by
    rw [abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg b) zero_le_one).trans_eq (one_mul B)
  exact ⟨fun o => hMul _ _ (hψ o.1.1) (hd o),fun z => hMul _ _ (hψ z.1) (hk z)⟩

/-- Assume [`ψ` is measurable](hyp:hψM); [for every `x`, `|ψ x|` is at most `1`](hyp:hψ); [`d.1` is measurable](hyp:hdM); [`d.2` is measurable](hyp:hkM); [for every `o`, `|d.1 o|` is at most `B`](hyp:hd); [for every `z`, `|d.2 z|` is at most `B`](hyp:hk). Then [Every unit-bounded measurable covariate modulation retains finite actual reference density gauges](goal). -/
lemma modulation_finite {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (ψ : X → ℝ) (hψM : Measurable ψ) (hψ : ∀ x,|ψ x| ≤ 1)
    (d : RawDirection (X × ℝ) Bool) (B : ℝ) (hdM : Measurable d.1) (hkM : Measurable d.2)
    (hd : ∀ o,|d.1 o| ≤ B) (hk : ∀ z,|d.2 z| ≤ B) :
    FiniteRawDirection (continuousReference μX) (μX.prod intervalReference)
      (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX))
      (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)) (modulateRaw ψ d) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  let : IsFiniteMeasure (continuousReference μX) := by unfold continuousReference;infer_instance
  have hBounds := modulation_bounds ψ hψ d B hd hk
  exact AteRawDirectionComponents.bounded_direction_finite_gauge _ _ (modulateRaw ψ d)
    ((hψM.comp measurable_fst.fst).mul hdM) ((hψM.comp measurable_fst).mul hkM) B
    (ae_of_all _ hBounds.1) (ae_of_all _ hBounds.2)

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) P phat`)](hyp:hp); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod intervalReference) (trainingMarginal P) q`)](hyp:hq); [the APE anchor density lower and upper bounds (`Assumptions.ApeAnchorBounded μX phat l u`)](hyp:hb); [positivity of `r`](hyp:hr); [positivity of `B`](hyp:hB); [the quantified membership requirements `∀ d ∈ T, FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX)) (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)) d`](hyp:hFinite); [the pointwise identities or nonvanishing requirements `∀ d ∈ T, ((continuousReference μX).withDensityᵥ d.1).map Prod.fst = (μX.prod intervalReference).withDensityᵥ d.2`](hyp:hMarg); [the quantified bounds `∀ d ∈ T, (∀ (o : (X × ℝ) × Bool), |d.1 o| ≤ B) ∧ ∀ (z : X × ℝ), |d.2 z| ≤ B`](hyp:hBound). Then [One common positive window precedes every bounded compatible direction pair and centered unit covariate modulation in the original law model](goal). -/
lemma clipped_modulated_rectangles {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P phat)
    (hq : RepresentsDensity (μX.prod intervalReference) (trainingMarginal P) q)
    (l u r B : ℝ) (hb : Assumptions.ApeAnchorBounded μX phat l u) (hr : 0 < r) (hB : 0 < B)
    (T : Set (RawDirection (X × ℝ) Bool))
    (hFinite : ∀ d ∈ T,FiniteRawDirection (continuousReference μX) (μX.prod intervalReference)
      (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX))
      (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)) d)
    (hMarg : ∀ d ∈ T,((continuousReference μX).withDensityᵥ d.1).map Prod.fst=(μX.prod intervalReference).withDensityᵥ d.2)
    (hBound : ∀ d ∈ T,(∀ o,|d.1 o| ≤ B) ∧ (∀ z,|d.2 z| ≤ B)) :
    ∃ ct : ℝ,0 < ct ∧ ct=min (l/2) r/(4*B) ∧
    ∀ d ∈ T,∀ e ∈ T,∀ ψ : X → ℝ,Measurable ψ → (∀ x,|ψ x| ≤ 1) →
      RawCentered μX intervalReference (Measure.count : Measure Bool) (modulateRaw ψ d) →
      RawCentered μX intervalReference (Measure.count : Measure Bool) (modulateRaw ψ e) →
      PresentedRectangle μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u)
        (noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l/2) (2*u)))
        P (trainingMarginal P) (clipDensity l u phat) q (modulateRaw ψ d) (modulateRaw ψ e) ct ct ∧
      ∀ s t : ℝ,|s| ≤ ct → |t| ≤ ct →
        densityDistance (continuousReference μX)
          (Definitions.twoParameterDensity (clipDensity l u phat) (modulateRaw ψ d).1 (modulateRaw ψ e).1 s t)
          (clipDensity l u phat) ≤ ENNReal.ofReal r ∧
        densityDistance (μX.prod intervalReference)
          (Definitions.twoParameterDensity q (modulateRaw ψ d).2 (modulateRaw ψ e).2 s t) q ≤ ENNReal.ofReal r := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  refine ⟨min (l/2) r/(4*B),div_pos (lt_min (half_pos hb.1) hr) (by positivity),rfl,?_⟩
  intro d hdT e heT ψ hψM hψ hd0 he0
  have hFd := hFinite d hdT
  have hFe := hFinite e heT
  have hBd := hBound d hdT
  have hBe := hBound e heT
  have hModD := modulation_finite μX ψ hψM hψ d B hFd.1 hFd.2.2.1 hBd.1 hBd.2
  have hModE := modulation_finite μX ψ hψM hψ e B hFe.1 hFe.2.2.1 hBe.1 hBe.2
  have hMD := DsFlatFeasibilityComponents.signed_covariate_modulation (μX.prod intervalReference)
    d.1 d.2 (fun z => ψ z.1) hFd.2.1 hFd.2.2.2.1 (hMarg d hdT) hModD.2.1
  have hME := DsFlatFeasibilityComponents.signed_covariate_modulation (μX.prod intervalReference)
    e.1 e.2 (fun z => ψ z.1) hFe.2.1 hFe.2.2.2.1 (hMarg e heT) hModE.2.1
  have hDB := modulation_bounds ψ hψ d B hBd.1 hBd.2
  have hEB := modulation_bounds ψ hψ e B hBe.1 hBe.2
  exact clipped_presented_rectangle μX P phat q hp hq l u r B hb hr hB (modulateRaw ψ d) (modulateRaw ψ e)
    hModD hModE hMD hME hd0 he0 hDB.1 hEB.1 hDB.2 hEB.2

/-- Assume [`phat` represents the density of `P` relative to `(continuousReference μX)`](hyp:hp); [`q` represents the density of `(trainingMarginal P)` relative to `(μX.prod intervalReference)`](hyp:hq); [`phat` lies almost everywhere between `l` and `u` under the continuous reference based on `μX`, with `l` positive and no greater than `u`](hyp:hb); [`r` is positive](hyp:hr); [`B` is positive](hyp:hB); [for every `d ∈ T`, `d` has measurable integrable component densities and finite total signed-direction size for `(continuousReference μX) (μX.prod intervalReference) (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX)) (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference))`](hyp:hFinite); [for every `d ∈ T`, `((continuousReference μX).withDensityᵥ d.1).map Prod.fst` equals `(μX.prod intervalReference).withDensityᵥ d.2`](hyp:hMarg); [for every `d ∈ T`, for every `o`, `|d.1 o|` is at most `B` and for every `z`, `|d.2 z|` is at most `B`](hyp:hBound). Then [The original covariate modulation path predicate follows for every direction in the same bounded compatible family](goal). -/
lemma clipped_family_modulation_paths {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P phat)
    (hq : RepresentsDensity (μX.prod intervalReference) (trainingMarginal P) q)
    (l u r B : ℝ) (hb : Assumptions.ApeAnchorBounded μX phat l u) (hr : 0 < r) (hB : 0 < B)
    (T : Set (RawDirection (X × ℝ) Bool))
    (hFinite : ∀ d ∈ T,FiniteRawDirection (continuousReference μX) (μX.prod intervalReference)
      (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX))
      (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)) d)
    (hMarg : ∀ d ∈ T,((continuousReference μX).withDensityᵥ d.1).map Prod.fst=(μX.prod intervalReference).withDensityᵥ d.2)
    (hBound : ∀ d ∈ T,(∀ o,|d.1 o| ≤ B) ∧ (∀ z,|d.2 z| ≤ B)) :
    ∀ d ∈ T,Assumptions.Z1ModulationPath μX intervalReference (Measure.count : Measure Bool)
      (noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l/2) (2*u)))
      P (trainingMarginal P) d.1 d.2 := by
  obtain ⟨ct,hct,_hctEq,hRects⟩ := clipped_modulated_rectangles μX P phat q hp hq l u r B hb hr hB T hFinite hMarg hBound
  intro d hdT
  refine ⟨ct,hct,?_⟩
  intro ψ hψ hBoundψ
  dsimp only
  intro hG0 hK0 t ht
  have hc : RawCentered μX intervalReference (Measure.count : Measure Bool) (modulateRaw ψ d) := ⟨hG0,hK0⟩
  obtain ⟨R,S,hR,hS,hAd⟩ := (hRects d hdT d hdT ψ hψ hBoundψ hc hc).1 t 0 ht (by simpa using hct.le)
  exact ⟨R,S,by simpa only [zero_smul,add_zero,modulateRaw] using hR,
    by simpa only [zero_smul,add_zero,modulateRaw] using hS,hAd.1⟩

end Papers.GeneralFunctional.ApeBoundedApplication.ProbabilityRectangle

namespace Papers.GeneralFunctional.ApeBoundedApplication.MainPair
open ApeBoundedApplication.RawGeometry ApeBoundedApplication.ProbabilityRectangle ApeBoundedApplication.BoundedPresentation DsRawDirectionComponents

/-- Assume [`p` is measurable](hyp:hpM); [`f` is measurable](hyp:hfM); [`h` is measurable](hyp:hhM); [`l` is positive](hyp:hl); [`u` is nonnegative](hyp:hu); [`F` is nonnegative](hyp:hF); [`H` is nonnegative](hyp:hH); [for every `o`, `l` is at most `p o` and `p o` is at most `u`](hyp:hp); [for every `z`, `|f z|` is at most `F`](hyp:hf); [for every `z`, `|h z|` is at most `H`](hyp:hh). Then [Two bounded measurable profiles give actual finite compatible proportional and mean directions with one common global bound](goal). -/
lemma normalized_pair_data {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (p : (X × ℝ) × Bool → ℝ) (hpM : Measurable p)
    (f h : X × ℝ → ℝ) (hfM : Measurable f) (hhM : Measurable h)
    (l u F H : ℝ) (hl : 0 < l) (hu : 0 ≤ u) (hF : 0 ≤ F) (hH : 0 ≤ H)
    (hp : ∀ o,l ≤ p o ∧ p o ≤ u) (hf : ∀ z,|f z| ≤ F) (hh : ∀ z,|h z| ≤ H) :
    ∃ K : ℝ,0 < K ∧
      ∀ d ∈ ({proportionalDirection p (amplitude p f),meanDirection p (amplitude p h)} : Set (RawDirection (X × ℝ) Bool)),
      FiniteRawDirection (continuousReference μX) (μX.prod intervalReference)
        (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX))
        (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)) d ∧
      ((continuousReference μX).withDensityᵥ d.1).map Prod.fst=(μX.prod intervalReference).withDensityᵥ d.2 ∧
      (∀ o,|d.1 o| ≤ K) ∧ (∀ z,|d.2 z| ≤ K) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  have hFp := finite_profile_directions μX p f hpM hfM l u F hl hF hp hf hu
  have hFh := finite_profile_directions μX p h hpM hhM l u H hl hH hp hh hu
  have hMp := (directions_signed_marginal (μX.prod intervalReference) p (amplitude p f) hFp.1.2.1 hFp.2.2.1).1
  have hMh := (directions_signed_marginal (μX.prod intervalReference) p (amplitude p h) hFh.1.2.1 hFh.2.2.1).2
  have hA := amplitude_bound p f l u F hl hF hp hf
  have hm : ∀ z,p (z,false)+p (z,true) ≠ 0 := fun z =>
    (lt_of_lt_of_le (by positivity : 0 < 2*l) (marginal_bounds p l u hp z).1).ne'
  have hProd : 0 ≤ (F/(2*l))*u := by positivity
  let K := 1+F+H+(F/(2*l))*u
  have hKF : F ≤ K := by dsimp only [K];linarith
  have hKH : H ≤ K := by dsimp only [K];linarith
  have hKP : (F/(2*l))*u ≤ K := by dsimp only [K];linarith
  refine ⟨K,by dsimp only [K];positivity,?_⟩
  intro d hd
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hd
  rcases hd with rfl | rfl
  · refine ⟨hFp.1,hMp,?_,?_⟩
    · intro o
      have hpo : |p o| ≤ u := abs_le.mpr ⟨by linarith [(hp o).1],(hp o).2⟩
      change |amplitude p f o.1*p o| ≤ K
      rw [abs_mul]
      exact (mul_le_mul (hA o.1) hpo (abs_nonneg _) (by positivity)).trans hKP
    · rw [proportional_target p f hm]
      exact fun z => (hf z).trans hKF
  · refine ⟨hFh.2,hMh,?_,?_⟩
    · intro o
      rcases o with ⟨z,y⟩
      have hCells := mean_cells p h hm z
      cases y
      · rw [hCells.2.1,abs_neg]
        exact (hh z).trans hKH
      · rw [hCells.1]
        exact (hh z).trans hKH
    · intro z
      change |(0 : ℝ)| ≤ K
      simpa only [abs_zero] using (show 0 ≤ H from hH).trans hKH

/-- Assume [measurability of `phat`](hyp:hpM), and [a positive ordered density box holding almost everywhere for the anchor presentation (`Assumptions.ApeAnchorBounded μX phat l u`)](hyp:hb), and [a C1 bijection of the closed unit interval with positive lower and finite upper absolute derivative bounds (`Assumptions.ApePolicyRegularity τ lower upper`)](hyp:hτ), and [measurability of `φ`](hyp:hφM), and [nonnegativity `0 ≤ B`](hyp:hB), and [the quantified bounds and implications `∀ v,|φ v| ≤ B`](hyp:hφB). Then [The frozen paper's dose profile and actual policy detector instantiate the bounded compatible family on the clipped anchor](goal).

The conclusion in notation is `have p0 := ApeBoundedApplication.BoundedPresentation.clipDensity l u phat; have d0 := DsRawDirectionComponents.proportionalDirection p0 (ApeBoundedApplication.RawGeometry.amplitude p0 fun z => φ z.2); have d1 := DsRawDirectionComponents.meanDirection p0 (ApeBoundedApplication.RawGeometry.amplitude p0 (ApeBoundedApplication.RawGeometry.detector τ φ p0)); ∃ K, 0 < K ∧ ∀ d ∈ {d0, d1}, FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX)) (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)) d ∧ ((continuousReference μX).withDensityᵥ d.1).map Prod.fst = (μX.prod intervalReference).withDensityᵥ d.2 ∧ (∀ (o : (X × ℝ) × Bool), |d.1 o| ≤ K) ∧ ∀ (z : X × ℝ), |d.2 z| ≤ K`. -/
lemma actual_policy_pair_data {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (phat : (X × ℝ) × Bool → ℝ) (hpM : Measurable phat) (l u : ℝ)
    (hb : Assumptions.ApeAnchorBounded μX phat l u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (φ : ℝ → ℝ) (hφM : Measurable φ) (B : ℝ) (hB : 0 ≤ B) (hφB : ∀ v,|φ v| ≤ B) :
    let p0 := clipDensity l u phat
    let d0 := proportionalDirection p0 (amplitude p0 (fun z => φ z.2))
    let d1 := meanDirection p0 (amplitude p0 (detector τ φ p0))
    ∃ K : ℝ,0 < K ∧ ∀ d ∈ ({d0,d1} : Set (RawDirection (X × ℝ) Bool)),
      FiniteRawDirection (continuousReference μX) (μX.prod intervalReference)
        (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX))
        (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)) d ∧
      ((continuousReference μX).withDensityᵥ d.1).map Prod.fst=(μX.prod intervalReference).withDensityᵥ d.2 ∧
      (∀ o,|d.1 o| ≤ K) ∧ (∀ z,|d.2 z| ≤ K) := by
  dsimp only
  let p0 := clipDensity l u phat
  have hp0M := clip_measurable l u phat hpM
  have hp0B := clip_bounds l u phat hb.2.1
  have hu : 0 ≤ u := hb.1.le.trans hb.2.1
  have hpAbs : ∀ o,|p0 o| ≤ u := by
    intro o
    change |clipDensity l u phat o| ≤ u
    exact abs_le.mpr ⟨by linarith [hb.1,(hp0B o).1],(hp0B o).2⟩
  exact normalized_pair_data μX p0 hp0M (fun z => φ z.2) (detector τ φ p0)
    (hφM.comp measurable_snd) (detector_measurable hτ φ hφM p0 hp0M)
    l u B (4*B*u) hb.1 hu hB (by positivity) hp0B (fun z => hφB z.2)
    (detector_bound τ φ p0 u B hu hB hpAbs hφB)

/-- With [`phat` representing the density of `P` relative to `(continuousReference μX)`](hyp:hp); [`q` representing the density of `(trainingMarginal P)` relative to `(μX.prod intervalReference)`](hyp:hq); [a positive ordered pair of bounds containing the anchor density almost everywhere for `μX phat l u`](hyp:hb); [strict positivity of `r`](hyp:hr); [a C1 bijection of the unit interval onto itself with positive lower and finite upper absolute derivative bounds for `τ lower upper`](hyp:hτ); [measurability of `φ`](hyp:hφM); [nonnegativity of `B`](hyp:hB); [for every `(v : ℝ)`, the bound `|φ v| ≤ B`](hyp:hφB), [The actual paper pair satisfies the full original two-step feasibility and both covariate modulation path predicates in the original law model](goal). -/
lemma actual_policy_pair_two_step {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P phat)
    (hq : RepresentsDensity (μX.prod intervalReference) (trainingMarginal P) q)
    (l u r : ℝ) (hb : Assumptions.ApeAnchorBounded μX phat l u) (hr : 0 < r)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (φ : ℝ → ℝ) (hφM : Measurable φ) (B : ℝ) (hB : 0 ≤ B) (hφB : ∀ v,|φ v| ≤ B) :
    let p0 := clipDensity l u phat
    let d0 := proportionalDirection p0 (amplitude p0 (fun z => φ z.2))
    let d1 := meanDirection p0 (amplitude p0 (detector τ φ p0))
    let model := noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l/2) (2*u))
    ∃ ct : ℝ,0 < ct ∧
      Assumptions.TwoStepFeasibility μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u)
        model P (trainingMarginal P) p0 q d0 d1 d1 d0 ct ∧
      Assumptions.Z1ModulationPath μX intervalReference (Measure.count : Measure Bool) model P (trainingMarginal P) d0.1 d0.2 ∧
      Assumptions.Z1ModulationPath μX intervalReference (Measure.count : Measure Bool) model P (trainingMarginal P) d1.1 d1.2 := by
  dsimp only
  let p0 := clipDensity l u phat
  let d0 := proportionalDirection p0 (amplitude p0 (fun z => φ z.2))
  let d1 := meanDirection p0 (amplitude p0 (detector τ φ p0))
  let T : Set (RawDirection (X × ℝ) Bool) := {d0,d1}
  obtain ⟨K,hK,hData⟩ := actual_policy_pair_data μX phat hp.1 l u hb hτ φ hφM B hB hφB
  have hF := fun d hd => (hData d hd).1
  have hM := fun d hd => (hData d hd).2.1
  have hBound := fun d hd => (hData d hd).2.2
  obtain ⟨ct,hct,_hEq,hRects⟩ := clipped_modulated_rectangles μX P phat q hp hq l u r K hb hr hK T hF hM hBound
  have hPaths := clipped_family_modulation_paths μX P phat q hp hq l u r K hb hr hK T hF hM hBound
  have hd0 : d0 ∈ T := by simp only [T,Set.mem_insert_iff,Set.mem_singleton_iff,true_or]
  have hd1 : d1 ∈ T := by simp only [T,Set.mem_insert_iff,Set.mem_singleton_iff,or_true]
  refine ⟨ct,hct,?_,hPaths d0 hd0,hPaths d1 hd1⟩
  intro ψ hψ hBoundψ
  constructor
  · intro h0 h1
    exact (hRects d0 hd0 d1 hd1 ψ hψ hBoundψ h0 h1).1
  · intro h1 h0
    exact (hRects d1 hd1 d0 hd0 ψ hψ hBoundψ h1 h0).1

end Papers.GeneralFunctional.ApeBoundedApplication.MainPair

namespace Papers.GeneralFunctional.ApeBoundedApplication.PairCentering
open ApeBoundedApplication.RawGeometry ApeBoundedApplication.ProbabilityRectangle ApeBoundedApplication.MainPair ApeBoundedApplication.BoundedPresentation DsRawDirectionComponents

/-- Assume [measurability (`Measurable φ`)](hyp:hφM); [the quantified bounds `∀ (v : ℝ), |φ v| ≤ B`](hyp:hφB); [the equality `∫ (v : ℝ), φ v ∂intervalReference = 0`](hyp:hMean); [measurability (`Measurable ψ`)](hyp:hψM); [the quantified bounds `∀ (x : X), |ψ x| ≤ 1`](hyp:hψB). Then [A centered bounded dose profile remains centered after every measurable unit-bounded covariate modulation](goal).

In notation: `∫ (z : X × ℝ), ψ z.1 * φ z.2 ∂μX.prod intervalReference = 0`. -/
lemma profile_modulated_integral_zero {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (φ : ℝ → ℝ) (hφM : Measurable φ)
    (B : ℝ) (hφB : ∀ v,|φ v| ≤ B) (hMean : (∫ v,φ v ∂intervalReference)=0)
    (ψ : X → ℝ) (hψM : Measurable ψ) (hψB : ∀ x,|ψ x| ≤ 1) :
    (∫ z : X × ℝ,ψ z.1*φ z.2 ∂μX.prod intervalReference)=0 := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  have hI : Integrable (fun z : X × ℝ => ψ z.1*φ z.2) (μX.prod intervalReference) := by
    apply Integrable.of_bound ((hψM.comp measurable_fst).mul (hφM.comp measurable_snd)).aestronglyMeasurable B
    exact ae_of_all _ fun z => by
      change |ψ z.1*φ z.2| ≤ B
      rw [abs_mul]
      exact (mul_le_mul (hψB z.1) (hφB z.2) (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
  rw [integral_prod _ hI]
  simp_rw [integral_const_mul,hMean,mul_zero]
  exact integral_zero _ _

/-- With [the equality `((continuousReference μX).withDensityᵥ d.1).map Prod.fst = (μX.prod intervalReference).withDensityᵥ d.2`](hyp:hMarg); [the equality `((μX.prod intervalReference).withDensityᵥ d.2) univ = 0`](hyp:hK0), [Matching signed marginals transfer zero target mass to joint mass without a pointwise density-version identity](goal). -/
lemma centered_of_signed_marginal {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (d : RawDirection (X × ℝ) Bool)
    (hMarg : ((continuousReference μX).withDensityᵥ d.1).map Prod.fst=(μX.prod intervalReference).withDensityᵥ d.2)
    (hK0 : ((μX.prod intervalReference).withDensityᵥ d.2) Set.univ=0) :
    RawCentered μX intervalReference (Measure.count : Measure Bool) d := by
  refine ⟨?_,hK0⟩
  have h := congrArg (fun m : SignedMeasure (X × ℝ) => m Set.univ) hMarg
  rw [VectorMeasure.map_apply _ measurable_fst MeasurableSet.univ] at h
  simpa only [Set.preimage_univ,continuousReference] using h.trans hK0

/-- Assume [measurability (`Measurable phat`)](hyp:hpM); [the APE anchor density lower and upper bounds (`Assumptions.ApeAnchorBounded μX phat l u`)](hyp:hb); [the APE policy interval bijection, smoothness, and Jacobian bounds (`Assumptions.ApePolicyRegularity τ lower upper`)](hyp:hτ); [measurability (`Measurable φ`)](hyp:hφM); [nonnegativity of `B`](hyp:hB); [the quantified bounds `∀ (v : ℝ), |φ v| ≤ B`](hyp:hφB); [the equality `∫ (v : ℝ), φ v ∂intervalReference = 0`](hyp:hMean). Then [Both actual paper directions are centered under every measurable unit-bounded covariate modulation](goal).

In notation: `have p0 := ApeBoundedApplication.BoundedPresentation.clipDensity l u phat; have d0 := DsRawDirectionComponents.proportionalDirection p0 (ApeBoundedApplication.RawGeometry.amplitude p0 fun z => φ z.2); have d1 := DsRawDirectionComponents.meanDirection p0 (ApeBoundedApplication.RawGeometry.amplitude p0 (ApeBoundedApplication.RawGeometry.detector τ φ p0)); ∀ (ψ : X → ℝ), Measurable ψ → (∀ (x : X), |ψ x| ≤ 1) → RawCentered μX intervalReference Measure.count (modulateRaw ψ d0) ∧ RawCentered μX intervalReference Measure.count (modulateRaw ψ d1)`. -/
lemma actual_pair_modulated_centering {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (phat : (X × ℝ) × Bool → ℝ) (hpM : Measurable phat) (l u : ℝ)
    (hb : Assumptions.ApeAnchorBounded μX phat l u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (φ : ℝ → ℝ) (hφM : Measurable φ) (B : ℝ) (hB : 0 ≤ B) (hφB : ∀ v,|φ v| ≤ B)
    (hMean : (∫ v,φ v ∂intervalReference)=0) :
    let p0 := clipDensity l u phat
    let d0 := proportionalDirection p0 (amplitude p0 (fun z => φ z.2))
    let d1 := meanDirection p0 (amplitude p0 (detector τ φ p0))
    ∀ ψ : X → ℝ,Measurable ψ → (∀ x,|ψ x| ≤ 1) →
      RawCentered μX intervalReference (Measure.count : Measure Bool) (modulateRaw ψ d0) ∧
      RawCentered μX intervalReference (Measure.count : Measure Bool) (modulateRaw ψ d1) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  dsimp only
  let p0 := clipDensity l u phat
  let d0 := proportionalDirection p0 (amplitude p0 (fun z => φ z.2))
  let d1 := meanDirection p0 (amplitude p0 (detector τ φ p0))
  obtain ⟨K,_hK,hData⟩ := actual_policy_pair_data μX phat hpM l u hb hτ φ hφM B hB hφB
  have hd0 : d0 ∈ ({d0,d1} : Set (RawDirection (X × ℝ) Bool)) := by simp
  have hd1 : d1 ∈ ({d0,d1} : Set (RawDirection (X × ℝ) Bool)) := by simp
  have hD0 := hData d0 hd0
  have hD1 := hData d1 hd1
  have hTarget : d0.2=(fun z => φ z.2) := proportional_target p0 _ (clipped_marginal_nonzero phat l u hb.1 hb.2.1)
  intro ψ hψM hψB
  have hMod0 := modulation_finite μX ψ hψM hψB d0 K hD0.1.1 hD0.1.2.2.1 hD0.2.2.1 hD0.2.2.2
  have hMod1 := modulation_finite μX ψ hψM hψB d1 K hD1.1.1 hD1.1.2.2.1 hD1.2.2.1 hD1.2.2.2
  have hMarg0 := DsFlatFeasibilityComponents.signed_covariate_modulation (μX.prod intervalReference)
    d0.1 d0.2 (fun z => ψ z.1) hD0.1.2.1 hD0.1.2.2.2.1 hD0.2.1 hMod0.2.1
  have hMarg1 := DsFlatFeasibilityComponents.signed_covariate_modulation (μX.prod intervalReference)
    d1.1 d1.2 (fun z => ψ z.1) hD1.1.2.1 hD1.1.2.2.2.1 hD1.2.1 hMod1.2.1
  constructor
  · apply centered_of_signed_marginal μX (modulateRaw ψ d0) hMarg0
    rw [withDensityᵥ_apply hMod0.2.2.2.1 MeasurableSet.univ,Measure.restrict_univ]
    change (∫ z : X × ℝ,ψ z.1*d0.2 z ∂μX.prod intervalReference)=0
    rw [hTarget]
    exact profile_modulated_integral_zero μX φ hφM B hφB hMean ψ hψM hψB
  · apply centered_of_signed_marginal μX (modulateRaw ψ d1) hMarg1
    change ((μX.prod intervalReference).withDensityᵥ (fun z : X × ℝ => ψ z.1*0)) Set.univ=0
    simp only [mul_zero]
    change ((μX.prod intervalReference).withDensityᵥ (0 : X × ℝ → ℝ)) Set.univ=0
    rw [withDensityᵥ_zero]
    rfl

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) P phat`](hyp:hp), and [the density representation `RepresentsDensity (μX.prod intervalReference) (trainingMarginal P) q`](hyp:hq), and [a positive ordered density box holding almost everywhere for the anchor presentation (`Assumptions.ApeAnchorBounded μX phat l u`)](hyp:hb), and [positivity `0 < r`](hyp:hr), and [a C1 bijection of the closed unit interval with positive lower and finite upper absolute derivative bounds (`Assumptions.ApePolicyRegularity τ lower upper`)](hyp:hτ), and [measurability of `φ`](hyp:hφM), and [nonnegativity `0 ≤ B`](hyp:hB), and [the quantified bounds and implications `∀ v,|φ v| ≤ B`](hyp:hφB), and [the identity `(∫ v,φ v ∂intervalReference)=0`](hyp:hMean). Then [The actual centered paper pair has unconditional rectangles and both density distances under every unit covariate modulation](goal).

The conclusion in notation is `have p0 := ApeBoundedApplication.BoundedPresentation.clipDensity l u phat; have d0 := DsRawDirectionComponents.proportionalDirection p0 (ApeBoundedApplication.RawGeometry.amplitude p0 fun z => φ z.2); have d1 := DsRawDirectionComponents.meanDirection p0 (ApeBoundedApplication.RawGeometry.amplitude p0 (ApeBoundedApplication.RawGeometry.detector τ φ p0)); have T := {d0, d1}; ∃ ct, 0 < ct ∧ ∀ d ∈ T, ∀ e ∈ T, ∀ (ψ : X → ℝ), Measurable ψ → (∀ (x : X), |ψ x| ≤ 1) → PresentedRectangle μX intervalReference Measure.count (continuousSliceClass l u) (noShiftLocalModel (applicationLawClass (continuousReference μX) (fun x => True) phat r (l / 2) (2 * u))) P (trainingMarginal P) p0 q (modulateRaw ψ d) (modulateRaw ψ e) ct ct ∧ ∀ (s t : ℝ), |s| ≤ ct → |t| ≤ ct → densityDistance (continuousReference μX) (Definitions.twoParameterDensity p0 (modulateRaw ψ d).1 (modulateRaw ψ e).1 s t) p0 ≤ ENNReal.ofReal r ∧ densityDistance (μX.prod intervalReference) (Definitions.twoParameterDensity q (modulateRaw ψ d).2 (modulateRaw ψ e).2 s t) q ≤ ENNReal.ofReal r`. -/
lemma actual_pair_unconditional_rectangles {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P phat)
    (hq : RepresentsDensity (μX.prod intervalReference) (trainingMarginal P) q)
    (l u r : ℝ) (hb : Assumptions.ApeAnchorBounded μX phat l u) (hr : 0 < r)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (φ : ℝ → ℝ) (hφM : Measurable φ) (B : ℝ) (hB : 0 ≤ B) (hφB : ∀ v,|φ v| ≤ B)
    (hMean : (∫ v,φ v ∂intervalReference)=0) :
    let p0 := clipDensity l u phat
    let d0 := proportionalDirection p0 (amplitude p0 (fun z => φ z.2))
    let d1 := meanDirection p0 (amplitude p0 (detector τ φ p0))
    let T : Set (RawDirection (X × ℝ) Bool) := {d0,d1}
    ∃ ct : ℝ,0 < ct ∧ ∀ d ∈ T,∀ e ∈ T,∀ ψ : X → ℝ,Measurable ψ → (∀ x,|ψ x| ≤ 1) →
      PresentedRectangle μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u)
        (noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l/2) (2*u)))
        P (trainingMarginal P) p0 q (modulateRaw ψ d) (modulateRaw ψ e) ct ct ∧
      ∀ s t : ℝ,|s| ≤ ct → |t| ≤ ct →
        densityDistance (continuousReference μX)
          (Definitions.twoParameterDensity p0 (modulateRaw ψ d).1 (modulateRaw ψ e).1 s t) p0 ≤ ENNReal.ofReal r ∧
        densityDistance (μX.prod intervalReference)
          (Definitions.twoParameterDensity q (modulateRaw ψ d).2 (modulateRaw ψ e).2 s t) q ≤ ENNReal.ofReal r := by
  dsimp only
  let p0 := clipDensity l u phat
  let d0 := proportionalDirection p0 (amplitude p0 (fun z => φ z.2))
  let d1 := meanDirection p0 (amplitude p0 (detector τ φ p0))
  let T : Set (RawDirection (X × ℝ) Bool) := {d0,d1}
  obtain ⟨K,hK,hData⟩ := actual_policy_pair_data μX phat hp.1 l u hb hτ φ hφM B hB hφB
  obtain ⟨ct,hct,_hEq,hRects⟩ := clipped_modulated_rectangles μX P phat q hp hq l u r K hb hr hK T
    (fun d hd => (hData d hd).1) (fun d hd => (hData d hd).2.1) (fun d hd => (hData d hd).2.2)
  have hCenter := actual_pair_modulated_centering μX phat hp.1 l u hb hτ φ hφM B hB hφB hMean
  refine ⟨ct,hct,?_⟩
  intro d hd e he ψ hψM hψB
  have hC := hCenter ψ hψM hψB
  have hAll : ∀ v ∈ T,RawCentered μX intervalReference (Measure.count : Measure Bool) (modulateRaw ψ v) := by
    intro v hv
    simp only [T,Set.mem_insert_iff,Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact hC.1
    · exact hC.2
  exact hRects d hd e he ψ hψM hψB (hAll d hd) (hAll e he)

/-- Assume [`phat` represents the density of `P` relative to `(continuousReference μX)`](hyp:hp); [`q` represents the density of `(trainingMarginal P)` relative to `(μX.prod intervalReference)`](hyp:hq); [`phat` lies almost everywhere between `l` and `u` under the continuous reference based on `μX`, with `l` positive and no greater than `u`](hyp:hb); [`r` is positive](hyp:hr); [`B` is positive](hyp:hB); [`d` has measurable integrable component densities and finite total signed-direction size for `(continuousReference μX) (μX.prod intervalReference) (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX)) (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference))`](hyp:hd); [`((continuousReference μX).withDensityᵥ d.1).map Prod.fst` equals `(μX.prod intervalReference).withDensityᵥ d.2`](hyp:hMarg); [both signed measures induced by the raw direction have zero total mass (`RawCentered μX intervalReference (Measure.count : Measure Bool) d`)](hyp:hCenter); [for every `o`, `|d.1 o|` is at most `B`](hyp:hdB); [for every `z`, `|d.2 z|` is at most `B`](hyp:hkB). Then [Any centered bounded compatible direction has the complete selected joint perturbation in the original law model on the tested bounded selector](goal). -/
lemma clipped_centered_joint_perturbation {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P phat)
    (hq : RepresentsDensity (μX.prod intervalReference) (trainingMarginal P) q)
    (l u r B : ℝ) (hb : Assumptions.ApeAnchorBounded μX phat l u) (hr : 0 < r) (hB : 0 < B)
    (d : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference)
      (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX))
      (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)) d)
    (hMarg : ((continuousReference μX).withDensityᵥ d.1).map Prod.fst=(μX.prod intervalReference).withDensityᵥ d.2)
    (hCenter : RawCentered μX intervalReference (Measure.count : Measure Bool) d)
    (hdB : ∀ o,|d.1 o| ≤ B) (hkB : ∀ z,|d.2 z| ≤ B) :
    Definitions.JointPerturbation (continuousReference μX) (μX.prod intervalReference)
      (presentation μX P phat l u) (applicationDensity (μX.prod intervalReference) (fun _ => True))
      (noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l/2) (2*u)))
      P (trainingMarginal P) ((continuousReference μX).withDensityᵥ d.1) ((μX.prod intervalReference).withDensityᵥ d.2) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  let : IsFiniteMeasure (continuousReference μX) := by unfold continuousReference;infer_instance
  let model := noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l/2) (2*u))
  let pSel := presentation μX P phat l u
  let qSel := applicationDensity (μX.prod intervalReference) (fun _ => True)
  let p0 := clipDensity l u phat
  have hp0 : RepresentsDensity (continuousReference μX) P p0 := clip_represents _ P phat hp l u hb.2.2
  have hpBase : RepresentsDensity (continuousReference μX) P (pSel P) := by
    rw [show pSel P=p0 from presentation_anchor μX P phat l u]
    exact hp0
  have hqBase : RepresentsDensity (μX.prod intervalReference) (trainingMarginal P) (qSel (trainingMarginal P)) :=
    ApplicationDensityComponents.application_density_represents _ _ _ _ hq
  have hpAll : ∀ R S,(R,S) ∈ model → RepresentsDensity (continuousReference μX) R (pSel R) := by
    intro R S hRS
    exact presentation_represents μX P phat hp l u r hb R hRS.1
  have hqAll : ∀ R S,(R,S) ∈ model → RepresentsDensity (μX.prod intervalReference) S (qSel S) := by
    intro R S hRS
    rw [show S=trainingMarginal R from hRS.2]
    have hM := GeneralUpperBiasComponents.marginal_represents (μX.prod intervalReference) (Measure.count : Measure Bool)
      R (pSel R) (hpAll R S hRS)
    exact ApplicationDensityComponents.application_density_represents _ _ _ _ hM
  have hRectangle := clipped_presented_rectangle μX P phat q hp hq l u r B hb hr hB d d hd hd hMarg hMarg hCenter hCenter hdB hdB hkB hkB
  have hct : 0 < min (l/2) r/(4*B) := div_pos (lt_min (half_pos hb.1) hr) (by positivity)
  have hPath := DsLiftedFeasibilityComponents.joint_path_of_rectangle μX intervalReference (Measure.count : Measure Bool)
    (continuousSliceClass l u) model P (trainingMarginal P) pSel qSel p0 q hp0 hq hpBase hqBase hpAll hqAll
    d (min (l/2) r/(4*B)) r hct hRectangle.1
    (fun t ht => hRectangle.2 t 0 ht (by simpa only [abs_zero] using hct.le))
  exact ⟨AteRawDirectionComponents.finite_gauge_direction_mass_density _ _ d hd hCenter.1 hCenter.2,hPath⟩


/-- Assume [`phat` represents the density of `P` relative to `(continuousReference μX)`](hyp:hp); [`q` represents the density of `(trainingMarginal P)` relative to `(μX.prod intervalReference)`](hyp:hq); [`phat` lies almost everywhere between `l` and `u` under the continuous reference based on `μX`, with `l` positive and no greater than `u`](hyp:hb); [`r` is positive](hyp:hr); [`τ` is a C1 bijection of the closed unit interval with absolute derivative between the positive lower bound `lower` and `upper`](hyp:hτ); [`φ` is measurable](hyp:hφM); [`B` is nonnegative](hyp:hB); [for every `v`, `|φ v|` is at most `B`](hyp:hφB); [`(∫ v,φ v ∂intervalReference)` equals `0`](hyp:hMean). Then [The same actual paper pair satisfies complete finite selected-law feasibility and full two-step feasibility at one positive main window](goal). -/
lemma actual_pair_main_directions_at {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P phat)
    (hq : RepresentsDensity (μX.prod intervalReference) (trainingMarginal P) q)
    (l u r : ℝ) (hb : Assumptions.ApeAnchorBounded μX phat l u) (hr : 0 < r)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (φ : ℝ → ℝ) (hφM : Measurable φ) (B : ℝ) (hB : 0 ≤ B) (hφB : ∀ v,|φ v| ≤ B)
    (hMean : (∫ v,φ v ∂intervalReference)=0) :
    let p0 := clipDensity l u phat
    let d0 := proportionalDirection p0 (amplitude p0 (fun z => φ z.2))
    let d1 := meanDirection p0 (amplitude p0 (detector τ φ p0))
    let model := noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l/2) (2*u))
    let pSel := presentation μX P phat l u
    let qSel := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let nG := ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX)
    let nK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)
    ∃ ct : ℝ,0 < ct ∧
      Assumptions.MainDirectionsAt μX intervalReference (Measure.count : Measure Bool) model P (trainingMarginal P)
        pSel qSel nG nK d0 d1 d1 d0 ct ∧
      Assumptions.TwoStepFeasibility μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u)
        model P (trainingMarginal P) p0 q d0 d1 d1 d0 ct := by
  dsimp only
  let p0 := clipDensity l u phat
  let d0 := proportionalDirection p0 (amplitude p0 (fun z => φ z.2))
  let d1 := meanDirection p0 (amplitude p0 (detector τ φ p0))
  let T : Set (RawDirection (X × ℝ) Bool) := {d0,d1}
  obtain ⟨K,hK,hData⟩ := actual_policy_pair_data μX phat hp.1 l u hb hτ φ hφM B hB hφB
  have hOne (d : RawDirection (X × ℝ) Bool) : modulateRaw (fun _ : X => (1 : ℝ)) d=d := by
    apply Prod.ext <;> funext z <;> simp only [modulateRaw,one_mul]
  have hCenters := actual_pair_modulated_centering μX phat hp.1 l u hb hτ φ hφM B hB hφB hMean
    (fun _ => 1) measurable_const (fun _ => by norm_num)
  rw [hOne,hOne] at hCenters
  have hAllCenter : ∀ d ∈ T,RawCentered μX intervalReference (Measure.count : Measure Bool) d := by
    intro d hd
    simp only [T,Set.mem_insert_iff,Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl
    · exact hCenters.1
    · exact hCenters.2
  have hJoint : ∀ d ∈ T,Definitions.JointPerturbation (continuousReference μX) (μX.prod intervalReference)
      (presentation μX P phat l u) (applicationDensity (μX.prod intervalReference) (fun _ => True))
      (noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l/2) (2*u)))
      P (trainingMarginal P) ((continuousReference μX).withDensityᵥ d.1) ((μX.prod intervalReference).withDensityᵥ d.2) := by
    intro d hd
    have hD := hData d hd
    exact clipped_centered_joint_perturbation μX P phat q hp hq l u r K hb hr hK d hD.1 hD.2.1
      (hAllCenter d hd) hD.2.2.1 hD.2.2.2
  obtain ⟨ct,hct,hTwo,_hMod0,_hMod1⟩ := actual_policy_pair_two_step μX P phat q hp hq l u r hb hr hτ φ hφM B hB hφB
  refine ⟨ct,hct,⟨hct,?_⟩,hTwo⟩
  intro d hd
  have hMem : d ∈ T := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> simp [T,d0,d1,p0]
  exact ⟨(hData d hMem).1,hJoint d hMem⟩

end Papers.GeneralFunctional.ApeBoundedApplication.PairCentering

namespace Papers.GeneralFunctional.ApeBoundedApplication.MixedCurvature
open ApeBoundedApplication.PairCentering ApeBoundedApplication.MainPair ApeBoundedApplication.ProbabilityRectangle ApeBoundedApplication.RawGeometry
open ApeBoundedApplication.BoundedPresentation ApeBoundedApplication.Policy ApeBoundedApplication.PopulationTransport ApeBoundedApplication.TargetCoefficient ApeBoundedApplication.HessianIntegral
open DsRawDirectionComponents WadCoefficientComponents

/-- With [`phat` representing the density of `P` relative to `(continuousReference μX)`](hyp:hp); [`q` representing the density of `(trainingMarginal P)` relative to `(μX.prod intervalReference)`](hyp:hq); [a positive ordered pair of bounds containing the anchor density almost everywhere for `μX phat l u`](hyp:hb); [strict positivity of `r`](hyp:hr); [a C1 bijection of the unit interval onto itself with positive lower and finite upper absolute derivative bounds for `τ lower upper`](hyp:hτ); [measurability of `φ`](hyp:hφM); [nonnegativity of `B`](hyp:hB); [for every `(v : ℝ)`, the bound `|φ v| ≤ B`](hyp:hφB); [the equality `∫ (v : ℝ), φ v ∂intervalReference = 0`](hyp:hMean), [The centered actual pair lies in the full original regular base,local direction,and all ordered regular rectangle domains](goal). -/
lemma actual_pair_regular_domains {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P phat)
    (hq : RepresentsDensity (μX.prod intervalReference) (trainingMarginal P) q)
    (l u r : ℝ) (hb : Assumptions.ApeAnchorBounded μX phat l u) (hr : 0 < r)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (φ : ℝ → ℝ) (hφM : Measurable φ) (B : ℝ) (hB : 0 ≤ B) (hφB : ∀ v,|φ v| ≤ B)
    (hMean : (∫ v,φ v ∂intervalReference)=0) :
    let p0 := clipDensity l u phat
    let d0 := proportionalDirection p0 (amplitude p0 (fun z => φ z.2))
    let d1 := meanDirection p0 (amplitude p0 (detector τ φ p0))
    let T : Set (RawDirection (X × ℝ) Bool) := {d0,d1}
    let model := noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l/2) (2*u))
    let nG := ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX)
    let nK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)
    RegularBase μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u) model p0 q r P (trainingMarginal P) p0 q ∧
    (∀ d ∈ T,LocalDirection μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u) model p0 q nG nK r P (trainingMarginal P) p0 q d) ∧
    ∀ d ∈ T,∀ e ∈ T,RegularRectangle μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u) model p0 q r P (trainingMarginal P) p0 q d e := by
  dsimp only
  let p0 := clipDensity l u phat
  let d0 := proportionalDirection p0 (amplitude p0 (fun z => φ z.2))
  let d1 := meanDirection p0 (amplitude p0 (detector τ φ p0))
  let T : Set (RawDirection (X × ℝ) Bool) := {d0,d1}
  let model := noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l/2) (2*u))
  let nG := ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX)
  let nK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)
  obtain ⟨_K,_hK,hData⟩ := actual_policy_pair_data μX phat hp.1 l u hb hτ φ hφM B hB hφB
  obtain ⟨ct,hct,hRects⟩ := actual_pair_unconditional_rectangles μX P phat q hp hq l u r hb hr hτ φ hφM B hB hφB hMean
  have hOne (d : RawDirection (X × ℝ) Bool) : modulateRaw (fun _ : X => (1 : ℝ)) d=d := by
    apply Prod.ext <;> funext z <;> simp only [modulateRaw,one_mul]
  have hRegular : ∀ d ∈ T,∀ e ∈ T,RegularRectangle μX intervalReference (Measure.count : Measure Bool)
      (continuousSliceClass l u) model p0 q r P (trainingMarginal P) p0 q d e := by
    intro d hd e he
    have hR := hRects d hd e he (fun _ => 1) measurable_const (fun _ => by norm_num)
    rw [hOne,hOne] at hR
    exact ⟨ct,ct,hct,hct,hR.1,hR.2⟩
  have hLocal : ∀ d ∈ T,LocalDirection μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u)
      model p0 q nG nK r P (trainingMarginal P) p0 q d := by
    intro d hd
    exact (Case1GapComponents.regular_rectangle_local_directions μX intervalReference (Measure.count : Measure Bool)
      (continuousSliceClass l u) model P (trainingMarginal P) p0 p0 q q nG nK d d r
      (hData d hd).1 (hData d hd).1 (hRegular d hd d hd)).1
  have hd0 : d0 ∈ T := by simp [T]
  obtain ⟨a,ha,hSegment⟩ := (hLocal d0 hd0).2
  have hBase := Case1FeasibilityComponents.regular_base_of_segment μX intervalReference (Measure.count : Measure Bool)
    (continuousSliceClass l u) model P (trainingMarginal P) p0 p0 q q d0 r a ha.le hSegment
  exact ⟨hBase,hLocal,hRegular⟩

/-- With [nonvanishing of `m`](hyp:hm), [With a mean perturbation in one slot,the full weighted coefficient retains the physical target cross term and simplifies exactly](goal). -/
lemma weighted_mean_coefficient (n m ad bd ae w kd : ℝ) (hm : m ≠ 0) :
    weightedMixed n m ad bd ae 0 w kd 0 = ae*(kd*m-w*bd)/m^2 := by
  unfold weightedMixed
  field_simp [hm]; ring

/-- [The full physical mixed integrand is symmetric in its two raw direction slots at every density version](goal). -/
lemma mixed_integrand_swap {X : Type*} (τ : ℝ → ℝ) (p : (X × ℝ) × Bool → ℝ)
    (q : X × ℝ → ℝ) (d e : RawDirection (X × ℝ) Bool) (z : X × ℝ) :
    mixedIntegrand τ p q d e z=mixedIntegrand τ p q e d z := by
  unfold mixedIntegrand weightedMixed
  ring

/-- Assume [for every `z`, `p (z,false)+p (z,true)` differs from `0`](hyp:hm). Then [The actual normalized paper pair has its prescribed tagged proportional marginal and opposite mean-cell coefficients at every dose](goal). -/
lemma actual_pair_tagged_coefficients {X : Type*} (τ φ : ℝ → ℝ) (p : (X × ℝ) × Bool → ℝ)
    (hm : ∀ z,p (z,false)+p (z,true) ≠ 0) (z : X × ℝ) :
    let d0 := proportionalDirection p (amplitude p (fun z => φ z.2))
    let d1 := meanDirection p (amplitude p (detector τ φ p))
    ∀ tag : Bool,
      taggedDenominator τ tag d0 z=φ (doseMap τ tag z).2 ∧
      taggedNumerator τ tag d1 z=detector τ φ p (doseMap τ tag z) ∧
      taggedDenominator τ tag d1 z=0 := by
  dsimp only
  intro tag
  let v := doseMap τ tag z
  have hTarget := proportional_target p (fun z => φ z.2) hm
  have hCells := mean_cells p (detector τ φ p) hm v
  constructor
  · change amplitude p (fun z => φ z.2) v*p (v,false)+amplitude p (fun z => φ z.2) v*p (v,true)=φ v.2
    rw [← mul_add]
    exact congrFun hTarget v
  · constructor
    · exact hCells.1
    · change (meanDirection p (amplitude p (detector τ φ p))).1 (v,false)+
        (meanDirection p (amplitude p (detector τ φ p))).1 (v,true)=0
      rw [hCells.2.1,hCells.1]
      ring

/-- Assume [the APE policy interval bijection, smoothness, and Jacobian bounds (`Assumptions.ApePolicyRegularity τ lower upper`)](hyp:hτ); [the pointwise identities or nonvanishing requirements `∀ (z : X × ℝ), p (z, false) + p (z, true) ≠ 0`](hyp:hm); [membership `d ∈ Set.Icc 0 1`](hyp:hd); [the equality `q (x, d) = continuousMass p x d`](hyp:hq). Then [At a physical marginal version,the actual paper mixed integrand equals its nonnegative detector square at every admitted dose](goal).

In notation: `have d0 := DsRawDirectionComponents.proportionalDirection p (ApeBoundedApplication.RawGeometry.amplitude p fun z => φ z.2); have d1 := DsRawDirectionComponents.meanDirection p (ApeBoundedApplication.RawGeometry.amplitude p (ApeBoundedApplication.RawGeometry.detector τ φ p)); ApeBoundedApplication.HessianIntegral.mixedIntegrand τ p q d0 d1 (x, d) = (φ d * continuousMass p x (τ d) - φ (τ d) * continuousMass p x d) ^ 2 / continuousMass p x (τ d) ^ 2`. -/
lemma actual_pair_mixed_square {X : Type*} {τ : ℝ → ℝ} {lower upper : ℝ}
    (hτ : Assumptions.ApePolicyRegularity τ lower upper) (φ : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hm : ∀ z,p (z,false)+p (z,true) ≠ 0) (x : X) {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (hq : q (x,d)=continuousMass p x d) :
    let d0 := proportionalDirection p (amplitude p (fun z => φ z.2))
    let d1 := meanDirection p (amplitude p (detector τ φ p))
    mixedIntegrand τ p q d0 d1 (x,d) =
      (φ d*continuousMass p x (τ d)-φ (τ d)*continuousMass p x d)^2/(continuousMass p x (τ d))^2 := by
  dsimp only
  let d0 := proportionalDirection p (amplitude p (fun z => φ z.2))
  let d1 := meanDirection p (amplitude p (detector τ φ p))
  have hCoeffs := actual_pair_tagged_coefficients τ φ p hm (x,d)
  have hT : doseMap τ true (x,d)=(x,τ d) := by simp only [doseMap,if_true,intervalPolicy_eq hd]
  have hF : doseMap τ false (x,d)=(x,d) := by simp only [doseMap,Bool.false_eq_true,if_false]
  have hBase (tag : Bool) : taggedDenominator τ tag (p,q) (x,d)=
      continuousMass p (doseMap τ tag (x,d)).1 (doseMap τ tag (x,d)).2 := rfl
  have hTarget : (proportionalDirection p (amplitude p (fun z => φ z.2))).2 (x,d)=φ d := congrFun (proportional_target p (fun z => φ z.2) hm) (x,d)
  have hMean : (meanDirection p (amplitude p (detector τ φ p))).2 (x,d)=0 := rfl
  have hmT : continuousMass p x (τ d) ≠ 0 := hm (x,τ d)
  have hmF : continuousMass p x d ≠ 0 := hm (x,d)
  simp only [mixedIntegrand,(hCoeffs true).1,(hCoeffs true).2.1,(hCoeffs true).2.2,
    (hCoeffs false).1,(hCoeffs false).2.1,(hCoeffs false).2.2,hBase,hT,hF,hTarget,hMean,hq]
  rw [weighted_mean_coefficient _ _ _ _ _ _ _ hmT,weighted_mean_coefficient _ _ _ _ _ _ _ hmF,
    detector_at_policy hτ φ p x hd]
  ring


/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) P phat`)](hyp:hp); [the APE anchor density lower and upper bounds (`Assumptions.ApeAnchorBounded μX phat l u`)](hyp:hb); [positivity of `r`](hyp:hr); [the APE policy interval bijection, smoothness, and Jacobian bounds (`Assumptions.ApePolicyRegularity τ lower upper`)](hyp:hτ); [measurability (`Measurable φ`)](hyp:hφM); [nonnegativity of `B`](hyp:hB); [the quantified bounds `∀ (v : ℝ), |φ v| ≤ B`](hyp:hφB); [the equality `∫ (v : ℝ), φ v ∂intervalReference = 0`](hyp:hMean). Then [Both actual fixed-target mixed derivatives equal the same absolutely integrable paper square after all original regularity domains are discharged](goal). -/
lemma actual_pair_target_second_square {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P phat)
    (l u r : ℝ) (hb : Assumptions.ApeAnchorBounded μX phat l u) (hr : 0 < r)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (φ : ℝ → ℝ) (hφM : Measurable φ) (B : ℝ) (hB : 0 ≤ B) (hφB : ∀ v,|φ v| ≤ B)
    (hMean : (∫ v,φ v ∂intervalReference)=0) :
    let p0 := clipDensity l u phat
    let d0 := proportionalDirection p0 (amplitude p0 (fun z => φ z.2))
    let d1 := meanDirection p0 (amplitude p0 (detector τ φ p0))
    let χ := fun R (_S : ProbabilityMeasure (X × ℝ)) => Definitions.ApeTarget μX R τ
    let square := fun z : X × ℝ =>
      (φ z.2*continuousMass p0 z.1 (τ z.2)-φ (τ z.2)*continuousMass p0 z.1 z.2)^2 /
        (continuousMass p0 z.1 (τ z.2))^2
    Integrable square (μX.prod intervalReference) ∧
      targetSecondRaw μX intervalReference (Measure.count : Measure Bool) P (trainingMarginal P) χ d0 d1 =
        ∫ z,square z ∂μX.prod intervalReference ∧
      targetSecondRaw μX intervalReference (Measure.count : Measure Bool) P (trainingMarginal P) χ d1 d0 =
        ∫ z,square z ∂μX.prod intervalReference := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  let : IsFiniteMeasure (continuousReference μX) := by unfold continuousReference;infer_instance
  dsimp only
  let p0 := clipDensity l u phat
  let q0 := applicationDensity (μX.prod intervalReference) (fun _ => True) (trainingMarginal P)
  let d0 := proportionalDirection p0 (amplitude p0 (fun z => φ z.2))
  let d1 := meanDirection p0 (amplitude p0 (detector τ φ p0))
  let T : Set (RawDirection (X × ℝ) Bool) := {d0,d1}
  let nG := ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX)
  let nK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)
  have hp0 : RepresentsDensity (continuousReference μX) P p0 := clip_represents _ P phat hp l u hb.2.2
  have hMass := ApeBoundedApplication.PopulationTransport.continuous_mass_represents μX P p0 hp0
  have hq0 : RepresentsDensity (μX.prod intervalReference) (trainingMarginal P) q0 :=
    ApplicationDensityComponents.application_density_represents _ _ _ _ hMass
  have hAEq : q0 =ᵐ[μX.prod intervalReference] (fun z => continuousMass p0 z.1 z.2) :=
    (ApplicationDensityComponents.density_rn_toReal_ae _ _ _ hq0).symm.trans
      (ApplicationDensityComponents.density_rn_toReal_ae _ _ _ hMass)
  have hDomains := actual_pair_regular_domains μX P phat q0 hp hq0 l u r hb hr hτ φ hφM B hB hφB hMean
  have hd0 : d0 ∈ T := by simp [T]
  have hd1 : d1 ∈ T := by simp [T]
  have hCalc := bounded_actual_target_second_integral μX P phat hp l u r r hb hτ nG nK
    (ReferenceDirectionNormComponents.gauge_isDirectionNorm (continuousReference μX))
    (ReferenceDirectionNormComponents.gauge_isDirectionNorm (μX.prod intervalReference))
  dsimp only at hCalc
  simp only [presentation_anchor] at hCalc
  have h01 := hCalc P (trainingMarginal P) p0 q0 hDomains.1 d0 d1
    (hDomains.2.1 d0 hd0) (hDomains.2.1 d1 hd1) (hDomains.2.2 d0 hd0 d1 hd1)
  have h10 := hCalc P (trainingMarginal P) p0 q0 hDomains.1 d1 d0
    (hDomains.2.1 d1 hd1) (hDomains.2.1 d0 hd0) (hDomains.2.2 d1 hd1 d0 hd0)
  have hDose := (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).ae
    (ae_restrict_mem measurableSet_Icc : ∀ᵐ d ∂intervalReference,d ∈ Set.Icc (0 : ℝ) 1)
  have hm := clipped_marginal_nonzero phat l u hb.1 hb.2.1
  have hSquare : mixedIntegrand τ p0 q0 d0 d1 =ᵐ[μX.prod intervalReference]
      (fun z : X × ℝ => (φ z.2*continuousMass p0 z.1 (τ z.2)-φ (τ z.2)*continuousMass p0 z.1 z.2)^2 /
        (continuousMass p0 z.1 (τ z.2))^2) := by
    filter_upwards [hAEq,hDose] with z hz hd
    exact actual_pair_mixed_square hτ φ p0 q0 hm z.1 hd hz
  have hSwap : mixedIntegrand τ p0 q0 d1 d0 = mixedIntegrand τ p0 q0 d0 d1 :=
    funext fun z => mixed_integrand_swap τ p0 q0 d1 d0 z
  refine ⟨h01.1.congr hSquare,h01.2.trans (integral_congr_ae hSquare),?_⟩
  rw [hSwap] at h10
  exact h10.2.trans (integral_congr_ae hSquare)


/-- Assume [the density representation `RepresentsDensity (continuousReference μX) P phat`](hyp:hp), and [a positive ordered density box holding almost everywhere for the anchor presentation (`Assumptions.ApeAnchorBounded μX phat l u`)](hyp:hb), and [positivity `0 < r`](hyp:hr), and [a C1 bijection of the closed unit interval with positive lower and finite upper absolute derivative bounds (`Assumptions.ApePolicyRegularity τ lower upper`)](hyp:hτ), and [measurability of `φ`](hyp:hφM), and [nonnegativity `0 ≤ B`](hyp:hB), and [the quantified bounds and implications `∀ v,|φ v| ≤ B`](hyp:hφB), and [the identity `(∫ v,φ v ∂intervalReference)=0`](hyp:hMean), and [membership or inclusion `Function.support φ ⊆ Set.Ioo a b`](hyp:hs), and [the quantified membership and closure requirements `∀ d ∈ Set.Icc a b,τ d ∉ Set.Icc a b`](hyp:hAvoid), and [positivity `0 < ∫ v,(φ v)^2 ∂intervalReference`](hyp:hSquare). Then [A displaced nonzero centered profile makes both actual fixed-target mixed curvatures strictly positive](goal).

The conclusion in notation is `have p0 := ApeBoundedApplication.BoundedPresentation.clipDensity l u phat; have d0 := DsRawDirectionComponents.proportionalDirection p0 (ApeBoundedApplication.RawGeometry.amplitude p0 fun z => φ z.2); have d1 := DsRawDirectionComponents.meanDirection p0 (ApeBoundedApplication.RawGeometry.amplitude p0 (ApeBoundedApplication.RawGeometry.detector τ φ p0)); have χ := fun R _S => Definitions.ApeTarget μX R τ; 0 < targetSecondRaw μX intervalReference Measure.count P (trainingMarginal P) χ d0 d1 ∧ 0 < targetSecondRaw μX intervalReference Measure.count P (trainingMarginal P) χ d1 d0`. -/
lemma actual_pair_positive_mixed_curvature {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P phat)
    (l u r : ℝ) (hb : Assumptions.ApeAnchorBounded μX phat l u) (hr : 0 < r)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (φ : ℝ → ℝ) (hφM : Measurable φ) (B : ℝ) (hB : 0 ≤ B) (hφB : ∀ v,|φ v| ≤ B)
    (hMean : (∫ v,φ v ∂intervalReference)=0) (a b : ℝ)
    (hs : Function.support φ ⊆ Set.Ioo a b) (hAvoid : ∀ d ∈ Set.Icc a b,τ d ∉ Set.Icc a b)
    (hSquare : 0 < ∫ v,(φ v)^2 ∂intervalReference) :
    let p0 := clipDensity l u phat
    let d0 := proportionalDirection p0 (amplitude p0 (fun z => φ z.2))
    let d1 := meanDirection p0 (amplitude p0 (detector τ φ p0))
    let χ := fun R (_S : ProbabilityMeasure (X × ℝ)) => Definitions.ApeTarget μX R τ
    0 < targetSecondRaw μX intervalReference (Measure.count : Measure Bool) P (trainingMarginal P) χ d0 d1 ∧
      0 < targetSecondRaw μX intervalReference (Measure.count : Measure Bool) P (trainingMarginal P) χ d1 d0 := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  dsimp only
  let p0 := clipDensity l u phat
  have hActual := actual_pair_target_second_square μX P phat hp l u r hb hr hτ φ hφM B hB hφB hMean
  have hProfileI : Integrable (fun z : X × ℝ => (φ z.2)^2) (μX.prod intervalReference) := by
    apply Integrable.of_bound ((hφM.comp measurable_snd).pow_const 2).aestronglyMeasurable (B^2)
    exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      change (φ z.2)^2 ≤ B^2
      have h := mul_self_le_mul_self (abs_nonneg (φ z.2)) (hφB z.2)
      simpa only [← pow_two,sq_abs] using h
  have hm : ∀ x d,continuousMass p0 x d ≠ 0 := fun x d => clipped_marginal_nonzero phat l u hb.1 hb.2.1 (x,d)
  have hDom : (fun z : X × ℝ => (φ z.2)^2) ≤ᵐ[μX.prod intervalReference]
      (fun z : X × ℝ => (φ z.2*continuousMass p0 z.1 (τ z.2)-φ (τ z.2)*continuousMass p0 z.1 z.2)^2 /
        (continuousMass p0 z.1 (τ z.2))^2) := ae_of_all _ fun z => by
    have h := ApeBoundedApplication.PolicyWindow.mixed_square_domination τ φ a b hs hAvoid (continuousMass p0) hm z.1 z.2
    simpa only [div_pow] using h
  have hMono := integral_mono_ae hProfileI hActual.1 hDom
  have hProfileEq : (∫ z : X × ℝ,(φ z.2)^2 ∂μX.prod intervalReference) = ∫ v,(φ v)^2 ∂intervalReference := by
    simpa using (integral_fun_snd (μ := μX) (ν := intervalReference) (fun v : ℝ => (φ v)^2))
  rw [hProfileEq] at hMono
  have hPositive := hSquare.trans_le hMono
  exact ⟨by rw [hActual.2.1];exact hPositive,by rw [hActual.2.2];exact hPositive⟩

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) P phat`](hyp:hp), and [a positive ordered density box holding almost everywhere for the anchor presentation (`Assumptions.ApeAnchorBounded μX phat l u`)](hyp:hb), and [positivity `0 < r`](hyp:hr), and [a C1 bijection of the closed unit interval with positive lower and finite upper absolute derivative bounds (`Assumptions.ApePolicyRegularity τ lower upper`)](hyp:hτ), and [the policy differing from the identity at some point of the closed unit interval (`Assumptions.ApePolicyNonidentity τ`)](hyp:hNot). Then [Original policy regularity and nonidentity provide a genuine smooth centered witness with both actual mixed curvatures nonzero](goal).

The conclusion in notation is `∃ φ B, 0 < B ∧ ContDiff ℝ (↑⊤) φ ∧ HasCompactSupport φ ∧ ∫ (v : ℝ), φ v ∂intervalReference = 0 ∧ (∀ (v : ℝ), |φ v| ≤ B) ∧ have p0 := ApeBoundedApplication.BoundedPresentation.clipDensity l u phat; have d0 := DsRawDirectionComponents.proportionalDirection p0 (ApeBoundedApplication.RawGeometry.amplitude p0 fun z => φ z.2); have d1 := DsRawDirectionComponents.meanDirection p0 (ApeBoundedApplication.RawGeometry.amplitude p0 (ApeBoundedApplication.RawGeometry.detector τ φ p0)); have χ := fun R _S => Definitions.ApeTarget μX R τ; Assumptions.MixedCurvatureNonzero μX intervalReference Measure.count P (trainingMarginal P) χ d0 d1 d1 d0`. -/
lemma original_policy_mixed_curvature_witness {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P phat)
    (l u r : ℝ) (hb : Assumptions.ApeAnchorBounded μX phat l u) (hr : 0 < r)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (hNot : Assumptions.ApePolicyNonidentity τ) :
    ∃ φ : ℝ → ℝ,∃ B : ℝ,0 < B ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧
      HasCompactSupport φ ∧ (∫ v,φ v ∂intervalReference)=0 ∧ (∀ v,|φ v| ≤ B) ∧
      let p0 := clipDensity l u phat
      let d0 := proportionalDirection p0 (amplitude p0 (fun z => φ z.2))
      let d1 := meanDirection p0 (amplitude p0 (detector τ φ p0))
      let χ := fun R (_S : ProbabilityMeasure (X × ℝ)) => Definitions.ApeTarget μX R τ
      Assumptions.MixedCurvatureNonzero μX intervalReference (Measure.count : Measure Bool) P (trainingMarginal P) χ d0 d1 d1 d0 := by
  obtain ⟨a,b,φ,B,_ha,_hab,_hb,hAvoid,hC,hK,hs,hMean,hB,hBound,_hSome,_hImage,hSquare⟩ :=
    ApeBoundedApplication.PolicyWindow.dose_witness τ lower upper hτ hNot
  have hPositive := actual_pair_positive_mixed_curvature μX P phat hp l u r hb hr hτ φ hC.continuous.measurable
    B hB.le hBound hMean a b hs hAvoid hSquare
  exact ⟨φ,B,hB,hC,hK,hMean,hBound,hPositive.1.ne',hPositive.2.ne'⟩

end Papers.GeneralFunctional.ApeBoundedApplication.MixedCurvature

namespace Papers.GeneralFunctional.ApeBoundedApplication.ParametricDirection
open ApeBoundedApplication.RawGeometry ApeBoundedApplication.ProbabilityRectangle ApeBoundedApplication.PairCentering ApeBoundedApplication.BoundedPresentation
open ApeBoundedApplication.Policy ApeBoundedApplication.PopulationTransport ApeBoundedApplication.Riesz ApeBoundedApplication.OwnerSlice DsRawDirectionComponents

/-- For [the dose policy `τ`](hyp:τ), [the raw joint density `p`](hyp:p), [the covariate-and-dose evaluation point `z`](hyp:z), define [the selected APE auxiliary on the closed dose interval and zero outside that interval](goal).

The parametric mean slope is the actual anchor auxiliary on the treatment interval and zero outside it. -/
@[expose] noncomputable def masked_slope {X : Type*} (τ : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (z : X × ℝ) : ℝ := by
  classical
  exact if z.2 ∈ Set.Icc (0 : ℝ) 1 then Definitions.selectedAlpha (apeAlphaSlice τ) p (fun _ => 0) z else 0

/-- Assume [`τ` is a C1 bijection of the closed unit interval with absolute derivative between the positive lower bound `lower` and `upper`](hyp:hτ); [`p` is measurable](hyp:hp). Then [The masked actual auxiliary is measurable without off-interval policy measurability assumptions](goal). -/
lemma masked_slope_measurable {X : Type*} [MeasurableSpace X]
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (p : (X × ℝ) × Bool → ℝ) (hp : Measurable p) : Measurable (masked_slope τ p) := by
  classical
  exact Measurable.ite (measurableSet_Icc.preimage measurable_snd)
    (nuisance_measurable p (fun _ => 0) hp hτ).2 measurable_const

/-- With [measurability of `phat`](hyp:hpM); [a positive ordered pair of bounds containing the anchor density almost everywhere for `μX phat l u`](hyp:hb); [a C1 bijection of the unit interval onto itself with positive lower and finite upper absolute derivative bounds for `τ lower upper`](hyp:hτ), [The original positive cell and policy derivative bounds give a global bound for the clipped anchor's masked auxiliary](goal). -/
lemma masked_slope_bound {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (phat : (X × ℝ) × Bool → ℝ) (hpM : Measurable phat) (l u : ℝ)
    (hb : Assumptions.ApeAnchorBounded μX phat l u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper) :
    0 < 1+(4*u/lower)/l ∧ ∀ z,|masked_slope τ (clipDensity l u phat) z| ≤ 1+(4*u/lower)/l := by
  classical
  have hu : 0 ≤ u := hb.1.le.trans hb.2.1
  have hl : 0 < l := hb.1
  have hLower : 0 < lower := hτ.2.2.1
  refine ⟨by positivity,?_⟩
  intro z
  by_cases hd : z.2 ∈ Set.Icc (0 : ℝ) 1
  · rw [masked_slope,if_pos hd]
    have hBox : ∀ o,l/2 ≤ clipDensity l u phat o ∧ clipDensity l u phat o ≤ 2*u := by
      intro o
      have h := clip_bounds l u phat hb.2.1 o
      constructor <;> linarith [h.1,h.2]
    have hSlice := bounded_slices (clipDensity l u phat) (clip_measurable l u phat hpM) l u hl hBox z.1
    exact (slice_nuisance_bounds z.1 (fun dy => clipDensity l u phat ((z.1,dy.1),dy.2))
      (fun _ => 0) l u hl hu hSlice hτ z.2 hd).2
  · rw [masked_slope,if_neg hd,abs_zero]
    positivity

/-- [Masking changes the actual auxiliary only on reference-null off-interval doses](goal). -/
lemma masked_slope_ae_reference {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [SFinite μX] (τ : ℝ → ℝ) (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ) :
    masked_slope τ p =ᵐ[μX.prod intervalReference] Definitions.selectedAlpha (apeAlphaSlice τ) p q := by
  classical
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  have hd := (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).ae
    (ae_restrict_mem measurableSet_Icc : ∀ᵐ d ∂intervalReference,d ∈ Set.Icc (0 : ℝ) 1)
  filter_upwards [hd] with z hz
  rw [masked_slope,if_pos hz]
  rfl

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) P phat`](hyp:hp), and [a positive ordered density box holding almost everywhere for the anchor presentation (`Assumptions.ApeAnchorBounded μX phat l u`)](hyp:hb), and [a C1 bijection of the closed unit interval with positive lower and finite upper absolute derivative bounds (`Assumptions.ApePolicyRegularity τ lower upper`)](hyp:hτ). Then [The clipped masked slope agrees with the exact original source auxiliary under the actual anchor marginal law](goal).

The conclusion in notation is `ApeBoundedApplication.ParametricDirection.masked_slope τ (ApeBoundedApplication.BoundedPresentation.clipDensity l u phat) =ᵐ[↑(trainingMarginal P)] apeAlphaRaw phat τ (policyInverse τ)`. -/
lemma masked_slope_ae_original {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P phat) (l u : ℝ)
    (hb : Assumptions.ApeAnchorBounded μX phat l u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper) :
    masked_slope τ (clipDensity l u phat) =ᵐ[(trainingMarginal P : Measure (X × ℝ))]
      apeAlphaRaw phat τ (policyInverse τ) := by
  have hMass := continuous_mass_represents μX P phat hp
  have hAC : (trainingMarginal P : Measure (X × ℝ)) ≪ μX.prod intervalReference := by
    rw [← hMass.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hClip := ApeBoundedApplication.Target.nuisance_congr_ae μX (clipDensity l u phat) phat (fun _ => 0) (fun _ => 0) hτ
    (clip_ae (continuousReference μX) l u phat hb.2.2)
  have hRef := (masked_slope_ae_reference μX τ (clipDensity l u phat) (fun _ => 0)).trans hClip.2
  have hLaw := hRef.filter_mono hAC.ae_le
  filter_upwards [hLaw] with z hz
  simpa only [Definitions.selectedAlpha,apeAlphaSlice,apeAlphaRaw,continuousMass] using hz

/-- Assume [measurability of `f`](hyp:hf), and [the quantified bounds and implications `∀ z,|f z| ≤ B`](hyp:hBound), and [positivity `0 < eLpNorm f 2 ν`](hyp:hNonzero). Then [A bounded measurable nonzero L2 function has a finite strictly positive square integral](goal).

The conclusion in notation is `Integrable (fun z => f z ^ 2) ν ∧ 0 < ∫ (z : E), f z ^ 2 ∂ν`. -/
lemma bounded_nonzero_square_integral {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsFiniteMeasure ν] (f : E → ℝ) (hf : Measurable f)
    (B : ℝ) (hBound : ∀ z,|f z| ≤ B) (hNonzero : 0 < eLpNorm f 2 ν) :
    Integrable (fun z => (f z)^2) ν ∧ 0 < ∫ z,(f z)^2 ∂ν := by
  have hI : Integrable (fun z => (f z)^2) ν := by
    apply Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable (B^2)
    exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have h := mul_self_le_mul_self (abs_nonneg (f z)) (hBound z)
      simpa only [← pow_two,sq_abs] using h
  refine ⟨hI,?_⟩
  have hNN : 0 ≤ ∫ z,(f z)^2 ∂ν := integral_nonneg (fun z => sq_nonneg (f z))
  by_contra hn
  have hZero : (∫ z,(f z)^2 ∂ν)=0 := le_antisymm (le_of_not_gt hn) hNN
  have hAE := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all ν (fun z => sq_nonneg (f z))) hI).mp hZero
  have hfZero : f =ᵐ[ν] 0 := hAE.mono fun z hz => sq_eq_zero_iff.mp hz
  have hNorm : eLpNorm f 2 ν=0 := (eLpNorm_congr_ae hfZero).trans eLpNorm_zero
  exact (ne_of_gt hNonzero) hNorm

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) P phat`)](hyp:hp); [the APE anchor density lower and upper bounds (`Assumptions.ApeAnchorBounded μX phat l u`)](hyp:hb); [the APE policy interval bijection, smoothness, and Jacobian bounds (`Assumptions.ApePolicyRegularity τ lower upper`)](hyp:hτ); [nonvanishing of the original APE auxiliary under the anchor law (`Assumptions.ApeAlphaNonzero P phat τ (policyInverse τ)`)](hyp:hNonzero). Then [The exact original alpha nonzero assumption gives a strictly positive square integral for the feasible masked slope](goal).

In notation: `Integrable (fun z => ApeBoundedApplication.ParametricDirection.masked_slope τ (ApeBoundedApplication.BoundedPresentation.clipDensity l u phat) z ^ 2) ↑(trainingMarginal P) ∧ 0 < ∫ (z : X × ℝ), ApeBoundedApplication.ParametricDirection.masked_slope τ (ApeBoundedApplication.BoundedPresentation.clipDensity l u phat) z ^ 2 ∂↑(trainingMarginal P)`. -/
lemma original_nonzero_masked_square {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P phat) (l u : ℝ)
    (hb : Assumptions.ApeAnchorBounded μX phat l u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (hNonzero : Assumptions.ApeAlphaNonzero P phat τ (policyInverse τ)) :
    Integrable (fun z => (masked_slope τ (clipDensity l u phat) z)^2) (trainingMarginal P : Measure (X × ℝ)) ∧
      0 < ∫ z,(masked_slope τ (clipDensity l u phat) z)^2 ∂(trainingMarginal P : Measure (X × ℝ)) := by
  have hAE := masked_slope_ae_original μX P phat hp l u hb hτ
  have hNorm : 0 < eLpNorm (masked_slope τ (clipDensity l u phat)) 2 (trainingMarginal P : Measure (X × ℝ)) := by
    rw [eLpNorm_congr_ae hAE]
    exact hNonzero
  exact bounded_nonzero_square_integral (trainingMarginal P : Measure (X × ℝ)) _
    (masked_slope_measurable hτ _ (clip_measurable l u phat hp.1)) _
    (masked_slope_bound μX phat hp.1 l u hb hτ).2 hNorm

/-- With [measurability of `phat`](hyp:hpM); [a positive ordered pair of bounds containing the anchor density almost everywhere for `μX phat l u`](hyp:hb); [a C1 bijection of the unit interval onto itself with positive lower and finite upper absolute derivative bounds for `τ lower upper`](hyp:hτ), [The masked mean direction has finite gauges,matching signed marginals,global bounds,and zero masses under every unit covariate modulation](goal). -/
lemma masked_parametric_direction_data {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (phat : (X × ℝ) × Bool → ℝ) (hpM : Measurable phat) (l u : ℝ)
    (hb : Assumptions.ApeAnchorBounded μX phat l u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper) :
    let p0 := clipDensity l u phat
    let dc := meanDirection p0 (masked_slope τ p0)
    ∃ K : ℝ,0 < K ∧
      FiniteRawDirection (continuousReference μX) (μX.prod intervalReference)
        (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX))
        (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)) dc ∧
      ((continuousReference μX).withDensityᵥ dc.1).map Prod.fst=(μX.prod intervalReference).withDensityᵥ dc.2 ∧
      (∀ o,|dc.1 o| ≤ K) ∧ (∀ z,|dc.2 z| ≤ K) ∧
      ∀ ψ : X → ℝ,Measurable ψ → (∀ x,|ψ x| ≤ 1) →
        RawCentered μX intervalReference (Measure.count : Measure Bool) (modulateRaw ψ dc) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  dsimp only
  let p0 := clipDensity l u phat
  let a := masked_slope τ p0
  let A := 1+(4*u/lower)/l
  let K := 1+2*A*u
  have hu : 0 ≤ u := hb.1.le.trans hb.2.1
  have hBounds := masked_slope_bound μX phat hpM l u hb hτ
  have hA : 0 < A := hBounds.1
  have hK : 0 < K := by dsimp only [K];positivity
  have hp0M : Measurable p0 := clip_measurable l u phat hpM
  have haM : Measurable a := masked_slope_measurable hτ p0 hp0M
  have hp0B : ∀ o,|p0 o| ≤ u := by
    intro o
    have h := clip_bounds l u phat hb.2.1 o
    change |clipDensity l u phat o| ≤ u
    exact abs_le.mpr ⟨by linarith [hb.1,h.1],h.2⟩
  have hFinite := directions_finite_gauge (μX.prod intervalReference) p0 a hp0M haM u A hu hA.le
    (ae_of_all _ hp0B) (ae_of_all _ hBounds.2)
  have hMarg := (directions_signed_marginal (μX.prod intervalReference) p0 a hFinite.1.2.1 hFinite.2.2.1).2
  have hCellBound : ∀ o,|(meanDirection p0 a).1 o| ≤ K := by
    intro o
    have hSum : |p0 (o.1,false)+p0 (o.1,true)| ≤ 2*u :=
      (abs_add_le _ _).trans (by linarith [hp0B (o.1,false),hp0B (o.1,true)])
    have hSign : |(if o.2 then (1 : ℝ) else -1)|=1 := by cases o.2 <;> norm_num
    change |(if o.2 then (1 : ℝ) else -1)*a o.1*(p0 (o.1,false)+p0 (o.1,true))| ≤ K
    rw [abs_mul,abs_mul,hSign,one_mul]
    have h := mul_le_mul (hBounds.2 o.1) hSum (abs_nonneg _) hA.le
    dsimp only [K]
    linarith
  have hTargetBound : ∀ z,|(meanDirection p0 a).2 z| ≤ K := fun z => by
    change |(0 : ℝ)| ≤ K
    simpa only [abs_zero] using hK.le
  refine ⟨K,hK,hFinite.2,hMarg,hCellBound,hTargetBound,?_⟩
  intro ψ hψM hψB
  have hMod := modulation_finite μX ψ hψM hψB (meanDirection p0 a) K hFinite.2.1 hFinite.2.2.2.1 hCellBound hTargetBound
  have hModMarg := DsFlatFeasibilityComponents.signed_covariate_modulation (μX.prod intervalReference)
    (meanDirection p0 a).1 (meanDirection p0 a).2 (fun z => ψ z.1) hFinite.2.2.1 hFinite.2.2.2.2.1 hMarg hMod.2.1
  apply centered_of_signed_marginal μX (modulateRaw ψ (meanDirection p0 a))
  · simpa only [continuousReference,modulateRaw] using hModMarg
  change ((μX.prod intervalReference).withDensityᵥ (fun z : X × ℝ => ψ z.1*0)) Set.univ=0
  simp only [mul_zero]
  change ((μX.prod intervalReference).withDensityᵥ (0 : X × ℝ → ℝ)) Set.univ=0
  rw [withDensityᵥ_zero]
  rfl


/-- Assume [`phat` represents the density of `P` relative to `(continuousReference μX)`](hyp:hp); [`q` represents the density of `(trainingMarginal P)` relative to `(μX.prod intervalReference)`](hyp:hq); [`phat` lies almost everywhere between `l` and `u` under the continuous reference based on `μX`, with `l` positive and no greater than `u`](hyp:hb); [`r` is positive](hyp:hr); [`τ` is a C1 bijection of the closed unit interval with absolute derivative between the positive lower bound `lower` and `upper`](hyp:hτ). Then [The actual masked mean direction satisfies complete selected feasibility,modulation,and every original regularity domain in the full law model](goal). -/
lemma masked_parametric_regular_feasibility {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P phat)
    (hq : RepresentsDensity (μX.prod intervalReference) (trainingMarginal P) q)
    (l u r : ℝ) (hb : Assumptions.ApeAnchorBounded μX phat l u) (hr : 0 < r)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper) :
    let p0 := clipDensity l u phat
    let dc := meanDirection p0 (masked_slope τ p0)
    let pSel := presentation μX P phat l u
    let qSel := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let model := noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l/2) (2*u))
    let nG := ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX)
    let nK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)
    FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) nG nK dc ∧
    Definitions.JointPerturbation (continuousReference μX) (μX.prod intervalReference) pSel qSel model P (trainingMarginal P)
      ((continuousReference μX).withDensityᵥ dc.1) ((μX.prod intervalReference).withDensityᵥ dc.2) ∧
    Assumptions.Z1ModulationPath μX intervalReference (Measure.count : Measure Bool) model P (trainingMarginal P) dc.1 dc.2 ∧
    RegularBase μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u) model p0 q r P (trainingMarginal P) p0 q ∧
    LocalDirection μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u) model p0 q nG nK r P (trainingMarginal P) p0 q dc ∧
    RegularRectangle μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u) model p0 q r P (trainingMarginal P) p0 q dc dc := by
  dsimp only
  let p0 := clipDensity l u phat
  let dc := meanDirection p0 (masked_slope τ p0)
  let model := noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l/2) (2*u))
  let nG := ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX)
  let nK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)
  obtain ⟨K,hK,hF,hMarg,hJB,hKB,hCenter⟩ := masked_parametric_direction_data μX phat hp.1 l u hb hτ
  have hOne : modulateRaw (fun _ : X => (1 : ℝ)) dc=dc := by
    apply Prod.ext <;> funext z <;> simp only [modulateRaw,one_mul]
  have hCentered := hCenter (fun _ => 1) measurable_const (fun _ => by norm_num)
  rw [hOne] at hCentered
  have hJoint := clipped_centered_joint_perturbation μX P phat q hp hq l u r K hb hr hK dc hF hMarg hCentered hJB hKB
  have hRect := clipped_presented_rectangle μX P phat q hp hq l u r K hb hr hK dc dc hF hF hMarg hMarg hCentered hCentered hJB hJB hKB hKB
  have hct : 0 < min (l/2) r/(4*K) := div_pos (lt_min (half_pos hb.1) hr) (by positivity)
  have hReg : RegularRectangle μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u)
      model p0 q r P (trainingMarginal P) p0 q dc dc :=
    ⟨_,_,hct,hct,hRect.1,hRect.2⟩
  have hLocal := (Case1GapComponents.regular_rectangle_local_directions μX intervalReference (Measure.count : Measure Bool)
    (continuousSliceClass l u) model P (trainingMarginal P) p0 p0 q q nG nK dc dc r hF hF hReg).1
  obtain ⟨a,ha,hSegment⟩ := hLocal.2
  have hBase := Case1FeasibilityComponents.regular_base_of_segment μX intervalReference (Measure.count : Measure Bool)
    (continuousSliceClass l u) model P (trainingMarginal P) p0 p0 q q dc r a ha.le hSegment
  have hPath := clipped_family_modulation_paths μX P phat q hp hq l u r K hb hr hK {dc}
    (fun d hd => by rw [Set.mem_singleton_iff] at hd;subst d;exact hF)
    (fun d hd => by rw [Set.mem_singleton_iff] at hd;subst d;exact hMarg)
    (fun d hd => by rw [Set.mem_singleton_iff] at hd;subst d;exact ⟨hJB,hKB⟩)
  exact ⟨hF,hJoint,hPath dc (by simp),hBase,hLocal,hReg⟩

end Papers.GeneralFunctional.ApeBoundedApplication.ParametricDirection

namespace Papers.GeneralFunctional.ApeBoundedApplication.ParametricFirst
open ApeBoundedApplication.ParametricDirection ApeBoundedApplication.BoundedPresentation ApeBoundedApplication.PopulationTransport ApeBoundedApplication.Riesz ApeBoundedApplication.Target
open ApeBoundedApplication.RawGeometry ApeBoundedApplication.PairCentering ApeBoundedApplication.ProbabilityRectangle DsRawDirectionComponents

/-- With [`phat` representing the density of `P` relative to `(continuousReference μX)`](hyp:hp); [a positive ordered pair of bounds containing the anchor density almost everywhere for `μX phat l u`](hyp:hb); [a C1 bijection of the unit interval onto itself with positive lower and finite upper absolute derivative bounds for `τ lower upper`](hyp:hτ), [The actual population Riesz pairing of the masked auxiliary equals its square integral under the actual anchor marginal law](goal). -/
lemma masked_population_pairing_square {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P phat) (l u : ℝ)
    (hb : Assumptions.ApeAnchorBounded μX phat l u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper) :
    let a := masked_slope τ (clipDensity l u phat)
    Integrable (fun z => apeLinearMap τ z a) (trainingMarginal P : Measure (X × ℝ)) ∧
      (∫ z,apeLinearMap τ z a ∂(trainingMarginal P : Measure (X × ℝ))) =
        ∫ z,(a z)^2 ∂(trainingMarginal P : Measure (X × ℝ)) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  dsimp only
  let p0 := clipDensity l u phat
  let a := masked_slope τ p0
  have hp0 : RepresentsDensity (continuousReference μX) P p0 := clip_represents _ P phat hp l u hb.2.2
  have haM : Measurable a := masked_slope_measurable hτ p0 hp0.1
  have hBound := (masked_slope_bound μX phat hp.1 l u hb hτ).2
  have haLp : MemLp a 2 (μX.prod intervalReference) := MemLp.of_bound haM.aestronglyMeasurable _
    (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hBound z)
  have hu : 0 ≤ u := hb.1.le.trans hb.2.1
  have hBox : ∀ᵐ o ∂continuousReference μX,l/2 ≤ p0 o ∧ p0 o ≤ 2*u := ae_of_all _ fun o => by
    have h := clip_bounds l u phat hb.2.1 o
    change l/2 ≤ clipDensity l u phat o ∧ clipDensity l u phat o ≤ 2*u
    constructor <;> linarith [hb.1,h.1,h.2]
  have hPair := actual_population_riesz_pairing μX P p0 hp0 (fun _ => 0) l u hb.1 hu hBox hτ a haM haLp
  have hMass := continuous_mass_represents μX P p0 hp0
  have hAC : (trainingMarginal P : Measure (X × ℝ)) ≪ μX.prod intervalReference := by
    rw [← hMass.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hAE := (masked_slope_ae_reference μX τ p0 (fun _ => 0)).filter_mono hAC.ae_le
  refine ⟨hPair.1,hPair.2.2.trans (integral_congr_ae ?_)⟩
  filter_upwards [hAE] with z hz
  change a z*Definitions.selectedAlpha (apeAlphaSlice τ) p0 (fun _ => 0) z=(a z)^2
  rw [← hz]
  ring

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) P phat`](hyp:hp), and [a positive ordered density box holding almost everywhere for the anchor presentation (`Assumptions.ApeAnchorBounded μX phat l u`)](hyp:hb), and [positivity `0 < r`](hyp:hr), and [a C1 bijection of the closed unit interval with positive lower and finite upper absolute derivative bounds (`Assumptions.ApePolicyRegularity τ lower upper`)](hyp:hτ). Then [Along the actual feasible masked mean path,the fixed target is locally affine with derivative equal to the actual population pairing](goal).

The conclusion in notation is `have p0 := ApeBoundedApplication.BoundedPresentation.clipDensity l u phat; have a := ApeBoundedApplication.ParametricDirection.masked_slope τ p0; have dc := DsRawDirectionComponents.meanDirection p0 a; have χ := fun R _S => Definitions.ApeTarget μX R τ; targetFirstRaw μX intervalReference Measure.count P (trainingMarginal P) χ dc = ∫ (z : X × ℝ), apeLinearMap τ z a ∂↑(trainingMarginal P)`. -/
lemma masked_actual_first_as_pairing {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P phat)
    (l u r : ℝ) (hb : Assumptions.ApeAnchorBounded μX phat l u) (hr : 0 < r)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper) :
    let p0 := clipDensity l u phat
    let a := masked_slope τ p0
    let dc := meanDirection p0 a
    let χ := fun R (_S : ProbabilityMeasure (X × ℝ)) => Definitions.ApeTarget μX R τ
    targetFirstRaw μX intervalReference (Measure.count : Measure Bool) P (trainingMarginal P) χ dc =
      ∫ z,apeLinearMap τ z a ∂(trainingMarginal P : Measure (X × ℝ)) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  dsimp only
  let p0 := clipDensity l u phat
  let a := masked_slope τ p0
  let dc := meanDirection p0 a
  let Q0 := trainingMarginal P
  let q0 := applicationDensity (μX.prod intervalReference) (fun _ => True) Q0
  let g0 := Definitions.selectedGamma continuousGammaSlice p0
  let J := ∫ z,apeLinearMap τ z a ∂(Q0 : Measure (X × ℝ))
  have hp0 : RepresentsDensity (continuousReference μX) P p0 := clip_represents _ P phat hp l u hb.2.2
  have hMass := continuous_mass_represents μX P p0 hp0
  have hq0 : RepresentsDensity (μX.prod intervalReference) Q0 q0 :=
    ApplicationDensityComponents.application_density_represents _ _ _ _ hMass
  have hu : 0 ≤ u := hb.1.le.trans hb.2.1
  have hBox : ∀ᵐ o ∂continuousReference μX,l/2 ≤ p0 o ∧ p0 o ≤ 2*u := ae_of_all _ fun o => by
    have h := clip_bounds l u phat hb.2.1 o
    change l/2 ≤ clipDensity l u phat o ∧ clipDensity l u phat o ≤ 2*u
    constructor <;> linarith [hb.1,h.1,h.2]
  have hBase := actual_target_raw_agreement μX P p0 hp0 l u hb.1 hu hBox hτ
  have hgM : Measurable g0 := (nuisance_measurable p0 q0 hp0.1 hτ).1
  have hgLp := (reference_nuisance_memLp μX p0 q0 hp0.1 l u hb.1 hu hBox hτ).1
  have hBaseI := (actual_population_riesz_pairing μX P p0 hp0 q0 l u hb.1 hu hBox hτ g0 hgM hgLp).1
  have hJI := (masked_population_pairing_square μX P phat hp l u hb hτ).1
  obtain ⟨K,hK,hF,hMarg,hJB,hKB,hCenter⟩ := masked_parametric_direction_data μX phat hp.1 l u hb hτ
  have hOne : modulateRaw (fun _ : X => (1 : ℝ)) dc=dc := by
    apply Prod.ext <;> funext z <;> simp only [modulateRaw,one_mul]
  have hCentered := hCenter (fun _ => 1) measurable_const (fun _ => by norm_num)
  rw [hOne] at hCentered
  have hRect := (clipped_presented_rectangle μX P phat q0 hp hq0 l u r K hb hr hK dc dc hF hF hMarg hMarg
    hCentered hCentered hJB hJB hKB hKB).1
  let ct := min (l/2) r/(4*K)
  have hct : 0 < ct := div_pos (lt_min (half_pos hb.1) hr) (by positivity)
  have hm := clipped_marginal_nonzero phat l u hb.1 hb.2.1
  have hGamma (t : ℝ) (z : X × ℝ) :
      Definitions.selectedGamma continuousGammaSlice (Definitions.affineDensity p0 dc.1 t) z=g0 z+t*a z :=
    binary_mean_mean_curve p0 a t z (hm z)
  have hAffine : ∀ t : ℝ,|t| ≤ ct →
      Definitions.ApeTarget μX (signedPathLaw P ((continuousReference μX).withDensityᵥ dc.1) t) τ=
        Definitions.ApeTarget μX P τ+t*J := by
    intro t ht
    obtain ⟨R,S,hRP,hSQ,hAd⟩ := hRect t 0 ht (by simpa only [abs_zero] using hct.le)
    have hR : (R : Measure ((X × ℝ) × Bool)).toSignedMeasure=(P : Measure ((X × ℝ) × Bool)).toSignedMeasure+
        t • (continuousReference μX).withDensityᵥ dc.1 := by simpa only [continuousReference,zero_smul,add_zero] using hRP
    have hS : S=Q0 := Case1FeasibilityComponents.probability_eq_of_signed _ _ (by
      simpa only [dc,meanDirection,Q0,withDensityᵥ_zero,smul_zero,zero_smul,add_zero] using hSQ)
    have hMR : trainingMarginal R=Q0 := hAd.1.2.symm.trans hS
    have hRaw : Definitions.twoParameterDensity (clipDensity l u phat) dc.1 dc.1 t 0=
        Definitions.affineDensity p0 dc.1 t := by
      funext o
      simp only [Definitions.twoParameterDensity,zero_mul,add_zero,Definitions.affineDensity,p0]
    have hpR : RepresentsDensity (continuousReference μX) R (Definitions.affineDensity p0 dc.1 t) := by
      simpa only [continuousReference,hRaw] using hAd.2.1
    have hSlices : ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => Definitions.affineDensity p0 dc.1 t ((x,dy.1),dy.2)) ∈
        continuousSliceClass l u := by
      filter_upwards [hAd.2.2.2] with x hx
      have h := hx.1
      change (fun dy : ℝ × Bool => Definitions.twoParameterDensity (clipDensity l u phat) dc.1 dc.1 t 0 ((x,dy.1),dy.2)) ∈
        continuousSliceClass l u at h
      rw [hRaw] at h
      exact h
    have hRB := slice_bounds_ae μX (Definitions.affineDensity p0 dc.1 t) l u hSlices
    have hAgree := actual_target_raw_agreement μX R _ hpR l u hb.1 hu hRB hτ
    have hRealized := signedPathLaw_realizes P ((continuousReference μX).withDensityᵥ dc.1) t ⟨R,hR⟩
    have hLaw : signedPathLaw P ((continuousReference μX).withDensityᵥ dc.1) t=R :=
      Case1FeasibilityComponents.probability_eq_of_signed _ _ (hRealized.trans hR.symm)
    calc
      _ = Definitions.ApeTarget μX R τ := by rw [hLaw]
      _ = ∫ z,apeLinearMap τ z (Definitions.selectedGamma continuousGammaSlice (Definitions.affineDensity p0 dc.1 t))
          ∂(Q0 : Measure (X × ℝ)) := by rw [hAgree.2.2,hMR]
      _ = ∫ z,apeLinearMap τ z g0+t*apeLinearMap τ z a ∂(Q0 : Measure (X × ℝ)) := by
        apply integral_congr_ae
        exact ae_of_all _ fun z => by
          change Definitions.selectedGamma continuousGammaSlice (Definitions.affineDensity p0 dc.1 t) (z.1,τ z.2)-
            Definitions.selectedGamma continuousGammaSlice (Definitions.affineDensity p0 dc.1 t) z=_
          rw [hGamma,hGamma]
          change (g0 (z.1,τ z.2)+t*a (z.1,τ z.2))-(g0 z+t*a z)=
            (g0 (z.1,τ z.2)-g0 z)+t*(a (z.1,τ z.2)-a z)
          ring
      _ = (∫ z,apeLinearMap τ z g0 ∂(Q0 : Measure (X × ℝ)))+t*J := by
        rw [integral_add hBaseI (hJI.const_mul t),integral_const_mul]
      _ = Definitions.ApeTarget μX P τ+t*J := by rw [← hBase.2.2]
  have hEq : (fun t : ℝ => Definitions.ApeTarget μX (signedPathLaw P ((continuousReference μX).withDensityᵥ dc.1) t) τ) =ᶠ[𝓝 0]
      (fun t => Definitions.ApeTarget μX P τ+t*J) := by
    filter_upwards [Ioo_mem_nhds (show -ct < (0 : ℝ) by linarith) hct] with t ht
    exact hAffine t (abs_lt.mpr ht).le
  have hLinear : HasDerivAt (fun t : ℝ => Definitions.ApeTarget μX P τ+t*J) J 0 := by
    convert (hasDerivAt_const (0 : ℝ) (Definitions.ApeTarget μX P τ)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const J) using 1
    all_goals first | rfl | simp
  exact (hLinear.congr_of_eventuallyEq hEq).deriv

/-- Assume [`phat` represents the density of `P` relative to `(continuousReference μX)`](hyp:hp); [`phat` lies almost everywhere between `l` and `u` under the continuous reference based on `μX`, with `l` positive and no greater than `u`](hyp:hb); [`r` is positive](hyp:hr); [`τ` is a C1 bijection of the closed unit interval with absolute derivative between the positive lower bound `lower` and `upper`](hyp:hτ); [the raw policy auxiliary has strictly positive L2 norm under the actual training marginal (`Assumptions.ApeAlphaNonzero P phat τ (policyInverse τ)`)](hyp:hNonzero). Then [The original nonzero-alpha premise makes the fifth actual target derivative positive and closes the full original parametric-direction predicate](goal). -/
lemma original_parametric_direction_at {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P phat)
    (l u r : ℝ) (hb : Assumptions.ApeAnchorBounded μX phat l u) (hr : 0 < r)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (hNonzero : Assumptions.ApeAlphaNonzero P phat τ (policyInverse τ)) :
    let p0 := clipDensity l u phat
    let a := masked_slope τ p0
    let dc := meanDirection p0 a
    let χ := fun R (_S : ProbabilityMeasure (X × ℝ)) => Definitions.ApeTarget μX R τ
    targetFirstRaw μX intervalReference (Measure.count : Measure Bool) P (trainingMarginal P) χ dc=
      (∫ z,(a z)^2 ∂(trainingMarginal P : Measure (X × ℝ))) ∧
    0 < targetFirstRaw μX intervalReference (Measure.count : Measure Bool) P (trainingMarginal P) χ dc ∧
    Assumptions.ParametricDirectionAt μX intervalReference (Measure.count : Measure Bool)
      (noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l/2) (2*u)))
      P (trainingMarginal P) (presentation μX P phat l u) (applicationDensity (μX.prod intervalReference) (fun _ => True))
      (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX))
      (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)) χ dc := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  dsimp only
  have hFirst := (masked_actual_first_as_pairing μX P phat hp l u r hb hr hτ).trans
    (masked_population_pairing_square μX P phat hp l u hb hτ).2
  have hPositive := hFirst.symm ▸ (original_nonzero_masked_square μX P phat hp l u hb hτ hNonzero).2
  have hM := continuous_mass_represents μX P phat hp
  have hq := ApplicationDensityComponents.application_density_represents (μX.prod intervalReference) (fun _ => True)
    (trainingMarginal P) _ hM
  have hFeas := masked_parametric_regular_feasibility μX P phat _ hp hq l u r hb hr hτ
  exact ⟨hFirst,hPositive,hFeas.1,hFeas.2.1,hPositive.ne'⟩

end Papers.GeneralFunctional.ApeBoundedApplication.ParametricFirst

namespace Papers.GeneralFunctional.ApeBoundedApplication.MainDirections
open ApeBoundedApplication.BoundedPresentation ApeBoundedApplication.RawGeometry ApeBoundedApplication.MainPair ApeBoundedApplication.PairCentering ApeBoundedApplication.MixedCurvature
open ApeBoundedApplication.ParametricDirection ApeBoundedApplication.ParametricFirst DsRawDirectionComponents

/-- Assume [the APE anchor density lower and upper bounds (`Assumptions.ApeAnchorBounded μX phat l u`)](hyp:hb); [nonnegativity of `B`](hyp:hB); [the quantified bounds `∀ (v : ℝ), |φ v| ≤ B`](hyp:hφB). Then [A positive common window preserves the actual proportional regression and mean-direction auxiliary at every real dose](goal).

In notation: `have p0 := ApeBoundedApplication.BoundedPresentation.clipDensity l u phat; have d0 := DsRawDirectionComponents.proportionalDirection p0 (ApeBoundedApplication.RawGeometry.amplitude p0 fun z => φ z.2); have d1 := DsRawDirectionComponents.meanDirection p0 (ApeBoundedApplication.RawGeometry.amplitude p0 (ApeBoundedApplication.RawGeometry.detector τ φ p0)); ∃ ct, 0 < ct ∧ Assumptions.InvariantDirections p0 q continuousGammaSlice (apeAlphaSlice τ) d0 d1 ct`. -/
lemma pair_invariant_window {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (phat : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ) (l u : ℝ)
    (hb : Assumptions.ApeAnchorBounded μX phat l u) (τ φ : ℝ → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hφB : ∀ v,|φ v| ≤ B) :
    let p0 := clipDensity l u phat
    let d0 := proportionalDirection p0 (amplitude p0 (fun z => φ z.2))
    let d1 := meanDirection p0 (amplitude p0 (detector τ φ p0))
    ∃ ct : ℝ,0 < ct ∧ Assumptions.InvariantDirections p0 q continuousGammaSlice (apeAlphaSlice τ) d0 d1 ct := by
  dsimp only
  let p0 := clipDensity l u phat
  let A := B/(2*l)
  let cI := 1/(2*(1+A))
  have hl : 0 < l := hb.1
  have hA : 0 ≤ A := by dsimp only [A];positivity
  have hDen : 0 < 2*(1+A) := by positivity
  have hCI : 0 < cI := by dsimp only [cI];positivity
  have hBound := amplitude_bound p0 (fun z => φ z.2) l u B hl hB
    (clip_bounds l u phat hb.2.1) (fun z => hφB z.2)
  have hSmall : cI*A < 1 := by
    have h : A/(2*(1+A)) < 1 := (div_lt_one hDen).mpr (by linarith)
    dsimp only [cI]
    convert h using 1;ring
  refine ⟨cI,hCI,?_⟩
  intro t ht
  have hScale : ∀ z,1+t*amplitude p0 (fun z => φ z.2) z ≠ 0 := by
    intro z hn
    have hProd : |t*amplitude p0 (fun z => φ z.2) z| ≤ cI*A := by
      rw [abs_mul]
      exact mul_le_mul ht (hBound z) (abs_nonneg _) hCI.le
    have hLt := hProd.trans_lt hSmall
    have hEq : t*amplitude p0 (fun z => φ z.2) z= -1 := by linarith
    rw [hEq] at hLt
    norm_num at hLt
  exact ⟨fun z => congrFun (gamma_invariant p0 q (fun z => φ z.2) t hScale) z,
    fun z => congrFun (alpha_invariant τ p0 q (detector τ φ p0) t) z⟩

/-- Assume [`phat` represents the density of `P` relative to `(continuousReference μX)`](hyp:hp); [`phat` lies almost everywhere between `l` and `u` under the continuous reference based on `μX`, with `l` positive and no greater than `u`](hyp:hb); [`r` is positive](hyp:hr); [`τ` is a C1 bijection of the closed unit interval with absolute derivative between the positive lower bound `lower` and `upper`](hyp:hτ); [`τ` differs from the identity at some point of the closed unit interval](hyp:hNot); [the raw policy auxiliary has strictly positive L2 norm under the actual training marginal (`Assumptions.ApeAlphaNonzero P phat τ (policyInverse τ)`)](hyp:hNonzero). Then [All original main-direction requirements hold for one actual five-direction tuple on the tested bounded presentation and full original law model](goal). -/
lemma full_original_main_directions {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P phat)
    (l u r : ℝ) (hb : Assumptions.ApeAnchorBounded μX phat l u) (hr : 0 < r)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (hNot : Assumptions.ApePolicyNonidentity τ)
    (hNonzero : Assumptions.ApeAlphaNonzero P phat τ (policyInverse τ)) :
    let pSel := presentation μX P phat l u
    let qSel := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let model := noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l/2) (2*u))
    let χ := fun R (_S : ProbabilityMeasure (X × ℝ)) => Definitions.ApeTarget μX R τ
    Assumptions.MainDirectionsWith μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u)
      model P (trainingMarginal P) pSel qSel (pSel P) (qSel (trainingMarginal P))
      (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX))
      (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)) χ continuousGammaSlice (apeAlphaSlice τ) true false := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  dsimp only
  simp only [presentation_anchor]
  let p0 := clipDensity l u phat
  let q0 := applicationDensity (μX.prod intervalReference) (fun _ => True) (trainingMarginal P)
  let model := noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l/2) (2*u))
  obtain ⟨φ,B,hB,hC,_hCompact,hMean,hφB,hMixed⟩ := original_policy_mixed_curvature_witness μX P phat hp l u r hb hr hτ hNot
  let d0 := proportionalDirection p0 (amplitude p0 (fun z => φ z.2))
  let d1 := meanDirection p0 (amplitude p0 (detector τ φ p0))
  let dc := meanDirection p0 (masked_slope τ p0)
  have hM := ApeBoundedApplication.PopulationTransport.continuous_mass_represents μX P phat hp
  have hq : RepresentsDensity (μX.prod intervalReference) (trainingMarginal P) q0 :=
    ApplicationDensityComponents.application_density_represents _ _ _ _ hM
  obtain ⟨ct0,hct0,hMain,hTwo⟩ := actual_pair_main_directions_at μX P phat q0 hp hq l u r hb hr hτ
    φ hC.continuous.measurable B hB.le hφB hMean
  obtain ⟨cI,hCI,hInv⟩ := pair_invariant_window μX phat q0 l u hb τ φ B hB.le hφB
  let ct := min ct0 cI
  have hct : 0 < ct := lt_min hct0 hCI
  have hMainSmall : Assumptions.MainDirectionsAt μX intervalReference (Measure.count : Measure Bool) model P (trainingMarginal P)
      (presentation μX P phat l u) (applicationDensity (μX.prod intervalReference) (fun _ => True))
      (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX))
      (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)) d0 d1 d1 d0 ct := ⟨hct,hMain.2⟩
  have hInvSmall : Assumptions.InvariantDirections p0 q0 continuousGammaSlice (apeAlphaSlice τ) d0 d1 ct := by
    intro t ht
    exact hInv t (ht.trans (min_le_right _ _))
  have hTwoSmall : Assumptions.TwoStepFeasibility μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u)
      model P (trainingMarginal P) p0 q0 d0 d1 d1 d0 ct := by
    intro ψ hψ hψB
    have hT := hTwo ψ hψ hψB
    constructor
    · intro h0 h1 s t hs ht
      exact hT.1 h0 h1 s t (hs.trans (min_le_left _ _)) (ht.trans (min_le_left _ _))
    · intro h1 h0 s t hs ht
      exact hT.2 h1 h0 s t (hs.trans (min_le_left _ _)) (ht.trans (min_le_left _ _))
  have hParam := (original_parametric_direction_at μX P phat hp l u r hb hr hτ hNonzero).2.2
  have hPairMod := actual_policy_pair_two_step μX P phat q0 hp hq l u r hb hr hτ φ hC.continuous.measurable B hB.le hφB
  obtain ⟨_ctPair,_hctPair,_hTwoPair,hMod0,hMod1⟩ := hPairMod
  have hModC := (masked_parametric_regular_feasibility μX P phat q0 hp hq l u r hb hr hτ).2.2.1
  have hAllMod : Assumptions.MainModulation μX intervalReference (Measure.count : Measure Bool) model P (trainingMarginal P)
      d0 d1 d1 d0 dc := by
    intro d hd
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact hMod0
    · exact hMod1
    · exact hMod1
    · exact hMod0
    · exact hModC
  refine ⟨d0,d1,d1,d0,dc,ct,hMainSmall,hInvSmall,hTwoSmall,hMixed,hParam,?_,?_⟩
  · intro _hTrue
    exact hAllMod
  · intro hFalse
    cases hFalse

end Papers.GeneralFunctional.ApeBoundedApplication.MainDirections

namespace Papers.GeneralFunctional.ApeBoundedApplication.Application
open ApeBoundedApplication.BoundedPresentation ApeBoundedApplication.MainDirections ApeBoundedApplication.Target

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) P phat`](hyp:hp), and [a positive ordered density box holding almost everywhere for the anchor presentation (`Assumptions.ApeAnchorBounded μX phat l u`)](hyp:hb), and [positivity `0 < r`](hyp:hr), and [a C1 bijection of the closed unit interval with positive lower and finite upper absolute derivative bounds (`Assumptions.ApePolicyRegularity τ lower upper`)](hyp:hτ), and [the policy differing from the identity at some point of the closed unit interval (`Assumptions.ApePolicyNonidentity τ`)](hyp:hNot), and [positive L2 norm of the actual raw APE auxiliary under the training marginal (`Assumptions.ApeAlphaNonzero P phat τ (policyInverse τ)`)](hyp:hNonzero). Then [Original APE source bounds and policy assumptions imply the complete bounded-presentation framework with constants above any floor](goal).

The conclusion in notation is `have pSel := ApeBoundedApplication.BoundedPresentation.presentation μX P phat l u; have qSel := applicationDensity (μX.prod intervalReference) fun x => True; have model := noShiftLocalModel (applicationLawClass (continuousReference μX) (fun x => True) phat r (l / 2) (2 * u)); have χ := fun R _S => Definitions.ApeTarget μX R τ; ApplicationFramework μX intervalReference Measure.count (continuousSliceClass l u) model P (trainingMarginal P) pSel qSel continuousGammaSlice (apeAlphaSlice τ) (apeLinearMap τ) binaryMeanScore χ false floor`. -/
lemma bounded_ape_application_framework {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P phat)
    (l u r : ℝ) (hb : Assumptions.ApeAnchorBounded μX phat l u) (hr : 0 < r)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (hNot : Assumptions.ApePolicyNonidentity τ)
    (hNonzero : Assumptions.ApeAlphaNonzero P phat τ (policyInverse τ)) (floor : ℝ) :
    let pSel := presentation μX P phat l u
    let qSel := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let model := noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l/2) (2*u))
    let χ := fun R (_S : ProbabilityMeasure (X × ℝ)) => Definitions.ApeTarget μX R τ
    ApplicationFramework μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u)
      model P (trainingMarginal P) pSel qSel continuousGammaSlice (apeAlphaSlice τ)
      (apeLinearMap τ) binaryMeanScore χ false floor := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  let : IsFiniteMeasure (continuousReference μX) := by unfold continuousReference;infer_instance
  dsimp only
  let pSel := presentation μX P phat l u
  let qSel := applicationDensity (μX.prod intervalReference) (fun _ => True)
  let model := noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l/2) (2*u))
  let nG := ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX)
  let nK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)
  have hG : IsDirectionNorm (continuousReference μX) nG := ReferenceDirectionNormComponents.gauge_isDirectionNorm _
  have hK : IsDirectionNorm (μX.prod intervalReference) nK := ReferenceDirectionNormComponents.gauge_isDirectionNorm _
  have hModG : ∀ (ψ : X → ℝ) (C : ℝ),Measurable ψ → (∀ x,|ψ x| ≤ C) →
      ∀ g : (X × ℝ) × Bool → ℝ,Integrable g (continuousReference μX) →
        nG ((continuousReference μX).withDensityᵥ (fun o => ψ o.1.1*g o)) ≤
          ENNReal.ofReal C*nG ((continuousReference μX).withDensityᵥ g) := by
    intro ψ C hψ hB g hg
    have hm : Measurable (fun o : (X × ℝ) × Bool => ψ o.1.1) := hψ.comp measurable_fst.fst
    exact ReferenceDirectionNormComponents.gauge_modulation _ (fun o => ψ o.1.1) g
      hm hg C (fun o => hB o.1.1)
  have hModK : ∀ (ψ : X → ℝ) (C : ℝ),Measurable ψ → (∀ x,|ψ x| ≤ C) →
      ∀ k : X × ℝ → ℝ,Integrable k (μX.prod intervalReference) →
        nK ((μX.prod intervalReference).withDensityᵥ (fun z => ψ z.1*k z)) ≤
          ENNReal.ofReal C*nK ((μX.prod intervalReference).withDensityᵥ k) := by
    intro ψ C hψ hB k hk
    have hm : Measurable (fun z : X × ℝ => ψ z.1) := hψ.comp measurable_fst
    exact ReferenceDirectionNormComponents.gauge_modulation _ (fun z => ψ z.1) k
      hm hk C (fun z => hB z.1)
  obtain ⟨hAdAll,hConv,hOwner,hSlice,hRiesz,hExp,hRep,hEq,hMom⟩ :=
    bounded_model_representations μX P phat hp l u r hb hτ
  have hLaw := ApeBoundedApplication.Riesz.anchor_in_original_laws μX P phat hp l u r hb
  have hAd := hAdAll (P,trainingMarginal P) ⟨hLaw,rfl⟩
  obtain ⟨d0,d1,e0,e1,dc,ct,hMain,hInv,hTwo,hCurv,hParam,hMod,hPure⟩ :=
    full_original_main_directions μX P phat hp l u r hb hr hτ hNot hNonzero
  obtain ⟨L1,L2,Lchi2,Lchi3,_hL1,_hL2,_hLchi2,_hLchi3,hFloor,hAnalytic⟩ :=
    ApeBoundedApplication.TargetHessian.bounded_model_analytic_regularity μX P phat hp l u hb hτ nG nK hG hK floor
  obtain ⟨hReg,hC2,hDer,hTaylor,hChange,hDDI,hTargetC2,hHess⟩ := hAnalytic r r ct hr hMain.1
  exact ⟨nG,nK,AteRieszComponents.referenceFunctionDomain (μX.prod intervalReference),slicePhi τ,
    r,ct,L1,L2,Lchi2,Lchi3,d0,d1,e0,e1,dc,hG,hK,hModG,hModK,hAd,hConv,hOwner,hSlice,hRiesz,hExp,hRep,
    hEq,hDDI,hFloor,hReg,hC2,hDer,hTaylor,hChange,hTargetC2,hHess,hMain,hInv,hTwo,hCurv,hParam,hMod rfl,hPure,hMom⟩

end Papers.GeneralFunctional.ApeBoundedApplication.Application

namespace Papers.GeneralFunctional.ApeBoundedApplication.TargetModelCongruence
/-- With [for every `PQ ∈ model`, the equality `χ PQ.1 PQ.2 = ψ PQ.1 PQ.2`](hyp:hEq); [strict positivity of `a`](hyp:ha); [strict positivity of `b`](hyp:hb); [actual probability-law pairs realizing the signed affine sums and admissible literal two-direction density presentations throughout the specified closed rectangle for `μ₁ μ₂ μW M model P Q p q d e a b`](hyp:hPresented), [The exact identity `targetSecondRaw μ₁ μ₂ μW P Q χ d e = targetSecondRaw μ₁ μ₂ μW P Q ψ d e` holds](goal). -/
lemma second_congr_on_presented {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (χ ψ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (hEq : ∀ PQ ∈ model,χ PQ.1 PQ.2=ψ PQ.1 PQ.2)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ) (d e : RawDirection (Z₁ × Z₂) W)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hPresented : PresentedRectangle μ₁ μ₂ μW M model P Q p q d e a b) :
    targetSecondRaw μ₁ μ₂ μW P Q χ d e=targetSecondRaw μ₁ μ₂ μW P Q ψ d e := by
  have heq : (fun s => deriv (fun t => χ
      (signedTwoParameterLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) s t)
      (signedTwoParameterLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) ((μ₁.prod μ₂).withDensityᵥ e.2) s t)) 0) =ᶠ[𝓝 0]
    (fun s => deriv (fun t => ψ
      (signedTwoParameterLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) s t)
      (signedTwoParameterLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) ((μ₁.prod μ₂).withDensityᵥ e.2) s t)) 0) := by
    filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with s hs
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds (show -b < (0 : ℝ) by linarith) hb] with t ht
    have hAd := Case1GapComponents.rectangle_actual_admissible μ₁ μ₂ μW M model P Q p q d e a b s t hPresented
      (abs_lt.mpr hs).le (abs_lt.mpr ht).le
    exact hEq _ hAd.1
  exact heq.deriv_eq


/-- With [for every `PQ ∈ model`, the equality `χ PQ.1 PQ.2 = ψ PQ.1 PQ.2`](hyp:hEq); [one positive two-sided radius realizing both signed affine probability-law paths in the model, with finite selected-density distances from the anchor for `((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) pSel qSel model P Q (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) ((μ₁.prod μ₂).withDensityᵥ d.2)`](hyp:hPath), [The exact identity `targetFirstRaw μ₁ μ₂ μW P Q χ d = targetFirstRaw μ₁ μ₂ μW P Q ψ d` holds](goal). -/
lemma first_congr_on_joint_path {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (χ ψ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (hEq : ∀ PQ ∈ model,χ PQ.1 PQ.2=ψ PQ.1 PQ.2)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (pSel : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (qSel : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W)
    (hPath : Assumptions.JointDirectionLocalPath ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) pSel qSel model P Q
      (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) ((μ₁.prod μ₂).withDensityᵥ d.2)) :
    targetFirstRaw μ₁ μ₂ μW P Q χ d=targetFirstRaw μ₁ μ₂ μW P Q ψ d := by
  obtain ⟨a,ha,hData⟩ := hPath
  have heq : (fun t => χ (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
      (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)) =ᶠ[𝓝 0]
    (fun t => ψ (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
      (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)) := by
    filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with t ht
    obtain ⟨R,S,hR,hS,hMember,_hDistP,_hDistQ⟩ := hData t (abs_lt.mpr ht).le
    have hPR : R=signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t :=
      Case1FeasibilityComponents.probability_eq_of_signed _ _ (hR.trans (signedPathLaw_realizes P _ t ⟨R,hR⟩).symm)
    have hSQ : S=signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t :=
      Case1FeasibilityComponents.probability_eq_of_signed _ _ (hS.trans (signedPathLaw_realizes Q _ t ⟨S,hS⟩).symm)
    rw [← hPR,← hSQ]
    exact hEq (R,S) hMember
  exact heq.deriv_eq

/-- Assume [the signed-measure norm functional `normG` of type `SignedMeasure ((Z₁ × Z₂) × W) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (Z₁ × Z₂) → ENNReal`](hyp:normK); [the pointwise identities or nonvanishing requirements `∀ PQ ∈ model, χ PQ.1 PQ.2 = ψ PQ.1 PQ.2`](hyp:hEq); [the target second derivative bounds and their change bounds (`Assumptions.TargetHessianBounds μ₁ μ₂ μW M model phat qhat normG normK ψ r ct L2 L3`)](hyp:hBounds). Then [The target Hessian bound transfers to the target in the conclusion](goal).

In notation: `Assumptions.TargetHessianBounds μ₁ μ₂ μW M model phat qhat normG normK χ r ct L2 L3`. -/
lemma hessian_bounds_congr {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (r ct L2 L3 : ℝ) (χ ψ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (hEq : ∀ PQ ∈ model,χ PQ.1 PQ.2=ψ PQ.1 PQ.2)
    (hBounds : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model phat qhat normG normK ψ r ct L2 L3) :
    Assumptions.TargetHessianBounds μ₁ μ₂ μW M model phat qhat normG normK χ r ct L2 L3 := by
  intro P Q p q hBase
  have h := hBounds P Q p q hBase
  constructor
  · intro d e hd he hRect
    rw [DsTargetHessianComponents.target_second_congr_on_rectangle μ₁ μ₂ μW M model phat qhat r χ ψ hEq P Q p q d e hRect]
    exact h.1 d e hd he hRect
  · intro d d0 d1 a t hPath hd0 hd1 hRect
    dsimp only
    intro hEndRect
    have hBaseEq := DsTargetHessianComponents.target_second_congr_on_rectangle μ₁ μ₂ μW M model phat qhat r χ ψ hEq P Q p q d0 d1 hRect
    have hEndEq := DsTargetHessianComponents.target_second_congr_on_rectangle μ₁ μ₂ μW M model phat qhat r χ ψ hEq
      (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t) (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)
      (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) d0 d1 hEndRect
    rw [hEndEq,hBaseEq]
    exact h.2 d d0 d1 a t hPath hd0 hd1 hRect hEndRect

/-- Assume [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [the quantified identities and implications `∀ PQ ∈ model,χ PQ.1 PQ.2=ψ PQ.1 PQ.2`](hyp:hEq), and [positivity of ct and finite raw size plus joint-perturbation feasibility for each of the four designated main directions](hyp:hAt), and [presented rectangles for both designated pairs under every unit-bounded measurable modulation that centers both members of the pair (`Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model P Q phat qhat d0 d1 e0 e1 ct`)](hyp:hTwo), and [nonzero actual target mixed derivatives for both designated direction pairs (`Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW P Q ψ d0 d1 e0 e1`)](hyp:hCurv), and [finiteness and feasibility of the fixed fifth direction and a nonzero first derivative of the actual target (`Assumptions.ParametricDirectionAt μ₁ μ₂ μW model P Q pSel qSel normG normK ψ dc`)](hyp:hParam). Then [Changing to the specified target functional preserves nonzero mixed curvature and the parametric-direction property](goal).

The conclusion in notation is `Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW P Q χ d0 d1 e0 e1 ∧ Assumptions.ParametricDirectionAt μ₁ μ₂ μW model P Q pSel qSel normG normK χ dc`. -/
lemma main_target_atoms_congr {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (pSel : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ) (qSel : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (d0 d1 e0 e1 dc : RawDirection (Z₁ × Z₂) W) (ct : ℝ)
    (χ ψ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (hEq : ∀ PQ ∈ model,χ PQ.1 PQ.2=ψ PQ.1 PQ.2)
    (hAt : Assumptions.MainDirectionsAt μ₁ μ₂ μW model P Q pSel qSel normG normK d0 d1 e0 e1 ct)
    (hTwo : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model P Q phat qhat d0 d1 e0 e1 ct)
    (hCurv : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW P Q ψ d0 d1 e0 e1)
    (hParam : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model P Q pSel qSel normG normK ψ dc) :
    Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW P Q χ d0 d1 e0 e1 ∧
    Assumptions.ParametricDirectionAt μ₁ μ₂ μW model P Q pSel qSel normG normK χ dc := by
  have hCenter : ∀ d ∈ ({d0,d1,e0,e1} : Set (RawDirection (Z₁ × Z₂) W)),RawCentered μ₁ μ₂ μW d := by
    intro d hd
    have hD := (hAt.2 d hd).2.density
    exact ⟨hD.1,hD.2.1⟩
  have hOne (d : RawDirection (Z₁ × Z₂) W) : modulateRaw (fun _ : Z₁ => (1 : ℝ)) d=d := by
    apply Prod.ext <;> funext z <;> simp only [modulateRaw,one_mul]
  have hRects := hTwo (fun _ => 1) measurable_const (fun _ => by norm_num)
  simp only [hOne] at hRects
  have hRectD := hRects.1 (hCenter d0 (by simp)) (hCenter d1 (by simp))
  have hRectE := hRects.2 (hCenter e0 (by simp)) (hCenter e1 (by simp))
  have hEqD := second_congr_on_presented μ₁ μ₂ μW M model χ ψ hEq P Q phat qhat d0 d1 ct ct hAt.1 hAt.1 hRectD
  have hEqE := second_congr_on_presented μ₁ μ₂ μW M model χ ψ hEq P Q phat qhat e0 e1 ct ct hAt.1 hAt.1 hRectE
  have hEqFirst := first_congr_on_joint_path μ₁ μ₂ μW model χ ψ hEq P Q pSel qSel dc hParam.2.1.path
  refine ⟨⟨?_,?_⟩,hParam.1,hParam.2.1,?_⟩
  · rw [hEqD]
    exact hCurv.1
  · rw [hEqE]
    exact hCurv.2
  · rw [hEqFirst]
    exact hParam.2.2

/-- With [for every `PQ ∈ model`, `χ PQ.1 PQ.2` equals `ψ PQ.1 PQ.2`](hyp:hEq); [one common choice of direction-size functions, dense moment domain, slice integrand, positive neighborhood and path radii, positive derivative constants with the first two at least the specified floor, four finite feasible directions and one parametric direction; these satisfy norm and modulation laws, anchor admissibility, convex integrable slices, compatible measurable L2 nuisance versions, conditional slice dependence, actual Riesz and score equations, all moment and ordered cross-score integrability, equality of the target with the moment functional on every model law pair, target slice representation, differentiated integrable slice envelopes, nuisance first/second derivative bounds and Taylor/change bounds, target derivatives and Hessian bounds, pointwise invariant directions, two-step rectangles, nonzero mixed and parametric derivatives and centered modulation closure for the supplied target ψ, with no required pure diagonal curvature](hyp:hFrame), [The same model and anchor satisfy the application framework with target χ in place of ψ: the same norm, domain, slice, nuisance, derivative, feasibility, modulation, curvature and score components can be used, and no pure diagonal curvature is required](goal). -/
lemma framework_false_congr_on_model {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ) (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ) (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (m1 : Z₁ × Z₂ → (Z₁ × Z₂ → ℝ) → ℝ) (ρ : ((Z₁ × Z₂) × W) → ℝ → ℝ)
    (χ ψ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ) (floor : ℝ)
    (hEq : ∀ PQ ∈ model,χ PQ.1 PQ.2=ψ PQ.1 PQ.2)
    (hFrame : ApplicationFramework μ₁ μ₂ μW M model P Q p q valueγ valueα m1 ρ ψ false floor) :
    ApplicationFramework μ₁ μ₂ μW M model P Q p q valueγ valueα m1 ρ χ false floor := by
  obtain ⟨normG,normK,domain,Φ,r,ct,L1,L2,Lchi2,Lchi3,d0,d1,e0,e1,dc,
    hG,hK,hModG,hModK,hAnchor,hConv,hOwner,hSlice,hRiesz,hInt,hRep,hChiEq,hDom,hFloor,hNeigh,
    hC2,hDeriv,hTaylor,hChange,hTargetC2,hHessian,hAt,hInv,hTwo,hCurv,hParam,hMod,_hPure,hScore⟩ := hFrame
  have hMain := main_target_atoms_congr μ₁ μ₂ μW M model P Q p q (p P) (q Q) normG normK d0 d1 e0 e1 dc ct χ ψ hEq hAt hTwo hCurv hParam
  have hTC2 := DsTargetRegularityComponents.target_C2_congr_on_model μ₁ μ₂ μW M model (p P) (q Q) normG normK r χ ψ hEq hTargetC2
  have hHess := hessian_bounds_congr μ₁ μ₂ μW M model (p P) (q Q) normG normK r ct Lchi2 Lchi3 χ ψ hEq hHessian
  refine ⟨normG,normK,domain,Φ,r,ct,L1,L2,Lchi2,Lchi3,d0,d1,e0,e1,dc,
    hG,hK,hModG,hModK,hAnchor,hConv,hOwner,hSlice,hRiesz,hInt,hRep,?_,hDom,hFloor,hNeigh,
    hC2,hDeriv,hTaylor,hChange,hTC2,hHess,hAt,hInv,hTwo,hMain.1,hMain.2,hMod,?_,hScore⟩
  · intro RS hRS
    exact (hEq RS hRS).trans (hChiEq RS hRS)
  · intro hFalse
    cases hFalse

end Papers.GeneralFunctional.ApeBoundedApplication.TargetModelCongruence

namespace Papers.GeneralFunctional.ApeBoundedApplication.Rate
open ApeBoundedApplication.Application ApeBoundedApplication.BoundedPresentation ApeBoundedApplication.PopulationTransport ApeBoundedApplication.Riesz ApeBoundedApplication.Target

/-- Assume [the numerical bounds `0 < ξ ∧ ξ < 1`](hyp:hξ); [the pointwise identities or nonvanishing requirements `∀ RS ∈ model, χ RS.1 RS.2 = ψ RS.1 RS.2`](hyp:hEq); [the eventual fitted-class minimax lower rate for every allowed nuisance-radius sequence (`ConcreteLowerRate ψ γ α model P Q ξ cmin hξ quadratic`)](hyp:hRate). Then [Agreement of targets throughout the model transfers the concrete lower rate to the target in the conclusion](goal).

In notation: `ConcreteLowerRate χ γ α model P Q ξ cmin hξ quadratic`. -/
lemma concrete_rate_congr_on_model {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ) (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z) (ξ cmin : ℝ) (hξ : 0 < ξ ∧ ξ < 1) (quadratic : Bool)
    (χ ψ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (hEq : ∀ RS ∈ model,χ RS.1 RS.2=ψ RS.1 RS.2)
    (hRate : ConcreteLowerRate ψ γ α model P Q ξ cmin hξ quadratic) :
    ConcreteLowerRate χ γ α model P Q ξ cmin hξ quadratic := by
  obtain ⟨C,hC,hLarge⟩ := hRate
  refine ⟨C,hC,?_⟩
  intro εγ εα hRegime
  obtain ⟨N,hN⟩ := hLarge εγ εα hRegime
  refine ⟨N,?_⟩
  intro n hn hpos
  have h := hN n hn hpos
  have hRisk := AttRateTransportComponents.cs_minimax_congr_on_class χ ψ n hpos ξ hξ
    (fittedUncertaintyClass model γ α (γ P) (α P Q) (εγ n) (εα n)) (fun RS hRS => hEq RS hRS.1)
  simpa only [csRiskAt,dif_pos hpos,hRisk] using h


/-- Assume [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hp), and [a positive ordered density box holding almost everywhere for the anchor presentation (`Assumptions.ApeAnchorBounded μX phat l u`)](hyp:hb), and [positivity `0 < r`](hyp:hr), and [a C1 bijection of the closed unit interval with positive lower and finite upper absolute derivative bounds (`Assumptions.ApePolicyRegularity τ lower upper`)](hyp:hτ), and [the policy differing from the identity at some point of the closed unit interval (`Assumptions.ApePolicyNonidentity τ`)](hyp:hNot), and [positive L2 norm of the actual raw APE auxiliary under the training marginal (`Assumptions.ApeAlphaNonzero Phat phat τ (policyInverse τ)`)](hyp:hNonzero). Then [The complete same-model framework also holds for the population-integral target used by the generic lower-bound theorem](goal).

The conclusion in notation is `have p := ApeBoundedApplication.BoundedPresentation.presentation μX Phat phat l u; have q := applicationDensity (μX.prod intervalReference) fun x => True; have model := noShiftLocalModel (applicationLawClass (continuousReference μX) (fun x => True) phat r (l / 2) (2 * u)); have γ := fun R => Definitions.selectedGamma continuousGammaSlice (p R); ApplicationFramework μX intervalReference Measure.count (continuousSliceClass l u) model Phat (trainingMarginal Phat) p q continuousGammaSlice (apeAlphaSlice τ) (apeLinearMap τ) binaryMeanScore (Definitions.CsTargetFunctional (apeLinearMap τ) γ) false floor`. -/
lemma integral_framework {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (l u r : ℝ) (hb : Assumptions.ApeAnchorBounded μX phat l u) (hr : 0 < r)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (hNot : Assumptions.ApePolicyNonidentity τ)
    (hNonzero : Assumptions.ApeAlphaNonzero Phat phat τ (policyInverse τ)) (floor : ℝ) :
    let p := presentation μX Phat phat l u
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let model := noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l/2) (2*u))
    let γ := fun R => Definitions.selectedGamma continuousGammaSlice (p R)
    ApplicationFramework μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u)
      model Phat (trainingMarginal Phat) p q continuousGammaSlice (apeAlphaSlice τ) (apeLinearMap τ) binaryMeanScore
      (Definitions.CsTargetFunctional (apeLinearMap τ) γ) false floor := by
  have hFrame := bounded_ape_application_framework μX Phat phat hp l u r hb hr hτ hNot hNonzero floor
  obtain ⟨_,_,_,_,_,_,_,hEq,_⟩ := bounded_model_representations μX Phat phat hp l u r hb hτ
  exact ApeBoundedApplication.TargetModelCongruence.framework_false_congr_on_model μX intervalReference (Measure.count : Measure Bool)
    (continuousSliceClass l u) _ Phat (trainingMarginal Phat) _ _ continuousGammaSlice (apeAlphaSlice τ)
    (apeLinearMap τ) binaryMeanScore _ _ floor (fun PQ hPQ => (hEq PQ hPQ).symm) hFrame

/-- With [`phat` representing the density of `Phat` relative to `(continuousReference μX)`](hyp:hp); [a positive ordered pair of bounds containing the anchor density almost everywhere for `μX phat l u`](hyp:hb); [strict positivity of `r`](hyp:hr); [a C1 bijection of the unit interval onto itself with positive lower and finite upper absolute derivative bounds for `τ lower upper`](hyp:hτ); [a point in the closed unit interval moved by the policy for `τ`](hyp:hNot); [strict positivity of the actual policy auxiliary L2 norm under the training covariate marginal for `Phat phat τ (policyInverse τ)`](hyp:hNonzero); [a covariate measure admitting an order-ten nondegenerate family for `μX`](hyp:hNondeg); [radius l/2 and treatment-mass bounds from l to 2*(u+r) for every density within that radius of the anchor, almost everywhere under the covariate-dose reference for `μX (anchoredApplicationDensity (continuousReference μX) (fun x => True) Phat phat) Phat (l / 2) l u`](hyp:h_bk7); [the quantile level lying strictly between one half and one for `ξ`](hyp:hξ); [strict positivity of `cmin`](hyp:hFloor), [All original statistical assumptions give the full-model mixed-bias lower rate for the same bounded selector and integral target](goal). -/
lemma integral_lower_rate {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (l u r : ℝ) (hb : Assumptions.ApeAnchorBounded μX phat l u) (hr : 0 < r)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (hNot : Assumptions.ApePolicyNonidentity τ)
    (hNonzero : Assumptions.ApeAlphaNonzero Phat phat τ (policyInverse τ))
    (hNondeg : Assumptions.ApeSlicingNondegeneracy μX)
    (h_bk7 : Assumptions.Bk7 μX (anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat) Phat (l/2) l u)
    (ξ cmin : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ) (hFloor : 0 < cmin) :
    let p := presentation μX Phat phat l u
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (p P) (q Q)
    let χ := Definitions.CsTargetFunctional (apeLinearMap τ) γ
    ConcreteLowerRate χ γ α (noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l/2) (2*u)))
      Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false := by
  classical
  let : IsProbabilityMeasure intervalReference := ⟨by simp [intervalReference,Real.volume_Icc]⟩
  let M := continuousSliceClass l u
  let ν := μX.prod intervalReference
  let μ := continuousReference μX
  let Qhat := trainingMarginal Phat
  let p := presentation μX Phat phat l u
  let q := applicationDensity ν (fun _ => True)
  let model := noShiftLocalModel (applicationLawClass μ (fun _ => True) phat r (l/2) (2*u))
  let coupling := fun R S => (R,S) ∈ model
  let γ := fun R => Definitions.selectedGamma continuousGammaSlice (p R)
  let α := fun R S => Definitions.selectedAlpha (apeAlphaSlice τ) (p R) (q S)
  let χ := Definitions.CsTargetFunctional (apeLinearMap τ) γ
  let νρ := fun R => conditionalScoreDerivative (Measure.count : Measure Bool) (p R) binaryMeanScore (γ R)
  let νm := fun R S z => -α R S z*νρ R z
  let γC := fun R => selectedFunctionClass ν (γ R)
  let αC := fun R S => selectedFunctionClass ν (α R S)
  let Γγ := fun (x : X) h => selectedFunctionClass intervalReference (continuousGammaSlice x h)
  let Γα := fun (x : X) h k => selectedFunctionClass intervalReference (apeAlphaSlice τ x h k)
  have hFrame := integral_framework μX Phat phat hp l u r hb hr hτ hNot hNonzero 0
  have hAdAll := presentation_admissible μX Phat phat hp l u r hb
  have hModelEq : feasibleModel μX intervalReference (Measure.count : Measure Bool) M p q coupling=model :=
    AteConcreteApplicationComponents.selected_feasible_model_eq μX intervalReference (Measure.count : Measure Bool) M model p q hAdAll
  obtain ⟨normG,normK,domain,Φ,rReg,ct,L1,L2,Lchi2,Lchi3,d0,d1,e0,e1,dc,
    hNG,hNK,hModG,hModK,hBase,hConv,hOwner,hSlice,hRiesz,hInt,hRep,_hChiEq,hDom,_hFloorFrame,hNeigh,
    hC2,hDeriv,hTaylor,hChange,hTC2,hHessian,hAt,hInv,hTwo,hCurv,hParam,hMod,hPure,hScore⟩ := hFrame
  have hDirections : Assumptions.MainDirectionsWith μX intervalReference (Measure.count : Measure Bool) M model Phat Qhat p q
      (p Phat) (q Qhat) normG normK χ continuousGammaSlice (apeAlphaSlice τ) true false :=
    ⟨d0,d1,e0,e1,dc,ct,hAt,hInv,hTwo,hCurv,hParam,fun _ => hMod,hPure⟩
  let old := anchoredApplicationDensity μ (fun _ => True) Phat phat
  have hOldAnchor : old Phat=phat := by simp [old,anchoredApplicationDensity]
  have hOldRep : RepresentsDensity μ Phat (old Phat) := by rw [hOldAnchor];exact hp
  have hOldDist : densityDistance μ (old Phat) (old Phat) ≤ ENNReal.ofReal (l/2) := by
    change eLpNorm (fun o => old Phat o-old Phat o) ⊤ μ ≤ _
    simp only [sub_self]
    change eLpNorm (0 : ((X × ℝ) × Bool) → ℝ) ⊤ μ ≤ _
    rw [eLpNorm_zero]
    exact bot_le
  have hQB := h_bk7.2 Phat hOldDist
  have hMarg := continuous_mass_represents μX Phat (old Phat) hOldRep
  have hQAE : q Qhat =ᵐ[ν] (fun z => continuousMass (old Phat) z.1 z.2) :=
    (ApplicationDensityComponents.density_rn_toReal_ae ν Qhat _ hBase.2.2.1).symm.trans
      (ApplicationDensityComponents.density_rn_toReal_ae ν Qhat _ hMarg)
  have hDensity : Assumptions.DensityBounded μ ν Phat Qhat (p Phat) (q Qhat) := by
    refine ⟨l/2,4*u,hBase.2.1,hBase.2.2.1,half_pos hb.1,(by linarith [hb.1,hb.2.1]),?_,?_⟩
    · exact (ae_of_all _ (presentation_bounds μX Phat phat l u hb.1 hb.2.1 Phat)).mono fun o ho =>
        ⟨ho.1,by linarith [ho.2,hb.1,hb.2.1]⟩
    · filter_upwards [hQAE,hQB] with z hz hzb
      rw [hz]
      exact ⟨by linarith [hzb.1,hb.1],by linarith [hzb.2,hb.2.1,hb.1]⟩
  have hNontrivial : Assumptions.CondSpaceNontrivial μX := by
    simpa only [Assumptions.CondSpaceNontrivial,Definitions.NondegeneracyIndex] using Classical.choice hNondeg
  obtain ⟨_δ,_hδ,C,hC,hRate⟩ := MainMixedBias
    (μ₁ := μX) (μ₂ := intervalReference) (μW := (Measure.count : Measure Bool))
    (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat)
    (normG := normG) (normK := normK) (m₁ := (apeLinearMap τ)) (ρ := binaryMeanScore)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γC) (αClass := αC)
    (Γγ := Γγ) (Γα := Γα) (valueγ := continuousGammaSlice) (valueα := (apeAlphaSlice τ))
    (Φ := Φ) (r := rReg) (ct := ct) (L₁ := L1) (L₂ := L2) (Lχ₂ := Lchi2) (Lχ₃ := Lchi3)
    (cmin := cmin) (ξ := ξ)
    (h_anchor := by simpa only [hModelEq] using hBase)
    (h_normG := hNG) (h_normK := hNK) (h_normModG := hModG) (h_normModK := hModK)
    (h_density := hDensity) (h_nontrivial := hNontrivial) (h_convex := hConv)
    (h_slice := by simpa only [hModelEq] using hSlice)
    (h_riesz := by simpa only [hModelEq] using hRiesz)
    (h_integrable := by simpa only [hModelEq] using hInt)
    (h_representation := by simpa only [hModelEq] using hRep)
    (h_dominated := by simpa only [hModelEq] using hDom)
    (h_neighborhood := hNeigh)
    (h_nuisanceC2 := by simpa only [hModelEq] using hC2)
    (h_nuisanceBounds := by simpa only [hModelEq] using hDeriv)
    (h_remainder := by simpa only [hModelEq] using hTaylor)
    (h_change := by simpa only [hModelEq] using hChange)
    (h_targetC2 := by simpa only [hModelEq] using hTC2)
    (h_hessian := by simpa only [hModelEq] using hHessian)
    (h_directions := by simpa only [hModelEq] using hDirections)
    (h_owner := by simpa only [hModelEq] using hOwner)
    (h_quantile := hξ) (h_floorConstant := hFloor)
    (h_affine := AteApplicationComponents.binary_score_affine)
    (h_score := by simpa only [hModelEq] using hScore)
  change ConcreteLowerRate χ γ α model Phat Qhat ξ cmin ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false
  refine ⟨C,hC,?_⟩
  intro εγ εα hRegime
  have hReg := AteConcreteApplicationComponents.example_regime_main_floor cmin εγ εα hRegime
  obtain ⟨N,hLarge⟩ := hRate εγ εα hReg.1 hReg.2
  refine ⟨N,?_⟩
  intro n hn hN
  have hBound := hLarge n hn hN
  simp only [hModelEq] at hBound
  change ENNReal.ofReal (C*((εγ n : ℝ)*(εα n : ℝ)+0+(Real.sqrt n)⁻¹)) ≤ _
  simpa only [add_zero,csRiskAt,dif_pos hN] using hBound

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hp), and [a positive ordered density box holding almost everywhere for the anchor presentation (`Assumptions.ApeAnchorBounded μX phat l u`)](hyp:hb), and [positivity `0 < r`](hyp:hr), and [a C1 bijection of the closed unit interval with positive lower and finite upper absolute derivative bounds (`Assumptions.ApePolicyRegularity τ lower upper`)](hyp:hτ), and [the policy differing from the identity at some point of the closed unit interval (`Assumptions.ApePolicyNonidentity τ`)](hyp:hNot), and [positive L2 norm of the actual raw APE auxiliary under the training marginal (`Assumptions.ApeAlphaNonzero Phat phat τ (policyInverse τ)`)](hyp:hNonzero), and [the covariate reference admitting the specified nondegeneracy structure with parameter ten (`Assumptions.ApeSlicingNondegeneracy μX`)](hyp:hNondeg), and [the radius identity r=l/2 together with raw training-marginal bounds l≤continuousMass≤2(u+r) almost everywhere for every selected density within distance r of the anchor](hyp:h_bk7), and [the confidence level strictly between one half and one (`Assumptions.ExamplesQuantileLevel ξ`)](hyp:hξ), and [positivity `0 < cmin`](hyp:hFloor). Then [The lower rate concerns the actual fixed APE target on the full original model with the tested bounded selector](goal).

The conclusion in notation is `have p := ApeBoundedApplication.BoundedPresentation.presentation μX Phat phat l u; have q := applicationDensity (μX.prod intervalReference) fun x => True; have γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P); have α := fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (p P) (q Q); have χ := fun P _Q => Definitions.ApeTarget μX P τ; ConcreteLowerRate χ γ α (noShiftLocalModel (applicationLawClass (continuousReference μX) (fun x => True) phat r (l / 2) (2 * u))) Phat (trainingMarginal Phat) ξ cmin ⋯ false`. -/
lemma actual_lower_rate_new_selector {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (l u r : ℝ) (hb : Assumptions.ApeAnchorBounded μX phat l u) (hr : 0 < r)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (hNot : Assumptions.ApePolicyNonidentity τ)
    (hNonzero : Assumptions.ApeAlphaNonzero Phat phat τ (policyInverse τ))
    (hNondeg : Assumptions.ApeSlicingNondegeneracy μX)
    (h_bk7 : Assumptions.Bk7 μX (anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat) Phat (l/2) l u)
    (ξ cmin : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ) (hFloor : 0 < cmin) :
    let p := presentation μX Phat phat l u
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.ApeTarget μX P τ
    ConcreteLowerRate χ γ α (noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l/2) (2*u)))
      Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false := by
  have hRate := integral_lower_rate μX Phat phat hp l u r hb hr hτ hNot hNonzero hNondeg h_bk7 ξ cmin hξ hFloor
  obtain ⟨_,_,_,_,_,_,_,hEq,_⟩ := bounded_model_representations μX Phat phat hp l u r hb hτ
  exact concrete_rate_congr_on_model _ _ _ Phat (trainingMarginal Phat) ξ cmin
    ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false _ _ hEq hRate


/-- Assume [`phat` represents the density of `Phat` relative to `(continuousReference μX)`](hyp:hp); [`phat` lies almost everywhere between `l` and `u` under the continuous reference based on `μX`, with `l` positive and no greater than `u`](hyp:hb); [`τ` is a C1 bijection of the closed unit interval with absolute derivative between the positive lower bound `lower` and `upper`](hyp:hτ); [the nonnegative radiuss `εγ εα`](hyp:εγ,εα). Then [Entire fitted classes remain identical even when both candidate nuisances and their anchor fit centers change density versions](goal). -/
lemma anchored_fitted_class_eq {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u r : ℝ)
    (hb : Assumptions.ApeAnchorBounded μX phat l u)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (εγ εα : ℝ≥0) :
    let old := anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat
    let new := presentation μX Phat phat l u
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γO := fun P => Definitions.selectedGamma continuousGammaSlice (old P)
    let αO := fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (old P) (q Q)
    let γN := fun P => Definitions.selectedGamma continuousGammaSlice (new P)
    let αN := fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (new P) (q Q)
    let model := noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l/2) (2*u))
    fittedUncertaintyClass model γO αO (γO Phat) (αO Phat (trainingMarginal Phat)) εγ εα =
      fittedUncertaintyClass model γN αN (γN Phat) (αN Phat (trainingMarginal Phat)) εγ εα := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  dsimp only
  let old := anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat
  let new := presentation μX Phat phat l u
  let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
  let γO := fun P => Definitions.selectedGamma continuousGammaSlice (old P)
  let αO := fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (old P) (q Q)
  let γN := fun P => Definitions.selectedGamma continuousGammaSlice (new P)
  let αN := fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (new P) (q Q)
  let model := noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l/2) (2*u))
  change fittedUncertaintyClass model γO αO (γO Phat) (αO Phat (trainingMarginal Phat)) εγ εα =
    fittedUncertaintyClass model γN αN (γN Phat) (αN Phat (trainingMarginal Phat)) εγ εα
  have hLaw := anchor_in_original_laws μX Phat phat hp l u r hb
  have hOldAnchorRep := (selected_candidate μX Phat phat hp l u r Phat hLaw).1
  have hNewAnchorRep := presentation_represents μX Phat phat hp l u r hb Phat hLaw
  have hOldAnchorM := nuisance_measurable (old Phat) (q (trainingMarginal Phat)) hOldAnchorRep.1 hτ
  have hNewAnchorM := nuisance_measurable (new Phat) (q (trainingMarginal Phat)) hNewAnchorRep.1 hτ
  have hAnchorE := old_new_nuisances_ae μX Phat phat hp l u r hb Phat hLaw
    (q (trainingMarginal Phat)) (q (trainingMarginal Phat)) hτ
  ext PQ
  by_cases hM : PQ ∈ model
  · have hOldRep := (selected_candidate μX Phat phat hp l u r PQ.1 hM.1).1
    have hNewRep := presentation_represents μX Phat phat hp l u r hb PQ.1 hM.1
    have hOldM := nuisance_measurable (old PQ.1) (q PQ.2) hOldRep.1 hτ
    have hNewM := nuisance_measurable (new PQ.1) (q PQ.2) hNewRep.1 hτ
    have hCandidateE := old_new_nuisances_ae μX Phat phat hp l u r hb PQ.1 hM.1 (q PQ.2) (q PQ.2) hτ
    have hMass := continuous_mass_represents μX PQ.1 (old PQ.1) hOldRep
    have hAC : (trainingMarginal PQ.1 : Measure (X × ℝ)) ≪ μX.prod intervalReference := by
      rw [← hMass.2.2]
      exact withDensity_absolutelyContinuous _ _
    have hEG : l2Error (trainingMarginal PQ.1 : Measure (X × ℝ)) (γO Phat) (γO PQ.1)=
        l2Error (trainingMarginal PQ.1 : Measure (X × ℝ)) (γN Phat) (γN PQ.1) := by
      apply eLpNorm_congr_ae
      exact (hAnchorE.1.filter_mono hAC.ae_le).sub (hCandidateE.1.filter_mono hAC.ae_le)
    have hEA : l2Error (trainingMarginal PQ.1 : Measure (X × ℝ)) (αO Phat (trainingMarginal Phat)) (αO PQ.1 PQ.2)=
        l2Error (trainingMarginal PQ.1 : Measure (X × ℝ)) (αN Phat (trainingMarginal Phat)) (αN PQ.1 PQ.2) := by
      apply eLpNorm_congr_ae
      exact (hAnchorE.2.filter_mono hAC.ae_le).sub (hCandidateE.2.filter_mono hAC.ae_le)
    dsimp only [γO,γN,αO,αN] at hEG hEA ⊢
    simp only [fittedUncertaintyClass,Set.mem_ofPred_eq,hM,hOldAnchorM.1,hOldAnchorM.2,hNewAnchorM.1,hNewAnchorM.2,
      hOldM.1,hOldM.2,hNewM.1,hNewM.2,hEG,hEA]
  · simp only [fittedUncertaintyClass,Set.mem_ofPred_eq,hM,false_and]

/-- With [`phat` representing the density of `Phat` relative to `(continuousReference μX)`](hyp:hp); [a positive ordered pair of bounds containing the anchor density almost everywhere for `μX phat l u`](hyp:hb); [strict positivity of `r`](hyp:hr); [a C1 bijection of the unit interval onto itself with positive lower and finite upper absolute derivative bounds for `τ lower upper`](hyp:hτ); [a point in the closed unit interval moved by the policy for `τ`](hyp:hNot); [strict positivity of the actual policy auxiliary L2 norm under the training covariate marginal for `Phat phat τ (policyInverse τ)`](hyp:hNonzero); [a covariate measure admitting an order-ten nondegenerate family for `μX`](hyp:hNondeg); [radius l/2 and treatment-mass bounds from l to 2*(u+r) for every density within that radius of the anchor, almost everywhere under the covariate-dose reference for `μX (anchoredApplicationDensity (continuousReference μX) (fun x => True) Phat phat) Phat (l / 2) l u`](hyp:h_bk7); [the quantile level lying strictly between one half and one for `ξ`](hyp:hξ); [strict positivity of `cmin`](hyp:hFloor), [The exact original APE statistical lower rate holds with the original selector and original anchor nuisance fits on the full original model](goal). -/
lemma actual_lower_rate_original_selector {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (l u r : ℝ) (hb : Assumptions.ApeAnchorBounded μX phat l u) (hr : 0 < r)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (hNot : Assumptions.ApePolicyNonidentity τ)
    (hNonzero : Assumptions.ApeAlphaNonzero Phat phat τ (policyInverse τ))
    (hNondeg : Assumptions.ApeSlicingNondegeneracy μX)
    (h_bk7 : Assumptions.Bk7 μX (anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat) Phat (l/2) l u)
    (ξ cmin : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ) (hFloor : 0 < cmin) :
    let p := anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.ApeTarget μX P τ
    ConcreteLowerRate χ γ α (noShiftLocalModel (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l/2) (2*u)))
      Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false := by
  obtain ⟨C,hC,hLarge⟩ := actual_lower_rate_new_selector μX Phat phat hp l u r hb hr hτ hNot hNonzero hNondeg h_bk7 ξ cmin hξ hFloor
  refine ⟨C,hC,?_⟩
  intro εγ εα hRegime
  obtain ⟨N,hN⟩ := hLarge εγ εα hRegime
  refine ⟨N,?_⟩
  intro n hn hpos
  have h := hN n hn hpos
  have hFit := anchored_fitted_class_eq μX Phat phat hp l u r hb hτ (εγ n) (εα n)
  dsimp only at hFit
  rw [← hFit] at h
  exact h

end Papers.GeneralFunctional.ApeBoundedApplication.Rate
