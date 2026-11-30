module

public import Papers.GeneralFunctional.Helpers.ConcreteModels
public import Papers.GeneralFunctional.WeakIntervalComponents
public import Papers.GeneralFunctional.ApplicationDensityComponents
public import Papers.GeneralFunctional.WeakDensityVersionComponents
public import Papers.GeneralFunctional.WeakSmoothComponents

/-!+# Measurable weak derivatives and presentation-independent targets

These are Stage-2 bridge obligations. The scalar operator uses countable
integral averages, so no independently chosen family of null-set versions
enters a statistical target. Smooth raw path evaluations keep their original
classical derivatives. The full weak uncertainty class is unchanged in scope.
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional

/-- For two real functions f and g, [their almost-everywhere equality under the interval reference](hyp:h) implies [exact equality of their fixed weakIntervalDerivative functions at every real argument](goal). The operator is built from interval integrals, so this includes arguments outside the unit interval. -/
lemma weakIntervalDerivative_congr_ae {f g : ℝ → ℝ}
    (h : f =ᵐ[intervalReference] g) :
    weakIntervalDerivative f = weakIntervalDerivative g := by
  have hind : (Set.Icc (0 : ℝ) 1).indicator f =ᵐ[volume]
      (Set.Icc (0 : ℝ) 1).indicator g := by
    have h' : ∀ᵐ x ∂volume, x ∈ Set.Icc (0 : ℝ) 1 → f x = g x :=
      (ae_restrict_iff' measurableSet_Icc).mp h
    filter_upwards [h'] with x hx
    by_cases hs : x ∈ Set.Icc (0 : ℝ) 1
    · simp [hs, hx hs]
    · simp [hs]
  have hi (a b : ℝ) :
      (∫ x in a..b, (Set.Icc (0 : ℝ) 1).indicator f x) =
        ∫ x in a..b, (Set.Icc (0 : ℝ) 1).indicator g x :=
    intervalIntegral.integral_congr_ae (hind.mono fun _ hx _ => hx)
  have happrox : weakIntervalDerivativeApprox f = weakIntervalDerivativeApprox g := by
    funext n t
    unfold weakIntervalDerivativeApprox
    simp_rw [hi]
  exact congrArg (fun A : ℕ → ℝ → ℝ => fun t =>
    (Filter.liminf (fun n : ℕ => (A n t : EReal)) atTop).toReal) happrox


/-- For real functions f and df, [the weak interval derivative property](hyp:h) implies [that the fixed weakIntervalDerivative of f equals df almost everywhere on the unit interval](goal). The proof derives an absolutely continuous representative; no classical derivative or uniform bound is an added premise. -/
lemma weakIntervalDerivative_ae_eq {f df : ℝ → ℝ}
    (h : HasWeakIntervalDerivative f df) :
    weakIntervalDerivative f =ᵐ[intervalReference] df := by
  obtain ⟨v, hv, hvAC, hvD⟩ := WeakIntervalComponents.weak_has_AC_representative h
  have hop : weakIntervalDerivative f = weakIntervalDerivative v := weakIntervalDerivative_congr_ae hv
  have hvC : ContinuousOn v (Set.Icc (0 : ℝ) 1) := by
    simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hvAC.continuousOn
  let g : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator v
  have hgi : Integrable g volume := (integrable_indicator_iff measurableSet_Icc).mpr hvC.integrableOn_Icc
  have hDg : ∀ᵐ t ∂volume, t ∈ Set.Ioo (0 : ℝ) 1 → HasDerivAt g (df t) t := by
    filter_upwards [hvD] with t ht
    intro htin
    have htIcc : t ∈ Set.uIcc (0 : ℝ) 1 := by
      simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using (Set.Ioo_subset_Icc_self htin)
    have hEq : g =ᶠ[𝓝 t] v := by
      filter_upwards [Ioo_mem_nhds htin.1 htin.2] with u hu
      exact Set.indicator_of_mem (Set.Ioo_subset_Icc_self hu) _
    exact (ht htIcc).congr_of_eventuallyEq hEq
  rw [hop]
  change weakIntervalDerivative v =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] df
  rw [← restrict_Ioo_eq_restrict_Icc]
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [hDg] with t ht
  intro htin
  have hlim : Tendsto (fun n => weakIntervalDerivativeApprox v n t) atTop (𝓝 (df t)) :=
    WeakIntervalComponents.symmetric_average_tendsto g hgi t (df t) (ht htin)
  have he : Tendsto (fun n => (weakIntervalDerivativeApprox v n t : EReal)) atTop (𝓝 (df t : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp hlim
  unfold weakIntervalDerivative
  rw [he.liminf_eq]
  exact EReal.toReal_coe (df t)


/-- For a parameter space X with its measurable structure and a raw function f on X × ℝ, [joint measurability on X times the closed unit interval](hyp:hf) implies [joint measurability of the fixed weak-derivative expression on X × ℝ](goal). No topology or standard Borel assumption is imposed on X, and no weak derivative existence is needed for this measurability result. -/
@[fun_prop]
lemma measurable_weakIntervalDerivative_with_param {X : Type*} [MeasurableSpace X]
    {f : X × ℝ → ℝ}
    (hf : Measurable (fun z : X × Set.Icc (0 : ℝ) 1 => f (z.1, z.2))) :
    Measurable (fun z : X × ℝ => weakIntervalDerivative (fun t => f (z.1, t)) z.2) := by
  unfold weakIntervalDerivative
  exact (Measurable.liminf (fun n => (WeakIntervalComponents.measurable_approx hf n).coe_real_ereal)).ereal_toReal

variable {X : Type*} [MeasurableSpace X]

set_option linter.unusedVariables false in
/-- For a [covariate probability reference](hyp:μX), an [EQD observation law](hyp:P), and a [raw density](hyp:p), fix [lower](hyp:l), [upper](hyp:u), [treatment derivative](hyp:CX), [first outcome derivative](hyp:CY₁), and [second outcome derivative](hyp:CY₂) parameters. Under [positive lower parameter](hyp:hl), [a density certificate for P](hyp:hp), and [the weak EQD domain condition](hyp:hw), [there exists a density of the same law with continuous outcome sections and the same weak-domain parameters](goal). This changes the presentation, not the probability law or weak candidate class. -/
lemma eqd_weak_continuous_presentation (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ : ℝ) (hl : 0 < l)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hw : EqdWeakDomain μX l u CX CY₁ CY₂ p) :
    ∃ p' : (X × ℝ) × ℝ → ℝ,
      RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p' ∧
      EqdContinuousSections p' ∧ EqdWeakDomain μX l u CX CY₁ CY₂ p' := by
  have : SigmaFinite intervalReference := by dsimp only [intervalReference]; infer_instance
  obtain ⟨dx, dy, dyy, hder, hbudget⟩ := hw
  obtain ⟨hdx, hdy, hdyy, hx, hy⟩ := hder
  have hbound : ∀ᵐ o ∂(μX.prod intervalReference).prod intervalReference, |dy o| ≤ 2 * |CY₁| := by
    filter_upwards [hbudget] with o ho
    exact ho.2.2.2.1.trans (mul_le_mul_of_nonneg_left (le_abs_self CY₁) (by norm_num))
  obtain ⟨p', hp'm, hp'c, heq⟩ := WeakDensityVersionComponents.measurable_continuous_version (μX.prod intervalReference) p dy hp.1 hdy
    (2 * |CY₁|) (by positivity) (hy.mono fun _ h => h.1) hbound
  refine ⟨p', ?_, hp'c, dx, dy, dyy, ?_, ?_⟩
  · refine ⟨hp'm, ?_, ?_⟩
    · filter_upwards [heq, hp.2.1] with o ho hn
      rw [ho]
      exact hn
    · exact (withDensity_congr_ae (heq.mono fun _ h => congrArg ENNReal.ofReal h)).trans hp.2.2
  · refine ⟨hdx, hdy, hdyy, ?_, ?_⟩
    · have hcur : ∀ᵐ x ∂μX, ∀ᵐ t ∂intervalReference, ∀ᵐ y ∂intervalReference,
          p' ((x,t),y) = p ((x,t),y) :=
        Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod heq)
      filter_upwards [hx, hcur] with x hweak hxy
      have hm : MeasurableSet {z : ℝ × ℝ | p' ((x,z.1),z.2) = p ((x,z.1),z.2)} := by
        apply measurableSet_eq_fun
        · exact hp'm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
        · exact hp.1.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
      have hswap := (Measure.ae_ae_comm hm).mp hxy
      filter_upwards [hweak, hswap] with y hweak heq
      exact WeakDensityVersionComponents.weak_congr hweak (show (fun t => p ((x,t),y)) =ᵐ[intervalReference]
        (fun t => p' ((x,t),y)) from (show (fun t => p' ((x,t),y)) =ᵐ[intervalReference]
          (fun t => p ((x,t),y)) from heq).symm) Filter.EventuallyEq.rfl
    · filter_upwards [hy, Measure.ae_ae_of_ae_prod heq] with z hweak heq
      exact ⟨WeakDensityVersionComponents.weak_congr hweak.1 (show (fun y => p (z,y)) =ᵐ[intervalReference]
        (fun y => p' (z,y)) from (show (fun y => p' (z,y)) =ᵐ[intervalReference]
          (fun y => p (z,y)) from heq).symm) Filter.EventuallyEq.rfl, hweak.2⟩
  · filter_upwards [hbudget, heq] with o hb he
    rw [he]
    exact hb

set_option linter.unusedVariables false in
/-- For a [covariate probability reference](hyp:μX), a [raw density](hyp:p), a [quantile argument](hyp:q), and a [weight](hyp:w), fix [lower](hyp:l), [upper](hyp:u), [treatment derivative](hyp:CX), [first outcome derivative](hyp:CY₁), and [second outcome derivative](hyp:CY₂) parameters and [weight](hyp:W) and [weight-derivative](hyp:CW) bounds. Given [density measurability](hyp:hp), [the smooth EQD domain](hyp:hs), [the smooth bounded-weight condition](hyp:hweight), and [joint weight measurability](hyp:hweight_meas), [the weak auxiliary formula equals the classical smooth formula almost everywhere](goal) under μX times the interval reference. This is a smooth-domain bridge, not classical regularity of every weak candidate. -/
lemma eqd_weak_alpha_eq_smooth (μX : Measure X) [IsProbabilityMeasure μX]
    (p : (X × ℝ) × ℝ → ℝ) (q : ℝ) (w : X × ℝ → ℝ)
    (l u CX CY₁ CY₂ : ℝ) (W CW : ℝ)
    (hp : Measurable p)
    (hs : EqdSmoothDomain l u CX CY₁ CY₂ p)
    (hweight : Assumptions.EqdWeightSmoothBounded w W CW)
    (hweight_meas : Assumptions.EqdWeightJointMeasurable w) :
    eqdWeakAlphaRaw p q w =ᵐ[μX.prod intervalReference] eqdAlphaRaw p q w := by
  have : SigmaFinite intervalReference := by dsimp only [intervalReference]; infer_instance
  have hi : ∀ᵐ t ∂intervalReference, t ∈ Set.Ioo (0 : ℝ) 1 := by
    change ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), t ∈ Set.Ioo (0 : ℝ) 1
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hz : ∀ᵐ z ∂μX.prod intervalReference, z.2 ∈ Set.Ioo (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).ae hi
  filter_upwards [hz] with z hz
  have hreg := WeakSmoothComponents.smooth_weighted_marginal p hp l u CX CY₁ CY₂ hs w W CW hweight z.1
  have hd := (hreg.2 z.2 hz).hasDerivAt
  have hop := WeakSmoothComponents.operator_at_interior hreg.1 hz hd
  have hwithin := hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one z.2 (Set.Ioo_subset_Icc_self hz))
  change weakIntervalDerivative (fun t => w (z.1,t) * eqdMarginal p (z.1,t)) z.2 / _ =
    derivWithin (fun t => w (z.1,t) * eqdMarginal p (z.1,t)) (Set.Icc 0 1) z.2 / _
  rw [hop, hwithin]

/-- For a [covariate reference](hyp:μX), [first](hyp:p) and [second](hyp:p') raw densities, a [quantile level](hyp:q) with [level strictly between zero and one](hyp:hq), and a [weight](hyp:w), assume [continuous outcome sections for p](hyp:hc) and [for p'](hyp:hc'). [Almost-everywhere equality of the densities under the full product reference](hyp:heq) implies [almost-everywhere equality of the weak auxiliary formulas](goal) under the covariate and treatment reference. The density presentations need not agree pointwise. -/
lemma eqd_weak_alpha_ae_of_density_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (p p' : (X × ℝ) × ℝ → ℝ) (q : ℝ) (hq : 0 < q ∧ q < 1)
    (w : X × ℝ → ℝ) (hc : EqdContinuousSections p) (hc' : EqdContinuousSections p')
    (heq : p =ᵐ[(μX.prod intervalReference).prod intervalReference] p') :
    eqdWeakAlphaRaw p q w =ᵐ[μX.prod intervalReference] eqdWeakAlphaRaw p' q w := by
  have : SigmaFinite intervalReference := by dsimp only [intervalReference]; infer_instance
  have hmarg := ApplicationDensityComponents.eqd_marginal_ae μX p p' heq
  have hweighted : (fun z : X × ℝ => w z * eqdMarginal p z) =ᵐ[μX.prod intervalReference]
      (fun z => w z * eqdMarginal p' z) := by
    filter_upwards [hmarg] with z hz
    rw [hz]
  have hnum : (fun z : X × ℝ => weakIntervalDerivative (fun t => w (z.1, t) * eqdMarginal p (z.1, t)) z.2) =ᵐ[μX.prod intervalReference]
      (fun z => weakIntervalDerivative (fun t => w (z.1, t) * eqdMarginal p' (z.1, t)) z.2) := by
    have hfunc : (fun x => weakIntervalDerivative (fun t => w (x, t) * eqdMarginal p (x, t))) =ᵐ[μX]
        (fun x => weakIntervalDerivative (fun t => w (x, t) * eqdMarginal p' (x, t))) := by
      filter_upwards [Measure.ae_ae_of_ae_prod hweighted] with x hx
      exact weakIntervalDerivative_congr_ae hx
    have hh := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae_eq hfunc
    filter_upwards [hh] with z hz
    exact congrFun hz z.2
  filter_upwards [hnum, ApplicationDensityComponents.eqd_denominator_ae μX p p' q hq hc hc' heq] with z hn hd
  exact congrArg₂ (fun a b : ℝ => a / b) hn hd

-- keep: Currently unused saved-checkpoint/API compatibility endpoint eqd_weak_nuisances_congr in WeakTargets; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
set_option linter.unusedVariables false in
/-- For a [covariate probability reference](hyp:μX), an [observation law](hyp:P), and [first](hyp:p) and [second](hyp:p') density presentations, fix [lower](hyp:l), [upper](hyp:u), [treatment derivative](hyp:CX), [first outcome derivative](hyp:CY₁), [second outcome derivative](hyp:CY₂), and [quantile](hyp:q) parameters. Let a [weight](hyp:w) have [weight](hyp:W) and [weight-derivative](hyp:CW) bounds. Assume [positive lower parameter](hyp:hl), [q strictly between zero and one](hyp:hq), [first](hyp:hp) and [second](hyp:hp') density certificates for P, [first](hyp:hs) and [second](hyp:hs') continuous outcome sections, [first](hyp:hweak) and [second](hyp:hweak') weak-domain conditions, [weight regularity](hyp:hweight), and [weight measurability](hyp:hweight_meas). [Both the raw quantiles and weak auxiliary formulas agree almost everywhere under P's actual covariate marginal](goal). The same candidate law is used for both versions. -/
lemma eqd_weak_nuisances_congr (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p p' : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (w : X × ℝ → ℝ) (W CW : ℝ)
    (hl : 0 < l) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hp' : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p')
    (hs : EqdContinuousSections p) (hs' : EqdContinuousSections p')
    (hweak : EqdWeakDomain μX l u CX CY₁ CY₂ p)
    (hweak' : EqdWeakDomain μX l u CX CY₁ CY₂ p')
    (hweight : Assumptions.EqdWeightSmoothBounded w W CW)
    (hweight_meas : Assumptions.EqdWeightJointMeasurable w) :
    (eqdQuantileRaw p q =ᵐ[(trainingMarginal P : Measure (X × ℝ))]
      eqdQuantileRaw p' q) ∧
    (eqdWeakAlphaRaw p q w =ᵐ[(trainingMarginal P : Measure (X × ℝ))]
      eqdWeakAlphaRaw p' q w) := by
  have : SigmaFinite intervalReference := by dsimp only [intervalReference]; infer_instance
  let μZ : Measure (X × ℝ) := μX.prod intervalReference
  let μ : Measure ((X × ℝ) × ℝ) := μZ.prod intervalReference
  have heq : p =ᵐ[μ] p' := (ApplicationDensityComponents.density_rn_toReal_ae μ P p hp).symm.trans
    (ApplicationDensityComponents.density_rn_toReal_ae μ P p' hp')
  have hac : (P : Measure ((X × ℝ) × ℝ)) ≪ μ := by
    rw [← hp.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hmarg : (trainingMarginal P : Measure (X × ℝ)) ≪ μZ := by
    change Measure.map Prod.fst (P : Measure ((X × ℝ) × ℝ)) ≪ μZ
    exact (hac.map measurable_fst).trans
      (Measure.quasiMeasurePreserving_fst (μ := μZ) (ν := intervalReference)).absolutelyContinuous
  exact ⟨hmarg.ae_eq (ApplicationDensityComponents.eqd_quantile_ae μX p p' q heq),
    hmarg.ae_eq (eqd_weak_alpha_ae_of_density_ae μX p p' q hq w hs hs' heq)⟩

set_option linter.unusedVariables false in
/-- For a [covariate probability reference](hyp:μX), a [WAD observation law](hyp:P), a [raw density](hyp:p), and a [weight](hyp:ω), fix [lower](hyp:l), [upper](hyp:u), and [derivative-budget](hyp:Cd) parameters. Given [positive lower parameter](hyp:hl), [the density certificate](hyp:hp), [the almost-everywhere density bounds](hyp:hb), [the weak WAD domain](hyp:hd), and [the weight condition](hyp:hω), [the fixed WAD target equals the actual P-integral of the interval integral of ω times the raw regression's fixed weak derivative](goal). The outer law remains the candidate P, and the inner measure remains interval Lebesgue measure. -/
lemma wadTarget_eq_raw (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (p : (X × ℝ) × Bool → ℝ)
    (ω : ℝ → ℝ) (l u Cd : ℝ) (hl : 0 < l)
    (hp : RepresentsDensity (continuousReference μX) P p)
    (hb : ∀ᵐ o ∂continuousReference μX, l ≤ p o ∧ p o ≤ u)
    (hd : WadWeakDomain μX Cd p) (hω : WadWeight ω) :
    Definitions.WadTarget μX P ω =
      ∫ o, (∫ t in (0 : ℝ)..1,
        ω t * weakIntervalDerivative (continuousRegression p o.1.1) t)
        ∂(P : Measure ((X × ℝ) × Bool)) := by
  have : SigmaFinite intervalReference := by dsimp only [intervalReference]; infer_instance
  let μ : Measure ((X × ℝ) × Bool) := (μX.prod intervalReference).prod (Measure.count : Measure Bool)
  let regular := fun q : (X × ℝ) × Bool → ℝ => ∀ᵐ x ∂μX,
    ∃ dg, HasWeakIntervalDerivative (continuousRegression q x) dg
  let q := applicationDensity μ regular P
  have hqp : q =ᵐ[μ] p := ApplicationDensityComponents.application_density_ae μ regular P p hp
  have hreg := ApplicationDensityComponents.continuous_regression_ae μX intervalReference q p hqp
  let I := fun (q : (X × ℝ) × Bool → ℝ) (x : X) =>
    ∫ t in (0 : ℝ)..1, ω t * weakIntervalDerivative (continuousRegression q x) t
  have hI : I q =ᵐ[μX] I p := by
    filter_upwards [hreg] with x hx
    have hop := weakIntervalDerivative_congr_ae hx
    exact congrArg (fun g : ℝ → ℝ => ∫ t in (0 : ℝ)..1, ω t * g t) hop
  have hRef : (fun o : (X × ℝ) × Bool => I q o.1.1) =ᵐ[μ] (fun o => I p o.1.1) := by
    exact ((Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).comp
      (Measure.quasiMeasurePreserving_fst (μ := μX.prod intervalReference) (ν := (Measure.count : Measure Bool)))).ae_eq hI
  have hac : (P : Measure ((X × ℝ) × Bool)) ≪ μ := by
    rw [← hp.2.2]
    exact withDensity_absolutelyContinuous _ _
  exact integral_congr_ae (hac.ae_eq hRef)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint eqdTarget_eq_raw in WeakTargets; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
set_option linter.unusedVariables false in
/-- For a [covariate probability reference](hyp:μX), an [EQD observation law](hyp:P), and a [raw density](hyp:p), fix [lower](hyp:l), [upper](hyp:u), [treatment derivative](hyp:CX), [first outcome derivative](hyp:CY₁), [second outcome derivative](hyp:CY₂), and [quantile](hyp:q) parameters. Let a [weight](hyp:w) have [weight](hyp:W) and [weight-derivative](hyp:CW) bounds. Assume [positive lower parameter](hyp:hl), [q strictly between zero and one](hyp:hq), [the density certificate](hyp:hp), [continuous outcome sections](hyp:hs), [the weak EQD domain](hyp:hd), [weight regularity](hyp:hweight), and [weight measurability](hyp:hweight_meas). Then [the fixed EQD target equals the actual P-integral of w times the fixed weak treatment derivative of the raw conditional quantile](goal). No pointwise law-density identity or classical twice differentiability of every weak candidate is assumed. -/
lemma eqdTarget_eq_raw (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (w : X × ℝ → ℝ) (W CW : ℝ)
    (hl : 0 < l) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hs : EqdContinuousSections p) (hd : EqdWeakDomain μX l u CX CY₁ CY₂ p)
    (hweight : Assumptions.EqdWeightSmoothBounded w W CW)
    (hweight_meas : Assumptions.EqdWeightJointMeasurable w) :
    Definitions.EqdTarget μX P q w =
      ∫ o, w o.1 * weakIntervalDerivative
        (fun t => eqdQuantileRaw p q (o.1.1, t)) o.1.2
        ∂(P : Measure ((X × ℝ) × ℝ)) := by
  have : SigmaFinite intervalReference := by dsimp only [intervalReference]; infer_instance
  let μZ : Measure (X × ℝ) := μX.prod intervalReference
  let μ : Measure ((X × ℝ) × ℝ) := μZ.prod intervalReference
  let d := applicationDensity μ EqdContinuousSections P
  have heq : d =ᵐ[μ] p := ApplicationDensityComponents.application_density_ae μ EqdContinuousSections P p hp
  have hγ := ApplicationDensityComponents.eqd_quantile_ae μX d p q heq
  have hfunc : (fun x => weakIntervalDerivative (fun t => eqdQuantileRaw d q (x, t))) =ᵐ[μX]
      (fun x => weakIntervalDerivative (fun t => eqdQuantileRaw p q (x, t))) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hγ] with x hx
    exact weakIntervalDerivative_congr_ae hx
  have hnum : (fun z : X × ℝ => w z * weakIntervalDerivative (fun t => eqdQuantileRaw d q (z.1, t)) z.2) =ᵐ[μZ]
      (fun z => w z * weakIntervalDerivative (fun t => eqdQuantileRaw p q (z.1, t)) z.2) := by
    have hh := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae_eq hfunc
    filter_upwards [hh] with z hz
    exact congrArg (fun v : ℝ => w z * v) (congrFun hz z.2)
  have hRef := (Measure.quasiMeasurePreserving_fst (μ := μZ) (ν := intervalReference)).ae_eq hnum
  have hac : (P : Measure ((X × ℝ) × ℝ)) ≪ μ := by
    rw [← hp.2.2]
    exact withDensity_absolutelyContinuous _ _
  exact integral_congr_ae (hac.ae_eq hRef)

end Papers.GeneralFunctional
