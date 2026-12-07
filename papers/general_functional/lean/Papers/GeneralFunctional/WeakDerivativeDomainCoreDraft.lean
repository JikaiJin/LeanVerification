module
public import Papers.GeneralFunctional.WadPresentationRepair
public import Papers.GeneralFunctional.EqdVerificationComponents
public import Papers.GeneralFunctional.EqdFeasibilityComponents
public import Papers.GeneralFunctional.RieszMomentComponents

/-!
Weighted weak integration by parts, genuine weak derivatives on the bounded EQD test domain, and the WAD source weak domain with the unchanged integrated extension.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.WeakDerivativeDomainCoreDraft

/-- For [g being a genuine weak derivative of f, with both interval-integrable and satisfying every compact smooth test identity](hyp:hf); [ω being a C1 probability-density weight on the unit interval with both endpoint values zero](hyp:hω), [The unit-interval integral of ω times f’s fixed weak-derivative version equals the integral of minus the within-interval derivative of ω times f. The conclusion requires a genuine weak derivative of f and does not require a classical derivative of f](goal). -/
lemma weighted_weak_ibp {f g ω : ℝ → ℝ}
    (hf : HasWeakIntervalDerivative f g) (hω : WadWeight ω) :
    (∫ t in (0 : ℝ)..1, ω t * weakIntervalDerivative f t) =
      ∫ t in (0 : ℝ)..1, -derivWithin ω (Icc 0 1) t * f t := by
  obtain ⟨v, hfv, hvAC, hvD⟩ := WeakIntervalComponents.weak_has_AC_representative hf
  have hωAC : AbsolutelyContinuousOnInterval ω 0 1 := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hω.1
  have hOp := weakIntervalDerivative_ae_eq hf
  have hLeft := ApplicationDensityComponents.interval_integral_eq_of_interval_ae
    ((EventuallyEq.rfl : ω =ᵐ[intervalReference] ω).fun_mul hOp) 1 (by norm_num)
  have hDer : (∫ t in (0 : ℝ)..1, ω t * deriv v t) =
      ∫ t in (0 : ℝ)..1, ω t * g t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hvD] with t ht
    intro htin
    rw [(ht (uIoc_subset_uIcc htin)).deriv]
  have hRight := ApplicationDensityComponents.interval_integral_eq_of_interval_ae
    ((WadAnchorComponents.deriv_eq_within_ae hω.1).fun_mul hfv.symm)
    1 (by norm_num)
  have hIBP : (∫ t in (0 : ℝ)..1, ω t * deriv v t) =
      -(∫ t in (0 : ℝ)..1, deriv ω t * v t) := by
    simpa only [hω.2.2.1, hω.2.2.2, zero_mul, sub_zero, zero_sub]
      using hωAC.integral_mul_deriv_eq_deriv_mul hvAC
  calc
    _ = ∫ t in (0 : ℝ)..1, ω t * g t := hLeft
    _ = ∫ t in (0 : ℝ)..1, ω t * deriv v t := hDer.symm
    _ = -(∫ t in (0 : ℝ)..1, deriv ω t * v t) := hIBP
    _ = -(∫ t in (0 : ℝ)..1, derivWithin ω (Icc 0 1) t * f t) :=
      congrArg Neg.neg hRight
    _ = _ := by
      rw [← intervalIntegral.integral_neg]
      congr 1
      funext t
      ring

/-- For [raw test function h](hyp:h); [h being measurable with differentiable treatment fibres and one uniform bound on both its values and within-interval derivatives on the physical interval](hyp:hh); [covariate x](hyp:x), [For this covariate fibre, the actual within-interval derivative of h is a genuine weak interval derivative of h; continuity of that derivative is not an added assumption](goal). -/
lemma boundedDose_has_weak {X : Type*} [MeasurableSpace X]
    (h : X × ℝ → ℝ) (hh : h ∈ EqdLawTestDomainDraft.boundedDoseDomain X) (x : X) :
    HasWeakIntervalDerivative (fun t => h (x,t))
      (fun t => derivWithin (fun v => h (x,v)) (Icc 0 1) t) := by
  have hD := EqdLawAuxiliaryMeasurableDraft.closed_interval_deriv_measurable
    h hh.1 (fun x t ht => hh.2.1 x t ht)
  obtain ⟨B, _hB, hBound⟩ := hh.2.2
  have hFI := EqdLawFibrePairingDraft.bounded_interval_integrable
    (fun t => h (x,t)) (hh.1.comp (measurable_const.prodMk measurable_id)) B
    (fun t ht => (hBound x t ht).1)
  have hDI := EqdLawFibrePairingDraft.bounded_interval_integrable
    (fun t => derivWithin (fun v => h (x,v)) (Icc 0 1) t)
    (hD.comp (measurable_const.prodMk measurable_id)) B
    (fun t ht => (hBound x t ht).2)
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp hFI,
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp hDI, ?_⟩
  intro φ hφ _hc hs
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hφ0 : φ 0 = 0 := by
    apply Function.notMem_support.mp
    intro hm
    exact (lt_irrefl (0 : ℝ)) (hs hm).1
  have hφend : φ 1 = 0 := by
    apply Function.notMem_support.mp
    intro hm
    exact (lt_irrefl (1 : ℝ)) (hs hm).2
  have hφI : IntervalIntegrable (deriv φ) volume (0 : ℝ) 1 :=
    (hφ1.continuous_deriv (by norm_num)).continuousOn.intervalIntegrable_of_Icc (by norm_num)
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (a := (0 : ℝ)) (b := 1) (u := fun t => h (x,t))
    (u' := fun t => derivWithin (fun v => h (x,v)) (Icc 0 1) t)
    (v := φ) (v' := deriv φ)
    (by
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := by
        simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
        (hh.2.1 x t ht').hasDerivWithinAt)
    (fun t _ht => (hφ1.differentiable (by norm_num) t).hasDerivAt.hasDerivWithinAt)
    hDI hφI
  simpa only [hφ0, hφend, mul_zero, sub_zero, zero_sub] using hIBP

/-- For [covariate reference measure μX](hyp:μX); [covariate set G](hyp:G); [weight function ω](hyp:ω); [fixed raw anchor function](hyp:anchor), [The raw domain consists exactly of measurable reference-L2 functions with integrable weighted fibres on G and one common scalar multiple of the anchor on all fibres outside G, which additionally admit a genuine weak treatment derivative on almost every covariate fibre. G need not be full-measure in this definition; density is a separate proved property under that hypothesis](goal). -/
def sourceDomain {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (G : Set X) (ω : ℝ → ℝ) (anchor : X × ℝ → ℝ) : Set (X × ℝ → ℝ) :=
  {f | f ∈ WadCommonDomainDraft.commonDomain μX G ω anchor ∧
    ∀ᵐ x ∂μX, ∃ df : ℝ → ℝ, HasWeakIntervalDerivative (fun t => f (x,t)) df}

/-- For [weight function ω](hyp:ω); [covariate-dose argument z](hyp:z); [raw function f](hyp:f), [The expression is the unit-interval integral of ω times the fixed weak derivative of the treatment section of f at covariate z.1. Genuine derivative and integrability properties are established on the source domain by subsequent results](goal). -/
noncomputable def weakWadMoment {X : Type*} (ω : ℝ → ℝ)
    (z : X × ℝ) (f : X × ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ω t * weakIntervalDerivative (fun v => f (z.1,v)) t

/-- For [covariate reference measure μX](hyp:μX); [covariate set G](hyp:G); [weight function ω](hyp:ω); [fixed raw anchor function](hyp:anchor), [The zero raw function belongs to this genuine weak source domain](goal). -/
lemma sourceDomain_zero {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (G : Set X) (ω : ℝ → ℝ) (anchor : X × ℝ → ℝ) :
    (0 : X × ℝ → ℝ) ∈ sourceDomain μX G ω anchor := by
  refine ⟨WadCommonDomainDraft.common_zero μX G ω anchor, ?_⟩
  apply ae_of_all
  intro x
  refine ⟨0, ?_⟩
  simpa using (WeakSmoothComponents.c1_has_weak
    (f := fun _ : ℝ => (0 : ℝ)) contDiffOn_const)

/-- For [covariate reference measure μX](hyp:μX); [covariate set G](hyp:G); [weight function ω](hyp:ω); [fixed raw anchor function and raw function f and raw function g](hyp:anchor,f,g); [f belonging to the exact raw domain in this statement](hyp:hf); [g belonging to that same exact raw domain](hyp:hg), [The pointwise sum f+g belongs to the same raw source domain](goal). -/
lemma sourceDomain_add {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (G : Set X) (ω : ℝ → ℝ) (anchor f g : X × ℝ → ℝ)
    (hf : f ∈ sourceDomain μX G ω anchor) (hg : g ∈ sourceDomain μX G ω anchor) :
    f + g ∈ sourceDomain μX G ω anchor := by
  refine ⟨WadCommonDomainDraft.common_add μX G ω anchor f g hf.1 hg.1, ?_⟩
  filter_upwards [hf.2, hg.2] with x hx hy
  obtain ⟨df, hdf⟩ := hx
  obtain ⟨dg, hdg⟩ := hy
  exact ⟨fun t => df t + dg t, EqdFeasibilityComponents.weak_add hdf hdg⟩

/-- For [covariate reference measure μX](hyp:μX); [covariate set G](hyp:G); [weight function ω](hyp:ω); [fixed raw anchor function and raw function f](hyp:anchor,f); [real multiplier a](hyp:a); [f belonging to the exact raw domain in this statement](hyp:hf), [The real scalar multiple a times f belongs to the same raw source domain](goal). -/
lemma sourceDomain_smul {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (G : Set X) (ω : ℝ → ℝ) (anchor f : X × ℝ → ℝ)
    (a : ℝ) (hf : f ∈ sourceDomain μX G ω anchor) :
    a • f ∈ sourceDomain μX G ω anchor := by
  refine ⟨WadCommonDomainDraft.common_smul μX G ω anchor a f hf.1, ?_⟩
  filter_upwards [hf.2] with x hx
  obtain ⟨df, hdf⟩ := hx
  exact ⟨fun t => a * df t, EqdFeasibilityComponents.weak_scale hdf a⟩

/-- For [probability covariate reference μX](hyp:μX); [covariate set G](hyp:G); [weight function ω](hyp:ω); [ω being a C1 probability-density weight on the unit interval with both endpoint values zero](hyp:hω); [fixed raw anchor function and raw function f](hyp:anchor,f); [f belonging to the exact raw domain in this statement](hyp:hf), [The genuine weighted weak-derivative moment equals the integration-by-parts moment wadLinearMap almost everywhere under the product covariate-dose reference](goal). -/
lemma source_moment_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (G : Set X) (ω : ℝ → ℝ) (hω : WadWeight ω) (anchor f : X × ℝ → ℝ)
    (hf : f ∈ sourceDomain μX G ω anchor) :
    (fun z => weakWadMoment ω z f) =ᵐ[μX.prod intervalReference]
      (fun z => wadLinearMap ω z f) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  have hx := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae hf.2
  filter_upwards [hx] with z hz
  obtain ⟨df, hdf⟩ := hz
  exact weighted_weak_ibp hdf hω

/-- For [probability covariate reference μX](hyp:μX); [covariate set G](hyp:G); [weight function ω](hyp:ω); [ω being a C1 probability-density weight on the unit interval with both endpoint values zero](hyp:hω); [fixed raw anchor function](hyp:anchor); [training probability law P](hyp:P); [target probability law Q](hyp:Q); [absolute continuity of Q with respect to the product covariate-dose reference](hyp:hQ); [bounded real linear functional L on the full population L2 space](hyp:L); [on the unchanged backend common domain, density of its L2 image, absolute integrability of every actual IBP target moment and agreement of that moment integral with the same bounded functional L on every represented L2 class](hyp:hL); [raw function f](hyp:f); [f belonging to the exact raw domain in this statement](hyp:hf); [f being square-integrable under the actual training covariate marginal](hyp:hfLp), [The genuine weighted weak moment of f is absolutely integrable under Q, and its target integral equals the exact existing bounded extension L evaluated at f’s training-marginal L2 class](goal). -/
-- @realizes \mathcal H(genuine source-domain moments are target-integrable and equal the same bounded extension L)
lemma source_extension_agreement {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (G : Set X) (ω : ℝ → ℝ) (hω : WadWeight ω) (anchor : X × ℝ → ℝ)
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (hQ : (Q : Measure (X × ℝ)) ≪ μX.prod intervalReference)
    (L : StrongDual ℝ (PopulationL2 P))
    (hL : RieszMomentComponents.IsTargetMomentExtension P Q (wadLinearMap ω)
      (WadCommonDomainDraft.commonDomain μX G ω anchor) L)
    (f : X × ℝ → ℝ) (hf : f ∈ sourceDomain μX G ω anchor)
    (hfLp : MemLp f 2 (trainingMarginal P : Measure (X × ℝ))) :
    Integrable (fun z => weakWadMoment ω z f) (Q : Measure (X × ℝ)) ∧
      L (hfLp.toLp f) = ∫ z, weakWadMoment ω z f ∂(Q : Measure (X × ℝ)) := by
  have hEq := (source_moment_ae μX G ω hω anchor f hf).filter_mono hQ.ae_le
  refine ⟨(hL.2.1 f hf.1).congr hEq.symm, ?_⟩
  exact (hL.2.2 f hf.1 hfLp).trans (integral_congr_ae hEq.symm)

/-- For [probability covariate reference μX](hyp:μX); [covariate set G](hyp:G); [G having full measure under μX](hyp:hG); [weight function ω](hyp:ω); [ω being a C1 probability-density weight on the unit interval with both endpoint values zero](hyp:hω); [raw joint input function p and original raw anchor joint density phat](hyp:p,phat); [measurability of the raw joint density p](hyp:hp); [local lower density parameter l and local upper density parameter u and treatment derivative budget Cd](hyp:l,u,Cd); [strict positivity of l](hyp:hl); [every binary density section of p on G being C1 with values between l/2 and 2*u and absolute treatment derivative at most 2*Cd](hyp:hSmooth); [p agreeing exactly with phat for every treatment and outcome on every covariate fibre outside G](hyp:hOutside), [The actual selected regression from p belongs to the genuine weak source domain with the selected regression from phat as anchor, preserving its original values on exceptional fibres](goal). -/
lemma normalized_regression_source_member {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (G : Set X) (hG : ∀ᵐ x ∂μX, x ∈ G) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (p phat : (X × ℝ) × Bool → ℝ) (hp : Measurable p)
    (l u Cd : ℝ) (hl : 0 < l)
    (hSmooth : ∀ x ∈ G, (fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (hOutside : ∀ x ∉ G, ∀ v y, p ((x,v),y) = phat ((x,v),y)) :
    Definitions.selectedGamma continuousGammaSlice p ∈
      sourceDomain μX G ω (Definitions.selectedGamma continuousGammaSlice phat) := by
  refine ⟨WadCommonDomainDraft.normalized_regression_member μX G hG ω hω
    p phat hp l u Cd hl hSmooth hOutside, ?_⟩
  filter_upwards [hG] with x hx
  refine ⟨weakIntervalDerivative (fun t => Definitions.selectedGamma continuousGammaSlice p (x,t)), ?_⟩
  apply WeakSmoothComponents.c1_operator
  exact WadSliceComponents.gamma_slice_c1 x _ l u Cd hl (hSmooth x hx)

/-- For [probability covariate reference μX](hyp:μX); [covariate set G](hyp:G); [G having full measure under μX](hyp:hG); [weight function ω](hyp:ω); [ω being a C1 probability-density weight on the unit interval with both endpoint values zero](hyp:hω); [fixed raw anchor function and raw function f](hyp:anchor,f); [f belonging to the bounded differentiable EQD test domain](hyp:hf), [There exists a raw function in the genuine source domain equal to f almost everywhere under the product reference; the construction preserves f’s L2 class](goal). -/
lemma core_source_version {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (G : Set X) (hG : ∀ᵐ x ∂μX, x ∈ G) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (anchor f : X × ℝ → ℝ) (hf : f ∈ EqdLawTestDomainDraft.boundedDoseDomain X) :
    ∃ g ∈ sourceDomain μX G ω anchor, g =ᵐ[μX.prod intervalReference] f := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  have hfLp := (EqdLawTestDomainDraft.domain_memLp_under_absolute_continuity μX
    (μX.prod intervalReference) Measure.AbsolutelyContinuous.rfl f hf).1
  obtain ⟨g, hg, hgf⟩ := WadCommonDomainDraft.common_version_exists μX G hG ω hω anchor f hf.1 hfLp
  refine ⟨g, ⟨hg, ?_⟩, hgf⟩
  have hFib := Measure.ae_ae_of_ae_prod hgf
  filter_upwards [hFib] with x hx
  refine ⟨fun t => derivWithin (fun v => f (x,v)) (Icc 0 1) t, ?_⟩
  exact WeakDensityVersionComponents.weak_congr (boundedDose_has_weak f hf x)
    (Filter.EventuallyEq.symm hx) EventuallyEq.rfl

/-- For [probability covariate reference μX](hyp:μX); [covariate set G](hyp:G); [G having full measure under μX](hyp:hG); [weight function ω](hyp:ω); [ω being a C1 probability-density weight on the unit interval with both endpoint values zero](hyp:hω); [fixed raw anchor function and raw function f](hyp:anchor,f); [measurability of f](hyp:hm); [f being square-integrable under the product covariate-dose reference](hyp:hf); [zero integral of f times every genuine source-domain function under the product covariate-dose reference](hyp:hOrth), [The function f is zero almost everywhere under the product covariate-dose reference](goal). -/
lemma source_reference_total {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (G : Set X) (hG : ∀ᵐ x ∂μX, x ∈ G) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (anchor f : X × ℝ → ℝ) (hm : Measurable f) (hf : MemLp f 2 (μX.prod intervalReference))
    (hOrth : ∀ h ∈ sourceDomain μX G ω anchor,
      (∫ z, h z * f z ∂μX.prod intervalReference) = 0) :
    f =ᵐ[μX.prod intervalReference] 0 := by
  apply EqdLawReferenceTotalDraft.reference_domain_total μX f hm hf
  intro h hh
  obtain ⟨g, hg, hgh⟩ := core_source_version μX G hG ω hω anchor h hh
  calc
    _ = ∫ z, g z * f z ∂μX.prod intervalReference := by
      apply integral_congr_ae
      filter_upwards [hgh] with z hz
      rw [hz]
    _ = 0 := hOrth g hg

end Papers.GeneralFunctional.WeakDerivativeDomainCoreDraft

#print axioms Papers.GeneralFunctional.WeakDerivativeDomainCoreDraft.weighted_weak_ibp
#print axioms Papers.GeneralFunctional.WeakDerivativeDomainCoreDraft.boundedDose_has_weak
#print axioms Papers.GeneralFunctional.WeakDerivativeDomainCoreDraft.sourceDomain
#print axioms Papers.GeneralFunctional.WeakDerivativeDomainCoreDraft.weakWadMoment
#print axioms Papers.GeneralFunctional.WeakDerivativeDomainCoreDraft.sourceDomain_zero
#print axioms Papers.GeneralFunctional.WeakDerivativeDomainCoreDraft.sourceDomain_add
#print axioms Papers.GeneralFunctional.WeakDerivativeDomainCoreDraft.sourceDomain_smul
#print axioms Papers.GeneralFunctional.WeakDerivativeDomainCoreDraft.source_moment_ae
#print axioms Papers.GeneralFunctional.WeakDerivativeDomainCoreDraft.source_extension_agreement
#print axioms Papers.GeneralFunctional.WeakDerivativeDomainCoreDraft.normalized_regression_source_member
#print axioms Papers.GeneralFunctional.WeakDerivativeDomainCoreDraft.core_source_version
#print axioms Papers.GeneralFunctional.WeakDerivativeDomainCoreDraft.source_reference_total
