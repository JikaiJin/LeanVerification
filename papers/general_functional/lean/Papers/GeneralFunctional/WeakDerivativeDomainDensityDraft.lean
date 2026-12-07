module
public import Papers.GeneralFunctional.CertifiedLinearDomainComponents
public import Papers.GeneralFunctional.WeakDerivativeDomainCoreDraft

/-!
Density of the genuine WAD weak domain under the represented population marginal, with the same bounded extension and actual nuisance memberships.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.WeakDerivativeDomainDensityDraft
open WeakDerivativeDomainCoreDraft

/-- [The interval reference measure is finite](goal), using its existing restriction to the bounded unit interval. -/
local instance : IsFiniteMeasure intervalReference := by
  unfold intervalReference
  infer_instance

/-- For [covariate reference measure μX](hyp:μX); [covariate set G](hyp:G); [weight function ω](hyp:ω); [fixed raw anchor function](hyp:anchor); [measure ν for the L2 image](hyp:ν), [The linear submodule consists exactly of ν-L2 classes represented by functions in the genuine source domain that are also square-integrable under ν; density is not asserted for an arbitrary ν](goal). -/
-- @realizes \mathcal H(the genuine WAD weak-source raw domain image; actual-marginal density is certified separately)
def sourceLpSubmodule {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (G : Set X) (ω : ℝ → ℝ) (anchor : X × ℝ → ℝ)
    (ν : Measure (X × ℝ)) : Submodule ℝ (Lp ℝ 2 ν) where
  carrier := {v | ∃ f ∈ sourceDomain μX G ω anchor, ∃ hf : MemLp f 2 ν, hf.toLp f = v}
  zero_mem' := ⟨0, sourceDomain_zero μX G ω anchor, MemLp.zero, rfl⟩
  add_mem' := by
    rintro v u ⟨f,hf,hfLp,rfl⟩ ⟨g,hg,hgLp,rfl⟩
    exact ⟨f+g,sourceDomain_add μX G ω anchor f g hf hg,
      hfLp.add hgLp,MemLp.toLp_add hfLp hgLp⟩
  smul_mem' := by
    rintro a v ⟨f,hf,hfLp,rfl⟩
    exact ⟨a • f,sourceDomain_smul μX G ω anchor f a hf,
      hfLp.const_smul a,MemLp.toLp_const_smul a hfLp⟩

/-- For [probability covariate reference μX](hyp:μX); [covariate set G](hyp:G); [G having full measure under μX](hyp:hG); [weight function ω](hyp:ω); [ω being a C1 probability-density weight on the unit interval with both endpoint values zero](hyp:hω); [fixed raw anchor function](hyp:anchor); [training probability law P](hyp:P); [density expression m for the actual training covariate marginal](hyp:m); [m representing the actual training covariate marginal relative to μX times the unit-interval reference](hyp:hm); [real lower density-bound parameter lo and real upper density-bound parameter hi](hyp:lo,hi); [strict positivity of lo](hyp:hlo); [m lying between lo and hi almost everywhere under the product covariate-dose reference](hyp:hb); [raw function f](hyp:f); [measurability of f](hyp:hMeas); [f being square-integrable under the actual training covariate marginal](hyp:hf); [zero integral of f times every genuine source-domain function under the actual training covariate marginal](hyp:hOrth), [The function f is zero almost everywhere under the actual training covariate marginal; the outcome type is arbitrary](goal). -/
lemma source_actual_total {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (G : Set X) (hG : ∀ᵐ x ∂μX, x ∈ G) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (anchor : X × ℝ → ℝ) (P : ProbabilityMeasure ((X × ℝ) × W))
    (m : X × ℝ → ℝ)
    (hm : RepresentsDensity (μX.prod intervalReference) (trainingMarginal P) m)
    (lo hi : ℝ) (hlo : 0 < lo)
    (hb : ∀ᵐ z ∂μX.prod intervalReference, lo ≤ m z ∧ m z ≤ hi)
    (f : X × ℝ → ℝ) (hMeas : Measurable f)
    (hf : MemLp f 2 (trainingMarginal P : Measure (X × ℝ)))
    (hOrth : ∀ h ∈ sourceDomain μX G ω anchor,
      (∫ z, h z * f z ∂(trainingMarginal P : Measure (X × ℝ))) = 0) :
    f =ᵐ[(trainingMarginal P : Measure (X × ℝ))] 0 := by
  obtain ⟨C,hC,hLower⟩ := AteRieszComponents.reference_domination_of_density_lower
    (μX.prod intervalReference) (trainingMarginal P) m hm lo hlo (hb.mono fun _ hz => hz.1)
  have hfRef := hf.of_measure_le_smul hC hLower
  have hGMeas : Measurable (fun z => f z * m z) := hMeas.mul hm.1
  have hGLp : MemLp (fun z => f z * m z) 2 (μX.prod intervalReference) := by
    apply (hfRef.norm.const_mul |hi|).mono' hGMeas.aestronglyMeasurable
    filter_upwards [hb] with z hz
    have hmPos : 0 < m z := hlo.trans_le hz.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hmPos]
    change |f z| * m z ≤ |hi| * |f z|
    calc
      _ ≤ |f z| * |hi| := mul_le_mul_of_nonneg_left
        (hz.2.trans (le_abs_self hi)) (abs_nonneg _)
      _ = _ := mul_comm _ _
  have hZero := source_reference_total μX G hG ω hω anchor
    (fun z => f z * m z) hGMeas hGLp (by
      intro h hh
      calc
        _ = ∫ z, (h z * f z) * m z ∂μX.prod intervalReference := by
          apply integral_congr_ae
          exact ae_of_all _ fun z => (mul_assoc _ _ _).symm
        _ = ∫ z, h z * f z ∂(trainingMarginal P : Measure (X × ℝ)) :=
          (GeneralUpperBiasComponents.represented_integral _ _ _ _ hm).symm
        _ = 0 := hOrth h hh)
  have hFZero : f =ᵐ[μX.prod intervalReference] 0 := by
    filter_upwards [hZero,hb] with z hz hB
    exact (mul_eq_zero.mp hz).resolve_right ((hlo.trans_le hB.1).ne')
  have hAC : (trainingMarginal P : Measure (X × ℝ)) ≪ μX.prod intervalReference := by
    rw [← hm.2.2]
    exact withDensity_absolutelyContinuous _ _
  exact hFZero.filter_mono hAC.ae_le

/-- For [probability covariate reference μX](hyp:μX); [covariate set G](hyp:G); [G having full measure under μX](hyp:hG); [weight function ω](hyp:ω); [ω being a C1 probability-density weight on the unit interval with both endpoint values zero](hyp:hω); [fixed raw anchor function](hyp:anchor); [training probability law P](hyp:P); [density expression m for the actual training covariate marginal](hyp:m); [m representing the actual training covariate marginal relative to μX times the unit-interval reference](hyp:hm); [real lower density-bound parameter lo and real upper density-bound parameter hi](hyp:lo,hi); [strict positivity of lo](hyp:hlo); [m lying between lo and hi almost everywhere under the product covariate-dose reference](hyp:hb), [The same genuine weak raw domain is a measurable linear domain of square-integrable functions whose image is dense in the actual training-marginal L2 space](goal). -/
lemma source_domain_dense {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (G : Set X) (hG : ∀ᵐ x ∂μX, x ∈ G) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (anchor : X × ℝ → ℝ) (P : ProbabilityMeasure ((X × ℝ) × W))
    (m : X × ℝ → ℝ)
    (hm : RepresentsDensity (μX.prod intervalReference) (trainingMarginal P) m)
    (lo hi : ℝ) (hlo : 0 < lo)
    (hb : ∀ᵐ z ∂μX.prod intervalReference, lo ≤ m z ∧ m z ≤ hi) :
    Assumptions.IsDenseFunctionDomain P (sourceDomain μX G ω anchor) := by
  have hUpper := TargetDifferentialComponents.measure_domination_of_density_upper
    (μX.prod intervalReference) (trainingMarginal P) m hm hi (hb.mono fun _ hz => hz.2)
  refine ⟨sourceDomain_zero μX G ω anchor,
    fun f hf g hg => sourceDomain_add μX G ω anchor f g hf hg,
    fun a f hf => sourceDomain_smul μX G ω anchor f a hf, ?_, ?_⟩
  · intro f hf
    exact ⟨hf.1.1, hf.1.2.1.of_measure_le_smul ENNReal.ofReal_ne_top hUpper⟩
  · let K := sourceLpSubmodule μX G ω anchor (trainingMarginal P : Measure (X × ℝ))
    have hBot : Kᗮ = ⊥ := by
      apply (Submodule.eq_bot_iff Kᗮ).mpr
      intro v hv
      have hVZero := source_actual_total μX G hG ω hω anchor P m hm lo hi hlo hb
        (v : X × ℝ → ℝ) (Lp.stronglyMeasurable v).measurable (Lp.memLp v) (by
          intro h hh
          have hLp := hh.1.2.1.of_measure_le_smul ENNReal.ofReal_ne_top hUpper
          have hMem : hLp.toLp h ∈ K := ⟨h,hh,hLp,rfl⟩
          have hInner := Submodule.inner_left_of_mem_orthogonal hMem hv
          rw [L2.inner_def] at hInner
          calc
            _ = ∫ z, (hLp.toLp h : X × ℝ → ℝ) z * (v : X × ℝ → ℝ) z
                ∂(trainingMarginal P : Measure (X × ℝ)) := by
              apply integral_congr_ae
              filter_upwards [hLp.coeFn_toLp] with z hz
              rw [hz]
            _ = 0 := hInner)
      apply Lp.ext
      exact hVZero.trans (Lp.coeFn_zero ℝ 2 (trainingMarginal P : Measure (X × ℝ))).symm
    have hTop : K.topologicalClosure = ⊤ := K.topologicalClosure_eq_top_iff.mpr hBot
    change Dense (K : Set (PopulationL2 P))
    rw [dense_iff_closure_eq]
    exact congrArg (fun A : Submodule ℝ (PopulationL2 P) => (A : Set (PopulationL2 P))) hTop

/-- For [probability covariate reference μX](hyp:μX); [covariate set G](hyp:G); [G having full measure under μX](hyp:hG); [weight function ω](hyp:ω); [ω being a C1 probability-density weight on the unit interval with both endpoint values zero](hyp:hω); [fixed raw anchor function](hyp:anchor); [training probability law P](hyp:P); [raw joint input function p](hyp:p); [p representing P relative to the original WAD product reference](hyp:hp); [local lower density parameter l and local upper density parameter u and treatment derivative budget Cd](hyp:l,u,Cd); [strict positivity of l](hyp:hl); [those same C1 density-section, value and derivative bounds holding on almost every covariate fibre](hyp:hSlice), [The genuine weak source domain is dense under the actual WAD training marginal; the required marginal density bounds are derived from these existing local WAD density-section assumptions](goal). -/
lemma wad_source_domain_dense {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (G : Set X) (hG : ∀ᵐ x ∂μX, x ∈ G) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (anchor : X × ℝ → ℝ) (P : ProbabilityMeasure ((X × ℝ) × Bool))
    (p : (X × ℝ) × Bool → ℝ) (hp : RepresentsDensity (continuousReference μX) P p)
    (l u Cd : ℝ) (hl : 0 < l)
    (hSlice : ∀ᵐ x ∂μX, (fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) :
    Assumptions.IsDenseFunctionDomain P (sourceDomain μX G ω anchor) := by
  have hm := GeneralUpperBiasComponents.marginal_represents (μX.prod intervalReference)
    (Measure.count : Measure Bool) P p hp
  have hb := WadPopulationRieszDraft.candidate_marginal_bounds μX p l u Cd hSlice
  exact source_domain_dense μX G hG ω hω anchor P _ hm l (4*|u|) hl hb

/-- For [probability covariate reference μX](hyp:μX); [covariate set G](hyp:G); [G having full measure under μX](hyp:hG); [weight function ω](hyp:ω); [ω being a C1 probability-density weight on the unit interval with both endpoint values zero](hyp:hω); [fixed raw anchor function](hyp:anchor); [training probability law P](hyp:P); [target probability law Q](hyp:Q); [raw joint input function p](hyp:p); [p representing P relative to the original WAD product reference](hyp:hp); [local lower density parameter l and local upper density parameter u and treatment derivative budget Cd](hyp:l,u,Cd); [strict positivity of l](hyp:hl); [those same C1 density-section, value and derivative bounds holding on almost every covariate fibre](hyp:hSlice); [bounded real linear functional L on the full population L2 space](hyp:L); [on the unchanged backend common domain, density of its L2 image, absolute integrability of every actual IBP target moment and agreement of that moment integral with the same bounded functional L on every represented L2 class](hyp:hL), [The genuine weak source domain is dense under the actual marginal, every integration-by-parts target moment on it is absolutely integrable, and the exact same bounded functional L agrees with each moment integral on every represented training-L2 class](goal). -/
lemma restricted_IBP_certificate {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (G : Set X) (hG : ∀ᵐ x ∂μX, x ∈ G) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (anchor : X × ℝ → ℝ) (P : ProbabilityMeasure ((X × ℝ) × Bool))
    (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (hp : RepresentsDensity (continuousReference μX) P p)
    (l u Cd : ℝ) (hl : 0 < l)
    (hSlice : ∀ᵐ x ∂μX, (fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (L : StrongDual ℝ (PopulationL2 P))
    (hL : RieszMomentComponents.IsTargetMomentExtension P Q (wadLinearMap ω)
      (WadCommonDomainDraft.commonDomain μX G ω anchor) L) :
    RieszMomentComponents.IsTargetMomentExtension P Q (wadLinearMap ω)
      (sourceDomain μX G ω anchor) L :=
  ⟨wad_source_domain_dense μX G hG ω hω anchor P p hp l u Cd hl hSlice,
    fun f hf => hL.2.1 f hf.1, fun f hf hLp => hL.2.2 f hf.1 hLp⟩

/-- For [probability covariate reference μX](hyp:μX); [covariate set G](hyp:G); [weight function ω](hyp:ω); [ω being a C1 probability-density weight on the unit interval with both endpoint values zero](hyp:hω); [fixed raw anchor function](hyp:anchor); [training probability law P](hyp:P); [target probability law Q](hyp:Q); [Q being the actual training covariate marginal](hyp:hQ); [raw joint input function p](hyp:p); [p representing P relative to the original WAD product reference](hyp:hp); [raw function f](hyp:f); [f belonging to the exact raw domain in this statement](hyp:hf), [The genuine weighted weak-derivative moment equals the integration-by-parts representative almost everywhere under the actual no-shift target law Q](goal). -/
-- @realizes \mathcal H(genuine weak moments equal IBP moments target-almost-everywhere at the actual no-shift target)
lemma genuine_moment_target_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (G : Set X) (ω : ℝ → ℝ) (hω : WadWeight ω) (anchor : X × ℝ → ℝ)
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (hQ : Q = trainingMarginal P)
    (p : (X × ℝ) × Bool → ℝ) (hp : RepresentsDensity (continuousReference μX) P p)
    (f : X × ℝ → ℝ) (hf : f ∈ sourceDomain μX G ω anchor) :
    (fun z => weakWadMoment ω z f) =ᵐ[(Q : Measure (X × ℝ))]
      (fun z => wadLinearMap ω z f) := by
  have hm := GeneralUpperBiasComponents.marginal_represents (μX.prod intervalReference)
    (Measure.count : Measure Bool) P p hp
  have hAC : (Q : Measure (X × ℝ)) ≪ μX.prod intervalReference := by
    rw [hQ, ← hm.2.2]
    exact withDensity_absolutelyContinuous _ _
  exact (source_moment_ae μX G ω hω anchor f hf).filter_mono hAC.ae_le

/-- For [probability covariate reference μX](hyp:μX); [covariate set G](hyp:G); [G having full measure under μX](hyp:hG); [weight function ω](hyp:ω); [ω being a C1 probability-density weight on the unit interval with both endpoint values zero](hyp:hω); [training probability law P](hyp:P); [target probability law Q](hyp:Q); [raw joint input function p and original raw anchor joint density phat](hyp:p,phat); [p representing P relative to the original WAD product reference](hyp:hp); [local lower density parameter l and local upper density parameter u and treatment derivative budget Cd](hyp:l,u,Cd); [strict positivity of l](hyp:hl); [every binary density section of p on G being C1 with values between l/2 and 2*u and absolute treatment derivative at most 2*Cd](hyp:hSmooth); [p agreeing exactly with phat for every treatment and outcome on every covariate fibre outside G](hyp:hOutside); [fitted nuisance function γhat](hyp:γhat); [the fitted nuisance γhat belonging to the actual raw source domain used in this declaration](hyp:hFit); [bounded real linear functional L on the full population L2 space](hyp:L); [on the unchanged backend common domain, density of its L2 image, absolute integrability of every actual IBP target moment and agreement of that moment integral with the same bounded functional L on every represented L2 class](hyp:hL), [The actual selected regression and γhat form a certified linear function domain on the genuine weak source domain, with the pointwise-linear integration-by-parts moment representative and extension field exactly L. Agreement with the genuine moment under an actual no-shift target law is proved separately by genuine_moment_target_ae](goal). -/
-- @realizes \mathcal H(the actual WAD weak-source domain with explicit fitted membership hFit and the unchanged extension L)
noncomputable def wad_candidate_certificate {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (G : Set X) (hG : ∀ᵐ x ∂μX, x ∈ G) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p phat : (X × ℝ) × Bool → ℝ) (hp : RepresentsDensity (continuousReference μX) P p)
    (l u Cd : ℝ) (hl : 0 < l)
    (hSmooth : ∀ x ∈ G, (fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (hOutside : ∀ x ∉ G, ∀ v y, p ((x,v),y) = phat ((x,v),y))
    (γhat : X × ℝ → ℝ)
    (hFit : γhat ∈ sourceDomain μX G ω (Definitions.selectedGamma continuousGammaSlice phat))
    (L : StrongDual ℝ (PopulationL2 P))
    (hL : RieszMomentComponents.IsTargetMomentExtension P Q (wadLinearMap ω)
      (WadCommonDomainDraft.commonDomain μX G ω (Definitions.selectedGamma continuousGammaSlice phat)) L) :
    CertifiedLinearDomainComponents.CertifiedLinearFunctionDomain P Q (wadLinearMap ω)
      (sourceDomain μX G ω (Definitions.selectedGamma continuousGammaSlice phat))
      (Definitions.selectedGamma continuousGammaSlice p) γhat := by
  have hSlice := hG.mono fun x hx => hSmooth x hx
  let anchor := Definitions.selectedGamma continuousGammaSlice phat
  have hLinear := WadCommonDomainDraft.common_linear_on μX G ω anchor
  exact {
    dense := wad_source_domain_dense μX G hG ω hω anchor P p hp l u Cd hl hSlice
    linear := fun z => ⟨fun f hf g hg hfg => (hLinear z).1 f hf.1 g hg.1 hfg.1,
      fun a f hf haf => (hLinear z).2 a f hf.1 haf.1⟩
    true_mem := normalized_regression_source_member μX G hG ω hω p phat hp.1 l u Cd hl hSmooth hOutside
    fit_mem := hFit
    extension := L
    moment := restricted_IBP_certificate μX G hG ω hω anchor P Q p hp l u Cd hl hSlice L hL
  }

end Papers.GeneralFunctional.WeakDerivativeDomainDensityDraft

#print axioms Papers.GeneralFunctional.WeakDerivativeDomainDensityDraft.sourceLpSubmodule
#print axioms Papers.GeneralFunctional.WeakDerivativeDomainDensityDraft.source_actual_total
#print axioms Papers.GeneralFunctional.WeakDerivativeDomainDensityDraft.source_domain_dense
#print axioms Papers.GeneralFunctional.WeakDerivativeDomainDensityDraft.wad_source_domain_dense
#print axioms Papers.GeneralFunctional.WeakDerivativeDomainDensityDraft.restricted_IBP_certificate
#print axioms Papers.GeneralFunctional.WeakDerivativeDomainDensityDraft.genuine_moment_target_ae
#print axioms Papers.GeneralFunctional.WeakDerivativeDomainDensityDraft.wad_candidate_certificate
