module
public import Papers.GeneralFunctional.AteFirstDerivativeChangeComponents
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.ReferenceDirectionNormComponents
open Classical in
/-- For [a reference measure](hyp:μ) and [a signed measure](hyp:G), [the density gauge](goal) is the essential supremum norm of the real Radon-Nikodym density when G is absolutely continuous relative to the reference vector measure. It is infinity otherwise, so the construction is defined on every signed measure. -/
noncomputable def referenceDensityGauge {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (G : SignedMeasure X) : ℝ≥0∞ :=
  if G ≪ᵥ μ.toENNRealVectorMeasure then eLpNorm (G.rnDeriv μ) ⊤ μ else ⊤

/-- For [a reference measure](hyp:μ), [a real density function](hyp:f), and [its integrability certificate](hyp:hf), [the Radon-Nikodym derivative of the signed measure represented by f equals f almost everywhere](goal). The reference is sigma-finite, and equality is under that same reference. -/
lemma rnDeriv_represented {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (f : X → ℝ) (hf : Integrable f μ) :
    SignedMeasure.rnDeriv (μ.withDensityᵥ f) μ =ᵐ[μ] f := by
  have hRep := SignedMeasure.withDensityᵥ_rnDeriv_eq (μ.withDensityᵥ f) μ (Measure.withDensityᵥ_absolutelyContinuous μ f)
  exact (SignedMeasure.integrable_rnDeriv _ _).ae_eq_of_withDensityᵥ_eq hf hRep

/-- Given [a reference measure](hyp:μ), [a real function](hyp:f), and [its integrability certificate](hyp:hf), [the gauge of its represented signed measure is exactly its essential supremum norm](goal). The reference is sigma-finite, and the norm may be infinite. -/
lemma gauge_of_density {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (f : X → ℝ) (hf : Integrable f μ) :
    referenceDensityGauge μ (μ.withDensityᵥ f)=eLpNorm f ⊤ μ := by
  rw [referenceDensityGauge,if_pos (Measure.withDensityᵥ_absolutelyContinuous μ f)]
  exact eLpNorm_congr_ae (rnDeriv_represented μ f hf)

/-- For [a sigma-finite reference measure](hyp:μ), [the density gauge of the zero signed measure is zero](goal). -/
lemma gauge_zero {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] :
    referenceDensityGauge μ 0=0 := by
  have h := gauge_of_density μ (0 : X → ℝ) (integrable_zero _ _ _)
  simpa only [withDensityᵥ_zero,eLpNorm_zero] using h

/-- For [a sigma-finite reference measure](hyp:μ) and [a signed measure](hyp:G), [vanishing of the density gauge](hyp:h) implies [that the signed measure itself is zero](goal). -/
lemma gauge_eq_zero {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (G : SignedMeasure X) (h : referenceDensityGauge μ G=0) : G=0 := by
  classical
  by_cases hAC : G ≪ᵥ μ.toENNRealVectorMeasure
  · rw [referenceDensityGauge,if_pos hAC] at h
    have hAE : G.rnDeriv μ =ᵐ[μ] 0 :=
      (eLpNorm_eq_zero_iff (SignedMeasure.integrable_rnDeriv G μ).1 (by simp : (⊤ : ℝ≥0∞) ≠ 0)).mp h
    calc
      G = μ.withDensityᵥ (G.rnDeriv μ) := (SignedMeasure.withDensityᵥ_rnDeriv_eq G μ hAC).symm
      _ = μ.withDensityᵥ (0 : X → ℝ) := WithDensityᵥEq.congr_ae hAE
      _ = 0 := withDensityᵥ_zero
  · rw [referenceDensityGauge,if_neg hAC] at h
    exact False.elim (ENNReal.top_ne_zero h)

/-- For [a sigma-finite reference measure](hyp:μ), [an integrable real density](hyp:f,hf), [a real bound](hyp:C), and [an almost-everywhere absolute bound by C](hyp:hC), [the represented signed measure has finite density gauge](goal). The bound and the gauge use the same reference. -/
lemma gauge_finite_of_density_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (f : X → ℝ) (hf : Integrable f μ)
    (C : ℝ) (hC : ∀ᵐ x ∂μ, |f x| ≤ C) : referenceDensityGauge μ (μ.withDensityᵥ f) < ⊤ := by
  rw [gauge_of_density μ f hf,eLpNorm_exponent_top]
  exact (eLpNormEssSup_le_of_ae_bound (hC.mono fun x hx => by simpa only [Real.norm_eq_abs] using hx)).trans_lt ENNReal.ofReal_lt_top
end Papers.GeneralFunctional.ReferenceDirectionNormComponents

namespace Papers.GeneralFunctional.ReferenceDirectionNormComponents
/-- For [a sigma-finite reference measure](hyp:μ) and [two signed measures](hyp:G,H), [the density gauge of their sum is at most the sum of their gauges](goal). Both sides use extended nonnegative values, so infinite gauges are included. -/
lemma gauge_triangle {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (G H : SignedMeasure X) :
    referenceDensityGauge μ (G+H) ≤ referenceDensityGauge μ G+referenceDensityGauge μ H := by
  classical
  by_cases hG : G ≪ᵥ μ.toENNRealVectorMeasure
  · by_cases hH : H ≪ᵥ μ.toENNRealVectorMeasure
    · have hSum := hG.add hH
      simp only [referenceDensityGauge,if_pos hSum,if_pos hG,if_pos hH]
      calc
        eLpNorm ((G+H).rnDeriv μ) ⊤ μ = eLpNorm (G.rnDeriv μ+H.rnDeriv μ) ⊤ μ :=
          eLpNorm_congr_ae (SignedMeasure.rnDeriv_add G H μ)
        _ ≤ _ := eLpNorm_add_le (SignedMeasure.integrable_rnDeriv G μ).1 (SignedMeasure.integrable_rnDeriv H μ).1 (by simp)
    · calc
        referenceDensityGauge μ (G+H) ≤ ⊤ := le_top
        _ = referenceDensityGauge μ G+referenceDensityGauge μ H := by
          simp only [referenceDensityGauge,if_neg hH,add_top]
  · calc
      referenceDensityGauge μ (G+H) ≤ ⊤ := le_top
      _ = referenceDensityGauge μ G+referenceDensityGauge μ H := by
        simp only [referenceDensityGauge,if_neg hG,top_add]

/-- For [a sigma-finite reference measure](hyp:μ), [a real scalar](hyp:a), and [a signed measure](hyp:G), [scaling multiplies the density gauge by the extended nonnegative value of the scalar absolute value](goal). The identity includes the zero scalar and signed measures of infinite gauge. -/
lemma gauge_smul {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (a : ℝ) (G : SignedMeasure X) :
    referenceDensityGauge μ (a • G)=ENNReal.ofReal |a| *referenceDensityGauge μ G := by
  classical
  by_cases ha : a=0
  · subst a
    simp only [zero_smul,gauge_zero,abs_zero,ENNReal.ofReal_zero,zero_mul]
  · have hACiff : (a • G) ≪ᵥ μ.toENNRealVectorMeasure ↔ G ≪ᵥ μ.toENNRealVectorMeasure := by
      constructor
      · intro h
        have hInv := h.smul (r := a⁻¹)
        simpa only [smul_smul,inv_mul_cancel₀ ha,one_smul] using hInv
      · intro h
        exact h.smul
    by_cases hG : G ≪ᵥ μ.toENNRealVectorMeasure
    · have hAG := hACiff.mpr hG
      simp only [referenceDensityGauge,if_pos hG,if_pos hAG]
      calc
        eLpNorm ((a • G).rnDeriv μ) ⊤ μ = eLpNorm (a • G.rnDeriv μ) ⊤ μ :=
          eLpNorm_congr_ae (SignedMeasure.rnDeriv_smul G μ a)
        _ = _ := by rw [eLpNorm_const_smul,Real.enorm_eq_ofReal_abs]
    · have hAG : ¬(a • G) ≪ᵥ μ.toENNRealVectorMeasure := fun h => hG (hACiff.mp h)
      simp only [referenceDensityGauge,if_neg hG,if_neg hAG]
      have hC : ENNReal.ofReal |a| ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (abs_pos.mpr ha))
      rw [ENNReal.mul_top hC]

/-- For [a sigma-finite reference measure](hyp:μ), [the density gauge satisfies the complete direction-norm predicate](goal). This includes zero, separation of zero, the triangle inequality, absolute homogeneity, and domination of the essential density norm for every integrable density. -/
lemma gauge_isDirectionNorm {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] : IsDirectionNorm μ (referenceDensityGauge μ) := by
  refine ⟨gauge_zero μ,?_,gauge_triangle μ,gauge_smul μ,?_⟩
  · intro G h
    exact gauge_eq_zero μ G h
  · intro g hg
    exact (gauge_of_density μ g hg).symm.le
end Papers.GeneralFunctional.ReferenceDirectionNormComponents

namespace Papers.GeneralFunctional.ReferenceDirectionNormComponents
/-- For [a sigma-finite reference measure](hyp:μ), [a measurable multiplier](hyp:w,hw), [an integrable density](hyp:f,hf), [a real bound](hyp:C), and [a pointwise absolute multiplier bound](hyp:hBound), [the gauge of the multiplied density is at most ofReal(C) times the original gauge](goal). The statement quantifies every real C and retains the extended-valued gauge. -/
lemma gauge_modulation {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (w f : X → ℝ) (hw : Measurable w)
    (hf : Integrable f μ) (C : ℝ) (hBound : ∀ x, |w x| ≤ C) :
    referenceDensityGauge μ (μ.withDensityᵥ (fun x => w x*f x)) ≤
      ENNReal.ofReal C*referenceDensityGauge μ (μ.withDensityᵥ f) := by
  classical
  by_cases hC : 0 ≤ C
  · have hProdBound (x : X) : ‖w x*f x‖ ≤ C*‖f x‖ := by
      simp only [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_right (hBound x) (abs_nonneg _)
    have hInt : Integrable (fun x => w x*f x) μ :=
      (hf.norm.const_mul C).mono' (hw.aestronglyMeasurable.mul hf.1) (ae_of_all _ hProdBound)
    rw [gauge_of_density μ _ hInt,gauge_of_density μ f hf]
    have hNorm : ∀ᵐ x ∂μ, ‖w x*f x‖ ≤ ‖C*f x‖ := by
      exact ae_of_all _ fun x => by
        simpa only [Real.norm_eq_abs,abs_mul,abs_of_nonneg hC] using hProdBound x
    have h := eLpNorm_mono_ae (p := (⊤ : ℝ≥0∞)) hNorm
    change eLpNorm (fun x => w x*f x) ⊤ μ ≤ eLpNorm (C • f) ⊤ μ at h
    rwa [eLpNorm_const_smul,Real.enorm_eq_ofReal_abs,abs_of_nonneg hC] at h
  · have hVoid (x : X) : False := hC ((abs_nonneg (w x)).trans (hBound x))
    have hF : f=(0 : X → ℝ) := funext fun x => False.elim (hVoid x)
    have hWF : (fun x => w x*f x)=(0 : X → ℝ) := funext fun x => False.elim (hVoid x)
    rw [hWF,hF]
    simpa only [withDensityᵥ_zero,gauge_zero,mul_zero] using (le_refl (0 : ℝ≥0∞))

/-- For [the three sigma-finite coordinate references](hyp:μ₁,μ₂,μW), [training and target direction gauges exist on the full signed-measure spaces and satisfy both complete norm predicates and both bounded-modulation inequalities](goal). Each modulation inequality allows every measurable first-coordinate multiplier, every real bound and every integrable density. -/
lemma direction_norm_and_modulation_witnesses {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW] :
    ∃ normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞,
    ∃ normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞,
      IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG ∧ IsDirectionNorm (μ₁.prod μ₂) normK ∧
      (∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) →
        ∀ g : (Z₁ × Z₂) × W → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) →
          normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1*g o)) ≤ ENNReal.ofReal C*normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g)) ∧
      (∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) →
        ∀ k : Z₁ × Z₂ → ℝ, Integrable k (μ₁.prod μ₂) →
          normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1*k z)) ≤ ENNReal.ofReal C*normK ((μ₁.prod μ₂).withDensityᵥ k)) := by
  refine ⟨referenceDensityGauge ((μ₁.prod μ₂).prod μW),referenceDensityGauge (μ₁.prod μ₂),
    gauge_isDirectionNorm _,gauge_isDirectionNorm _,?_,?_⟩
  · intro ψ C hψ hC g hg
    exact gauge_modulation ((μ₁.prod μ₂).prod μW) (fun o => ψ o.1.1) g
      (hψ.comp (measurable_fst.comp measurable_fst)) hg C (fun o => hC o.1.1)
  · intro ψ C hψ hC k hk
    exact gauge_modulation (μ₁.prod μ₂) (fun z => ψ z.1) k (hψ.comp measurable_fst) hk C (fun z => hC z.1)
end Papers.GeneralFunctional.ReferenceDirectionNormComponents

namespace Papers.GeneralFunctional.ReferenceDirectionNormComponents
-- keep: Currently unused saved-checkpoint/API compatibility endpoint binary_direction_and_nuisance_witnesses in ReferenceDirectionNormComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [a finite outer reference](hyp:μX), [slice bounds with a positive lower bound](hyp:l,u,hl), [a law model](hyp:model), [training and target anchors](hyp:Phat,Qhat), [their raw densities](hyp:phat,qhat), and [anchor admissibility](hyp:hAnchor), use [any supplied real neighborhood and time caps](hyp:r,ct). Then [two full signed-measure direction gauges and positive common nuisance constants exist](goal), satisfying both modulation inequalities and all four nuisance regularity predicates for the binary slice maps with those same gauges and constants. -/
lemma binary_direction_and_nuisance_witnesses {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (Qhat : ProbabilityMeasure (X × Bool))
    (phat : (X × Bool) × Bool → ℝ) (qhat : X × Bool → ℝ)
    (hAnchor : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model Phat Qhat phat qhat) (r ct : ℝ) :
    ∃ normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞,
    ∃ normK : SignedMeasure (X × Bool) → ℝ≥0∞,
    ∃ L₁ L₂ : ℝ,
      IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG ∧
      IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK ∧
      (∀ (ψ : X → ℝ) (C : ℝ), Measurable ψ → (∀ x, |ψ x| ≤ C) →
        ∀ g : (X × Bool) × Bool → ℝ, Integrable g ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) →
          normG (((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)).withDensityᵥ (fun o => ψ o.1.1*g o)) ≤
            ENNReal.ofReal C*normG (((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)).withDensityᵥ g)) ∧
      (∀ (ψ : X → ℝ) (C : ℝ), Measurable ψ → (∀ x, |ψ x| ≤ C) →
        ∀ k : X × Bool → ℝ, Integrable k (μX.prod (Measure.count : Measure Bool)) →
          normK ((μX.prod (Measure.count : Measure Bool)).withDensityᵥ (fun z => ψ z.1*k z)) ≤
            ENNReal.ofReal C*normK ((μX.prod (Measure.count : Measure Bool)).withDensityᵥ k)) ∧
      0 < L₁ ∧ 0 < L₂ ∧
      Assumptions.NuisanceTwiceDifferentiable μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
        (binarySliceClass l u) model phat qhat normG normK r binaryGammaSlice binaryAlphaSlice ∧
      Assumptions.NuisanceDerivativesBounded μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
        (binarySliceClass l u) model Phat phat qhat normG normK r binaryGammaSlice binaryAlphaSlice L₁ L₂ ∧
      Assumptions.NuisanceTaylorRemainders μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
        (binarySliceClass l u) model Phat phat qhat normG normK r ct binaryGammaSlice binaryAlphaSlice L₂ ∧
      Assumptions.FirstDerivativeChanges μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
        (binarySliceClass l u) model Phat phat qhat normG normK r ct binaryGammaSlice binaryAlphaSlice L₁ := by
  obtain ⟨normG,normK,hG,hK,hModG,hModK⟩ := direction_norm_and_modulation_witnesses μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
  obtain ⟨L₁,L₂,hL₁,hL₂,hC2,hBounds,hTaylor,hChanges⟩ :=
    AteFirstDerivativeChangeComponents.binary_uniform_nuisance_regularity μX l u hl model Phat Qhat phat qhat hAnchor normG normK hG hK r ct
  exact ⟨normG,normK,L₁,L₂,hG,hK,hModG,hModK,hL₁,hL₂,hC2,hBounds,hTaylor,hChanges⟩
end Papers.GeneralFunctional.ReferenceDirectionNormComponents
