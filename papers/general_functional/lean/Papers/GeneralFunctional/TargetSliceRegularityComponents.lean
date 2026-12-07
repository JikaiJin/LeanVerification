module
public import Papers.GeneralFunctional.Case1GapComponents
@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.TargetSliceRegularityComponents
open Case1GapComponents
/-- Assume [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [the target equals an integrable outer integral of the designated raw slice functional for every admissible presentation (`Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ`)](hyp:hrep); [admitted finite-norm rectangles have local integrable envelopes for the slice integrand and its genuine first and mixed derivatives (`Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model phat qhat normG normK r Φ`)](hyp:hdom); [the base presentation is admissible and both density distances obey the stated neighborhood cap (`RegularBase μ₁ μ₂ μW M model phat qhat r P Q p q`)](hyp:hbase); [the direction `d₀` has finite size and a positive feasible affine segment (`LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d₀`)](hyp:hl₀); [the direction `d₁` has finite size and a positive feasible affine segment (`LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d₁`)](hyp:hl₁); [a positive two-sided parameter rectangle realizes admissible probability laws with literal affine densities staying within both specified anchor-distance caps (`RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q d₀ d₁`)](hyp:hrect). Then [The target along the actual signed path has the designated raw first target derivative at zero, as obtained from its integrable slice representation](goal). -/
lemma target_first_hasDeriv_from_slices {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞) (r : ℝ)
    (m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ)
    (γ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
    (hrep : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (hdom : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model phat qhat normG normK r Φ)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ) (d₀ d₁ : RawDirection (Z₁ × Z₂) W)
    (hbase : RegularBase μ₁ μ₂ μW M model phat qhat r P Q p q)
    (hl₀ : LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d₀)
    (hl₁ : LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d₁)
    (hrect : RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q d₀ d₁) :
    HasDerivAt (fun t => Definitions.CsTargetFunctional m₁ γ
      (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d₁.1) t)
      (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d₁.2) t))
      (targetFirstRaw μ₁ μ₂ μW P Q (Definitions.CsTargetFunctional m₁ γ) d₁) 0 := by
  obtain ⟨a,b,ha,hb,hPresented,B₀,B₁,B₂,hB₀,hB₁,_hB₂,hmeas,hAE⟩ := hdom P Q p q hbase d₀ d₁ hl₀ hl₁ hrect
  let F : ℝ → ℝ → Z₁ → ℝ := fun s t z => Φ z
    (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d₀.1 d₁.1 s t)
      (Definitions.twoParameterDensity q d₀.2 d₁.2 s t) z).1
    (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d₀.1 d₁.1 s t)
      (Definitions.twoParameterDensity q d₀.2 d₁.2 s t) z).2
  have hfirst : HasDerivAt (fun t => ∫ z, F 0 t z ∂μ₁) (∫ z, deriv (fun t => F 0 t z) 0 ∂μ₁) 0 := by
    apply dominated_derivative_at_zero μ₁ (F 0) B₀ B₁ b hb hB₀ hB₁
      (fun t ht => (hmeas 0 t (by simpa using ha.le) ht).1)
      (hmeas 0 0 (by simpa using ha.le) (by simpa using hb.le)).2.1
    filter_upwards [hAE] with z hz
    intro t ht
    exact ⟨(hz 0 t (by simpa using ha.le) ht).1,(hz 0 t (by simpa using ha.le) ht).2.2.1,(hz 0 t (by simpa using ha.le) ht).2.2.2.1⟩
  have heq : (fun t => Definitions.CsTargetFunctional m₁ γ
      (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d₁.1) t)
      (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d₁.2) t)) =ᶠ[𝓝 0]
      (fun t => ∫ z, F 0 t z ∂μ₁) := by
    filter_upwards [Ioo_mem_nhds (show -b < (0 : ℝ) by linarith) hb] with t ht
    have hAd := rectangle_actual_admissible μ₁ μ₂ μW M model P Q p q d₀ d₁ a b 0 t hPresented
      (by simpa using ha.le) (abs_lt.mpr ht).le
    have hrep' := (hrep _ _ _ _ hAd).2
    simpa only [signedTwoParameterLaw,signedPathLaw_time_zero,F] using hrep'
  have hpath := hfirst.congr_of_eventuallyEq heq
  exact hpath.differentiableAt.hasDerivAt

/-- Assume [the signed-measure norm functional `normG` of type `SignedMeasure ((Z₁ × Z₂) × W) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (Z₁ × Z₂) → ENNReal`](hyp:normK); [the target representation as the integral of conditional slice functionals (`Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ`)](hyp:hrep); [one common almost-everywhere set, parameter neighborhood, and integrable derivative envelopes for each fixed admissible slice path (`Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model phat qhat normG normK r Φ`)](hyp:hdom); [admissibility of the base laws and raw density versions in the regularity neighborhood (`RegularBase μ₁ μ₂ μW M model phat qhat r P Q p q`)](hyp:hbase); [local admissibility and finite norms of the density direction (`LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d₀`)](hyp:hl₀); [local admissibility and finite norms of the density direction (`LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d₁`)](hyp:hl₁); [admissibility of the two-direction regularity rectangle (`RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q d₀ d₁`)](hyp:hrect). Then [The derivative at zero of the first target derivative along the second path equals the actual mixed target derivative](goal).

In notation: `HasDerivAt (fun s => deriv (fun t => Definitions.CsTargetFunctional m₁ γ (signedTwoParameterLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d₀.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ d₁.1) s t) (signedTwoParameterLaw Q ((μ₁.prod μ₂).withDensityᵥ d₀.2) ((μ₁.prod μ₂).withDensityᵥ d₁.2) s t)) 0) (targetSecondRaw μ₁ μ₂ μW P Q (Definitions.CsTargetFunctional m₁ γ) d₀ d₁) 0`. -/
lemma target_second_hasDeriv_from_slices {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞) (r : ℝ)
    (m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ)
    (γ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
    (hrep : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (hdom : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model phat qhat normG normK r Φ)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ) (d₀ d₁ : RawDirection (Z₁ × Z₂) W)
    (hbase : RegularBase μ₁ μ₂ μW M model phat qhat r P Q p q)
    (hl₀ : LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d₀)
    (hl₁ : LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d₁)
    (hrect : RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q d₀ d₁) :
    HasDerivAt (fun s => deriv (fun t => Definitions.CsTargetFunctional m₁ γ
      (signedTwoParameterLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d₀.1)
        (((μ₁.prod μ₂).prod μW).withDensityᵥ d₁.1) s t)
      (signedTwoParameterLaw Q ((μ₁.prod μ₂).withDensityᵥ d₀.2)
        ((μ₁.prod μ₂).withDensityᵥ d₁.2) s t)) 0)
      (targetSecondRaw μ₁ μ₂ μW P Q (Definitions.CsTargetFunctional m₁ γ) d₀ d₁) 0 := by
  obtain ⟨a,b,ha,hb,hPresented,B₀,B₁,B₂,hB₀,hB₁,hB₂,hmeas,hAE⟩ := hdom P Q p q hbase d₀ d₁ hl₀ hl₁ hrect
  let F : ℝ → ℝ → Z₁ → ℝ := fun s t z => Φ z
    (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d₀.1 d₁.1 s t)
      (Definitions.twoParameterDensity q d₀.2 d₁.2 s t) z).1
    (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d₀.1 d₁.1 s t)
      (Definitions.twoParameterDensity q d₀.2 d₁.2 s t) z).2
  have hout := dominated_mixed_derivative_at_zero μ₁ F B₀ B₁ B₂ a b ha hb hB₀ hB₁ hB₂ hmeas hAE
  have heq : (fun s => deriv (fun t => Definitions.CsTargetFunctional m₁ γ
      (signedTwoParameterLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d₀.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ d₁.1) s t)
      (signedTwoParameterLaw Q ((μ₁.prod μ₂).withDensityᵥ d₀.2) ((μ₁.prod μ₂).withDensityᵥ d₁.2) s t)) 0) =ᶠ[𝓝 0]
      (fun s => deriv (fun t => ∫ z, F s t z ∂μ₁) 0) := by
    filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with s hs
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds (show -b < (0 : ℝ) by linarith) hb] with t ht
    exact (hrep _ _ _ _ (rectangle_actual_admissible μ₁ μ₂ μW M model P Q p q d₀ d₁ a b s t hPresented
      (abs_lt.mpr hs).le (abs_lt.mpr ht).le)).2
  have hpath := hout.congr_of_eventuallyEq heq
  exact hpath.differentiableAt.hasDerivAt

/-- With [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [absolute integrability of the raw slice integrand and equality of its integral with the actual target at every admissible presentation for `μ₁ μ₂ μW M model m₁ γ Φ`](hyp:hrep); [one positive presented rectangle with integrable envelopes and the required measurable first and mixed second slice derivatives for each admitted direction pair for `μ₁ μ₂ μW M model phat qhat normG normK r Φ`](hyp:hdom), [The conclusion gives actual first signed-law path derivatives on local directions and iterated mixed derivatives on admitted regular rectangles at every regular base for `μ₁ μ₂ μW M model phat qhat normG normK (Definitions.CsTargetFunctional m₁ γ) r`](goal). -/
lemma target_C2_from_slice_hypotheses {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞) (r : ℝ)
    (m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ)
    (γ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
    (hrep : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (hdom : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model phat qhat normG normK r Φ) :
    Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model phat qhat normG normK
      (Definitions.CsTargetFunctional m₁ γ) r := by
  intro P Q p q hbase
  constructor
  · intro d hd
    obtain ⟨a,ha,hseg⟩ := hd.2
    have hr := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model P Q phat p qhat q d r a ha hseg
    exact target_first_hasDeriv_from_slices μ₁ μ₂ μW M model phat qhat normG normK r m₁ γ Φ
      hrep hdom P Q p q d d hbase hd hd hr
  · intro d₀ hd₀ d₁ hd₁ hr
    exact target_second_hasDeriv_from_slices μ₁ μ₂ μW M model phat qhat normG normK r m₁ γ Φ
      hrep hdom P Q p q d₀ d₁ hbase hd₀ hd₁ hr

end Papers.GeneralFunctional.TargetSliceRegularityComponents
