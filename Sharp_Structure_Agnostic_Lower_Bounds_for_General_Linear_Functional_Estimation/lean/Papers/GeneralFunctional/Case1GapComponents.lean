module
public import Papers.GeneralFunctional.Case1FeasibilityComponents
public import Papers.GeneralFunctional.GeneralUpperBiasComponents
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Papers.GeneralFunctional.Helpers.Modulation
public import Papers.GeneralFunctional.Helpers.Slices
public import Papers.GeneralFunctional.Helpers.TargetSlices
@[expose] public section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace Papers.GeneralFunctional.Case1GapComponents
/-- Assume [`a` is nonnegative](hyp:ha); [for every `x ∈ Icc 0 a`, `f` has derivative `(f' x)` at `x`](hyp:hf); [for every `x ∈ Icc 0 a`, `c` is at most `f' x`](hyp:hl). Then [A derivative lower bound gives `c * a ≤ f a - f 0`](goal). -/
lemma interval_derivative_lower (f f' : ℝ → ℝ) (a c : ℝ) (ha : 0 ≤ a)
    (hf : ∀ x ∈ Icc 0 a, HasDerivAt f (f' x) x)
    (hl : ∀ x ∈ Icc 0 a, c ≤ f' x) : c*a ≤ f a-f 0 := by
  have hc : ContinuousOn f (Icc 0 a) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ f (interior (Icc 0 a)) := fun x hx =>
    (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hge : ∀ x ∈ interior (Icc 0 a), c ≤ deriv f x := by
    intro x hx
    rw [(hf x (interior_subset hx)).deriv]
    exact hl x (interior_subset hx)
  simpa only [sub_zero] using (convex_Icc (0 : ℝ) a).mul_sub_le_image_sub_of_le_deriv hc hd hge
    0 ⟨le_rfl,ha⟩ a ⟨ha,le_rfl⟩ ha
/-- Assume [nonnegativity `0 ≤ a`](hyp:ha), and [nonnegativity `0 ≤ b`](hyp:hb), and [the pointwise derivative identities `∀ s ∈ Icc 0 a, ∀ t ∈ Icc 0 b, HasDerivAt (f s) (ft s t) t`](hyp:hft), and [the pointwise derivative identities `∀ t ∈ Icc 0 b, ∀ s ∈ Icc 0 a, HasDerivAt (fun s => ft s t) (fst s t) s`](hyp:hfst), and [the quantified bounds and implications `∀ s ∈ Icc 0 a, ∀ t ∈ Icc 0 b, c ≤ fst s t`](hyp:hl). Then [A mixed derivative lower bound on the rectangle gives the mixed finite-difference lower bound cab](goal).

The conclusion in notation is `c * a * b ≤ f a b - f 0 b - f a 0 + f 0 0`. -/
lemma rectangle_mixed_lower (f ft fst : ℝ → ℝ → ℝ) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hft : ∀ s ∈ Icc 0 a, ∀ t ∈ Icc 0 b, HasDerivAt (f s) (ft s t) t)
    (hfst : ∀ t ∈ Icc 0 b, ∀ s ∈ Icc 0 a, HasDerivAt (fun s => ft s t) (fst s t) s)
    (hl : ∀ s ∈ Icc 0 a, ∀ t ∈ Icc 0 b, c ≤ fst s t) :
    c*a*b ≤ f a b-f 0 b-f a 0+f 0 0 := by
  have hinner (t : ℝ) (ht : t ∈ Icc 0 b) : c*a ≤ ft a t-ft 0 t :=
    interval_derivative_lower (fun s => ft s t) (fun s => fst s t) a c ha (hfst t ht) (fun s hs => hl s hs t ht)
  have houter := interval_derivative_lower (fun t => f a t-f 0 t) (fun t => ft a t-ft 0 t) b (c*a) hb
    (fun t ht => (hft a ⟨ha,le_rfl⟩ t ht).sub (hft 0 ⟨le_rfl,ha⟩ t ht)) hinner
  linarith
/-- Assume [nonnegativity of `b`](hyp:hb); [nonnegativity of `L`](hyp:hL); [the quantified membership requirements `∀ t ∈ Set.Icc 0 b, HasDerivAt f (f' t) t`](hyp:hf); [the quantified membership requirements `∀ t ∈ Set.Icc 0 b, HasDerivAt f' (f'' t) t`](hyp:hf'); [the equality `f' 0 = 0`](hyp:hzero); [the quantified bounds `∀ t ∈ Set.Icc 0 b, |f'' t| ≤ L`](hyp:hbound). Then [The function change from zero to the indicated endpoint is bounded by the derivative-control constant times the squared endpoint](goal).

In notation: `|f b - f 0| ≤ L * b ^ 2`. -/
lemma interval_second_derivative_error (f f' f'' : ℝ → ℝ) (b L : ℝ) (hb : 0 ≤ b) (hL : 0 ≤ L)
    (hf : ∀ t ∈ Icc 0 b, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc 0 b, HasDerivAt f' (f'' t) t)
    (hzero : f' 0=0) (hbound : ∀ t ∈ Icc 0 b, |f'' t| ≤ L) : |f b-f 0| ≤ L*b^2 := by
  have hfirst (t : ℝ) (ht : t ∈ Icc 0 b) : |f' t| ≤ L*b := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun x hx => (hf' x hx).hasDerivWithinAt)
      (fun x hx => show ‖f'' x‖ ≤ L from by simpa only [Real.norm_eq_abs] using hbound x (Ico_subset_Icc_self hx)) t ht
    rw [hzero,sub_zero,Real.norm_eq_abs,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left ht.2 hL)
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (hf t ht).hasDerivWithinAt)
    (fun t ht => show ‖f' t‖ ≤ L*b from by simpa only [Real.norm_eq_abs] using hfirst t (Ico_subset_Icc_self ht)) b ⟨hb,le_rfl⟩
  simpa only [Real.norm_eq_abs,sub_zero,pow_two,mul_assoc] using h
/-- Assume [nonnegativity of `a`](hyp:ha); [nonnegativity of `b`](hyp:hb); [nonnegativity of `I`](hyp:hI); [the quantified membership requirements `∀ s ∈ Set.Icc 0 a, ∀ t ∈ Set.Icc 0 b, HasDerivAt (f s) (ft s t) t`](hyp:hft); [the quantified membership requirements `∀ t ∈ Set.Icc 0 b, ∀ s ∈ Set.Icc 0 a, HasDerivAt (fun s => ft s t) (fst s t) s`](hyp:hfst); [the quantified bounds `∀ s ∈ Set.Icc 0 a, ∀ t ∈ Set.Icc 0 b, I - 2 * L₃ * a₀ ≤ fst s t`](hyp:hcurv); [the equality `f a 0 = f 0 0`](hyp:haxis); [the numerical bounds `-(L₂ * b ^ 2) ≤ f 0 b - f 0 0`](hyp:herr); [the numerical bounds `L₂ * b ≤ I * a / 8`](hyp:hsmall₂); [the numerical bounds `L₃ * a₀ ≤ I / 16`](hyp:hsmall₃). Then [The rectangular target increase is at least one quarter of the positive mixed-curvature value times the two endpoint scales](goal).

In notation: `I * a * b / 4 ≤ f a b - f 0 0`. -/
lemma separation_of_rectangle (f ft fst : ℝ → ℝ → ℝ) (a b I L₂ L₃ a₀ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hI : 0 ≤ I)
    (hft : ∀ s ∈ Icc 0 a, ∀ t ∈ Icc 0 b, HasDerivAt (f s) (ft s t) t)
    (hfst : ∀ t ∈ Icc 0 b, ∀ s ∈ Icc 0 a, HasDerivAt (fun s => ft s t) (fst s t) s)
    (hcurv : ∀ s ∈ Icc 0 a, ∀ t ∈ Icc 0 b, I-2*L₃*a₀ ≤ fst s t)
    (haxis : f a 0=f 0 0) (herr : -(L₂*b^2) ≤ f 0 b-f 0 0)
    (hsmall₂ : L₂*b ≤ I*a/8) (hsmall₃ : L₃*a₀ ≤ I/16) : I*a*b/4 ≤ f a b-f 0 0 := by
  have hrect := rectangle_mixed_lower f ft fst a b (I-2*L₃*a₀) ha hb hft hfst hcurv
  rw [haxis] at hrect
  have he₂ := mul_le_mul_of_nonneg_right hsmall₂ hb
  have he₃ := mul_le_mul_of_nonneg_right hsmall₃ (mul_nonneg ha hb)
  nlinarith [mul_nonneg hI (mul_nonneg ha hb)]
/-- Assume [the nonnegative radiuss `εγ εα`](hyp:εγ,εα); [`L₁` is positive](hyp:hL₁); [`L₂` is positive](hyp:hL₂); [`Lχ₂` is positive](hyp:hLχ₂); [`Lχ₃` is nonnegative](hyp:hLχ₃); [`I` is positive](hyp:hI); [`a₀` is positive](hyp:ha₀); [`a₀` is at most `I/(16*(Lχ₃+1))`](hyp:hcap). Then [The selected scales are nonnegative and satisfy the curvature-error balances `Lχ₂ * ab.2 ≤ I * ab.1 / 8` and `Lχ₃ * a₀ ≤ I / 16`](goal). -/
lemma case1_separation_scale_bounds (εγ εα : ℝ≥0) (L₁ L₂ Lχ₂ Lχ₃ I a₀ : ℝ)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hLχ₂ : 0 < Lχ₂) (hLχ₃ : 0 ≤ Lχ₃)
    (hI : 0 < I) (ha₀ : 0 < a₀) (hcap : a₀ ≤ I/(16*(Lχ₃+1))) :
    let ab := Definitions.Case1Scales εγ εα L₁ L₂ Lχ₂ I a₀
    0 ≤ ab.1 ∧ 0 ≤ ab.2 ∧ Lχ₂*ab.2 ≤ I*ab.1/8 ∧ Lχ₃*a₀ ≤ I/16 := by
  let ab := Definitions.Case1Scales εγ εα L₁ L₂ Lχ₂ I a₀
  have hs := Case1FeasibilityComponents.scale_bounds εγ εα L₁ L₂ Lχ₂ I a₀ hL₁ hL₂ hLχ₂ hI ha₀
  have ha : 0 ≤ ab.1 := hs.1
  have hb : 0 ≤ ab.2 := hs.2.1
  have hbη : ab.2 ≤ min 1 (I/(8*(Lχ₂+1)))*ab.1 := min_le_right _ _
  have hη : min 1 (I/(8*(Lχ₂+1))) ≤ I/(8*(Lχ₂+1)) := min_le_right _ _
  have hdiv : ab.2 ≤ I*ab.1/(8*(Lχ₂+1)) := by
    simpa only [div_mul_eq_mul_div] using hbη.trans (mul_le_mul_of_nonneg_right hη ha)
  have hnum := (le_div_iff₀ (by positivity : 0 < 8*(Lχ₂+1))).mp hdiv
  have hcap' := (le_div_iff₀ (by positivity : 0 < 16*(Lχ₃+1))).mp hcap
  refine ⟨ha,hb,?_,?_⟩
  · nlinarith
  · nlinarith

/-- Assume [positivity of `a`](hyp:ha); [absolute integrability (`Integrable B₀ μ`)](hyp:hB₀); [absolute integrability (`Integrable B₁ μ`)](hyp:hB₁); [the quantified measurability, bound requirements `∀ (t : ℝ), |t| ≤ a → AEStronglyMeasurable (F t) μ`](hyp:hF); [almost-everywhere strong measurability (`AEStronglyMeasurable (fun x => deriv (fun t => F t x) 0) μ`)](hyp:hD); [existence of the indicated parameter derivative almost everywhere (`∀ᵐ (x : X) ∂μ, ∀ (t : ℝ), |t| ≤ a → HasDerivAt (fun t => F t x) (deriv (fun t => F t x) t) t ∧ |F t x| ≤ B₀ x ∧ |deriv (fun t => F t x) t| ≤ B₁ x`)](hyp:hAE). Then [The derivative at zero of the parameter integral equals the integral of the pointwise derivative at zero](goal).

In notation: `HasDerivAt (fun t => ∫ (x : X), F t x ∂μ) (∫ (x : X), deriv (fun t => F t x) 0 ∂μ) 0`. -/
lemma dominated_derivative_at_zero {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (F : ℝ → X → ℝ) (B₀ B₁ : X → ℝ) (a : ℝ) (ha : 0 < a)
    (hB₀ : Integrable B₀ μ) (hB₁ : Integrable B₁ μ)
    (hF : ∀ t : ℝ, |t| ≤ a → AEStronglyMeasurable (F t) μ)
    (hD : AEStronglyMeasurable (fun x => deriv (fun t => F t x) 0) μ)
    (hAE : ∀ᵐ x ∂μ, ∀ t : ℝ, |t| ≤ a →
      HasDerivAt (fun t => F t x) (deriv (fun t => F t x) t) t ∧
      |F t x| ≤ B₀ x ∧ |deriv (fun t => F t x) t| ≤ B₁ x) :
    HasDerivAt (fun t => ∫ x, F t x ∂μ) (∫ x, deriv (fun t => F t x) 0 ∂μ) 0 := by
  have hn : Ioo (-a) a ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) ha
  have hFm : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) μ := by
    filter_upwards [hn] with t ht
    exact hF t (abs_lt.mpr ht).le
  have hFi : Integrable (F 0) μ := hB₀.mono' (hF 0 (by simpa using ha.le))
    (hAE.mono fun x hx => by simpa only [Real.norm_eq_abs] using (hx 0 (by simpa using ha.le)).2.1)
  have hbound : ∀ᵐ x ∂μ, ∀ t ∈ Ioo (-a) a, ‖deriv (fun t => F t x) t‖ ≤ B₁ x := by
    filter_upwards [hAE] with x hx
    intro t ht
    simpa only [Real.norm_eq_abs] using (hx t (abs_lt.mpr ht).le).2.2
  have hdiff : ∀ᵐ x ∂μ, ∀ t ∈ Ioo (-a) a, HasDerivAt (fun t => F t x) (deriv (fun t => F t x) t) t := by
    filter_upwards [hAE] with x hx
    intro t ht
    exact (hx t (abs_lt.mpr ht).le).1
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := F) (F' := fun t x => deriv (fun t => F t x) t) (bound := B₁)
    (s := Ioo (-a) a) hn hFm hFi hD hbound hB₁ hdiff).2
/-- Assume [positivity `0 < a`](hyp:ha), and [positivity `0 < b`](hyp:hb), and [integrability expressed by `Integrable B₀ μ`](hyp:hB₀), and [integrability expressed by `Integrable B₁ μ`](hyp:hB₁), and [integrability expressed by `Integrable B₂ μ`](hyp:hB₂), and [the quantified bounds and implications `∀ s t : ℝ, |s| ≤ a → |t| ≤ b → AEStronglyMeasurable (F s t) μ ∧ AEStronglyMeasurable (fun x => deriv (fun v => F s v x) t) μ ∧ AEStronglyMeasurable (fun x => deriv (fun u => deriv (fun v => F u v x) t) s) μ`](hyp:hmeas), and [the almost-everywhere identities `∀ᵐ x ∂μ, ∀ s t : ℝ, |s| ≤ a → |t| ≤ b → HasDerivAt (fun v => F s v x) (deriv (fun v => F s v x) t) t ∧ HasDerivAt (fun u => deriv (fun v => F u v x) t) (deriv (fun u => deriv (fun v => F u v x) t) s) s ∧ |F s t x| ≤ B₀ x ∧ |deriv (fun v => F s v x) t| ≤ B₁ x ∧ |deriv (fun u => deriv (fun v => F u v x) t) s| ≤ B₂ x`](hyp:hAE). Then [The mixed derivative at zero passes through the integral with the displayed integrable mixed derivative](goal).

The conclusion in notation is `HasDerivAt (fun s => deriv (fun t => ∫ (x : X), F s t x ∂μ) 0) (∫ (x : X), deriv (fun s => deriv (fun t => F s t x) 0) 0 ∂μ) 0`. -/
lemma dominated_mixed_derivative_at_zero {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (F : ℝ → ℝ → X → ℝ) (B₀ B₁ B₂ : X → ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hB₀ : Integrable B₀ μ) (hB₁ : Integrable B₁ μ) (hB₂ : Integrable B₂ μ)
    (hmeas : ∀ s t : ℝ, |s| ≤ a → |t| ≤ b →
      AEStronglyMeasurable (F s t) μ ∧
      AEStronglyMeasurable (fun x => deriv (fun v => F s v x) t) μ ∧
      AEStronglyMeasurable (fun x => deriv (fun u => deriv (fun v => F u v x) t) s) μ)
    (hAE : ∀ᵐ x ∂μ, ∀ s t : ℝ, |s| ≤ a → |t| ≤ b →
      HasDerivAt (fun v => F s v x) (deriv (fun v => F s v x) t) t ∧
      HasDerivAt (fun u => deriv (fun v => F u v x) t) (deriv (fun u => deriv (fun v => F u v x) t) s) s ∧
      |F s t x| ≤ B₀ x ∧ |deriv (fun v => F s v x) t| ≤ B₁ x ∧
      |deriv (fun u => deriv (fun v => F u v x) t) s| ≤ B₂ x) :
    HasDerivAt (fun s => deriv (fun t => ∫ x, F s t x ∂μ) 0)
      (∫ x, deriv (fun s => deriv (fun t => F s t x) 0) 0 ∂μ) 0 := by
  have hinner (s : ℝ) (hs : |s| ≤ a) : deriv (fun t => ∫ x, F s t x ∂μ) 0 =
      ∫ x, deriv (fun t => F s t x) 0 ∂μ := by
    apply HasDerivAt.deriv
    apply dominated_derivative_at_zero μ (F s) B₀ B₁ b hb hB₀ hB₁
      (fun t ht => (hmeas s t hs ht).1) (hmeas s 0 hs (by simpa using hb.le)).2.1
    filter_upwards [hAE] with x hx
    intro t ht
    exact ⟨(hx s t hs ht).1,(hx s t hs ht).2.2.1,(hx s t hs ht).2.2.2.1⟩
  have hout : HasDerivAt (fun s => ∫ x, deriv (fun t => F s t x) 0 ∂μ)
      (∫ x, deriv (fun s => deriv (fun t => F s t x) 0) 0 ∂μ) 0 := by
    apply dominated_derivative_at_zero μ (fun s x => deriv (fun t => F s t x) 0) B₁ B₂ a ha hB₁ hB₂
      (fun s hs => (hmeas s 0 hs (by simpa using hb.le)).2.1) (hmeas 0 0 (by simpa using ha.le) (by simpa using hb.le)).2.2
    filter_upwards [hAE] with x hx
    intro s hs
    exact ⟨(hx s 0 hs (by simpa using hb.le)).2.1,(hx s 0 hs (by simpa using hb.le)).2.2.2.1,(hx s 0 hs (by simpa using hb.le)).2.2.2.2⟩
  apply hout.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with s hs
  exact hinner s (abs_lt.mpr hs).le

/-- Assume [existence of probability endpoints realizing every raw affine density in the parameter rectangle (`PresentedRectangle μ₁ μ₂ μW M model P Q p q d₀ d₁ a b`)](hyp:hrect); [the numerical bounds `|s| ≤ a`](hyp:hs); [the numerical bounds `|t| ≤ b`](hyp:ht). Then [The actual two-parameter signed-path laws admit their literal two-parameter density presentation](goal).

In notation: `Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model (signedTwoParameterLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d₀.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ d₁.1) s t) (signedTwoParameterLaw Q ((μ₁.prod μ₂).withDensityᵥ d₀.2) ((μ₁.prod μ₂).withDensityᵥ d₁.2) s t) (Definitions.twoParameterDensity p d₀.1 d₁.1 s t) (Definitions.twoParameterDensity q d₀.2 d₁.2 s t)`. -/
lemma rectangle_actual_admissible {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W) (a b s t : ℝ)
    (hrect : PresentedRectangle μ₁ μ₂ μW M model P Q p q d₀ d₁ a b)
    (hs : |s| ≤ a) (ht : |t| ≤ b) :
    Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
      (signedTwoParameterLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d₀.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ d₁.1) s t)
      (signedTwoParameterLaw Q ((μ₁.prod μ₂).withDensityᵥ d₀.2) ((μ₁.prod μ₂).withDensityᵥ d₁.2) s t)
      (Definitions.twoParameterDensity p d₀.1 d₁.1 s t) (Definitions.twoParameterDensity q d₀.2 d₁.2 s t) := by
  obtain ⟨R,S,hR,hS,hAd⟩ := hrect s t hs ht
  obtain ⟨R₀,S₀,hR₀,hS₀,_⟩ := hrect s 0 hs (by simpa using (abs_nonneg t).trans ht)
  have hp₀ := signedPathLaw_realizes P (((μ₁.prod μ₂).prod μW).withDensityᵥ d₀.1) s
    ⟨R₀,by simpa only [zero_smul,add_zero] using hR₀⟩
  have hq₀ := signedPathLaw_realizes Q ((μ₁.prod μ₂).withDensityᵥ d₀.2) s
    ⟨S₀,by simpa only [zero_smul,add_zero] using hS₀⟩
  have hp := signedPathLaw_realizes (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d₀.1) s)
    (((μ₁.prod μ₂).prod μW).withDensityᵥ d₁.1) t ⟨R,by rw [hp₀]; exact hR⟩
  have hq := signedPathLaw_realizes (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d₀.2) s)
    ((μ₁.prod μ₂).withDensityᵥ d₁.2) t ⟨S,by rw [hq₀]; exact hS⟩
  rw [hp₀] at hp
  rw [hq₀] at hq
  have heqP : signedTwoParameterLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d₀.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ d₁.1) s t=R :=
    Case1FeasibilityComponents.probability_eq_of_signed _ _ (hp.trans hR.symm)
  have heqQ : signedTwoParameterLaw Q ((μ₁.prod μ₂).withDensityᵥ d₀.2) ((μ₁.prod μ₂).withDensityᵥ d₁.2) s t=S :=
    Case1FeasibilityComponents.probability_eq_of_signed _ _ (hq.trans hS.symm)
  rw [heqP,heqQ]
  exact hAd

variable {Z₁ Z₂ W : Type*}
/-- [The exact identity `sliceTargetFirst Φ p q (modulateRaw ψ d) z = ψ z * sliceTargetFirst Φ p q d z` holds](goal). -/
lemma slice_first_modulation
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (ψ : Z₁ → ℝ) (z : Z₁) :
    sliceTargetFirst Φ p q (modulateRaw ψ d) z=ψ z*sliceTargetFirst Φ p q d z := by
  let f : ℝ → ℝ := fun t => Φ z
    (Definitions.ConditionalDensitySlices (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z).1
    (Definitions.ConditionalDensitySlices (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z).2
  have heq : (fun t => Φ z
      (Definitions.ConditionalDensitySlices (Definitions.affineDensity p (modulateRaw ψ d).1 t) (Definitions.affineDensity q (modulateRaw ψ d).2 t) z).1
      (Definitions.ConditionalDensitySlices (Definitions.affineDensity p (modulateRaw ψ d).1 t) (Definitions.affineDensity q (modulateRaw ψ d).2 t) z).2) =
      (fun t => f (t*ψ z)) := by
    funext t
    exact SlicePathComponents.coupled_affine_modulation Φ (fun x zw => p ((x,zw.1),zw.2)) (fun x zw => d.1 ((x,zw.1),zw.2))
      (fun x y => q (x,y)) (fun x y => d.2 (x,y)) ψ t z
  change deriv _ 0=ψ z*deriv f 0
  rw [heq]
  simpa only [mul_comm,mul_zero,smul_eq_mul] using deriv_comp_mul_left (ψ z) f 0
/-- [Common modulation multiplies the mixed slice derivative by the square of the modulation](goal). -/
lemma slice_second_modulation
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W) (ψ : Z₁ → ℝ) (z : Z₁) :
    sliceTargetSecond Φ p q (modulateRaw ψ d₀) (modulateRaw ψ d₁) z=ψ z^2*sliceTargetSecond Φ p q d₀ d₁ z := by
  let f : ℝ → ℝ → ℝ := fun s t => Φ z
    (Definitions.ConditionalDensitySlices (Definitions.affineDensity (Definitions.affineDensity p d₀.1 s) d₁.1 t)
      (Definitions.affineDensity (Definitions.affineDensity q d₀.2 s) d₁.2 t) z).1
    (Definitions.ConditionalDensitySlices (Definitions.affineDensity (Definitions.affineDensity p d₀.1 s) d₁.1 t)
      (Definitions.affineDensity (Definitions.affineDensity q d₀.2 s) d₁.2 t) z).2
  have heq (s t : ℝ) : Φ z
      (Definitions.ConditionalDensitySlices (Definitions.affineDensity (Definitions.affineDensity p (modulateRaw ψ d₀).1 s) (modulateRaw ψ d₁).1 t)
        (Definitions.affineDensity (Definitions.affineDensity q (modulateRaw ψ d₀).2 s) (modulateRaw ψ d₁).2 t) z).1
      (Definitions.ConditionalDensitySlices (Definitions.affineDensity (Definitions.affineDensity p (modulateRaw ψ d₀).1 s) (modulateRaw ψ d₁).1 t)
        (Definitions.affineDensity (Definitions.affineDensity q (modulateRaw ψ d₀).2 s) (modulateRaw ψ d₁).2 t) z).2 = f (s*ψ z) (t*ψ z) := by
    dsimp only [f,Definitions.ConditionalDensitySlices]
    congr 1
    · funext zw
      simp only [Definitions.affineDensity,modulateRaw]
      ring
    · funext y
      simp only [Definitions.affineDensity,modulateRaw]
      ring
  unfold sliceTargetSecond sliceTargetFirst
  simp_rw [heq]
  exact mixed_deriv_rescaled f (ψ z)
/-- With [strict positivity of `m`](hyp:hm); [measurability, pairwise disjointness and full coverage of the paired cells for `B`](hyp:hB); [absolute integrability of `(sliceTargetFirst Φ p q d)` under `μ₁`](hyp:hw); [for every `(j : Fin m × Bool)`, the equality `∫ (z : Z₁) in B j, sliceTargetFirst Φ p q d z ∂μ₁ = (↑(2 * m))⁻¹ * ∫ (z : Z₁), sliceTargetFirst Φ p q d z ∂μ₁`](hyp:hbal), [The exact identity `∫ (z : Z₁), sliceTargetFirst Φ p q (modulateRaw (Definitions.GeneralPairedBump m hm B hB signs) d) z ∂μ₁ = 0` holds](goal). -/
lemma paired_slice_first_integral_zero [MeasurableSpace Z₁]
    (μ₁ : Measure Z₁) (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ) (d : RawDirection (Z₁ × Z₂) W)
    {m : ℕ} (hm : 0 < m) (B : Fin m × Bool → Set Z₁) (hB : Definitions.IsPairedPartition B) (signs : Fin m → Bool)
    (hw : Integrable (sliceTargetFirst Φ p q d) μ₁)
    (hbal : ∀ j, (∫ z in B j, sliceTargetFirst Φ p q d z ∂μ₁)=((2*m : ℕ) : ℝ)⁻¹*(∫ z, sliceTargetFirst Φ p q d z ∂μ₁)) :
    (∫ z, sliceTargetFirst Φ p q (modulateRaw (Definitions.GeneralPairedBump m hm B hB signs) d) z ∂μ₁)=0 := by
  simp_rw [slice_first_modulation]
  exact (PairedBumpComponents.weighted_bump_integrable_centered μ₁ hm B hB signs _ hw
    (fun i => (hbal (i,true)).trans (hbal (i,false)).symm)).2

/-- [The signed path at time zero is its anchor law](goal). -/
lemma signedPathLaw_time_zero {X : Type*} [MeasurableSpace X] (P : ProbabilityMeasure X) (G : SignedMeasure X) :
    signedPathLaw P G 0=P := by
  apply Case1FeasibilityComponents.probability_eq_of_signed
  simpa only [zero_smul,add_zero] using signedPathLaw_realizes P G 0 ⟨P,by simp⟩
/-- Assume [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [integrability of the actual raw target slice and equality of the target with its first-coordinate integral for every admissible presentation (`Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ`)](hyp:hrep), and [integrable local envelopes and genuine first and mixed slice derivatives, with their required measurability, on the admitted finite-direction rectangles at every regular base (`Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model phat qhat normG normK r Φ`)](hyp:hdom), and [admissibility and both essential density distances lying within the anchor cap (`RegularBase μ₁ μ₂ μW M model phat qhat r P Q p q`)](hyp:hbase), and [finite direction size together with a positive feasible regular segment (`LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d₀`)](hyp:hl₀), and [finite direction size together with a positive feasible regular segment (`LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d₁`)](hyp:hl₁), and [a positive presented rectangle whose raw densities stay within the anchor neighborhood (`RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q d₀ d₁`)](hyp:hrect). Then [The first raw target derivative is the integral of the first slice derivative](goal).

The conclusion in notation is `targetFirstRaw μ₁ μ₂ μW P Q (Definitions.CsTargetFunctional m₁ γ) d₁ = ∫ (z : Z₁), sliceTargetFirst Φ p q d₁ z ∂μ₁`. -/
lemma target_first_as_slice_integral {Z₁ Z₂ W : Type*}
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
    targetFirstRaw μ₁ μ₂ μW P Q (Definitions.CsTargetFunctional m₁ γ) d₁ =
      ∫ z, sliceTargetFirst Φ p q d₁ z ∂μ₁ := by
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
  change deriv _ 0= _
  rw [hpath.deriv]
  congr 1
  funext z
  simp only [F,sliceTargetFirst]
  congr 1
  funext t
  have hp₀ : Definitions.twoParameterDensity p d₀.1 d₁.1 0 t=Definitions.affineDensity p d₁.1 t := by
    funext x
    simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
  have hq₀ : Definitions.twoParameterDensity q d₀.2 d₁.2 0 t=Definitions.affineDensity q d₁.2 t := by
    funext x
    simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
  rw [hp₀,hq₀]
/-- Assume [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [the target equals an integrable outer integral of the designated raw slice functional for every admissible presentation (`Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ`)](hyp:hrep); [admitted finite-norm rectangles have local integrable envelopes for the slice integrand and its genuine first and mixed derivatives (`Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model phat qhat normG normK r Φ`)](hyp:hdom); [the base presentation is admissible and both density distances obey the stated neighborhood cap (`RegularBase μ₁ μ₂ μW M model phat qhat r P Q p q`)](hyp:hbase); [the direction `d₀` has finite size and a positive feasible affine segment (`LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d₀`)](hyp:hl₀); [the direction `d₁` has finite size and a positive feasible affine segment (`LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d₁`)](hyp:hl₁); [a positive two-sided parameter rectangle realizes admissible probability laws with literal affine densities staying within both specified anchor-distance caps (`RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q d₀ d₁`)](hyp:hrect). Then [The raw mixed target derivative equals the outer integral of its mixed slice derivative](goal). -/
lemma target_second_as_slice_integral {Z₁ Z₂ W : Type*}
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
    targetSecondRaw μ₁ μ₂ μW P Q (Definitions.CsTargetFunctional m₁ γ) d₀ d₁ =
      ∫ z, sliceTargetSecond Φ p q d₀ d₁ z ∂μ₁ := by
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
  change deriv _ 0= _
  rw [hpath.deriv]
  rfl

variable {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
/-- Assume [probability-law realizations of the exact two-parameter signed sums with admissible literal raw density presentations throughout the closed rectangle (`PresentedRectangle μ₁ μ₂ μW M model P Q p q d e ct ct`)](hyp:hrect), and [the identity `(R : Measure _).toSignedMeasure=(P : Measure _).toSignedMeasure+s • (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)+t • (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1)`](hyp:hR), and [the identity `(S : Measure _).toSignedMeasure=(Q : Measure _).toSignedMeasure+s • ((μ₁.prod μ₂).withDensityᵥ d.2)+t • ((μ₁.prod μ₂).withDensityᵥ e.2)`](hyp:hS), and [the quantitative bound `|s|+a ≤ ct`](hyp:hs), and [the quantitative bound `|t|+b ≤ ct`](hyp:ht). Then [Rebasing at the displayed two-parameter density pair preserves a presented rectangle with the stated shifted radii](goal).

The conclusion in notation is `PresentedRectangle μ₁ μ₂ μW M model R S (Definitions.twoParameterDensity p d.1 e.1 s t) (Definitions.twoParameterDensity q d.2 e.2 s t) d e a b`. -/
lemma shifted_presented_rectangle
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P R : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q S : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ) (d e : RawDirection (Z₁ × Z₂) W)
    (ct s t a b : ℝ)
    (hrect : PresentedRectangle μ₁ μ₂ μW M model P Q p q d e ct ct)
    (hR : (R : Measure _).toSignedMeasure=(P : Measure _).toSignedMeasure+s • (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)+t • (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1))
    (hS : (S : Measure _).toSignedMeasure=(Q : Measure _).toSignedMeasure+s • ((μ₁.prod μ₂).withDensityᵥ d.2)+t • ((μ₁.prod μ₂).withDensityᵥ e.2))
    (hs : |s|+a ≤ ct) (ht : |t|+b ≤ ct) :
    PresentedRectangle μ₁ μ₂ μW M model R S
      (Definitions.twoParameterDensity p d.1 e.1 s t) (Definitions.twoParameterDensity q d.2 e.2 s t) d e a b := by
  intro u v hu hv
  have hsu : |s+u| ≤ ct := (abs_add_le s u).trans (by linarith)
  have htv : |t+v| ≤ ct := (abs_add_le t v).trans (by linarith)
  obtain ⟨R',S',hR',hS',hAd⟩ := hrect (s+u) (t+v) hsu htv
  refine ⟨R',S',?_,?_,?_⟩
  · rw [hR',hR,add_smul,add_smul]
    abel
  · rw [hS',hS,add_smul,add_smul]
    abel
  · have hp : Definitions.twoParameterDensity (Definitions.twoParameterDensity p d.1 e.1 s t) d.1 e.1 u v =
        Definitions.twoParameterDensity p d.1 e.1 (s+u) (t+v) := by
      funext x; dsimp only [Definitions.twoParameterDensity]; ring
    have hq : Definitions.twoParameterDensity (Definitions.twoParameterDensity q d.2 e.2 s t) d.2 e.2 u v =
        Definitions.twoParameterDensity q d.2 e.2 (s+u) (t+v) := by
      funext x; dsimp only [Definitions.twoParameterDensity]; ring
    rw [hp,hq]
    exact hAd
/-- With [measurability of `d.1`](hyp:hmd); [measurability of `e.1`](hyp:hme); [measurability of `d.2`](hyp:hkd); [measurability of `e.2`](hyp:hke); [the bound `eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1` and the bound `eLpNorm d.2 ⊤ (μ₁.prod μ₂) ≤ 1`](hyp:hnd); [the bound `eLpNorm e.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1` and the bound `eLpNorm e.2 ⊤ (μ₁.prod μ₂) ≤ 1`](hyp:hne); [strict positivity of `a₀`](hyp:ha₀); [the bound `|s| ≤ a₀`](hyp:hs); [the bound `|t| ≤ a₀`](hyp:ht); [the bound `4 * a₀ ≤ r`](hyp:hr); [the bound `4 * a₀ ≤ ct`](hyp:hct); [actual probability-law pairs realizing the signed affine sums and admissible literal two-direction density presentations throughout the specified closed rectangle for `μ₁ μ₂ μW M model P Q p q d e ct ct`](hyp:hrect); [the equality `(↑R).toSignedMeasure = (↑P).toSignedMeasure + s • ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1 + t • ((μ₁.prod μ₂).prod μW).withDensityᵥ e.1`](hyp:hR); [the equality `(↑S).toSignedMeasure = (↑Q).toSignedMeasure + s • (μ₁.prod μ₂).withDensityᵥ d.2 + t • (μ₁.prod μ₂).withDensityᵥ e.2`](hyp:hS), [The conclusion gives a positive presented rectangle whose two density distances remain within the anchor neighborhood for `μ₁ μ₂ μW M model p q r R S (Definitions.twoParameterDensity p d.1 e.1 s t) (Definitions.twoParameterDensity q d.2 e.2 s t) d e`](goal). -/
lemma shifted_regular_rectangle
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P R : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q S : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ) (d e : RawDirection (Z₁ × Z₂) W)
    (hmd : Measurable d.1) (hme : Measurable e.1) (hkd : Measurable d.2) (hke : Measurable e.2)
    (hnd : eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧ eLpNorm d.2 ⊤ (μ₁.prod μ₂) ≤ 1)
    (hne : eLpNorm e.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧ eLpNorm e.2 ⊤ (μ₁.prod μ₂) ≤ 1)
    (r ct a₀ s t : ℝ) (ha₀ : 0 < a₀) (hs : |s| ≤ a₀) (ht : |t| ≤ a₀) (hr : 4*a₀ ≤ r) (hct : 4*a₀ ≤ ct)
    (hrect : PresentedRectangle μ₁ μ₂ μW M model P Q p q d e ct ct)
    (hR : (R : Measure _).toSignedMeasure=(P : Measure _).toSignedMeasure+s • (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)+t • (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1))
    (hS : (S : Measure _).toSignedMeasure=(Q : Measure _).toSignedMeasure+s • ((μ₁.prod μ₂).withDensityᵥ d.2)+t • ((μ₁.prod μ₂).withDensityᵥ e.2)) :
    RegularRectangle μ₁ μ₂ μW M model p q r R S
      (Definitions.twoParameterDensity p d.1 e.1 s t) (Definitions.twoParameterDensity q d.2 e.2 s t) d e := by
  refine ⟨a₀,a₀,ha₀,ha₀,shifted_presented_rectangle μ₁ μ₂ μW M model P R Q S p q d e ct s t a₀ a₀ hrect hR hS (by linarith) (by linarith),?_⟩
  intro u v hu hv
  have hbudget : |s+u|+|t+v| ≤ r := by linarith [abs_add_le s u,abs_add_le t v]
  have hp : Definitions.twoParameterDensity (Definitions.twoParameterDensity p d.1 e.1 s t) d.1 e.1 u v =
      Definitions.twoParameterDensity p d.1 e.1 (s+u) (t+v) := by
    funext x; dsimp only [Definitions.twoParameterDensity]; ring
  have hq : Definitions.twoParameterDensity (Definitions.twoParameterDensity q d.2 e.2 s t) d.2 e.2 u v =
      Definitions.twoParameterDensity q d.2 e.2 (s+u) (t+v) := by
    funext x; dsimp only [Definitions.twoParameterDensity]; ring
  rw [hp,hq]
  exact ⟨(Case1FeasibilityComponents.two_parameter_distance _ p d.1 e.1 hmd hme hnd.1 hne.1 (s+u) (t+v)).trans (ENNReal.ofReal_le_ofReal hbudget),
    (Case1FeasibilityComponents.two_parameter_distance _ q d.2 e.2 hkd hke hnd.2 hne.2 (s+u) (t+v)).trans (ENNReal.ofReal_le_ofReal hbudget)⟩
/-- With [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d`](hyp:hd); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e`](hyp:he); [a positive presented rectangle whose two density distances remain within the anchor neighborhood for `μ₁ μ₂ μW M model phat qhat r P Q p q d e`](hyp:hrect), [The conclusion gives finite direction size and a positive feasible segment at the specified base for `μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d` and finite direction size and a positive feasible segment at the specified base for `μ₁ μ₂ μW M model phat qhat normG normK r P Q p q e`](goal). -/
lemma regular_rectangle_local_directions
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (phat p : (Z₁ × Z₂) × W → ℝ) (qhat q : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (d e : RawDirection (Z₁ × Z₂) W) (r : ℝ)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (he : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e)
    (hrect : RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q d e) :
    LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d ∧
    LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q e := by
  obtain ⟨a,b,ha,hb,hpresented,hbounds⟩ := hrect
  constructor
  · refine ⟨hd,a,ha,?_⟩
    intro s hs
    obtain ⟨R,S,hR,hS,hAd⟩ := hpresented s 0 hs (by simpa using hb.le)
    have hD := hbounds s 0 hs (by simpa using hb.le)
    have hp : Definitions.twoParameterDensity p d.1 e.1 s 0=Definitions.affineDensity p d.1 s := by funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    have hq : Definitions.twoParameterDensity q d.2 e.2 s 0=Definitions.affineDensity q d.2 s := by funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    rw [hp,hq] at hAd hD
    simp only [zero_smul,add_zero] at hR hS
    exact ⟨R,S,hR,hS,hAd,hD⟩
  · refine ⟨he,b,hb,?_⟩
    intro t ht
    obtain ⟨R,S,hR,hS,hAd⟩ := hpresented 0 t (by simpa using ha.le) ht
    have hD := hbounds 0 t (by simpa using ha.le) ht
    have hp : Definitions.twoParameterDensity p d.1 e.1 0 t=Definitions.affineDensity p e.1 t := by funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    have hq : Definitions.twoParameterDensity q d.2 e.2 0 t=Definitions.affineDensity q e.2 t := by funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    rw [hp,hq] at hAd hD
    simp only [zero_smul,add_zero] at hR hS
    exact ⟨R,S,hR,hS,hAd,hD⟩
/-- Assume [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d`)](hyp:hd), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e`)](hyp:he), and [the quantitative bound `eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧ eLpNorm d.2 ⊤ (μ₁.prod μ₂) ≤ 1`](hyp:hnd), and [the quantitative bound `eLpNorm e.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧ eLpNorm e.2 ⊤ (μ₁.prod μ₂) ≤ 1`](hyp:hne), and [positivity `0 < a₀`](hyp:ha₀), and [the quantitative bound `|s| ≤ a₀`](hyp:hs), and [the quantitative bound `|t| ≤ a₀`](hyp:ht), and [the quantitative bound `4*a₀ ≤ r`](hyp:hr), and [the quantitative bound `4*a₀ ≤ ct`](hyp:hct), and [probability-law realizations of the exact two-parameter signed sums with admissible literal raw density presentations throughout the closed rectangle (`PresentedRectangle μ₁ μ₂ μW M model P Q p q d e ct ct`)](hyp:hrect). Then [The displayed two-parameter shifted laws and literal densities form a regular base, both original directions are local there, and their ordered pair admits a regular rectangle there](goal).

The conclusion in notation is `have R := signedTwoParameterLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) s t; have S := signedTwoParameterLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) ((μ₁.prod μ₂).withDensityᵥ e.2) s t; have ps := Definitions.twoParameterDensity p d.1 e.1 s t; have qs := Definitions.twoParameterDensity q d.2 e.2 s t; RegularBase μ₁ μ₂ μW M model p q r R S ps qs ∧ LocalDirection μ₁ μ₂ μW M model p q normG normK r R S ps qs d ∧ LocalDirection μ₁ μ₂ μW M model p q normG normK r R S ps qs e ∧ RegularRectangle μ₁ μ₂ μW M model p q r R S ps qs d e`. -/
lemma actual_shifted_domains
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (d e : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (he : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e)
    (hnd : eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧ eLpNorm d.2 ⊤ (μ₁.prod μ₂) ≤ 1)
    (hne : eLpNorm e.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧ eLpNorm e.2 ⊤ (μ₁.prod μ₂) ≤ 1)
    (r ct a₀ s t : ℝ) (ha₀ : 0 < a₀) (hs : |s| ≤ a₀) (ht : |t| ≤ a₀) (hr : 4*a₀ ≤ r) (hct : 4*a₀ ≤ ct)
    (hrect : PresentedRectangle μ₁ μ₂ μW M model P Q p q d e ct ct) :
    let R := signedTwoParameterLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) s t
    let S := signedTwoParameterLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) ((μ₁.prod μ₂).withDensityᵥ e.2) s t
    let ps := Definitions.twoParameterDensity p d.1 e.1 s t
    let qs := Definitions.twoParameterDensity q d.2 e.2 s t
    RegularBase μ₁ μ₂ μW M model p q r R S ps qs ∧
    LocalDirection μ₁ μ₂ μW M model p q normG normK r R S ps qs d ∧
    LocalDirection μ₁ μ₂ μW M model p q normG normK r R S ps qs e ∧
    RegularRectangle μ₁ μ₂ μW M model p q r R S ps qs d e := by
  let R := signedTwoParameterLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) s t
  let S := signedTwoParameterLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) ((μ₁.prod μ₂).withDensityᵥ e.2) s t
  have hsct : |s| ≤ ct := by linarith
  have htct : |t| ≤ ct := by linarith
  have hR := signedTwoParameterLaw_realizes P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)
    (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) ct
    (fun u v hu hv => by obtain ⟨A,B,hA,_hB,_hAd⟩ := hrect u v hu hv; exact ⟨A,hA⟩) s t hsct htct
  have hS := signedTwoParameterLaw_realizes Q ((μ₁.prod μ₂).withDensityᵥ d.2)
    ((μ₁.prod μ₂).withDensityᵥ e.2) ct
    (fun u v hu hv => by obtain ⟨A,B,_hA,hB,_hAd⟩ := hrect u v hu hv; exact ⟨B,hB⟩) s t hsct htct
  have hReg := shifted_regular_rectangle μ₁ μ₂ μW M model P R Q S p q d e hd.1 he.1 hd.2.2.1 he.2.2.1
    hnd hne r ct a₀ s t ha₀ hs ht hr hct hrect hR hS
  have hLocal := regular_rectangle_local_directions μ₁ μ₂ μW M model R S p
    (Definitions.twoParameterDensity p d.1 e.1 s t) q (Definitions.twoParameterDensity q d.2 e.2 s t)
    normG normK d e r hd he hReg
  have hAd := Case1GapComponents.rectangle_actual_admissible μ₁ μ₂ μW M model P Q p q d e ct ct s t hrect hsct htct
  have hbudget : |s|+|t| ≤ r := by linarith
  have hDP := (Case1FeasibilityComponents.two_parameter_distance _ p d.1 e.1 hd.1 he.1 hnd.1 hne.1 s t).trans (ENNReal.ofReal_le_ofReal hbudget)
  have hDQ := (Case1FeasibilityComponents.two_parameter_distance _ q d.2 e.2 hd.2.2.1 he.2.2.1 hnd.2 hne.2 s t).trans (ENNReal.ofReal_le_ofReal hbudget)
  exact ⟨⟨hAd,hDP,hDQ⟩,hLocal.1,hLocal.2,hReg⟩
/-- Assume [for every `a b : ℝ`, `|a|` is at most `ct` implies `|b|` is at most `ct` implies there exists `A : ProbabilityMeasure X` such that `(A : Measure X).toSignedMeasure` equals `(P : Measure X).toSignedMeasure+a • G+b • H`](hyp:hpath); [`(R : Measure X).toSignedMeasure` equals `(P : Measure X).toSignedMeasure+s • G+t • H`](hyp:hR); [`|s+u|` is at most `ct`](hyp:hsu); [`|t|` is at most `ct`](hyp:ht); [`|t+v|` is at most `ct`](hyp:htv). Then [Rebasing the two-parameter signed law adds its parameter offsets](goal). -/
lemma rebase_two_parameter_law {X : Type*} [MeasurableSpace X]
    (P R : ProbabilityMeasure X) (G H : SignedMeasure X) (ct s t u v : ℝ)
    (hpath : ∀ a b : ℝ, |a| ≤ ct → |b| ≤ ct → ∃ A : ProbabilityMeasure X,
      (A : Measure X).toSignedMeasure=(P : Measure X).toSignedMeasure+a • G+b • H)
    (hR : (R : Measure X).toSignedMeasure=(P : Measure X).toSignedMeasure+s • G+t • H)
    (hsu : |s+u| ≤ ct) (ht : |t| ≤ ct) (htv : |t+v| ≤ ct) :
    signedTwoParameterLaw R G H u v=signedTwoParameterLaw P G H (s+u) (t+v) := by
  obtain ⟨A,hA⟩ := hpath (s+u) t hsu ht
  obtain ⟨B,hB⟩ := hpath (s+u) (t+v) hsu htv
  have hfirst := signedPathLaw_realizes R G u ⟨A,by rw [hA,hR,add_smul]; abel⟩
  have hsecond := signedPathLaw_realizes (signedPathLaw R G u) H v
    ⟨B,by rw [hB,hfirst,hR,add_smul,add_smul]; abel⟩
  have horig := signedTwoParameterLaw_realizes P G H ct hpath (s+u) (t+v) hsu htv
  apply Case1FeasibilityComponents.probability_eq_of_signed
  change (signedPathLaw (signedPathLaw R G u) H v : Measure X).toSignedMeasure = _
  rw [hsecond,hfirst,hR,horig,add_smul,add_smul]
  abel
-- keep: Currently unused saved-checkpoint/API compatibility endpoint rebase_one_parameter_law in Case1GapComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [the indexed family `hpath : ∀ a b : ℝ, |a| ≤ ct → |b| ≤ ct → ∃ A : ProbabilityMeasure X, (A : Measure X).toSignedMeasure=(P : Measure X).toSignedMeasure+a • G+b • H`](hyp:hpath), and [the identity `(R : Measure X).toSignedMeasure=(P : Measure X).toSignedMeasure+s • G+t • H`](hyp:hR), and [the quantitative bound `|s| ≤ ct`](hyp:hs), and [the quantitative bound `|t| ≤ ct`](hyp:ht), and [the quantitative bound `|t+v| ≤ ct`](hyp:htv). Then [Rebasing a one-parameter signed path at the displayed two-parameter law adds the corresponding path parameters](goal).

The conclusion in notation is `signedPathLaw R H v = signedTwoParameterLaw P G H s (t + v)`. -/
lemma rebase_one_parameter_law {X : Type*} [MeasurableSpace X]
    (P R : ProbabilityMeasure X) (G H : SignedMeasure X) (ct s t v : ℝ)
    (hpath : ∀ a b : ℝ, |a| ≤ ct → |b| ≤ ct → ∃ A : ProbabilityMeasure X,
      (A : Measure X).toSignedMeasure=(P : Measure X).toSignedMeasure+a • G+b • H)
    (hR : (R : Measure X).toSignedMeasure=(P : Measure X).toSignedMeasure+s • G+t • H)
    (hs : |s| ≤ ct) (ht : |t| ≤ ct) (htv : |t+v| ≤ ct) :
    signedPathLaw R H v=signedTwoParameterLaw P G H s (t+v) := by
  simpa only [add_zero,signedTwoParameterLaw,Case1GapComponents.signedPathLaw_time_zero] using
    rebase_two_parameter_law P R G H ct s t 0 v hpath hR (by simpa using hs) ht htv
/-- With [`(fun v => f (t + v))` having derivative `c` at `0`](hyp:h), [The conclusion gives `f` having derivative `c` at `t`](goal). -/
lemma hasDerivAt_of_shift (f : ℝ → ℝ) (c t : ℝ)
    (h : HasDerivAt (fun v => f (t+v)) c 0) : HasDerivAt f c t := by
  have h₀ : HasDerivAt (fun v => f (t+v)) c (t-t) := by simpa only [sub_self] using h
  have hh := h₀.comp_sub_const t t
  have heq : (fun x => f (t+(x-t)))=f := by funext x; congr 1; ring
  simpa only [heq] using hh

/-- Assume [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d`)](hyp:hd), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e`)](hyp:he), and [the quantitative bound `eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧ eLpNorm d.2 ⊤ (μ₁.prod μ₂) ≤ 1`](hyp:hnd), and [the quantitative bound `eLpNorm e.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧ eLpNorm e.2 ⊤ (μ₁.prod μ₂) ≤ 1`](hyp:hne), and [positivity `0 < a₀`](hyp:ha₀), and [the quantitative bound `|s| ≤ a₀`](hyp:hs), and [the quantitative bound `|t| ≤ a₀`](hyp:ht), and [the quantitative bound `4*a₀ ≤ r`](hyp:hr), and [the quantitative bound `4*a₀ ≤ ct`](hyp:hct), and [probability-law realizations of the exact two-parameter signed sums with admissible literal raw density presentations throughout the closed rectangle (`PresentedRectangle μ₁ μ₂ μW M model P Q p q d e ct ct`)](hyp:hrect), and [existence of the actual first and iterated mixed target derivatives on finite locally feasible directions and regular rectangles at every regular base (`Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model p q normG normK χ r`)](hyp:hT). Then [At the displayed two-parameter shifted law pair, the actual target has its inner partial derivative in the second direction and its outer derivative of that inner derivative in the first direction, with values equal to the corresponding raw first and mixed target derivatives](goal).

The conclusion in notation is `have R := signedTwoParameterLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) s t; have S := signedTwoParameterLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) ((μ₁.prod μ₂).withDensityᵥ e.2) s t; have F := fun u v => χ (signedTwoParameterLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) u v) (signedTwoParameterLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) ((μ₁.prod μ₂).withDensityᵥ e.2) u v); HasDerivAt (F s) (targetFirstRaw μ₁ μ₂ μW R S χ e) t ∧ HasDerivAt (fun u => deriv (F u) t) (targetSecondRaw μ₁ μ₂ μW R S χ d e) s`. -/
lemma actual_target_partial_derivatives
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (d e : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (he : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e)
    (hnd : eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧ eLpNorm d.2 ⊤ (μ₁.prod μ₂) ≤ 1)
    (hne : eLpNorm e.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧ eLpNorm e.2 ⊤ (μ₁.prod μ₂) ≤ 1)
    (r ct a₀ s t : ℝ) (ha₀ : 0 < a₀) (hs : |s| ≤ a₀) (ht : |t| ≤ a₀) (hr : 4*a₀ ≤ r) (hct : 4*a₀ ≤ ct)
    (hrect : PresentedRectangle μ₁ μ₂ μW M model P Q p q d e ct ct)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (hT : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model p q normG normK χ r) :
    let R := signedTwoParameterLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) s t
    let S := signedTwoParameterLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) ((μ₁.prod μ₂).withDensityᵥ e.2) s t
    let F := fun u v => χ
      (signedTwoParameterLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) u v)
      (signedTwoParameterLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) ((μ₁.prod μ₂).withDensityᵥ e.2) u v)
    HasDerivAt (F s) (targetFirstRaw μ₁ μ₂ μW R S χ e) t ∧
    HasDerivAt (fun u => deriv (F u) t) (targetSecondRaw μ₁ μ₂ μW R S χ d e) s := by
  let R := signedTwoParameterLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) s t
  let S := signedTwoParameterLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) ((μ₁.prod μ₂).withDensityᵥ e.2) s t
  let F := fun u v => χ
    (signedTwoParameterLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) u v)
    (signedTwoParameterLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) ((μ₁.prod μ₂).withDensityᵥ e.2) u v)
  have hDom := actual_shifted_domains μ₁ μ₂ μW M model P Q p q normG normK d e hd he hnd hne r ct a₀ s t ha₀ hs ht hr hct hrect
  have hsource := hT R S (Definitions.twoParameterDensity p d.1 e.1 s t) (Definitions.twoParameterDensity q d.2 e.2 s t) hDom.1
  have hfirst := hsource.1 e hDom.2.2.1
  have hsecond := hsource.2 d hDom.2.1 e hDom.2.2.1 hDom.2.2.2
  have hP (u v : ℝ) (hu : |u| ≤ ct) (hv : |v| ≤ ct) : ∃ A : ProbabilityMeasure ((Z₁ × Z₂) × W),
      (A : Measure _).toSignedMeasure=(P : Measure _).toSignedMeasure+u • (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)+v • (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) := by
    obtain ⟨A,B,hA,_hB,_hAd⟩ := hrect u v hu hv; exact ⟨A,hA⟩
  have hQ (u v : ℝ) (hu : |u| ≤ ct) (hv : |v| ≤ ct) : ∃ B : ProbabilityMeasure (Z₁ × Z₂),
      (B : Measure _).toSignedMeasure=(Q : Measure _).toSignedMeasure+u • ((μ₁.prod μ₂).withDensityᵥ d.2)+v • ((μ₁.prod μ₂).withDensityᵥ e.2) := by
    obtain ⟨A,B,_hA,hB,_hAd⟩ := hrect u v hu hv; exact ⟨B,hB⟩
  have hsct : |s| ≤ ct := by linarith
  have htct : |t| ≤ ct := by linarith
  have hR := signedTwoParameterLaw_realizes P _ _ ct hP s t hsct htct
  have hS := signedTwoParameterLaw_realizes Q _ _ ct hQ s t hsct htct
  have hrebase (u v : ℝ) (hu : |u| < a₀) (hv : |v| < a₀) :
      χ (signedTwoParameterLaw R (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) u v)
        (signedTwoParameterLaw S ((μ₁.prod μ₂).withDensityᵥ d.2) ((μ₁.prod μ₂).withDensityᵥ e.2) u v)=F (s+u) (t+v) := by
    have hsu : |s+u| ≤ ct := (abs_add_le s u).trans (by linarith)
    have htv : |t+v| ≤ ct := (abs_add_le t v).trans (by linarith)
    exact congrArg₂ χ (rebase_two_parameter_law P R _ _ ct s t u v hP hR hsu htct htv)
      (rebase_two_parameter_law Q S _ _ ct s t u v hQ hS hsu htct htv)
  constructor
  · apply hasDerivAt_of_shift (F s) _ t
    apply hfirst.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (show -a₀ < (0 : ℝ) by linarith) ha₀] with v hv
    have hrv := hrebase 0 v (by simpa using ha₀) (abs_lt.mpr hv)
    simpa only [signedTwoParameterLaw,Case1GapComponents.signedPathLaw_time_zero,add_zero] using hrv.symm
  · apply hasDerivAt_of_shift (fun u => deriv (F u) t) _ s
    apply hsecond.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (show -a₀ < (0 : ℝ) by linarith) ha₀] with u hu
    symm
    calc
      _ = deriv (fun v => F (s+u) (t+v)) 0 := by
        apply Filter.EventuallyEq.deriv_eq
        filter_upwards [Ioo_mem_nhds (show -a₀ < (0 : ℝ) by linarith) ha₀] with v hv
        exact hrebase u v (abs_lt.mpr hu) (abs_lt.mpr hv)
      _ = _ := by rw [deriv_comp_const_add,add_zero]
/-- Assume [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`d` has measurable integrable component densities and finite total signed-direction size for `((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK`](hyp:hd); [`e` has measurable integrable component densities and finite total signed-direction size for `((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK`](hyp:he); [`eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW)` is at most `1` and `eLpNorm d.2 ⊤ (μ₁.prod μ₂)` is at most `1`](hyp:hnd); [`eLpNorm e.1 ⊤ ((μ₁.prod μ₂).prod μW)` is at most `1` and `eLpNorm e.2 ⊤ (μ₁.prod μ₂)` is at most `1`](hyp:hne); [`rawDirectionNorm μ₁ μ₂ μW normG normK d` is at most `1`](hyp:hNormd); [`rawDirectionNorm μ₁ μ₂ μW normG normK e` is at most `1`](hyp:hNorme); [`a₀` is positive](hyp:ha₀); [`s` is nonnegative](hyp:hs₀); [`t` is nonnegative](hyp:ht₀); [`s` is at most `a₀`](hyp:hs); [`t` is at most `a₀`](hyp:ht); [`4*a₀` is at most `r`](hyp:hr); [`4*a₀` is at most `ct`](hyp:hct); [each allowed pair of times has probability laws realizing the signed affine sums with admissible literal densities (`PresentedRectangle μ₁ μ₂ μW M model P Q p q d e ct ct`)](hyp:hrect); [`L₃` is nonnegative](hyp:hL₃); [the target Hessian is bounded by the stated second-order constant times both direction sizes, and its variation along feasible paths by the stated third-order constant times absolute time and all three direction sizes (`Assumptions.TargetHessianBounds μ₁ μ₂ μW M model p q normG normK χ r ct L₂ L₃`)](hyp:hH). Then [The actual target mixed derivative at the two-parameter shifted laws differs from its base value by at most `L₃ * (s + t)` in absolute value](goal). -/
lemma actual_hessian_variation
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (d e : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (he : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e)
    (hnd : eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧ eLpNorm d.2 ⊤ (μ₁.prod μ₂) ≤ 1)
    (hne : eLpNorm e.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧ eLpNorm e.2 ⊤ (μ₁.prod μ₂) ≤ 1)
    (hNormd : rawDirectionNorm μ₁ μ₂ μW normG normK d ≤ 1)
    (hNorme : rawDirectionNorm μ₁ μ₂ μW normG normK e ≤ 1)
    (r ct a₀ s t : ℝ) (ha₀ : 0 < a₀) (hs₀ : 0 ≤ s) (ht₀ : 0 ≤ t) (hs : s ≤ a₀) (ht : t ≤ a₀)
    (hr : 4*a₀ ≤ r) (hct : 4*a₀ ≤ ct)
    (hrect : PresentedRectangle μ₁ μ₂ μW M model P Q p q d e ct ct)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (L₂ L₃ : ℝ) (hL₃ : 0 ≤ L₃)
    (hH : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model p q normG normK χ r ct L₂ L₃) :
    let R := signedTwoParameterLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) s t
    let S := signedTwoParameterLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) ((μ₁.prod μ₂).withDensityᵥ e.2) s t
    |targetSecondRaw μ₁ μ₂ μW R S χ d e-targetSecondRaw μ₁ μ₂ μW P Q χ d e| ≤ L₃*(s+t) := by
  have hsAbs : |s| ≤ a₀ := by simpa only [abs_of_nonneg hs₀] using hs
  have htAbs : |t| ≤ a₀ := by simpa only [abs_of_nonneg ht₀] using ht
  have hA := actual_shifted_domains μ₁ μ₂ μW M model P Q p q normG normK d e hd he hnd hne r ct a₀ 0 0 ha₀
    (by simpa using ha₀.le) (by simpa using ha₀.le) hr hct hrect
  have hM := actual_shifted_domains μ₁ μ₂ μW M model P Q p q normG normK d e hd he hnd hne r ct a₀ s 0 ha₀
    hsAbs (by simpa using ha₀.le) hr hct hrect
  have hE := actual_shifted_domains μ₁ μ₂ μW M model P Q p q normG normK d e hd he hnd hne r ct a₀ s t ha₀ hsAbs htAbs hr hct hrect
  have hp0 : Definitions.twoParameterDensity p d.1 e.1 0 0=p := by funext x; simp [Definitions.twoParameterDensity]
  have hq0 : Definitions.twoParameterDensity q d.2 e.2 0 0=q := by funext x; simp [Definitions.twoParameterDensity]
  have hps : Definitions.twoParameterDensity p d.1 e.1 s 0=Definitions.affineDensity p d.1 s := by funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
  have hqs : Definitions.twoParameterDensity q d.2 e.2 s 0=Definitions.affineDensity q d.2 s := by funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
  rw [hp0,hq0] at hA
  rw [hps,hqs] at hM
  simp only [signedTwoParameterLaw,Case1GapComponents.signedPathLaw_time_zero] at hA hM
  obtain ⟨_hBase,R,S,hR,hS,hBaseM,hDom₀,hDom₁⟩ := Case1FeasibilityComponents.two_coordinate_domains μ₁ μ₂ μW normG normK M model P Q p q
    d e hd he hnd hne hNormd hNorme r ct a₀ s t ha₀ hs₀ ht₀ hs ht hr hct hrect
  have heqR : R=signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) s :=
    Case1FeasibilityComponents.probability_eq_of_signed _ _ (hR.trans (signedPathLaw_realizes P _ s ⟨R,hR⟩).symm)
  have heqS : S=signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) s :=
    Case1FeasibilityComponents.probability_eq_of_signed _ _ (hS.trans (signedPathLaw_realizes Q _ s ⟨S,hS⟩).symm)
  rw [heqR,heqS] at hBaseM hDom₁
  have h₀ := (hH P Q p q hA.1).2 d d e (2*a₀) s hDom₀ hA.2.1 hA.2.2.1 hA.2.2.2 hM.2.2.2
  have h₁ := (hH (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) s)
    (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) s)
    (Definitions.affineDensity p d.1 s) (Definitions.affineDensity q d.2 s) hBaseM).2 e d e (2*a₀) t
    hDom₁ hM.2.1 hM.2.2.1 hM.2.2.2 hE.2.2.2
  have hnd₀ : 0 ≤ rawDirectionNorm μ₁ μ₂ μW normG normK d := ENNReal.toReal_nonneg
  have hne₀ : 0 ≤ rawDirectionNorm μ₁ μ₂ μW normG normK e := ENNReal.toReal_nonneg
  have hB₀ : L₃*|s| *rawDirectionNorm μ₁ μ₂ μW normG normK d*rawDirectionNorm μ₁ μ₂ μW normG normK d*
      rawDirectionNorm μ₁ μ₂ μW normG normK e ≤ L₃*s := by
    rw [abs_of_nonneg hs₀]
    calc
      _ ≤ L₃*s*1*1*1 := by gcongr
      _ = _ := by ring
  have hB₁ : L₃*|t| *rawDirectionNorm μ₁ μ₂ μW normG normK e*rawDirectionNorm μ₁ μ₂ μW normG normK d*
      rawDirectionNorm μ₁ μ₂ μW normG normK e ≤ L₃*t := by
    rw [abs_of_nonneg ht₀]
    calc
      _ ≤ L₃*t*1*1*1 := by gcongr
      _ = _ := by ring
  have hbound₀ := h₀.trans hB₀
  have hbound₁ := h₁.trans hB₁
  have hsum := (abs_add_le
    (targetSecondRaw μ₁ μ₂ μW
      (signedPathLaw (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) s) (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) t)
      (signedPathLaw (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) s) ((μ₁.prod μ₂).withDensityᵥ e.2) t) χ d e -
     targetSecondRaw μ₁ μ₂ μW (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) s) (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) s) χ d e)
    (targetSecondRaw μ₁ μ₂ μW (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) s) (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) s) χ d e -targetSecondRaw μ₁ μ₂ μW P Q χ d e)).trans
    (add_le_add hbound₁ hbound₀)
  simp only [sub_add_sub_cancel] at hsum
  simpa only [signedTwoParameterLaw,mul_add,add_comm] using hsum

/-- Assume [for every `h ∈ domain`, there exists `hh : MemLp h 2 (trainingMarginal P : Measure Z)` such that `L (hh.toLp h)` equals `∫ z, m₁ z h ∂(Q : Measure Z)`](hyp:hExt); [`f` belongs to `domain`](hyp:hf); [`g` belongs to `domain`](hyp:hg); [`f` equals `g` almost everywhere under `(trainingMarginal P : Measure Z)`](hyp:hfg). Then [The target integrals of the operator applied to the two domain functions agree](goal). -/
lemma domain_integral_congr_ae {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (m₁ : Z → (Z → ℝ) → ℝ) (domain : Set (Z → ℝ))
    (L : StrongDual ℝ (PopulationL2 P))
    (hExt : ∀ h ∈ domain, ∃ hh : MemLp h 2 (trainingMarginal P : Measure Z),
      L (hh.toLp h)=∫ z, m₁ z h ∂(Q : Measure Z))
    (f g : Z → ℝ) (hf : f ∈ domain) (hg : g ∈ domain)
    (hfg : f =ᵐ[(trainingMarginal P : Measure Z)] g) :
    (∫ z, m₁ z f ∂(Q : Measure Z))=∫ z, m₁ z g ∂(Q : Measure Z) := by
  obtain ⟨hF,hLF⟩ := hExt f hf
  obtain ⟨hG,hLG⟩ := hExt g hg
  rw [← hLF,← hLG,hF.toLp_congr hG hfg]
/-- Assume [nonnegativity `0 ≤ θ`](hyp:hθ₀), and [the quantitative bound `θ ≤ 1`](hyp:hθ₁), and [the identity `(R : Measure X).toSignedMeasure=(1-θ) • (P : Measure X).toSignedMeasure+θ • (Q : Measure X).toSignedMeasure`](hyp:hR), and [integrability expressed by `Integrable f (P : Measure X)`](hyp:hfP), and [integrability expressed by `Integrable f (Q : Measure X)`](hyp:hfQ). Then [Expectation under the specified convex signed-measure combination is the same convex combination of expectations](goal).

The conclusion in notation is `∫ (x : X), f x ∂↑R = (1 - θ) * ∫ (x : X), f x ∂↑P + θ * ∫ (x : X), f x ∂↑Q`. -/
lemma convex_signed_expectation {X : Type*} [MeasurableSpace X]
    (P Q R : ProbabilityMeasure X) (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hR : (R : Measure X).toSignedMeasure=(1-θ) • (P : Measure X).toSignedMeasure+θ • (Q : Measure X).toSignedMeasure)
    (f : X → ℝ) (hfP : Integrable f (P : Measure X)) (hfQ : Integrable f (Q : Measure X)) :
    (∫ x, f x ∂(R : Measure X))=(1-θ)*(∫ x, f x ∂(P : Measure X))+θ*(∫ x, f x ∂(Q : Measure X)) := by
  let a : ℝ≥0 := ⟨1-θ,sub_nonneg.mpr hθ₁⟩
  let b : ℝ≥0 := ⟨θ,hθ₀⟩
  have hm : (R : Measure X)=a • (P : Measure X)+b • (Q : Measure X) := by
    apply Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp
    rw [Measure.toSignedMeasure_add,Measure.toSignedMeasure_smul,Measure.toSignedMeasure_smul]
    have hsmul (c : ℝ≥0) (ν : SignedMeasure X) : c • ν=(c : ℝ) • ν := by ext s hs; rfl
    rw [hsmul,hsmul]
    exact hR
  rw [hm,integral_add_measure hfP.smul_measure_nnreal hfQ.smul_measure_nnreal,
    integral_smul_nnreal_measure,integral_smul_nnreal_measure]
  rfl
/-- Assume [positivity of `a`](hyp:ha); [the quantified bounds `∀ (t : ℝ), |t| ≤ a → ∃ R, (↑R).toSignedMeasure = (↑P).toSignedMeasure + t • G`](hyp:hpath); [absolute integrability (`Integrable f ↑(signedPathLaw P G (-a))`)](hyp:hminus); [absolute integrability (`Integrable f ↑(signedPathLaw P G a)`)](hyp:hplus); [the numerical bounds `|t| ≤ a`](hyp:ht). Then [The expectation at any intermediate signed-path time is the affine interpolation of the expectations at the two opposite endpoints](goal).

In notation: `∫ (x : X), f x ∂↑(signedPathLaw P G t) = (a - t) / (2 * a) * ∫ (x : X), f x ∂↑(signedPathLaw P G (-a)) + (a + t) / (2 * a) * ∫ (x : X), f x ∂↑(signedPathLaw P G a)`. -/
lemma signed_path_expectation_affine {X : Type*} [MeasurableSpace X]
    (P : ProbabilityMeasure X) (G : SignedMeasure X) (a : ℝ) (ha : 0 < a)
    (hpath : ∀ t : ℝ, |t| ≤ a → ∃ R : ProbabilityMeasure X,
      (R : Measure X).toSignedMeasure=(P : Measure X).toSignedMeasure+t • G)
    (f : X → ℝ)
    (hminus : Integrable f (signedPathLaw P G (-a) : Measure X))
    (hplus : Integrable f (signedPathLaw P G a : Measure X)) (t : ℝ) (ht : |t| ≤ a) :
    (∫ x, f x ∂(signedPathLaw P G t : Measure X))=
      ((a-t)/(2*a))*(∫ x, f x ∂(signedPathLaw P G (-a) : Measure X))+
      ((a+t)/(2*a))*(∫ x, f x ∂(signedPathLaw P G a : Measure X)) := by
  let θ := (a+t)/(2*a)
  have ht' := abs_le.mp ht
  have hden : 0 < 2*a := by positivity
  have hθ₀ : 0 ≤ θ := div_nonneg (by linarith) hden.le
  have hθ₁ : θ ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hminusLaw := signedPathLaw_realizes P G (-a) (hpath (-a) (by rw [abs_neg,abs_of_pos ha]))
  have hplusLaw := signedPathLaw_realizes P G a (hpath a (by rw [abs_of_pos ha]))
  have hcurr := signedPathLaw_realizes P G t (hpath t ht)
  have hcoeff₀ : 1-θ=(a-t)/(2*a) := by dsimp only [θ]; field_simp; ring
  have hcoeff₁ : (1-θ)*(-a)+θ*a=t := by dsimp only [θ]; field_simp; ring
  have hR : (signedPathLaw P G t : Measure X).toSignedMeasure=
      (1-θ) • (signedPathLaw P G (-a) : Measure X).toSignedMeasure+
      θ • (signedPathLaw P G a : Measure X).toSignedMeasure := by
    rw [hminusLaw,hplusLaw,hcurr,smul_add,smul_add,smul_smul,smul_smul]
    symm
    calc
      _ = ((1-θ)+θ) • (P : Measure X).toSignedMeasure+((1-θ)*(-a)+θ*a) • G := by rw [add_smul,add_smul]; abel
      _ = _ := by rw [hcoeff₁]; simp
  simpa only [hcoeff₀] using convex_signed_expectation (signedPathLaw P G (-a)) (signedPathLaw P G a)
    (signedPathLaw P G t) θ hθ₀ hθ₁ hR f hminus hplus
/-- Assume [positivity of `a`](hyp:ha); [the quantified bounds `∀ (t : ℝ), |t| ≤ a → F t = A * t + B`](hyp:hF); [the derivative value at the indicated point (`HasDerivAt F 0 0`)](hyp:hD). Then [A locally affine function with zero derivatives along the interval has its value at the indicated time equal to its value at zero](goal).

In notation: `F t = F 0`. -/
lemma constant_of_local_affine_zero_derivative (F : ℝ → ℝ) (A B a : ℝ) (ha : 0 < a)
    (hF : ∀ t, |t| ≤ a → F t=A*t+B) (hD : HasDerivAt F 0 0) :
    ∀ t, |t| ≤ a → F t=F 0 := by
  have hAffine : HasDerivAt (fun t : ℝ => A*t+B) A 0 := by
    simpa only [mul_one,Function.id_def] using ((hasDerivAt_id (0 : ℝ)).const_mul A).add_const B
  have hEq : F =ᶠ[𝓝 0] (fun t => A*t+B) := by
    filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with t ht
    exact hF t (abs_lt.mpr ht).le
  have hA : A=0 := (hAffine.congr_of_eventuallyEq hEq).unique hD
  intro t ht
  rw [hF t ht,hF 0 (by simpa using ha.le),hA]
  simp
/-- Assume [positivity `0 < a`](hyp:ha), and [the indexed family `hpath : ∀ t : ℝ, |t| ≤ a → ∃ R : ProbabilityMeasure X, (R : Measure X).toSignedMeasure=(P : Measure X).toSignedMeasure+t • G`](hyp:hpath), and [integrability expressed by `Integrable f (signedPathLaw P G (-a) : Measure X)`](hyp:hminus), and [integrability expressed by `Integrable f (signedPathLaw P G a : Measure X)`](hyp:hplus), and [the derivative identity `HasDerivAt (fun t => ∫ x, f x ∂(signedPathLaw P G t : Measure X)) 0 0`](hyp:hD). Then [A centered signed density leaves the expectation of the specified function constant throughout the stated signed path interval](goal).

The conclusion in notation is `∫ (x : X), f x ∂↑(signedPathLaw P G t) = ∫ (x : X), f x ∂↑P`. -/
lemma signed_path_expectation_constant {X : Type*} [MeasurableSpace X]
    (P : ProbabilityMeasure X) (G : SignedMeasure X) (a : ℝ) (ha : 0 < a)
    (hpath : ∀ t : ℝ, |t| ≤ a → ∃ R : ProbabilityMeasure X,
      (R : Measure X).toSignedMeasure=(P : Measure X).toSignedMeasure+t • G)
    (f : X → ℝ)
    (hminus : Integrable f (signedPathLaw P G (-a) : Measure X))
    (hplus : Integrable f (signedPathLaw P G a : Measure X))
    (hD : HasDerivAt (fun t => ∫ x, f x ∂(signedPathLaw P G t : Measure X)) 0 0) :
    ∀ t : ℝ, |t| ≤ a → (∫ x, f x ∂(signedPathLaw P G t : Measure X))=∫ x, f x ∂(P : Measure X) := by
  let Eminus := ∫ x, f x ∂(signedPathLaw P G (-a) : Measure X)
  let Eplus := ∫ x, f x ∂(signedPathLaw P G a : Measure X)
  let A := (Eplus-Eminus)/(2*a)
  let B := (Eplus+Eminus)/2
  have hAffine (t : ℝ) (ht : |t| ≤ a) : (∫ x, f x ∂(signedPathLaw P G t : Measure X))=A*t+B := by
    rw [signed_path_expectation_affine P G a ha hpath f hminus hplus t ht]
    dsimp only [A,B,Eminus,Eplus]
    field_simp
    ring
  have hConst := constant_of_local_affine_zero_derivative _ A B a ha hAffine hD
  intro t ht
  simpa only [Case1GapComponents.signedPathLaw_time_zero] using hConst t ht
/-- With [for every `h ∈ domain`, existence of `(hh : MemLp h 2 ↑(trainingMarginal P))` such that the equality `L (MemLp.toLp h hh) = ∫ (z : Z), m₁ z h ∂↑Q`](hyp:hExt); [membership of `γ P` in `domain`](hyp:hγ); [membership of `g` in `domain`](hyp:hg); [almost-everywhere equality of `γ P` and `g` under `↑(trainingMarginal P)`](hyp:hAE), [The exact identity `Definitions.CsTargetFunctional m₁ γ P Q = ∫ (z : Z), m₁ z g ∂↑Q` holds](goal). -/
lemma target_integral_of_domain_ae {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (m₁ : Z → (Z → ℝ) → ℝ) (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (g : Z → ℝ) (domain : Set (Z → ℝ)) (L : StrongDual ℝ (PopulationL2 P))
    (hExt : ∀ h ∈ domain, ∃ hh : MemLp h 2 (trainingMarginal P : Measure Z), L (hh.toLp h)=∫ z, m₁ z h ∂(Q : Measure Z))
    (hγ : γ P ∈ domain) (hg : g ∈ domain) (hAE : γ P =ᵐ[(trainingMarginal P : Measure Z)] g) :
    Definitions.CsTargetFunctional m₁ γ P Q=∫ z, m₁ z g ∂(Q : Measure Z) :=
  domain_integral_congr_ae P Q m₁ domain L hExt (γ P) g hγ hg hAE
/-- Assume [global and fibre selected-L2-version agreement on every admissible presentation, and measurability at the statistical density selectors (`Assumptions.BkOwner1 μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) γClass αClass Γγ Γα valueγ valueα p q`)](hyp:hOwner); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q pRaw qRaw`)](hyp:hRaw); [the pointwise identities or nonvanishing requirements `∀ (z : Z₁ × Z₂), Definitions.selectedGamma valueγ pRaw z = g z`](hyp:hInv). Then [The actual selected regression equals the invariant comparison function almost everywhere under the candidate training marginal](goal).

In notation: `Definitions.selectedGamma valueγ (p P) =ᵐ[↑(trainingMarginal P)] g`. -/
lemma actual_invariant_gamma_ae {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hOwner : Assumptions.BkOwner1 μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling)
      γClass αClass Γγ Γα valueγ valueα p q)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (pRaw : (Z₁ × Z₂) × W → ℝ) (qRaw : Z₁ × Z₂ → ℝ) (g : Z₁ × Z₂ → ℝ)
    (hRaw : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q pRaw qRaw)
    (hInv : ∀ z, Definitions.selectedGamma valueγ pRaw z=g z) :
    Definitions.selectedGamma valueγ (p P) =ᵐ[(trainingMarginal P : Measure (Z₁ × Z₂))] g := by
  have hVersions := Case1FeasibilityComponents.actual_nuisance_versions μ₁ μ₂ μW M p q coupling
    γClass αClass Γγ Γα valueγ valueα hOwner P Q pRaw qRaw hRaw
  have hRef : Definitions.selectedGamma valueγ (p P) =ᵐ[μ₁.prod μ₂] g :=
    hVersions.2.2.2.2.1.symm.trans (Filter.Eventually.of_forall hInv)
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW P pRaw hRaw.2.1
  have hAC : (trainingMarginal P : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂ := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  exact hRef.filter_mono hAC.ae_le
/-- Assume [positivity of `a`](hyp:ha); [membership `γ P ∈ domain`](hyp:hγ); [the quantified bounds `∀ (t : ℝ), |t| ≤ a → ∃ R, (↑R).toSignedMeasure = (↑Q).toSignedMeasure + t • H`](hyp:hpath); [L2 membership under every indicated law (`∀ (t : ℝ), |t| ≤ a → γ (signedPathLaw P G t) ∈ domain ∧ ∃ L, ∀ h ∈ domain, ∃ (hh : MemLp h 2 ↑(trainingMarginal (signedPathLaw P G t))), L (MemLp.toLp h hh) = ∫ (z : Z), m₁ z h ∂↑(signedPathLaw Q H t)`)](hyp:hExt); [the quantified bounds `∀ (t : ℝ), |t| ≤ a → γ (signedPathLaw P G t) =ᵐ[↑(trainingMarginal (signedPathLaw P G t))] γ P`](hyp:hInv); [absolute integrability (`Integrable (fun z => m₁ z (γ P)) ↑(signedPathLaw Q H (-a))`)](hyp:hminus); [absolute integrability (`Integrable (fun z => m₁ z (γ P)) ↑(signedPathLaw Q H a)`)](hyp:hplus); [the derivative value at the indicated point (`HasDerivAt (fun t => Definitions.CsTargetFunctional m₁ γ (signedPathLaw P G t) (signedPathLaw Q H t)) 0 0`)](hyp:hD). Then [A jointly coupled path with invariant regression has constant Cs target functional](goal).

In notation: `Definitions.CsTargetFunctional m₁ γ (signedPathLaw P G t) (signedPathLaw Q H t) = Definitions.CsTargetFunctional m₁ γ P Q`. -/
lemma target_constant_of_invariant_gamma {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z) (G : SignedMeasure (Z × W)) (H : SignedMeasure Z)
    (m₁ : Z → (Z → ℝ) → ℝ) (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (domain : Set (Z → ℝ)) (a : ℝ) (ha : 0 < a) (hγ : γ P ∈ domain)
    (hpath : ∀ t : ℝ, |t| ≤ a → ∃ R : ProbabilityMeasure Z,
      (R : Measure Z).toSignedMeasure=(Q : Measure Z).toSignedMeasure+t • H)
    (hExt : ∀ t : ℝ, |t| ≤ a → (γ (signedPathLaw P G t) ∈ domain) ∧
      ∃ L : StrongDual ℝ (PopulationL2 (signedPathLaw P G t)), ∀ h ∈ domain,
        ∃ hh : MemLp h 2 (trainingMarginal (signedPathLaw P G t) : Measure Z),
          L (hh.toLp h)=∫ z, m₁ z h ∂(signedPathLaw Q H t : Measure Z))
    (hInv : ∀ t : ℝ, |t| ≤ a → γ (signedPathLaw P G t) =ᵐ[(trainingMarginal (signedPathLaw P G t) : Measure Z)] γ P)
    (hminus : Integrable (fun z => m₁ z (γ P)) (signedPathLaw Q H (-a) : Measure Z))
    (hplus : Integrable (fun z => m₁ z (γ P)) (signedPathLaw Q H a : Measure Z))
    (hD : HasDerivAt (fun t => Definitions.CsTargetFunctional m₁ γ (signedPathLaw P G t) (signedPathLaw Q H t)) 0 0) :
    ∀ t : ℝ, |t| ≤ a → Definitions.CsTargetFunctional m₁ γ (signedPathLaw P G t) (signedPathLaw Q H t)=
      Definitions.CsTargetFunctional m₁ γ P Q := by
  have hEq (t : ℝ) (ht : |t| ≤ a) : Definitions.CsTargetFunctional m₁ γ (signedPathLaw P G t) (signedPathLaw Q H t)=
      ∫ z, m₁ z (γ P) ∂(signedPathLaw Q H t : Measure Z) := by
    obtain ⟨hγt,L,hLt⟩ := hExt t ht
    exact target_integral_of_domain_ae _ _ m₁ γ (γ P) domain L hLt hγt hγ (hInv t ht)
  have hDfixed : HasDerivAt (fun t => ∫ z, m₁ z (γ P) ∂(signedPathLaw Q H t : Measure Z)) 0 0 := by
    apply hD.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with t ht
    exact (hEq t (abs_lt.mpr ht).le).symm
  have hConst := signed_path_expectation_constant Q H a ha hpath (fun z => m₁ z (γ P)) hminus hplus hDfixed
  intro t ht
  exact (hEq t ht).trans (hConst t ht)

/-- Assume [`a` is positive](hyp:ha); [the literal signed affine path remains a regular base throughout the stated time interval (`RegularSegment μ₁ μ₂ μW M model phat qhat r P Q p q d a`)](hyp:hseg). Then [A regular one-direction segment supplies a regular two-parameter rectangle with that same direction in both coordinates](goal). -/
lemma regular_segment_diagonal_rectangle {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (phat p : (Z₁ × Z₂) × W → ℝ) (qhat q : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (r a : ℝ) (ha : 0 < a)
    (hseg : RegularSegment μ₁ μ₂ μW M model phat qhat r P Q p q d a) :
    RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q d d := by
  have h (u v : ℝ) (hu : |u| ≤ a/2) (hv : |v| ≤ a/2) :
      ∃ R : ProbabilityMeasure ((Z₁ × Z₂) × W), ∃ S : ProbabilityMeasure (Z₁ × Z₂),
      (R : Measure _).toSignedMeasure=(P : Measure _).toSignedMeasure+u • (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)+v • (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) ∧
      (S : Measure _).toSignedMeasure=(Q : Measure _).toSignedMeasure+u • ((μ₁.prod μ₂).withDensityᵥ d.2)+v • ((μ₁.prod μ₂).withDensityᵥ d.2) ∧
      RegularBase μ₁ μ₂ μW M model phat qhat r R S
        (Definitions.twoParameterDensity p d.1 d.1 u v) (Definitions.twoParameterDensity q d.2 d.2 u v) := by
    have huv : |u+v| ≤ a := (abs_add_le u v).trans (by linarith)
    obtain ⟨R,S,hR,hS,hBase⟩ := hseg (u+v) huv
    have hp : Definitions.twoParameterDensity p d.1 d.1 u v=Definitions.affineDensity p d.1 (u+v) := by
      funext x; dsimp only [Definitions.twoParameterDensity,Definitions.affineDensity]; ring
    have hq : Definitions.twoParameterDensity q d.2 d.2 u v=Definitions.affineDensity q d.2 (u+v) := by
      funext x; dsimp only [Definitions.twoParameterDensity,Definitions.affineDensity]; ring
    refine ⟨R,S,?_,?_,?_⟩
    · rw [hR,add_smul]; abel
    · rw [hS,add_smul]; abel
    · rw [hp,hq]; exact hBase
  refine ⟨a/2,a/2,by positivity,by positivity,?_,?_⟩
  · intro u v hu hv
    obtain ⟨R,S,hR,hS,hBase⟩ := h u v hu hv
    exact ⟨R,S,hR,hS,hBase.1⟩
  · intro u v hu hv
    obtain ⟨R,S,_hR,_hS,hBase⟩ := h u v hu hv
    exact hBase.2

/-- With [the equality `(↑R).toSignedMeasure = (↑P).toSignedMeasure + s • G`](hyp:hR); [existence of `A` such that the equality `(↑A).toSignedMeasure = (↑P).toSignedMeasure + (s + u) • G`](hyp:hend), [The exact identity `signedPathLaw R G u = signedPathLaw P G (s + u)` holds](goal). -/
lemma rebase_signed_path {X : Type*} [MeasurableSpace X]
    (P R : ProbabilityMeasure X) (G : SignedMeasure X) (s u : ℝ)
    (hR : (R : Measure X).toSignedMeasure=(P : Measure X).toSignedMeasure+s • G)
    (hend : ∃ A : ProbabilityMeasure X, (A : Measure X).toSignedMeasure=(P : Measure X).toSignedMeasure+(s+u) • G) :
    signedPathLaw R G u=signedPathLaw P G (s+u) := by
  obtain ⟨A,hA⟩ := hend
  have hnew := signedPathLaw_realizes R G u ⟨A,by rw [hA,hR,add_smul]; abel⟩
  have horig := signedPathLaw_realizes P G (s+u) ⟨A,hA⟩
  apply Case1FeasibilityComponents.probability_eq_of_signed
  rw [hnew,horig,hR,add_smul]
  abel
/-- Assume [the equality `(↑R).toSignedMeasure = (↑P).toSignedMeasure + s • G`](hyp:hR); [the equality `∃ A, (↑A).toSignedMeasure = (↑P).toSignedMeasure + (s + u) • G`](hyp:hfirst); [the equality `∃ A, (↑A).toSignedMeasure = (↑P).toSignedMeasure + (s + u + v) • G`](hyp:hend). Then [The diagonal two-parameter signed law rebased at the actual path endpoint equals the original signed path at the sum of all three times](goal).

In notation: `signedTwoParameterLaw R G G u v = signedPathLaw P G (s + u + v)`. -/
lemma rebase_diagonal_law {X : Type*} [MeasurableSpace X]
    (P R : ProbabilityMeasure X) (G : SignedMeasure X) (s u v : ℝ)
    (hR : (R : Measure X).toSignedMeasure=(P : Measure X).toSignedMeasure+s • G)
    (hfirst : ∃ A : ProbabilityMeasure X, (A : Measure X).toSignedMeasure=(P : Measure X).toSignedMeasure+(s+u) • G)
    (hend : ∃ A : ProbabilityMeasure X, (A : Measure X).toSignedMeasure=(P : Measure X).toSignedMeasure+(s+u+v) • G) :
    signedTwoParameterLaw R G G u v=signedPathLaw P G (s+u+v) := by
  have hmid := signedPathLaw_realizes P G (s+u) hfirst
  unfold signedTwoParameterLaw
  rw [rebase_signed_path P R G s u hR hfirst]
  exact rebase_signed_path P (signedPathLaw P G (s+u)) G (s+u) v hmid hend
/-- With [strict positivity of `a₀`](hyp:ha₀); [the bound `|t| ≤ a₀`](hyp:ht); [the bound `3 * a₀ ≤ ct`](hyp:hct); [for every `(s : ℝ)`, whenever the bound `|s| ≤ ct`, existence of `R` such that the equality `(↑R).toSignedMeasure = (↑P).toSignedMeasure + s • G`](hyp:hP); [for every `(s : ℝ)`, whenever the bound `|s| ≤ ct`, existence of `S` such that the equality `(↑S).toSignedMeasure = (↑Q).toSignedMeasure + s • H`](hyp:hQ); [`(fun u => deriv (fun v => χ (signedTwoParameterLaw (signedPathLaw P G t) G G u v) (signedTwoParameterLaw (signedPathLaw Q H t) H H u v)) 0)` having derivative `D` at `0`](hyp:hSecond), [The conclusion gives `(deriv fun s => χ (signedPathLaw P G s) (signedPathLaw Q H s))` having derivative `D` at `t`](goal). -/
lemma diagonal_scalar_second_derivative {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : ProbabilityMeasure X) (Q : ProbabilityMeasure Y) (G : SignedMeasure X) (H : SignedMeasure Y)
    (χ : ProbabilityMeasure X → ProbabilityMeasure Y → ℝ) (a₀ ct t D : ℝ)
    (ha₀ : 0 < a₀) (ht : |t| ≤ a₀) (hct : 3*a₀ ≤ ct)
    (hP : ∀ s : ℝ, |s| ≤ ct → ∃ R : ProbabilityMeasure X,
      (R : Measure X).toSignedMeasure=(P : Measure X).toSignedMeasure+s • G)
    (hQ : ∀ s : ℝ, |s| ≤ ct → ∃ S : ProbabilityMeasure Y,
      (S : Measure Y).toSignedMeasure=(Q : Measure Y).toSignedMeasure+s • H)
    (hSecond : HasDerivAt (fun u => deriv (fun v => χ
      (signedTwoParameterLaw (signedPathLaw P G t) G G u v)
      (signedTwoParameterLaw (signedPathLaw Q H t) H H u v)) 0) D 0) :
    HasDerivAt (deriv (fun s => χ (signedPathLaw P G s) (signedPathLaw Q H s))) D t := by
  let g := fun s => χ (signedPathLaw P G s) (signedPathLaw Q H s)
  have htct : |t| ≤ ct := by linarith
  have hR := signedPathLaw_realizes P G t (hP t htct)
  have hS := signedPathLaw_realizes Q H t (hQ t htct)
  have hEq (u v : ℝ) (hu : |u| < a₀) (hv : |v| < a₀) :
      χ (signedTwoParameterLaw (signedPathLaw P G t) G G u v)
        (signedTwoParameterLaw (signedPathLaw Q H t) H H u v)=g (t+u+v) := by
    have htu : |t+u| ≤ ct := (abs_add_le t u).trans (by linarith)
    have htuv : |t+u+v| ≤ ct := (abs_add_le (t+u) v).trans (by linarith [abs_add_le t u])
    exact congrArg₂ χ (rebase_diagonal_law P (signedPathLaw P G t) G t u v hR (hP (t+u) htu) (hP (t+u+v) htuv))
      (rebase_diagonal_law Q (signedPathLaw Q H t) H t u v hS (hQ (t+u) htu) (hQ (t+u+v) htuv))
  apply Case1GapComponents.hasDerivAt_of_shift (deriv g) D t
  apply hSecond.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (show -a₀ < (0 : ℝ) by linarith) ha₀] with u hu
  symm
  calc
    _ = deriv (fun v => g (t+u+v)) 0 := by
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [Ioo_mem_nhds (show -a₀ < (0 : ℝ) by linarith) ha₀] with v hv
      exact hEq u v (abs_lt.mpr hu) (abs_lt.mpr hv)
    _ = _ := by rw [deriv_comp_const_add,add_zero]
/-- With [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d`](hyp:hd); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e`](hyp:he); [the bound `eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1` and the bound `eLpNorm d.2 ⊤ (μ₁.prod μ₂) ≤ 1`](hyp:hnd); [the bound `eLpNorm e.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1` and the bound `eLpNorm e.2 ⊤ (μ₁.prod μ₂) ≤ 1`](hyp:hne); [the bound `rawDirectionNorm μ₁ μ₂ μW normG normK e ≤ 1`](hyp:hNorme); [strict positivity of `a₀`](hyp:ha₀); [nonnegativity of `b`](hyp:hb₀); [the bound `b ≤ a₀`](hyp:hb); [the bound `4 * a₀ ≤ r`](hyp:hr); [the bound `4 * a₀ ≤ ct`](hyp:hct); [actual probability-law pairs realizing the signed affine sums and admissible literal two-direction density presentations throughout the specified closed rectangle for `μ₁ μ₂ μW M model P Q p q d e ct ct`](hyp:hrect); [nonnegativity of `L₂`](hyp:hL₂); [actual first signed-law path derivatives on local directions and iterated mixed derivatives on admitted regular rectangles at every regular base for `μ₁ μ₂ μW M model p q normG normK χ r`](hyp:hT); [a bilinear direction-size bound for the target Hessian and a path-change bound proportional to time and all three direction sizes for `μ₁ μ₂ μW M model p q normG normK χ r ct L₂ L₃`](hyp:hH); [the equality `targetFirstRaw μ₁ μ₂ μW P Q χ e = 0`](hyp:hzero), [The bound `|χ (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) b) (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ e.2) b) - χ P Q| ≤ L₂ * b ^ 2` holds](goal). -/
lemma actual_axis_quadratic_error {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (d e : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (he : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e)
    (hnd : eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧ eLpNorm d.2 ⊤ (μ₁.prod μ₂) ≤ 1)
    (hne : eLpNorm e.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧ eLpNorm e.2 ⊤ (μ₁.prod μ₂) ≤ 1)
    (hNorme : rawDirectionNorm μ₁ μ₂ μW normG normK e ≤ 1)
    (r ct a₀ b : ℝ) (ha₀ : 0 < a₀) (hb₀ : 0 ≤ b) (hb : b ≤ a₀) (hr : 4*a₀ ≤ r) (hct : 4*a₀ ≤ ct)
    (hrect : PresentedRectangle μ₁ μ₂ μW M model P Q p q d e ct ct)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (L₂ L₃ : ℝ) (hL₂ : 0 ≤ L₂)
    (hT : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model p q normG normK χ r)
    (hH : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model p q normG normK χ r ct L₂ L₃)
    (hzero : targetFirstRaw μ₁ μ₂ μW P Q χ e=0) :
    |χ (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) b)
       (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ e.2) b)-χ P Q| ≤ L₂*b^2 := by
  let G := ((μ₁.prod μ₂).prod μW).withDensityᵥ e.1
  let H := (μ₁.prod μ₂).withDensityᵥ e.2
  let g := fun t => χ (signedPathLaw P G t) (signedPathLaw Q H t)
  let hess := fun t => targetSecondRaw μ₁ μ₂ μW (signedPathLaw P G t) (signedPathLaw Q H t) χ e e
  have hct₀ : 0 ≤ ct := by linarith
  have hP (t : ℝ) (ht : |t| ≤ ct) : ∃ R : ProbabilityMeasure ((Z₁ × Z₂) × W),
      (R : Measure _).toSignedMeasure=(P : Measure _).toSignedMeasure+t • G := by
    obtain ⟨R,S,hR,_hS,_hAd⟩ := hrect 0 t (by simpa using hct₀) ht
    exact ⟨R,by simpa only [zero_smul,add_zero] using hR⟩
  have hQ (t : ℝ) (ht : |t| ≤ ct) : ∃ S : ProbabilityMeasure (Z₁ × Z₂),
      (S : Measure _).toSignedMeasure=(Q : Measure _).toSignedMeasure+t • H := by
    obtain ⟨R,S,_hR,hS,_hAd⟩ := hrect 0 t (by simpa using hct₀) ht
    exact ⟨S,by simpa only [zero_smul,add_zero] using hS⟩
  have hFirst (t : ℝ) (ht : t ∈ Icc 0 b) : HasDerivAt g
      (targetFirstRaw μ₁ μ₂ μW (signedPathLaw P G t) (signedPathLaw Q H t) χ e) t := by
    have htAbs : |t| ≤ a₀ := by rw [abs_of_nonneg ht.1]; exact ht.2.trans hb
    have hp := Case1GapComponents.actual_target_partial_derivatives μ₁ μ₂ μW M model P Q p q normG normK d e hd he hnd hne
      r ct a₀ 0 t ha₀ (by simpa using ha₀.le) htAbs hr hct hrect χ hT
    simpa only [signedTwoParameterLaw,Case1GapComponents.signedPathLaw_time_zero] using hp.1
  have hData (t : ℝ) (ht : t ∈ Icc 0 b) :
      HasDerivAt (deriv g) (hess t) t ∧ |hess t| ≤ L₂ := by
    have htAbs : |t| ≤ a₀ := by rw [abs_of_nonneg ht.1]; exact ht.2.trans hb
    have hDom := Case1GapComponents.actual_shifted_domains μ₁ μ₂ μW M model P Q p q normG normK d e hd he hnd hne
      r ct a₀ 0 t ha₀ (by simpa using ha₀.le) htAbs hr hct hrect
    have hp : Definitions.twoParameterDensity p d.1 e.1 0 t=Definitions.affineDensity p e.1 t := by funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    have hq : Definitions.twoParameterDensity q d.2 e.2 0 t=Definitions.affineDensity q e.2 t := by funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    rw [hp,hq] at hDom
    simp only [signedTwoParameterLaw,Case1GapComponents.signedPathLaw_time_zero] at hDom
    obtain ⟨δ,hδ,hSeg⟩ := hDom.2.2.1.2
    have hDiag := Case1GapComponents.regular_segment_diagonal_rectangle μ₁ μ₂ μW M model (signedPathLaw P G t) (signedPathLaw Q H t)
      p (Definitions.affineDensity p e.1 t) q (Definitions.affineDensity q e.2 t) e r δ hδ hSeg
    have hSecond := (hT _ _ _ _ hDom.1).2 e hDom.2.2.1 e hDom.2.2.1 hDiag
    have hSecondGlobal := diagonal_scalar_second_derivative P Q G H χ a₀ ct t (hess t) ha₀ htAbs (by linarith) hP hQ hSecond
    have hBound := (hH _ _ _ _ hDom.1).1 e e hDom.2.2.1 hDom.2.2.1 hDiag
    refine ⟨hSecondGlobal,hBound.trans ?_⟩
    change L₂*rawDirectionNorm μ₁ μ₂ μW normG normK e*rawDirectionNorm μ₁ μ₂ μW normG normK e ≤ L₂
    have hn₀ : 0 ≤ rawDirectionNorm μ₁ μ₂ μW normG normK e := ENNReal.toReal_nonneg
    calc
      _ ≤ L₂*1*1 := by gcongr
      _ = _ := by ring
  have hZero : deriv g 0=0 := by
    have hFirst₀ := (hFirst 0 ⟨le_rfl,hb₀⟩).deriv
    simpa only [Case1GapComponents.signedPathLaw_time_zero,hzero] using hFirst₀
  have hError := Case1GapComponents.interval_second_derivative_error g (deriv g) hess b L₂ hb₀ hL₂
    (fun t ht => (hFirst t ht).differentiableAt.hasDerivAt) (fun t ht => (hData t ht).1) hZero (fun t ht => (hData t ht).2)
  simpa only [g,Case1GapComponents.signedPathLaw_time_zero] using hError
/-- [Real scaling preserves zero total mass of both raw signed directions](goal). -/
lemma raw_centered_scale {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (d : RawDirection (Z₁ × Z₂) W) (c : ℝ)
    (h : RawCentered μ₁ μ₂ μW d) : RawCentered μ₁ μ₂ μW (scaleRaw c d) := by
  by_cases hc : c=0
  · subst c
    rw [Case1FeasibilityComponents.scaleRaw_zero]
    change (((μ₁.prod μ₂).prod μW).withDensityᵥ (0 : (Z₁ × Z₂) × W → ℝ)) Set.univ=0 ∧
      ((μ₁.prod μ₂).withDensityᵥ (0 : Z₁ × Z₂ → ℝ)) Set.univ=0
    rw [withDensityᵥ_zero,withDensityᵥ_zero]
    exact ⟨rfl,rfl⟩
  · exact (Case1FeasibilityComponents.centered_scale_iff μ₁ μ₂ μW d c hc).2 h
/-- [Modulating a raw direction by the constant one leaves it unchanged](goal).

The conclusion in notation is `modulateRaw (fun x => 1) d = d`. -/
lemma modulateRaw_one {Z₁ Z₂ W : Type*} (d : RawDirection (Z₁ × Z₂) W) : modulateRaw (fun _ : Z₁ => 1) d=d := by
  apply Prod.ext <;> funext x <;> simp [modulateRaw]

end Papers.GeneralFunctional.Case1GapComponents
