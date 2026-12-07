module
public import Papers.GeneralFunctional.Helpers.ConcreteModels
public import Papers.GeneralFunctional.DensityPresentationComponents
public import Papers.GeneralFunctional.EqdFeasibilityComponents
public import Papers.GeneralFunctional.GeneralUpperBiasComponents
public import Papers.GeneralFunctional.ApplicationDensityComponents

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.DsLawComponents

/-- With [`f₁` representing the density of `F₁` relative to `μX`](hyp:hf₁); [`f₂` representing the density of `F₂` relative to `μX`](hyp:hf₂); [one positive constant bounding both known densities in absolute value for `f₁ f₂ CF`](hyp:hKnown), [Actual represented bounded known laws give a measurable signed density difference bounded by twice the original bound](goal). -/
lemma known_difference_measurable_bound {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (F₁ F₂ : ProbabilityMeasure X) (f₁ f₂ : X → ℝ)
    (hf₁ : RepresentsDensity μX F₁ f₁) (hf₂ : RepresentsDensity μX F₂ f₂)
    (CF : ℝ) (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF) :
    Measurable (fun x => f₂ x-f₁ x) ∧ ∀ x,|f₂ x-f₁ x| ≤ 2*CF := by
  refine ⟨hf₂.1.sub hf₁.1,?_⟩
  intro x
  exact (abs_sub _ _).trans (by linarith [(hKnown.2 x).1,(hKnown.2 x).2])

-- keep: Currently unused saved-checkpoint/API compatibility endpoint known_difference_integrable_zero in DsLawComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [the density representation `RepresentsDensity μX F₁ f₁`](hyp:hf₁), and [the density representation `RepresentsDensity μX F₂ f₂`](hyp:hf₂). Then [The signed difference of two actual probability densities is integrable and has total integral zero under the original reference](goal).

The conclusion in notation is `Integrable (fun x => f₂ x - f₁ x) μX ∧ ∫ (x : X), f₂ x - f₁ x ∂μX = 0`. -/
lemma known_difference_integrable_zero {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (F₁ F₂ : ProbabilityMeasure X) (f₁ f₂ : X → ℝ)
    (hf₁ : RepresentsDensity μX F₁ f₁) (hf₂ : RepresentsDensity μX F₂ f₂) :
    Integrable (fun x => f₂ x-f₁ x) μX ∧ (∫ x,f₂ x-f₁ x ∂μX)=0 := by
  have hI₁ := DensityPresentationComponents.represented_density_integrable μX F₁ f₁ hf₁
  have hI₂ := DensityPresentationComponents.represented_density_integrable μX F₂ f₂ hf₂
  refine ⟨hI₂.sub hI₁,?_⟩
  rw [integral_sub hI₂ hI₁,EqdFeasibilityComponents.represented_density_integral μX F₂ f₂ hf₂,
    EqdFeasibilityComponents.represented_density_integral μX F₁ f₁ hf₁,sub_self]

/-- Assume [`f₁` represents the density of `F₁` relative to `μX`](hyp:hf₁); [`f₂` represents the density of `F₂` relative to `μX`](hyp:hf₂); [`f₁ f₂` have absolute values bounded by the positive constant `CF`](hyp:hKnown). Then [The square of the original signed law difference is integrable under the finite covariate reference](goal). -/
lemma known_difference_square_integrable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (F₁ F₂ : ProbabilityMeasure X) (f₁ f₂ : X → ℝ)
    (hf₁ : RepresentsDensity μX F₁ f₁) (hf₂ : RepresentsDensity μX F₂ f₂)
    (CF : ℝ) (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF) :
    Integrable (fun x => (f₂ x-f₁ x)^2) μX := by
  obtain ⟨hm,hB⟩ := known_difference_measurable_bound μX F₁ F₂ f₁ f₂ hf₁ hf₂ CF hKnown
  apply Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable ((2*CF)^2)
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_sq]
    have hProd : 0 ≤ (2*CF-|f₂ x-f₁ x|)*(2*CF+|f₂ x-f₁ x|) :=
      mul_nonneg (sub_nonneg.mpr (hB x)) (add_nonneg (by linarith [hKnown.1]) (abs_nonneg _))
    nlinarith [sq_abs (f₂ x-f₁ x)]

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity μX F₁ f₁`)](hyp:hf₁); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity μX F₂ f₂`)](hyp:hf₂); [the known covariate-shift density bounds (`Assumptions.DsKnownDensitiesBounded f₁ f₂ CF`)](hyp:hKnown); [distinctness of the known covariate-shift distributions (`Assumptions.DsDistributionsDistinct F₁ F₂`)](hyp:hDistinct). Then [Distinct actual known probability laws force strictly positive squared signed-density mass;null-version pointwise differences alone do not suffice](goal).

In notation: `0 < ∫ (x : X), (f₂ x - f₁ x) ^ 2 ∂μX`. -/
lemma known_difference_square_positive {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (F₁ F₂ : ProbabilityMeasure X) (f₁ f₂ : X → ℝ)
    (hf₁ : RepresentsDensity μX F₁ f₁) (hf₂ : RepresentsDensity μX F₂ f₂)
    (CF : ℝ) (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF)
    (hDistinct : Assumptions.DsDistributionsDistinct F₁ F₂) :
    0 < ∫ x,(f₂ x-f₁ x)^2 ∂μX := by
  have hI := known_difference_square_integrable μX F₁ F₂ f₁ f₂ hf₁ hf₂ CF hKnown
  have hNE : (∫ x,(f₂ x-f₁ x)^2 ∂μX) ≠ 0 := by
    intro hZero
    have hAE := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg (f₂ x-f₁ x)) hI).mp hZero
    have hEq : f₁ =ᵐ[μX] f₂ := hAE.mono fun x hx => by
      have hSq : (f₂ x-f₁ x)^2=0 := hx
      have hDiff : f₂ x-f₁ x=0 := sq_eq_zero_iff.mp hSq
      linarith
    have hLaw : F₁=F₂ := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [← hf₁.2.2,← hf₂.2.2]
      exact withDensity_congr_ae (hEq.fun_comp ENNReal.ofReal)
    exact hDistinct hLaw
  exact lt_of_le_of_ne (integral_nonneg fun x => sq_nonneg (f₂ x-f₁ x)) (Ne.symm hNE)

/-- Assume [measurability (`Measurable p`)](hyp:hp). Then [The literal binary selected-section ratio is measurable wherever its joint density version is measurable,including raw null points](goal).

In notation: `Measurable (binaryMean p)`. -/
lemma binary_mean_measurable {X : Type*} [MeasurableSpace X]
    (p : X × Bool → ℝ) (hp : Measurable p) : Measurable (binaryMean p) := by
  have h0 := hp.comp (measurable_id.prodMk (measurable_const (a := false)))
  have h1 := hp.comp (measurable_id.prodMk (measurable_const (a := true)))
  exact h1.div (h0.add h1)

/-- With [strict positivity of `l`](hyp:hl); [for almost every `o` under `μX.prod Measure.count`, the bound `l ≤ p o` and the bound `p o ≤ u`](hyp:hBox), [Original AE positive binary cell boxes give AE regression range bounds without altering null-point versions](goal). -/
lemma binary_mean_ae_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (p : X × Bool → ℝ) (l u : ℝ) (hl : 0 < l)
    (hBox : ∀ᵐ o ∂μX.prod (Measure.count : Measure Bool),l ≤ p o ∧ p o ≤ u) :
    ∀ᵐ x ∂μX,0 ≤ binaryMean p x ∧ binaryMean p x ≤ 1 := by
  filter_upwards [Measure.ae_ae_of_ae_prod hBox] with x hx
  have h0 := Measure.ae_count_iff.mp hx false
  have h1 := Measure.ae_count_iff.mp hx true
  have hm : 0 < p (x,false)+p (x,true) := by linarith [h0.1,h1.1]
  constructor
  · exact div_nonneg (hl.le.trans h1.1) hm.le
  · exact (div_le_one hm).mpr (by linarith [h0.1])

/-- Assume [`p` equals `q` almost everywhere under `μX.prod (Measure.count : Measure Bool)`](hyp:hEq). Then [AE equality of joint density versions gives AE equality of their actual binary regression ratios on the original reference](goal). -/
lemma binary_mean_congr_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (p q : X × Bool → ℝ)
    (hEq : p =ᵐ[μX.prod (Measure.count : Measure Bool)] q) :
    binaryMean p =ᵐ[μX] binaryMean q := by
  filter_upwards [Measure.ae_ae_of_ae_prod hEq] with x hx
  change p (x,true)/(p (x,false)+p (x,true))=q (x,true)/(q (x,false)+q (x,true))
  rw [Measure.ae_count_iff.mp hx false,Measure.ae_count_iff.mp hx true]

/-- Assume [the density representation `RepresentsDensity (μX.prod (Measure.count : Measure Bool)) R p`](hyp:hp), and [positivity `0 < l`](hyp:hl), and [the almost-everywhere bounds `∀ᵐ o ∂μX.prod (Measure.count : Measure Bool),l ≤ p o ∧ p o ≤ u`](hyp:hBox), and [the density representation `RepresentsDensity μX F₁ f₁`](hyp:hf₁), and [the density representation `RepresentsDensity μX F₂ f₂`](hyp:hf₂). Then [The original actual distribution-shift target equals the signed-density-weighted global integral of ANY admitted represented raw regression version,after proving absolute integrability](goal).

The conclusion in notation is `Integrable (fun x => binaryMean p x * (f₂ x - f₁ x)) μX ∧ Definitions.DsTarget μX R F₁ F₂ = ∫ (x : X), binaryMean p x * (f₂ x - f₁ x) ∂μX`. -/
lemma known_shift_target_representation {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (R : ProbabilityMeasure (X × Bool)) (p : X × Bool → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) R p)
    (l u : ℝ) (hl : 0 < l)
    (hBox : ∀ᵐ o ∂μX.prod (Measure.count : Measure Bool),l ≤ p o ∧ p o ≤ u)
    (F₁ F₂ : ProbabilityMeasure X) (f₁ f₂ : X → ℝ)
    (hf₁ : RepresentsDensity μX F₁ f₁) (hf₂ : RepresentsDensity μX F₂ f₂) :
    Integrable (fun x => binaryMean p x*(f₂ x-f₁ x)) μX ∧
      Definitions.DsTarget μX R F₁ F₂=∫ x,binaryMean p x*(f₂ x-f₁ x) ∂μX := by
  have hm := binary_mean_measurable p hp.1
  have hBounds := binary_mean_ae_bounds μX p l u hl hBox
  have hAbs : ∀ᵐ x ∂μX,‖binaryMean p x‖ ≤ 1 := hBounds.mono fun x hx => by
    rw [Real.norm_eq_abs,abs_of_nonneg hx.1]
    exact hx.2
  have hI₁ := DensityPresentationComponents.represented_density_integrable μX F₁ f₁ hf₁
  have hI₂ := DensityPresentationComponents.represented_density_integrable μX F₂ f₂ hf₂
  have hProd₁ := hI₁.bdd_mul hm.aestronglyMeasurable hAbs
  have hProd₂ := hI₂.bdd_mul hm.aestronglyMeasurable hAbs
  have hRewrite : (fun x => binaryMean p x*f₂ x-binaryMean p x*f₁ x)=
      (fun x => binaryMean p x*(f₂ x-f₁ x)) := by funext x;ring
  have hInt : Integrable (fun x => binaryMean p x*(f₂ x-f₁ x)) μX := hRewrite ▸ hProd₂.sub hProd₁
  have hVersion : binaryMean (applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) R)=ᵐ[μX] binaryMean p :=
    binary_mean_congr_ae μX _ _ (ApplicationDensityComponents.application_density_ae _ (fun _ => True) R p hp)
  have hAC₁ : (F₁ : Measure X) ≪ μX := by rw [← hf₁.2.2];exact withDensity_absolutelyContinuous _ _
  have hAC₂ : (F₂ : Measure X) ≪ μX := by rw [← hf₂.2.2];exact withDensity_absolutelyContinuous _ _
  constructor
  · exact hInt
  · unfold Definitions.DsTarget
    dsimp only
    rw [integral_congr_ae (hVersion.filter_mono hAC₂.ae_le),integral_congr_ae (hVersion.filter_mono hAC₁.ae_le),
      GeneralUpperBiasComponents.represented_integral μX F₂ f₂ (binaryMean p) hf₂,
      GeneralUpperBiasComponents.represented_integral μX F₁ f₁ (binaryMean p) hf₁,
      ← integral_sub hProd₂ hProd₁,hRewrite]

end Papers.GeneralFunctional.DsLawComponents
