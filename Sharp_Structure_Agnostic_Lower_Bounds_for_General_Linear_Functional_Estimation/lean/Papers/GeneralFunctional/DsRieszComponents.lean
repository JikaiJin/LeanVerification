module
public import Papers.GeneralFunctional.DsNuisanceRegularityComponents
public import Papers.GeneralFunctional.AttRieszComponents

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
namespace Papers.GeneralFunctional.DsRieszComponents

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity μ P p`)](hyp:hp); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity μ F₁ f₁`)](hyp:hf₁); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity μ F₂ f₂`)](hyp:hf₂); [positivity of `l`](hyp:hl); [the almost-everywhere bounds `∀ᵐ (z : Z) ∂μ, l ≤ p z ∧ p z ≤ u`](hyp:hBox); [the almost-everywhere bounds `∀ᵐ (z : Z) ∂μ, |f₁ z| ≤ B ∧ |f₂ z| ≤ B`](hyp:hKnown). Then [Subtracting pairings for TWO ACTUAL known probability laws gives population L2 membership and exact integrable signed-reference pairing,without treating their signed difference as a probability law](goal).

In notation: `MemLp (fun z => (f₂ z - f₁ z) / p z) 2 ↑P ∧ ∀ (h : Z → ℝ), MemLp h 2 μ → Integrable (fun z => h z * (f₂ z - f₁ z)) μ ∧ Integrable (fun z => h z * ((f₂ z - f₁ z) / p z)) ↑P ∧ ∫ (z : Z), h z * ((f₂ z - f₁ z) / p z) ∂↑P = ∫ (z : Z), h z * (f₂ z - f₁ z) ∂μ`. -/
lemma signed_known_law_pairing {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ]
    (P F₁ F₂ : ProbabilityMeasure Z) (p f₁ f₂ : Z → ℝ)
    (hp : RepresentsDensity μ P p) (hf₁ : RepresentsDensity μ F₁ f₁) (hf₂ : RepresentsDensity μ F₂ f₂)
    (l u B : ℝ) (hl : 0 < l) (hBox : ∀ᵐ z ∂μ,l ≤ p z ∧ p z ≤ u)
    (hKnown : ∀ᵐ z ∂μ,|f₁ z| ≤ B ∧ |f₂ z| ≤ B) :
    MemLp (fun z => (f₂ z-f₁ z)/p z) 2 (P : Measure Z) ∧
    ∀ h : Z → ℝ,MemLp h 2 μ →
      Integrable (fun z => h z*(f₂ z-f₁ z)) μ ∧
      Integrable (fun z => h z*((f₂ z-f₁ z)/p z)) (P : Measure Z) ∧
      (∫ z,h z*((f₂ z-f₁ z)/p z) ∂(P : Measure Z))=∫ z,h z*(f₂ z-f₁ z) ∂μ := by
  have hPair₁ := AttRieszComponents.density_riesz_pairing μ P F₁ p f₁ hp hf₁ l u B hl hBox (hKnown.mono fun _ h => h.1)
  have hPair₂ := AttRieszComponents.density_riesz_pairing μ P F₂ p f₂ hp hf₂ l u B hl hBox (hKnown.mono fun _ h => h.2)
  have hRatio : (fun z => f₂ z/p z-f₁ z/p z)=(fun z => (f₂ z-f₁ z)/p z) := by
    funext z
    rw [sub_div]
  have hWeight := hPair₂.1.sub hPair₁.1
  change MemLp (fun z => f₂ z/p z-f₁ z/p z) 2 (P : Measure Z) at hWeight
  rw [hRatio] at hWeight
  refine ⟨hWeight,?_⟩
  intro h hh
  obtain ⟨_hF₁,hP₁,hEq₁⟩ := hPair₁.2 h hh
  obtain ⟨_hF₂,hP₂,hEq₂⟩ := hPair₂.2 h hh
  have hI := hh.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hRef₁ : Integrable (fun z => h z*f₁ z) μ := by
    have hMul := hI.bdd_mul (c := B) hf₁.1.aestronglyMeasurable
      (hKnown.mono fun z hz => by simpa only [Real.norm_eq_abs] using hz.1)
    simpa only [mul_comm] using hMul
  have hRef₂ : Integrable (fun z => h z*f₂ z) μ := by
    have hMul := hI.bdd_mul (c := B) hf₂.1.aestronglyMeasurable
      (hKnown.mono fun z hz => by simpa only [Real.norm_eq_abs] using hz.2)
    simpa only [mul_comm] using hMul
  have hRef : Integrable (fun z => h z*(f₂ z-f₁ z)) μ :=
    (hRef₂.sub hRef₁).congr (ae_of_all _ fun z => by
      change h z*f₂ z-h z*f₁ z=h z*(f₂ z-f₁ z)
      ring)
  have hPop : Integrable (fun z => h z*((f₂ z-f₁ z)/p z)) (P : Measure Z) :=
    (hP₂.sub hP₁).congr (ae_of_all _ fun z => by
      change h z*(f₂ z/p z)-h z*(f₁ z/p z)=h z*((f₂ z-f₁ z)/p z)
      rw [sub_div,mul_sub])
  refine ⟨hRef,hPop,?_⟩
  calc
    (∫ z,h z*((f₂ z-f₁ z)/p z) ∂(P : Measure Z))=
        (∫ z,h z*(f₂ z/p z) ∂(P : Measure Z))-(∫ z,h z*(f₁ z/p z) ∂(P : Measure Z)) := by
      rw [← integral_sub hP₂ hP₁]
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        change h z*((f₂ z-f₁ z)/p z)=h z*(f₂ z/p z)-h z*(f₁ z/p z)
        rw [sub_div,mul_sub]
    _ = (∫ z,h z ∂(F₂ : Measure Z))-(∫ z,h z ∂(F₁ : Measure Z)) := by rw [← hEq₂,← hEq₁]
    _ = (∫ z,h z*f₂ z ∂μ)-(∫ z,h z*f₁ z ∂μ) := by
      rw [GeneralUpperBiasComponents.represented_integral μ F₂ f₂ h hf₂,
        GeneralUpperBiasComponents.represented_integral μ F₁ f₁ h hf₁]
    _ = ∫ z,h z*(f₂ z-f₁ z) ∂μ := by
      rw [← integral_sub hRef₂ hRef₁]
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        change h z*f₂ z-h z*f₁ z=h z*(f₂ z-f₁ z)
        ring

universe v

/-- For [the measure `μX` on `X`](hyp:μX); [the function `f₁, f₂` with input and output type `X → ℝ`](hyp:f₁,f₂); [the parameter `_z` in `X × PUnit.{v + 1}`](hyp:_z); [the function `h` with input and output type `X × PUnit.{v + 1} → ℝ`](hyp:h), [Names the ORIGINAL global signed-weight map on the entire raw nuisance function;its evaluation coordinate is unused](goal). -/
noncomputable def globalShiftMap {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (f₁ f₂ : X → ℝ) (_z : X × PUnit.{v+1}) (h : X × PUnit.{v+1} → ℝ) : ℝ :=
  ∫ x,h (x,PUnit.unit)*(f₂ x-f₁ x) ∂μX

/-- Assume [integrability expressed by `Integrable (fun z => h z*b z.1) (μX.prod (Measure.count : Measure PUnit.{v+1}))`](hyp:hI). Then [A singleton reference weighted integral equals the original global map after absolute integrability is supplied](goal).

The conclusion in notation is `Integrable (fun x => h (x, PUnit.unit) * b x) μX ∧ ∫ (z : X × PUnit.{v + 1}), h z * b z.1 ∂μX.prod Measure.count = ∫ (x : X), h (x, PUnit.unit) * b x ∂μX`. -/
lemma singleton_weighted_reference_integral {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (b : X → ℝ) (h : X × PUnit.{v+1} → ℝ)
    (hI : Integrable (fun z => h z*b z.1) (μX.prod (Measure.count : Measure PUnit.{v+1}))) :
    Integrable (fun x => h (x,PUnit.unit)*b x) μX ∧
      (∫ z,h z*b z.1 ∂μX.prod (Measure.count : Measure PUnit.{v+1}))=∫ x,h (x,PUnit.unit)*b x ∂μX := by
  constructor
  · simpa [integral_count] using hI.integral_prod_left
  · rw [integral_prod _ hI]
    simp [integral_count]

/-- Assume [for every `h ∈ H`, `(fun x => h (x,PUnit.unit)*(f₂ x-f₁ x))` is integrable under `μX`](hyp:hH). Then [The ORIGINAL nonlocal global map is linear on any raw domain with its genuine weighted integrability,not by a point-evaluation argument](goal). -/
lemma global_map_linear_on_domain {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (f₁ f₂ : X → ℝ) (H : Set (X × PUnit.{v+1} → ℝ))
    (hH : ∀ h ∈ H,Integrable (fun x => h (x,PUnit.unit)*(f₂ x-f₁ x)) μX) (z : X × PUnit.{v+1}) :
    LinearOnDomain H (globalShiftMap μX f₁ f₂ z) := by
  constructor
  · intro h hh k hk _hSum
    change (∫ x,(h (x,PUnit.unit)+k (x,PUnit.unit))*(f₂ x-f₁ x) ∂μX)=_
    simp_rw [add_mul]
    exact integral_add (hH h hh) (hH k hk)
  · intro a h _hh _hScale
    change (∫ x,(a*h (x,PUnit.unit))*(f₂ x-f₁ x) ∂μX)=a*(∫ x,h (x,PUnit.unit)*(f₂ x-f₁ x) ∂μX)
    simp_rw [mul_assoc]
    exact integral_const_mul a _

/-- [The raw binary marginal is exactly the sum of its two outcome cells at every covariate](goal). -/
lemma marginal_density_formula {Z : Type*}
    (p : Z × Bool → ℝ) : marginalDensity (Measure.count : Measure Bool) p=DsNuisanceRegularityComponents.binaryMarginalMap p := by
  funext z
  change (∫ y : Bool,p (z,y) ∂Measure.count)=p (z,false)+p (z,true)
  simp [integral_count,Fintype.univ_bool]
  exact add_comm _ _

/-- [Computes the ORIGINAL single-Bool score after conditional averaging,including a zero raw marginal](goal). -/
lemma score_conditional_mean {Z : Type*}
    (p : Z × Bool → ℝ) (z : Z) (a : ℝ) :
    conditionalScoreMean (Measure.count : Measure Bool) p binaryMeanScore z a=
      (p (z,true)-a*DsNuisanceRegularityComponents.binaryMarginalMap p z)/DsNuisanceRegularityComponents.binaryMarginalMap p z := by
  simp only [conditionalScoreMean,marginal_density_formula]
  simp [binaryMeanScore,integral_count,Fintype.univ_bool]
  congr 1
  change _=p (z,true)-a*(p (z,false)+p (z,true))
  ring

/-- [Differentiates the actual averaged binary score for every scalar shift and every raw marginal,without replacing it by the derivative before averaging](goal). -/
lemma score_curve_derivative {Z : Type*}
    (p : Z × Bool → ℝ) (γ : Z → ℝ) (z : Z) (a : ℝ) :
    HasDerivAt (fun t => conditionalScoreMean (Measure.count : Measure Bool) p binaryMeanScore z (γ z+t))
      (-DsNuisanceRegularityComponents.binaryMarginalMap p z/DsNuisanceRegularityComponents.binaryMarginalMap p z) a := by
  let : NormedAlgebra ℝ ℝ := NormedAlgebra.id ℝ
  simp only [score_conditional_mean]
  have h := ((hasDerivAt_const a (p (z,true))).sub
    (((hasDerivAt_const a (γ z)).add (hasDerivAt_id a)).mul_const
      (DsNuisanceRegularityComponents.binaryMarginalMap p z))).div_const
        (DsNuisanceRegularityComponents.binaryMarginalMap p z)
  simpa using h

/-- [Identifies the ORIGINAL fixed score derivative after averaging globally as minus marginal divided by marginal](goal). -/
lemma score_derivative {Z : Type*}
    (p : Z × Bool → ℝ) (γ : Z → ℝ) (z : Z) :
    conditionalScoreDerivative (Measure.count : Measure Bool) p binaryMeanScore γ z=
      -DsNuisanceRegularityComponents.binaryMarginalMap p z/DsNuisanceRegularityComponents.binaryMarginalMap p z :=
  (score_curve_derivative p γ z 0).deriv

-- keep: Currently unused saved-checkpoint/API compatibility endpoint score_second_derivative in DsRieszComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [The actual second derivative of the original averaged affine binary score vanishes globally](goal). -/
lemma score_second_derivative {Z : Type*}
    (p : Z × Bool → ℝ) (γ : Z → ℝ) (z : Z) :
    conditionalScoreSecondDerivative (Measure.count : Measure Bool) p binaryMeanScore γ z=0 := by
  have h : (fun a => deriv (fun t => conditionalScoreMean (Measure.count : Measure Bool) p binaryMeanScore z (γ z+t)) a)=
      (fun _ => -DsNuisanceRegularityComponents.binaryMarginalMap p z/DsNuisanceRegularityComponents.binaryMarginalMap p z) := by
    funext a
    exact (score_curve_derivative p γ z a).deriv
  unfold conditionalScoreSecondDerivative
  rw [h]
  exact (hasDerivAt_const (0 : ℝ) _).deriv

/-- Assume [`p` is measurable](hyp:hp). Then [The original fixed averaged-score derivative is measurable for every measurable joint raw version](goal). -/
lemma score_derivative_measurable {Z : Type*} [MeasurableSpace Z]
    (p : Z × Bool → ℝ) (hp : Measurable p) (γ : Z → ℝ) :
    Measurable (conditionalScoreDerivative (Measure.count : Measure Bool) p binaryMeanScore γ) := by
  have hEq : conditionalScoreDerivative (Measure.count : Measure Bool) p binaryMeanScore γ=
      (fun z => -DsNuisanceRegularityComponents.binaryMarginalMap p z/DsNuisanceRegularityComponents.binaryMarginalMap p z) := by
    funext z
    exact score_derivative p γ z
  rw [hEq]
  have hm := DsNuisanceRegularityComponents.marginal_map_measurable p hp
  exact hm.neg.div hm

/-- [The literal binary conditional mean solves the original averaged score equation at every raw covariate,including zero-marginal null versions](goal). -/
lemma score_conditional_root {Z : Type*}
    (p : Z × Bool → ℝ) (z : Z) :
    conditionalScoreMean (Measure.count : Measure Bool) p binaryMeanScore z (binaryMean p z)=0 := by
  rw [score_conditional_mean]
  change (p (z,true)-(p (z,true)/DsNuisanceRegularityComponents.binaryMarginalMap p z)*
    DsNuisanceRegularityComponents.binaryMarginalMap p z)/DsNuisanceRegularityComponents.binaryMarginalMap p z=0
  by_cases hm : DsNuisanceRegularityComponents.binaryMarginalMap p z=0
  · simp [hm]
  · rw [div_mul_cancel₀ _ hm,sub_self,zero_div]

/-- [The ORIGINAL fixed minus-alpha-times-averaged-score derivative is exactly the signed difference over the raw marginal;no different representer is selected](goal). -/
lemma fixed_weight_formula {X : Type*} (f₁ f₂ : X → ℝ)
    (p : (X × PUnit.{v+1}) × Bool → ℝ) (q γ : X × PUnit.{v+1} → ℝ) :
    (fun z => -Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) p q z*
      conditionalScoreDerivative (Measure.count : Measure Bool) p binaryMeanScore γ z)=
      (fun z => (f₂ z.1-f₁ z.1)/DsNuisanceRegularityComponents.binaryMarginalMap p z) := by
  funext z
  change -(rawAlpha (dsAlphaSlice f₁ f₂) p q z)*conditionalScoreDerivative (Measure.count : Measure Bool) p binaryMeanScore γ z=_
  rw [DsNuisanceRegularityComponents.alpha_constant_identity,score_derivative]
  by_cases hm : DsNuisanceRegularityComponents.binaryMarginalMap p z=0
  · simp [hm]
  · rw [neg_div,div_self hm]
    ring

/-- [The original selected singleton DS regression is exactly the raw binary mean at every covariate](goal). -/
lemma selected_gamma_formula {X : Type*} (p : (X × PUnit.{v+1}) × Bool → ℝ) :
    Definitions.selectedGamma dsGammaSlice p=binaryMean p := by
  funext z
  rcases z with ⟨x,a⟩
  cases a
  rfl

/-- Assume [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) {h | ∀ o,l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd). Then [Every admitted original candidate has the actual represented covariate marginal and its genuine two-cell lower and upper bounds](goal). -/
lemma candidate_marginal_data {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ)
    (model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})))
    (P : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool)) (Q : ProbabilityMeasure (X × PUnit.{v+1}))
    (p : (X × PUnit.{v+1}) × Bool → ℝ) (q : X × PUnit.{v+1} → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model P Q p q) :
    RepresentsDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) (trainingMarginal P)
      (DsNuisanceRegularityComponents.binaryMarginalMap p) ∧
    ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit.{v+1}),
      2*l ≤ DsNuisanceRegularityComponents.binaryMarginalMap p z ∧ DsNuisanceRegularityComponents.binaryMarginalMap p z ≤ 2*u := by
  have hRep := GeneralUpperBiasComponents.marginal_represents (μX.prod (Measure.count : Measure PUnit.{v+1}))
    (Measure.count : Measure Bool) P p hAd.2.1
  rw [marginal_density_formula] at hRep
  refine ⟨hRep,?_⟩
  filter_upwards [DsNuisanceRegularityComponents.admitted_binary_cells μX l u model P Q p q hAd] with z hz
  change 2*l ≤ p (z,false)+p (z,true) ∧ p (z,false)+p (z,true) ≤ 2*u
  exact ⟨by linarith [(hz false).1,(hz true).1],by linarith [(hz false).2,(hz true).2]⟩

/-- With [strict positivity of `l`](hyp:hl); [membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool), l ≤ h o ∧ h o ≤ u} model P Q p q`](hyp:hAd), [Original DS regression versions are measurable,reference L2,and bounded in the original reference AE sense](goal). -/
lemma candidate_gamma_data {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})))
    (P : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool)) (Q : ProbabilityMeasure (X × PUnit.{v+1}))
    (p : (X × PUnit.{v+1}) × Bool → ℝ) (q : X × PUnit.{v+1} → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model P Q p q) :
    Measurable (Definitions.selectedGamma dsGammaSlice p) ∧
    MemLp (Definitions.selectedGamma dsGammaSlice p) 2 (μX.prod (Measure.count : Measure PUnit.{v+1})) ∧
    ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit.{v+1}),
      0 ≤ Definitions.selectedGamma dsGammaSlice p z ∧ Definitions.selectedGamma dsGammaSlice p z ≤ 1 := by
  have hCells := DsNuisanceRegularityComponents.admitted_binary_cells μX l u model P Q p q hAd
  have hBox : ∀ᵐ o ∂(μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool),l ≤ p o ∧ p o ≤ u :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage hAd.2.1.1)).mpr
      (hCells.mono fun z hz => ae_of_all _ fun y => hz y)
  rw [selected_gamma_formula]
  have hm := DsLawComponents.binary_mean_measurable p hAd.2.1.1
  have hRange := DsLawComponents.binary_mean_ae_bounds _ p l u hl hBox
  refine ⟨hm,?_,hRange⟩
  apply MemLp.of_bound hm.aestronglyMeasurable 1
  filter_upwards [hRange] with z hz
  rw [Real.norm_eq_abs,abs_of_nonneg hz.1]
  exact hz.2

/-- Assume [positivity `0 < l`](hyp:hl), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) {h | ∀ o,l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd). Then [The SAME measurable reference-L2 raw domain is dense in EVERY actual candidate population L2 and contains the original regression](goal).

The conclusion in notation is `Assumptions.IsDenseFunctionDomain P (AteRieszComponents.referenceFunctionDomain (μX.prod Measure.count)) ∧ Definitions.selectedGamma dsGammaSlice p ∈ AteRieszComponents.referenceFunctionDomain (μX.prod Measure.count)`. -/
lemma candidate_dense_domain {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})))
    (P : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool)) (Q : ProbabilityMeasure (X × PUnit.{v+1}))
    (p : (X × PUnit.{v+1}) × Bool → ℝ) (q : X × PUnit.{v+1} → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model P Q p q) :
    Assumptions.IsDenseFunctionDomain P (AteRieszComponents.referenceFunctionDomain (μX.prod (Measure.count : Measure PUnit.{v+1}))) ∧
      Definitions.selectedGamma dsGammaSlice p ∈ AteRieszComponents.referenceFunctionDomain (μX.prod (Measure.count : Measure PUnit.{v+1})) := by
  obtain ⟨hRep,hBounds⟩ := candidate_marginal_data μX l u model P Q p q hAd
  have hUpper := TargetDifferentialComponents.measure_domination_of_density_upper _ (trainingMarginal P) _ hRep (2*u) (hBounds.mono fun _ h => h.2)
  obtain ⟨D,hD,hLower⟩ := AteRieszComponents.reference_domination_of_density_lower _ (trainingMarginal P) _ hRep (2*l) (by positivity) (hBounds.mono fun _ h => h.1)
  have hGamma := candidate_gamma_data μX l u hl model P Q p q hAd
  exact ⟨AteRieszComponents.reference_domain_dense _ P _ D ENNReal.ofReal_ne_top hD hUpper hLower,hGamma.1,hGamma.2.1⟩

/-- Assume [positivity `0 < l`](hyp:hl), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) {h | ∀ o,l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd). Then [The original actual averaged-score derivative is nonzero under each admitted candidate's actual covariate marginal](goal).

The conclusion in notation is `∀ᵐ (z : X × PUnit.{v + 1}) ∂↑(trainingMarginal P), conditionalScoreDerivative Measure.count p binaryMeanScore γ z ≠ 0`. -/
lemma candidate_score_derivative_nonzero {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})))
    (P : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool)) (Q : ProbabilityMeasure (X × PUnit.{v+1}))
    (p : (X × PUnit.{v+1}) × Bool → ℝ) (q γ : X × PUnit.{v+1} → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model P Q p q) :
    ∀ᵐ z ∂(trainingMarginal P : Measure (X × PUnit.{v+1})),conditionalScoreDerivative (Measure.count : Measure Bool) p binaryMeanScore γ z ≠ 0 := by
  obtain ⟨hRep,hBounds⟩ := candidate_marginal_data μX l u model P Q p q hAd
  have hAC : (trainingMarginal P : Measure (X × PUnit.{v+1})) ≪ μX.prod (Measure.count : Measure PUnit.{v+1}) := by
    rw [← hRep.2.2]
    exact withDensity_absolutelyContinuous _ _
  filter_upwards [hBounds.filter_mono hAC.ae_le] with z hz
  have hm : DsNuisanceRegularityComponents.binaryMarginalMap p z ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < 2*l) hz.1).ne'
  rw [score_derivative]
  exact div_ne_zero (neg_ne_zero.mpr hm) hm

/-- Assume [positivity of `l`](hyp:hl); [measurability (`Measurable f₁`)](hyp:hf₁); [measurability (`Measurable f₂`)](hyp:hf₂); [the known covariate-shift density bounds (`Assumptions.DsKnownDensitiesBounded f₁ f₂ CF`)](hyp:hKnown); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool), l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd). Then [The fixed original DS auxiliary is measurable and uniformly reference-AE bounded using only the genuine marginal lower bound and original known density cap](goal).

In notation: `Measurable (Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) p q) ∧ ∀ᵐ (z : X × PUnit.{v + 1}) ∂μX.prod Measure.count, |Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) p q z| ≤ 2 * CF / (2 * l)`. -/
lemma candidate_alpha_data {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u CF : ℝ) (hl : 0 < l)
    (f₁ f₂ : X → ℝ) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF)
    (model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})))
    (P : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool)) (Q : ProbabilityMeasure (X × PUnit.{v+1}))
    (p : (X × PUnit.{v+1}) × Bool → ℝ) (q : X × PUnit.{v+1} → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model P Q p q) :
    Measurable (Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) p q) ∧
    ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit.{v+1}),
      |Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) p q z| ≤ (2*CF)/(2*l) := by
  have hCF : 0 < CF := hKnown.1
  have hEq : Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) p q=
      (fun z => (f₂ z.1-f₁ z.1)/DsNuisanceRegularityComponents.binaryMarginalMap p z) := by
    change rawAlpha (dsAlphaSlice f₁ f₂) p q=_
    rw [DsNuisanceRegularityComponents.alpha_constant_identity]
  rw [hEq]
  refine ⟨((hf₂.sub hf₁).comp measurable_fst).div (DsNuisanceRegularityComponents.marginal_map_measurable p hAd.2.1.1),?_⟩
  filter_upwards [(candidate_marginal_data μX l u model P Q p q hAd).2] with z hz
  have hm : 0 < DsNuisanceRegularityComponents.binaryMarginalMap p z := lt_of_lt_of_le (by positivity : 0 < 2*l) hz.1
  have hDelta : |f₂ z.1-f₁ z.1| ≤ 2*CF := (abs_sub _ _).trans (by linarith [(hKnown.2 z.1).1,(hKnown.2 z.1).2])
  rw [abs_div,abs_of_pos hm]
  apply (div_le_iff₀ hm).mpr
  calc
    _ ≤ 2*CF := hDelta
    _ = ((2*CF)/(2*l))*(2*l) := (div_mul_cancel₀ _ (by positivity : 2*l ≠ 0)).symm
    _ ≤ ((2*CF)/(2*l))*DsNuisanceRegularityComponents.binaryMarginalMap p z := mul_le_mul_of_nonneg_left hz.1 (by positivity)

/-- Assume [positivity of `l`](hyp:hl); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity μX F₁ f₁`)](hyp:hf₁); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity μX F₂ f₂`)](hyp:hf₂); [the known covariate-shift density bounds (`Assumptions.DsKnownDensitiesBounded f₁ f₂ CF`)](hyp:hKnown); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool), l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd). Then [Genuine actual known-law pairings identify the ORIGINAL fixed representer with the global signed integral for EVERY reference L2 function](goal).

In notation: `Measurable (Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) p q) ∧ MemLp (fun z => -Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) p q z * conditionalScoreDerivative Measure.count p binaryMeanScore γ z) 2 ↑(trainingMarginal P) ∧ ∀ (h : X × PUnit.{v + 1} → ℝ), MemLp h 2 (μX.prod Measure.count) → Integrable (fun x => h (x, PUnit.unit) * (f₂ x - f₁ x)) μX ∧ Integrable (fun z => h z * (-Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) p q z * conditionalScoreDerivative Measure.count p binaryMeanScore γ z)) ↑(trainingMarginal P) ∧ ∫ (z : X × PUnit.{v + 1}), h z * (-Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) p q z * conditionalScoreDerivative Measure.count p binaryMeanScore γ z) ∂↑(trainingMarginal P) = ∫ (x : X), h (x, PUnit.unit) * (f₂ x - f₁ x) ∂μX`. -/
lemma candidate_riesz_data {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u CF : ℝ) (hl : 0 < l)
    (F₁ F₂ : ProbabilityMeasure X) (f₁ f₂ : X → ℝ)
    (hf₁ : RepresentsDensity μX F₁ f₁) (hf₂ : RepresentsDensity μX F₂ f₂)
    (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF)
    (model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})))
    (P : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool)) (Q : ProbabilityMeasure (X × PUnit.{v+1}))
    (p : (X × PUnit.{v+1}) × Bool → ℝ) (q γ : X × PUnit.{v+1} → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model P Q p q) :
    Measurable (Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) p q) ∧
    MemLp (fun z => -Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) p q z*
      conditionalScoreDerivative (Measure.count : Measure Bool) p binaryMeanScore γ z) 2 (trainingMarginal P : Measure (X × PUnit.{v+1})) ∧
    ∀ h : X × PUnit.{v+1} → ℝ,MemLp h 2 (μX.prod (Measure.count : Measure PUnit.{v+1})) →
      Integrable (fun x => h (x,PUnit.unit)*(f₂ x-f₁ x)) μX ∧
      Integrable (fun z => h z*(-Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) p q z*
        conditionalScoreDerivative (Measure.count : Measure Bool) p binaryMeanScore γ z)) (trainingMarginal P : Measure (X × PUnit.{v+1})) ∧
      (∫ z,h z*(-Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) p q z*
        conditionalScoreDerivative (Measure.count : Measure Bool) p binaryMeanScore γ z) ∂(trainingMarginal P : Measure (X × PUnit.{v+1})))=
        ∫ x,h (x,PUnit.unit)*(f₂ x-f₁ x) ∂μX := by
  let μ := μX.prod (Measure.count : Measure PUnit.{v+1})
  obtain ⟨hMarg,hBounds⟩ := candidate_marginal_data μX l u model P Q p q hAd
  have hF₁ : RepresentsDensity μ (liftAbsentTarget F₁) (fun z => f₁ z.1) := AttPresentationComponents.target_density_lift μX F₁ f₁ hf₁
  have hF₂ : RepresentsDensity μ (liftAbsentTarget F₂) (fun z => f₂ z.1) := AttPresentationComponents.target_density_lift μX F₂ f₂ hf₂
  have hPair := signed_known_law_pairing μ (trainingMarginal P) (liftAbsentTarget F₁) (liftAbsentTarget F₂)
    (DsNuisanceRegularityComponents.binaryMarginalMap p) (fun z => f₁ z.1) (fun z => f₂ z.1) hMarg hF₁ hF₂
    (2*l) (2*u) CF (by positivity) hBounds (ae_of_all _ fun z => hKnown.2 z.1)
  have hEq (z : X × PUnit.{v+1}) : -Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) p q z*
      conditionalScoreDerivative (Measure.count : Measure Bool) p binaryMeanScore γ z=
      (f₂ z.1-f₁ z.1)/DsNuisanceRegularityComponents.binaryMarginalMap p z := congrFun (fixed_weight_formula f₁ f₂ p q γ) z
  refine ⟨(candidate_alpha_data μX l u CF hl f₁ f₂ hf₁.1 hf₂.1 hKnown model P Q p q hAd).1,?_,?_⟩
  · exact (memLp_congr_ae (ae_of_all _ fun z => (hEq z).symm)).mp hPair.1
  · intro h hh
    obtain ⟨hRef,hPop,hPopEq⟩ := hPair.2 h hh
    obtain ⟨hGlobal,hGlobalEq⟩ := singleton_weighted_reference_integral μX (fun x => f₂ x-f₁ x) h hRef
    refine ⟨hGlobal,hPop.congr (ae_of_all _ fun z => congrArg (fun t => h z*t) (hEq z).symm),?_⟩
    calc
      _ = ∫ z,h z*((f₂ z.1-f₁ z.1)/DsNuisanceRegularityComponents.binaryMarginalMap p z) ∂(trainingMarginal P : Measure (X × PUnit.{v+1})) :=
        integral_congr_ae (ae_of_all _ fun z => congrArg (fun t => h z*t) (hEq z))
      _ = ∫ z,h z*(f₂ z.1-f₁ z.1) ∂μ := hPopEq
      _ = ∫ x,h (x,PUnit.unit)*(f₂ x-f₁ x) ∂μX := hGlobalEq

/-- With [measurability of `g`](hyp:hg), [The original binary residual score composed with any measurable nuisance is measurable on the full observation space](goal). -/
lemma score_composition_measurable {Z : Type*} [MeasurableSpace Z]
    (g : Z → ℝ) (hg : Measurable g) : Measurable (fun o : Z × Bool => binaryMeanScore o (g o.1)) := by
  have hY : Measurable (fun y : Bool => if y then (1 : ℝ) else 0) := measurable_of_countable _
  exact (hY.comp measurable_snd).sub (hg.comp measurable_fst)

/-- With [strict positivity of `l`](hyp:hl); [membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool), l ≤ h o ∧ h o ≤ u} model P Q p q`](hyp:hAd), [The actual original residual score at every admitted DS regression is absolutely integrable under its actual joint law](goal). -/
lemma candidate_score_integrable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})))
    (P : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool)) (Q : ProbabilityMeasure (X × PUnit.{v+1}))
    (p : (X × PUnit.{v+1}) × Bool → ℝ) (q : X × PUnit.{v+1} → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model P Q p q) :
    Integrable (fun o => binaryMeanScore o (Definitions.selectedGamma dsGammaSlice p o.1)) (P : Measure ((X × PUnit.{v+1}) × Bool)) := by
  have hGamma := candidate_gamma_data μX l u hl model P Q p q hAd
  have hMarg := (candidate_marginal_data μX l u model P Q p q hAd).1
  have hAC : (trainingMarginal P : Measure (X × PUnit.{v+1})) ≪ μX.prod (Measure.count : Measure PUnit.{v+1}) := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hPull := ae_of_ae_map measurable_fst.aemeasurable (hGamma.2.2.filter_mono hAC.ae_le)
  apply Integrable.of_bound (score_composition_measurable _ hGamma.1).aestronglyMeasurable 2
  filter_upwards [hPull] with o ho
  change |(if o.2 then (1 : ℝ) else 0)-Definitions.selectedGamma dsGammaSlice p o.1| ≤ 2
  have hG : |Definitions.selectedGamma dsGammaSlice p o.1| ≤ 1 := by rw [abs_of_nonneg ho.1];exact ho.2
  have hY : |(if o.2 then (1 : ℝ) else 0)| ≤ 1 := by cases o.2 <;> norm_num
  exact (abs_sub _ _).trans (by linarith)

/-- Assume [`l` is positive](hyp:hl); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) {h | ∀ o,l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd). Then [Every actual admitted candidate satisfies the ORIGINAL conditional score moment with its original selected binary regression](goal). -/
lemma candidate_score_moment {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})))
    (P : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool)) (Q : ProbabilityMeasure (X × PUnit.{v+1}))
    (p : (X × PUnit.{v+1}) × Bool → ℝ) (q : X × PUnit.{v+1} → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model P Q p q) :
    Definitions.ScoreMoment P (fun _ => Definitions.selectedGamma dsGammaSlice p) binaryMeanScore := by
  have hI := candidate_score_integrable μX l u hl model P Q p q hAd
  have hCond := GeneralUpperBiasComponents.score_condExp (μX.prod (Measure.count : Measure PUnit.{v+1}))
    (Measure.count : Measure Bool) P p binaryMeanScore (Definitions.selectedGamma dsGammaSlice p) hAd.2.1 hI
  have hRoot (z : X × PUnit.{v+1}) : conditionalScoreMean (Measure.count : Measure Bool) p binaryMeanScore z
      (Definitions.selectedGamma dsGammaSlice p z)=0 := by
    rw [selected_gamma_formula]
    exact score_conditional_root p z
  exact hCond.trans (ae_of_all _ fun o => hRoot o.1)

/-- Assume [positivity `0 < l`](hyp:hl), and [the density representation `RepresentsDensity μX F₁ f₁`](hyp:hf₁), and [the density representation `RepresentsDensity μX F₂ f₂`](hyp:hf₂), and [one positive constant bounding the absolute values of both known functions everywhere (`Assumptions.DsKnownDensitiesBounded f₁ f₂ CF`)](hyp:hKnown), and [the quantified bounds and implications `∀ PQ ∈ model,Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) {h | ∀ o,l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (p PQ.1) (q PQ.2)`](hyp:hAdAll). Then [BOTH fixed original weights and the GLOBAL map admit ONE actual population dual agreeing EVERY common raw-domain function,with the full original LinearRieszObjects predicate retained](goal).

The conclusion in notation is `have γ := fun P => Definitions.selectedGamma dsGammaSlice (p P); have α := fun P Q => Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) (p P) (q Q); have νρ := fun P => conditionalScoreDerivative Measure.count (p P) binaryMeanScore (γ P); have νm := fun P Q z => -α P Q z * νρ P z; Assumptions.LinearRieszObjects Measure.count model p γ α νm νρ (DsRieszComponents.globalShiftMap μX f₁ f₂) binaryMeanScore (AteRieszComponents.referenceFunctionDomain (μX.prod Measure.count))`. -/
lemma linear_riesz_objects {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u CF : ℝ) (hl : 0 < l)
    (F₁ F₂ : ProbabilityMeasure X) (f₁ f₂ : X → ℝ)
    (hf₁ : RepresentsDensity μX F₁ f₁) (hf₂ : RepresentsDensity μX F₂ f₂)
    (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF)
    (model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})))
    (p : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) → (X × PUnit.{v+1}) × Bool → ℝ)
    (q : ProbabilityMeasure (X × PUnit.{v+1}) → X × PUnit.{v+1} → ℝ)
    (hAdAll : ∀ PQ ∈ model,Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (p PQ.1) (q PQ.2)) :
    let γ := fun P => Definitions.selectedGamma dsGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) (p P) (q Q)
    let νρ := fun P => conditionalScoreDerivative (Measure.count : Measure Bool) (p P) binaryMeanScore (γ P)
    let νm := fun P Q z => -α P Q z*νρ P z
    Assumptions.LinearRieszObjects (Measure.count : Measure Bool) model p γ α νm νρ (globalShiftMap μX f₁ f₂) binaryMeanScore
      (AteRieszComponents.referenceFunctionDomain (μX.prod (Measure.count : Measure PUnit.{v+1}))) := by
  dsimp only
  let γ := fun P => Definitions.selectedGamma dsGammaSlice (p P)
  let α := fun P Q => Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) (p P) (q Q)
  let νρ := fun P => conditionalScoreDerivative (Measure.count : Measure Bool) (p P) binaryMeanScore (γ P)
  let νm := fun P Q z => -α P Q z*νρ P z
  intro PQ hPQ
  have hAd := hAdAll PQ hPQ
  obtain ⟨hDense,hGamma⟩ := candidate_dense_domain μX l u hl model PQ.1 PQ.2 (p PQ.1) (q PQ.2) hAd
  obtain ⟨_hAM,hW,hI⟩ := candidate_riesz_data μX l u CF hl F₁ F₂ f₁ f₂ hf₁ hf₂ hKnown model PQ.1 PQ.2 (p PQ.1) (q PQ.2) (γ PQ.1) hAd
  have hMeas := score_derivative_measurable (p PQ.1) hAd.2.1.1 (γ PQ.1)
  have hNZ := candidate_score_derivative_nonzero μX l u hl model PQ.1 PQ.2 (p PQ.1) (q PQ.2) (γ PQ.1) hAd
  obtain ⟨L,hPair⟩ := AteRieszComponents.population_pairing_dual PQ.1 (νm PQ.1 PQ.2) hW
  refine ⟨hDense,hGamma,?_,hMeas,hNZ,Filter.EventuallyEq.rfl,?_,hW,L,hPair,?_⟩
  · intro z
    exact global_map_linear_on_domain μX f₁ f₂ _ (fun h hh => (hI h hh.2).1) z
  · filter_upwards [hNZ] with z hz
    change α PQ.1 PQ.2 z = -(-α PQ.1 PQ.2 z*νρ PQ.1 z)/νρ PQ.1 z
    change νρ PQ.1 z ≠ 0 at hz
    field_simp [hz]
  · intro h hh
    have hPop := (hDense.2.2.2.1 h hh).2
    refine ⟨hPop,?_⟩
    rw [hPair]
    calc
      (∫ z,(hPop.toLp h : X × PUnit.{v+1} → ℝ) z*νm PQ.1 PQ.2 z ∂(trainingMarginal PQ.1 : Measure (X × PUnit.{v+1})))=
          ∫ z,h z*νm PQ.1 PQ.2 z ∂(trainingMarginal PQ.1 : Measure (X × PUnit.{v+1})) := by
        apply integral_congr_ae
        filter_upwards [hPop.coeFn_toLp] with z hz
        rw [hz]
      _ = ∫ x,h (x,PUnit.unit)*(f₂ x-f₁ x) ∂μX := (hI h hh.2).2.2
      _ = ∫ z,globalShiftMap μX f₁ f₂ z h ∂(PQ.2 : Measure (X × PUnit.{v+1})) := by
        simp [globalShiftMap]

/-- Assume [positivity `0 < l`](hyp:hl), and [the density representation `RepresentsDensity μX F₁ f₁`](hyp:hf₁), and [the density representation `RepresentsDensity μX F₂ f₂`](hyp:hf₂), and [one positive constant bounding the absolute values of both known functions everywhere (`Assumptions.DsKnownDensitiesBounded f₁ f₂ CF`)](hyp:hKnown), and [the quantified bounds and implications `∀ PQ ∈ model,Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) {h | ∀ o,l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (p PQ.1) (q PQ.2)`](hyp:hAdAll). Then [ALL original domain,Riesz,score and ordered mixed-model integrands are absolutely integrable for the GLOBAL DS map and original fixed weights](goal).

The conclusion in notation is `have γ := fun P => Definitions.selectedGamma dsGammaSlice (p P); have α := fun P Q => Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) (p P) (q Q); have νρ := fun P => conditionalScoreDerivative Measure.count (p P) binaryMeanScore (γ P); have νm := fun P Q z => -α P Q z * νρ P z; Assumptions.ExpectationsIntegrable model γ α νm (DsRieszComponents.globalShiftMap μX f₁ f₂) binaryMeanScore (AteRieszComponents.referenceFunctionDomain (μX.prod Measure.count))`. -/
lemma expectations_integrable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u CF : ℝ) (hl : 0 < l)
    (F₁ F₂ : ProbabilityMeasure X) (f₁ f₂ : X → ℝ)
    (hf₁ : RepresentsDensity μX F₁ f₁) (hf₂ : RepresentsDensity μX F₂ f₂)
    (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF)
    (model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})))
    (p : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) → (X × PUnit.{v+1}) × Bool → ℝ)
    (q : ProbabilityMeasure (X × PUnit.{v+1}) → X × PUnit.{v+1} → ℝ)
    (hAdAll : ∀ PQ ∈ model,Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (p PQ.1) (q PQ.2)) :
    let γ := fun P => Definitions.selectedGamma dsGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) (p P) (q Q)
    let νρ := fun P => conditionalScoreDerivative (Measure.count : Measure Bool) (p P) binaryMeanScore (γ P)
    let νm := fun P Q z => -α P Q z*νρ P z
    Assumptions.ExpectationsIntegrable model γ α νm (globalShiftMap μX f₁ f₂) binaryMeanScore
      (AteRieszComponents.referenceFunctionDomain (μX.prod (Measure.count : Measure PUnit.{v+1}))) := by
  dsimp only
  let γ := fun P => Definitions.selectedGamma dsGammaSlice (p P)
  let α := fun P Q => Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) (p P) (q Q)
  let νρ := fun P => conditionalScoreDerivative (Measure.count : Measure Bool) (p P) binaryMeanScore (γ P)
  let νm := fun P Q z => -α P Q z*νρ P z
  intro PQ hPQ
  have hAd := hAdAll PQ hPQ
  obtain ⟨_hAM,_hW,hI⟩ := candidate_riesz_data μX l u CF hl F₁ F₂ f₁ f₂ hf₁ hf₂ hKnown model PQ.1 PQ.2 (p PQ.1) (q PQ.2) (γ PQ.1) hAd
  refine ⟨?_,candidate_score_integrable μX l u hl model PQ.1 PQ.2 (p PQ.1) (q PQ.2) hAd,?_⟩
  · intro h hh
    exact ⟨integrable_const _,(hI h hh.2).2.1⟩
  · intro RS hRS
    have hAdRS := hAdAll RS hRS
    obtain ⟨hAM,hAlpha⟩ := candidate_alpha_data μX l u CF hl f₁ f₂ hf₁.1 hf₂.1 hKnown model RS.1 RS.2 (p RS.1) (q RS.2) hAdRS
    have hGP := (candidate_gamma_data μX l u hl model PQ.1 PQ.2 (p PQ.1) (q PQ.2) hAd)
    have hGR := (candidate_gamma_data μX l u hl model RS.1 RS.2 (p RS.1) (q RS.2) hAdRS)
    have hMarg := (candidate_marginal_data μX l u model PQ.1 PQ.2 (p PQ.1) (q PQ.2) hAd).1
    have hAC : (trainingMarginal PQ.1 : Measure (X × PUnit.{v+1})) ≪ μX.prod (Measure.count : Measure PUnit.{v+1}) := by
      rw [← hMarg.2.2]
      exact withDensity_absolutelyContinuous _ _
    have hPullA := ae_of_ae_map measurable_fst.aemeasurable (hAlpha.filter_mono hAC.ae_le)
    have hPullP := ae_of_ae_map measurable_fst.aemeasurable (hGP.2.2.filter_mono hAC.ae_le)
    have hPullR := ae_of_ae_map measurable_fst.aemeasurable (hGR.2.2.filter_mono hAC.ae_le)
    have hMeas : Measurable (fun o : (X × PUnit.{v+1}) × Bool =>
        α RS.1 RS.2 o.1*(binaryMeanScore o (γ RS.1 o.1)-binaryMeanScore o (γ PQ.1 o.1))) :=
      (hAM.comp measurable_fst).mul ((score_composition_measurable _ hGR.1).sub (score_composition_measurable _ hGP.1))
    apply Integrable.of_bound hMeas.aestronglyMeasurable ((2*CF)/(2*l))
    filter_upwards [hPullA,hPullP,hPullR] with o ha hp hr
    change |α RS.1 RS.2 o.1*(binaryMeanScore o (γ RS.1 o.1)-binaryMeanScore o (γ PQ.1 o.1))| ≤ (2*CF)/(2*l)
    have hDiffEq : binaryMeanScore o (γ RS.1 o.1)-binaryMeanScore o (γ PQ.1 o.1)=γ PQ.1 o.1-γ RS.1 o.1 := by
      unfold binaryMeanScore
      ring
    have hDiff : |binaryMeanScore o (γ RS.1 o.1)-binaryMeanScore o (γ PQ.1 o.1)| ≤ 1 := by
      rw [hDiffEq]
      exact abs_le.mpr ⟨by linarith [hp.1,hp.2,hr.1,hr.2],by linarith [hp.1,hp.2,hr.1,hr.2]⟩
    rw [abs_mul]
    exact (mul_le_mul ha hDiff (abs_nonneg _) ((abs_nonneg _).trans ha)).trans_eq (mul_one _)

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod Measure.count) Phat phat`)](hyp:hAnchor); [membership `(P, Q) ∈ absentModel (applicationLawClass (μX.prod Measure.count) (fun x => True) phat r l u) trainingMarginal`](hyp:hPQ). Then [Every member of the original FULL lifted noShift model has the original selected raw admissible presentation,with the ACTUAL candidate training marginal as target](goal).

In notation: `Assumptions.AdmissiblePresentation μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool), l ≤ h o ∧ h o ≤ u} (absentModel (applicationLawClass (μX.prod Measure.count) (fun x => True) phat r l u) trainingMarginal) P Q (absentPresentation μX Measure.count (fun x => True) Phat phat P) (applicationDensity (μX.prod Measure.count) (fun x => True) Q)`. -/
lemma lifted_no_shift_candidate_admissible {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (Phat : ProbabilityMeasure (X × Bool)) (phat : X × Bool → ℝ)
    (hAnchor : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) Phat phat) (r l u : ℝ)
    (P : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool)) (Q : ProbabilityMeasure (X × PUnit.{v+1}))
    (hPQ : (P,Q) ∈ absentModel (applicationLawClass (μX.prod (Measure.count : Measure Bool))
      (fun _ => True) phat r l u) trainingMarginal) :
    Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u}
      (absentModel (applicationLawClass (μX.prod (Measure.count : Measure Bool)) (fun _ => True) phat r l u) trainingMarginal) P Q
      (absentPresentation μX (Measure.count : Measure Bool) (fun _ => True) Phat phat P)
      (applicationDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) (fun _ => True) Q) := by
  have hMember := hPQ
  obtain ⟨R,hR,hP,hQ⟩ := hPQ
  change P=liftAbsentLaw R at hP
  change Q=liftAbsentTarget (trainingMarginal R) at hQ
  subst P
  subst Q
  obtain ⟨ρ,hρ,_hRegular,_hDistance,hBox⟩ := hR
  have hRep := AttPresentationComponents.absent_presentation_represents μX (Measure.count : Measure Bool)
    (fun _ => True) Phat phat hAnchor R ρ hρ
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod (Measure.count : Measure PUnit.{v+1}))
    (Measure.count : Measure Bool) (liftAbsentLaw R) _ hRep
  rw [AttLawComponents.marginal_lift] at hMarg
  have hTarget := ApplicationDensityComponents.application_density_represents
    (μX.prod (Measure.count : Measure PUnit.{v+1})) (fun _ => True) (liftAbsentTarget (trainingMarginal R)) _ hMarg
  refine ⟨hMember,hRep,hTarget,?_⟩
  have hAE := AteApplicationComponents.anchored_application_density_ae (μX.prod (Measure.count : Measure Bool))
    (fun _ => True) Phat phat hAnchor R ρ hρ
  filter_upwards [Measure.ae_ae_of_ae_prod hAE,Measure.ae_ae_of_ae_prod hBox] with x heq hb
  refine ⟨?_,Integrable.of_finite,Integrable.of_finite⟩
  intro o
  change l ≤ anchoredApplicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) Phat phat
      (dropAbsentLaw (liftAbsentLaw R)) (x,o.2) ∧
    anchoredApplicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) Phat phat
      (dropAbsentLaw (liftAbsentLaw R)) (x,o.2) ≤ u
  rw [AttLawComponents.drop_lift,Measure.ae_count_iff.mp heq o.2]
  exact Measure.ae_count_iff.mp hb o.2

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod Measure.count) Phat phat`)](hyp:hAnchor); [positivity of `l`](hyp:hl); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity μX F₁ f₁`)](hyp:hf₁); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity μX F₂ f₂`)](hyp:hf₂); [the known covariate-shift density bounds (`Assumptions.DsKnownDensitiesBounded f₁ f₂ CF`)](hyp:hKnown). Then [The original FULL DS lifted model satisfies BOTH COMPLETE original global Riesz/expectations predicates and the actual score moment at EVERY candidate,with unchanged selectors and fixed weights](goal). -/
lemma concrete_ds_riesz_and_expectations {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (Phat : ProbabilityMeasure (X × Bool)) (phat : X × Bool → ℝ)
    (hAnchor : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) Phat phat)
    (r l u CF : ℝ) (hl : 0 < l)
    (F₁ F₂ : ProbabilityMeasure X) (f₁ f₂ : X → ℝ)
    (hf₁ : RepresentsDensity μX F₁ f₁) (hf₂ : RepresentsDensity μX F₂ f₂)
    (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF) :
    let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure Bool)) (fun _ => True) phat r l u) trainingMarginal
    let p : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) → (X × PUnit.{v+1}) × Bool → ℝ :=
      absentPresentation μX (Measure.count : Measure Bool) (fun _ => True) Phat phat
    let q := applicationDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma dsGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (dsAlphaSlice f₁ f₂) (p P) (q Q)
    let νρ := fun P => conditionalScoreDerivative (Measure.count : Measure Bool) (p P) binaryMeanScore (γ P)
    let νm := fun P Q z => -α P Q z*νρ P z
    Assumptions.LinearRieszObjects (Measure.count : Measure Bool) model p γ α νm νρ (globalShiftMap μX f₁ f₂) binaryMeanScore
      (AteRieszComponents.referenceFunctionDomain (μX.prod (Measure.count : Measure PUnit.{v+1}))) ∧
    Assumptions.ExpectationsIntegrable model γ α νm (globalShiftMap μX f₁ f₂) binaryMeanScore
      (AteRieszComponents.referenceFunctionDomain (μX.prod (Measure.count : Measure PUnit.{v+1}))) ∧
    ∀ PQ ∈ model,Definitions.ScoreMoment PQ.1 γ binaryMeanScore := by
  dsimp only
  let model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})) :=
    absentModel (applicationLawClass (μX.prod (Measure.count : Measure Bool)) (fun _ => True) phat r l u) trainingMarginal
  let p : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) → (X × PUnit.{v+1}) × Bool → ℝ :=
    absentPresentation μX (Measure.count : Measure Bool) (fun _ => True) Phat phat
  let q := applicationDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) (fun _ => True)
  have hAll : ∀ PQ ∈ model,Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (p PQ.1) (q PQ.2) := by
    intro PQ hPQ
    exact lifted_no_shift_candidate_admissible μX Phat phat hAnchor r l u PQ.1 PQ.2 hPQ
  refine ⟨linear_riesz_objects μX l u CF hl F₁ F₂ f₁ f₂ hf₁ hf₂ hKnown model p q hAll,
    expectations_integrable μX l u CF hl F₁ F₂ f₁ f₂ hf₁ hf₂ hKnown model p q hAll,?_⟩
  intro PQ hPQ
  exact candidate_score_moment μX l u hl model PQ.1 PQ.2 (p PQ.1) (q PQ.2) (hAll PQ hPQ)

end Papers.GeneralFunctional.DsRieszComponents
