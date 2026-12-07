module

public import Papers.GeneralFunctional.AttLawComponents
public import Papers.GeneralFunctional.GeneralUpperBiasComponents

public section
open MeasureTheory Filter
namespace Papers.GeneralFunctional.AttTargetDensityComponents

/-- Assume [positivity of `↑P event`](hyp:hpos). Then [Normalizing any actual positive probability event gives a probability measure on the original observation space](goal).

In notation: `IsProbabilityMeasure ((↑P event)⁻¹ • (↑P).restrict event)`. -/
lemma normalized_restrict_probability {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (event : Set Ω) (hpos : 0 < (P : Measure Ω) event) :
    IsProbabilityMeasure (((P : Measure Ω) event)⁻¹ • (P : Measure Ω).restrict event) := by
  constructor
  rw [Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
  exact ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top _ _)

/-- Assume [`p` represents the density of `P` relative to `μ`](hyp:hp); [`event` is measurable](hyp:hevent); [`(P : Measure Ω) event` is positive](hyp:hpos). Then [Identifies the exact reference density of the actual normalized event restriction without changing raw density versions](goal). -/
lemma normalized_density_measure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : ProbabilityMeasure Ω) (p : Ω → ℝ)
    (hp : RepresentsDensity μ P p) (event : Set Ω) (hevent : MeasurableSet event)
    (hpos : 0 < (P : Measure Ω) event) :
    μ.withDensity (fun o => ENNReal.ofReal (((P : Measure Ω) event).toReal⁻¹ * event.indicator p o)) =
      ((P : Measure Ω) event)⁻¹ • (P : Measure Ω).restrict event := by
  let δ := (P : Measure Ω) event
  have hδ : 0 < δ.toReal := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hscale : ENNReal.ofReal δ.toReal⁻¹ = δ⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hδ,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hfun : (fun o => ENNReal.ofReal (δ.toReal⁻¹ * event.indicator p o)) =
      δ⁻¹ • event.indicator (fun o => ENNReal.ofReal (p o)) := by
    funext o
    by_cases ho : o ∈ event
    · simp only [Set.indicator_of_mem ho,Pi.smul_apply,smul_eq_mul]
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),hscale]
    · simp [ho]
  change μ.withDensity (fun o => ENNReal.ofReal (δ.toReal⁻¹ * event.indicator p o)) = _
  rw [hfun,withDensity_smul _ (hp.1.ennreal_ofReal.indicator hevent),
    withDensity_indicator hevent,← restrict_withDensity hevent,hp.2.2]

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod Measure.count) P p`)](hyp:hp); [positivity of `↑P {o | o.2.1 = true}`](hyp:hpos). Then [The original ATT target law is represented by the treated-arm density sum divided by its actual candidate treated probability](goal).

In notation: `RepresentsDensity μX (attTargetLaw P) fun x => (p (x, true, false) + p (x, true, true)) / (↑P {o | o.2.1 = true}).toReal`. -/
lemma target_represents {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (p : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P p)
    (hpos : 0 < (P : Measure (X × (Bool × Bool))) {o | o.2.1 = true}) :
    RepresentsDensity μX (attTargetLaw P)
      (fun x => (p (x,(true,false))+p (x,(true,true))) /
        ((P : Measure (X × (Bool × Bool))) {o | o.2.1 = true}).toReal) := by
  let event : Set (X × (Bool × Bool)) := {o | o.2.1 = true}
  have hevent : MeasurableSet event := (measurable_fst.comp measurable_snd) (measurableSet_singleton true)
  let δ := (P : Measure (X × (Bool × Bool))) event
  let η := δ⁻¹ • (P : Measure (X × (Bool × Bool))).restrict event
  have hη : IsProbabilityMeasure η := normalized_restrict_probability P event hpos
  let R : ProbabilityMeasure (X × (Bool × Bool)) := ⟨η,hη⟩
  let h : X × (Bool × Bool) → ℝ := fun o => δ.toReal⁻¹ * event.indicator p o
  have hR : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) R h := by
    refine ⟨measurable_const.mul (hp.1.indicator hevent),?_,?_⟩
    · filter_upwards [hp.2.1] with o ho
      exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (by
        by_cases he : o ∈ event
        · simpa only [Set.indicator_of_mem he] using ho
        · simp only [Set.indicator_of_notMem he,le_refl])
    · exact normalized_density_measure _ P p hp event hevent hpos
  have hT : trainingMarginal R = attTargetLaw P := by
    apply ProbabilityMeasure.toMeasure_injective
    ext s hs
    change η.map Prod.fst s = _
    rw [Measure.map_apply measurable_fst hs,AttLawComponents.target_apply P hpos s hs]
    change (δ⁻¹ • (P : Measure (X × (Bool × Bool))).restrict event) (Prod.fst ⁻¹' s) = _
    rw [Measure.smul_apply,Measure.restrict_apply (measurable_fst hs)]
    rfl
  have hMarg := GeneralUpperBiasComponents.marginal_represents μX (Measure.count : Measure (Bool × Bool)) R h hR
  rw [hT] at hMarg
  have hFormula : marginalDensity (Measure.count : Measure (Bool × Bool)) h =
      (fun x => (p (x,(true,false))+p (x,(true,true))) / δ.toReal) := by
    funext x
    simp [marginalDensity,h,event,integral_count,Fintype.sum_prod_type,Fintype.univ_bool,div_eq_mul_inv]
    ring
  rw [hFormula] at hMarg
  exact hMarg

/-- Assume [the density representation `RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P p`](hyp:hp), and [positivity `0 < (P : Measure (X × (Bool × Bool))) {o | o.2.1 = true}`](hyp:hpos). Then [The original target-density selector agrees reference almost everywhere with that exact conditional density](goal).

The conclusion in notation is `applicationDensity μX (fun x => True) (attTargetLaw P) =ᵐ[μX] fun x => (p (x, true, false) + p (x, true, true)) / (↑P {o | o.2.1 = true}).toReal`. -/
lemma selected_target_density_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (p : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P p)
    (hpos : 0 < (P : Measure (X × (Bool × Bool))) {o | o.2.1 = true}) :
    applicationDensity μX (fun _ => True) (attTargetLaw P) =ᵐ[μX]
      (fun x => (p (x,(true,false))+p (x,(true,true))) /
        ((P : Measure (X × (Bool × Bool))) {o | o.2.1 = true}).toReal) :=
  ApplicationDensityComponents.application_density_ae μX (fun _ => True) _ _
    (target_represents μX P p hp hpos)

/-- Assume [`p` represents the density of `P` relative to `(μX.prod (Measure.count : Measure (Bool × Bool)))`](hyp:hp); [`(P : Measure (X × (Bool × Bool))) {o | o.2.1 = true}` is positive](hyp:hpos). Then [The original target-density selector represents the actual ATT target law at positive treated mass](goal). -/
lemma selected_target_represents {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (p : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P p)
    (hpos : 0 < (P : Measure (X × (Bool × Bool))) {o | o.2.1 = true}) :
    RepresentsDensity μX (attTargetLaw P) (applicationDensity μX (fun _ => True) (attTargetLaw P)) :=
  ApplicationDensityComponents.application_density_represents μX (fun _ => True) _ _
    (target_represents μX P p hp hpos)

/-- With [strict positivity of `l`](hyp:hl); [`p` representing the density of `P` relative to `(μX.prod Measure.count)`](hyp:hp); [membership of `P` in `applicationLawClass (μX.prod Measure.count) (fun x => True) phat r l u`](hyp:hP), [Every original positive bounded local candidate has the exact treated-conditioned target density](goal). -/
lemma candidate_target_represents {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (phat p : X × (Bool × Bool) → ℝ) (r l u : ℝ) (hl : 0 < l)
    (P : ProbabilityMeasure (X × (Bool × Bool)))
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P p)
    (hP : P ∈ applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) phat r l u) :
    RepresentsDensity μX (attTargetLaw P)
      (fun x => (p (x,(true,false))+p (x,(true,true))) /
        ((P : Measure (X × (Bool × Bool))) {o | o.2.1 = true}).toReal) :=
  target_represents μX P p hp (AttLawComponents.candidate_treated_positive μX phat r l u hl P hP)

/-- With [`p` representing the density of `P` relative to `(μX.prod Measure.count)`](hyp:hp); [strict positivity of `↑P {o | o.2.1 = true}`](hyp:hpos), [The actual treated probability equals the integral of the original treated-arm joint density sum](goal). -/
lemma treated_mass_eq_integral {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (p : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P p)
    (hpos : 0 < (P : Measure (X × (Bool × Bool))) {o | o.2.1 = true}) :
    ((P : Measure (X × (Bool × Bool))) {o | o.2.1 = true}).toReal =
      ∫ x, p (x,(true,false))+p (x,(true,true)) ∂μX := by
  have hm := GeneralUpperBiasComponents.represented_density_mass μX (attTargetLaw P) _
    (target_represents μX P p hp hpos)
  rw [integral_div] at hm
  exact ((div_eq_one_iff_eq (ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)).ne').mp hm).symm

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod Measure.count) P p`)](hyp:hp); [positivity of `↑P {o | o.2.1 = true}`](hyp:hpos). Then [The treated-arm density sum is integrable under the original covariate reference](goal).

In notation: `Integrable (fun x => p (x, true, false) + p (x, true, true)) μX`. -/
lemma treated_numerator_integrable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (p : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P p)
    (hpos : 0 < (P : Measure (X × (Bool × Bool))) {o | o.2.1 = true}) :
    Integrable (fun x => p (x,(true,false))+p (x,(true,true))) μX := by
  have hi := DensityPresentationComponents.represented_density_integrable μX (attTargetLaw P) _
    (target_represents μX P p hp hpos)
  let δ := ((P : Measure (X × (Bool × Bool))) {o | o.2.1 = true}).toReal
  have hδ : δ ≠ 0 := (ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)).ne'
  have hfun : (fun x => (p (x,(true,false))+p (x,(true,true))) / δ * δ) =
      (fun x => p (x,(true,false))+p (x,(true,true))) := by
    funext x
    exact div_mul_cancel₀ _ hδ
  exact hfun ▸ hi.mul_const δ

/-- Assume [for almost every `o ∂μX.prod (Measure.count : Measure (Bool × Bool))`, `l` is at most `p o` and `p o` is at most `u`](hyp:hb). Then [Original joint cell bounds give twice those lower and upper bounds on the treated-arm sum almost everywhere](goal). -/
lemma treated_numerator_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (p : X × (Bool × Bool) → ℝ) (l u : ℝ)
    (hb : ∀ᵐ o ∂μX.prod (Measure.count : Measure (Bool × Bool)), l ≤ p o ∧ p o ≤ u) :
    ∀ᵐ x ∂μX, 2*l ≤ p (x,(true,false))+p (x,(true,true)) ∧
      p (x,(true,false))+p (x,(true,true)) ≤ 2*u := by
  filter_upwards [Measure.ae_ae_of_ae_prod hb] with x hx
  have hf := Measure.ae_count_iff.mp hx (true,false)
  have ht := Measure.ae_count_iff.mp hx (true,true)
  constructor <;> linarith [hf.1,hf.2,ht.1,ht.2]

/-- Assume [the density representation `RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P p`](hyp:hp), and [positivity `0 < l`](hyp:hl), and [the almost-everywhere bounds `∀ᵐ o ∂μX.prod (Measure.count : Measure (Bool × Bool)), l ≤ p o ∧ p o ≤ u`](hyp:hb). Then [Derives positive finite actual treated mass bounds and its probability upper bound from the original joint density bounds](goal).

The conclusion in notation is `have δ := (↑P {o | o.2.1 = true}).toReal; 2 * l ≤ δ ∧ δ ≤ 2 * u ∧ 0 < δ ∧ δ ≤ 1`. -/
lemma treated_mass_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (p : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P p)
    (l u : ℝ) (hl : 0 < l)
    (hb : ∀ᵐ o ∂μX.prod (Measure.count : Measure (Bool × Bool)), l ≤ p o ∧ p o ≤ u) :
    let δ := ((P : Measure (X × (Bool × Bool))) {o | o.2.1 = true}).toReal
    2*l ≤ δ ∧ δ ≤ 2*u ∧ 0 < δ ∧ δ ≤ 1 := by
  have hpos := AttLawComponents.represented_treated_positive μX P p hp
    (hb.mono fun _ ho => lt_of_lt_of_le hl ho.1)
  have hi := treated_numerator_integrable μX P p hp hpos
  have hm := treated_mass_eq_integral μX P p hp hpos
  have hn := treated_numerator_bounds μX p l u hb
  dsimp only
  refine ⟨?_,?_,ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _),?_⟩
  · rw [hm]
    have h := integral_mono_ae (integrable_const (2*l)) hi (hn.mono fun _ ho => ho.1)
    simpa only [integral_const,probReal_univ,one_smul] using h
  · rw [hm]
    have h := integral_mono_ae hi (integrable_const (2*u)) (hn.mono fun _ ho => ho.2)
    simpa only [integral_const,probReal_univ,one_smul] using h
  · have h := ENNReal.toReal_mono ENNReal.one_ne_top
      (prob_le_one (μ := (P : Measure (X × (Bool × Bool)))) (s := {o | o.2.1 = true}))
    simpa only [ENNReal.toReal_one] using h

/-- With [`p` representing the density of `P` relative to `(μX.prod Measure.count)`](hyp:hp); [strict positivity of `l`](hyp:hl); [for almost every `o` under `μX.prod Measure.count`, the bound `l ≤ p o` and the bound `p o ≤ u`](hyp:hb), [Original joint bounds l and u with positive l bound the actual selected target density between twice l and u divided by l almost everywhere](goal). -/
lemma selected_target_density_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (p : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P p)
    (l u : ℝ) (hl : 0 < l)
    (hb : ∀ᵐ o ∂μX.prod (Measure.count : Measure (Bool × Bool)), l ≤ p o ∧ p o ≤ u) :
    ∀ᵐ x ∂μX, 2*l ≤ applicationDensity μX (fun _ => True) (attTargetLaw P) x ∧
      applicationDensity μX (fun _ => True) (attTargetLaw P) x ≤ u/l := by
  have hpos := AttLawComponents.represented_treated_positive μX P p hp
    (hb.mono fun _ ho => lt_of_lt_of_le hl ho.1)
  have hm := treated_mass_bounds μX P p hp l u hl hb
  have hn := treated_numerator_bounds μX p l u hb
  have hq := selected_target_density_ae μX P p hp hpos
  let δ := ((P : Measure (X × (Bool × Bool))) {o | o.2.1 = true}).toReal
  have hδ : 0 < δ := hm.2.2.1
  have hU : 0 ≤ 2*u := le_trans hm.2.2.1.le hm.2.1
  filter_upwards [hn,hq] with x hx heq
  rw [heq]
  constructor
  · apply (le_div_iff₀ hδ).mpr
    calc
      2*l*δ ≤ 2*l*1 := mul_le_mul_of_nonneg_left hm.2.2.2 (by positivity)
      _ = 2*l := mul_one _
      _ ≤ _ := hx.1
  · calc
      _ ≤ (2*u)/δ := div_le_div_of_nonneg_right hx.2 hδ.le
      _ ≤ (2*u)/(2*l) := div_le_div_of_nonneg_left hU (by positivity) hm.1
      _ = u/l := by field_simp [hl.ne']

end Papers.GeneralFunctional.AttTargetDensityComponents
