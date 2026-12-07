module
public import Papers.GeneralFunctional.Helpers.ATECausal
public import Papers.GeneralFunctional.CellGramComponents
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.AteUpperComponents
/-- For [the Boolean parameter `d`](hyp:d); [the real parameter `y, m, g₁, g₀`](hyp:y,m,g₁,g₀), [An armwise expression for the observed ATE score, later identified with the original estimator summand](goal). -/
noncomputable def scoreValue (d : Bool) (y m g₁ g₀ : ℝ) : ℝ :=
  g₁ - g₀ + (if d then (1 : ℝ) else 0) / m * (y - g₁) -
    (if d then (0 : ℝ) else 1) / (1 - m) * (y - g₀)
/-- Assume [`m` differs from `0`](hyp:hm); [`1 - m` differs from `0`](hyp:hm1). Then [The armwise score equals the original denominator-product expression under fitted overlap](goal). -/
lemma score_algebra (d : Bool) (y m g₁ g₀ : ℝ) (hm : m ≠ 0) (hm1 : 1 - m ≠ 0) :
    scoreValue d y m g₁ g₀ =
      g₁ - g₀ + ((if d then (1 : ℝ) else 0) - m) / (m * (1 - m)) *
        (y - (if d then g₁ else g₀)) := by
  cases d <;> simp only [scoreValue, Bool.false_eq_true, ↓reduceIte] <;> field_simp <;> ring
/-- Assume [nonnegativity of `G`](hyp:hG). Then [Clipping to the original response interval gives the stated absolute fitted-response bound](goal).

In notation: `|min G (max (-G) x)| ≤ G`. -/
lemma clipped_bound (G x : ℝ) (hG : 0 ≤ G) : |min G (max (-G) x)| ≤ G := by
  apply abs_le.mpr
  exact ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
/-- Assume [the observed response bounded in absolute value by the specified constant almost everywhere (`Assumptions.AteUpperResponseBounded μ Y G`)](hyp:hb). Then [The actual almost-everywhere response bound under a probability measure forces a nonnegative bound](goal).

The conclusion in notation is `0 ≤ G`. -/
lemma response_bound_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (G : ℝ) (hb : Assumptions.AteUpperResponseBounded μ Y G) : 0 ≤ G := by
  change ∀ᵐ o ∂μ, |Y o| ≤ G at hb
  obtain ⟨o, ho⟩ := hb.exists
  exact (abs_nonneg _).trans ho
/-- Assume [positivity of `c`](hyp:hc); [the numerical bounds `c ≤ m ∧ m ≤ 1 - c`](hyp:hm); [the numerical bounds `|y| ≤ G`](hyp:hy); [the numerical bounds `|g₁| ≤ G`](hyp:hg₁); [the numerical bounds `|g₀| ≤ G`](hyp:hg₀). Then [Fitted overlap and the original response bounds uniformly bound the actual ATE score](goal).

In notation: `|AteUpperComponents.scoreValue d y m g₁ g₀| ≤ 2 * G + 2 * G / c`. -/
lemma score_bound (d : Bool) (y m g₁ g₀ G c : ℝ) (hc : 0 < c)
    (hm : c ≤ m ∧ m ≤ 1 - c) (hy : |y| ≤ G) (hg₁ : |g₁| ≤ G) (hg₀ : |g₀| ≤ G) :
    |scoreValue d y m g₁ g₀| ≤ 2 * G + 2 * G / c := by
  have hG : 0 ≤ G := (abs_nonneg y).trans hy
  have hcontrast : |g₁ - g₀| ≤ 2 * G := (abs_sub g₁ g₀).trans (by linarith)
  have htrue : |(y - g₁) / m| ≤ 2 * G / c := by
    rw [abs_div, abs_of_pos (hc.trans_le hm.1)]
    exact (div_le_div_of_nonneg_right ((abs_sub y g₁).trans (by linarith))
      (hc.le.trans hm.1)).trans (div_le_div_of_nonneg_left (by positivity) hc hm.1)
  have hfalse : |(y - g₀) / (1 - m)| ≤ 2 * G / c := by
    have hmc : c ≤ 1 - m := by linarith [hm.2]
    rw [abs_div, abs_of_pos (hc.trans_le hmc)]
    exact (div_le_div_of_nonneg_right ((abs_sub y g₀).trans (by linarith))
      (hc.le.trans hmc)).trans (div_le_div_of_nonneg_left (by positivity) hc hmc)
  cases d
  · simp only [scoreValue, Bool.false_eq_true, ↓reduceIte, zero_div, zero_mul, add_zero, one_div]
    have heq : (1 - m)⁻¹ * (y - g₀) = (y - g₀) / (1 - m) := by ring
    rw [heq]
    exact (abs_sub _ _).trans (add_le_add hcontrast hfalse)
  · simp only [scoreValue, ↓reduceIte, zero_div, zero_mul, sub_zero, one_div]
    have heq : m⁻¹ * (y - g₁) = (y - g₁) / m := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add hcontrast htrue)
/-- Assume [measurability of `D`](hyp:hD), and [measurability of `Y`](hyp:hY), and [measurability of `m`](hyp:hm), and [the measurability requirements `∀ d, Measurable (g d)`](hyp:hg). Then [Measurable observed variables and fitted functions give a measurable ATE score](goal).

The conclusion in notation is `Measurable fun o => AteUpperComponents.scoreValue (D o) (Y o) (m o) (g true o) (g false o)`. -/
lemma score_measurable {Ω : Type*} [MeasurableSpace Ω]
    (D : Ω → Bool) (Y m : Ω → ℝ) (g : Bool → Ω → ℝ)
    (hD : Measurable D) (hY : Measurable Y) (hm : Measurable m) (hg : ∀ d, Measurable (g d)) :
    Measurable (fun o => scoreValue (D o) (Y o) (m o) (g true o) (g false o)) := by
  have hi : Measurable (fun o => if D o then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_eq_fun hD measurable_const) measurable_const measurable_const
  have hj : Measurable (fun o => if D o then (0 : ℝ) else 1) :=
    Measurable.ite (measurableSet_eq_fun hD measurable_const) measurable_const measurable_const
  exact (((hg true).sub (hg false)).add ((hi.div hm).mul (hY.sub (hg true)))).sub
    ((hj.div (measurable_const.sub hm)).mul (hY.sub (hg false)))
/-- Assume [strong measurability expressed by `StronglyMeasurable[m] q`](hyp:hq), and [strong measurability expressed by `StronglyMeasurable[m] h`](hyp:hh), and [integrability expressed by `Integrable (fun o => if D o = d then (1 : ℝ) else 0) μ`](hyp:hI), and [integrability expressed by `Integrable (fun o => Y o * (if D o = d then (1 : ℝ) else 0)) μ`](hyp:hYI), and [integrability expressed by `Integrable (fun o => h o * (if D o = d then (1 : ℝ) else 0)) μ`](hyp:hhI), and [integrability expressed by `Integrable (fun o => (if D o = d then (1 : ℝ) else 0) / q o * (Y o - h o)) μ`](hyp:hterm). Then [An actual arm-score conditional mean follows from genuine integrability and covariate measurability](goal).

The conclusion in notation is `μ[fun o => (if D o = d then 1 else 0) / q o * (Y o - h o) | m] =ᵐ[μ] fun o => (μ[fun o => Y o * if D o = d then 1 else 0 | m] o - h o * μ[fun o => if D o = d then 1 else 0 | m] o) / q o`. -/
lemma conditional_arm_score {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (m : MeasurableSpace Ω) (D : Ω → Bool) (Y q h : Ω → ℝ) (d : Bool)
    (hq : StronglyMeasurable[m] q) (hh : StronglyMeasurable[m] h)
    (hI : Integrable (fun o => if D o = d then (1 : ℝ) else 0) μ)
    (hYI : Integrable (fun o => Y o * (if D o = d then (1 : ℝ) else 0)) μ)
    (hhI : Integrable (fun o => h o * (if D o = d then (1 : ℝ) else 0)) μ)
    (hterm : Integrable (fun o => (if D o = d then (1 : ℝ) else 0) / q o * (Y o - h o)) μ) :
    μ[(fun o => (if D o = d then (1 : ℝ) else 0) / q o * (Y o - h o)) | m] =ᵐ[μ]
      fun o => (μ[(fun o => Y o * (if D o = d then (1 : ℝ) else 0)) | m] o -
        h o * μ[(fun o => if D o = d then (1 : ℝ) else 0) | m] o) / q o := by
  let I : Ω → ℝ := fun o => if D o = d then 1 else 0
  have hprod : (fun o => I o * h o) = (fun o => h o * I o) := by funext o; ring
  have hcH : μ[(fun o => h o * I o) | m] =ᵐ[μ] fun o => h o * μ[I | m] o := by
    rw [← hprod]
    filter_upwards [ate_condExp_mul_measurable_right (mA := mΩ) μ m I h hh hI (by rw [hprod]; exact hhI)] with o ho
    exact ho.trans (mul_comm _ _)
  have hsubFn : ((fun o => Y o * I o) - (fun o => h o * I o)) =
      (fun o => Y o * I o - h o * I o) := by funext o; simp only [Pi.sub_apply]
  have hsub := condExp_sub hYI hhI m
  change μ[((fun o => Y o * I o) - (fun o => h o * I o)) | m] =ᵐ[μ]
    μ[(fun o => Y o * I o) | m] - μ[(fun o => h o * I o) | m] at hsub
  rw [hsubFn] at hsub
  have hn : μ[(fun o => Y o * I o - h o * I o) | m] =ᵐ[μ]
      fun o => μ[(fun o => Y o * I o) | m] o - h o * μ[I | m] o := by
    filter_upwards [hsub, hcH] with o hs hh
    simpa only [Pi.sub_apply, hh] using hs
  have heq : (fun o => I o / q o * (Y o - h o)) =
      (fun o => (Y o * I o - h o * I o) * (q o)⁻¹) := by funext o; ring
  have hnumI : Integrable (fun o => Y o * I o - h o * I o) μ := hYI.sub hhI
  have hqInv : StronglyMeasurable[m] (fun o => (q o)⁻¹) := hq.measurable.inv.stronglyMeasurable
  have hweightI : Integrable (fun o => (Y o * I o - h o * I o) * (q o)⁻¹) μ := by
    rw [← heq]; exact hterm
  change μ[(fun o => I o / q o * (Y o - h o)) | m] =ᵐ[μ] _
  rw [heq]
  filter_upwards [ate_condExp_mul_measurable_right (mA := mΩ) μ m _ _ hqInv hnumI hweightI, hn] with o hp hn
  rw [hp, hn]
  ring

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Assume [the nonnegative radiuss `εf εg`](hyp:εf,εg); [`f` is almost everywhere strongly measurable under `μ`](hyp:hfm); [`g` is almost everywhere strongly measurable under `μ`](hyp:hgm); [`eLpNorm f 2 μ` is at most `(εf : ℝ≥0∞)`](hyp:hfB); [`eLpNorm g 2 μ` is at most `(εg : ℝ≥0∞)`](hyp:hgB). Then [Finite extended L2 error bounds control the integral of the absolute product, including zero radii](goal). -/
lemma integral_abs_mul_le_errors (μ : Measure Ω) (f g : Ω → ℝ) (εf εg : ℝ≥0)
    (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ)
    (hfB : eLpNorm f 2 μ ≤ (εf : ℝ≥0∞)) (hgB : eLpNorm g 2 μ ≤ (εg : ℝ≥0∞)) :
    (∫ o, |f o * g o| ∂μ) ≤ (εf : ℝ) * (εg : ℝ) := by
  have hf : MemLp f 2 μ := ⟨hfm, lt_of_le_of_lt hfB ENNReal.coe_lt_top⟩
  have hg : MemLp g 2 μ := ⟨hgm, lt_of_le_of_lt hgB ENNReal.coe_lt_top⟩
  have hh := real_inner_le_norm (hf.norm.toLp (fun o => ‖f o‖)) (hg.norm.toLp (fun o => ‖g o‖))
  rw [CellGramComponents.inner_toLp_eq_integral_mul _ _ hf.norm hg.norm,
    Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm, eLpNorm_norm] at hh
  simp only [Real.norm_eq_abs, ← abs_mul] at hh
  have hfr : (eLpNorm f 2 μ).toReal ≤ (εf : ℝ) := by
    simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top hfB
  have hgr : (eLpNorm g 2 μ).toReal ≤ (εg : ℝ) := by
    simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top hgB
  exact hh.trans (mul_le_mul hfr hgr ENNReal.toReal_nonneg εf.2)
/-- Assume [the nonnegative error-radius parameters `εf, εg`](hyp:εf,εg); [almost-everywhere strong measurability (`AEStronglyMeasurable f μ`)](hyp:hfm); [almost-everywhere strong measurability (`AEStronglyMeasurable g μ`)](hyp:hgm); [measurability (`Measurable q`)](hyp:hqm); [the numerical bounds `eLpNorm f 2 μ ≤ ↑εf`](hyp:hfB); [the numerical bounds `eLpNorm g 2 μ ≤ ↑εg`](hyp:hgB); [positivity of `c`](hyp:hc); [the almost-everywhere bounds `∀ᵐ (o : Ω) ∂μ, c ≤ q o`](hyp:hq). Then [A positive denominator bound preserves integrability and controls the actual weighted error product](goal).

In notation: `Integrable (fun o => f o * g o / q o) μ ∧ |∫ (o : Ω), f o * g o / q o ∂μ| ≤ ↑εf * ↑εg / c`. -/
lemma weighted_product_control (μ : Measure Ω) (f g q : Ω → ℝ) (εf εg : ℝ≥0)
    (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ) (hqm : Measurable q)
    (hfB : eLpNorm f 2 μ ≤ (εf : ℝ≥0∞)) (hgB : eLpNorm g 2 μ ≤ (εg : ℝ≥0∞))
    (c : ℝ) (hc : 0 < c) (hq : ∀ᵐ o ∂μ, c ≤ q o) :
    Integrable (fun o => f o * g o / q o) μ ∧
      |∫ o, f o * g o / q o ∂μ| ≤ (εf : ℝ) * (εg : ℝ) / c := by
  have hf : MemLp f 2 μ := ⟨hfm, lt_of_le_of_lt hfB ENNReal.coe_lt_top⟩
  have hg : MemLp g 2 μ := ⟨hgm, lt_of_le_of_lt hgB ENNReal.coe_lt_top⟩
  have hproductI : Integrable (fun o => f o * g o) μ := by
    have heq : f * g = (fun o => f o * g o) := by funext o; simp only [Pi.mul_apply]
    rw [← heq]
    exact hf.integrable_mul hg
  have hdomI : Integrable (fun o => |f o * g o| / c) μ := hproductI.abs.div_const c
  have hpoint : ∀ᵐ o ∂μ, |f o * g o / q o| ≤ |f o * g o| / c := by
    filter_upwards [hq] with o ho
    rw [abs_div, abs_of_pos (hc.trans_le ho)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hc ho
  have hweightedI : Integrable (fun o => f o * g o / q o) μ :=
    hdomI.mono' ((hfm.aemeasurable.mul hgm.aemeasurable).div hqm.aemeasurable).aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using hpoint)
  refine ⟨hweightedI, ?_⟩
  calc
    |∫ o, f o * g o / q o ∂μ| ≤ ∫ o, |f o * g o / q o| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ o, |f o * g o| / c ∂μ := integral_mono_ae hweightedI.abs hdomI hpoint
    _ = (∫ o, |f o * g o| ∂μ) / c := integral_div c _
    _ ≤ (εf : ℝ) * (εg : ℝ) / c := div_le_div_of_nonneg_right
      (integral_abs_mul_le_errors μ f g εf εg hfm hgm hfB hgB) hc.le

variable {X : Type*} [MeasurableSpace X]

/-- Assume [`Xobs` is measurable](hyp:hX). Then [The actual original-space conditional propensity is measurable under the ambient sigma-algebra](goal). -/
lemma source_propensity_measurable (μ : Measure Ω) (Xobs : Ω → X) (D : Ω → Bool)
    (hX : Measurable Xobs) : Measurable (sourcePropensity μ Xobs D) :=
  (stronglyMeasurable_condExp.mono hX.comap_le).measurable

/-- With [measurability of `Xobs`](hyp:hX), [Each actual original-space arm-mean version is measurable under the ambient sigma-algebra](goal). -/
lemma source_arm_measurable (μ : Measure Ω) (Xobs : Ω → X) (D : Ω → Bool) (Y : Ω → ℝ)
    (hX : Measurable Xobs) (d : Bool) : Measurable (sourceArmMean μ Xobs D Y d) := by
  unfold sourceArmMean
  exact (stronglyMeasurable_condExp.mono hX.comap_le).measurable.div
    (stronglyMeasurable_condExp.mono hX.comap_le).measurable

/-- With [measurability of `Xobs`](hyp:hX); [measurability of `D`](hyp:hD); [measurability of `Y`](hyp:hY); [strict positivity of `c`](hyp:hc); [the response absolute value bounded by G almost everywhere under the observation measure for `μ Y G`](hyp:hb); [joint ignorability of both potential outcomes, almost-everywhere observed-outcome consistency, and one positive overlap margin for the actual source propensity for `μ Xobs D Y Y₁ Y₀`](hyp:hcausal); [strong measurability of `M`](hyp:hM); [for every `(d : Bool)`, strong measurability of `(H d)`](hyp:hH); [for every `(o : Ω)`, the bound `c ≤ M o` and the bound `M o ≤ 1 - c`](hyp:hMr); [for every `(d : Bool) (o : Ω)`, the bound `|H d o| ≤ G`](hyp:hHr), [The actual ATE score conditional mean equals the observed arm-regression contrast plus the two displayed nuisance-error products almost everywhere under `μ`.](goal). -/
lemma conditional_score_bias (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xobs : Ω → X) (D : Ω → Bool) (Y Y₁ Y₀ : Ω → ℝ)
    (hX : Measurable Xobs) (hD : Measurable D) (hY : Measurable Y)
    (G c : ℝ) (hc : 0 < c) (hb : Assumptions.AteUpperResponseBounded μ Y G)
    (hcausal : Assumptions.AteStandingCausalIdentification μ Xobs D Y Y₁ Y₀)
    (M : Ω → ℝ) (H : Bool → Ω → ℝ)
    (hM : StronglyMeasurable[MeasurableSpace.comap Xobs inferInstance] M)
    (hH : ∀ d, StronglyMeasurable[MeasurableSpace.comap Xobs inferInstance] (H d))
    (hMr : ∀ o, c ≤ M o ∧ M o ≤ 1 - c) (hHr : ∀ d o, |H d o| ≤ G) :
    μ[(fun o => scoreValue (D o) (Y o) (M o) (H true o) (H false o)) |
      MeasurableSpace.comap Xobs inferInstance] =ᵐ[μ]
      fun o => sourceArmMean μ Xobs D Y true o - sourceArmMean μ Xobs D Y false o +
        (M o - sourcePropensity μ Xobs D o) * (H true o - sourceArmMean μ Xobs D Y true o) / M o +
        (M o - sourcePropensity μ Xobs D o) * (H false o - sourceArmMean μ Xobs D Y false o) / (1 - M o) := by
  let ambient : MeasurableSpace Ω := inferInstance
  let m : MeasurableSpace Ω := MeasurableSpace.comap Xobs inferInstance
  let : MeasurableSpace Ω := ambient
  have hm : m ≤ ambient := hX.comap_le
  have : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim hm
  have hG : 0 ≤ G := response_bound_nonneg μ Y G hb
  have hBm : ∀ᵐ o ∂μ, |Y o| ≤ G := hb
  have hYi : Integrable Y μ := (integrable_const G).mono' hY.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hBm)
  let I := fun (d : Bool) (o : Ω) => if D o = d then (1 : ℝ) else 0
  let Q := fun (d : Bool) (o : Ω) => if d then M o else 1 - M o
  let P := fun (d : Bool) (o : Ω) => if d then sourcePropensity μ Xobs D o else 1 - sourcePropensity μ Xobs D o
  let g := fun d => sourceArmMean μ Xobs D Y d
  let T := fun (d : Bool) (o : Ω) => I d o / Q d o * (Y o - H d o)
  have hQ (d : Bool) : StronglyMeasurable[m] (Q d) := by
    cases d
    · exact stronglyMeasurable_const.sub hM
    · exact hM
  have hQM (d : Bool) : Measurable (Q d) := ((hQ d).mono hm).measurable
  have hHM (d : Bool) : Measurable (H d) := ((hH d).mono hm).measurable
  have hQr (d : Bool) (o : Ω) : c ≤ Q d o := by
    cases d
    · change c ≤ 1 - M o; linarith [(hMr o).2]
    · exact (hMr o).1
  have hQp (d : Bool) (o : Ω) : 0 < Q d o := hc.trans_le (hQr d o)
  have hHi (d : Bool) : Integrable (H d) μ := (integrable_const G).mono'
    (hHM d).aestronglyMeasurable (Filter.Eventually.of_forall fun o => by
      simpa only [Real.norm_eq_abs] using hHr d o)
  have hIM (d : Bool) : Measurable (I d) :=
    Measurable.ite (measurableSet_eq_fun hD (measurable_const (a := d))) measurable_const measurable_const
  have hIi (d : Bool) : Integrable (I d) μ := by
    simpa only [I, Set.indicator_apply, Set.mem_singleton_iff] using
      ate_indicator_comp_integrable μ D hD ({d} : Set Bool) (measurableSet_singleton d)
  have hYIi (d : Bool) : Integrable (fun o => Y o * I d o) μ := by
    apply (hYi.indicator (measurableSet_eq_fun hD (measurable_const (a := d)))).congr
    exact Filter.Eventually.of_forall fun o => by by_cases hd : D o = d <;> simp [I, hd]
  have hHIi (d : Bool) : Integrable (fun o => H d o * I d o) μ := by
    apply ((hHi d).indicator (measurableSet_eq_fun hD (measurable_const (a := d)))).congr
    exact Filter.Eventually.of_forall fun o => by by_cases hd : D o = d <;> simp [I, hd]
  have hTM (d : Bool) : Measurable (T d) := ((hIM d).div (hQM d)).mul (hY.sub (hHM d))
  have hTB (d : Bool) : ∀ᵐ o ∂μ, |T d o| ≤ 2 * G / c := by
    filter_upwards [hBm] with o ho
    by_cases hd : D o = d
    · have heq : T d o = (Y o - H d o) / Q d o := by simp [T, I, hd]; ring
      rw [heq, abs_div, abs_of_pos (hQp d o)]
      exact (div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith [hHr d o])) (hQp d o).le).trans
        (div_le_div_of_nonneg_left (by positivity) hc (hQr d o))
    · simp [T, I, hd]; positivity
  have hTi (d : Bool) : Integrable (T d) μ := (integrable_const (2 * G / c)).mono'
    (hTM d).aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hTB d)
  have hJ (d : Bool) : μ[I d | m] =ᵐ[μ] P d := ate_arm_indicator_condExp μ Xobs D hX hD d
  obtain ⟨c₀, hc₀, hp₀⟩ := hcausal.2.2
  have hJp (d : Bool) : ∀ᵐ o ∂μ, 0 < μ[I d | m] o := by
    filter_upwards [hJ d, hp₀] with o hj hp
    rw [hj]
    cases d <;> simp only [P, Bool.false_eq_true, ↓reduceIte] <;> linarith [hp.1, hp.2]
  have hNum (d : Bool) : μ[(fun o => Y o * I d o) | m] =ᵐ[μ]
      fun o => g d o * μ[I d | m] o := by
    have heq : (fun o => Y o * I d o) = (fun o => if D o = d then Y o else 0) := by
      funext o; by_cases hd : D o = d <;> simp [I, hd]
    filter_upwards [hJp d] with o hp
    dsimp only [g, sourceArmMean]
    rw [heq]
    exact (div_mul_cancel₀ _ (ne_of_gt hp)).symm
  have hCT (d : Bool) : μ[T d | m] =ᵐ[μ]
      fun o => (g d o * P d o - H d o * P d o) / Q d o := by
    have ht := conditional_arm_score (mΩ := ambient) μ m D Y (Q d) (H d) d
      (hQ d) (hH d) (hIi d) (hYIi d) (hHIi d) (hTi d)
    filter_upwards [ht, hNum d, hJ d] with o ht hn hj
    rw [ht, hn, hj]
  let A := fun o => H true o - H false o
  have hAS : StronglyMeasurable[m] A := (hH true).sub (hH false)
  have hAi : Integrable A μ := (hHi true).sub (hHi false)
  have hAC : μ[A | m] = A := condExp_of_stronglyMeasurable hm hAS hAi
  have heqscore : (fun o => scoreValue (D o) (Y o) (M o) (H true o) (H false o)) =
      (A + T true) - T false := by
    funext o; cases hd : D o <;> simp [scoreValue, A, T, Q, I, hd]
  rw [heqscore]
  filter_upwards [condExp_sub (hAi.add (hTi true)) (hTi false) m,
    condExp_add hAi (hTi true) m, hCT true, hCT false] with o hs ha ht hf
  simp only [Pi.sub_apply, Pi.add_apply] at hs ha
  rw [hs, ha, hAC, ht, hf]
  simp only [A, Q, P, g, Bool.false_eq_true, ↓reduceIte]
  have hM0 : M o ≠ 0 := ne_of_gt (hc.trans_le (hMr o).1)
  have hM1 : 1 - M o ≠ 0 := ne_of_gt (hc.trans_le (by linarith [(hMr o).2]))
  field_simp
  ring

/-- Assume [measurability (`Measurable Xobs`)](hyp:hX); [measurability (`Measurable D`)](hyp:hD); [measurability (`Measurable Y`)](hyp:hY); [measurability (`Measurable Y₁`)](hyp:h₁); [measurability (`Measurable Y₀`)](hyp:h₀); [positivity of `c`](hyp:hc); [the observed response absolute value being at most G almost everywhere under the original measure (`Assumptions.AteUpperResponseBounded μ Y G`)](hyp:hb); [the original-space consistency, joint conditional ignorability, and treatment overlap assumptions (`Assumptions.AteStandingCausalIdentification μ Xobs D Y Y₁ Y₀`)](hyp:hcausal); [strong measurability (`StronglyMeasurable M`)](hyp:hM); [the quantified measurability requirements `∀ (d : Bool), StronglyMeasurable (H d)`](hyp:hH); [the quantified bounds `∀ (o : Ω), c ≤ M o ∧ M o ≤ 1 - c`](hyp:hMr); [the quantified bounds `∀ (d : Bool) (o : Ω), |H d o| ≤ G`](hyp:hHr); [the nonnegative real parameter `εm`](hyp:εm,εg); [the numerical bounds `l2Error μ M (sourcePropensity μ Xobs D) ≤ ↑εm`](hyp:herrM); [the quantified bounds `∀ (d : Bool), l2Error μ (H d) (sourceArmMean μ Xobs D Y d) ≤ ↑εg`](hyp:herrH). Then [The actual score mean differs from the original causal ATE by at most the source second-order error rate](goal).

In notation: `|∫ (o : Ω), AteUpperComponents.scoreValue (D o) (Y o) (M o) (H true o) (H false o) ∂μ - ∫ (o : Ω), Y₁ o - Y₀ o ∂μ| ≤ 2 / c * (↑εm * ↑εg)`. -/
lemma integrated_score_bias (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xobs : Ω → X) (D : Ω → Bool) (Y Y₁ Y₀ : Ω → ℝ)
    (hX : Measurable Xobs) (hD : Measurable D) (hY : Measurable Y)
    (h₁ : Measurable Y₁) (h₀ : Measurable Y₀)
    (G c : ℝ) (hc : 0 < c) (hb : Assumptions.AteUpperResponseBounded μ Y G)
    (hcausal : Assumptions.AteStandingCausalIdentification μ Xobs D Y Y₁ Y₀)
    (M : Ω → ℝ) (H : Bool → Ω → ℝ)
    (hM : StronglyMeasurable[MeasurableSpace.comap Xobs inferInstance] M)
    (hH : ∀ d, StronglyMeasurable[MeasurableSpace.comap Xobs inferInstance] (H d))
    (hMr : ∀ o, c ≤ M o ∧ M o ≤ 1 - c) (hHr : ∀ d o, |H d o| ≤ G)
    (εm εg : ℝ≥0)
    (herrM : l2Error μ M (sourcePropensity μ Xobs D) ≤ εm)
    (herrH : ∀ d, l2Error μ (H d) (sourceArmMean μ Xobs D Y d) ≤ εg) :
    |(∫ o, scoreValue (D o) (Y o) (M o) (H true o) (H false o) ∂μ) -
      (∫ o, Y₁ o - Y₀ o ∂μ)| ≤ 2 / c * ((εm : ℝ) * (εg : ℝ)) := by
  let ambient : MeasurableSpace Ω := inferInstance
  let m : MeasurableSpace Ω := MeasurableSpace.comap Xobs inferInstance
  let : MeasurableSpace Ω := ambient
  have hm : m ≤ ambient := hX.comap_le
  have : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim hm
  let p := sourcePropensity μ Xobs D
  let g := fun d => sourceArmMean μ Xobs D Y d
  let Q := fun (d : Bool) (o : Ω) => if d then M o else 1 - M o
  let W := fun (d : Bool) (o : Ω) => (M o - p o) * (H d o - g d o) / Q d o
  have hMM : Measurable M := (hM.mono hm).measurable
  have hHM (d : Bool) : Measurable (H d) := ((hH d).mono hm).measurable
  have hpM : Measurable p := source_propensity_measurable μ Xobs D hX
  have hgM (d : Bool) : Measurable (g d) := source_arm_measurable μ Xobs D Y hX d
  have hQM (d : Bool) : Measurable (Q d) := by
    cases d
    · exact measurable_const.sub hMM
    · exact hMM
  have hQr (d : Bool) (o : Ω) : c ≤ Q d o := by
    cases d
    · change c ≤ 1 - M o; linarith [(hMr o).2]
    · exact (hMr o).1
  have hWi (d : Bool) : Integrable (W d) μ ∧ |∫ o, W d o ∂μ| ≤ (εm : ℝ) * (εg : ℝ) / c := by
    exact weighted_product_control μ (fun o => M o - p o) (fun o => H d o - g d o) (Q d) εm εg
      (hMM.sub hpM).aestronglyMeasurable ((hHM d).sub (hgM d)).aestronglyMeasurable (hQM d)
      herrM (herrH d) c hc (Filter.Eventually.of_forall (hQr d))
  have hgi (d : Bool) : Integrable (g d) μ := integrable_condExp.congr
    (ate_arm_mean_identification μ Xobs D Y Y₁ Y₀ hX hD hY h₁ h₀ G hb hcausal d).symm
  have hcond := conditional_score_bias μ Xobs D Y Y₁ Y₀ hX hD hY G c hc hb hcausal M H hM hH hMr hHr
  change μ[(fun o => scoreValue (D o) (Y o) (M o) (H true o) (H false o)) | m] =ᵐ[μ]
    fun o => (g true o - g false o) + W true o + W false o at hcond
  have hAi : Integrable (fun o => g true o - g false o) μ := (hgi true).sub (hgi false)
  have hATi : Integrable (fun o => (g true o - g false o) + W true o) μ := hAi.add (hWi true).1
  have hint := integral_congr_ae hcond
  rw [integral_condExp hm, integral_add hATi (hWi false).1,
    integral_add hAi (hWi true).1] at hint
  have hid := ate_original_identification μ Xobs D Y Y₁ Y₀ hX hD hY h₁ h₀ G hb hcausal
  change (∫ o, Y₁ o - Y₀ o ∂μ) = ∫ o, g true o - g false o ∂μ at hid
  rw [← hid] at hint
  have heq : (∫ o, scoreValue (D o) (Y o) (M o) (H true o) (H false o) ∂μ) -
      (∫ o, Y₁ o - Y₀ o ∂μ) = (∫ o, W true o ∂μ) + ∫ o, W false o ∂μ := by linarith
  rw [heq]
  calc
    |(∫ o, W true o ∂μ) + ∫ o, W false o ∂μ| ≤ |∫ o, W true o ∂μ| + |∫ o, W false o ∂μ| := abs_add_le _ _
    _ ≤ (εm : ℝ) * (εg : ℝ) / c + (εm : ℝ) * (εg : ℝ) / c := add_le_add (hWi true).2 (hWi false).2
    _ = 2 / c * ((εm : ℝ) * (εg : ℝ)) := by ring

end Papers.GeneralFunctional.AteUpperComponents
