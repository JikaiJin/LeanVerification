module
public import Papers.GeneralFunctional.Helpers.ATECausal
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.Pi
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators
namespace Papers.GeneralFunctional.IIDMeanComponents
variable {Ω : Type*} [MeasurableSpace Ω]
/-- For [the sample count `n`](hyp:n), [the function averaged over observations `f`](hyp:f), [the finite observation sample `s`](hyp:s), define [the average n⁻¹ times the sum of f over all sample coordinates, using real inversion also at n = 0](goal).

The ordinary IID sample mean uses every coordinate of the original finite sample. -/
noncomputable def iidMean (n : ℕ) (f : Ω → ℝ) (s : Fin n → Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, f (s i)
/-- With [measurability of `f`](hyp:hf), [A measurable observation score gives a measurable full-sample mean](goal). -/
lemma mean_measurable (n : ℕ) (f : Ω → ℝ) (hf : Measurable f) : Measurable (iidMean n f) := by
  unfold iidMean
  fun_prop
/-- Assume [`f` belongs to L`2` under `μ`](hyp:hf). Then [A square-integrable score gives a square-integrable mean under the actual product sampling law](goal). -/
lemma mean_memLp (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (f : Ω → ℝ) (hf : MemLp f 2 μ) :
    MemLp (iidMean n f) 2 (Measure.pi (fun _ : Fin n => μ)) := by
  exact (memLp_finsetSum Finset.univ (fun i _ =>
    hf.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => μ) i))).const_mul _
/-- Assume [positivity `0 < n`](hyp:hn), and [integrability expressed by `Integrable f μ`](hyp:hf). Then [The actual IID sample mean has the original one-observation expectation for every positive sample size](goal).

The conclusion in notation is `(∫ (s : Fin n → Ω), IIDMeanComponents.iidMean n f s ∂Measure.pi fun x => μ) = ∫ (o : Ω), f o ∂μ`. -/
lemma mean_integral (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 0 < n) (f : Ω → ℝ) (hf : Integrable f μ) :
    (∫ s, iidMean n f s ∂Measure.pi (fun _ : Fin n => μ)) = ∫ o, f o ∂μ := by
  unfold iidMean
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ => integrable_comp_eval (i := i) hf)]
  have hcoord (i : Fin n) : (∫ s : Fin n → Ω, f (s i) ∂Measure.pi (fun _ : Fin n => μ)) = ∫ o, f o ∂μ :=
    integral_comp_eval (μ := fun _ : Fin n => μ) (i := i) hf.aestronglyMeasurable
  simp only [hcoord, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
/-- Assume [positivity of `n`](hyp:hn); [finite Lp membership (`MemLp f 2 μ`)](hyp:hf). Then [The actual IID sample mean variance equals the one-observation variance divided by sample size](goal).

In notation: `ProbabilityTheory.variance (IIDMeanComponents.iidMean n f) (Measure.pi fun x => μ) = ProbabilityTheory.variance f μ / ↑n`. -/
lemma mean_variance (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 0 < n) (f : Ω → ℝ) (hf : MemLp f 2 μ) :
    variance (iidMean n f) (Measure.pi (fun _ : Fin n => μ)) = variance f μ / n := by
  have hsum : (fun s : Fin n → Ω => ∑ i, f (s i)) = ∑ i : Fin n, (fun s => f (s i)) := by
    funext s; simp only [Finset.sum_apply]
  unfold iidMean
  rw [variance_const_mul, hsum, variance_sum_pi (fun _ => hf)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
/-- Assume [`n` is positive](hyp:hn); [`f` is measurable](hyp:hf); [for almost every `o ∂μ`, `|f o|` is at most `U`](hyp:hb); [`t` is positive](hyp:ht). Then [A bounded measurable score satisfies the original-space full-sample mean deviation bound](goal). -/
lemma bounded_mean_tail (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 0 < n) (f : Ω → ℝ) (hf : Measurable f) (U t : ℝ)
    (hb : ∀ᵐ o ∂μ, |f o| ≤ U) (ht : 0 < t) :
    (Measure.pi (fun _ : Fin n => μ)).real
      {s | |iidMean n f s - ∫ o, f o ∂μ| ≤ t} ≥ 1 - U ^ 2 / ((n : ℝ) * t ^ 2) := by
  have hLp : MemLp f 2 μ := (memLp_top_of_bound hf.aestronglyMeasurable U
    (by simpa only [Real.norm_eq_abs] using hb)).mono_exponent le_top
  have hfi : Integrable f μ := hLp.integrable (by norm_num)
  let μN : Measure (Fin n → Ω) := Measure.pi (fun _ : Fin n => μ)
  have hV : variance f μ ≤ U ^ 2 := by
    simpa only [neg_sub_neg, sub_neg_eq_add, add_self_div_two] using
      variance_le_sq_of_bounded (hb.mono fun o ho => abs_le.mp ho) hf.aemeasurable
  have hC := meas_ge_le_variance_div_sq (mean_memLp μ n f hLp) ht
  rw [mean_integral μ n hn f hfi, mean_variance μ n hn f hLp] at hC
  have htail : μN {s | t ≤ |iidMean n f s - ∫ o, f o ∂μ|} ≤
      ENNReal.ofReal (U ^ 2 / ((n : ℝ) * t ^ 2)) := by
    apply hC.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_div]
    exact div_le_div_of_nonneg_right hV (by positivity)
  let G : Set (Fin n → Ω) := {s | |iidMean n f s - ∫ o, f o ∂μ| ≤ t}
  have hG : MeasurableSet G := by
    apply measurableSet_le _ measurable_const
    simpa only [Real.norm_eq_abs] using ((mean_measurable n f hf).sub_const (∫ o, f o ∂μ)).norm
  have hbad : μN Gᶜ ≤ ENNReal.ofReal (U ^ 2 / ((n : ℝ) * t ^ 2)) := by
    apply (measure_mono ?_).trans htail
    intro s hs
    change ¬ |iidMean n f s - ∫ o, f o ∂μ| ≤ t at hs
    exact le_of_lt (lt_of_not_ge hs)
  have hbadReal : μN.real Gᶜ ≤ U ^ 2 / ((n : ℝ) * t ^ 2) := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ U ^ 2 / ((n : ℝ) * t ^ 2))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
  have hsum : μN.real G + μN.real Gᶜ = 1 := by
    simpa using (measureReal_add_measureReal_compl (μ := μN) hG)
  change 1 - U ^ 2 / ((n : ℝ) * t ^ 2) ≤ μN.real G
  linarith

/-- With [strict positivity of `n`](hyp:hn); [measurability of `f`](hyp:hf); [nonnegativity of `U`](hyp:hU); [for almost every `o` under `μ`, the bound `|f o| ≤ U`](hyp:hb); [strict positivity of `δ`](hyp:hδ), [Every positive confidence parameter gives an inverse-square-root sample-size deviation bound on the full sample](goal). -/
lemma bounded_mean_confidence (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 0 < n) (f : Ω → ℝ) (hf : Measurable f) (U δ : ℝ)
    (hU : 0 ≤ U) (hb : ∀ᵐ o ∂μ, |f o| ≤ U) (hδ : 0 < δ) :
    (Measure.pi (fun _ : Fin n => μ)).real
      {s | |iidMean n f s - ∫ o, f o ∂μ| ≤ ((U + 1) / Real.sqrt δ) * (Real.sqrt n)⁻¹} ≥ 1 - δ := by
  let t := ((U + 1) / Real.sqrt δ) * (Real.sqrt n)⁻¹
  have ht : 0 < t := by dsimp only [t]; positivity
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hden : (n : ℝ) * t ^ 2 = (U + 1) ^ 2 / δ := by
    dsimp only [t]
    simp only [mul_pow, div_pow, inv_pow, Real.sq_sqrt hδ.le, Real.sq_sqrt (Nat.cast_nonneg n)]
    field_simp
  have htail : U ^ 2 / ((n : ℝ) * t ^ 2) ≤ δ := by
    rw [hden]
    apply (div_le_iff₀ (by positivity : 0 < (U + 1) ^ 2 / δ)).mpr
    have hcan : δ * ((U + 1) ^ 2 / δ) = (U + 1) ^ 2 := by field_simp
    rw [hcan]
    nlinarith
  exact (show 1 - δ ≤ 1 - U ^ 2 / ((n : ℝ) * t ^ 2) by linarith).trans
    (bounded_mean_tail μ n hn f hf U t hb ht)

end Papers.GeneralFunctional.IIDMeanComponents
