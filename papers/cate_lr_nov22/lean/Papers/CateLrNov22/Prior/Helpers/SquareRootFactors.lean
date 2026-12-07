module
public import Papers.CateLrNov22.Prior.Helpers.NormInterpolation
public import Papers.CateLrNov22.Prior.Helpers.Experiments

/-! Exact norms and caps for the square-root construction in the product lower bound. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal
noncomputable section
variable {X : Type*} [MeasurableSpace X]

/-- For [a real function](hyp:h) [that is measurable](hyp:hh),
[its pointwise sign is measurable](goal). -/
@[fun_prop] lemma measurable_real_sign_comp (h : X → ℝ) (hh : Measurable h) :
    Measurable (fun x => Real.sign (h x)) := by
  simp only [Real.sign]
  exact Measurable.ite (measurableSet_lt hh measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const hh) measurable_const measurable_const)

/-- For any real number, [the absolute value of its sign times the square root
of its absolute value equals the square root of its absolute value](goal). -/
lemma signed_sqrt_abs (a : ℝ) :
    |Real.sign a * Real.sqrt (|a|)| = Real.sqrt |a| := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · simp [Real.sign_of_neg ha, abs_of_nonneg (Real.sqrt_nonneg _)]
  · simp [ha]
  · simp [Real.sign_of_pos ha, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Under a probability law, let [h be a real function](hyp:h) [that is measurable](hyp:hh)
and [essentially bounded](hyp:hfinite), and let [the norm exponent r](hyp:r)
[be at least two](hyp:hr). If [h has strictly positive population L-r/2 seminorm](hyp:hnonzero),
then [the square root of its absolute value has strictly positive population L-r norm](goal). -/
lemma sqrt_factorization_denominator_pos (PX : Measure X) [IsProbabilityMeasure PX]
    (h : X → ℝ) (hh : Measurable h) (hfinite : eLpNorm h ⊤ PX < ⊤)
    (r : ℝ≥0∞) (hr : 2 ≤ r) (hnonzero : 0 < eLpNorm h (r/2) PX) :
    0 < populationNorm PX r (fun x => Real.sqrt |h x|) := by
  have hm : MemLp h (r/2) PX :=
    (show MemLp h ⊤ PX from ⟨hh.aestronglyMeasurable, hfinite⟩).mono_exponent le_top
  have hn : 0 < populationNorm PX (r/2) h :=
    ENNReal.toReal_pos hnonzero.ne' hm.eLpNorm_ne_top
  have hsq := (sqrt_factorization_identities PX h hh hfinite r hr hnonzero 0 0).1
  have hnonneg : 0 ≤ populationNorm PX r (fun x => Real.sqrt |h x|) :=
    ENNReal.toReal_nonneg
  nlinarith

/-- Under a probability law, let [h be a real function](hyp:h) [that is measurable](hyp:hh)
and [essentially bounded](hyp:hfinite), and let [the norm exponent r](hyp:r)
[be at least two](hyp:hr), with [h having strictly positive population L-r/2 seminorm](hyp:hnonzero).
If [the outcome regression radius is nonnegative](hyp:heg) and [the propensity radius
is nonnegative](hyp:hem), then [the first square-root factor has population L-r
seminorm exactly half the propensity radius, and the second has population L-r
seminorm exactly half the outcome regression radius](goal). -/
lemma sqrt_factorization_norms (PX : Measure X) [IsProbabilityMeasure PX]
    (h : X → ℝ) (hh : Measurable h) (hfinite : eLpNorm h ⊤ PX < ⊤)
    (r : ℝ≥0∞) (hr : 2 ≤ r) (hnonzero : 0 < eLpNorm h (r/2) PX)
    (eg em : ℝ) (heg : 0 ≤ eg) (hem : 0 ≤ em) :
    eLpNorm (sqrt_factorization r eg em PX h hr hh hfinite hnonzero).1 r PX =
        ENNReal.ofReal (em/2) ∧
    eLpNorm (sqrt_factorization r eg em PX h hr hh hfinite hnonzero).2 r PX =
        ENNReal.ofReal (eg/2) := by
  let w : X → ℝ := fun x => Real.sqrt |h x|
  have hw : Measurable w := by fun_prop
  have hwfinite : eLpNorm w r PX < ⊤ := by
    have hwi : MemLp w ⊤ PX := by
      have hroot := (show MemLp h ⊤ PX from ⟨hh.aestronglyMeasurable, hfinite⟩).norm_rpow_div
        (ENNReal.ofReal (1/2 : ℝ))
      rw [ENNReal.top_div_of_ne_top (by finiteness)] at hroot
      norm_num [w, Real.sqrt_eq_rpow, Real.norm_eq_abs] at hroot ⊢
      exact hroot
    exact (hwi.mono_exponent le_top).eLpNorm_lt_top
  have hpos := sqrt_factorization_denominator_pos PX h hh hfinite r hr hnonzero
  change 0 < populationNorm PX r w at hpos
  have hnorm (a : ℝ) (ha : 0 ≤ a) :
      eLpNorm (fun x => (a/2)*w x/populationNorm PX r w) r PX =
        ENNReal.ofReal (a/2) := by
    have heq : (fun x => (a/2)*w x/populationNorm PX r w) =
        (a/2/populationNorm PX r w) • w := by funext x; simp [div_mul_eq_mul_div]
    rw [heq, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs,
      abs_of_nonneg (div_nonneg (by positivity) hpos.le),
      ENNReal.ofReal_div_of_pos hpos]
    have hn : ENNReal.ofReal (populationNorm PX r w) = eLpNorm w r PX :=
      ENNReal.ofReal_toReal hwfinite.ne
    rw [hn, ENNReal.div_mul_cancel (ne_of_gt (ENNReal.toReal_pos_iff.mp hpos).1)
      hwfinite.ne]
  constructor
  · exact hnorm em hem
  · change eLpNorm (fun x => (eg/2)*Real.sign (h x)*w x/populationNorm PX r w) r PX = _
    rw [eLpNorm_congr_norm_ae (g := fun x => (eg/2)*w x/populationNorm PX r w) ?_]
    · exact hnorm eg heg
    · apply Filter.Eventually.of_forall
      intro x
      simp only [Real.norm_eq_abs, abs_div, abs_mul]
      have hs := signed_sqrt_abs (h x)
      rw [abs_mul] at hs
      rw [mul_assoc, show |Real.sign (h x)| * |w x| = |w x| from by
        simpa only [w, abs_of_nonneg (Real.sqrt_nonneg _)] using hs]

/-- Under a probability law, let [h be a real function](hyp:h) [that is measurable](hyp:hh)
and [essentially bounded](hyp:hfinite), and let [the norm exponent r](hyp:r)
[be at least two](hyp:hr). If [h has strictly positive population L-r/2 seminorm](hyp:hnonzero),
then [the first square-root factor is measurable](goal), for any two error radii. -/
@[fun_prop] lemma measurable_sqrt_factorization_left (PX : Measure X) [IsProbabilityMeasure PX]
    (h : X → ℝ) (hh : Measurable h) (hfinite : eLpNorm h ⊤ PX < ⊤)
    (r : ℝ≥0∞) (hr : 2 ≤ r) (hnonzero : 0 < eLpNorm h (r/2) PX) (eg em : ℝ) :
    Measurable (sqrt_factorization r eg em PX h hr hh hfinite hnonzero).1 := by
  dsimp only [sqrt_factorization]
  fun_prop

/-- Under a probability law, let [h be a real function](hyp:h) [that is measurable](hyp:hh)
and [essentially bounded](hyp:hfinite), and let [the norm exponent r](hyp:r)
[be at least two](hyp:hr). If [h has strictly positive population L-r/2 seminorm](hyp:hnonzero),
then [the signed second square-root factor is measurable](goal), for any two error radii. -/
@[fun_prop] lemma measurable_sqrt_factorization_right (PX : Measure X) [IsProbabilityMeasure PX]
    (h : X → ℝ) (hh : Measurable h) (hfinite : eLpNorm h ⊤ PX < ⊤)
    (r : ℝ≥0∞) (hr : 2 ≤ r) (hnonzero : 0 < eLpNorm h (r/2) PX) (eg em : ℝ) :
    Measurable (sqrt_factorization r eg em PX h hr hh hfinite hnonzero).2 := by
  dsimp only [sqrt_factorization]
  fun_prop

/-- Under a probability law, let [h be a real function](hyp:h) [that is measurable](hyp:hh)
and [essentially bounded](hyp:hfinite), and let [the norm exponent r](hyp:r)
[be at least two](hyp:hr), with [h having strictly positive population L-r/2 seminorm](hyp:hnonzero).
If [the outcome regression radius is nonnegative](hyp:heg) and [the propensity radius
is nonnegative](hyp:hem), then [the essential supremum norms of the first and second
square-root factors are bounded by half the propensity and outcome regression
radii, respectively, times the square root of the ratio of h's essential supremum
norm to its population L-r/2 norm](goal). -/
lemma sqrt_factorization_caps (PX : Measure X) [IsProbabilityMeasure PX]
    (h : X → ℝ) (hh : Measurable h) (hfinite : eLpNorm h ⊤ PX < ⊤)
    (r : ℝ≥0∞) (hr : 2 ≤ r) (hnonzero : 0 < eLpNorm h (r/2) PX)
    (eg em : ℝ) (heg : 0 ≤ eg) (hem : 0 ≤ em) :
    normBound PX ⊤ (sqrt_factorization r eg em PX h hr hh hfinite hnonzero).1
      ((em/2)*Real.sqrt (populationNorm PX ⊤ h / populationNorm PX (r/2) h)) ∧
    normBound PX ⊤ (sqrt_factorization r eg em PX h hr hh hfinite hnonzero).2
      ((eg/2)*Real.sqrt (populationNorm PX ⊤ h / populationNorm PX (r/2) h)) := by
  let D := populationNorm PX r (fun x => Real.sqrt |h x|)
  have hD : 0 < D := sqrt_factorization_denominator_pos PX h hh hfinite r hr hnonzero
  have hsq : D^2 = populationNorm PX (r/2) h :=
    (sqrt_factorization_identities PX h hh hfinite r hr hnonzero eg em).1
  have hratio : Real.sqrt (populationNorm PX ⊤ h / populationNorm PX (r/2) h) =
      Real.sqrt (populationNorm PX ⊤ h) / D := by
    have hnonneg : 0 ≤ populationNorm PX ⊤ h := ENNReal.toReal_nonneg
    rw [← hsq, Real.sqrt_div hnonneg, Real.sqrt_sq hD.le]
  have hcap : ∀ᵐ x ∂PX, |h x| ≤ populationNorm PX ⊤ h := by
    filter_upwards [ae_le_eLpNormEssSup (f := h) (μ := PX)] with x hx
    simpa [populationNorm, eLpNorm_exponent_top] using ENNReal.toReal_mono hfinite.ne hx
  have hu : ∀ᵐ x ∂PX,
      ‖(sqrt_factorization r eg em PX h hr hh hfinite hnonzero).1 x‖ ≤
        (em/2)*Real.sqrt (populationNorm PX ⊤ h)/D := by
    filter_upwards [hcap] with x hx
    dsimp only [sqrt_factorization]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ em/2),
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hD]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx) (by positivity)) hD.le
  have hv : ∀ᵐ x ∂PX,
      ‖(sqrt_factorization r eg em PX h hr hh hfinite hnonzero).2 x‖ ≤
        (eg/2)*Real.sqrt (populationNorm PX ⊤ h)/D := by
    filter_upwards [hcap] with x hx
    dsimp only [sqrt_factorization]
    rw [Real.norm_eq_abs, abs_div, mul_assoc, abs_mul, signed_sqrt_abs,
      abs_of_nonneg (by positivity : 0 ≤ eg/2), abs_of_pos hD]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx) (by positivity)) hD.le
  constructor
  · unfold normBound
    rw [eLpNorm_exponent_top, hratio, ← mul_div_assoc]
    exact eLpNormEssSup_le_of_ae_bound hu
  · unfold normBound
    rw [eLpNorm_exponent_top, hratio, ← mul_div_assoc]
    exact eLpNormEssSup_le_of_ae_bound hv

/-- Let [h be a real function on the cube](hyp:h) [that is measurable](hyp:hh) and
[essentially bounded under the uniform cube law](hyp:hfinite), and let [the norm
exponent r](hyp:r) [be at least two](hyp:hr), with [h having strictly positive
population L-r/2 seminorm](hyp:hnonzero). If [the outcome regression radius is
nonnegative](hyp:heg), [the propensity radius is nonnegative](hyp:hem),
[half the propensity radius times the square root of the ratio of h's essential
supremum norm to its L-r/2 norm is at most c/4](hyp:hcapM), and
[the analogous quantity for the outcome regression radius is at most c/8](hyp:hcapG),
then [the square-root factors satisfy the lower-experiment constraints: they are
measurable, have L-r seminorms at most half their respective radii, and have
essential supremum norms at most c/4 and c/8, respectively, with r at least two](goal). -/
lemma sqrt_factorization_feasible {d : ℕ}
    (h : Cube d → ℝ) (hh : Measurable h) (hfinite : eLpNorm h ⊤ (cubeMeasure d) < ⊤)
    (r : ℝ≥0∞) (hr : 2 ≤ r) (hnonzero : 0 < eLpNorm h (r/2) (cubeMeasure d))
    (c eg em : ℝ) (heg : 0 ≤ eg) (hem : 0 ≤ em)
    (hcapM : (em/2)*Real.sqrt (populationNorm (cubeMeasure d) ⊤ h /
      populationNorm (cubeMeasure d) (r/2) h) ≤ c/4)
    (hcapG : (eg/2)*Real.sqrt (populationNorm (cubeMeasure d) ⊤ h /
      populationNorm (cubeMeasure d) (r/2) h) ≤ c/8) :
    assumption_lr_lower_constraints r c eg em
      (sqrt_factorization r eg em (cubeMeasure d) h hr hh hfinite hnonzero).1
      (sqrt_factorization r eg em (cubeMeasure d) h hr hh hfinite hnonzero).2 := by
  have hn := sqrt_factorization_norms (cubeMeasure d) h hh hfinite r hr hnonzero eg em heg hem
  have hc := sqrt_factorization_caps (cubeMeasure d) h hh hfinite r hr hnonzero eg em heg hem
  refine ⟨hr, by fun_prop, by fun_prop, hn.1.le, ?_, hn.2.le, ?_⟩
  · exact hc.1.trans (ENNReal.ofReal_le_ofReal hcapM)
  · exact hc.2.trans (ENNReal.ofReal_le_ofReal hcapG)

end
end Papers.CateLrNov22.Prior
