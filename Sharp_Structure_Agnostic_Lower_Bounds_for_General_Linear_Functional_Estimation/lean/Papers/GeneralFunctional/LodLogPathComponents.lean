module
public import Papers.GeneralFunctional.LodRieszComponents
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
namespace Papers.GeneralFunctional.LodLogPathComponents
open AteApplicationComponents

/-- Assume [the quantitative bound `|x| ≤ 1/2`](hyp:hx). Then [A scalar perturbation of absolute size at most one half has an explicit quadratic logarithm remainder bound](goal).

The conclusion in notation is `|Real.log (1 + x) - x| ≤ 2 * x ^ 2`. -/
lemma log_one_add_remainder (x : ℝ) (hx : |x| ≤ 1/2) :
    |Real.log (1+x)-x| ≤ 2*x^2 := by
  have hsmall : |-x| < 1 := by rw [abs_neg];linarith
  have h := Real.abs_log_sub_add_sum_range_le hsmall 1
  norm_num [Finset.sum_range_succ,abs_neg] at h
  have hD : 0 < 1-|x| := by linarith
  have hQ : x^2/(1-|x|) ≤ 2*x^2 := by
    apply (div_le_iff₀ hD).mpr
    nlinarith [sq_nonneg x]
  have hE : -x+Real.log (1+x)=Real.log (1+x)-x := by ring
  have h₁ : |Real.log (1+x)-x| ≤ x^2/(1-|x|) := by simpa only [hE] using h
  exact h₁.trans hQ

/-- Assume [`l` is positive](hyp:hl); [`l` is at most `m`](hyp:hm); [`|b|` is at most `R`](hyp:hb). Then [A positive denominator lower bound and bounded numerator give an explicit absolute quotient bound](goal). -/
lemma abs_div_bound (m b l R : ℝ) (hl : 0 < l) (hm : l ≤ m) (hb : |b| ≤ R) :
    |b/m| ≤ R/l := by
  have hmP := hl.trans_le hm
  have hR : 0 ≤ R := (abs_nonneg _).trans hb
  rw [abs_div,abs_of_pos hmP]
  exact (div_le_div_of_nonneg_right hb hmP.le).trans
    (div_le_div_of_nonneg_left hR hl hm)

/-- Assume [`l` is positive](hyp:hl); [`R` is positive](hyp:hR); [`l` is at most `m`](hyp:hm); [`|b|` is at most `R`](hyp:hb); [`|t|` is at most `l/(2*R)`](hyp:ht). Then [Positive base and bounded direction coefficients give a uniform quadratic remainder for the logarithm of a small affine perturbation](goal). -/
lemma affine_log_remainder (m b l R t : ℝ) (hl : 0 < l) (hR : 0 < R)
    (hm : l ≤ m) (hb : |b| ≤ R) (ht : |t| ≤ l/(2*R)) :
    |Real.log (m+t*b)-Real.log m-t*(b/m)| ≤ (2*(R/l)^2)*t^2 := by
  have hmP := hl.trans_le hm
  have hFrac : |t*b/m| ≤ |t| * (R/l) := by
    calc
      |t*b/m|=|t| * |b/m| := by rw [mul_div_assoc,abs_mul]
      _ ≤ |t| * (R/l) := mul_le_mul_of_nonneg_left (abs_div_bound m b l R hl hm hb) (abs_nonneg t)
  have hHalf : |t*b/m| ≤ 1/2 := by
    apply hFrac.trans
    calc
      |t| * (R/l) ≤ (l/(2*R))*(R/l) := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = 1/2 := by field_simp
  have hmt : 0 < m+t*b := by
    have hLow := small_affine_denominator m b l R t hl hR hm hb ht
    exact (half_pos hl).trans_le hLow
  have hRatio : (m+t*b)/m=1+t*b/m := by field_simp
  have hEq : Real.log (m+t*b)-Real.log m-t*(b/m)=Real.log (1+t*b/m)-t*b/m := by
    rw [← Real.log_div hmt.ne' hmP.ne',hRatio,mul_div_assoc]
  rw [hEq]
  have hsq := pow_le_pow_left₀ (abs_nonneg (t*b/m)) hFrac 2
  simp only [mul_pow,sq_abs] at hsq
  exact (log_one_add_remainder _ hHalf).trans (by nlinarith)

/-- Assume [measurability (`Measurable m`)](hyp:hm); [positivity of `l`](hyp:hl); [the almost-everywhere bounds `∀ᵐ (x : X) ∂μ, l ≤ m x ∧ m x ≤ u`](hyp:hBox). Then [An almost everywhere positive finite box makes the logarithm reference L2 on a finite measure space](goal).

In notation: `MemLp (fun x => Real.log (m x)) 2 μ`. -/
lemma log_memLp_of_box {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (m : X → ℝ) (hm : Measurable m)
    (l u : ℝ) (hl : 0 < l) (hBox : ∀ᵐ x ∂μ,l ≤ m x ∧ m x ≤ u) :
    MemLp (fun x => Real.log (m x)) 2 μ := by
  apply MemLp.of_bound hm.log.aestronglyMeasurable (|Real.log l|+|Real.log u|)
  filter_upwards [hBox] with x hx
  exact LodRieszComponents.abs_log_bound l u (m x) hl hx.1 hx.2

/-- Assume [measurability of `m`](hyp:hm), and [measurability of `b`](hyp:hb), and [positivity `0 < l`](hyp:hl), and [positivity `0 < R`](hyp:hR), and [the almost-everywhere bounds `∀ᵐ x ∂μ,l ≤ m x ∧ |m x| ≤ R ∧ |b x| ≤ R`](hyp:hBox). Then [The logarithm of an affine path has a common L2 neighborhood under almost everywhere bounded coefficients and a positive base lower bound](goal).

The conclusion in notation is `MemLp (fun x => Real.log (m x + t * b x)) 2 μ`. -/
lemma affine_log_local_memLp {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (m b : X → ℝ) (hm : Measurable m) (hb : Measurable b)
    (l R : ℝ) (hl : 0 < l) (hR : 0 < R)
    (hBox : ∀ᵐ x ∂μ,l ≤ m x ∧ |m x| ≤ R ∧ |b x| ≤ R) :
    ∀ t : ℝ, |t| < l/(2*R) → MemLp (fun x => Real.log (m x+t*b x)) 2 μ := by
  intro t ht
  apply log_memLp_of_box μ _ (hm.add (hb.const_mul t)) (l/2) (R+|t| * R) (half_pos hl)
  filter_upwards [hBox] with x hx
  refine ⟨small_affine_denominator _ _ l R t hl hR hx.1 hx.2.2 ht.le,?_⟩
  calc
    m x+t*b x ≤ |m x|+|t*b x| := add_le_add (le_abs_self _) (le_abs_self _)
    _ = |m x|+|t| * |b x| := by rw [abs_mul]
    _ ≤ R+|t| * R := add_le_add hx.2.1 (mul_le_mul_of_nonneg_left hx.2.2 (abs_nonneg t))

/-- Assume [measurability (`Measurable m`)](hyp:hm); [measurability (`Measurable b`)](hyp:hb); [positivity of `l`](hyp:hl); [positivity of `R`](hyp:hR); [the almost-everywhere bounds `∀ᵐ (x : X) ∂μ, l ≤ m x ∧ |m x| ≤ R ∧ |b x| ≤ R`](hyp:hBox). Then [The actual L2-valued affine logarithm path has derivative represented by the direction divided by the base](goal).

In notation: `HasDerivAt (fun t => presentationL2 μ fun x => Real.log (m x + t * b x)) (presentationL2 μ fun x => b x / m x) 0`. -/
lemma hasDerivAt_L2_affine_log {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (m b : X → ℝ) (hm : Measurable m) (hb : Measurable b)
    (l R : ℝ) (hl : 0 < l) (hR : 0 < R)
    (hBox : ∀ᵐ x ∂μ,l ≤ m x ∧ |m x| ≤ R ∧ |b x| ≤ R) :
    HasDerivAt (fun t => presentationL2 μ (fun x => Real.log (m x+t*b x)))
      (presentationL2 μ (fun x => b x/m x)) 0 := by
  have hv := ratio_memLp μ b m hb hm l R hl (hBox.mono fun _ hx => hx.1)
    (hBox.mono fun _ hx => hx.2.2)
  apply hasDerivAt_presentation_of_quadratic_remainder μ _ _ (l/(2*R)) (2*(R/l)^2)
    (by positivity) (by positivity) (affine_log_local_memLp μ m b hm hb l R hl hR hBox) hv
  intro t ht
  filter_upwards [hBox] with x hx
  simpa only [zero_mul,add_zero] using affine_log_remainder (m x) (b x) l R t hl hR hx.1 hx.2.2 ht.le

/-- Assume [measurability of `m`](hyp:hm), and [measurability of `b`](hyp:hb), and [positivity `0 < l`](hyp:hl), and [positivity `0 < R`](hyp:hR), and [the almost-everywhere bounds `∀ᵐ x ∂μ,l ≤ m x+τ*b x ∧ |m x+τ*b x| ≤ R ∧ |b x| ≤ R`](hyp:hBox). Then [The actual L2-valued affine logarithm path is differentiable at any parameter whose base has the stated positive box](goal).

The conclusion in notation is `HasDerivAt (fun t => presentationL2 μ fun x => Real.log (m x + t * b x)) (presentationL2 μ fun x => b x / (m x + τ * b x)) τ`. -/
lemma hasDerivAt_L2_affine_log_at {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (m b : X → ℝ) (hm : Measurable m) (hb : Measurable b)
    (τ l R : ℝ) (hl : 0 < l) (hR : 0 < R)
    (hBox : ∀ᵐ x ∂μ,l ≤ m x+τ*b x ∧ |m x+τ*b x| ≤ R ∧ |b x| ≤ R) :
    HasDerivAt (fun t => presentationL2 μ (fun x => Real.log (m x+t*b x)))
      (presentationL2 μ (fun x => b x/(m x+τ*b x))) τ := by
  have hShift := hasDerivAt_L2_affine_log μ (fun x => m x+τ*b x) b
    (hm.add (hb.const_mul τ)) hb l R hl hR hBox
  have h := hShift.scomp_of_eq τ ((hasDerivAt_id τ).sub_const τ) (by simp)
  simp only [Function.comp_def,Function.id_def,one_smul] at h
  have hCurve : (fun t => presentationL2 μ (fun x => Real.log (m x+τ*b x+(t-τ)*b x)))=
      (fun t => presentationL2 μ (fun x => Real.log (m x+t*b x))) := by
    funext t
    congr 1
    funext x
    congr 1
    ring
  rwa [hCurve] at h

/-- Assume [the numerical bounds `|m| ≤ R`](hyp:hm); [the numerical bounds `|b| ≤ R`](hyp:hb); [the numerical bounds `|s| ≤ 1`](hyp:hs). Then [A parameter of absolute size at most one bounds an affine scalar perturbation by twice the common coefficient bound](goal).

In notation: `|m + s * b| ≤ 2 * R`. -/
lemma affine_abs_bound (m b R s : ℝ) (hm : |m| ≤ R) (hb : |b| ≤ R) (hs : |s| ≤ 1) :
    |m+s*b| ≤ 2*R := by
  calc
    |m+s*b| ≤ |m|+|s*b| := abs_add_le _ _
    _ = |m|+|s| * |b| := by rw [abs_mul]
    _ ≤ R+1*R := add_le_add hm (mul_le_mul hs hb (abs_nonneg _) zero_le_one)
    _ = 2*R := by ring

/-- With [strict positivity of `l`](hyp:hl); [strict positivity of `R`](hyp:hR); [the bound `l ≤ m`](hyp:hm); [the bound `|m| ≤ R`](hyp:hmR); [the bound `|b| ≤ R`](hyp:hb); [the bound `|c| ≤ R`](hyp:hc); [the bound `|s| ≤ min 1 (l / (4 * R))`](hyp:hs); [the bound `|t| ≤ min 1 (l / (4 * R))`](hyp:ht), [Two bounded affine perturbations have a common parameter rectangle with a positive lower bound and finite absolute upper bound](goal). -/
lemma rectangle_cell_bounds (m b c l R s t : ℝ) (hl : 0 < l) (hR : 0 < R)
    (hm : l ≤ m) (hmR : |m| ≤ R) (hb : |b| ≤ R) (hc : |c| ≤ R)
    (hs : |s| ≤ min 1 (l/(4*R))) (ht : |t| ≤ min 1 (l/(4*R))) :
    l/4 ≤ m+s*b+t*c ∧ |m+s*b+t*c| ≤ 3*R := by
  have hsM := (le_div_iff₀ (by positivity : 0 < 4*R)).mp (hs.trans (min_le_right _ _))
  have htM := (le_div_iff₀ (by positivity : 0 < 4*R)).mp (ht.trans (min_le_right _ _))
  have hsCap : |s| ≤ l/(2*R) := (le_div_iff₀ (by positivity : 0 < 2*R)).mpr (by linarith)
  have htCap : |t| ≤ (l/2)/(2*R) := (le_div_iff₀ (by positivity : 0 < 2*R)).mpr (by linarith)
  have hBase := small_affine_denominator m b l R s hl hR hm hb hsCap
  have hFinal := small_affine_denominator (m+s*b) c (l/2) R t (half_pos hl) hR hBase hc htCap
  have hAbs := affine_abs_bound m b R s hmR hb (hs.trans (min_le_left _ _))
  refine ⟨by linarith,?_⟩
  calc
    |m+s*b+t*c| ≤ |m+s*b|+|t*c| := abs_add_le _ _
    _ = |m+s*b|+|t| * |c| := by rw [abs_mul]
    _ ≤ 2*R+1*R := add_le_add hAbs
      (mul_le_mul (ht.trans (min_le_left _ _)) hc (abs_nonneg _) zero_le_one)
    _ = 3*R := by ring

-- keep: Currently unused saved-checkpoint/API compatibility endpoint affine_log_rectangle_regular in LodLogPathComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- With [measurability of `m`](hyp:hm); [measurability of `b`](hyp:hb); [measurability of `c`](hyp:hc); [strict positivity of `l`](hyp:hl); [strict positivity of `R`](hyp:hR); [for almost every `x` under `μ`, the bound `l ≤ m x` and the bound `|m x| ≤ R` and the bound `|b x| ≤ R` and the bound `|c x| ≤ R`](hyp:hBox), [The actual two-parameter logarithm path stays in L2 on a common rectangle and has the genuine inner L2 derivative at every parameter there](goal). -/
lemma affine_log_rectangle_regular {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (m b c : X → ℝ)
    (hm : Measurable m) (hb : Measurable b) (hc : Measurable c)
    (l R : ℝ) (hl : 0 < l) (hR : 0 < R)
    (hBox : ∀ᵐ x ∂μ,l ≤ m x ∧ |m x| ≤ R ∧ |b x| ≤ R ∧ |c x| ≤ R) :
    ∃ δ : ℝ,0 < δ ∧ ∀ s t : ℝ,|s| < δ → |t| < δ →
      MemLp (fun x => Real.log (m x+s*b x+t*c x)) 2 μ ∧
      HasDerivAt (fun v => presentationL2 μ (fun x => Real.log (m x+s*b x+v*c x)))
        (presentationL2 μ (fun x => c x/(m x+s*b x+t*c x))) t := by
  let δ := min 1 (l/(4*R))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro s t hs ht
  have hBounds : ∀ᵐ x ∂μ,l/4 ≤ m x+s*b x+t*c x ∧ |m x+s*b x+t*c x| ≤ 3*R := by
    filter_upwards [hBox] with x hx
    exact rectangle_cell_bounds _ _ _ l R s t hl hR hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 hs.le ht.le
  constructor
  · apply log_memLp_of_box μ _ ((hm.add (hb.const_mul s)).add (hc.const_mul t)) (l/4) (3*R) (by positivity)
    exact hBounds.mono fun x hx => ⟨hx.1,(le_abs_self _).trans hx.2⟩
  · apply hasDerivAt_L2_affine_log_at μ (fun x => m x+s*b x) c (hm.add (hb.const_mul s)) hc t (l/4) (3*R) (by positivity) (by positivity)
    filter_upwards [hBounds,hBox] with x hx hxB
    exact ⟨hx.1,hx.2,by linarith [hxB.2.2.2]⟩

/-- With [measurability of `m`](hyp:hm); [measurability of `b`](hyp:hb); [measurability of `c`](hyp:hc); [strict positivity of `l`](hyp:hl); [strict positivity of `R`](hyp:hR); [for almost every `x` under `μ`, the bound `l ≤ m x` and the bound `|m x| ≤ R` and the bound `|b x| ≤ R` and the bound `|c x| ≤ R`](hyp:hBox), [The actual L2 quotient with a fixed numerator and affine denominator has the represented negative product derivative](goal). -/
lemma hasDerivAt_L2_constant_over_affine {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (m b c : X → ℝ)
    (hm : Measurable m) (hb : Measurable b) (hc : Measurable c)
    (l R : ℝ) (hl : 0 < l) (hR : 0 < R)
    (hBox : ∀ᵐ x ∂μ,l ≤ m x ∧ |m x| ≤ R ∧ |b x| ≤ R ∧ |c x| ≤ R) :
    HasDerivAt (fun s => presentationL2 μ (fun x => c x/(m x+s*b x)))
      (presentationL2 μ (fun x => -b x*c x/(m x)^2)) 0 := by
  have hCoeff : ∀ᵐ x ∂μ,l ≤ m x ∧ |c x| ≤ R ∧ |m x| ≤ R ∧ |(0 : ℝ)| ≤ R ∧ |b x| ≤ R := by
    filter_upwards [hBox] with x hx
    exact ⟨hx.1,hx.2.2.2,hx.2.1,by simpa only [abs_zero] using hR.le,hx.2.2.1⟩
  have h := hasDerivAt_L2_affine_ratio μ c m (fun _ => 0) b hc hm measurable_const hb l R hl hR hCoeff
  have hVec : (fun x => (0*m x-c x*b x)/(m x)^2)=(fun x => -b x*c x/(m x)^2) := by
    funext x
    ring
  rw [hVec] at h
  simpa only [mul_zero,add_zero] using h

-- keep: Currently unused saved-checkpoint/API compatibility endpoint hasDerivAt_L2_mixed_affine_log in LodLogPathComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [`m` is measurable](hyp:hm); [`b` is measurable](hyp:hb); [`c` is measurable](hyp:hc); [`l` is positive](hyp:hl); [`R` is positive](hyp:hR); [for almost every `x ∂μ`, `l` is at most `m x` and `|m x|` is at most `R` and `|b x|` is at most `R` and `|c x|` is at most `R`](hyp:hBox). Then [The actual nested mixed derivative of the two-parameter L2 logarithm path is represented by minus the product of directions divided by the squared base](goal). -/
lemma hasDerivAt_L2_mixed_affine_log {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (m b c : X → ℝ)
    (hm : Measurable m) (hb : Measurable b) (hc : Measurable c)
    (l R : ℝ) (hl : 0 < l) (hR : 0 < R)
    (hBox : ∀ᵐ x ∂μ,l ≤ m x ∧ |m x| ≤ R ∧ |b x| ≤ R ∧ |c x| ≤ R) :
    HasDerivAt (fun s => deriv (fun t => presentationL2 μ
      (fun x => Real.log (m x+s*b x+t*c x))) 0)
      (presentationL2 μ (fun x => -b x*c x/(m x)^2)) 0 := by
  have hOuter := hasDerivAt_L2_constant_over_affine μ m b c hm hb hc l R hl hR hBox
  apply hOuter.congr_of_eventuallyEq
  let δ := min 1 (l/(2*R))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  filter_upwards [Ioo_mem_nhds (show -δ < (0 : ℝ) by linarith) hδ] with s hs
  have hsAbs : |s| < δ := abs_lt.mpr hs
  have hShift : ∀ᵐ x ∂μ,l/2 ≤ m x+s*b x ∧ |m x+s*b x| ≤ 2*R ∧ |c x| ≤ 2*R := by
    filter_upwards [hBox] with x hx
    exact ⟨small_affine_denominator _ _ l R s hl hR hx.1 hx.2.2.1 (hsAbs.le.trans (min_le_right _ _)),
      affine_abs_bound _ _ R s hx.2.1 hx.2.2.1 (hsAbs.le.trans (min_le_left _ _)),by linarith [hx.2.2.2]⟩
  exact (hasDerivAt_L2_affine_log μ (fun x => m x+s*b x) c (hm.add (hb.const_mul s)) hc
    (l/2) (2*R) (half_pos hl) (by positivity) hShift).deriv

end Papers.GeneralFunctional.LodLogPathComponents
