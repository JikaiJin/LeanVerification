module
public import Papers.GeneralFunctional.EqdAnchorComponents
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.MeanValue
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.EqdImplicitComponents
/-- Assume [membership or inclusion `t0 ∈ s`](hyp:ht0), and [the integrability requirements `∀ t ∈ s, Integrable (F t) μ`](hyp:hF), and [the almost-everywhere identities `∀ᵐ y ∂μ, HasDerivWithinAt (fun t => F t y) (D y) s t0`](hyp:hD), and [the almost-everywhere bounds `∀ᵐ y ∂μ, ∀ a ∈ s, ∀ b ∈ s, |F a y - F b y| ≤ C * |a - b|`](hyp:hLip), and [integrability expressed by `Integrable (fun _ : E => C) μ`](hyp:hC). Then [Under the dominated slope bounds, the integral has within-derivative equal to the integral of the pointwise derivatives](goal).

The conclusion in notation is `HasDerivWithinAt (fun t => ∫ (y : E), F t y ∂μ) (∫ (y : E), D y ∂μ) s t0`. -/
lemma integral_hasDerivWithinAt_of_dominated_slopes {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (s : Set ℝ) (t0 : ℝ) (ht0 : t0 ∈ s)
    (F : ℝ → E → ℝ) (D : E → ℝ) (C : ℝ)
    (hF : ∀ t ∈ s, Integrable (F t) μ)
    (hD : ∀ᵐ y ∂μ, HasDerivWithinAt (fun t => F t y) (D y) s t0)
    (hLip : ∀ᵐ y ∂μ, ∀ a ∈ s, ∀ b ∈ s, |F a y - F b y| ≤ C * |a - b|)
    (hC : Integrable (fun _ : E => C) μ) :
    HasDerivWithinAt (fun t => ∫ y, F t y ∂μ) (∫ y, D y ∂μ) s t0 := by
  let L := 𝓝[s \ {t0}] t0
  let Q := fun t y => slope (fun t => F t y) t0 t
  have hmem : ∀ᶠ t in L, t ∈ s \ {t0} := self_mem_nhdsWithin
  have hm : ∀ᶠ t in L, AEStronglyMeasurable (Q t) μ := by
    filter_upwards [hmem] with t ht
    simpa only [Q,slope_def_field,Pi.sub_apply] using
      (((hF t ht.1).sub (hF t0 ht0)).div_const (t - t0)).aestronglyMeasurable
  have hb : ∀ᶠ t in L, ∀ᵐ y ∂μ, ‖Q t y‖ ≤ C := by
    filter_upwards [hmem] with t ht
    filter_upwards [hLip] with y hy
    have hne : t - t0 ≠ 0 := sub_ne_zero.mpr ht.2
    change ‖slope (fun t => F t y) t0 t‖ ≤ C
    rw [Real.norm_eq_abs,slope_def_field,abs_div]
    exact (div_le_iff₀ (abs_pos.mpr hne)).mpr (hy t ht.1 t0 ht0)
  have hlim : ∀ᵐ y ∂μ, Tendsto (fun t => Q t y) L (𝓝 (D y)) := by
    filter_upwards [hD] with y hy
    exact hasDerivWithinAt_iff_tendsto_slope.mp hy
  have hInt := tendsto_integral_filter_of_dominated_convergence (fun _ : E => C) hm hb hC hlim
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  have heq : (fun t => ∫ y, Q t y ∂μ) =ᶠ[L] slope (fun t => ∫ y, F t y ∂μ) t0 := by
    filter_upwards [hmem] with t ht
    simp only [Q,slope_def_field,integral_div,integral_sub (hF t ht.1) (hF t0 ht0)]
  exact hInt.congr' heq
/-- With [continuity of `f` on `(Icc 0 1 ×ˢ Icc 0 1)`](hyp:hf); [for every `y ∈ Icc 0 1`, continuous differentiability of `(fun t => f (t, y))` on `(Icc 0 1)`](hyp:hx); [for every `t ∈ Icc 0 1`, for every `y ∈ Icc 0 1`, the bound `|derivWithin (fun v => f (v, y)) (Icc 0 1) t| ≤ C`](hyp:hC); [membership of `t0` in `Icc 0 1`](hyp:ht0); [membership of `b` in `Icc 0 1`](hyp:hb), [The conclusion gives `(fun t => ∫ (y : ℝ) in 0..b, f (t, y))` having derivative `(∫ (y : ℝ) in 0..b, derivWithin (fun v => f (v, y)) (Icc 0 1) t0)` within `(Icc 0 1)` at `t0`](goal). -/
lemma prefix_hasDerivWithinAt (f : ℝ × ℝ → ℝ)
    (hf : ContinuousOn f ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1))
    (hx : ∀ y ∈ Set.Icc (0 : ℝ) 1, ContDiffOn ℝ 1 (fun t => f (t,y)) (Set.Icc 0 1))
    (C : ℝ) (hC : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |derivWithin (fun v => f (v,y)) (Set.Icc 0 1) t| ≤ C)
    (t0 : ℝ) (ht0 : t0 ∈ Set.Icc (0 : ℝ) 1) (b : ℝ) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t => ∫ y in (0 : ℝ)..b, f (t,y))
      (∫ y in (0 : ℝ)..b, derivWithin (fun v => f (v,y)) (Set.Icc 0 1) t0) (Set.Icc 0 1) t0 := by
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) b)
  have : IsFiniteMeasure ν := by dsimp only [ν]; infer_instance
  let F : ℝ → ℝ → ℝ := fun t y => f (t,y)
  let D : ℝ → ℝ := fun y => derivWithin (fun v => f (v,y)) (Set.Icc 0 1) t0
  have hsub : Set.Icc (0 : ℝ) b ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc le_rfl hb.2
  have hF (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : Integrable (F t) ν := by
    have hc := hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨ht,hsub hy⟩)
    exact hc.integrableOn_Icc
  have hD : ∀ᵐ y ∂ν, HasDerivWithinAt (fun t => F t y) (D y) (Set.Icc 0 1) t0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact (((hx y (hsub hy)).differentiableOn (by norm_num)) t0 ht0).hasDerivWithinAt
  have hL : ∀ᵐ y ∂ν, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      |F a y - F b y| ≤ C * |a - b| := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    intro a ha b hb
    have hh := Convex.norm_image_sub_le_of_norm_derivWithin_le
      ((hx y (hsub hy)).differentiableOn (by norm_num))
      (fun t ht => by simpa only [Real.norm_eq_abs] using hC t ht y (hsub hy))
      (convex_Icc (0 : ℝ) 1) hb ha
    simpa only [Real.norm_eq_abs] using hh
  have hInt := integral_hasDerivWithinAt_of_dominated_slopes ν (Set.Icc 0 1) t0 ht0 F D C hF hD hL (integrable_const C)
  have heq (g : ℝ → ℝ) : (∫ y in (0 : ℝ)..b, g y) = ∫ y, g y ∂ν := by
    dsimp only [ν]
    rw [intervalIntegral.integral_of_le hb.1, ← integral_Icc_eq_integral_Ioc]
  have heqF : (fun t => ∫ y, F t y ∂ν) = (fun t => ∫ y in (0 : ℝ)..b, f (t,y)) := by
    funext t
    exact (heq (F t)).symm
  rw [heqF, ← heq] at hInt
  exact hInt

/-- Assume [`f` is continuous on `((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1)`](hyp:hf); [`C` is nonnegative](hyp:hC); [for every `y ∈ Set.Icc (0 : ℝ) 1`, for every `a ∈ Set.Icc (0 : ℝ) 1`, for every `b ∈ Set.Icc (0 : ℝ) 1`, `|f (a,y) - f (b,y)|` is at most `C * |a - b|`](hyp:hL); [`a` belongs to `Set.Icc (0 : ℝ) 1`](hyp:ha); [`b` belongs to `Set.Icc (0 : ℝ) 1`](hyp:hb); [`y` belongs to `Set.Icc (0 : ℝ) 1`](hyp:hy). Then [Changing the treatment parameter changes the prefix integral by at most `C * |a - b|`](goal). -/
lemma prefix_parameter_difference (f : ℝ × ℝ → ℝ)
    (hf : ContinuousOn f ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1)) (C : ℝ) (hC : 0 ≤ C)
    (hL : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      |f (a,y) - f (b,y)| ≤ C * |a - b|)
    (a b y : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |(∫ v in (0 : ℝ)..y, f (a,v)) - ∫ v in (0 : ℝ)..y, f (b,v)| ≤ C * |a - b| := by
  have hcont (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ContinuousOn (fun v => f (t,v)) (Set.Icc (0 : ℝ) y) :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun v hv => ⟨ht,⟨hv.1,hv.2.trans hy.2⟩⟩)
  have hiA := (hcont a ha).intervalIntegrable_of_Icc hy.1 (μ := volume)
  have hiB := (hcont b hb).intervalIntegrable_of_Icc hy.1 (μ := volume)
  rw [← intervalIntegral.integral_sub hiA hiB]
  have H := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := y) (C := C * |a - b|) (f := fun v => f (a,v) - f (b,v)) (fun v hv => by
      have hv' : v ∈ Set.Icc (0 : ℝ) 1 := ⟨(Set.uIoc_of_le hy.1 ▸ hv).1.le,(Set.uIoc_of_le hy.1 ▸ hv).2.trans hy.2⟩
      simpa only [Real.norm_eq_abs] using hL v hv' a ha b hb)
  have hyabs : |y| ≤ 1 := by rw [abs_of_nonneg hy.1]; exact hy.2
  calc
    |∫ v in (0 : ℝ)..y, f (a,v) - f (b,v)| ≤ (C * |a - b|) * |y| := by
      simpa only [Real.norm_eq_abs,sub_zero] using H
    _ ≤ (C * |a - b|) * 1 := mul_le_mul_of_nonneg_left hyabs (mul_nonneg hC (abs_nonneg _))
    _ = C * |a - b| := mul_one _

/-- Assume [continuity on the indicated set (`ContinuousOn f (Set.Icc 0 1)`)](hyp:hf); [nonnegativity of `l`](hyp:hl); [the quantified bounds `∀ y ∈ Set.Icc 0 1, l ≤ f y`](hyp:hL); [membership `a ∈ Set.Icc 0 1`](hyp:ha); [membership `b ∈ Set.Icc 0 1`](hyp:hb). Then [The absolute difference of two cumulative density integrals is at least the positive density lower bound times the distance between their endpoints](goal).

In notation: `l * |a - b| ≤ |(∫ (y : ℝ) in 0..a, f y) - ∫ (y : ℝ) in 0..b, f y|`. -/
lemma prefix_separation {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (l : ℝ) (hl : 0 ≤ l) (hL : ∀ y ∈ Set.Icc (0 : ℝ) 1, l ≤ f y)
    (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    l * |a - b| ≤ |(∫ y in (0 : ℝ)..a, f y) - ∫ y in (0 : ℝ)..b, f y| := by
  have hone (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) :
      l * |a - b| ≤ |(∫ y in (0 : ℝ)..a, f y) - ∫ y in (0 : ℝ)..b, f y| := by
    have hiA : IntervalIntegrable f volume (0 : ℝ) a :=
      (hf.mono (Set.Icc_subset_Icc le_rfl ha.2)).intervalIntegrable_of_Icc ha.1
    have hiB : IntervalIntegrable f volume (0 : ℝ) b :=
      (hf.mono (Set.Icc_subset_Icc le_rfl hb.2)).intervalIntegrable_of_Icc hb.1
    have hiAB : IntervalIntegrable f volume a b :=
      (hf.mono (Set.Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab
    have H := intervalIntegral.integral_mono_on hab
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => l) volume a b) hiAB
      (fun y hy => hL y ⟨ha.1.trans hy.1,hy.2.trans hb.2⟩)
    simp only [intervalIntegral.integral_const,smul_eq_mul] at H
    have hn : 0 ≤ ∫ y in a..b, f y := (mul_nonneg (sub_nonneg.mpr hab) hl).trans H
    have heq := intervalIntegral.integral_interval_sub_left hiB hiA
    rw [abs_sub_comm a b,abs_of_nonneg (sub_nonneg.mpr hab),abs_sub_comm (∫ y in (0 : ℝ)..a, f y),heq,abs_of_nonneg hn]
    nlinarith
  by_cases hab : a ≤ b
  · exact hone a b ha hb hab
  · simpa only [abs_sub_comm] using hone b a hb ha (le_of_not_ge hab)
/-- Assume [continuity expressed by `ContinuousOn f ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1)`](hyp:hf), and [positivity `0 < l`](hyp:hl), and [nonnegativity `0 ≤ C`](hyp:hC), and [nonnegativity `0 ≤ q ∧ q ≤ 1`](hyp:hq), and [the quantified bounds and implications `∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, l ≤ f (t,y)`](hyp:hLower), and [the quantified bounds and implications `∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, |f (a,y) - f (b,y)| ≤ C * |a - b|`](hyp:hL), and [the quantified identities and implications `∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Set.Icc (0 : ℝ) 1 ∧ (∫ y in (0 : ℝ)..γ t, f (t,y)) = q * (∫ y in (0 : ℝ)..1, f (t,y))`](hyp:hRoot). Then [The quantile root is Lipschitz on the closed unit interval with constant 2C/l](goal).

The conclusion in notation is `|γ a - γ b| ≤ 2 * C / l * |a - b|`. -/
lemma quantile_root_lipschitz (f : ℝ × ℝ → ℝ)
    (hf : ContinuousOn f ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1))
    (l C q : ℝ) (hl : 0 < l) (hC : 0 ≤ C) (hq : 0 ≤ q ∧ q ≤ 1)
    (hLower : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, l ≤ f (t,y))
    (hL : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      |f (a,y) - f (b,y)| ≤ C * |a - b|)
    (γ : ℝ → ℝ) (hRoot : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Set.Icc (0 : ℝ) 1 ∧
      (∫ y in (0 : ℝ)..γ t, f (t,y)) = q * (∫ y in (0 : ℝ)..1, f (t,y))) :
    ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      |γ a - γ b| ≤ (2 * C / l) * |a - b| := by
  intro a ha b hb
  let H : ℝ → ℝ → ℝ := fun t y => ∫ v in (0 : ℝ)..y, f (t,v)
  let M : ℝ → ℝ := fun t => H t 1
  let K : ℝ := C * |a - b|
  have hK : 0 ≤ K := mul_nonneg hC (abs_nonneg _)
  have hc : ContinuousOn (fun y => f (a,y)) (Set.Icc (0 : ℝ) 1) :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨ha,hy⟩)
  have hSep := prefix_separation hc l hl.le (hLower a ha) (γ a) (γ b) (hRoot a ha).1 (hRoot b hb).1
  have hMass : |M a - M b| ≤ K := prefix_parameter_difference f hf C hC hL a b 1 ha hb (by norm_num)
  have hPref : |H a (γ b) - H b (γ b)| ≤ K :=
    prefix_parameter_difference f hf C hC hL a b (γ b) ha hb (hRoot b hb).1
  have hra : H a (γ a) = q * M a := (hRoot a ha).2
  have hrb : H b (γ b) = q * M b := (hRoot b hb).2
  have htri : |H a (γ a) - H a (γ b)| ≤ q * |M a - M b| + |H a (γ b) - H b (γ b)| := by
    rw [hra]
    calc
      |q * M a - H a (γ b)| ≤ |q * M a - q * M b| + |q * M b - H a (γ b)| := abs_sub_le _ _ _
      _ = q * |M a - M b| + |H a (γ b) - H b (γ b)| := by
        rw [← mul_sub,abs_mul,abs_of_nonneg hq.1,← hrb,abs_sub_comm (H b (γ b)) (H a (γ b))]
  have hAll : l * |γ a - γ b| ≤ (2 * C) * |a - b| := by
    calc
      l * |γ a - γ b| ≤ |H a (γ a) - H a (γ b)| := hSep
      _ ≤ q * |M a - M b| + |H a (γ b) - H b (γ b)| := htri
      _ ≤ q * K + K := add_le_add (mul_le_mul_of_nonneg_left hMass hq.1) hPref
      _ ≤ K + K := add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hq.2 hK) le_rfl
      _ = (2 * C) * |a - b| := by dsimp only [K]; ring
  calc
    |γ a - γ b| ≤ ((2 * C) * |a - b|) / l := (le_div_iff₀ hl).mpr (by simpa only [mul_comm] using hAll)
    _ = (2 * C / l) * |a - b| := by ring

/-- Assume [continuity on the indicated set (`ContinuousOn f (Set.Icc 0 1 ×ˢ Set.Icc 0 1)`)](hyp:hf); [the quantified bounds `∀ t ∈ Set.Icc 0 1, ∀ y ∈ Set.Icc 0 1, 0 < f (t, y)`](hyp:hpos); [the pointwise identities or nonvanishing requirements `∀ t ∈ Set.Icc 0 1, γ t ∈ Set.Icc 0 1 ∧ ∫ (y : ℝ) in 0..γ t, f (t, y) = q * ∫ (y : ℝ) in 0..1, f (t, y)`](hyp:hRoot); [membership `t0 ∈ Set.Icc 0 1`](hyp:ht0); [continuity at the indicated point within the indicated set (`ContinuousWithinAt γ (Set.Icc 0 1) t0`)](hyp:hγ); [the derivative value within the indicated set (`HasDerivWithinAt (fun t => ∫ (y : ℝ) in 0..1, f (t, y)) m' (Set.Icc 0 1) t0`)](hyp:hM); [the derivative value within the indicated set (`HasDerivWithinAt (fun t => ∫ (y : ℝ) in 0..γ t0, f (t, y)) h' (Set.Icc 0 1) t0`)](hyp:hH). Then [The implicit quantile path has within-interval derivative equal to the normalized prefix residual derivative divided by its density at the moving quantile](goal).

In notation: `HasDerivWithinAt γ ((q * m' - h') / f (t0, γ t0)) (Set.Icc 0 1) t0`. -/
lemma implicit_prefix_hasDerivWithinAt (f : ℝ × ℝ → ℝ)
    (hf : ContinuousOn f ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1))
    (hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < f (t,y))
    (γ : ℝ → ℝ) (q : ℝ)
    (hRoot : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Set.Icc (0 : ℝ) 1 ∧
      (∫ y in (0 : ℝ)..γ t, f (t,y)) = q * (∫ y in (0 : ℝ)..1, f (t,y)))
    (t0 : ℝ) (ht0 : t0 ∈ Set.Icc (0 : ℝ) 1)
    (hγ : ContinuousWithinAt γ (Set.Icc (0 : ℝ) 1) t0) (m' h' : ℝ)
    (hM : HasDerivWithinAt (fun t => ∫ y in (0 : ℝ)..1, f (t,y)) m' (Set.Icc 0 1) t0)
    (hH : HasDerivWithinAt (fun t => ∫ y in (0 : ℝ)..γ t0, f (t,y)) h' (Set.Icc 0 1) t0) :
    HasDerivWithinAt γ ((q * m' - h') / f (t0,γ t0)) (Set.Icc 0 1) t0 := by
  classical
  let S := Set.Icc (0 : ℝ) 1
  let H : ℝ → ℝ → ℝ := fun t y => ∫ v in (0 : ℝ)..y, f (t,v)
  let M : ℝ → ℝ := fun t => H t 1
  have hex (t : ℝ) : ∃ c : ℝ, t ∈ S → c ∈ Set.uIcc (γ t0) (γ t) ∧
      H t (γ t) - H t (γ t0) = f (t,c) * (γ t - γ t0) := by
    by_cases ht : t ∈ S
    · have hcont : ContinuousOn (fun y => f (t,y)) (Set.Icc (0 : ℝ) 1) :=
        hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨ht,hy⟩)
      have hu : Set.uIcc (γ t0) (γ t) ⊆ Set.Icc (0 : ℝ) 1 :=
        Set.uIcc_subset_Icc (hRoot t0 ht0).1 (hRoot t ht).1
      obtain ⟨c,hc,hI⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg (g := fun _ : ℝ => (1 : ℝ)) (μ := volume) (hcont.mono hu)
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (γ t0) (γ t)) (fun _ _ => by norm_num)
      have hi (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) : IntervalIntegrable (fun y => f (t,y)) volume (0 : ℝ) a :=
        (hcont.mono (Set.Icc_subset_Icc le_rfl ha.2)).intervalIntegrable_of_Icc ha.1
      refine ⟨c,fun _ => ⟨hc,?_⟩⟩
      change (∫ y in (0 : ℝ)..γ t, f (t,y)) - (∫ y in (0 : ℝ)..γ t0, f (t,y)) = _
      rw [intervalIntegral.integral_interval_sub_left (hi _ (hRoot t ht).1) (hi _ (hRoot t0 ht0).1)]
      simpa only [mul_one,intervalIntegral.integral_const,smul_eq_mul] using hI
    · exact ⟨γ t0,fun h => False.elim (ht h)⟩
  choose c hc using hex
  let L := 𝓝[S \ {t0}] t0
  have hmem : ∀ᶠ t in L, t ∈ S \ {t0} := self_mem_nhdsWithin
  have hγL : Tendsto γ L (𝓝 (γ t0)) := hγ.mono_left (nhdsWithin_mono t0 Set.sdiff_subset)
  have hcL : Tendsto c L (𝓝 (γ t0)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hγL) ε hε,hmem] with t ht htin
    have hh : dist (c t) (γ t0) ≤ dist (γ t) (γ t0) := by
      simpa only [dist_comm] using Real.dist_left_le_of_mem_uIcc (hc t htin.1).1
    exact hh.trans_lt ht
  have hid : Tendsto (fun t : ℝ => t) L (𝓝 t0) := tendsto_id.mono_right nhdsWithin_le_nhds
  have hPair : Tendsto (fun t => (t,c t)) L (𝓝[(S ×ˢ Set.Icc (0 : ℝ) 1)] (t0,γ t0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [← nhds_prod_eq] using hid.prodMk hcL
    · filter_upwards [hmem] with t ht
      exact ⟨ht.1,Set.uIcc_subset_Icc (hRoot t0 ht0).1 (hRoot t ht.1).1 (hc t ht.1).1⟩
  have hA : Tendsto (fun t => f (t,c t)) L (𝓝 (f (t0,γ t0))) :=
    (show Tendsto f (𝓝[(S ×ˢ Set.Icc (0 : ℝ) 1)] (t0,γ t0)) (𝓝 (f (t0,γ t0))) from
      hf (t0,γ t0) ⟨ht0,(hRoot t0 ht0).1⟩).comp hPair
  have hML : Tendsto (slope M t0) L (𝓝 m') := hasDerivWithinAt_iff_tendsto_slope.mp hM
  have hHL : Tendsto (slope (fun t => H t (γ t0)) t0) L (𝓝 h') := hasDerivWithinAt_iff_tendsto_slope.mp hH
  have hlim := ((hML.const_mul q).sub hHL).div hA (hpos t0 ht0 (γ t0) (hRoot t0 ht0).1).ne'
  have heq : slope γ t0 =ᶠ[L] (fun t => (q * slope M t0 t - slope (fun t => H t (γ t0)) t0 t) / f (t,c t)) := by
    filter_upwards [hmem] with t ht
    have hne : t - t0 ≠ 0 := sub_ne_zero.mpr ht.2
    have hct : c t ∈ Set.Icc (0 : ℝ) 1 :=
      Set.uIcc_subset_Icc (hRoot t0 ht0).1 (hRoot t ht.1).1 (hc t ht.1).1
    have hft : f (t,c t) ≠ 0 := (hpos t ht.1 (c t) hct).ne'
    have hMean := (hc t ht.1).2
    have htRoot : H t (γ t) = q * M t := (hRoot t ht.1).2
    have h0Root : H t0 (γ t0) = q * M t0 := (hRoot t0 ht0).2
    rw [slope_def_field,slope_def_field,slope_def_field]
    apply (eq_div_iff hft).mpr
    field_simp
    nlinarith [hMean,htRoot,h0Root]
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  exact hlim.congr' heq.symm

/-- With [strict positivity of `l`](hyp:hl); [the bound `l ≤ d`](hyp:hd); [nonnegativity of `C`](hyp:hC); [nonnegativity of `q` and the bound `q ≤ 1`](hyp:hq); [the bound `|A| ≤ C`](hyp:hA); [the bound `|B| ≤ C`](hyp:hB), [The bound `|(q * B - A) / d| ≤ 2 * C / l` holds](goal). -/
lemma quotient_bound (A B d C l q : ℝ) (hl : 0 < l) (hd : l ≤ d) (hC : 0 ≤ C)
    (hq : 0 ≤ q ∧ q ≤ 1) (hA : |A| ≤ C) (hB : |B| ≤ C) :
    |(q * B - A) / d| ≤ 2 * C / l := by
  have hd0 : 0 < d := hl.trans_le hd
  have htri : |q * B - A| ≤ q * |B| + |A| := by
    simpa only [sub_zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg hq.1] using abs_sub_le (q * B) 0 A
  have hnum : |q * B - A| ≤ 2 * C := by
    calc
      |q * B - A| ≤ q * |B| + |A| := htri
      _ ≤ q * C + C := add_le_add (mul_le_mul_of_nonneg_left hB hq.1) hA
      _ ≤ C + C := add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hq.2 hC) le_rfl
      _ = 2 * C := by ring
  rw [abs_div,abs_of_pos hd0]
  exact ((div_le_div_iff_of_pos_right hd0).mpr hnum).trans
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * C) hl hd)

/-- Assume [`f` is continuous on `((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1)`](hyp:hf); [for every `y ∈ Set.Icc (0 : ℝ) 1`, `(fun t => f (t,y))` is C`1` on `(Set.Icc 0 1)` over `ℝ`](hyp:hx); [`l` is positive](hyp:hl); [`C` is nonnegative](hyp:hC); [for every `t ∈ Set.Icc (0 : ℝ) 1`, for every `y ∈ Set.Icc (0 : ℝ) 1`, `l` is at most `f (t,y)`](hyp:hLower); [for every `t ∈ Set.Icc (0 : ℝ) 1`, for every `y ∈ Set.Icc (0 : ℝ) 1`, `|derivWithin (fun v => f (v,y)) (Set.Icc 0 1) t|` is at most `C`](hyp:hDx); [`q` is positive and `q` is strictly less than `1`](hyp:hq). Then [At each closed-interval treatment, the conditional quantile has the implicit within derivative given by the quantile-level total-mass derivative minus the prefix derivative, divided by density at the quantile, with absolute derivative at most `2 * C / l`](goal). -/
lemma density_quantile_derivative (f : ℝ × ℝ → ℝ)
    (hf : ContinuousOn f ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1))
    (hx : ∀ y ∈ Set.Icc (0 : ℝ) 1, ContDiffOn ℝ 1 (fun t => f (t,y)) (Set.Icc 0 1))
    (l C : ℝ) (hl : 0 < l) (hC : 0 ≤ C)
    (hLower : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, l ≤ f (t,y))
    (hDx : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |derivWithin (fun v => f (v,y)) (Set.Icc 0 1) t| ≤ C)
    (q : ℝ) (hq : 0 < q ∧ q < 1) :
    let γ := fun t => StatLean.HypothesisTesting.quantile
      (fun y => if y < 0 then 0 else if 1 < y then 1 else
        (∫ v in (0 : ℝ)..y, f (t,v)) / (∫ v in (0 : ℝ)..1, f (t,v))) q
    ∀ t0 ∈ Set.Icc (0 : ℝ) 1,
      let A := ∫ y in (0 : ℝ)..γ t0, derivWithin (fun v => f (v,y)) (Set.Icc 0 1) t0
      let B := ∫ y in (0 : ℝ)..1, derivWithin (fun v => f (v,y)) (Set.Icc 0 1) t0
      let d := (q * B - A) / f (t0,γ t0)
      HasDerivWithinAt γ d (Set.Icc 0 1) t0 ∧ |d| ≤ 2 * C / l := by
  let γ := fun t => StatLean.HypothesisTesting.quantile
    (fun y => if y < 0 then 0 else if 1 < y then 1 else
      (∫ v in (0 : ℝ)..y, f (t,v)) / (∫ v in (0 : ℝ)..1, f (t,v))) q
  have hpos := fun t ht y hy => hl.trans_le (hLower t ht y hy)
  have hRoot (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : γ t ∈ Set.Icc (0 : ℝ) 1 ∧
      (∫ y in (0 : ℝ)..γ t, f (t,y)) = q * (∫ y in (0 : ℝ)..1, f (t,y)) := by
    have hc := hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨ht,hy⟩)
    have hh := EqdAnchorComponents.positive_density_quantile_root hc (hpos t ht) q hq
    exact ⟨Set.Ioo_subset_Icc_self hh.1,hh.2.1⟩
  have hL : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      |f (a,y) - f (b,y)| ≤ C * |a - b| := by
    intro y hy a ha b hb
    have hh := Convex.norm_image_sub_le_of_norm_derivWithin_le
      ((hx y hy).differentiableOn (by norm_num))
      (fun t ht => by simpa only [Real.norm_eq_abs] using hDx t ht y hy)
      (convex_Icc (0 : ℝ) 1) hb ha
    simpa only [Real.norm_eq_abs] using hh
  have hAbs := quantile_root_lipschitz f hf l C q hl hC ⟨hq.1.le,hq.2.le⟩ hLower hL γ hRoot
  have hγLip : LipschitzOnWith (⟨2 * C / l,by positivity⟩ : ℝ≥0) γ (Set.Icc (0 : ℝ) 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    rw [Real.dist_eq,Real.dist_eq]
    change |γ a - γ b| ≤ (2 * C / l) * |a - b|
    exact hAbs a ha b hb
  dsimp only
  intro t0 ht0
  have hM := prefix_hasDerivWithinAt f hf hx C hDx t0 ht0 1 (by norm_num)
  have hH := prefix_hasDerivWithinAt f hf hx C hDx t0 ht0 (γ t0) (hRoot t0 ht0).1
  refine ⟨implicit_prefix_hasDerivWithinAt f hf hpos γ q hRoot t0 ht0
    (hγLip.continuousOn t0 ht0) _ _ hM hH,?_⟩
  have hBd (b : ℝ) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
      |∫ y in (0 : ℝ)..b, derivWithin (fun v => f (v,y)) (Set.Icc 0 1) t0| ≤ C := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := b) (C := C) (f := fun y => derivWithin (fun v => f (v,y)) (Set.Icc 0 1) t0)
      (fun y hy => by
        have hy' : y ∈ Set.Icc (0 : ℝ) 1 := ⟨(Set.uIoc_of_le hb.1 ▸ hy).1.le,(Set.uIoc_of_le hb.1 ▸ hy).2.trans hb.2⟩
        simpa only [Real.norm_eq_abs] using hDx t0 ht0 y hy')
    have habs : |b| ≤ 1 := by rw [abs_of_nonneg hb.1]; exact hb.2
    have hh' : |∫ y in (0 : ℝ)..b, derivWithin (fun v => f (v,y)) (Set.Icc 0 1) t0| ≤ C * |b| := by
      simpa only [Real.norm_eq_abs,sub_zero] using hh
    exact hh'.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left habs hC)
  exact quotient_bound _ _ _ C l q hl (hLower t0 ht0 _ (hRoot t0 ht0).1) hC ⟨hq.1.le,hq.2.le⟩
    (hBd _ (hRoot t0 ht0).1) (hBd 1 (by norm_num))

end Papers.GeneralFunctional.EqdImplicitComponents
