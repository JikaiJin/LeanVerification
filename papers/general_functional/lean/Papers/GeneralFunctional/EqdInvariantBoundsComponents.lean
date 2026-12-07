module
public import Papers.GeneralFunctional.EqdInvariantExtensionComponents
public import Mathlib.Topology.Order.ProjIcc
/-!
# Uniform bounds and an integrable invariant EQD direction

Derive uniform bounds for the actual normalized anchor formulas from the
original positive density and derivative budgets. The fixed cutoff and bumps
then give one uniformly bounded extension family. Mass scaling produces a
measurable integrable signed density with finite infinity norm, zero outcome
mass, and the original positive prefix mass.

Treatment projection defines its values outside the physical treatment
interval. It equals the identity throughout the closed interval, including
both endpoints. No treatment regularity or feasible signed path is claimed.
-/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.EqdInvariantBoundsComponents
/-- Assume [`p` is continuous on `(Set.Icc (0 : ℝ) 1)`](hyp:hp); [`a` belongs to `Set.Icc (0 : ℝ) 1`](hyp:ha); [`y` belongs to `Set.Icc (0 : ℝ) 1`](hyp:hy); [for every `z ∈ Set.Icc (0 : ℝ) 1`, `l` is at most `p z`](hyp:hLower). Then [A segment average preserves the pointwise lower bound `l`](goal). -/
lemma segment_average_lower (p : ℝ → ℝ) (a y l : ℝ)
    (hp : ContinuousOn p (Set.Icc (0 : ℝ) 1))
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hLower : ∀ z ∈ Set.Icc (0 : ℝ) 1, l ≤ p z) :
    l ≤ ∫ s in (0 : ℝ)..1, p (a + s * (y-a)) := by
  have hc : ContinuousOn (fun s => p (a+s*(y-a))) (Set.Icc (0 : ℝ) 1) := by
    simpa only [one_mul] using UnivariateAverageComponents.weighted_section_continuous p
      (fun _ : ℝ => (1 : ℝ)) a 0 1 y hp continuousOn_const ha hy
  have hh := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => l) volume 0 1)
    (hc.intervalIntegrable_of_Icc (by norm_num))
    (fun s hs => hLower _ (UnivariateAverageComponents.segment_mem a y s 0 1 ha hy hs))
  simpa using hh
/-- With [membership of `a` in `Icc 0 1`](hyp:ha); [membership of `y` in `Icc 0 1`](hyp:hy); [for every `z ∈ Icc 0 1`, the bound `|g z| ≤ C`](hyp:hBound), [The bound `|∫ (s : ℝ) in 0..1, g (a + s * (y - a))| ≤ C` holds](goal). -/
lemma segment_average_abs (g : ℝ → ℝ) (a y C : ℝ)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hBound : ∀ z ∈ Set.Icc (0 : ℝ) 1, |g z| ≤ C) :
    |∫ s in (0 : ℝ)..1, g (a+s*(y-a))| ≤ C := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun s => g (a+s*(y-a))) (C := C) (fun s hs => by
      have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨by simpa using hs.1.le,by simpa using hs.2⟩
      simpa only [Real.norm_eq_abs] using hBound _ (UnivariateAverageComponents.segment_mem a y s 0 1 ha hy hs'))
  simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one] using hh
/-- With [continuous differentiability of `p` on `(Icc 0 1)`](hyp:hp); [membership of `a` in `Icc 0 1`](hyp:ha); [membership of `y` in `Icc 0 1`](hyp:hy); [strict positivity of `l`](hyp:hl); [for every `z ∈ Icc 0 1`, the bound `l ≤ p z`](hyp:hLower), [The exact identity `Definitions.AlphaInvariantLambda p a y = (∫ (s : ℝ) in 0..1, deriv p (a + s * (y - a))) / ∫ (s : ℝ) in 0..1, p (a + s * (y - a))` holds](goal). -/
lemma lambda_eq_segment_ratio (p : ℝ → ℝ) (a y l : ℝ)
    (hp : ContDiffOn ℝ 1 p (Set.Icc (0 : ℝ) 1))
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hl : 0 < l) (hLower : ∀ z ∈ Set.Icc (0 : ℝ) 1, l ≤ p z) :
    Definitions.AlphaInvariantLambda p a y =
      (∫ s in (0 : ℝ)..1, deriv p (a+s*(y-a))) /
      (∫ s in (0 : ℝ)..1, p (a+s*(y-a))) := by
  by_cases hya : y = a
  · subst y
    simp [Definitions.AlphaInvariantLambda]
  · have hlow := segment_average_lower p a y l hp.continuousOn ha hy hLower
    have hBy := UnivariateAverageComponents.segment_average_rescale p a y hya
    have hAy := UnivariateAverageComponents.segment_average_rescale (deriv p) a y hya
    have hFTC := intervalIntegral.integral_deriv_of_contDiffOn_uIcc
      (hp.mono (Set.uIcc_subset_Icc ha hy))
    rw [hFTC] at hAy
    have hIne : (∫ z in a..y, p z) ≠ 0 := by
      intro hz
      rw [hBy,hz,zero_div] at hlow
      linarith
    rw [Definitions.AlphaInvariantLambda,if_neg hya,hAy,hBy]
    field_simp
/-- Assume [the order of continuous differentiability specified by `ContDiffOn ℝ 1 p (Set.Icc (0 : ℝ) 1)`](hyp:hp), and [membership or inclusion `a ∈ Set.Icc (0 : ℝ) 1`](hyp:ha), and [membership or inclusion `y ∈ Set.Icc (0 : ℝ) 1`](hyp:hy), and [positivity `0 < l`](hyp:hl), and [the quantified bounds and implications `∀ z ∈ Set.Icc (0 : ℝ) 1, l ≤ p z`](hyp:hLower), and [the quantified bounds and implications `∀ z ∈ Set.Icc (0 : ℝ) 1, |deriv p z| ≤ C`](hyp:hBound). Then [The absolute alpha-invariant lambda coefficient is at most C/l](goal).

The conclusion in notation is `|Definitions.AlphaInvariantLambda p a y| ≤ C / l`. -/
lemma lambda_abs_bound (p : ℝ → ℝ) (a y l C : ℝ)
    (hp : ContDiffOn ℝ 1 p (Set.Icc (0 : ℝ) 1))
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hl : 0 < l) (hLower : ∀ z ∈ Set.Icc (0 : ℝ) 1, l ≤ p z)
    (hBound : ∀ z ∈ Set.Icc (0 : ℝ) 1, |deriv p z| ≤ C) :
    |Definitions.AlphaInvariantLambda p a y| ≤ C/l := by
  have hB := segment_average_lower p a y l hp.continuousOn ha hy hLower
  have hA := segment_average_abs (deriv p) a y C ha hy hBound
  have hC : 0 ≤ C := (abs_nonneg _).trans (hBound a ha)
  rw [lambda_eq_segment_ratio p a y l hp ha hy hl hLower,abs_div,abs_of_pos (hl.trans_le hB)]
  exact (div_le_div_of_nonneg_right hA (hl.le.trans hB)).trans
    (div_le_div_of_nonneg_left hC hl hB)
/-- Assume [within the specified set, the tangent directions determine derivatives uniquely at the stated point (`UniqueDiffWithinAt ℝ s x`)](hyp:hs); [`C` is nonnegative](hyp:hC); [`|derivWithin f s x|` is at most `C`](hyp:hb). Then [The ordinary derivative has absolute value at most `C`](goal). -/
lemma deriv_abs_bound_of_within (f : ℝ → ℝ) (s : Set ℝ) (x C : ℝ)
    (hs : UniqueDiffWithinAt ℝ s x) (hC : 0 ≤ C) (hb : |derivWithin f s x| ≤ C) :
    |deriv f x| ≤ C := by
  by_cases hd : DifferentiableAt ℝ f x
  · rw [← hd.hasDerivAt.hasDerivWithinAt.derivWithin hs]
    exact hb
  · rw [deriv_zero_of_not_differentiableAt hd,abs_zero]
    exact hC
/-- Assume [membership `a ∈ Set.Icc 0 1`](hyp:ha); [membership `y ∈ Set.Icc 0 1`](hyp:hy); [nonnegativity of `C`](hyp:hC); [the quantified bounds `∀ z ∈ Set.Icc 0 1, |f z| ≤ C`](hyp:hb). Then [The absolute signed interval integral is bounded by the common envelope constant](goal).

In notation: `|∫ (z : ℝ) in a..y, f z| ≤ C`. -/
lemma signed_integral_abs_bound (f : ℝ → ℝ) (a y C : ℝ)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hC : 0 ≤ C)
    (hb : ∀ z ∈ Set.Icc (0 : ℝ) 1, |f z| ≤ C) :
    |∫ z in a..y, f z| ≤ C := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := y) (C := C)
    (f := f) (fun z hz => by
      have hz' : z ∈ Set.Icc (0 : ℝ) 1 := Set.uIcc_subset_Icc ha hy (Set.uIoc_subset_uIcc hz)
      simpa only [Real.norm_eq_abs] using hb z hz')
  have hlen : |y-a| ≤ 1 := abs_le.mpr ⟨by linarith [ha.2,hy.1],by linarith [hy.2,ha.1]⟩
  have hhReal : |∫ z in a..y, f z| ≤ C * |y-a| := by simpa only [Real.norm_eq_abs] using hh
  exact hhReal.trans ((mul_le_mul_of_nonneg_left hlen hC).trans_eq (mul_one C))
/-- Assume [membership `a ∈ Set.Icc 0 1`](hyp:ha); [membership `y ∈ Set.Icc 0 1`](hyp:hy); [nonnegativity of `K`](hyp:hK); [the quantified bounds `∀ z ∈ Set.Icc 0 1, |Definitions.AlphaInvariantLambda p a z| ≤ K`](hyp:hb). Then [The two alpha-invariant delta components are bounded respectively by exp(K) and K times exp(K)](goal).

In notation: `|(Definitions.AlphaInvariantDelta p a).1 y| ≤ Real.exp K ∧ |(Definitions.AlphaInvariantDelta p a).2 y| ≤ K * Real.exp K`. -/
lemma exp_delta_abs_bound (p : ℝ → ℝ) (a y K : ℝ)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hK : 0 ≤ K)
    (hb : ∀ z ∈ Set.Icc (0 : ℝ) 1, |Definitions.AlphaInvariantLambda p a z| ≤ K) :
    |(Definitions.AlphaInvariantDelta p a).1 y| ≤ Real.exp K ∧
      |(Definitions.AlphaInvariantDelta p a).2 y| ≤ K * Real.exp K := by
  have hI := signed_integral_abs_bound _ a y K ha hy hK hb
  have hD : |(Definitions.AlphaInvariantDelta p a).1 y| ≤ Real.exp K := by
    dsimp only [Definitions.AlphaInvariantDelta]
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans hI)
  refine ⟨hD,?_⟩
  change |Definitions.AlphaInvariantLambda p a y * (Definitions.AlphaInvariantDelta p a).1 y| ≤ _
  rw [abs_mul]
  exact mul_le_mul (hb y hy) hD (abs_nonneg _) hK
/-- Assume [continuity expressed by `ContinuousOn p (Set.Icc (0 : ℝ) 1)`](hyp:hp), and [the quantified bounds and implications `∀ y ∈ Set.Icc (0 : ℝ) 1, l ≤ p y ∧ p y ≤ u`](hyp:hb). Then [The section mass lies between l and u](goal).

The conclusion in notation is `l ≤ ∫ (y : ℝ) in 0..1, p y ∧ ∫ (y : ℝ) in 0..1, p y ≤ u`. -/
lemma section_marginal_bounds (p : ℝ → ℝ) (l u : ℝ)
    (hp : ContinuousOn p (Set.Icc (0 : ℝ) 1))
    (hb : ∀ y ∈ Set.Icc (0 : ℝ) 1, l ≤ p y ∧ p y ≤ u) :
    l ≤ (∫ y in (0 : ℝ)..1, p y) ∧ (∫ y in (0 : ℝ)..1, p y) ≤ u := by
  have hi := hp.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1) (μ := volume)
  constructor
  · have hh := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => l) volume 0 1) hi
      (fun y hy => (hb y hy).1)
    simpa using hh
  · have hh := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hi
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => u) volume 0 1)
      (fun y hy => (hb y hy).2)
    simpa using hh
/-- Assume [the numerical bounds `0 < q ∧ q < 1`](hyp:hq); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p`)](hyp:hp); [the EQD density differentiability requirements (`Assumptions.EqdDensityDifferentiability p`)](hyp:hc); [the EQD density lower and upper bounds (`Assumptions.EqdDensityBounds μX p l u`)](hyp:hb); [the EQD density derivative bounds (`Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂`)](hyp:hd); [existence, continuity, and bounds of the EQD mixed density derivatives (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hmixed). Then [The explicit nonnegative constant K bounds the normalized anchor lambda and gives exp(K) and K exp(K) bounds for its two delta components throughout the physical square](goal).

In notation: `have pa := eqdAnchorDensity μX P l u CX CY₁ CY₂; have K := CY₁ / l / (l / u); 0 ≤ K ∧ ∀ (x : X), ∀ t ∈ Set.Icc 0 1, ∀ y ∈ Set.Icc 0 1, have f := fun y => pa ((x, t), y) / eqdMarginal pa (x, t); have γ := eqdQuantileRaw pa q (x, t); |Definitions.AlphaInvariantLambda f γ y| ≤ K ∧ |(Definitions.AlphaInvariantDelta f γ).1 y| ≤ Real.exp K ∧ |(Definitions.AlphaInvariantDelta f γ).2 y| ≤ K * Real.exp K`. -/
lemma normalized_anchor_formula_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    let K := (CY₁ / l) / (l / u)
    0 ≤ K ∧ ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ y ∈ Set.Icc (0 : ℝ) 1,
      let f := fun y => pa ((x,t),y) / eqdMarginal pa (x,t)
      let γ := eqdQuantileRaw pa q (x,t)
      |Definitions.AlphaInvariantLambda f γ y| ≤ K ∧
      |(Definitions.AlphaInvariantDelta f γ).1 y| ≤ Real.exp K ∧
      |(Definitions.AlphaInvariantDelta f γ).2 y| ≤ K * Real.exp K := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  let K := (CY₁/l)/(l/u)
  have hK : 0 ≤ K := le_of_lt (div_pos (div_pos hd.2.1 hb.1) (div_pos hb.1 hb.2.1))
  refine ⟨hK,?_⟩
  obtain ⟨hs,_hcpa,_hmpa,hB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  obtain ⟨r,hr,_hsmall,hBand⟩ := EqdInvariantMeasurableComponents.anchor_quantile_common_band
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  intro x t ht
  let f : ℝ → ℝ := fun y => pa ((x,t),y) / eqdMarginal pa (x,t)
  let γ := eqdQuantileRaw pa q (x,t)
  have hf := EqdInvariantMeasurableComponents.normalized_anchor_sections
    μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed x t ht
  have hmarg : l ≤ eqdMarginal pa (x,t) ∧ eqdMarginal pa (x,t) ≤ u :=
    section_marginal_bounds _ l u ((hs x).2.1 t ht).continuousOn (hB x t · ht ·)
  have hmpos : 0 < eqdMarginal pa (x,t) := hb.1.trans_le hmarg.1
  have hγ01 : γ ∈ Set.Icc (0 : ℝ) 1 := by
    have hh := hBand x t ht
    constructor <;> linarith [hh.1,hh.2]
  have hder (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) : |deriv f y| ≤ CY₁/l := by
    have hwithin : |derivWithin (fun v => pa ((x,t),v)) (Set.Icc (0 : ℝ) 1) y| ≤ CY₁ := by
      have hh := ((hs x).2.2 t ht y hy).2.2.2.1
      simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hh
    have hraw := deriv_abs_bound_of_within (fun v => pa ((x,t),v)) (Set.Icc (0 : ℝ) 1)
      y CY₁ (uniqueDiffOn_Icc_zero_one y hy) hd.2.1.le hwithin
    dsimp only [f]
    rw [deriv_div_const,abs_div,abs_of_pos hmpos]
    exact (div_le_div_of_nonneg_right hraw hmpos.le).trans
      (div_le_div_of_nonneg_left hd.2.1.le hb.1 hmarg.1)
  have hlam (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) : |Definitions.AlphaInvariantLambda f γ y| ≤ K :=
    lambda_abs_bound f γ y (l/u) (CY₁/l) (hf.2.1.of_le (by norm_num)) hγ01 hy
      (div_pos hb.1 hb.2.1) hf.2.2 hder
  intro y hy
  exact ⟨hlam y hy,exp_delta_abs_bound f γ y K hγ01 hy hK hlam⟩
/-- With [nonnegativity of `M`](hyp:hM); [for every `(y : ℝ)`, nonnegativity of `χ y` and the bound `χ y ≤ 1`](hyp:hχ); [inclusion of `tsupport χ` in `Ioo 0 1`](hyp:hs); [for every `y ∈ Icc 0 1`, the bound `|d y| ≤ M`](hyp:hd), [The bound `|χ y * d y| ≤ M` holds](goal). -/
lemma cutoff_abs_bound (χ d : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hχ : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1) (hs : tsupport χ ⊆ Set.Ioo (0 : ℝ) 1)
    (hd : ∀ y ∈ Set.Icc (0 : ℝ) 1, |d y| ≤ M) : ∀ y, |χ y * d y| ≤ M := by
  intro y
  by_cases hz : χ y = 0
  · simpa only [hz,zero_mul,abs_zero] using hM
  · have hy : y ∈ Set.Ioo (0 : ℝ) 1 := hs (subset_closure (Function.mem_support.mpr hz))
    rw [abs_mul,abs_of_nonneg (hχ y).1]
    exact (mul_le_mul (hχ y).2 (hd y (Set.Ioo_subset_Icc_self hy)) (abs_nonneg _) (by norm_num)).trans_eq (one_mul M)
/-- Assume [`rl` belongs to `Set.Icc (0 : ℝ) 1`](hyp:hrl); [`M` is nonnegative](hyp:hM); [`|dLeft|` is at most `D`](hyp:hd); [for every `y`, `|e y|` is at most `M`](hyp:he); [for every `y`, `|ηL y|` is at most `L`](hyp:hL); [for every `y`, `|ηR y|` is at most `R`](hyp:hR). Then [The moment-corrected extension has absolute value at most `M + (D + M) * L + (M + (D + M)) * R`](goal). -/
lemma momentCorrection_abs_bound (e ηL ηR : ℝ → ℝ) (dLeft rl D M L R : ℝ)
    (hrl : rl ∈ Set.Icc (0 : ℝ) 1) (hM : 0 ≤ M)
    (hd : |dLeft| ≤ D) (he : ∀ y, |e y| ≤ M)
    (hL : ∀ y, |ηL y| ≤ L) (hR : ∀ y, |ηR y| ≤ R) :
    ∀ y, |EqdInvariantExtensionComponents.momentCorrection e dLeft rl ηL ηR y| ≤
      M + (D+M)*L + (M+(D+M))*R := by
  let a := dLeft - ∫ y in (0 : ℝ)..rl, e y
  let b := -(∫ y in (0 : ℝ)..1, e y) - a
  have hIl := signed_integral_abs_bound e 0 rl M (by norm_num) hrl hM (fun y _hy => he y)
  have hI1 := signed_integral_abs_bound e 0 1 M (by norm_num) (by norm_num) hM (fun y _hy => he y)
  have ha : |a| ≤ D+M := (abs_sub _ _).trans (add_le_add hd hIl)
  have hb : |b| ≤ M+(D+M) := by
    change |-(∫ y in (0 : ℝ)..1, e y) - a| ≤ _
    exact (abs_sub _ _).trans (add_le_add (by simpa only [abs_neg] using hI1) ha)
  intro y
  change |e y + a*ηL y + b*ηR y| ≤ _
  calc
    _ ≤ |e y + a*ηL y| + |b*ηR y| := abs_add_le _ _
    _ ≤ (|e y| + |a*ηL y|) + |b*ηR y| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ M+(D+M)*L+(M+(D+M))*R := by
      rw [abs_mul,abs_mul]
      exact add_le_add (add_le_add (he y) (mul_le_mul ha (hL y) (abs_nonneg _) ((abs_nonneg _).trans ha)))
        (mul_le_mul hb (hR y) (abs_nonneg _) ((abs_nonneg _).trans hb))
open EqdInvariantExtensionComponents
/-- Assume [measurability of `p`](hyp:hp), and [membership or inclusion `q ∈ Set.Ioo (0 : ℝ) 1`](hyp:hq), and [positivity `0 < r`](hyp:hr), and [the quantitative bound `r ≤ 1 / 16`](hyp:hsmall), and [the quantified identities and implications `∀ z, Assumptions.AlphaInvariantDensity (fun y => p (z,y)) lp`](hyp:hDensity), and [measurability of `γ`](hyp:hγ), and [the quantified identities and implications `∀ z, Definitions.UnivariateQuantile (fun y => p (z,y)) q (hDensity z).1 hq = γ z`](hyp:hγEq), and [the quantified membership and closure requirements `∀ z, γ z ∈ Set.Icc (4 * r) (1 - 4 * r)`](hyp:hBand), and [nonnegativity `0 ≤ B`](hyp:hB), and [nonnegativity `0 ≤ M`](hyp:hM), and [the quantified bounds and implications `∀ z y, y ∈ Set.Icc (0 : ℝ) 1 → |(Definitions.AlphaInvariantDelta (fun y => p (z,y)) (γ z)).1 y| ≤ B ∧ |(Definitions.AlphaInvariantDelta (fun y => p (z,y)) (γ z)).2 y| ≤ M`](hyp:hFormula). Then [There is a jointly measurable uniformly bounded extension family satisfying the alpha-invariant extension property and having prefix integral one at every selected quantile](goal).

The conclusion in notation is `∃ C, 0 ≤ C ∧ ∃ bar, Measurable bar ∧ ∀ (z : E), Assumptions.AlphaInvariantExtension (fun y => p (z, y)) (fun y => bar (z, y)) (γ z) (2 * r) (1 - 2 * r) ∧ ∫ (y : ℝ) in 0..γ z, bar (z, y) = 1 ∧ ∀ (y : ℝ), |bar (z, y)| ≤ C`. -/
lemma bounded_measurable_extension_family {E : Type*} [MeasurableSpace E]
    (p : E × ℝ → ℝ) (hp : Measurable p) (q lp r : ℝ)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hr : 0 < r) (hsmall : r ≤ 1 / 16)
    (hDensity : ∀ z, Assumptions.AlphaInvariantDensity (fun y => p (z,y)) lp)
    (γ : E → ℝ) (hγ : Measurable γ)
    (hγEq : ∀ z, Definitions.UnivariateQuantile (fun y => p (z,y)) q (hDensity z).1 hq = γ z)
    (hBand : ∀ z, γ z ∈ Set.Icc (4 * r) (1 - 4 * r))
    (B M : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hFormula : ∀ z y, y ∈ Set.Icc (0 : ℝ) 1 →
      |(Definitions.AlphaInvariantDelta (fun y => p (z,y)) (γ z)).1 y| ≤ B ∧
      |(Definitions.AlphaInvariantDelta (fun y => p (z,y)) (γ z)).2 y| ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ bar : E × ℝ → ℝ, Measurable bar ∧ ∀ z,
      Assumptions.AlphaInvariantExtension (fun y => p (z,y)) (fun y => bar (z,y))
        (γ z) (2 * r) (1 - 2 * r) ∧
      (∫ y in (0 : ℝ)..γ z, bar (z,y)) = 1 ∧ ∀ y, |bar (z,y)| ≤ C := by
  obtain ⟨χ,hχ,_hχcomp,hχrange,hχone,hχsupp⟩ := fixed_cutoff r hr hsmall
  obtain ⟨ηL,ηR,hL,hR,hLcomp,hRcomp,_hsL,_hsR,hL1,hR1,hLl,hRl,hzero⟩ := fixed_bumps r hr hsmall
  let D := fun z y => (Definitions.AlphaInvariantDelta (fun y => p (z,y)) (γ z)).1 y
  let d := fun z y => (Definitions.AlphaInvariantDelta (fun y => p (z,y)) (γ z)).2 y
  have hBand' (z : E) : γ z ∈ Set.Icc r (1 - r) := by
    have hh := hBand z
    constructor <;> linarith [hh.1,hh.2]
  have hMeas := EqdInvariantMeasurableComponents.measurable_exp_delta p hp γ hγ
    (fun z => (hDensity z).2.1) r (1-r) hr (by linarith) hBand'
  have hC (z : E) : ContDiffOn ℝ 2 (d z) (Set.Icc (r / 2) (1 - r / 2)) := by
    have hbr : Assumptions.AlphaInvariantInterval (r / 2) (γ z) (1 - r / 2) := by
      have hh := hBand z
      exact ⟨by positivity,by linarith [hh.1],by linarith [hh.2],by linarith⟩
    have hlam := alphaInvariantLambda_contDiffOn (fun y => p (z,y)) q lp (r/2) (1-r/2)
      (hDensity z) hq (by rwa [hγEq z])
    rw [hγEq z] at hlam
    exact (exp_primitive_C2 _ (γ z) (r/2) (1-r/2) (by linarith) ⟨hbr.2.1.le,hbr.2.2.1.le⟩ hlam).2
  let e : E × ℝ → ℝ := fun z => χ z.2 * d z.1 z.2
  have heC (z : E) : ContDiff ℝ 2 (fun y => e (z,y)) :=
    cutoff_C2 χ (d z) (r/2) (1-r/2) hχ (hC z) hχsupp
  have heMeas : Measurable e := (hχ.continuous.measurable.comp measurable_snd).mul hMeas.2
  have hLeftMeas : Measurable (fun z => D z (2*r)) :=
    hMeas.1.comp (measurable_id.prodMk measurable_const)
  let bar : E × ℝ → ℝ := fun z => momentCorrection (fun y => e (z.1,y)) (D z.1 (2*r)) (2*r) ηL ηR z.2
  obtain ⟨L,hLbound⟩ := hLcomp.exists_bound_of_continuous hL.continuous
  obtain ⟨R,hRbound⟩ := hRcomp.exists_bound_of_continuous hR.continuous
  have hLnonneg : 0 ≤ L := (norm_nonneg (ηL 0)).trans (hLbound 0)
  have hRnonneg : 0 ≤ R := (norm_nonneg (ηR 0)).trans (hRbound 0)
  let C := M+(B+M)*L+(M+(B+M))*R
  have heBound (z : E) : ∀ y, |e (z,y)| ≤ M := by
    apply cutoff_abs_bound χ (d z) M hM hχrange
    · intro y hy
      have hh := hχsupp hy
      exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
    · exact fun y hy => (hFormula z y hy).2
  have hbarBound (z : E) : ∀ y, |bar (z,y)| ≤ C :=
    momentCorrection_abs_bound _ ηL ηR (D z (2*r)) (2*r) B M L R
      (by constructor <;> linarith) hM
      (hFormula z (2*r) (by constructor <;> linarith)).1 (heBound z)
      (fun y => by simpa only [Real.norm_eq_abs] using hLbound y)
      (fun y => by simpa only [Real.norm_eq_abs] using hRbound y)
  refine ⟨C,by dsimp only [C]; positivity,bar,measurable_momentCorrection e heMeas _ hLeftMeas (2*r)
    ηL ηR hL.continuous.measurable hR.continuous.measurable,?_⟩
  intro z
  have hbarC : ContDiffOn ℝ 2 (fun y => bar (z,y)) (Set.Icc (0 : ℝ) 1) :=
    momentCorrection_C2 (fun y => e (z,y)) ηL ηR (D z (2*r)) (2*r)
      (heC z).contDiffOn hL.contDiffOn hR.contDiffOn
  have hmom := momentCorrection_moments (fun y => e (z,y)) ηL ηR (D z (2*r)) (2*r)
    (by constructor <;> linarith) (heC z).continuous.continuousOn.integrableOn_Icc
    hL.continuous.continuousOn.integrableOn_Icc hR.continuous.continuousOn.integrableOn_Icc hL1 hR1 hLl hRl
  have hmatch : ∀ y ∈ Set.Icc (2*r) (1-2*r), bar (z,y) = d z y := by
    intro y hy
    change momentCorrection _ _ _ _ _ y = _
    rw [momentCorrection_matches _ ηL ηR _ _ _ hzero y hy]
    change χ y * d z y = d z y
    rw [hχone y hy,one_mul]
  have hbr : Assumptions.AlphaInvariantInterval (2*r) (γ z) (1-2*r) := by
    have hh := hBand z
    exact ⟨by positivity,by linarith [hh.1],by linarith [hh.2],by linarith⟩
  have hder := alphaInvariantDelta_hasDerivWithinAt (fun y => p (z,y)) q lp (2*r) (1-2*r)
    (hDensity z) hq (by rwa [hγEq z])
  rw [hγEq z] at hder
  have hpref := UnivariateInvariantComponents.matching_extension_integral (D z) (d z) (fun y => bar (z,y))
    (2*r) (1-2*r) (by positivity) (by linarith) (by linarith) hder hbarC.continuousOn hmatch hmom.1
    (γ z) ⟨hbr.2.1.le,hbr.2.2.1.le⟩
  refine ⟨⟨hbarC,hmatch,hmom⟩,?_,hbarBound z⟩
  exact hpref.trans (by simp [D,Definitions.AlphaInvariantDelta])

/-- Assume [the numerical bounds `0 < q ∧ q < 1`](hyp:hq); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p`)](hyp:hp); [the EQD density differentiability requirements (`Assumptions.EqdDensityDifferentiability p`)](hyp:hc); [the EQD density lower and upper bounds (`Assumptions.EqdDensityBounds μX p l u`)](hyp:hb); [the EQD density derivative bounds (`Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂`)](hyp:hd); [existence, continuity, and bounds of the EQD mixed density derivatives (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hmixed). Then [There is a positive interior margin at most one sixteenth and a jointly measurable uniformly bounded family of alpha-invariant extensions whose prefix integral at the original quantile is one](goal).

In notation: `have pa := eqdAnchorDensity μX P l u CX CY₁ CY₂; ∃ r, 0 < r ∧ r ≤ 1 / 16 ∧ ∃ C, 0 ≤ C ∧ ∃ bar, Measurable bar ∧ ∀ (z : X × ↑(Set.Icc 0 1)), Assumptions.AlphaInvariantExtension (fun y => pa ((z.1, ↑z.2), y) / eqdMarginal pa (z.1, ↑z.2)) (fun y => bar (z, y)) (eqdQuantileRaw pa q (z.1, ↑z.2)) (2 * r) (1 - 2 * r) ∧ ∫ (y : ℝ) in 0..eqdQuantileRaw pa q (z.1, ↑z.2), bar (z, y) = 1 ∧ ∀ (y : ℝ), |bar (z, y)| ≤ C`. -/
lemma bounded_measurable_anchor_extension {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 16 ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∃ bar : (X × Set.Icc (0 : ℝ) 1) × ℝ → ℝ, Measurable bar ∧
        ∀ z : X × Set.Icc (0 : ℝ) 1,
          Assumptions.AlphaInvariantExtension
            (fun y => pa ((z.1,z.2),y) / eqdMarginal pa (z.1,z.2))
            (fun y => bar (z,y)) (eqdQuantileRaw pa q (z.1,z.2)) (2*r) (1-2*r) ∧
          (∫ y in (0 : ℝ)..eqdQuantileRaw pa q (z.1,z.2), bar (z,y)) = 1 ∧
          ∀ y, |bar (z,y)| ≤ C := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  let f : (X × Set.Icc (0 : ℝ) 1) × ℝ → ℝ :=
    fun z => pa ((z.1.1,z.1.2),z.2) / eqdMarginal pa (z.1.1,z.1.2)
  let γ : X × Set.Icc (0 : ℝ) 1 → ℝ := fun z => eqdQuantileRaw pa q (z.1,z.2)
  have hf : Measurable f := EqdInvariantMeasurableComponents.measurable_normalized_anchor
    μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  have hγ : Measurable γ := EqdInvariantMeasurableComponents.measurable_anchor_quantile
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  have hDensity (z : X × Set.Icc (0 : ℝ) 1) :
      Assumptions.AlphaInvariantDensity (fun y => f (z,y)) (l/u) := by
    have hh := EqdInvariantMeasurableComponents.normalized_anchor_sections
      μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed z.1 z.2 z.2.property
    exact ⟨hh.1,hh.2.1,div_pos hb.1 hb.2.1,hh.2.2⟩
  have hγEq (z : X × Set.Icc (0 : ℝ) 1) :
      Definitions.UnivariateQuantile (fun y => f (z,y)) q (hDensity z).1 hq = γ z :=
    EqdInvariantMeasurableComponents.normalized_quantile_eq pa (z.1,z.2) q (hDensity z).1 hq
  obtain ⟨r,hr,hsmall,hBand⟩ := EqdInvariantMeasurableComponents.anchor_quantile_common_band
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  refine ⟨r,hr,hsmall,?_⟩
  let K := (CY₁/l)/(l/u)
  have hBounds := normalized_anchor_formula_bounds μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  exact bounded_measurable_extension_family f hf q (l/u) r hq hr hsmall hDensity γ hγ hγEq
    (fun z => hBand z.1 z.2 z.2.property) (Real.exp K) (K*Real.exp K)
    (Real.exp_pos K).le (mul_nonneg hBounds.1 (Real.exp_pos K).le)
    (fun z y hy => (hBounds.2 z.1 z.2 z.2.property y hy).2)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint anchor_integrable_direction in EqdInvariantBoundsComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [`q` is positive and `q` is strictly less than `1`](hyp:hq); [`p` represents the density of `P` relative to `((μX.prod intervalReference).prod intervalReference)`](hyp:hp); [`p` has two genuine treatment derivatives and one genuine outcome derivative within the closed unit intervals](hyp:hc); [the positive constants `l u` bound `p` almost everywhere under the product reference based on `μX`](hyp:hb); [the positive budgets `CX CY₁ CY₂` bound the treatment, first outcome, and second outcome derivatives of `p` almost everywhere under the reference based on `μX`](hyp:hd); [`p` has the specified mixed treatment orders zero to one and outcome orders zero to three, with continuous uniformly bounded mixed sections and the required genuine within derivatives](hyp:hmixed). Then [There is a measurable integrable uniformly essentially bounded density representing a signed direction with C2 outcome sections, zero outcome mass on every physical section, and prefix integral at the anchor quantile equal to the positive anchor marginal](goal). -/
lemma anchor_integrable_direction {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∃ H : SignedMeasure ((X × ℝ) × ℝ), ∃ h : (X × ℝ) × ℝ → ℝ,
      Measurable h ∧ Integrable h ((μX.prod intervalReference).prod intervalReference) ∧
      ((μX.prod intervalReference).prod intervalReference).withDensityᵥ h = H ∧
      eLpNorm h ⊤ ((μX.prod intervalReference).prod intervalReference) < ⊤ ∧
      (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
        ContDiffOn ℝ 2 (fun y => h ((x,t),y)) (Set.Icc 0 1) ∧
        (∫ y in (0 : ℝ)..1, h ((x,t),y)) = 0) ∧
      (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
        (∫ y in (0 : ℝ)..eqdQuantileRaw pa q (x,t), h ((x,t),y)) = eqdMarginal pa (x,t) ∧
        0 < eqdMarginal pa (x,t)) := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  let ν := (μX.prod intervalReference).prod intervalReference
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference]; infer_instance
  obtain ⟨r,_hr,_hsmall,C,hC,bar,hbar,hExt⟩ := bounded_measurable_anchor_extension
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  obtain ⟨hs,_hcpa,_hmpa,hB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  have hpa := eqdAnchorDensity_represents μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  have hmarg : Measurable (eqdMarginal pa) :=
    WeakIntervalComponents.measurable_interval_integral pa hpa.1 (fun _ => 0) (fun _ => 1)
      measurable_const measurable_const (fun _ => by norm_num)
  let clamp : ℝ → Set.Icc (0 : ℝ) 1 := Set.projIcc 0 1 (by norm_num)
  have hclamp : Measurable clamp := continuous_projIcc.measurable
  let zmap : X × ℝ → X × Set.Icc (0 : ℝ) 1 := fun z => (z.1,clamp z.2)
  have hzmap : Measurable zmap := measurable_fst.prodMk (hclamp.comp measurable_snd)
  let rawmap : X × ℝ → X × ℝ := fun z => (z.1,clamp z.2)
  have hrawmap : Measurable rawmap := measurable_fst.prodMk ((measurable_subtype_coe.comp hclamp).comp measurable_snd)
  let h : (X × ℝ) × ℝ → ℝ := fun o => eqdMarginal pa (rawmap o.1) * bar (zmap o.1,o.2)
  have hmeas : Measurable h := ((hmarg.comp hrawmap).comp measurable_fst).mul
    (hbar.comp ((hzmap.comp measurable_fst).prodMk measurable_snd))
  have hmBounds (z : X × ℝ) : l ≤ eqdMarginal pa (rawmap z) ∧ eqdMarginal pa (rawmap z) ≤ u :=
    section_marginal_bounds _ l u ((hs z.1).2.1 (clamp z.2) (clamp z.2).property).continuousOn
      (hB z.1 (clamp z.2) · (clamp z.2).property ·)
  have hbound (o : (X × ℝ) × ℝ) : |h o| ≤ u*C := by
    dsimp only [h]
    rw [abs_mul,abs_of_pos (hb.1.trans_le (hmBounds o.1).1)]
    exact mul_le_mul (hmBounds o.1).2 ((hExt (zmap o.1)).2.2 o.2) (abs_nonneg _) hb.2.1.le
  have hint : Integrable h ν := (integrable_const (u*C)).mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun o => by simpa only [Real.norm_eq_abs] using hbound o))
  have hnorm : eLpNorm h ⊤ ν ≤ ENNReal.ofReal (u*C) := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall
      (fun o => by simpa only [Real.norm_eq_abs] using hbound o))
  have hOn (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      (fun y => h ((x,t),y)) = (fun y => eqdMarginal pa (x,t) * bar ((x,⟨t,ht⟩),y)) := by
    funext y
    simp only [h,rawmap,zmap,clamp,Set.projIcc_of_mem _ ht]
  refine ⟨ν.withDensityᵥ h,h,hmeas,hint,rfl,hnorm.trans_lt ENNReal.ofReal_lt_top,?_,?_⟩
  · intro x t ht
    rw [hOn x t ht]
    have hext := hExt (x,⟨t,ht⟩)
    refine ⟨contDiffOn_const.mul hext.1.1,?_⟩
    rw [intervalIntegral.integral_const_mul,hext.1.2.2.2,mul_zero]
  · intro x t ht
    rw [hOn x t ht]
    have hext := hExt (x,⟨t,ht⟩)
    refine ⟨?_,?_⟩
    · rw [intervalIntegral.integral_const_mul,hext.2.1,mul_one]
    · have hbnd := section_marginal_bounds _ l u ((hs x).2.1 t ht).continuousOn (hB x t · ht ·)
      exact hb.1.trans_le hbnd.1
end Papers.GeneralFunctional.EqdInvariantBoundsComponents
