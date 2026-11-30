module
public import Papers.GeneralFunctional.EqdInvariantMeasurableComponents
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
/-!
# A common measurable extension for the invariant EQD direction

Construct a fixed cutoff and two normalized bumps, then correct both integral
moments in one family. All outcome regularity comes from the original C3
normalized density. The final lemma applies the construction to the actual
selected anchor with the original source hypotheses.

This module does not establish uniform derivative bounds, treatment regularity,
or the admissible signed path required by T24.
-/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.EqdInvariantExtensionComponents
/-- Assume [positivity of `r`](hyp:hr); [the numerical bounds `r ≤ 1 / 16`](hyp:hsmall). Then [There is a twice continuously differentiable compactly supported cutoff between zero and one, equal to one on the interior plateau, with support inside the specified larger interior interval](goal).

In notation: `∃ χ, ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧ (∀ (y : ℝ), 0 ≤ χ y ∧ χ y ≤ 1) ∧ (∀ y ∈ Set.Icc (2 * r) (1 - 2 * r), χ y = 1) ∧ tsupport χ ⊆ Set.Ioo (r / 2) (1 - r / 2)`. -/
lemma fixed_cutoff (r : ℝ) (hr : 0 < r) (hsmall : r ≤ 1 / 16) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧
      (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
      (∀ y ∈ Set.Icc (2 * r) (1 - 2 * r), χ y = 1) ∧
      tsupport χ ⊆ Set.Ioo (r / 2) (1 - r / 2) := by
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2 - 2 * r,1 / 2 - r,by linarith,by linarith⟩
  refine ⟨b,b.contDiff,b.hasCompactSupport,fun _ => ⟨b.nonneg,b.le_one⟩,?_,?_⟩
  · intro y hy
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq]
    change |y - 1 / 2| ≤ 1 / 2 - 2 * r
    exact abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
  · intro y hy
    rw [b.tsupport_eq,Metric.mem_closedBall,Real.dist_eq] at hy
    change |y - 1 / 2| ≤ 1 / 2 - r at hy
    have hh := abs_le.mp hy
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
/-- Assume [`r` is positive](hyp:hr); [`r` is at most `1 / 16`](hyp:hsmall). Then [There are compactly supported C2 left and right endpoint bumps, each with total integral one, with the stated left-prefix masses and both vanishing on the central interval](goal). -/
lemma fixed_bumps (r : ℝ) (hr : 0 < r) (hsmall : r ≤ 1 / 16) :
    ∃ ηL ηR : ℝ → ℝ, ContDiff ℝ 2 ηL ∧ ContDiff ℝ 2 ηR ∧
      HasCompactSupport ηL ∧ HasCompactSupport ηR ∧
      Function.support ηL ⊆ Set.Ioo (0 : ℝ) r ∧ Function.support ηR ⊆ Set.Ioo (1 - r) 1 ∧
      (∫ y in (0 : ℝ)..1, ηL y) = 1 ∧ (∫ y in (0 : ℝ)..1, ηR y) = 1 ∧
      (∫ y in (0 : ℝ)..2 * r, ηL y) = 1 ∧ (∫ y in (0 : ℝ)..2 * r, ηR y) = 0 ∧
      ∀ y ∈ Set.Icc (2 * r) (1 - 2 * r), ηL y = 0 ∧ ηR y = 0 := by
  let bL : ContDiffBump (r / 2) := ⟨r / 8,r / 4,by positivity,by linarith⟩
  let bR : ContDiffBump (1 - r / 2) := ⟨r / 8,r / 4,by positivity,by linarith⟩
  let ηL := bL.normed volume
  let ηR := bR.normed volume
  have hsL : Function.support ηL ⊆ Set.Ioo (0 : ℝ) r := by
    intro y hy
    rw [bL.support_normed_eq,Metric.mem_ball,Real.dist_eq] at hy
    change |y - r / 2| < r / 4 at hy
    have hh := abs_lt.mp hy
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  have hsR : Function.support ηR ⊆ Set.Ioo (1 - r) 1 := by
    intro y hy
    rw [bR.support_normed_eq,Metric.mem_ball,Real.dist_eq] at hy
    change |y - (1 - r / 2)| < r / 4 at hy
    have hh := abs_lt.mp hy
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  have hRzero (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) (2 * r)) : ηR y = 0 := by
    apply Function.notMem_support.mp
    intro h
    have hh := hsR h
    linarith [hy.2,hh.1]
  refine ⟨ηL,ηR,bL.contDiff_normed,bR.contDiff_normed,bL.hasCompactSupport_normed,bR.hasCompactSupport_normed,
    hsL,hsR,?_,?_,?_,?_,?_⟩
  · rw [intervalIntegral.integral_eq_integral_of_support_subset (fun y hy => ⟨(hsL hy).1,by linarith [(hsL hy).2]⟩)]
    exact bL.integral_normed
  · rw [intervalIntegral.integral_eq_integral_of_support_subset (fun y hy => ⟨by linarith [(hsR hy).1],(hsR hy).2.le⟩)]
    exact bR.integral_normed
  · rw [intervalIntegral.integral_eq_integral_of_support_subset (fun y hy => ⟨(hsL hy).1,by linarith [(hsL hy).2]⟩)]
    exact bL.integral_normed
  · calc
      (∫ y in (0 : ℝ)..2 * r, ηR y) = ∫ _y in (0 : ℝ)..2 * r, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro y hy
        apply hRzero
        simpa only [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * r)] using hy
      _ = 0 := intervalIntegral.integral_zero
  · intro y hy
    constructor
    · apply Function.notMem_support.mp
      intro h
      have hh := hsL h
      linarith [hy.1,hh.2]
    · apply Function.notMem_support.mp
      intro h
      have hh := hsR h
      linarith [hy.2,hh.1]
/-- For [the function `e` with type `ℝ → ℝ`](hyp:e), and [the scalar inputs `dLeft, rl`](hyp:dLeft,rl), and [the scalar inputs `ηL, ηR`](hyp:ηL,ηR), and [the scalar `y`](hyp:y), [Correct the function by adding a left basis function with coefficient dLeft minus its prefix mass, and a right basis function with coefficient minus its total mass minus the left coefficient](goal). -/
noncomputable def momentCorrection (e : ℝ → ℝ) (dLeft rl : ℝ) (ηL ηR : ℝ → ℝ) (y : ℝ) : ℝ :=
  let a := dLeft - ∫ z in (0 : ℝ)..rl, e z
  let b := -(∫ z in (0 : ℝ)..1, e z) - a
  e y + a * ηL y + b * ηR y
/-- Assume [integrability expressed by `IntervalIntegrable e volume l u`](hyp:he), and [integrability expressed by `IntervalIntegrable ηL volume l u`](hyp:hL), and [integrability expressed by `IntervalIntegrable ηR volume l u`](hyp:hR). Then [Integration is linear in the base function and the two scalar-weighted correction functions](goal).

The conclusion in notation is `∫ (y : ℝ) in l..u, e y + a * ηL y + b * ηR y = ((∫ (y : ℝ) in l..u, e y) + a * ∫ (y : ℝ) in l..u, ηL y) + b * ∫ (y : ℝ) in l..u, ηR y`. -/
lemma integral_three_linear (e ηL ηR : ℝ → ℝ) (a b l u : ℝ)
    (he : IntervalIntegrable e volume l u) (hL : IntervalIntegrable ηL volume l u)
    (hR : IntervalIntegrable ηR volume l u) :
    (∫ y in l..u, e y + a * ηL y + b * ηR y) =
      (∫ y in l..u, e y) + a * (∫ y in l..u, ηL y) + b * (∫ y in l..u, ηR y) := by
  rw [intervalIntegral.integral_add (he.add (hL.const_mul a)) (hR.const_mul b),
    intervalIntegral.integral_add he (hL.const_mul a),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
/-- Assume [membership `rl ∈ Set.Icc 0 1`](hyp:hrl); [absolute integrability on the indicated set (`IntegrableOn e (Set.Icc 0 1) volume`)](hyp:he); [absolute integrability on the indicated set (`IntegrableOn ηL (Set.Icc 0 1) volume`)](hyp:hL); [absolute integrability on the indicated set (`IntegrableOn ηR (Set.Icc 0 1) volume`)](hyp:hR); [the equality `∫ (y : ℝ) in 0..1, ηL y = 1`](hyp:hL1); [the equality `∫ (y : ℝ) in 0..1, ηR y = 1`](hyp:hR1); [the equality `∫ (y : ℝ) in 0..rl, ηL y = 1`](hyp:hLl); [the equality `∫ (y : ℝ) in 0..rl, ηR y = 0`](hyp:hRl). Then [The moment-corrected extension has the specified left-prefix integral and zero full-interval integral](goal).

In notation: `∫ (y : ℝ) in 0..rl, EqdInvariantExtensionComponents.momentCorrection e dLeft rl ηL ηR y = dLeft ∧ ∫ (y : ℝ) in 0..1, EqdInvariantExtensionComponents.momentCorrection e dLeft rl ηL ηR y = 0`. -/
lemma momentCorrection_moments (e ηL ηR : ℝ → ℝ) (dLeft rl : ℝ)
    (hrl : rl ∈ Set.Icc (0 : ℝ) 1)
    (he : IntegrableOn e (Set.Icc (0 : ℝ) 1) volume)
    (hL : IntegrableOn ηL (Set.Icc (0 : ℝ) 1) volume)
    (hR : IntegrableOn ηR (Set.Icc (0 : ℝ) 1) volume)
    (hL1 : (∫ y in (0 : ℝ)..1, ηL y) = 1) (hR1 : (∫ y in (0 : ℝ)..1, ηR y) = 1)
    (hLl : (∫ y in (0 : ℝ)..rl, ηL y) = 1) (hRl : (∫ y in (0 : ℝ)..rl, ηR y) = 0) :
    (∫ y in (0 : ℝ)..rl, momentCorrection e dLeft rl ηL ηR y) = dLeft ∧
      (∫ y in (0 : ℝ)..1, momentCorrection e dLeft rl ηL ηR y) = 0 := by
  let a := dLeft - ∫ y in (0 : ℝ)..rl, e y
  let b := -(∫ y in (0 : ℝ)..1, e y) - a
  have hi (g : ℝ → ℝ) (hg : IntegrableOn g (Set.Icc (0 : ℝ) 1) volume)
      (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : IntervalIntegrable g volume (0 : ℝ) s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr (hg.mono_set (Set.Icc_subset_Icc le_rfl hs.2))
  have hEq : momentCorrection e dLeft rl ηL ηR = (fun y => e y + a * ηL y + b * ηR y) := rfl
  rw [hEq]
  constructor
  · rw [integral_three_linear e ηL ηR a b 0 rl (hi e he rl hrl) (hi ηL hL rl hrl) (hi ηR hR rl hrl),hLl,hRl]
    dsimp only [a,b]
    ring
  · rw [integral_three_linear e ηL ηR a b 0 1 (hi e he 1 (by norm_num))
      (hi ηL hL 1 (by norm_num)) (hi ηR hR 1 (by norm_num)),hL1,hR1]
    dsimp only [a,b]
    ring
/-- Assume [for every `y ∈ s`, `ηL y` equals `0` and `ηR y` equals `0`](hyp:hzero). Then [The moment-corrected extension agrees with the original extension at the specified point](goal). -/
lemma momentCorrection_matches (e ηL ηR : ℝ → ℝ) (dLeft rl : ℝ) (s : Set ℝ)
    (hzero : ∀ y ∈ s, ηL y = 0 ∧ ηR y = 0) :
    ∀ y ∈ s, momentCorrection e dLeft rl ηL ηR y = e y := by
  intro y hy
  dsimp only [momentCorrection]
  rw [(hzero y hy).1,(hzero y hy).2]
  ring
/-- With [continuous differentiability to order `2` of `e` on `(Icc 0 1)`](hyp:he); [continuous differentiability to order `2` of `ηL` on `(Icc 0 1)`](hyp:hL); [continuous differentiability to order `2` of `ηR` on `(Icc 0 1)`](hyp:hR), [The conclusion gives continuous differentiability to order `2` of `(EqdInvariantExtensionComponents.momentCorrection e dLeft rl ηL ηR)` on `(Icc 0 1)`](goal). -/
lemma momentCorrection_C2 (e ηL ηR : ℝ → ℝ) (dLeft rl : ℝ)
    (he : ContDiffOn ℝ 2 e (Set.Icc (0 : ℝ) 1))
    (hL : ContDiffOn ℝ 2 ηL (Set.Icc (0 : ℝ) 1))
    (hR : ContDiffOn ℝ 2 ηR (Set.Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ 2 (momentCorrection e dLeft rl ηL ηR) (Set.Icc (0 : ℝ) 1) := by
  let a := dLeft - ∫ y in (0 : ℝ)..rl, e y
  let b := -(∫ y in (0 : ℝ)..1, e y) - a
  apply ((he.add (contDiffOn_const.mul hL)).add (contDiffOn_const.mul hR)).congr
  intro y _hy
  rfl
/-- Assume [measurability (`Measurable e`)](hyp:he); [measurability (`Measurable dLeft`)](hyp:hd); [measurability (`Measurable ηL`)](hyp:hL); [measurability (`Measurable ηR`)](hyp:hR). Then [The two-moment corrected extension is jointly measurable](goal).

In notation: `Measurable fun z => EqdInvariantExtensionComponents.momentCorrection (fun y => e (z.1, y)) (dLeft z.1) rl ηL ηR z.2`. -/
lemma measurable_momentCorrection {E : Type*} [MeasurableSpace E]
    (e : E × ℝ → ℝ) (he : Measurable e) (dLeft : E → ℝ) (hd : Measurable dLeft)
    (rl : ℝ) (ηL ηR : ℝ → ℝ) (hL : Measurable ηL) (hR : Measurable ηR) :
    Measurable (fun z : E × ℝ => momentCorrection (fun y => e (z.1,y)) (dLeft z.1) rl ηL ηR z.2) := by
  have hIl := EqdInvariantMeasurableComponents.measurable_signed_interval_integral e he
    (fun _ => 0) (fun _ => rl) measurable_const measurable_const
  have hI1 := EqdInvariantMeasurableComponents.measurable_signed_interval_integral e he
    (fun _ => 0) (fun _ => 1) measurable_const measurable_const
  let a := fun z => dLeft z - ∫ y in (0 : ℝ)..rl, e (z,y)
  let b := fun z => -(∫ y in (0 : ℝ)..1, e (z,y)) - a z
  have ha : Measurable a := hd.sub hIl
  have hb : Measurable b := hI1.neg.sub ha
  exact (he.add ((ha.comp measurable_fst).mul (hL.comp measurable_snd))).add
    ((hb.comp measurable_fst).mul (hR.comp measurable_snd))
/-- With [the strict bound `l < u`](hyp:hlu); [membership of `a` in `Icc l u`](hyp:ha); [continuous differentiability to order `2` of `g` on `(Icc l u)`](hyp:hg), [The conclusion gives continuous differentiability to order `2` of `(fun y => Real.exp (∫ (z : ℝ) in a..y, g z))` on `(Icc l u)` and continuous differentiability to order `2` of `(fun y => g y * Real.exp (∫ (z : ℝ) in a..y, g z))` on `(Icc l u)`](goal). -/
lemma exp_primitive_C2 (g : ℝ → ℝ) (a l u : ℝ) (hlu : l < u)
    (ha : a ∈ Set.Icc l u) (hg : ContDiffOn ℝ 2 g (Set.Icc l u)) :
    ContDiffOn ℝ 2 (fun y => Real.exp (∫ z in a..y, g z)) (Set.Icc l u) ∧
    ContDiffOn ℝ 2 (fun y => g y * Real.exp (∫ z in a..y, g z)) (Set.Icc l u) := by
  let D := fun y => Real.exp (∫ z in a..y, g z)
  let d := fun y => g y * D y
  have hD := UnivariateInvariantComponents.exp_primitive_within g a l u hlu ha hg.continuousOn
  have hDC : ContinuousOn D (Set.Icc l u) := fun y hy => (hD y hy).continuousWithinAt
  have hdC : ContinuousOn d (Set.Icc l u) := hg.continuousOn.mul hDC
  have hdEq : ∀ y ∈ Set.Icc l u, derivWithin D (Set.Icc l u) y = d y :=
    fun y hy => (hD y hy).derivWithin ((uniqueDiffOn_Icc hlu) y hy)
  have hDdiff : DifferentiableOn ℝ D (Set.Icc l u) := fun y hy => (hD y hy).differentiableWithinAt
  have hD1 : ContDiffOn ℝ 1 D (Set.Icc l u) :=
    (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hlu)).mpr
      ⟨hDdiff,hdC.congr hdEq⟩
  have hd1 : ContDiffOn ℝ 1 d (Set.Icc l u) := (hg.of_le (by norm_num)).mul hD1
  have hD2 : ContDiffOn ℝ 2 D (Set.Icc l u) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num]
    exact (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hlu)).mpr
      ⟨hDdiff,by norm_num,hd1.congr hdEq⟩
  exact ⟨hD2,hg.mul hD2⟩
/-- Assume [the order of continuous differentiability specified by `ContDiff ℝ 2 χ`](hyp:hχ), and [the order of continuous differentiability specified by `ContDiffOn ℝ 2 d (Set.Icc l u)`](hyp:hd), and [membership or inclusion `tsupport χ ⊆ Set.Ioo l u`](hyp:hs). Then [Multiplying the specified C2 function by the cutoff gives a globally C2 function](goal).

The conclusion in notation is `ContDiff ℝ 2 fun y => χ y * d y`. -/
lemma cutoff_C2 (χ d : ℝ → ℝ) (l u : ℝ) (hχ : ContDiff ℝ 2 χ)
    (hd : ContDiffOn ℝ 2 d (Set.Icc l u))
    (hs : tsupport χ ⊆ Set.Ioo l u) : ContDiff ℝ 2 (fun y => χ y * d y) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y ∈ Set.Ioo l u
  · exact hχ.contDiffAt.mul (hd.contDiffAt (Icc_mem_nhds hy.1 hy.2))
  · have hout : y ∉ tsupport χ := fun h => hy (hs h)
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have hz := notMem_tsupport_iff_eventuallyEq.mp hout
    filter_upwards [hz] with z hz
    simp [hz]
/-- With [`p` is measurable](hyp:hp); [`q` belongs to `Set.Ioo (0 : ℝ) 1`](hyp:hq); [`r` is positive](hyp:hr); [`r` is at most `1 / 16`](hyp:hsmall); [each covariate section being a C3 probability density on the unit interval with the same positive lower bound lp](hyp:hDensity); [`γ` is measurable](hyp:hγ); [γ agreeing at every covariate with the baseline lower quantile at level q](hyp:hγEq); [every value of γ lying between 4*r and 1-4*r](hyp:hBand), [A jointly measurable extension family exists whose every section has two continuous derivatives on the unit interval, agrees with the prescribed exponential-primitive perturbation on [2*r,1-2*r], has the required left-prefix mass and zero total mass, and has integral one up to γ](goal). -/
lemma measurable_extension_family {E : Type*} [MeasurableSpace E]
    (p : E × ℝ → ℝ) (hp : Measurable p) (q lp r : ℝ)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hr : 0 < r) (hsmall : r ≤ 1 / 16)
    (hDensity : ∀ z, Assumptions.AlphaInvariantDensity (fun y => p (z,y)) lp)
    (γ : E → ℝ) (hγ : Measurable γ)
    (hγEq : ∀ z, Definitions.UnivariateQuantile (fun y => p (z,y)) q (hDensity z).1 hq = γ z)
    (hBand : ∀ z, γ z ∈ Set.Icc (4 * r) (1 - 4 * r)) :
    ∃ bar : E × ℝ → ℝ, Measurable bar ∧ ∀ z,
      Assumptions.AlphaInvariantExtension (fun y => p (z,y)) (fun y => bar (z,y))
        (γ z) (2 * r) (1 - 2 * r) ∧
      (∫ y in (0 : ℝ)..γ z, bar (z,y)) = 1 := by
  obtain ⟨χ,hχ,_hχcomp,_hχrange,hχone,hχsupp⟩ := fixed_cutoff r hr hsmall
  obtain ⟨ηL,ηR,hL,hR,_hLcomp,_hRcomp,_hsL,_hsR,hL1,hR1,hLl,hRl,hzero⟩ := fixed_bumps r hr hsmall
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
  refine ⟨bar,measurable_momentCorrection e heMeas _ hLeftMeas (2*r)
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
  refine ⟨⟨hbarC,hmatch,hmom⟩,?_⟩
  exact hpref.trans (by simp [D,Definitions.AlphaInvariantDelta])
-- keep: Currently unused saved-checkpoint/API compatibility endpoint measurable_anchor_extension in EqdInvariantExtensionComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [positivity `0 < q ∧ q < 1`](hyp:hq), and [the density representation `RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p`](hyp:hp), and [twice within-differentiable treatment sections and once within-differentiable outcome sections at all physical points (`Assumptions.EqdDensityDifferentiability p`)](hyp:hc), and [positive lower and upper density bounds holding almost everywhere under the triple reference (`Assumptions.EqdDensityBounds μX p l u`)](hyp:hb), and [positive treatment and first two outcome derivative budgets bounding their actual within-derivatives almost everywhere (`Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂`)](hyp:hd), and [existence of outcome derivatives through order three and treatment derivatives of those sections, with joint physical-section continuity and uniform bounds for treatment order below two and outcome order below four (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hmixed). Then [There is one r strictly positive and at most 1/16 and one jointly measurable extension family over covariates and physical doses, each section satisfying the normalized anchor alpha-invariant extension property on [2r,1−2r] and having prefix integral one at the actual anchor quantile](goal).

The conclusion in notation is `have pa := eqdAnchorDensity μX P l u CX CY₁ CY₂; ∃ r, 0 < r ∧ r ≤ 1 / 16 ∧ ∃ bar, Measurable bar ∧ ∀ (z : X × ↑(Set.Icc 0 1)), Assumptions.AlphaInvariantExtension (fun y => pa ((z.1, ↑z.2), y) / eqdMarginal pa (z.1, ↑z.2)) (fun y => bar (z, y)) (eqdQuantileRaw pa q (z.1, ↑z.2)) (2 * r) (1 - 2 * r) ∧ ∫ (y : ℝ) in 0..eqdQuantileRaw pa q (z.1, ↑z.2), bar (z, y) = 1`. -/
lemma measurable_anchor_extension {X : Type*} [MeasurableSpace X]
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
      ∃ bar : (X × Set.Icc (0 : ℝ) 1) × ℝ → ℝ, Measurable bar ∧
        ∀ z : X × Set.Icc (0 : ℝ) 1,
          Assumptions.AlphaInvariantExtension
            (fun y => pa ((z.1,z.2),y) / eqdMarginal pa (z.1,z.2))
            (fun y => bar (z,y)) (eqdQuantileRaw pa q (z.1,z.2)) (2*r) (1-2*r) ∧
          (∫ y in (0 : ℝ)..eqdQuantileRaw pa q (z.1,z.2), bar (z,y)) = 1 := by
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
  exact measurable_extension_family f hf q (l/u) r hq hr hsmall hDensity γ hγ hγEq
    (fun z => hBand z.1 z.2 z.2.property)
end Papers.GeneralFunctional.EqdInvariantExtensionComponents
