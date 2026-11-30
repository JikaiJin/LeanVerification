module
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
@[expose] public section
open MeasureTheory Filter
open scoped Topology
namespace Papers.GeneralFunctional.UnivariateAverageComponents
/-- Assume [membership `a ∈ Set.Icc A B`](hyp:ha); [membership `y ∈ Set.Icc A B`](hyp:hy); [membership `s ∈ Set.Icc 0 1`](hyp:hs). Then [A convex interpolation point between two interval points stays in the same closed interval](goal).

In notation: `a + s * (y - a) ∈ Set.Icc A B`. -/
lemma segment_mem (a y s A B : ℝ) (ha : a ∈ Set.Icc A B) (hy : y ∈ Set.Icc A B)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : a + s * (y - a) ∈ Set.Icc A B := by
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr ha.1),
    mul_nonneg hs.1 (sub_nonneg.mpr hy.1),mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr ha.2),
    mul_nonneg hs.1 (sub_nonneg.mpr hy.2)]
/-- Assume [continuity expressed by `ContinuousOn g (Set.Icc A B)`](hyp:hg), and [continuity expressed by `ContinuousOn w (Set.Icc (0 : ℝ) 1)`](hyp:hw), and [membership or inclusion `a ∈ Set.Icc A B`](hyp:ha), and [membership or inclusion `y ∈ Set.Icc A B`](hyp:hy). Then [The weighted affine section is continuous on the closed unit segment](goal).

The conclusion in notation is `ContinuousOn (fun s => w s * g (a + s * (y - a))) (Set.Icc 0 1)`. -/
lemma weighted_section_continuous (g w : ℝ → ℝ) (a A B y : ℝ)
    (hg : ContinuousOn g (Set.Icc A B)) (hw : ContinuousOn w (Set.Icc (0 : ℝ) 1))
    (ha : a ∈ Set.Icc A B) (hy : y ∈ Set.Icc A B) :
    ContinuousOn (fun s => w s * g (a + s * (y - a))) (Set.Icc (0 : ℝ) 1) := by
  have hm : Continuous (fun s : ℝ => a + s * (y - a)) := by fun_prop
  have hc := hg.comp hm.continuousOn (fun s hs => segment_mem a y s A B ha hy hs)
  apply (hw.mul hc).congr
  intro s _hs
  rfl
/-- Assume [continuity on the indicated set (`ContinuousOn g (Set.Icc A B)`)](hyp:hg); [membership `a ∈ Set.Icc A B`](hyp:ha); [membership `s ∈ Set.Icc 0 1`](hyp:hs). Then [A fixed weighted function evaluated along the interval interpolation is continuous on the interval](goal).

In notation: `ContinuousOn (fun y => w s * g (a + s * (y - a))) (Set.Icc A B)`. -/
lemma weighted_parameter_continuous (g w : ℝ → ℝ) (a A B s : ℝ)
    (hg : ContinuousOn g (Set.Icc A B)) (ha : a ∈ Set.Icc A B)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (fun y => w s * g (a + s * (y - a))) (Set.Icc A B) := by
  have hm : Continuous (fun y : ℝ => a + s * (y - a)) := by fun_prop
  have hc := hg.comp hm.continuousOn (fun y hy => segment_mem a y s A B ha hy hs)
  apply ((continuousOn_const : ContinuousOn (fun _ : ℝ => w s) (Set.Icc A B)).mul hc).congr
  intro y _hy
  rfl
/-- With [continuity of `g` on `(Icc A B)`](hyp:hg); [continuity of `w` on `(Icc 0 1)`](hyp:hw); [membership of `a` in `Icc A B`](hyp:ha), [The conclusion gives continuity of `(fun y => ∫ (s : ℝ) in 0..1, w s * g (a + s * (y - a)))` on `(Icc A B)`](goal). -/
lemma weighted_average_continuous (g w : ℝ → ℝ) (a A B : ℝ)
    (hg : ContinuousOn g (Set.Icc A B)) (hw : ContinuousOn w (Set.Icc (0 : ℝ) 1))
    (ha : a ∈ Set.Icc A B) :
    ContinuousOn (fun y => ∫ s in (0 : ℝ)..1, w s * g (a + s * (y - a))) (Set.Icc A B) := by
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsFiniteMeasure ν := by dsimp only [ν]; infer_instance
  obtain ⟨W,hW⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hc : ContinuousOn (fun y => ∫ s, w s * g (a + s * (y - a)) ∂ν) (Set.Icc A B) := by
    apply continuousOn_of_dominated (bound := fun _ => |W| * |C|)
    · intro y hy
      exact (weighted_section_continuous g w a A B y hg hw ha hy).integrableOn_Icc.aestronglyMeasurable
    · intro y hy
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [norm_mul]
      exact mul_le_mul ((hW s hs).trans (le_abs_self W))
        ((hC _ (segment_mem a y s A B ha hy hs)).trans (le_abs_self C)) (norm_nonneg _) (abs_nonneg _)
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact weighted_parameter_continuous g w a A B s hg ha hs
  have heq : (fun y => ∫ s in (0 : ℝ)..1, w s * g (a + s * (y - a))) =
      (fun y => ∫ s, w s * g (a + s * (y - a)) ∂ν) := by
    funext y
    dsimp only [ν]
    rw [intervalIntegral.integral_of_le (by norm_num),← integral_Icc_eq_integral_Ioc]
  rw [heq]
  exact hc
/-- Assume [`g` is continuous on `(Set.Icc A B)`](hyp:hg); [`g'` is continuous on `(Set.Icc A B)`](hyp:hg'); [for every `z ∈ Set.Icc A B`, `g` has derivative `(g' z)` at `z`](hyp:hD); [`w` is continuous on `(Set.Icc (0 : ℝ) 1)`](hyp:hw); [`a` belongs to `Set.Icc A B`](hyp:ha); [`y0` belongs to `Set.Ioo A B`](hyp:hy0). Then [The derivative of the weighted segment average is the integral of the weight times the segment parameter times the derivative of the integrand along the segment](goal). -/
lemma weighted_average_derivative (g g' w : ℝ → ℝ) (a A B y0 : ℝ)
    (hg : ContinuousOn g (Set.Icc A B)) (hg' : ContinuousOn g' (Set.Icc A B))
    (hD : ∀ z ∈ Set.Icc A B, HasDerivAt g (g' z) z)
    (hw : ContinuousOn w (Set.Icc (0 : ℝ) 1)) (ha : a ∈ Set.Icc A B)
    (hy0 : y0 ∈ Set.Ioo A B) :
    HasDerivAt (fun y => ∫ s in (0 : ℝ)..1, w s * g (a + s * (y - a)))
      (∫ s in (0 : ℝ)..1, (w s * s) * g' (a + s * (y0 - a))) y0 := by
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsFiniteMeasure ν := by dsimp only [ν]; infer_instance
  let v : ℝ → ℝ := fun s => w s * s
  have hv : ContinuousOn v (Set.Icc (0 : ℝ) 1) := by
    apply (hw.mul continuous_id.continuousOn).congr
    intro s _hs
    rfl
  obtain ⟨W,hW⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg'
  let F : ℝ → ℝ → ℝ := fun y s => w s * g (a + s * (y - a))
  let F' : ℝ → ℝ → ℝ := fun y s => v s * g' (a + s * (y - a))
  have hFm : ∀ᶠ y in 𝓝 y0, AEStronglyMeasurable (F y) ν := by
    filter_upwards [Ioo_mem_nhds hy0.1 hy0.2] with y hy
    exact (weighted_section_continuous g w a A B y hg hw ha (Set.Ioo_subset_Icc_self hy)).integrableOn_Icc.aestronglyMeasurable
  have hFi : Integrable (F y0) ν :=
    (weighted_section_continuous g w a A B y0 hg hw ha (Set.Ioo_subset_Icc_self hy0)).integrableOn_Icc
  have hF'm : AEStronglyMeasurable (F' y0) ν :=
    (weighted_section_continuous g' v a A B y0 hg' hv ha (Set.Ioo_subset_Icc_self hy0)).integrableOn_Icc.aestronglyMeasurable
  have hBound : ∀ᵐ s ∂ν, ∀ y ∈ Set.Ioo A B, ‖F' y s‖ ≤ |W| * |C| := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    intro y hy
    change ‖v s * g' (a + s * (y - a))‖ ≤ |W| * |C|
    rw [norm_mul]
    exact mul_le_mul ((hW s hs).trans (le_abs_self W))
      ((hC _ (segment_mem a y s A B ha (Set.Ioo_subset_Icc_self hy) hs)).trans (le_abs_self C))
      (norm_nonneg _) (abs_nonneg _)
  have hDiff : ∀ᵐ s ∂ν, ∀ y ∈ Set.Ioo A B, HasDerivAt (fun y => F y s) (F' y s) y := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    intro y hy
    have hInner : HasDerivAt (fun y : ℝ => a + s * (y - a)) s y := by
      simpa only [mul_one,Function.id_def] using (((hasDerivAt_id y).sub_const a).const_mul s).const_add a
    have hh := ((hD _ (segment_mem a y s A B ha (Set.Ioo_subset_Icc_self hy) hs)).comp y hInner).const_mul (w s)
    have hAlg : w s * (g' (a + s * (y - a)) * s) = v s * g' (a + s * (y - a)) := by dsimp only [v]; ring
    rw [hAlg] at hh
    exact hh
  have hI := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := ν) (F := F) (F' := F') (bound := fun _ => |W| * |C|)
    (s := Set.Ioo A B) (Ioo_mem_nhds hy0.1 hy0.2) hFm hFi hF'm hBound (integrable_const _) hDiff
  have heq (k : ℝ → ℝ) : (∫ s, k s ∂ν) = ∫ s in (0 : ℝ)..1, k s := by
    dsimp only [ν]
    rw [intervalIntegral.integral_of_le (by norm_num),← integral_Icc_eq_integral_Ioc]
  have hh := hI.2
  simp_rw [heq] at hh
  exact hh
/-- Assume [continuity expressed by `ContinuousOn g (Set.Icc A B)`](hyp:hg), and [continuity expressed by `ContinuousOn g' (Set.Icc A B)`](hyp:hg'), and [continuity expressed by `ContinuousOn g'' (Set.Icc A B)`](hyp:hg''), and [the pointwise derivative identities `∀ z ∈ Set.Icc A B, HasDerivAt g (g' z) z`](hyp:hD), and [the pointwise derivative identities `∀ z ∈ Set.Icc A B, HasDerivAt g' (g'' z) z`](hyp:hD'), and [continuity expressed by `ContinuousOn w (Set.Icc (0 : ℝ) 1)`](hyp:hw), and [membership or inclusion `a ∈ Set.Icc A B`](hyp:ha), and [the quantitative bound `A < l`](hyp:hAl), and [the quantitative bound `l < u`](hyp:hlu), and [the quantitative bound `u < B`](hyp:huB). Then [The displayed weighted segment average is C2 on the specified outcome interval](goal).

The conclusion in notation is `ContDiffOn ℝ 2 (fun y => ∫ (s : ℝ) in 0..1, w s * g (a + s * (y - a))) (Set.Icc l u)`. -/
lemma weighted_average_C2 (g g' g'' w : ℝ → ℝ) (a A B l u : ℝ)
    (hg : ContinuousOn g (Set.Icc A B)) (hg' : ContinuousOn g' (Set.Icc A B))
    (hg'' : ContinuousOn g'' (Set.Icc A B))
    (hD : ∀ z ∈ Set.Icc A B, HasDerivAt g (g' z) z)
    (hD' : ∀ z ∈ Set.Icc A B, HasDerivAt g' (g'' z) z)
    (hw : ContinuousOn w (Set.Icc (0 : ℝ) 1)) (ha : a ∈ Set.Icc A B)
    (hAl : A < l) (hlu : l < u) (huB : u < B) :
    ContDiffOn ℝ 2 (fun y => ∫ s in (0 : ℝ)..1, w s * g (a + s * (y - a))) (Set.Icc l u) := by
  let v : ℝ → ℝ := fun s => w s * s
  let v2 : ℝ → ℝ := fun s => v s * s
  have hv : ContinuousOn v (Set.Icc (0 : ℝ) 1) := by
    apply (hw.mul continuous_id.continuousOn).congr
    intro s _hs; rfl
  have hv2 : ContinuousOn v2 (Set.Icc (0 : ℝ) 1) := by
    apply (hv.mul continuous_id.continuousOn).congr
    intro s _hs; rfl
  let F0 := fun y => ∫ s in (0 : ℝ)..1, w s * g (a + s * (y - a))
  let F1 := fun y => ∫ s in (0 : ℝ)..1, v s * g' (a + s * (y - a))
  let F2 := fun y => ∫ s in (0 : ℝ)..1, v2 s * g'' (a + s * (y - a))
  have hsub : Set.Icc l u ⊆ Set.Ioo A B := fun y hy => ⟨hAl.trans_le hy.1,hy.2.trans_lt huB⟩
  have h0 (y : ℝ) (hy : y ∈ Set.Icc l u) : HasDerivAt F0 (F1 y) y :=
    weighted_average_derivative g g' w a A B y hg hg' hD hw ha (hsub hy)
  have h1 (y : ℝ) (hy : y ∈ Set.Icc l u) : HasDerivAt F1 (F2 y) y :=
    weighted_average_derivative g' g'' v a A B y hg' hg'' hD' hv ha (hsub hy)
  have hF2 : ContinuousOn F2 (Set.Icc l u) :=
    (weighted_average_continuous g'' v2 a A B hg'' hv2 ha).mono
      (fun y hy => Set.Ioo_subset_Icc_self (hsub hy))
  have hC1 : ContDiffOn ℝ 1 F1 (Set.Icc l u) := by
    apply (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hlu)).mpr
    refine ⟨fun y hy => (h1 y hy).differentiableAt.differentiableWithinAt,?_⟩
    exact hF2.congr (fun y hy => (h1 y hy).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlu y hy))
  have hC2 : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) F0 (Set.Icc l u) := by
    apply (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hlu)).mpr
    refine ⟨fun y hy => (h0 y hy).differentiableAt.differentiableWithinAt,by norm_num,?_⟩
    exact hC1.congr (fun y hy => (h0 y hy).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlu y hy))
  exact hC2
/-- Assume [`y` differs from `a`](hyp:hy). Then [The unit-parameter segment integral is the oriented interval integral divided by the nonzero segment length](goal). -/
lemma segment_average_rescale (g : ℝ → ℝ) (a y : ℝ) (hy : y ≠ a) :
    (∫ s in (0 : ℝ)..1, g (a + s * (y - a))) = (∫ z in a..y, g z) / (y - a) := by
  have heq : (fun s : ℝ => g (a + s * (y - a))) = (fun s => g ((y - a) * s + a)) := by
    funext s
    congr 1
    ring
  rw [heq,intervalIntegral.integral_comp_mul_add g (sub_ne_zero.mpr hy) a]
  simp only [mul_zero,zero_add,mul_one,sub_add_cancel,smul_eq_mul]
  ring
/-- With [continuous differentiability to order `3` of `p` on `(Icc 0 1)`](hyp:hp); [strict positivity of `lp`](hyp:hlp); [for every `y ∈ Icc 0 1`, the bound `lp ≤ p y`](hyp:hLower); [strict positivity of `l`](hyp:hl0); [the strict bound `l < a`](hyp:hla); [the strict bound `a < u`](hyp:hau); [the strict bound `u < 1`](hyp:hu1), [The ratio (p(y)−p(a))/(∫ from a to y of p), extended at y=a by p′(a)/p(a), is C2 on the closed interval from l to u](goal). -/
lemma removable_ratio_C2 (p : ℝ → ℝ) (a l u lp : ℝ)
    (hp : ContDiffOn ℝ 3 p (Set.Icc (0 : ℝ) 1)) (hlp : 0 < lp)
    (hLower : ∀ y ∈ Set.Icc (0 : ℝ) 1, lp ≤ p y)
    (hl0 : 0 < l) (hla : l < a) (hau : a < u) (hu1 : u < 1) :
    ContDiffOn ℝ 2 (fun y => if y = a then deriv p a / p a else (p y - p a) / ∫ z in a..y, p z)
      (Set.Icc l u) := by
  let L : ℝ := l / 2
  let U : ℝ := (1 + u) / 2
  have hLl : L < l := by dsimp only [L]; linarith
  have huU : u < U := by dsimp only [U]; linarith
  have hsub : Set.Icc L U ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro z hz
    dsimp only [L,U] at hz
    constructor <;> linarith [hz.1,hz.2]
  have ha : a ∈ Set.Icc L U := ⟨(hLl.trans hla).le,(hau.trans huU).le⟩
  have h0 : ContDiffOn ℝ 3 p (Set.Ioo (0 : ℝ) 1) := hp.mono Set.Ioo_subset_Icc_self
  have h1 : ContDiffOn ℝ 2 (deriv p) (Set.Ioo (0 : ℝ) 1) := h0.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have h2 : ContDiffOn ℝ 1 (deriv (deriv p)) (Set.Ioo (0 : ℝ) 1) := h1.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have h3 : ContDiffOn ℝ 0 (deriv (deriv (deriv p))) (Set.Ioo (0 : ℝ) 1) := h2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hc0 := h0.continuousOn.mono hsub
  have hc1 := h1.continuousOn.mono hsub
  have hc2 := h2.continuousOn.mono hsub
  have hc3 := h3.continuousOn.mono hsub
  have hd0 (z : ℝ) (hz : z ∈ Set.Icc L U) : HasDerivAt p (deriv p z) z :=
    (((h0.differentiableOn (by norm_num)) z (hsub hz)).differentiableAt
      (Ioo_mem_nhds (hsub hz).1 (hsub hz).2)).hasDerivAt
  have hd1 (z : ℝ) (hz : z ∈ Set.Icc L U) : HasDerivAt (deriv p) (deriv (deriv p) z) z :=
    (((h1.differentiableOn (by norm_num)) z (hsub hz)).differentiableAt
      (Ioo_mem_nhds (hsub hz).1 (hsub hz).2)).hasDerivAt
  have hd2 (z : ℝ) (hz : z ∈ Set.Icc L U) : HasDerivAt (deriv (deriv p)) (deriv (deriv (deriv p)) z) z :=
    (((h2.differentiableOn (by norm_num)) z (hsub hz)).differentiableAt
      (Ioo_mem_nhds (hsub hz).1 (hsub hz).2)).hasDerivAt
  let A : ℝ → ℝ := fun y => ∫ s in (0 : ℝ)..1, deriv p (a + s * (y - a))
  let B : ℝ → ℝ := fun y => ∫ s in (0 : ℝ)..1, p (a + s * (y - a))
  have hA : ContDiffOn ℝ 2 A (Set.Icc l u) := by
    simpa only [one_mul] using weighted_average_C2 (deriv p) (deriv (deriv p)) (deriv (deriv (deriv p)))
      (fun _ : ℝ => (1 : ℝ)) a L U l u hc1 hc2 hc3 hd1 hd2 continuousOn_const ha hLl (hla.trans hau) huU
  have hB : ContDiffOn ℝ 2 B (Set.Icc l u) := by
    simpa only [one_mul] using weighted_average_C2 p (deriv p) (deriv (deriv p))
      (fun _ : ℝ => (1 : ℝ)) a L U l u hc0 hc1 hc2 hd0 hd1 continuousOn_const ha hLl (hla.trans hau) huU
  have hBlower (y : ℝ) (hy : y ∈ Set.Icc l u) : lp ≤ B y := by
    have hyLU : y ∈ Set.Icc L U := ⟨hLl.le.trans hy.1,hy.2.trans huU.le⟩
    have hc : ContinuousOn (fun s => p (a + s * (y - a))) (Set.Icc (0 : ℝ) 1) := by
      simpa only [one_mul] using weighted_section_continuous p (fun _ : ℝ => (1 : ℝ)) a L U y hc0 continuousOn_const ha hyLU
    have hi : IntervalIntegrable (fun s => p (a + s * (y - a))) volume (0 : ℝ) 1 :=
      hc.intervalIntegrable_of_Icc (by norm_num)
    have H := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => lp) volume 0 1) hi
      (fun s hs => hLower _ (Set.Ioo_subset_Icc_self (hsub (segment_mem a y s L U ha hyLU hs))))
    simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using H
  have hEq (y : ℝ) (hy : y ∈ Set.Icc l u) :
      (if y = a then deriv p a / p a else (p y - p a) / ∫ z in a..y, p z) = A y / B y := by
    by_cases hya : y = a
    · subst y
      simp [A,B]
    · have ha01 : a ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self (hsub ha)
      have hyLU : y ∈ Set.Icc L U := ⟨hLl.le.trans hy.1,hy.2.trans huU.le⟩
      have hy01 : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self (hsub hyLU)
      have hp1 : ContDiffOn ℝ 1 p (Set.uIcc a y) :=
        (hp.of_le (by norm_num)).mono (Set.uIcc_subset_Icc ha01 hy01)
      have hFTC := intervalIntegral.integral_deriv_of_contDiffOn_uIcc hp1
      have hAy : A y = (p y - p a) / (y - a) := by
        change (∫ s in (0 : ℝ)..1, deriv p (a + s * (y - a))) = _
        rw [segment_average_rescale (deriv p) a y hya,hFTC]
      have hBy : B y = (∫ z in a..y, p z) / (y - a) := segment_average_rescale p a y hya
      have hIne : (∫ z in a..y, p z) ≠ 0 := by
        intro hz
        apply (hlp.trans_le (hBlower y hy)).ne'
        rw [hBy,hz,zero_div]
      rw [if_neg hya,hAy,hBy]
      field_simp
  exact (hA.div hB (fun y hy => (hlp.trans_le (hBlower y hy)).ne')).congr hEq
end Papers.GeneralFunctional.UnivariateAverageComponents
