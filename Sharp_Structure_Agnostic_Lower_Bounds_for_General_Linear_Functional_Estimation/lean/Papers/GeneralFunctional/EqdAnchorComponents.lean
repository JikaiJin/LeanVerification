module
public import Papers.GeneralFunctional.ApplicationDensityComponents
public import Papers.GeneralFunctional.WeakIntervalComponents
public import Mathlib.Topology.Order.IntermediateValue
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.EqdAnchorComponents
/-- With [continuity of `f` on `(Icc 0 1)`](hyp:hf); [for almost every `t` under `intervalReference`, the bound `l ≤ f t` and the bound `f t ≤ u`](hyp:hb), [The bound `l ≤ f t ∧ f t ≤ u` holds](goal). -/
lemma continuous_ae_bounds {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (l u : ℝ) (hb : ∀ᵐ t ∂intervalReference, l ≤ f t ∧ f t ≤ u) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, l ≤ f t ∧ f t ≤ u := by
  have hlo : f =ᵐ[intervalReference] (fun t => max l (f t)) := by
    filter_upwards [hb] with t ht
    exact (max_eq_right ht.1).symm
  have hhi : f =ᵐ[intervalReference] (fun t => min u (f t)) := by
    filter_upwards [hb] with t ht
    exact (min_eq_right ht.2).symm
  have hL := Measure.eqOn_Icc_of_ae_eq volume (by norm_num : (0 : ℝ) ≠ 1) hlo hf
    ((continuous_const : Continuous (fun _ : ℝ => l)).continuousOn.sup hf)
  have hU := Measure.eqOn_Icc_of_ae_eq volume (by norm_num : (0 : ℝ) ≠ 1) hhi hf
    ((continuous_const : Continuous (fun _ : ℝ => u)).continuousOn.inf hf)
  intro t ht
  exact ⟨(le_max_left l (f t)).trans_eq (hL ht).symm,
    (hU ht).trans_le (min_le_left u (f t))⟩

/-- Assume [`f` is continuous on `((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1)`](hyp:hf); [for almost every `t ∂intervalReference`, for almost every `y ∂intervalReference`, `l` is at most `f (t,y)` and `f (t,y)` is at most `u`](hyp:hb). Then [The density value at the physical point lies between `l` and `u`](goal). -/
lemma nested_interval_ae_bounds {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1))
    (l u : ℝ) (hb : ∀ᵐ t ∂intervalReference, ∀ᵐ y ∂intervalReference, l ≤ f (t,y) ∧ f (t,y) ≤ u) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, l ≤ f (t,y) ∧ f (t,y) ≤ u := by
  have hfirst : ∀ᵐ t ∂intervalReference, ∀ y ∈ Set.Icc (0 : ℝ) 1, l ≤ f (t,y) ∧ f (t,y) ≤ u := by
    filter_upwards [hb, ae_restrict_mem measurableSet_Icc] with t ht htin
    apply continuous_ae_bounds _ l u ht
    exact hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨htin,hy⟩)
  intro t ht y hy
  apply continuous_ae_bounds (f := fun t => f (t,y)) _ l u _ t ht
  · exact hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht,hy⟩)
  · filter_upwards [hfirst] with t h
    exact h y hy

/-- Assume [almost-everywhere validity of the covariate property (`∀ᵐ (x : E) ∂μ, R x`)](hyp:hR). Then [An almost-everywhere property contains a measurable full-measure subset on which it holds at every point](goal).

In notation: `∃ s, MeasurableSet s ∧ (∀ᵐ (x : E) ∂μ, x ∈ s) ∧ ∀ x ∈ s, R x`. -/
lemma measurable_good_subset {E : Type*} [MeasurableSpace E] (μ : Measure E) (R : E → Prop)
    (hR : ∀ᵐ x ∂μ, R x) :
    ∃ s : Set E, MeasurableSet s ∧ (∀ᵐ x ∂μ, x ∈ s) ∧ ∀ x ∈ s, R x := by
  let N := toMeasurable μ {x | ¬ R x}
  refine ⟨Nᶜ, (measurableSet_toMeasurable μ _).compl, ?_, ?_⟩
  · rw [ae_iff] at hR ⊢
    simpa only [Set.mem_compl_iff, not_not, Set.ofPred_mem_eq, N, measure_toMeasurable] using hR
  · intro x hx
    by_contra hn
    exact hx (subset_toMeasurable μ _ hn)
/-- Assume [existence of outcome derivatives through order three and treatment derivatives of those sections, with joint physical-section continuity and uniform bounds for treatment order below two and outcome order below four (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hm). Then [For each fixed covariate, all specified mixed sections with treatment order below two and outcome order below four are jointly continuous on the physical treatment-outcome square](goal).

The conclusion in notation is `Assumptions.EqdMixedSectionContinuity p`. -/
lemma mixed_continuity {X : Type*} (p : (X × ℝ) × ℝ → ℝ)
    (hm : Assumptions.EqdDensityMixedDerivatives p) : Assumptions.EqdMixedSectionContinuity p := by
  intro x a b
  obtain ⟨C,hC⟩ := hm a b
  exact (hC x).2.1

/-- Assume [existence of outcome derivatives through order three and treatment derivatives of those sections, with joint physical-section continuity and uniform bounds for treatment order below two and outcome order below four (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hm). Then [The density, its treatment within-derivative, and its specified outcome derivatives have the displayed joint continuity on the physical square](goal).

The conclusion in notation is `ContinuousOn (fun z => p ((x, z.1), z.2)) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧ ContinuousOn (fun z => derivWithin (fun t => p ((x, t), z.2)) (Set.Icc 0 1) z.1) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧ ContinuousOn (fun z => derivWithin (fun y => p ((x, z.1), y)) (Set.Icc 0 1) z.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧ ContinuousOn (fun z => derivWithin (fun y => derivWithin (fun v => p ((x, z.1), v)) (Set.Icc 0 1) y) (Set.Icc 0 1) z.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1)`. -/
lemma mixed_basic_continuity {X : Type*} (p : (X × ℝ) × ℝ → ℝ)
    (hm : Assumptions.EqdDensityMixedDerivatives p) (x : X) :
    ContinuousOn (fun z : ℝ × ℝ => p ((x,z.1),z.2)) ((Set.Icc 0 1) ×ˢ Set.Icc 0 1) ∧
    ContinuousOn (fun z : ℝ × ℝ => derivWithin (fun t => p ((x,t),z.2)) (Set.Icc 0 1) z.1) ((Set.Icc 0 1) ×ˢ Set.Icc 0 1) ∧
    ContinuousOn (fun z : ℝ × ℝ => derivWithin (fun y => p ((x,z.1),y)) (Set.Icc 0 1) z.2) ((Set.Icc 0 1) ×ˢ Set.Icc 0 1) ∧
    ContinuousOn (fun z : ℝ × ℝ => derivWithin (fun y => derivWithin (fun v => p ((x,z.1),v)) (Set.Icc 0 1) y) (Set.Icc 0 1) z.2) ((Set.Icc 0 1) ×ˢ Set.Icc 0 1) := by
  have h := mixed_continuity p hm x
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [Fin.val_zero, iteratedDerivWithin_zero] using h (0 : Fin 2) (0 : Fin 4)
  · simpa only [Fin.val_zero, Fin.val_one, iteratedDerivWithin_zero,iteratedDerivWithin_one] using h (1 : Fin 2) (0 : Fin 4)
  · simpa only [Fin.val_zero, Fin.val_one, iteratedDerivWithin_zero,iteratedDerivWithin_one] using h (0 : Fin 2) (1 : Fin 4)
  · have h2 := h (0 : Fin 2) (2 : Fin 4)
    change ContinuousOn (fun z : ℝ × ℝ => iteratedDerivWithin 2 (fun y => p ((x,z.1),y)) (Set.Icc 0 1) z.2)
      ((Set.Icc 0 1) ×ˢ Set.Icc 0 1) at h2
    simpa only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,iteratedDerivWithin_zero] using h2

/-- Assume [twice within-differentiable treatment sections and once within-differentiable outcome sections at all physical points (`Assumptions.EqdDensityDifferentiability p`)](hyp:hc), and [existence of outcome derivatives through order three and treatment derivatives of those sections, with joint physical-section continuity and uniform bounds for treatment order below two and outcome order below four (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hm). Then [Physical density sections are C1 in treatment and C2 in outcome on the closed unit interval](goal).

The conclusion in notation is `(∀ y ∈ Set.Icc 0 1, ContDiffOn ℝ 1 (fun t => p ((x, t), y)) (Set.Icc 0 1)) ∧ ∀ t ∈ Set.Icc 0 1, ContDiffOn ℝ 2 (fun y => p ((x, t), y)) (Set.Icc 0 1)`. -/
lemma smooth_sections {X : Type*} (p : (X × ℝ) × ℝ → ℝ)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hm : Assumptions.EqdDensityMixedDerivatives p) (x : X) :
    (∀ y ∈ Set.Icc (0 : ℝ) 1, ContDiffOn ℝ 1 (fun t => p ((x,t),y)) (Set.Icc 0 1)) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffOn ℝ 2 (fun y => p ((x,t),y)) (Set.Icc 0 1) := by
  have hcont := mixed_basic_continuity p hm x
  refine ⟨?_,?_⟩
  · intro y hy
    apply (contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mpr
    refine ⟨fun t ht => (hc.1 x y hy t ht).1, ?_⟩
    exact hcont.2.1.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht,hy⟩)
  · intro t ht
    have hdf : ContDiffOn ℝ 1 (derivWithin (fun y => p ((x,t),y)) (Set.Icc 0 1)) (Set.Icc 0 1) := by
      apply (contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mpr
      refine ⟨?_,?_⟩
      · obtain ⟨C,hC⟩ := hm (0 : Fin 2) (1 : Fin 4)
        intro y hy
        have hh := ((hC x).1 t ht y hy).1 (by norm_num)
        simpa only [Fin.val_one,iteratedDerivWithin_one] using hh.differentiableWithinAt
      · exact hcont.2.2.2.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨ht,hy⟩)
    have h2 : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) (fun y => p ((x,t),y)) (Set.Icc 0 1) :=
      (contDiffOn_succ_iff_derivWithin uniqueDiffOn_Icc_zero_one).mpr
        ⟨fun y hy => hc.2 x t ht y hy, by norm_num, hdf⟩
    exact h2
/-- Assume [the EQD density lower and upper bounds (`Assumptions.EqdDensityBounds μX p l u`)](hyp:hb); [the EQD density derivative bounds (`Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂`)](hyp:hd); [existence, continuity, and bounds of the EQD mixed density derivatives (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hm). Then [On one full-measure covariate set, every physical dose and outcome satisfy the original anchor density and all three derivative bounds](goal).

In notation: `∀ᵐ (x : X) ∂μX, ∀ t ∈ Set.Icc 0 1, ∀ y ∈ Set.Icc 0 1, l ≤ p ((x, t), y) ∧ p ((x, t), y) ≤ u ∧ |derivWithin (fun v => p ((x, v), y)) (Set.Icc 0 1) t| ≤ CX ∧ |derivWithin (fun v => p ((x, t), v)) (Set.Icc 0 1) y| ≤ CY₁ ∧ |derivWithin (fun v => derivWithin (fun z => p ((x, t), z)) (Set.Icc 0 1) v) (Set.Icc 0 1) y| ≤ CY₂`. -/
lemma pointwise_anchor_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (p : (X × ℝ) × ℝ → ℝ) (l u CX CY₁ CY₂ : ℝ)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hm : Assumptions.EqdDensityMixedDerivatives p) :
    ∀ᵐ x ∂μX, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      l ≤ p ((x,t),y) ∧ p ((x,t),y) ≤ u ∧
      |derivWithin (fun v => p ((x,v),y)) (Set.Icc 0 1) t| ≤ CX ∧
      |derivWithin (fun v => p ((x,t),v)) (Set.Icc 0 1) y| ≤ CY₁ ∧
      |derivWithin (fun v => derivWithin (fun z => p ((x,t),z)) (Set.Icc 0 1) v) (Set.Icc 0 1) y| ≤ CY₂ := by
  have : SigmaFinite intervalReference := by dsimp only [intervalReference]; infer_instance
  have hraw := Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod (hb.2.2.and hd.2.2.2))
  filter_upwards [hraw] with x hx
  have hc := mixed_basic_continuity p hm x
  have hp := nested_interval_ae_bounds hc.1 l u (hx.mono fun _ h => h.mono fun _ h => h.1)
  have hdx := nested_interval_ae_bounds hc.2.1 (-CX) CX
    (hx.mono fun _ h => h.mono fun _ h => abs_le.mp h.2.1)
  have hdy := nested_interval_ae_bounds hc.2.2.1 (-CY₁) CY₁
    (hx.mono fun _ h => h.mono fun _ h => abs_le.mp h.2.2.1)
  have hdyy := nested_interval_ae_bounds hc.2.2.2 (-CY₂) CY₂
    (hx.mono fun _ h => h.mono fun _ h => abs_le.mp h.2.2.2)
  intro t ht y hy
  exact ⟨(hp t ht y hy).1,(hp t ht y hy).2,abs_le.mpr (hdx t ht y hy),
    abs_le.mpr (hdy t ht y hy),abs_le.mpr (hdyy t ht y hy)⟩

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p`)](hyp:hp); [the EQD density differentiability requirements (`Assumptions.EqdDensityDifferentiability p`)](hyp:hc); [the EQD density lower and upper bounds (`Assumptions.EqdDensityBounds μX p l u`)](hyp:hb); [the EQD density derivative bounds (`Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂`)](hyp:hd); [existence, continuity, and bounds of the EQD mixed density derivatives (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hmixed). Then [The anchor law has a density version with the smooth domain at half the derivative budgets, all original density and mixed differentiability requirements, and the original pointwise physical density bounds](goal).

In notation: `∃ p', RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p' ∧ EqdSmoothDomain l u (CX / 2) (CY₁ / 2) (CY₂ / 2) p' ∧ Assumptions.EqdDensityDifferentiability p' ∧ Assumptions.EqdDensityMixedDerivatives p' ∧ ∀ (x : X) (t y : ℝ), t ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → l ≤ p' ((x, t), y) ∧ p' ((x, t), y) ≤ u`. -/
lemma regular_anchor_exists {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ : ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    ∃ p' : (X × ℝ) × ℝ → ℝ,
      RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p' ∧
      EqdSmoothDomain l u (CX / 2) (CY₁ / 2) (CY₂ / 2) p' ∧
      Assumptions.EqdDensityDifferentiability p' ∧ Assumptions.EqdDensityMixedDerivatives p' ∧
      ∀ x t y, t ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
        l ≤ p' ((x,t),y) ∧ p' ((x,t),y) ≤ u := by
  classical
  have : SigmaFinite intervalReference := by dsimp only [intervalReference]; infer_instance
  have hgood := pointwise_anchor_bounds μX p l u CX CY₁ CY₂ hb hd hmixed
  obtain ⟨s,hs,hsAE,hsub⟩ := measurable_good_subset μX _ hgood
  obtain ⟨x0,hx0⟩ := hsAE.exists
  let ρ : X → X := s.piecewise id (fun _ => x0)
  have hρ : Measurable ρ := measurable_id.piecewise hs measurable_const
  have hr (x : X) : ρ x ∈ s := by
    by_cases hx : x ∈ s
    · simpa only [ρ,Set.piecewise,if_pos hx,Function.id_def] using hx
    · simpa only [ρ,Set.piecewise,if_neg hx] using hx0
  let p' : (X × ℝ) × ℝ → ℝ := fun o => p ((ρ o.1.1,o.1.2),o.2)
  have hp'm : Measurable p' := hp.1.comp
    (((hρ.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd)
  have hρeq : ρ =ᵐ[μX] id := by
    filter_upwards [hsAE] with x hx
    simp only [ρ,Set.piecewise,if_pos hx]
  have heq : p' =ᵐ[(μX.prod intervalReference).prod intervalReference] p := by
    have hh := ((Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).comp
      (Measure.quasiMeasurePreserving_fst (μ := μX.prod intervalReference) (ν := intervalReference))).ae_eq hρeq
    filter_upwards [hh] with o ho
    change ρ o.1.1 = o.1.1 at ho
    change p ((ρ o.1.1,o.1.2),o.2) = p o
    rw [ho]
  refine ⟨p', ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hp'm,?_,?_⟩
    · filter_upwards [heq,hp.2.1] with o ho hn
      rw [ho]
      exact hn
    · exact (withDensity_congr_ae (heq.mono fun _ h => congrArg ENNReal.ofReal h)).trans hp.2.2
  · intro x
    have hh := smooth_sections p hc hmixed (ρ x)
    refine ⟨?_,?_,?_⟩
    · simpa only [p'] using hh.1
    · simpa only [p'] using hh.2
    · intro t ht y hy
      have hg := hsub (ρ x) (hr x) t ht y hy
      dsimp only [p']
      rw [show 2 * (CX / 2) = CX by ring, show 2 * (CY₁ / 2) = CY₁ by ring,
        show 2 * (CY₂ / 2) = CY₂ by ring]
      refine ⟨?_,?_,hg.2.2.1,hg.2.2.2.1,hg.2.2.2.2⟩
      · linarith [hb.1,hg.1]
      · linarith [hb.2.1,hg.2.1]
  · constructor
    · intro x y hy t ht
      simpa only [p'] using hc.1 (ρ x) y hy t ht
    · intro x t ht y hy
      simpa only [p'] using hc.2 (ρ x) t ht y hy
  · intro a b
    obtain ⟨C,hC⟩ := hmixed a b
    refine ⟨C,fun x => ?_⟩
    simpa only [p'] using hC (ρ x)
  · intro x t y ht hy
    exact ⟨(hsub (ρ x) (hr x) t ht y hy).1,(hsub (ρ x) (hr x) t ht y hy).2.1⟩
/-- Assume [`F` is continuous on `(Set.Icc (0 : ℝ) 1)`](hyp:hF); [the function is strictly increasing on the specified set (`StrictMonoOn F (Set.Icc (0 : ℝ) 1)`)](hyp:hmono); [`F 0` equals `0`](hyp:h0); [`F 1` equals `1`](hyp:h1); [`q` is positive and `q` is strictly less than `1`](hyp:hq). Then [The lower quantile of the capped CDF is the unique interior point where the original strictly increasing CDF equals `q`](goal). -/
lemma interior_quantile_root (F : ℝ → ℝ)
    (hF : ContinuousOn F (Set.Icc (0 : ℝ) 1))
    (hmono : StrictMonoOn F (Set.Icc (0 : ℝ) 1)) (h0 : F 0 = 0) (h1 : F 1 = 1)
    (q : ℝ) (hq : 0 < q ∧ q < 1) :
    let G := fun y => if y < 0 then 0 else if 1 < y then 1 else F y
    let γ := StatLean.HypothesisTesting.quantile G q
    γ ∈ Set.Ioo (0 : ℝ) 1 ∧ F γ = q ∧
      ∀ y ∈ Set.Ioo (0 : ℝ) 1, F y = q → y = γ := by
  let G : ℝ → ℝ := fun y => if y < 0 then 0 else if 1 < y then 1 else F y
  obtain ⟨a, ha, hFa⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hF
    (show q ∈ Set.Icc (F 0) (F 1) from by rw [h0,h1]; exact ⟨hq.1.le,hq.2.le⟩)
  have ha0 : 0 < a := by
    by_contra h
    have he : a = 0 := le_antisymm (le_of_not_gt h) ha.1
    rw [he,h0] at hFa
    linarith [hq.1]
  have ha1 : a < 1 := by
    by_contra h
    have he : a = 1 := le_antisymm ha.2 (le_of_not_gt h)
    rw [he,h1] at hFa
    linarith [hq.2]
  have hleast : IsLeast {y : ℝ | q ≤ G y} a := by
    refine ⟨?_, ?_⟩
    · change q ≤ if a < 0 then 0 else if 1 < a then 1 else F a
      rw [if_neg (by linarith),if_neg (by linarith),hFa]
    · intro y hy
      by_cases hy0 : y < 0
      · change q ≤ if y < 0 then 0 else if 1 < y then 1 else F y at hy
        rw [if_pos hy0] at hy
        linarith [hq.1]
      · by_cases hy1 : 1 < y
        · exact ha.2.trans hy1.le
        · have hyI : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_not_gt hy0,le_of_not_gt hy1⟩
          change q ≤ if y < 0 then 0 else if 1 < y then 1 else F y at hy
          rw [if_neg hy0,if_neg hy1] at hy
          by_contra hn
          have hlt := hmono hyI ha (lt_of_not_ge hn)
          linarith
  have hγ : StatLean.HypothesisTesting.quantile G q = a := hleast.csInf_eq
  change StatLean.HypothesisTesting.quantile G q ∈ Set.Ioo (0 : ℝ) 1 ∧
    F (StatLean.HypothesisTesting.quantile G q) = q ∧ _
  rw [hγ]
  refine ⟨⟨ha0,ha1⟩,hFa,?_⟩
  intro y hy hFy
  exact hmono.injOn (Set.Ioo_subset_Icc_self hy) ha (hFy.trans hFa.symm)
/-- Assume [`f` is continuous on `(Set.Icc (0 : ℝ) 1)`](hyp:hf); [for every `y ∈ Set.Icc (0 : ℝ) 1`, `f y` is positive](hyp:hpos). Then [The prefix integral is continuous and strictly increasing on the closed unit interval, and its total mass is positive](goal). -/
lemma prefix_properties {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hpos : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < f y) :
    ContinuousOn (fun y => ∫ v in (0 : ℝ)..y, f v) (Set.Icc 0 1) ∧
      StrictMonoOn (fun y => ∫ v in (0 : ℝ)..y, f v) (Set.Icc 0 1) ∧
      0 < ∫ v in (0 : ℝ)..1, f v := by
  have hi : IntervalIntegrable f volume (0 : ℝ) 1 := hf.intervalIntegrable_of_Icc (by norm_num)
  have hc : ContinuousOn (fun y => ∫ v in (0 : ℝ)..y, f v) (Set.Icc 0 1) := by
    simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
      (hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)).continuousOn
  have hm : StrictMonoOn (fun y => ∫ v in (0 : ℝ)..y, f v) (Set.Icc 0 1) := by
    intro a ha b hb hab
    have hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc ha.1 hb.2
    have hf' := hf.mono hsub
    have hpos' := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hab continuousOn_const hf' (fun y hy => (hpos y (hsub (Set.Ioc_subset_Icc_self hy))).le)
      ⟨a, Set.left_mem_Icc.mpr hab.le, by simpa using hpos a ha⟩
    have hi0a : IntervalIntegrable f volume (0 : ℝ) a := (hf.mono (Set.Icc_subset_Icc le_rfl ha.2)).intervalIntegrable_of_Icc ha.1
    have hiab : IntervalIntegrable f volume a b := hf'.intervalIntegrable_of_Icc hab.le
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi0a hiab
    simp only [intervalIntegral.integral_zero] at hpos'
    linarith
  refine ⟨hc,hm,?_⟩
  have hh := hm (by norm_num : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    (by norm_num : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1) (by norm_num : (0 : ℝ) < 1)
  simpa only [intervalIntegral.integral_same] using hh

/-- Assume [continuity expressed by `ContinuousOn f (Set.Icc (0 : ℝ) 1)`](hyp:hf), and [the quantified bounds and implications `∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < f y`](hyp:hpos), and [positivity `0 < q ∧ q < 1`](hyp:hq). Then [The quantile of the clipped normalized prefix-density CDF is interior and is the unique interior point whose prefix density integral equals q times the total density mass](goal).

The conclusion in notation is `have m := ∫ (v : ℝ) in 0..1, f v; have F := fun y => (∫ (v : ℝ) in 0..y, f v) / m; have G := fun y => if y < 0 then 0 else if 1 < y then 1 else F y; have γ := StatLean.HypothesisTesting.quantile G q; γ ∈ Set.Ioo 0 1 ∧ ∫ (v : ℝ) in 0..γ, f v = q * m ∧ ∀ y ∈ Set.Ioo 0 1, ∫ (v : ℝ) in 0..y, f v = q * m → y = γ`. -/
lemma positive_density_quantile_root {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hpos : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < f y) (q : ℝ) (hq : 0 < q ∧ q < 1) :
    let m := ∫ v in (0 : ℝ)..1, f v
    let F := fun y => (∫ v in (0 : ℝ)..y, f v) / m
    let G := fun y => if y < 0 then 0 else if 1 < y then 1 else F y
    let γ := StatLean.HypothesisTesting.quantile G q
    γ ∈ Set.Ioo (0 : ℝ) 1 ∧ (∫ v in (0 : ℝ)..γ, f v) = q * m ∧
      ∀ y ∈ Set.Ioo (0 : ℝ) 1, (∫ v in (0 : ℝ)..y, f v) = q * m → y = γ := by
  obtain ⟨hC,hM,hI⟩ := prefix_properties hf hpos
  let m := ∫ v in (0 : ℝ)..1, f v
  let F := fun y => (∫ v in (0 : ℝ)..y, f v) / m
  have hFc : ContinuousOn F (Set.Icc (0 : ℝ) 1) := by
    apply (hC.mul (continuousOn_const : ContinuousOn (fun _ : ℝ => m⁻¹) (Set.Icc 0 1))).congr
    intro y _hy
    exact div_eq_mul_inv _ _
  have hFm : StrictMonoOn F (Set.Icc (0 : ℝ) 1) := by
    intro a ha b hb hab
    exact (div_lt_div_iff_of_pos_right hI).mpr (hM ha hb hab)
  have hF0 : F 0 = 0 := by simp [F]
  have hF1 : F 1 = 1 := by exact div_self hI.ne'
  have hroot := interior_quantile_root F hFc hFm hF0 hF1 q hq
  refine ⟨hroot.1,?_,?_⟩
  · exact (div_eq_iff hI.ne').mp hroot.2.1
  · intro y hy heq
    exact hroot.2.2 y hy ((div_eq_iff hI.ne').mpr heq)
/-- Assume [continuity expressed by `ContinuousOn f (Set.Icc (0 : ℝ) 1)`](hyp:hf), and [positivity `0 < l`](hyp:hl), and [positivity `0 < u`](hyp:hu), and [the quantified bounds and implications `∀ y ∈ Set.Icc (0 : ℝ) 1, l ≤ f y ∧ f y ≤ u`](hyp:hb), and [positivity `0 < q ∧ q < 1`](hyp:hq). Then [The quantile of the clipped normalized prefix-density CDF lies between lq/(2u) and 1−l(1−q)/(2u)](goal).

The conclusion in notation is `have m := ∫ (v : ℝ) in 0..1, f v; have G := fun y => if y < 0 then 0 else if 1 < y then 1 else (∫ (v : ℝ) in 0..y, f v) / m; have γ := StatLean.HypothesisTesting.quantile G q; l * q / (2 * u) ≤ γ ∧ γ ≤ 1 - l * (1 - q) / (2 * u)`. -/
lemma positive_density_quantile_bounds {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (l u : ℝ) (hl : 0 < l) (hu : 0 < u)
    (hb : ∀ y ∈ Set.Icc (0 : ℝ) 1, l ≤ f y ∧ f y ≤ u) (q : ℝ) (hq : 0 < q ∧ q < 1) :
    let m := ∫ v in (0 : ℝ)..1, f v
    let G := fun y => if y < 0 then 0 else if 1 < y then 1 else (∫ v in (0 : ℝ)..y, f v) / m
    let γ := StatLean.HypothesisTesting.quantile G q
    l * q / (2 * u) ≤ γ ∧ γ ≤ 1 - l * (1 - q) / (2 * u) := by
  let m := ∫ v in (0 : ℝ)..1, f v
  let G := fun y => if y < 0 then 0 else if 1 < y then 1 else (∫ v in (0 : ℝ)..y, f v) / m
  let γ := StatLean.HypothesisTesting.quantile G q
  have hroot := positive_density_quantile_root hf (fun y hy => hl.trans_le (hb y hy).1) q hq
  have hγ : γ ∈ Set.Ioo (0 : ℝ) 1 := hroot.1
  have hr : (∫ v in (0 : ℝ)..γ, f v) = q * m := hroot.2.1
  have hi : IntervalIntegrable f volume (0 : ℝ) 1 := hf.intervalIntegrable_of_Icc (by norm_num)
  have hileft : IntervalIntegrable f volume (0 : ℝ) γ :=
    (hf.mono (Set.Icc_subset_Icc le_rfl hγ.2.le)).intervalIntegrable_of_Icc hγ.1.le
  have hiright : IntervalIntegrable f volume γ 1 :=
    (hf.mono (Set.Icc_subset_Icc hγ.1.le le_rfl)).intervalIntegrable_of_Icc hγ.2.le
  have hm : l ≤ m := by
    have hh := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => l) volume 0 1) hi (fun y hy => (hb y hy).1)
    simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using hh
  have hleft : (∫ v in (0 : ℝ)..γ, f v) ≤ γ * u := by
    have hh := intervalIntegral.integral_mono_on hγ.1.le hileft
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => u) volume 0 γ)
      (fun y hy => (hb y ⟨hy.1,hy.2.trans hγ.2.le⟩).2)
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using hh
  have hright : (∫ v in γ..1, f v) ≤ (1 - γ) * u := by
    have hh := intervalIntegral.integral_mono_on hγ.2.le hiright
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => u) volume γ 1)
      (fun y hy => (hb y ⟨hγ.1.le.trans hy.1,hy.2⟩).2)
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using hh
  have hadd := intervalIntegral.integral_add_adjacent_intervals hileft hiright
  have hml := mul_le_mul_of_nonneg_left hm hq.1.le
  have hmr := mul_le_mul_of_nonneg_left hm (show 0 ≤ 1 - q by linarith [hq.2])
  change l * q / (2 * u) ≤ γ ∧ γ ≤ 1 - l * (1 - q) / (2 * u)
  constructor
  · apply (div_le_iff₀ (show 0 < 2 * u by positivity)).mpr
    nlinarith [mul_pos hγ.1 hu]
  · have hh : l * (1 - q) / (2 * u) ≤ 1 - γ := by
      apply (div_le_iff₀ (show 0 < 2 * u by positivity)).mpr
      change (∫ v in (0 : ℝ)..γ, f v) + (∫ v in γ..1, f v) = m at hadd
      nlinarith [mul_pos (show 0 < 1 - γ by linarith [hγ.2]) hu]
    linarith
end Papers.GeneralFunctional.EqdAnchorComponents
