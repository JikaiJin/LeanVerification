module
public import Papers.GeneralFunctional.EqdInvariantBoundsComponents
/-!
# Closed-treatment regularity of the quantile and removable quotient

The actual selected quantile is C1 on the closed treatment interval. A
within-filter moving-section rule preserves both treatment endpoints and uses
only the original mixed derivatives through third outcome order. Fixed-interval
segment averages yield the exact treatment derivative and C1 removable quotient,
including crossings at its center. Normalization leaves the quotient unchanged.

This module does not prove treatment regularity of the completed extension,
all its derivative bounds, or the feasible signed path required by T24.
-/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.EqdTreatmentComponents
/-- Assume [`F` is continuous on `((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1)`](hyp:hF); [`γ` is continuous on `(Set.Icc (0 : ℝ) 1)`](hyp:hγ); [for every `t ∈ Set.Icc (0 : ℝ) 1`, `γ t` belongs to `Set.Icc (0 : ℝ) 1`](hyp:hBand). Then [The prefix integral with its moving quantile endpoint is continuous in treatment on the closed unit interval](goal). -/
lemma moving_prefix_continuous (F : ℝ × ℝ → ℝ)
    (hF : ContinuousOn F ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1))
    (γ : ℝ → ℝ) (hγ : ContinuousOn γ (Set.Icc (0 : ℝ) 1))
    (hBand : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (fun t => ∫ y in (0 : ℝ)..γ t, F (t,y)) (Set.Icc (0 : ℝ) 1) := by
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsFiniteMeasure ν := by dsimp only [ν]; infer_instance
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF
  have hMul (s t : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      s * γ t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hs.1 (hBand t ht).1,
      (mul_le_mul hs.2 (hBand t ht).2 (hBand t ht).1 (by norm_num)).trans_eq (by norm_num)⟩
  have hSection (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ContinuousOn (fun s => F (t,s*γ t)) (Set.Icc (0 : ℝ) 1) :=
    hF.comp (continuous_const.prodMk (continuous_id.mul continuous_const)).continuousOn
      (fun s hs => ⟨ht,hMul s t hs ht⟩)
  have hAverage : ContinuousOn (fun t => ∫ s, F (t,s*γ t) ∂ν) (Set.Icc (0 : ℝ) 1) := by
    apply continuousOn_of_dominated (bound := fun _ => |C|)
    · intro t ht
      exact (hSection t ht).integrableOn_Icc.aestronglyMeasurable
    · intro t ht
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact (hC (t,s*γ t) ⟨ht,hMul s t hs ht⟩).trans (le_abs_self C)
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact hF.comp (continuousOn_id.prodMk (continuousOn_const.mul hγ))
        (fun t ht => ⟨ht,hMul s t hs ht⟩)
  have hEq (t : ℝ) : (∫ y in (0 : ℝ)..γ t, F (t,y)) = γ t * (∫ s, F (t,s*γ t) ∂ν) := by
    have hIntegral : (∫ s, F (t,s*γ t) ∂ν) = ∫ s in (0 : ℝ)..1, F (t,s*γ t) := by
      dsimp only [ν]
      rw [intervalIntegral.integral_of_le (by norm_num),← integral_Icc_eq_integral_Ioc]
    rw [hIntegral]
    by_cases hz : γ t = 0
    · simp [hz]
    · have hh := UnivariateAverageComponents.segment_average_rescale (fun y => F (t,y)) 0 (γ t) hz
      simp only [sub_zero,zero_add] at hh
      rw [hh]
      field_simp
  exact (hγ.mul hAverage).congr (fun t _ht => hEq t)
/-- Assume [continuity expressed by `ContinuousOn F ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1)`](hyp:hF), and [continuity expressed by `ContinuousOn G ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1)`](hyp:hG), and [the quantified membership and closure requirements `∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Set.Icc (0 : ℝ) 1`](hyp:hBand), and [the quantified bounds and implications `∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < F (t,γ t)`](hyp:hpos), and [the pointwise derivative identities `∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt γ (-(∫ y in (0 : ℝ)..γ t, G (t,y)) / F (t,γ t) + q * (∫ y in (0 : ℝ)..1, G (t,y)) / F (t,γ t)) (Set.Icc 0 1) t`](hyp:hD). Then [The implicit quantile curve is C1 on the closed unit treatment interval](goal).

The conclusion in notation is `ContDiffOn ℝ 1 γ (Set.Icc 0 1)`. -/
lemma implicit_quantile_C1 (F G : ℝ × ℝ → ℝ) (γ : ℝ → ℝ) (q : ℝ)
    (hF : ContinuousOn F ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1))
    (hG : ContinuousOn G ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1))
    (hBand : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Set.Icc (0 : ℝ) 1)
    (hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < F (t,γ t))
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt γ
      (-(∫ y in (0 : ℝ)..γ t, G (t,y)) / F (t,γ t) +
        q * (∫ y in (0 : ℝ)..1, G (t,y)) / F (t,γ t)) (Set.Icc 0 1) t) :
    ContDiffOn ℝ 1 γ (Set.Icc (0 : ℝ) 1) := by
  have hγ : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := fun t ht => (hD t ht).continuousWithinAt
  have hA := moving_prefix_continuous G hG γ hγ hBand
  have hB := moving_prefix_continuous G hG (fun _ => 1) continuousOn_const (fun _ _ => by norm_num)
  have hDen : ContinuousOn (fun t => F (t,γ t)) (Set.Icc (0 : ℝ) 1) :=
    hF.comp (continuousOn_id.prodMk hγ) (fun t ht => ⟨ht,hBand t ht⟩)
  have hQuot := (hA.neg.div hDen (fun t ht => (hpos t ht).ne')).add
    (((continuousOn_const : ContinuousOn (fun _ : ℝ => q) (Set.Icc (0 : ℝ) 1)).mul hB).div hDen (fun t ht => (hpos t ht).ne'))
  apply (contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mpr
  refine ⟨fun t ht => (hD t ht).differentiableWithinAt,?_⟩
  exact hQuot.congr (fun t ht => (hD t ht).derivWithin (uniqueDiffOn_Icc_zero_one t ht))
/-- Assume [the numerical bounds `0 < q ∧ q < 1`](hyp:hq); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p`)](hyp:hp); [the EQD density differentiability requirements (`Assumptions.EqdDensityDifferentiability p`)](hyp:hc); [the EQD density lower and upper bounds (`Assumptions.EqdDensityBounds μX p l u`)](hyp:hb); [the EQD density derivative bounds (`Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂`)](hyp:hd); [existence, continuity, and bounds of the EQD mixed density derivatives (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hmixed). Then [The selected anchor conditional quantile is continuously differentiable along every physical dose section](goal).

In notation: `have pa := eqdAnchorDensity μX P l u CX CY₁ CY₂; ∀ (x : X), ContDiffOn ℝ 1 (fun t => eqdQuantileRaw pa q (x, t)) (Set.Icc 0 1)`. -/
lemma anchor_quantile_C1 {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∀ x, ContDiffOn ℝ 1 (fun t => eqdQuantileRaw pa q (x,t)) (Set.Icc (0 : ℝ) 1) := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨_hs,_hcpa,hmpa,hB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  obtain ⟨r,hr,_hsmall,hBand⟩ := EqdInvariantMeasurableComponents.anchor_quantile_common_band
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  change ∀ x, ContDiffOn ℝ 1 (fun t => eqdQuantileRaw pa q (x,t)) (Set.Icc (0 : ℝ) 1)
  intro x
  have hCont := EqdAnchorComponents.mixed_basic_continuity pa hmpa x
  have hγ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : eqdQuantileRaw pa q (x,t) ∈ Set.Icc (0 : ℝ) 1 := by
    have hh := hBand x t ht
    constructor <;> linarith [hh.1,hh.2]
  exact implicit_quantile_C1 (fun z => pa ((x,z.1),z.2))
    (fun z => derivWithin (fun s => pa ((x,s),z.2)) (Set.Icc 0 1) z.1)
    (fun t => eqdQuantileRaw pa q (x,t)) q hCont.1 hCont.2.1 hγ
    (fun t ht => hb.1.trans_le (hB x t _ ht (hγ t ht)).1)
    (fun t ht => (EqdGammaX1DerivativeRegularAnchor μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed x t ht).1)
/-- Assume [continuity on the indicated set (`ContinuousOn Fy (Set.Icc 0 1 ×ˢ Set.Icc 0 1)`)](hyp:hFy); [the quantified membership requirements `∀ t ∈ Set.Icc 0 1, ∀ y ∈ Set.Icc 0 1, HasDerivWithinAt (fun v => F (t, v)) (Fy (t, y)) (Set.Icc 0 1) y`](hyp:hD_y); [the quantified membership requirements `∀ t ∈ Set.Icc 0 1, γ t ∈ Set.Ioo 0 1`](hyp:hBand); [membership `t0 ∈ Set.Icc 0 1`](hyp:ht0); [the derivative value within the indicated set (`HasDerivWithinAt (fun t => F (t, γ t0)) a (Set.Icc 0 1) t0`)](hyp:hDt); [the derivative value within the indicated set (`HasDerivWithinAt γ b (Set.Icc 0 1) t0`)](hyp:hDγ). Then [The function evaluated along the moving quantile has within-interval derivative equal to the direct parameter derivative plus the outcome derivative times the quantile derivative](goal).

In notation: `HasDerivWithinAt (fun t => F (t, γ t)) (a + Fy (t0, γ t0) * b) (Set.Icc 0 1) t0`. -/
lemma moving_section_derivative (F Fy : ℝ × ℝ → ℝ) (γ : ℝ → ℝ)
    (hFy : ContinuousOn Fy ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1))
    (hD_y : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun v => F (t,v)) (Fy (t,y)) (Set.Icc 0 1) y)
    (hBand : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Set.Ioo (0 : ℝ) 1)
    (t0 a b : ℝ) (ht0 : t0 ∈ Set.Icc (0 : ℝ) 1)
    (hDt : HasDerivWithinAt (fun t => F (t,γ t0)) a (Set.Icc 0 1) t0)
    (hDγ : HasDerivWithinAt γ b (Set.Icc 0 1) t0) :
    HasDerivWithinAt (fun t => F (t,γ t)) (a + Fy (t0,γ t0) * b) (Set.Icc 0 1) t0 := by
  classical
  let S := Set.Icc (0 : ℝ) 1
  have hu (v w : ℝ) (hv : v ∈ Set.Ioo (0 : ℝ) 1) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
      Set.uIcc v w ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro y hy
    rcases Set.mem_uIcc.mp hy with h | h
    · exact ⟨hv.1.trans_le h.1,h.2.trans_lt hw.2⟩
    · exact ⟨hw.1.trans_le h.1,h.2.trans_lt hv.2⟩
  have hex (t : ℝ) : ∃ c : ℝ, t ∈ S → c ∈ Set.uIcc (γ t0) (γ t) ∧
      F (t,γ t) - F (t,γ t0) = Fy (t,c) * (γ t-γ t0) := by
    by_cases ht : t ∈ S
    · have hsub : Set.uIcc (γ t0) (γ t) ⊆ Set.Ioo (0 : ℝ) 1 :=
        hu _ _ (hBand t0 ht0) (hBand t ht)
      have hcont : ContinuousOn (fun y => Fy (t,y)) (Set.Icc (0 : ℝ) 1) :=
        hFy.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨ht,hy⟩)
      have hi : IntervalIntegrable (fun y => Fy (t,y)) volume (γ t0) (γ t) :=
        (hcont.mono (fun y hy => Set.Ioo_subset_Icc_self (hsub hy))).intervalIntegrable
      have hFTC : (∫ y in γ t0..γ t, Fy (t,y)) = F (t,γ t)-F (t,γ t0) := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => F (t,y)) _ hi
        intro y hy
        exact (hD_y t ht y (Set.Ioo_subset_Icc_self (hsub hy))).hasDerivAt
          (Icc_mem_nhds (hsub hy).1 (hsub hy).2)
      obtain ⟨c,hc,hI⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg
        (g := fun _ : ℝ => (1 : ℝ)) (μ := volume)
        (hcont.mono (fun y hy => Set.Ioo_subset_Icc_self (hsub hy)))
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (γ t0) (γ t))
        (fun _ _ => by norm_num)
      refine ⟨c,fun _ => ⟨hc,?_⟩⟩
      rw [← hFTC]
      simpa only [mul_one,intervalIntegral.integral_const,smul_eq_mul] using hI
    · exact ⟨γ t0,fun h => False.elim (ht h)⟩
  choose c hc using hex
  let L := 𝓝[S \ {t0}] t0
  have hmem : ∀ᶠ t in L, t ∈ S \ {t0} := self_mem_nhdsWithin
  have hγL : Tendsto γ L (𝓝 (γ t0)) :=
    hDγ.continuousWithinAt.mono_left (nhdsWithin_mono t0 Set.sdiff_subset)
  have hcL : Tendsto c L (𝓝 (γ t0)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hγL) ε hε,hmem] with t ht htin
    have hh : dist (c t) (γ t0) ≤ dist (γ t) (γ t0) := by
      simpa only [dist_comm] using Real.dist_left_le_of_mem_uIcc (hc t htin.1).1
    exact hh.trans_lt ht
  have hid : Tendsto (fun t : ℝ => t) L (𝓝 t0) := tendsto_id.mono_right nhdsWithin_le_nhds
  have hPair : Tendsto (fun t => (t,c t)) L
      (𝓝[(S ×ˢ Set.Icc (0 : ℝ) 1)] (t0,γ t0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [← nhds_prod_eq] using hid.prodMk hcL
    · filter_upwards [hmem] with t ht
      exact ⟨ht.1,Set.Ioo_subset_Icc_self
        (hu _ _ (hBand t0 ht0) (hBand t ht.1) (hc t ht.1).1)⟩
  have hFyL : Tendsto (fun t => Fy (t,c t)) L (𝓝 (Fy (t0,γ t0))) :=
    (show Tendsto Fy (𝓝[(S ×ˢ Set.Icc (0 : ℝ) 1)] (t0,γ t0))
      (𝓝 (Fy (t0,γ t0))) from
      hFy (t0,γ t0) ⟨ht0,Set.Ioo_subset_Icc_self (hBand t0 ht0)⟩).comp hPair
  have hFt := hasDerivWithinAt_iff_tendsto_slope.mp hDt
  have hγt := hasDerivWithinAt_iff_tendsto_slope.mp hDγ
  have hlim := hFt.add (hFyL.mul hγt)
  have hEq : slope (fun t => F (t,γ t)) t0 =ᶠ[L]
      (fun t => slope (fun t => F (t,γ t0)) t0 t + Fy (t,c t) * slope γ t0 t) := by
    filter_upwards [hmem] with t ht
    have hh := (hc t ht.1).2
    have hne : t-t0 ≠ 0 := sub_ne_zero.mpr ht.2
    rw [slope_def_field,slope_def_field,slope_def_field]
    field_simp
    nlinarith [hh]
  exact hasDerivWithinAt_iff_tendsto_slope.mpr (hlim.congr' hEq.symm)
/-- Assume [existence of outcome derivatives through order three and treatment derivatives of those sections, with joint physical-section continuity and uniform bounds for treatment order below two and outcome order below four (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hm), and [the quantitative bound `n < 3`](hyp:hn), and [the quantified membership and closure requirements `∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Set.Ioo (0 : ℝ) 1`](hyp:hBand), and [membership or inclusion `t0 ∈ Set.Icc (0 : ℝ) 1`](hyp:ht0), and [the derivative identity `HasDerivWithinAt γ b (Set.Icc 0 1) t0`](hyp:hDγ). Then [The moving evaluation of the specified outcome derivative has the displayed within-derivative, including its treatment derivative and quantile-motion term](goal).

The conclusion in notation is `HasDerivWithinAt (fun t => iteratedDerivWithin n (fun y => p ((x, t), y)) (Set.Icc 0 1) (γ t)) (derivWithin (fun t => iteratedDerivWithin n (fun y => p ((x, t), y)) (Set.Icc 0 1) (γ t0)) (Set.Icc 0 1) t0 + iteratedDerivWithin (n + 1) (fun y => p ((x, t0), y)) (Set.Icc 0 1) (γ t0) * b) (Set.Icc 0 1) t0`. -/
lemma mixed_moving_section_derivative {X : Type*} (p : (X × ℝ) × ℝ → ℝ)
    (hm : Assumptions.EqdDensityMixedDerivatives p) (x : X) (n : ℕ) (hn : n < 3)
    (γ : ℝ → ℝ) (hBand : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Set.Ioo (0 : ℝ) 1)
    (t0 b : ℝ) (ht0 : t0 ∈ Set.Icc (0 : ℝ) 1)
    (hDγ : HasDerivWithinAt γ b (Set.Icc 0 1) t0) :
    HasDerivWithinAt
      (fun t => iteratedDerivWithin n (fun y => p ((x,t),y)) (Set.Icc 0 1) (γ t))
      (derivWithin (fun t => iteratedDerivWithin n (fun y => p ((x,t),y)) (Set.Icc 0 1) (γ t0))
        (Set.Icc 0 1) t0 +
        iteratedDerivWithin (n+1) (fun y => p ((x,t0),y)) (Set.Icc 0 1) (γ t0) * b)
      (Set.Icc 0 1) t0 := by
  obtain ⟨_C,hC⟩ := hm (0 : Fin 2) (⟨n,by omega⟩ : Fin 4)
  have hFy := EqdAnchorComponents.mixed_continuity p hm x (0 : Fin 2) (⟨n+1,by omega⟩ : Fin 4)
  simp only [Fin.val_zero,iteratedDerivWithin_zero] at hFy
  apply moving_section_derivative (fun z => iteratedDerivWithin n (fun y => p ((x,z.1),y)) (Set.Icc 0 1) z.2) _ γ hFy
    (fun t ht y hy => ((hC x).1 t ht y hy).1 hn) hBand t0 _ b ht0 _ hDγ
  exact ((hC x).1 t0 ht0 (γ t0) (Set.Ioo_subset_Icc_self (hBand t0 ht0))).2 rfl
/-- Assume [existence, continuity, and bounds of the EQD mixed density derivatives (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hm); [the numerical bounds `n < 3`](hyp:hn); [continuous differentiability to the indicated order on the indicated set (`ContDiffOn ℝ 1 γ (Set.Icc 0 1)`)](hyp:hγ); [the quantified membership requirements `∀ t ∈ Set.Icc 0 1, γ t ∈ Set.Ioo 0 1`](hyp:hBand). Then [The indicated iterated outcome derivative evaluated along the moving quantile is continuously differentiable in physical dose](goal).

In notation: `ContDiffOn ℝ 1 (fun t => iteratedDerivWithin n (fun y => p ((x, t), y)) (Set.Icc 0 1) (γ t)) (Set.Icc 0 1)`. -/
lemma mixed_moving_section_C1 {X : Type*} (p : (X × ℝ) × ℝ → ℝ)
    (hm : Assumptions.EqdDensityMixedDerivatives p) (x : X) (n : ℕ) (hn : n < 3)
    (γ : ℝ → ℝ) (hγ : ContDiffOn ℝ 1 γ (Set.Icc (0 : ℝ) 1))
    (hBand : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Set.Ioo (0 : ℝ) 1) :
    ContDiffOn ℝ 1
      (fun t => iteratedDerivWithin n (fun y => p ((x,t),y)) (Set.Icc 0 1) (γ t))
      (Set.Icc (0 : ℝ) 1) := by
  have htCont := EqdAnchorComponents.mixed_continuity p hm x (1 : Fin 2) (⟨n,by omega⟩ : Fin 4)
  have hyCont := EqdAnchorComponents.mixed_continuity p hm x (0 : Fin 2) (⟨n+1,by omega⟩ : Fin 4)
  simp only [Fin.val_one,iteratedDerivWithin_one] at htCont
  simp only [Fin.val_zero,iteratedDerivWithin_zero] at hyCont
  have hDγ := (hγ.differentiableOn (by norm_num))
  have hγprime := (contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mp hγ |>.2
  have hD (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :=
    mixed_moving_section_derivative p hm x n hn γ hBand t _ ht (hDγ t ht).hasDerivWithinAt
  have htComp := htCont.comp (continuousOn_id.prodMk hγ.continuousOn)
    (fun t ht => ⟨ht,Set.Ioo_subset_Icc_self (hBand t ht)⟩)
  have hyComp := hyCont.comp (continuousOn_id.prodMk hγ.continuousOn)
    (fun t ht => ⟨ht,Set.Ioo_subset_Icc_self (hBand t ht)⟩)
  apply (contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mpr
  refine ⟨fun t ht => (hD t ht).differentiableWithinAt,?_⟩
  exact (htComp.add (hyComp.mul hγprime)).congr
    (fun t ht => (hD t ht).derivWithin (uniqueDiffOn_Icc_zero_one t ht))
-- keep: Currently unused saved-checkpoint/API compatibility endpoint anchor_mixed_at_quantile_C1 in EqdTreatmentComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [positivity `0 < q ∧ q < 1`](hyp:hq), and [the density representation `RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p`](hyp:hp), and [twice within-differentiable treatment sections and once within-differentiable outcome sections at all physical points (`Assumptions.EqdDensityDifferentiability p`)](hyp:hc), and [positive lower and upper density bounds holding almost everywhere under the triple reference (`Assumptions.EqdDensityBounds μX p l u`)](hyp:hb), and [positive treatment and first two outcome derivative budgets bounding their actual within-derivatives almost everywhere (`Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂`)](hyp:hd), and [existence of outcome derivatives through order three and treatment derivatives of those sections, with joint physical-section continuity and uniform bounds for treatment order below two and outcome order below four (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hmixed), and [the quantitative bound `n < 3`](hyp:hn). Then [For every covariate, the specified outcome-derivative section of the anchor evaluated at its actual conditional quantile is C1 in treatment on the closed unit interval](goal).

The conclusion in notation is `have pa := eqdAnchorDensity μX P l u CX CY₁ CY₂; ∀ (x : X), ContDiffOn ℝ 1 (fun t => iteratedDerivWithin n (fun y => pa ((x, t), y)) (Set.Icc 0 1) (eqdQuantileRaw pa q (x, t))) (Set.Icc 0 1)`. -/
lemma anchor_mixed_at_quantile_C1 {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) (n : ℕ) (hn : n < 3) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∀ x, ContDiffOn ℝ 1
      (fun t => iteratedDerivWithin n (fun y => pa ((x,t),y)) (Set.Icc 0 1) (eqdQuantileRaw pa q (x,t)))
      (Set.Icc (0 : ℝ) 1) := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨_hs,_hcpa,hmpa,_hB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  obtain ⟨r,hr,_hsmall,hBand⟩ := EqdInvariantMeasurableComponents.anchor_quantile_common_band
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  change ∀ x, ContDiffOn ℝ 1
    (fun t => iteratedDerivWithin n (fun y => pa ((x,t),y)) (Set.Icc 0 1) (eqdQuantileRaw pa q (x,t)))
    (Set.Icc (0 : ℝ) 1)
  intro x
  apply mixed_moving_section_C1 pa hmpa x n hn _
    (anchor_quantile_C1 μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed x)
  intro t ht
  have hh := hBand x t ht
  constructor <;> linarith [hh.1,hh.2]
/-- With [joint continuity and uniform bounds for treatment orders zero and one and outcome orders zero through three, with the specified successive within-derivative identities for `p`](hyp:hm); [the strict bound `n < 3`](hyp:hn); [for every `(x : X)`, continuous differentiability of `(γ x)` on `(Icc 0 1)`](hyp:hγ); [for every `(x : X)`, for every `t ∈ Icc 0 1`, membership of `γ x t` in `Ioo 0 1`](hyp:hBand); [nonnegativity of `K`](hyp:hK); [for every `(x : X)`, for every `t ∈ Icc 0 1`, the bound `|derivWithin (γ x) (Icc 0 1) t| ≤ K`](hyp:hBound), [The conclusion gives existence of `C` such that nonnegativity of `C` and for every `(x : X)`, for every `t ∈ Icc 0 1`, the bound `|derivWithin (fun v => iteratedDerivWithin n (fun y => p ((x, v), y)) (Icc 0 1) (γ x v)) (Icc 0 1) t| ≤ C`](goal). -/
lemma mixed_moving_section_uniform_bound {X : Type*} (p : (X × ℝ) × ℝ → ℝ)
    (hm : Assumptions.EqdDensityMixedDerivatives p) (n : ℕ) (hn : n < 3)
    (γ : X → ℝ → ℝ) (hγ : ∀ x, ContDiffOn ℝ 1 (γ x) (Set.Icc (0 : ℝ) 1))
    (hBand : ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → γ x t ∈ Set.Ioo (0 : ℝ) 1)
    (K : ℝ) (hK : 0 ≤ K)
    (hBound : ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → |derivWithin (γ x) (Set.Icc 0 1) t| ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
      |derivWithin (fun v => iteratedDerivWithin n (fun y => p ((x,v),y)) (Set.Icc 0 1) (γ x v))
        (Set.Icc 0 1) t| ≤ C := by
  obtain ⟨Cx,hCx⟩ := hm (1 : Fin 2) (⟨n,by omega⟩ : Fin 4)
  obtain ⟨Cy,hCy⟩ := hm (0 : Fin 2) (⟨n+1,by omega⟩ : Fin 4)
  refine ⟨|Cx|+|Cy| * K,by positivity,?_⟩
  intro x t ht
  have hD := mixed_moving_section_derivative p hm x n hn (γ x) (hBand x) t _ ht
    (((hγ x).differentiableOn (by norm_num)) t ht).hasDerivWithinAt
  have hxB := (hCx x).2.2 t ht (γ x t) (Set.Ioo_subset_Icc_self (hBand x t ht))
  have hyB := (hCy x).2.2 t ht (γ x t) (Set.Ioo_subset_Icc_self (hBand x t ht))
  simp only [Fin.val_one,iteratedDerivWithin_one] at hxB
  simp only [Fin.val_zero,iteratedDerivWithin_zero] at hyB
  rw [hD.derivWithin (uniqueDiffOn_Icc_zero_one t ht)]
  calc
    _ ≤ |derivWithin (fun v => iteratedDerivWithin n (fun y => p ((x,v),y)) (Set.Icc 0 1) (γ x t)) (Set.Icc 0 1) t| +
      |iteratedDerivWithin (n+1) (fun y => p ((x,t),y)) (Set.Icc 0 1) (γ x t) * derivWithin (γ x) (Set.Icc 0 1) t| := abs_add_le _ _
    _ ≤ |Cx|+|Cy| * K := by
      rw [abs_mul]
      exact add_le_add (hxB.trans (le_abs_self Cx))
        (mul_le_mul (hyB.trans (le_abs_self Cy)) (hBound x t ht) (abs_nonneg _) (abs_nonneg _))
-- keep: Currently unused saved-checkpoint/API compatibility endpoint anchor_mixed_at_quantile_bound in EqdTreatmentComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [`q` is positive and `q` is strictly less than `1`](hyp:hq); [`p` represents the density of `P` relative to `((μX.prod intervalReference).prod intervalReference)`](hyp:hp); [`p` has two genuine treatment derivatives and one genuine outcome derivative within the closed unit intervals](hyp:hc); [the positive constants `l u` bound `p` almost everywhere under the product reference based on `μX`](hyp:hb); [the positive budgets `CX CY₁ CY₂` bound the treatment, first outcome, and second outcome derivatives of `p` almost everywhere under the reference based on `μX`](hyp:hd); [`p` has the specified mixed treatment orders zero to one and outcome orders zero to three, with continuous uniformly bounded mixed sections and the required genuine within derivatives](hyp:hmixed); [`n` is strictly less than `3`](hyp:hn). Then [The treatment derivative of the stated iterated outcome derivative evaluated at the moving anchor quantile has one finite nonnegative bound uniform over covariates and physical treatments](goal). -/
lemma anchor_mixed_at_quantile_bound {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) (n : ℕ) (hn : n < 3) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
      |derivWithin (fun v => iteratedDerivWithin n (fun y => pa ((x,v),y)) (Set.Icc 0 1)
        (eqdQuantileRaw pa q (x,v))) (Set.Icc 0 1) t| ≤ C := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨_hs,_hcpa,hmpa,_hB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  obtain ⟨r,hr,_hsmall,hBand⟩ := EqdInvariantMeasurableComponents.anchor_quantile_common_band
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  have hK : 0 ≤ 2*CX/l := div_nonneg (mul_nonneg (by norm_num) hd.1.le) hb.1.le
  have hγBand (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      eqdQuantileRaw pa q (x,t) ∈ Set.Ioo (0 : ℝ) 1 := by
    have hh := hBand x t ht
    constructor <;> linarith [hh.1,hh.2]
  have hγBound (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      |derivWithin (fun v => eqdQuantileRaw pa q (x,v)) (Set.Icc 0 1) t| ≤ 2*CX/l := by
    have hh := EqdGammaX1DerivativeRegularAnchor μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed x t ht
    rw [hh.1.derivWithin (uniqueDiffOn_Icc_zero_one t ht)]
    exact hh.2
  exact mixed_moving_section_uniform_bound pa hmpa n hn (fun x t => eqdQuantileRaw pa q (x,t))
    (anchor_quantile_C1 μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed) hγBand (2*CX/l) hK hγBound
/-- Assume [existence of outcome derivatives through order three and treatment derivatives of those sections, with joint physical-section continuity and uniform bounds for treatment order below two and outcome order below four (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hm), and [the quantitative bound `n < 3`](hyp:hn), and [the order of continuous differentiability specified by `ContDiffOn ℝ 1 γ (Set.Icc (0 : ℝ) 1)`](hyp:hγ), and [the quantified membership and closure requirements `∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Set.Ioo (0 : ℝ) 1`](hyp:hBand), and [membership or inclusion `y ∈ Set.Ioo (0 : ℝ) 1`](hyp:hy). Then [The moving segment average is C1 in treatment, has the displayed within-derivative, and satisfies the stated derivative bound](goal).

The conclusion in notation is `ContDiffOn ℝ 1 (fun t => ∫ (s : ℝ) in 0..1, iteratedDerivWithin n (fun z => p ((x, t), z)) (Set.Icc 0 1) (γ t + s * (y - γ t))) (Set.Icc 0 1) ∧ ∀ t ∈ Set.Icc 0 1, HasDerivWithinAt (fun t => ∫ (s : ℝ) in 0..1, iteratedDerivWithin n (fun v => p ((x, t), v)) (Set.Icc 0 1) (γ t + s * (y - γ t))) (∫ (s : ℝ) in 0..1, derivWithin (fun v => iteratedDerivWithin n (fun w => p ((x, v), w)) (Set.Icc 0 1) (γ t + s * (y - γ t))) (Set.Icc 0 1) t + iteratedDerivWithin (n + 1) (fun v => p ((x, t), v)) (Set.Icc 0 1) (γ t + s * (y - γ t)) * ((1 - s) * derivWithin γ (Set.Icc 0 1) t)) (Set.Icc 0 1) t`. -/
lemma moving_segment_average_regular {X : Type*} (p : (X × ℝ) × ℝ → ℝ)
    (hm : Assumptions.EqdDensityMixedDerivatives p) (x : X) (n : ℕ) (hn : n < 3)
    (γ : ℝ → ℝ) (hγ : ContDiffOn ℝ 1 γ (Set.Icc (0 : ℝ) 1))
    (hBand : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Set.Ioo (0 : ℝ) 1)
    (y : ℝ) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    ContDiffOn ℝ 1 (fun t => ∫ s in (0 : ℝ)..1,
      iteratedDerivWithin n (fun z => p ((x,t),z)) (Set.Icc 0 1) (γ t+s*(y-γ t)))
      (Set.Icc (0 : ℝ) 1) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun t => ∫ s in (0 : ℝ)..1,
        iteratedDerivWithin n (fun v => p ((x,t),v)) (Set.Icc 0 1) (γ t+s*(y-γ t)))
      (∫ s in (0 : ℝ)..1,
        derivWithin (fun v => iteratedDerivWithin n (fun w => p ((x,v),w)) (Set.Icc 0 1)
          (γ t+s*(y-γ t))) (Set.Icc 0 1) t +
        iteratedDerivWithin (n+1) (fun v => p ((x,t),v)) (Set.Icc 0 1) (γ t+s*(y-γ t)) *
          ((1-s)*derivWithin γ (Set.Icc 0 1) t)) (Set.Icc 0 1) t := by
  let S := Set.Icc (0 : ℝ) 1
  let ν : Measure ℝ := volume.restrict S
  have : IsFiniteMeasure ν := by dsimp only [ν,S]; infer_instance
  let z : ℝ × ℝ → ℝ := fun ts => γ ts.1+ts.2*(y-γ ts.1)
  have hzBand (t s : ℝ) (ht : t ∈ S) (hs : s ∈ S) : z (t,s) ∈ Set.Ioo (0 : ℝ) 1 := by
    exact (convex_Ioo (0 : ℝ) 1).add_smul_sub_mem (hBand t ht) hy hs
  have hγprime := (contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mp hγ |>.2
  have hγComp : ContinuousOn (fun ts : ℝ × ℝ => γ ts.1) (S ×ˢ S) :=
    hγ.continuousOn.comp continuous_fst.continuousOn (fun _ h => h.1)
  have hz : ContinuousOn z (S ×ˢ S) :=
    hγComp.add (continuous_snd.continuousOn.mul (continuousOn_const.sub hγComp))
  have hzmap : ContinuousOn (fun ts : ℝ × ℝ => (ts.1,z ts)) (S ×ˢ S) :=
    continuous_fst.continuousOn.prodMk hz
  have hmaps : Set.MapsTo (fun ts : ℝ × ℝ => (ts.1,z ts)) (S ×ˢ S) (S ×ˢ S) :=
    fun ts hts => ⟨hts.1,Set.Ioo_subset_Icc_self (hzBand ts.1 ts.2 hts.1 hts.2)⟩
  let F : ℝ × ℝ → ℝ := fun ts => iteratedDerivWithin n (fun v => p ((x,ts.1),v)) S (z ts)
  let D : ℝ × ℝ → ℝ := fun ts =>
    derivWithin (fun t => iteratedDerivWithin n (fun v => p ((x,t),v)) S (z ts)) S ts.1 +
      iteratedDerivWithin (n+1) (fun v => p ((x,ts.1),v)) S (z ts) *
        ((1-ts.2)*derivWithin γ S ts.1)
  have hbase := EqdAnchorComponents.mixed_continuity p hm x (0 : Fin 2) (⟨n,by omega⟩ : Fin 4)
  have htx := EqdAnchorComponents.mixed_continuity p hm x (1 : Fin 2) (⟨n,by omega⟩ : Fin 4)
  have hyy := EqdAnchorComponents.mixed_continuity p hm x (0 : Fin 2) (⟨n+1,by omega⟩ : Fin 4)
  simp only [Fin.val_zero,iteratedDerivWithin_zero] at hbase hyy
  simp only [Fin.val_one,iteratedDerivWithin_one] at htx
  have hF : ContinuousOn F (S ×ˢ S) := hbase.comp hzmap hmaps
  have hD : ContinuousOn D (S ×ˢ S) :=
    (htx.comp hzmap hmaps).add ((hyy.comp hzmap hmaps).mul
      ((continuousOn_const.sub continuous_snd.continuousOn).mul
        (hγprime.comp continuous_fst.continuousOn (fun _ h => h.1))))
  have hder (t s : ℝ) (ht : t ∈ S) (hs : s ∈ S) :
      HasDerivWithinAt (fun t => F (t,s)) (D (t,s)) S t := by
    have hγD := ((hγ.differentiableOn (by norm_num)) t ht).hasDerivWithinAt
    have hzD : HasDerivWithinAt (fun t => z (t,s)) ((1-s)*derivWithin γ S t) S t := by
      have hh := hγD.add (((hasDerivWithinAt_const t S y).sub hγD).const_mul s)
      convert hh using 1 <;> first | rfl | ring
    exact mixed_moving_section_derivative p hm x n hn (fun t => z (t,s))
      (fun t ht => hzBand t s ht hs) t _ ht hzD
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hD
  have hInt (t : ℝ) (ht : t ∈ S) : Integrable (fun s => F (t,s)) ν :=
    (hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun s hs => ⟨ht,hs⟩)).integrableOn_Icc
  have hID (t : ℝ) (ht : t ∈ S) :
      HasDerivWithinAt (fun t => ∫ s, F (t,s) ∂ν) (∫ s, D (t,s) ∂ν) S t := by
    apply EqdImplicitComponents.integral_hasDerivWithinAt_of_dominated_slopes ν S t ht
      (fun t s => F (t,s)) (fun s => D (t,s)) |C| hInt _ _ (integrable_const _)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact hder t s ht hs
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      intro a ha b hb
      have hh := Convex.norm_image_sub_le_of_norm_derivWithin_le
        (fun t ht => (hder t s ht hs).differentiableWithinAt)
        (fun t ht => by
          rw [(hder t s ht hs).derivWithin (uniqueDiffOn_Icc_zero_one t ht)]
          exact (hC (t,s) ⟨ht,hs⟩).trans (le_abs_self C)) (convex_Icc (0 : ℝ) 1) hb ha
      simpa only [Real.norm_eq_abs] using hh
  have hDc := moving_prefix_continuous D hD (fun _ => 1) continuousOn_const (fun _ _ => by norm_num)
  have hEq (g : ℝ → ℝ) : (∫ s, g s ∂ν) = ∫ s in (0 : ℝ)..1, g s := by
    dsimp only [ν,S]
    rw [intervalIntegral.integral_of_le (by norm_num),← integral_Icc_eq_integral_Ioc]
  have hDc' : ContinuousOn (fun t => ∫ s, D (t,s) ∂ν) S := by
    simp_rw [hEq]
    exact hDc
  have hA : ContDiffOn ℝ 1 (fun t => ∫ s, F (t,s) ∂ν) S := by
    apply (contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mpr
    exact ⟨fun t ht => (hID t ht).differentiableWithinAt,
      hDc'.congr (fun t ht => (hID t ht).derivWithin (uniqueDiffOn_Icc_zero_one t ht))⟩
  constructor
  · simpa only [hEq,F,z,S] using hA
  · intro t ht
    simpa only [hEq,F,D,z,S] using hID t ht
/-- Assume [`p` has the specified mixed treatment orders zero to one and outcome orders zero to three, with continuous uniformly bounded mixed sections and the required genuine within derivatives](hyp:hm); [`γ` is C`1` on `(Set.Icc (0 : ℝ) 1)` over `ℝ`](hyp:hγ); [for every `t ∈ Set.Icc (0 : ℝ) 1`, `γ t` belongs to `Set.Ioo (0 : ℝ) 1`](hyp:hBand); [`y` belongs to `Set.Ioo (0 : ℝ) 1`](hyp:hy); [`l` is positive](hyp:hl); [for every `t ∈ Set.Icc (0 : ℝ) 1`, for every `v ∈ Set.Icc (0 : ℝ) 1`, `l` is at most `p ((x,t),v)`](hyp:hLower). Then [The mixed lambda family is C1 in the treatment parameter on the closed unit interval](goal). -/
lemma mixed_lambda_treatment_C1 {X : Type*} (p : (X × ℝ) × ℝ → ℝ)
    (hm : Assumptions.EqdDensityMixedDerivatives p) (x : X)
    (γ : ℝ → ℝ) (hγ : ContDiffOn ℝ 1 γ (Set.Icc (0 : ℝ) 1))
    (hBand : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Set.Ioo (0 : ℝ) 1)
    (y l : ℝ) (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hl : 0 < l)
    (hLower : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, l ≤ p ((x,t),v)) :
    ContDiffOn ℝ 1 (fun t => Definitions.AlphaInvariantLambda (fun v => p ((x,t),v)) (γ t) y)
      (Set.Icc (0 : ℝ) 1) := by
  let A := fun t => ∫ s in (0 : ℝ)..1,
    iteratedDerivWithin 1 (fun v => p ((x,t),v)) (Set.Icc 0 1) (γ t+s*(y-γ t))
  let B := fun t => ∫ s in (0 : ℝ)..1, p ((x,t),γ t+s*(y-γ t))
  have hA : ContDiffOn ℝ 1 A (Set.Icc (0 : ℝ) 1) :=
    (moving_segment_average_regular p hm x 1 (by decide) γ hγ hBand y hy).1
  have hB : ContDiffOn ℝ 1 B (Set.Icc (0 : ℝ) 1) := by
    simpa only [iteratedDerivWithin_zero] using (moving_segment_average_regular p hm x 0 (by decide) γ hγ hBand y hy).1
  have hpC (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :=
    EqdInvariantMeasurableComponents.mixed_y_C3 p hm x t ht
  have hBlower (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : l ≤ B t :=
    EqdInvariantBoundsComponents.segment_average_lower _ (γ t) y l (hpC t ht).continuousOn
      (Set.Ioo_subset_Icc_self (hBand t ht)) (Set.Ioo_subset_Icc_self hy) (hLower t ht)
  apply (hA.div hB (fun t ht => (hl.trans_le (hBlower t ht)).ne')).congr
  intro t ht
  rw [EqdInvariantBoundsComponents.lambda_eq_segment_ratio _ (γ t) y l
    ((hpC t ht).of_le (by norm_num)) (Set.Ioo_subset_Icc_self (hBand t ht))
    (Set.Ioo_subset_Icc_self hy) hl (hLower t ht)]
  change _ / B t = A t / B t
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hs
  have hv := (convex_Ioo (0 : ℝ) 1).add_smul_sub_mem (hBand t ht) hy hs'
  have hpd := (((hpC t ht).differentiableOn (by norm_num)) _ (Set.Ioo_subset_Icc_self hv)).differentiableAt
    (Icc_mem_nhds hv.1 hv.2)
  simpa only [iteratedDerivWithin_one,smul_eq_mul] using
    (hpd.derivWithin (uniqueDiffOn_Icc_zero_one _ (Set.Ioo_subset_Icc_self hv))).symm
/-- With [nonvanishing of `m`](hyp:hm), [The exact identity `Definitions.AlphaInvariantLambda (fun v => p v / m) a y = Definitions.AlphaInvariantLambda p a y` holds](goal). -/
lemma lambda_div_const (p : ℝ → ℝ) (a y m : ℝ) (hm : m ≠ 0) :
    Definitions.AlphaInvariantLambda (fun v => p v/m) a y = Definitions.AlphaInvariantLambda p a y := by
  have alg (v w : ℝ) : (v/m)/(w/m) = v/w := by
    by_cases hw : w = 0
    · simp [hw]
    · field_simp
  unfold Definitions.AlphaInvariantLambda
  by_cases hy : y = a
  · simp only [if_pos hy,deriv_div_const]
    exact alg _ _
  · simp only [if_neg hy,intervalIntegral.integral_div]
    rw [← sub_div]
    exact alg _ _
-- keep: Currently unused saved-checkpoint/API compatibility endpoint anchor_lambda_treatment_C1 in EqdTreatmentComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [positivity `0 < q ∧ q < 1`](hyp:hq), and [the density representation `RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p`](hyp:hp), and [twice within-differentiable treatment sections and once within-differentiable outcome sections at all physical points (`Assumptions.EqdDensityDifferentiability p`)](hyp:hc), and [positive lower and upper density bounds holding almost everywhere under the triple reference (`Assumptions.EqdDensityBounds μX p l u`)](hyp:hb), and [positive treatment and first two outcome derivative budgets bounding their actual within-derivatives almost everywhere (`Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂`)](hyp:hd), and [existence of outcome derivatives through order three and treatment derivatives of those sections, with joint physical-section continuity and uniform bounds for treatment order below two and outcome order below four (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hmixed). Then [For every covariate and interior physical outcome, the normalized anchor alpha-invariant lambda coefficient evaluated at the actual anchor quantile is C1 throughout the closed treatment interval](goal).

The conclusion in notation is `have pa := eqdAnchorDensity μX P l u CX CY₁ CY₂; ∀ (x : X), ∀ y ∈ Set.Ioo 0 1, ContDiffOn ℝ 1 (fun t => Definitions.AlphaInvariantLambda (fun v => pa ((x, t), v) / eqdMarginal pa (x, t)) (eqdQuantileRaw pa q (x, t)) y) (Set.Icc 0 1)`. -/
lemma anchor_lambda_treatment_C1 {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∀ x y, y ∈ Set.Ioo (0 : ℝ) 1 → ContDiffOn ℝ 1
      (fun t => Definitions.AlphaInvariantLambda
        (fun v => pa ((x,t),v)/eqdMarginal pa (x,t)) (eqdQuantileRaw pa q (x,t)) y)
      (Set.Icc (0 : ℝ) 1) := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨hs,_hcpa,hmpa,hB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  obtain ⟨r,hr,_hsmall,hBand⟩ := EqdInvariantMeasurableComponents.anchor_quantile_common_band
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  dsimp only
  intro x y hy
  have hγBand (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : eqdQuantileRaw pa q (x,t) ∈ Set.Ioo (0 : ℝ) 1 := by
    have hh := hBand x t ht
    constructor <;> linarith [hh.1,hh.2]
  have hraw := mixed_lambda_treatment_C1 pa hmpa x _
    (anchor_quantile_C1 μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed x) hγBand y l hy hb.1
    (fun t ht v hv => (hB x t v ht hv).1)
  apply hraw.congr
  intro t ht
  have hmB := EqdInvariantBoundsComponents.section_marginal_bounds _ l u
    ((hs x).2.1 t ht).continuousOn (hB x t · ht ·)
  exact lambda_div_const _ _ _ _ (hb.1.trans_le hmB.1).ne'
/-- With [joint continuity and uniform bounds for treatment orders zero and one and outcome orders zero through three, with the specified successive within-derivative identities for `p`](hyp:hm); [the strict bound `n < 3`](hyp:hn); [for every `(x : X)`, continuous differentiability of `(γ x)` on `(Icc 0 1)`](hyp:hγ); [for every `(x : X)`, for every `t ∈ Icc 0 1`, membership of `γ x t` in `Ioo 0 1`](hyp:hBand); [nonnegativity of `K`](hyp:hK); [for every `(x : X)`, for every `t ∈ Icc 0 1`, the bound `|derivWithin (γ x) (Icc 0 1) t| ≤ K`](hyp:hBound), [The conclusion gives existence of `C` such that nonnegativity of `C` and for every `(x : X)`, for every `y ∈ Ioo 0 1`, for every `t ∈ Icc 0 1`, the bound `|derivWithin (fun v => ∫ (s : ℝ) in 0..1, iteratedDerivWithin n (fun w => p ((x, v), w)) (Icc 0 1) (γ x v + s * (y - γ x v))) (Icc 0 1) t| ≤ C`](goal). -/
lemma moving_segment_average_uniform_bound {X : Type*} (p : (X × ℝ) × ℝ → ℝ)
    (hm : Assumptions.EqdDensityMixedDerivatives p) (n : ℕ) (hn : n < 3)
    (γ : X → ℝ → ℝ) (hγ : ∀ x, ContDiffOn ℝ 1 (γ x) (Set.Icc (0 : ℝ) 1))
    (hBand : ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → γ x t ∈ Set.Ioo (0 : ℝ) 1)
    (K : ℝ) (hK : 0 ≤ K)
    (hBound : ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → |derivWithin (γ x) (Set.Icc 0 1) t| ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, y ∈ Set.Ioo (0 : ℝ) 1 → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |derivWithin (fun v => ∫ s in (0 : ℝ)..1,
        iteratedDerivWithin n (fun w => p ((x,v),w)) (Set.Icc 0 1) (γ x v+s*(y-γ x v)))
        (Set.Icc 0 1) t| ≤ C := by
  obtain ⟨Cx,hCx⟩ := hm (1 : Fin 2) (⟨n,by omega⟩ : Fin 4)
  obtain ⟨Cy,hCy⟩ := hm (0 : Fin 2) (⟨n+1,by omega⟩ : Fin 4)
  let C := |Cx| + |Cy| * K
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro x y hy t ht
  have hD := (moving_segment_average_regular p hm x n hn (γ x) (hγ x) (hBand x) y hy).2 t ht
  rw [hD.derivWithin (uniqueDiffOn_Icc_zero_one t ht)]
  have hInt := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := C)
    (f := fun s => derivWithin (fun v => iteratedDerivWithin n (fun w => p ((x,v),w)) (Set.Icc 0 1)
      (γ x t+s*(y-γ x t))) (Set.Icc 0 1) t +
        iteratedDerivWithin (n+1) (fun w => p ((x,t),w)) (Set.Icc 0 1) (γ x t+s*(y-γ x t)) *
          ((1-s)*derivWithin (γ x) (Set.Icc 0 1) t)) (fun s hs => by
      have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨by simpa using hs.1.le,by simpa using hs.2⟩
      have hz := (convex_Ioo (0 : ℝ) 1).add_smul_sub_mem (hBand x t ht) hy hs'
      have hxB := (hCx x).2.2 t ht _ (Set.Ioo_subset_Icc_self hz)
      have hyB := (hCy x).2.2 t ht _ (Set.Ioo_subset_Icc_self hz)
      simp only [Fin.val_one,iteratedDerivWithin_one,smul_eq_mul] at hxB
      simp only [Fin.val_zero,iteratedDerivWithin_zero,smul_eq_mul] at hyB
      have hFactor : |(1-s)*derivWithin (γ x) (Set.Icc 0 1) t| ≤ K := by
        rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hs'.2)]
        exact (mul_le_mul (by linarith [hs'.1] : 1-s ≤ 1) (hBound x t ht) (abs_nonneg _) (by norm_num)).trans_eq (one_mul K)
      rw [Real.norm_eq_abs]
      exact (abs_add_le _ _).trans (add_le_add (hxB.trans (le_abs_self Cx))
        (by rw [abs_mul]; exact mul_le_mul (hyB.trans (le_abs_self Cy)) hFactor (abs_nonneg _) (abs_nonneg _))))
  simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one] using hInt
end Papers.GeneralFunctional.EqdTreatmentComponents
