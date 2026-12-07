module
public import Papers.GeneralFunctional.Helpers.EQDQuantile
public import Mathlib.Analysis.Calculus.Deriv.Slope
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.EqdInvariantMeasurableComponents
/-- With [monotonicity of `F` on `(Icc 0 1)`](hyp:hF); [the equality `F 0 = 0`](hyp:h0); [the equality `F 1 = 1`](hyp:h1), [Extending F by zero below zero and by one above one gives a nondecreasing function on the whole real line](goal). -/
lemma capped_monotone (F : ℝ → ℝ) (hF : MonotoneOn F (Set.Icc (0 : ℝ) 1))
    (h0 : F 0 = 0) (h1 : F 1 = 1) :
    Monotone (fun y => if y < 0 then 0 else if 1 < y then 1 else F y) := by
  let c : ℝ → ℝ := fun y => max 0 (min 1 y)
  have hc (y : ℝ) : c y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  have hEq (y : ℝ) : (if y < 0 then 0 else if 1 < y then 1 else F y) = F (c y) := by
    by_cases hy0 : y < 0
    · simp only [c,if_pos hy0,min_eq_right (by linarith : y ≤ 1),max_eq_left hy0.le,h0]
    · by_cases hy1 : 1 < y
      · simp only [c,if_neg hy0,if_pos hy1,min_eq_left hy1.le,max_eq_right (by norm_num : (0 : ℝ) ≤ 1),h1]
      · simp only [c,if_neg hy0,if_neg hy1,min_eq_right (le_of_not_gt hy1),max_eq_right (le_of_not_gt hy0)]
  intro a b hab
  dsimp only
  rw [hEq a,hEq b]
  exact hF (hc a) (hc b) (max_le_max le_rfl (min_le_min le_rfl hab))
/-- Assume [`f` is continuous on `(Set.Icc (0 : ℝ) 1)`](hyp:hf); [for every `y ∈ Set.Icc (0 : ℝ) 1`, `f y` is positive](hyp:hpos); [`q` is positive and `q` is strictly less than `1`](hyp:hq). Then [The normalized capped CDF is monotone and continuous, and its level set above `q` is nonempty and bounded below](goal). -/
lemma normalized_cdf_properties (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hpos : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < f y) (q : ℝ) (hq : 0 < q ∧ q < 1) :
    let m := ∫ y in (0 : ℝ)..1, f y
    let G := fun y => if y < 0 then 0 else if 1 < y then 1 else (∫ v in (0 : ℝ)..y, f v) / m
    Monotone G ∧ Continuous G ∧ {y : ℝ | q ≤ G y}.Nonempty ∧ BddBelow {y : ℝ | q ≤ G y} := by
  obtain ⟨hC,hM,hI⟩ := EqdAnchorComponents.prefix_properties hf hpos
  let m := ∫ y in (0 : ℝ)..1, f y
  let F := fun y => (∫ v in (0 : ℝ)..y, f v) / m
  let G := fun y => if y < 0 then 0 else if 1 < y then 1 else F y
  have hFC : ContinuousOn F (Set.Icc (0 : ℝ) 1) := by
    apply (hC.mul (continuousOn_const : ContinuousOn (fun _ : ℝ => m⁻¹) (Set.Icc 0 1))).congr
    intro y _hy
    exact div_eq_mul_inv _ _
  have hFM : MonotoneOn F (Set.Icc (0 : ℝ) 1) := by
    intro a ha b hb hab
    exact (div_le_div_iff_of_pos_right hI).mpr (hM.monotoneOn ha hb hab)
  have hF0 : F 0 = 0 := by simp [F]
  have hF1 : F 1 = 1 := div_self hI.ne'
  have hne : {y : ℝ | q ≤ G y}.Nonempty := by
    refine ⟨1,?_⟩
    change q ≤ if (1 : ℝ) < 0 then 0 else if 1 < 1 then 1 else F 1
    norm_num [hF1]
    exact hq.2.le
  have hbdd : BddBelow {y : ℝ | q ≤ G y} := by
    refine ⟨0,?_⟩
    intro y hy
    by_contra hn
    have hy0 : y < 0 := lt_of_not_ge hn
    change q ≤ if y < 0 then 0 else if 1 < y then 1 else F y at hy
    rw [if_pos hy0] at hy
    linarith [hq.1]
  exact ⟨capped_monotone F hFM hF0 hF1,UnivariateInvariantComponents.capped_continuous F hFC hF0 hF1,hne,hbdd⟩
/-- Assume [measurability of `p`](hyp:hp). Then [The clipped normalized prefix-integral CDF at the specified outcome is measurable in its parameter](goal).

The conclusion in notation is `Measurable fun z => if y < 0 then 0 else if 1 < y then 1 else (∫ (v : ℝ) in 0..y, p (z, v)) / ∫ (v : ℝ) in 0..1, p (z, v)`. -/
lemma measurable_normalized_cdf {E : Type*} [MeasurableSpace E]
    (p : E × ℝ → ℝ) (hp : Measurable p) (y : ℝ) :
    Measurable (fun z : E => if y < 0 then 0 else if 1 < y then 1 else
      (∫ v in (0 : ℝ)..y, p (z,v)) / (∫ v in (0 : ℝ)..1, p (z,v))) := by
  by_cases hy0 : y < 0
  · simpa only [if_pos hy0] using (measurable_const : Measurable (fun _ : E => (0 : ℝ)))
  · by_cases hy1 : 1 < y
    · simpa only [if_neg hy0,if_pos hy1] using (measurable_const : Measurable (fun _ : E => (1 : ℝ)))
    · simp only [if_neg hy0,if_neg hy1]
      have hN := WeakIntervalComponents.measurable_interval_integral p hp (fun _ => 0) (fun _ => y)
        measurable_const measurable_const (fun _ => le_of_not_gt hy0)
      have hD := WeakIntervalComponents.measurable_interval_integral p hp (fun _ => 0) (fun _ => 1)
        measurable_const measurable_const (fun _ => by norm_num)
      exact hN.div hD
/-- Assume [measurability of `p`](hyp:hp), and [the section continuity `∀ z, ContinuousOn (fun y => p (z,y)) (Set.Icc (0 : ℝ) 1)`](hyp:hc), and [positivity `0 < l`](hyp:hl), and [the quantified bounds and implications `∀ z y, y ∈ Set.Icc (0 : ℝ) 1 → l ≤ p (z,y)`](hyp:hL), and [positivity `0 < q ∧ q < 1`](hyp:hq). Then [The conditional quantile of the clipped normalized prefix-integral CDF is measurable in its parameter](goal).

The conclusion in notation is `Measurable fun z => StatLean.HypothesisTesting.quantile (fun y => if y < 0 then 0 else if 1 < y then 1 else (∫ (v : ℝ) in 0..y, p (z, v)) / ∫ (v : ℝ) in 0..1, p (z, v)) q`. -/
lemma measurable_conditional_quantile {E : Type*} [MeasurableSpace E]
    (p : E × ℝ → ℝ) (hp : Measurable p)
    (hc : ∀ z, ContinuousOn (fun y => p (z,y)) (Set.Icc (0 : ℝ) 1))
    (l q : ℝ) (hl : 0 < l) (hL : ∀ z y, y ∈ Set.Icc (0 : ℝ) 1 → l ≤ p (z,y))
    (hq : 0 < q ∧ q < 1) :
    Measurable (fun z => StatLean.HypothesisTesting.quantile
      (fun y => if y < 0 then 0 else if 1 < y then 1 else
        (∫ v in (0 : ℝ)..y, p (z,v)) / (∫ v in (0 : ℝ)..1, p (z,v))) q) := by
  apply measurable_of_Iic
  intro r
  have hEq : (fun z => StatLean.HypothesisTesting.quantile
      (fun y => if y < 0 then 0 else if 1 < y then 1 else
        (∫ v in (0 : ℝ)..y, p (z,v)) / (∫ v in (0 : ℝ)..1, p (z,v))) q) ⁻¹' Set.Iic r =
      {z | q ≤ if r < 0 then 0 else if 1 < r then 1 else
        (∫ v in (0 : ℝ)..r, p (z,v)) / (∫ v in (0 : ℝ)..1, p (z,v))} := by
    ext z
    obtain ⟨hmono,hcont,hne,hbdd⟩ := normalized_cdf_properties (fun y => p (z,y)) (hc z)
      (fun y hy => hl.trans_le (hL z y hy)) q hq
    exact StatLean.HypothesisTesting.quantile_le_iff hmono (fun y => hcont.continuousWithinAt) hne hbdd
  rw [hEq]
  exact measurableSet_le measurable_const (measurable_normalized_cdf p hp r)
/-- With [strict positivity of `l`](hyp:hl); [strict positivity of `u`](hyp:hu); [strict positivity of `q` and the strict bound `q < 1`](hyp:hq); [for every `(z : E)`, the bound `l * q / (2 * u) ≤ γ z` and the bound `γ z ≤ 1 - l * (1 - q) / (2 * u)`](hyp:hb), [The conclusion gives existence of `r` such that strict positivity of `r` and the bound `r ≤ 1 / 16` and for every `(z : E)`, the bound `4 * r ≤ γ z` and the bound `γ z ≤ 1 - 4 * r`](goal). -/
lemma uniform_quantile_band {E : Type*} (l u q : ℝ) (hl : 0 < l) (hu : 0 < u)
    (hq : 0 < q ∧ q < 1) (γ : E → ℝ)
    (hb : ∀ z, l * q / (2 * u) ≤ γ z ∧ γ z ≤ 1 - l * (1 - q) / (2 * u)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 16 ∧ ∀ z, 4 * r ≤ γ z ∧ γ z ≤ 1 - 4 * r := by
  let d := min (1 / 4 : ℝ) (min (l * q / (2 * u)) (l * (1 - q) / (2 * u)))
  have hd : 0 < d := lt_min (by norm_num)
    (lt_min (div_pos (mul_pos hl hq.1) (by positivity))
      (div_pos (mul_pos hl (sub_pos.mpr hq.2)) (by positivity)))
  let r := d / 4
  refine ⟨r,div_pos hd (by norm_num),?_,?_⟩
  · have hh : d ≤ 1 / 4 := min_le_left _ _
    dsimp only [r]
    linarith
  · intro z
    have hdl : d ≤ l * q / (2 * u) := (min_le_right _ _).trans (min_le_left _ _)
    have hdu : d ≤ l * (1 - q) / (2 * u) := (min_le_right _ _).trans (min_le_right _ _)
    dsimp only [r]
    exact ⟨by linarith [(hb z).1],by linarith [(hb z).2]⟩
/-- Assume [the numerical bounds `0 < q ∧ q < 1`](hyp:hq); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p`)](hyp:hp); [the EQD density differentiability requirements (`Assumptions.EqdDensityDifferentiability p`)](hyp:hc); [the EQD density lower and upper bounds (`Assumptions.EqdDensityBounds μX p l u`)](hyp:hb); [the EQD density derivative bounds (`Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂`)](hyp:hd); [existence, continuity, and bounds of the EQD mixed density derivatives (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hmixed). Then [The selected anchor quantile is measurable in covariates and physical dose](goal).

In notation: `Measurable fun z => eqdQuantileRaw (eqdAnchorDensity μX P l u CX CY₁ CY₂) q (z.1, ↑z.2)`. -/
lemma measurable_anchor_quantile {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    Measurable (fun z : X × Set.Icc (0 : ℝ) 1 =>
      eqdQuantileRaw (eqdAnchorDensity μX P l u CX CY₁ CY₂) q (z.1,z.2)) := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  have hpa : Measurable pa := (eqdAnchorDensity_represents μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed).1
  obtain ⟨hs,hcpa,hmpa,hB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  let f : (X × Set.Icc (0 : ℝ) 1) × ℝ → ℝ := fun z => pa ((z.1.1,z.1.2),z.2)
  have hmap : Measurable (fun z : (X × Set.Icc (0 : ℝ) 1) × ℝ => ((z.1.1,(z.1.2 : ℝ)),z.2)) :=
    (measurable_fst.fst.prodMk (measurable_subtype_coe.comp measurable_fst.snd)).prodMk measurable_snd
  have hfm : Measurable f := hpa.comp hmap
  have hfc (z : X × Set.Icc (0 : ℝ) 1) : ContinuousOn (fun y => f (z,y)) (Set.Icc (0 : ℝ) 1) :=
    ((hs z.1).2.1 z.2 z.2.property).continuousOn
  have hfl : ∀ z y, y ∈ Set.Icc (0 : ℝ) 1 → l ≤ f (z,y) :=
    fun z y hy => (hB z.1 z.2 y z.2.property hy).1
  exact measurable_conditional_quantile f hfm hfc l q hb.1 hfl hq
/-- Assume [positivity `0 < q ∧ q < 1`](hyp:hq), and [the density representation `RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p`](hyp:hp), and [twice within-differentiable treatment sections and once within-differentiable outcome sections at all physical points (`Assumptions.EqdDensityDifferentiability p`)](hyp:hc), and [positive lower and upper density bounds holding almost everywhere under the triple reference (`Assumptions.EqdDensityBounds μX p l u`)](hyp:hb), and [positive treatment and first two outcome derivative budgets bounding their actual within-derivatives almost everywhere (`Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂`)](hyp:hd), and [existence of outcome derivatives through order three and treatment derivatives of those sections, with joint physical-section continuity and uniform bounds for treatment order below two and outcome order below four (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hmixed). Then [All anchor quantiles at physical treatment values share a common band [4r,1−4r] for some r strictly positive and at most 1/16](goal).

The conclusion in notation is `∃ r, 0 < r ∧ r ≤ 1 / 16 ∧ ∀ (x : X), ∀ t ∈ Set.Icc 0 1, 4 * r ≤ eqdQuantileRaw (eqdAnchorDensity μX P l u CX CY₁ CY₂) q (x, t) ∧ eqdQuantileRaw (eqdAnchorDensity μX P l u CX CY₁ CY₂) q (x, t) ≤ 1 - 4 * r`. -/
lemma anchor_quantile_common_band {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 16 ∧ ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
      4 * r ≤ eqdQuantileRaw (eqdAnchorDensity μX P l u CX CY₁ CY₂) q (x,t) ∧
      eqdQuantileRaw (eqdAnchorDensity μX P l u CX CY₁ CY₂) q (x,t) ≤ 1 - 4 * r := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  let γ := fun z : X × Set.Icc (0 : ℝ) 1 => eqdQuantileRaw pa q (z.1,z.2)
  have hbound (z : X × Set.Icc (0 : ℝ) 1) := EqdGammaBoundRegularAnchor μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed z.1 z.2 z.2.property
  obtain ⟨r,hr,hsmall,hBand⟩ := uniform_quantile_band l u q hb.1 hb.2.1 hq γ hbound
  refine ⟨r,hr,hsmall,?_⟩
  intro x t ht
  exact hBand (x,⟨t,ht⟩)
/-- Assume [existence of outcome derivatives through order three and treatment derivatives of those sections, with joint physical-section continuity and uniform bounds for treatment order below two and outcome order below four (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hm), and [membership or inclusion `t ∈ Set.Icc (0 : ℝ) 1`](hyp:ht). Then [The physical outcome section is C3 on the closed unit interval](goal).

The conclusion in notation is `ContDiffOn ℝ 3 (fun y => p ((x, t), y)) (Set.Icc 0 1)`. -/
lemma mixed_y_C3 {X : Type*} (p : (X × ℝ) × ℝ → ℝ)
    (hm : Assumptions.EqdDensityMixedDerivatives p) (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ContDiffOn ℝ 3 (fun y => p ((x,t),y)) (Set.Icc 0 1) := by
  let f : ℝ → ℝ := fun y => p ((x,t),y)
  have hC (b : ℕ) (hb : b < 4) : ContinuousOn (iteratedDerivWithin b f (Set.Icc 0 1)) (Set.Icc 0 1) := by
    have hh := EqdAnchorComponents.mixed_continuity p hm x (0 : Fin 2) (⟨b,hb⟩ : Fin 4)
    have hj : ContinuousOn (fun z : ℝ × ℝ => iteratedDerivWithin b (fun y => p ((x,z.1),y)) (Set.Icc 0 1) z.2)
        ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1) := by
      simpa only [Fin.val_zero,iteratedDerivWithin_zero] using hh
    exact hj.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨ht,hy⟩)
  have hD (b : ℕ) (hb : b < 3) (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivWithinAt (iteratedDerivWithin b f (Set.Icc 0 1))
        (iteratedDerivWithin (b + 1) f (Set.Icc 0 1) y) (Set.Icc 0 1) y := by
    obtain ⟨C,hC⟩ := hm (0 : Fin 2) (⟨b,Nat.lt_trans hb (by decide : 3 < 4)⟩ : Fin 4)
    exact ((hC x).1 t ht y hy).1 hb
  have h2 : ContDiffOn ℝ 1 (iteratedDerivWithin 2 f (Set.Icc 0 1)) (Set.Icc 0 1) := by
    apply (contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mpr
    refine ⟨fun y hy => (hD 2 (by decide) y hy).differentiableWithinAt,?_⟩
    rw [← iteratedDerivWithin_succ]
    exact hC 3 (by decide)
  have h1 : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) (iteratedDerivWithin 1 f (Set.Icc 0 1)) (Set.Icc 0 1) := by
    apply (contDiffOn_succ_iff_derivWithin uniqueDiffOn_Icc_zero_one).mpr
    refine ⟨fun y hy => (hD 1 (by decide) y hy).differentiableWithinAt,by norm_num,?_⟩
    rw [← iteratedDerivWithin_succ]
    exact h2
  have h0 : ContDiffOn ℝ ((2 : WithTop ℕ∞) + 1) (iteratedDerivWithin 0 f (Set.Icc 0 1)) (Set.Icc 0 1) := by
    apply (contDiffOn_succ_iff_derivWithin uniqueDiffOn_Icc_zero_one).mpr
    refine ⟨fun y hy => (hD 0 (by decide) y hy).differentiableWithinAt,by norm_num,?_⟩
    rw [← iteratedDerivWithin_succ]
    exact h1
  simpa only [iteratedDerivWithin_zero,f,show ((2 : WithTop ℕ∞) + 1) = 3 by norm_num] using h0
/-- Assume [the order of continuous differentiability specified by `ContDiffOn ℝ 3 p (Set.Icc (0 : ℝ) 1)`](hyp:hp), and [positivity `0 < l`](hyp:hl), and [the quantified bounds and implications `∀ y ∈ Set.Icc (0 : ℝ) 1, l ≤ p y ∧ p y ≤ u`](hyp:hb). Then [Dividing the physical C3 section by its total unit-interval mass gives a unit-interval probability density that is C3 there and at least l/u at every physical outcome](goal).

The conclusion in notation is `have m := ∫ (y : ℝ) in 0..1, p y; (unitIntervalDensity fun y => p y / m) ∧ ContDiffOn ℝ 3 (fun y => p y / m) (Set.Icc 0 1) ∧ ∀ y ∈ Set.Icc 0 1, l / u ≤ p y / m`. -/
lemma normalized_section_density (p : ℝ → ℝ) (hp : ContDiffOn ℝ 3 p (Set.Icc (0 : ℝ) 1))
    (l u : ℝ) (hl : 0 < l) (hb : ∀ y ∈ Set.Icc (0 : ℝ) 1, l ≤ p y ∧ p y ≤ u) :
    let m := ∫ y in (0 : ℝ)..1, p y
    unitIntervalDensity (fun y => p y / m) ∧ ContDiffOn ℝ 3 (fun y => p y / m) (Set.Icc 0 1) ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1, l / u ≤ p y / m := by
  let m := ∫ y in (0 : ℝ)..1, p y
  have hi : IntervalIntegrable p volume (0 : ℝ) 1 := hp.continuousOn.intervalIntegrable_of_Icc (by norm_num)
  have hmL : l ≤ m := by
    have hh := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => l) volume 0 1) hi (fun y hy => (hb y hy).1)
    simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using hh
  have hmU : m ≤ u := by
    have hh := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hi
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => u) volume 0 1) (fun y hy => (hb y hy).2)
    simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using hh
  have hm : 0 < m := hl.trans_le hmL
  have hC : ContDiffOn ℝ 3 (fun y => p y / m) (Set.Icc (0 : ℝ) 1) := hp.div_const m
  refine ⟨⟨hC.continuousOn.integrableOn_Icc,?_,?_⟩,hC,?_⟩
  · intro y hy
    exact div_nonneg (hl.le.trans (hb y hy).1) hm.le
  · rw [intervalIntegral.integral_div,div_self hm.ne']
  · intro y hy
    exact (div_le_div_of_nonneg_left hl.le hm hmU).trans ((div_le_div_iff_of_pos_right hm).mpr (hb y hy).1)
/-- Assume [a nonnegative normalized density on the unit interval (`unitIntervalDensity fun y => p (z, y) / eqdMarginal p z`)](hyp:hUnit); [membership `q ∈ Set.Ioo 0 1`](hyp:hq). Then [The univariate quantile of the normalized density equals the original raw conditional quantile](goal).

In notation: `Definitions.UnivariateQuantile (fun y => p (z, y) / eqdMarginal p z) q hUnit hq = eqdQuantileRaw p q z`. -/
lemma normalized_quantile_eq {X : Type*} (p : (X × ℝ) × ℝ → ℝ) (z : X × ℝ) (q : ℝ)
    (hUnit : unitIntervalDensity (fun y => p (z,y) / eqdMarginal p z)) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    Definitions.UnivariateQuantile (fun y => p (z,y) / eqdMarginal p z) q hUnit hq = eqdQuantileRaw p q z := by
  unfold Definitions.UnivariateQuantile eqdQuantileRaw
  congr 1
  funext y
  unfold unitIntervalCDF
  by_cases hy0 : y < 0
  · simp only [if_pos hy0]
  · by_cases hy1 : 1 < y
    · simp only [if_neg hy0,if_pos hy1]
    · simp only [if_neg hy0,if_neg hy1]
      rw [intervalIntegral.integral_div]
/-- With [measurability of `p`](hyp:hp), [The function `fun z => p z / ∫ (y : ℝ) in 0..1, p (z.1, y)` is measurable](goal). -/
lemma measurable_normalized_density {E : Type*} [MeasurableSpace E] (p : E × ℝ → ℝ) (hp : Measurable p) :
    Measurable (fun z : E × ℝ => p z / (∫ y in (0 : ℝ)..1, p (z.1,y))) := by
  have hM := WeakIntervalComponents.measurable_interval_integral p hp (fun _ => 0) (fun _ => 1)
    measurable_const measurable_const (fun _ => by norm_num)
  exact hp.div (hM.comp measurable_fst)
/-- Assume [the density representation `RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p`](hyp:hp), and [twice within-differentiable treatment sections and once within-differentiable outcome sections at all physical points (`Assumptions.EqdDensityDifferentiability p`)](hyp:hc), and [positive lower and upper density bounds holding almost everywhere under the triple reference (`Assumptions.EqdDensityBounds μX p l u`)](hyp:hb), and [positive treatment and first two outcome derivative budgets bounding their actual within-derivatives almost everywhere (`Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂`)](hyp:hd), and [existence of outcome derivatives through order three and treatment derivatives of those sections, with joint physical-section continuity and uniform bounds for treatment order below two and outcome order below four (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hmixed). Then [Every physical normalized anchor outcome section is a unit-interval density, is C3 on that interval, and is bounded below by l/u everywhere there](goal).

The conclusion in notation is `have pa := eqdAnchorDensity μX P l u CX CY₁ CY₂; ∀ (x : X), ∀ t ∈ Set.Icc 0 1, (unitIntervalDensity fun y => pa ((x, t), y) / eqdMarginal pa (x, t)) ∧ ContDiffOn ℝ 3 (fun y => pa ((x, t), y) / eqdMarginal pa (x, t)) (Set.Icc 0 1) ∧ ∀ y ∈ Set.Icc 0 1, l / u ≤ pa ((x, t), y) / eqdMarginal pa (x, t)`. -/
lemma normalized_anchor_sections {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ : ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
      unitIntervalDensity (fun y => pa ((x,t),y) / eqdMarginal pa (x,t)) ∧
      ContDiffOn ℝ 3 (fun y => pa ((x,t),y) / eqdMarginal pa (x,t)) (Set.Icc 0 1) ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1, l / u ≤ pa ((x,t),y) / eqdMarginal pa (x,t) := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨hs,hcpa,hmpa,hB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  dsimp only
  intro x t ht
  exact normalized_section_density (fun y => pa ((x,t),y)) (mixed_y_C3 pa hmpa x t ht) l u hb.1
    (fun y hy => hB x t y ht hy)
/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p`)](hyp:hp); [the EQD density differentiability requirements (`Assumptions.EqdDensityDifferentiability p`)](hyp:hc); [the EQD density lower and upper bounds (`Assumptions.EqdDensityBounds μX p l u`)](hyp:hb); [the EQD density derivative bounds (`Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂`)](hyp:hd); [existence, continuity, and bounds of the EQD mixed density derivatives (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hmixed). Then [The anchor density divided by its outcome marginal is jointly measurable on the physical-dose subtype and outcome space](goal).

In notation: `have pa := eqdAnchorDensity μX P l u CX CY₁ CY₂; Measurable fun z => pa ((z.1.1, ↑z.1.2), z.2) / eqdMarginal pa (z.1.1, ↑z.1.2)`. -/
lemma measurable_normalized_anchor {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ : ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    Measurable (fun z : (X × Set.Icc (0 : ℝ) 1) × ℝ => pa ((z.1.1,z.1.2),z.2) / eqdMarginal pa (z.1.1,z.1.2)) := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  have hpa : Measurable pa := (eqdAnchorDensity_represents μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed).1
  let f : (X × Set.Icc (0 : ℝ) 1) × ℝ → ℝ := fun z => pa ((z.1.1,z.1.2),z.2)
  have hmap : Measurable (fun z : (X × Set.Icc (0 : ℝ) 1) × ℝ => ((z.1.1,(z.1.2 : ℝ)),z.2)) :=
    (measurable_fst.fst.prodMk (measurable_subtype_coe.comp measurable_fst.snd)).prodMk measurable_snd
  exact measurable_normalized_density f (hpa.comp hmap)
/-- Assume [`p` is measurable](hyp:hp); [for every `z y`, `y` belongs to `Set.Ioo (0 : ℝ) 1` implies `(fun v => p (z,v))` is differentiable over `ℝ` at `y`](hyp:hD); [`a` is positive](hyp:ha); [`b` is strictly less than `1`](hyp:hb). Then [The outcome derivative evaluated at an interior outcome is jointly measurable in the parameter and outcome](goal). -/
lemma measurable_interior_derivative {E : Type*} [MeasurableSpace E]
    (p : E × ℝ → ℝ) (hp : Measurable p)
    (hD : ∀ z y, y ∈ Set.Ioo (0 : ℝ) 1 → DifferentiableAt ℝ (fun v => p (z,v)) y)
    (a b : ℝ) (ha : 0 < a) (hb : b < 1) :
    Measurable (fun z : E × Set.Icc a b => deriv (fun y => p (z.1,y)) z.2) := by
  let r : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ)⁻¹
  have hr : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hne : ∀ n, r n ≠ 0 := by intro n; dsimp only [r]; positivity
  have hr' : Tendsto r atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr,Filter.Eventually.of_forall hne⟩
  let Q := fun n (z : E × Set.Icc a b) => (r n)⁻¹ * (p (z.1,(z.2 : ℝ) + r n) - p (z.1,z.2))
  have hQ (n : ℕ) : Measurable (Q n) := by
    exact measurable_const.mul ((hp.comp (measurable_fst.prodMk
      ((measurable_subtype_coe.comp measurable_snd).add_const (r n)))).sub
      (hp.comp (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))))
  apply measurable_of_tendsto_metrizable hQ
  apply tendsto_pi_nhds.mpr
  intro z
  have hy : (z.2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.trans_le z.2.property.1,z.2.property.2.trans_lt hb⟩
  simpa only [Q,Function.comp_def,smul_eq_mul] using (hD z.1 z.2 hy).hasDerivAt.tendsto_slope_zero.comp hr'
/-- Assume [measurability (`Measurable f`)](hyp:hf); [measurability (`Measurable a`)](hyp:ha); [measurability (`Measurable b`)](hyp:hb). Then [The signed interval integral is measurable when its integrand and both moving endpoints are measurable](goal).

In notation: `Measurable fun z => ∫ (y : ℝ) in a z..b z, f (z, y)`. -/
lemma measurable_signed_interval_integral {E : Type*} [MeasurableSpace E]
    (f : E × ℝ → ℝ) (hf : Measurable f) (a b : E → ℝ) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun z => ∫ y in a z..b z, f (z,y)) := by
  classical
  let H := fun z => ∫ y in min (a z) (b z)..max (a z) (b z), f (z,y)
  have hH : Measurable H := WeakIntervalComponents.measurable_interval_integral f hf
    (fun z => min (a z) (b z)) (fun z => max (a z) (b z)) (ha.min hb) (ha.max hb) (fun _ => min_le_max)
  have hEq : (fun z => ∫ y in a z..b z, f (z,y)) = (fun z => if a z ≤ b z then H z else -H z) := by
    funext z
    by_cases h : a z ≤ b z
    · simp only [H,if_pos h,min_eq_left h,max_eq_right h]
    · have hBA : b z ≤ a z := le_of_not_ge h
      simp only [H,if_neg h,min_eq_right hBA,max_eq_left hBA]
      exact intervalIntegral.integral_symm (b z) (a z)
  rw [hEq]
  exact hH.ite (measurableSet_le ha hb) hH.neg
/-- Assume [`p` is measurable](hyp:hp); [`γ` is measurable](hyp:hγ); [for every `z`, `(fun y => p (z,y))` is C`3` on `(Set.Icc (0 : ℝ) 1)` over `ℝ`](hyp:hc); [`a` is positive](hyp:ha); [`b` is strictly less than `1`](hyp:hb); [for every `z`, `γ z` belongs to `Set.Icc a b`](hyp:hBand). Then [The removable lambda expression is jointly measurable in the parameter and outcome](goal). -/
lemma measurable_removable_lambda {E : Type*} [MeasurableSpace E]
    (p : E × ℝ → ℝ) (hp : Measurable p) (γ : E → ℝ) (hγ : Measurable γ)
    (hc : ∀ z, ContDiffOn ℝ 3 (fun y => p (z,y)) (Set.Icc (0 : ℝ) 1))
    (a b : ℝ) (ha : 0 < a) (hb : b < 1) (hBand : ∀ z, γ z ∈ Set.Icc a b) :
    Measurable (fun z : E × ℝ => Definitions.AlphaInvariantLambda (fun y => p (z.1,y)) (γ z.1) z.2) := by
  classical
  have hDiff : ∀ z y, y ∈ Set.Ioo (0 : ℝ) 1 → DifferentiableAt ℝ (fun v => p (z,v)) y := by
    intro z y hy
    exact (((hc z).differentiableOn (by norm_num)) y (Set.Ioo_subset_Icc_self hy)).differentiableAt
      (Icc_mem_nhds hy.1 hy.2)
  have hD := measurable_interior_derivative p hp hDiff a b ha hb
  have hΓS : Measurable (fun z : E => (⟨γ z,hBand z⟩ : Set.Icc a b)) := hγ.subtype_mk
  have hGraphD : Measurable (fun z : E => deriv (fun y => p (z,y)) (γ z)) :=
    hD.comp (measurable_id.prodMk hΓS)
  have hGraphP : Measurable (fun z : E => p (z,γ z)) := hp.comp (measurable_id.prodMk hγ)
  have hKernel : Measurable (fun z : (E × ℝ) × ℝ => p (z.1.1,z.2)) :=
    hp.comp (measurable_fst.fst.prodMk measurable_snd)
  have hInt : Measurable (fun z : E × ℝ => ∫ v in γ z.1..z.2, p (z.1,v)) :=
    measurable_signed_interval_integral _ hKernel (fun z => γ z.1) Prod.snd (hγ.comp measurable_fst) measurable_snd
  have hT : Measurable (fun z : E × ℝ => deriv (fun y => p (z.1,y)) (γ z.1) / p (z.1,γ z.1)) :=
    (hGraphD.div hGraphP).comp measurable_fst
  have hF := (hp.sub (hGraphP.comp measurable_fst)).div hInt
  exact hT.ite (measurableSet_eq_fun measurable_snd (hγ.comp measurable_fst)) hF
/-- With [measurability of `p`](hyp:hp); [measurability of `γ`](hyp:hγ); [for every `(z : E)`, continuous differentiability to order `3` of `(fun y => p (z, y))` on `(Icc 0 1)`](hyp:hc); [strict positivity of `a`](hyp:ha); [the strict bound `b < 1`](hyp:hb); [for every `(z : E)`, membership of `γ z` in `Icc a b`](hyp:hBand), [The conclusion gives measurability of `fun z => (Definitions.AlphaInvariantDelta (fun y => p (z.1, y)) (γ z.1)).1 z.2` and measurability of `fun z => (Definitions.AlphaInvariantDelta (fun y => p (z.1, y)) (γ z.1)).2 z.2`](goal). -/
lemma measurable_exp_delta {E : Type*} [MeasurableSpace E]
    (p : E × ℝ → ℝ) (hp : Measurable p) (γ : E → ℝ) (hγ : Measurable γ)
    (hc : ∀ z, ContDiffOn ℝ 3 (fun y => p (z,y)) (Set.Icc (0 : ℝ) 1))
    (a b : ℝ) (ha : 0 < a) (hb : b < 1) (hBand : ∀ z, γ z ∈ Set.Icc a b) :
    Measurable (fun z : E × ℝ => (Definitions.AlphaInvariantDelta (fun y => p (z.1,y)) (γ z.1)).1 z.2) ∧
    Measurable (fun z : E × ℝ => (Definitions.AlphaInvariantDelta (fun y => p (z.1,y)) (γ z.1)).2 z.2) := by
  let L : E × ℝ → ℝ := fun z => Definitions.AlphaInvariantLambda (fun y => p (z.1,y)) (γ z.1) z.2
  have hL : Measurable L := measurable_removable_lambda p hp γ hγ hc a b ha hb hBand
  have hK : Measurable (fun z : (E × ℝ) × ℝ => L (z.1.1,z.2)) :=
    hL.comp (measurable_fst.fst.prodMk measurable_snd)
  have hI : Measurable (fun z : E × ℝ => ∫ v in γ z.1..z.2, L (z.1,v)) :=
    measurable_signed_interval_integral _ hK (fun z => γ z.1) Prod.snd (hγ.comp measurable_fst) measurable_snd
  have hD : Measurable (fun z : E × ℝ => Real.exp (∫ v in γ z.1..z.2, L (z.1,v))) :=
    Real.continuous_exp.measurable.comp hI
  exact ⟨hD,hL.mul hD⟩
/-- Assume [`q` is positive and `q` is strictly less than `1`](hyp:hq); [`p` represents the density of `P` relative to `((μX.prod intervalReference).prod intervalReference)`](hyp:hp); [`p` has two genuine treatment derivatives and one genuine outcome derivative within the closed unit intervals](hyp:hc); [the positive constants `l u` bound `p` almost everywhere under the product reference based on `μX`](hyp:hb); [the positive budgets `CX CY₁ CY₂` bound the treatment, first outcome, and second outcome derivatives of `p` almost everywhere under the reference based on `μX`](hyp:hd); [`p` has the specified mixed treatment orders zero to one and outcome orders zero to three, with continuous uniformly bounded mixed sections and the required genuine within derivatives](hyp:hmixed). Then [Both components of the normalized anchor invariant delta are jointly measurable when the treatment coordinate is restricted to the closed unit interval](goal). -/
lemma measurable_anchor_exp_delta {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    let f := fun (z : X × Set.Icc (0 : ℝ) 1) y => pa ((z.1,z.2),y) / eqdMarginal pa (z.1,z.2)
    Measurable (fun z : (X × Set.Icc (0 : ℝ) 1) × ℝ =>
      (Definitions.AlphaInvariantDelta (f z.1) (eqdQuantileRaw pa q (z.1.1,z.1.2))).1 z.2) ∧
    Measurable (fun z : (X × Set.Icc (0 : ℝ) 1) × ℝ =>
      (Definitions.AlphaInvariantDelta (f z.1) (eqdQuantileRaw pa q (z.1.1,z.1.2))).2 z.2) := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  let f : (X × Set.Icc (0 : ℝ) 1) × ℝ → ℝ :=
    fun z => pa ((z.1.1,z.1.2),z.2) / eqdMarginal pa (z.1.1,z.1.2)
  let Γ := fun z : X × Set.Icc (0 : ℝ) 1 => eqdQuantileRaw pa q (z.1,z.2)
  have hf : Measurable f := measurable_normalized_anchor μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  have hΓ : Measurable Γ := measurable_anchor_quantile μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  have hC : ∀ z : X × Set.Icc (0 : ℝ) 1, ContDiffOn ℝ 3 (fun y => f (z,y)) (Set.Icc (0 : ℝ) 1) :=
    fun z => (normalized_anchor_sections μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed z.1 z.2 z.2.property).2.1
  obtain ⟨r,hr,hsmall,hBand⟩ := anchor_quantile_common_band μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  have hΓBand (z : X × Set.Icc (0 : ℝ) 1) : Γ z ∈ Set.Icc r (1 - r) := by
    have hh := hBand z.1 z.2 z.2.property
    constructor <;> linarith [hh.1,hh.2]
  exact measurable_exp_delta f hf Γ hΓ hC r (1 - r) hr (by linarith) hΓBand
end Papers.GeneralFunctional.EqdInvariantMeasurableComponents
