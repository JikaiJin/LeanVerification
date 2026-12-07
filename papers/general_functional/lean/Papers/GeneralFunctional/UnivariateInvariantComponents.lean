module
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import StatLean.HypothesisTesting.ForMathlib.QuantileFunction
@[expose] public section
open MeasureTheory Filter
open scoped Topology
namespace Papers.GeneralFunctional.UnivariateInvariantComponents
/-- Assume [`l` is strictly less than `a`](hyp:hla); [`a` is strictly less than `u`](hyp:hau); [`p` is continuous on `(Set.Icc l u)`](hyp:hp); [`p` is differentiable over `ℝ` at `a`](hyp:hpd); [for every `y ∈ Set.Icc l u`, `p y` is positive](hyp:hpos). Then [The ratio with the logarithmic-derivative value assigned at its removable center is continuous on the specified closed interval](goal). -/
lemma removable_ratio_continuous (p : ℝ → ℝ) (a l u : ℝ) (hla : l < a) (hau : a < u)
    (hp : ContinuousOn p (Set.Icc l u)) (hpd : DifferentiableAt ℝ p a)
    (hpos : ∀ y ∈ Set.Icc l u, 0 < p y) :
    ContinuousOn (fun y => if y = a then deriv p a / p a else (p y - p a) / ∫ z in a..y, p z)
      (Set.Icc l u) := by
  let F : ℝ → ℝ := fun y => ∫ z in a..y, p z
  have ha : a ∈ Set.Icc l u := ⟨hla.le,hau.le⟩
  have hn : Set.Icc l u ∈ 𝓝 a := Icc_mem_nhds hla hau
  have hi : IntervalIntegrable p volume l u := hp.intervalIntegrable_of_Icc (hla.trans hau).le
  have hFC : ContinuousOn F (Set.Icc l u) := by
    have hAC := hi.absolutelyContinuousOnInterval_intervalIntegral (c := a)
      (show a ∈ Set.uIcc l u from by simpa only [Set.uIcc_of_le (hla.trans hau).le] using ha)
    simpa only [Set.uIcc_of_le (hla.trans hau).le] using hAC.continuousOn
  have hFD : HasDerivAt F (p a) a :=
    intervalIntegral.integral_hasDerivAt_right (by simp)
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
        (hp.aestronglyMeasurable (μ := volume) measurableSet_Icc) hn) (hp.continuousAt hn)
  have hPS : ContinuousOn (dslope p a) (Set.Icc l u) := (continuousOn_dslope hn).mpr ⟨hp,hpd⟩
  have hFS : ContinuousOn (dslope F a) (Set.Icc l u) := (continuousOn_dslope hn).mpr ⟨hFC,hFD.differentiableAt⟩
  have hDpos (y : ℝ) (hy : y ∈ Set.Icc l u) : 0 < dslope F a y := by
    by_cases hya : y = a
    · rw [hya,dslope_same,hFD.deriv]
      exact hpos a ha
    · have hu : Set.uIcc a y ⊆ Set.Icc l u := Set.uIcc_subset_Icc ha hy
      obtain ⟨c,hc,hI⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg
        (g := fun _ : ℝ => (1 : ℝ)) (μ := volume) (hp.mono hu)
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a y)
        (fun _ _ => by norm_num)
      simp only [mul_one,intervalIntegral.integral_const,smul_eq_mul] at hI
      rw [dslope_of_ne F hya,slope_def_field]
      dsimp only [F]
      rw [intervalIntegral.integral_same,sub_zero,hI,mul_div_cancel_right₀ _ (sub_ne_zero.mpr hya)]
      exact hpos c (hu hc)
  have hEq (y : ℝ) (hy : y ∈ Set.Icc l u) :
      (if y = a then deriv p a / p a else (p y - p a) / ∫ z in a..y, p z) = dslope p a y / dslope F a y := by
    by_cases hya : y = a
    · subst y
      simp [hFD.deriv]
    · have hden : (∫ z in a..y, p z) ≠ 0 := by
        intro hz
        have hh := (hDpos y hy).ne'
        rw [dslope_of_ne F hya,slope_def_field] at hh
        dsimp only [F] at hh
        simp only [hz,intervalIntegral.integral_same,sub_self,zero_div] at hh
        exact hh rfl
      rw [if_neg hya,dslope_of_ne p hya,dslope_of_ne F hya,slope_def_field,slope_def_field]
      dsimp only [F]
      rw [intervalIntegral.integral_same,sub_zero]
      field_simp
  exact (hPS.div hFS (fun y hy => (hDpos y hy).ne')).congr hEq
/-- Assume [the quantitative bound `l < u`](hyp:hlu), and [membership or inclusion `a ∈ Set.Icc l u`](hyp:ha), and [continuity expressed by `ContinuousOn g (Set.Icc l u)`](hyp:hg). Then [The exponential of the variable-endpoint primitive has within-derivative equal to the integrand times that exponential](goal).

The conclusion in notation is `HasDerivWithinAt (fun y => Real.exp (∫ (z : ℝ) in a..y, g z)) (g y * Real.exp (∫ (z : ℝ) in a..y, g z)) (Set.Icc l u) y`. -/
lemma exp_primitive_within (g : ℝ → ℝ) (a l u : ℝ) (hlu : l < u)
    (ha : a ∈ Set.Icc l u) (hg : ContinuousOn g (Set.Icc l u)) :
    ∀ y ∈ Set.Icc l u, HasDerivWithinAt (fun y => Real.exp (∫ z in a..y, g z))
      (g y * Real.exp (∫ z in a..y, g z)) (Set.Icc l u) y := by
  intro y hy
  have : Fact (y ∈ Set.Icc l u) := ⟨hy⟩
  have hiFull : IntervalIntegrable g volume l u := hg.intervalIntegrable_of_Icc hlu.le
  have hsub : Set.uIcc a y ⊆ Set.uIcc l u := by
    simpa only [Set.uIcc_of_le hlu.le] using Set.uIcc_subset_Icc ha hy
  have hi := hiFull.mono_set hsub
  have hD := intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Icc l u) (t := Set.Icc l u)
    hi (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc y) (hg y hy)
  simpa only [mul_comm] using hD.exp
/-- With [nonnegativity of `l`](hyp:hl); [the bound `u ≤ 1`](hyp:hu); [the strict bound `l < u`](hyp:hlu); [for every `y ∈ Icc l u`, `D` having derivative `(d y)` within `(Icc l u)` at `y`](hyp:hD); [continuity of `e` on `(Icc 0 1)`](hyp:he); [for every `y ∈ Icc l u`, the equality `e y = d y`](hyp:hmatch); [the equality `∫ (y : ℝ) in 0..l, e y = D l`](hyp:hmass), [The exact identity `∫ (z : ℝ) in 0..y, e z = D y` holds](goal). -/
lemma matching_extension_integral (D d e : ℝ → ℝ) (l u : ℝ) (hl : 0 ≤ l) (hu : u ≤ 1) (hlu : l < u)
    (hD : ∀ y ∈ Set.Icc l u, HasDerivWithinAt D (d y) (Set.Icc l u) y)
    (he : ContinuousOn e (Set.Icc (0 : ℝ) 1)) (hmatch : ∀ y ∈ Set.Icc l u, e y = d y)
    (hmass : (∫ y in (0 : ℝ)..l, e y) = D l) :
    ∀ y ∈ Set.Icc l u, (∫ z in (0 : ℝ)..y, e z) = D y := by
  have hDC : ContinuousOn D (Set.Icc l u) := fun y hy => (hD y hy).continuousWithinAt
  intro y hy
  have hSub : Set.Icc l y ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc hl (hy.2.trans hu)
  have hi0l : IntervalIntegrable e volume (0 : ℝ) l :=
    (he.mono (Set.Icc_subset_Icc le_rfl (hlu.le.trans hu))).intervalIntegrable_of_Icc hl
  have hily : IntervalIntegrable e volume l y := (he.mono hSub).intervalIntegrable_of_Icc hy.1
  have hFTC : (∫ z in l..y, e z) = D y - D l := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1
      (hDC.mono (Set.Icc_subset_Icc le_rfl hy.2)) _ hily
    intro z hz
    have hzfull : z ∈ Set.Icc l u := ⟨hz.1.le,hz.2.le.trans hy.2⟩
    rw [hmatch z hzfull]
    exact (hD z hzfull).hasDerivAt (Icc_mem_nhds hz.1 (hz.2.trans_le hy.2))
  have hadd := intervalIntegral.integral_add_adjacent_intervals hi0l hily
  rw [hmass,hFTC] at hadd
  linarith
/-- Assume [continuity on the indicated set (`ContinuousOn p (Set.Icc l u)`)](hyp:hp); [the quantified bounds `∀ y ∈ Set.Icc l u, 0 < p y`](hyp:hpos); [membership `a ∈ Set.Icc l u`](hyp:ha); [membership `y ∈ Set.Icc l u`](hyp:hy). Then [The removable density-ratio extension times the cumulative increment equals the pointwise density increment](goal).

In notation: `(if y = a then deriv p a / p a else (p y - p a) / ∫ (z : ℝ) in a..y, p z) * ∫ (z : ℝ) in a..y, p z = p y - p a`. -/
lemma removable_ratio_identity (p : ℝ → ℝ) (a l u : ℝ)
    (hp : ContinuousOn p (Set.Icc l u)) (hpos : ∀ y ∈ Set.Icc l u, 0 < p y)
    (ha : a ∈ Set.Icc l u) (y : ℝ) (hy : y ∈ Set.Icc l u) :
    (if y = a then deriv p a / p a else (p y - p a) / ∫ z in a..y, p z) *
      (∫ z in a..y, p z) = p y - p a := by
  by_cases hya : y = a
  · subst y
    simp
  · have hsub := Set.uIcc_subset_Icc ha hy
    obtain ⟨c,hc,hI⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg
      (g := fun _ : ℝ => (1 : ℝ)) (μ := volume) (hp.mono hsub)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a y)
      (fun _ _ => by norm_num)
    simp only [mul_one,intervalIntegral.integral_const,smul_eq_mul] at hI
    have hne : (∫ z in a..y, p z) ≠ 0 := by
      rw [hI]
      exact mul_ne_zero (hpos c (hsub hc)).ne' (sub_ne_zero.mpr hya)
    rw [if_neg hya,div_mul_cancel₀ _ hne]

/-- With [continuity of `F` on `(Icc 0 1)`](hyp:hF); [the equality `F 0 = 0`](hyp:h0); [the equality `F 1 = 1`](hyp:h1), [The function `fun y => if y < 0 then 0 else if 1 < y then 1 else F y` is continuous](goal). -/
lemma capped_continuous (F : ℝ → ℝ) (hF : ContinuousOn F (Set.Icc (0 : ℝ) 1))
    (h0 : F 0 = 0) (h1 : F 1 = 1) :
    Continuous (fun y => if y < 0 then 0 else if 1 < y then 1 else F y) := by
  let c : ℝ → ℝ := fun y => max 0 (min 1 y)
  have hc : Continuous c := continuous_const.sup (continuous_const.inf continuous_id)
  have hc_mem (y : ℝ) : c y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hcont : Continuous (fun y => F (c y)) := hF.comp_continuous hc hc_mem
  apply hcont.congr
  intro y
  by_cases hy0 : y < 0
  · simp only [c,if_pos hy0,min_eq_right (by linarith : y ≤ 1),max_eq_left hy0.le,h0]
  · by_cases hy1 : 1 < y
    · simp only [c,if_neg hy0,if_pos hy1,min_eq_left hy1.le,max_eq_right (by norm_num : (0 : ℝ) ≤ 1),h1]
    · simp only [c,if_neg hy0,if_neg hy1,min_eq_right (le_of_not_gt hy1),max_eq_right (le_of_not_gt hy0)]
/-- Assume [`F` is continuous on `(Set.Icc (0 : ℝ) 1)`](hyp:hF); [`F 0` equals `0`](hyp:h0); [`F 1` equals `1`](hyp:h1); [`q` is positive and `q` is strictly less than `1`](hyp:hq). Then [The lower quantile of the capped CDF is interior to the unit interval and is an exact root of the original CDF at level `q`](goal). -/
lemma capped_quantile_level (F : ℝ → ℝ) (hF : ContinuousOn F (Set.Icc (0 : ℝ) 1))
    (h0 : F 0 = 0) (h1 : F 1 = 1) (q : ℝ) (hq : 0 < q ∧ q < 1) :
    let G := fun y => if y < 0 then 0 else if 1 < y then 1 else F y
    let γ := StatLean.HypothesisTesting.quantile G q
    γ ∈ Set.Ioo (0 : ℝ) 1 ∧ F γ = q := by
  let G : ℝ → ℝ := fun y => if y < 0 then 0 else if 1 < y then 1 else F y
  let S : Set ℝ := {y | q ≤ G y}
  have hmem1 : (1 : ℝ) ∈ S := by
    simp only [S,G,Set.mem_ofPred_eq,lt_self_iff_false,if_false,h1]
    norm_num
    exact hq.2.le
  have hne : S.Nonempty := ⟨1,hmem1⟩
  have hlower (y : ℝ) (hy : y ∈ S) : 0 ≤ y := by
    by_contra hn
    have hy0 : y < 0 := lt_of_not_ge hn
    have hh : q ≤ 0 := by simpa only [S,G,Set.mem_ofPred_eq,if_pos hy0] using hy
    linarith [hq.1]
  have hbdd : BddBelow S := ⟨0,hlower⟩
  let γ := StatLean.HypothesisTesting.quantile G q
  have hglb : IsGLB S γ := Real.isGLB_sInf hne hbdd
  have hγ0 : 0 ≤ γ := le_csInf hne hlower
  have hγ1 : γ ≤ 1 := csInf_le hbdd hmem1
  have hGc : Continuous G := capped_continuous F hF h0 h1
  have hclosed : IsClosed S := isClosed_le continuous_const hGc
  have hmem : γ ∈ S := by
    have hh := hglb.mem_closure hne
    rwa [hclosed.closure_eq] at hh
  have hge : q ≤ G γ := hmem
  have hle : G γ ≤ q := by
    by_contra hn
    have hlt : q < G γ := lt_of_not_ge hn
    have hAt : ∀ᶠ y in 𝓝 γ, q < G y := (isOpen_lt continuous_const hGc).mem_nhds hlt
    have hev : ∀ᶠ y in 𝓝[<] γ, q < G y := hAt.filter_mono nhdsWithin_le_nhds
    obtain ⟨y,hy,hylt⟩ := (hev.and self_mem_nhdsWithin).exists
    exact (not_le.mpr hylt) (hglb.1 hy.le)
  have hGq : G γ = q := le_antisymm hle hge
  have hγint : γ ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor
    · by_contra hn
      have he : γ = 0 := le_antisymm (le_of_not_gt hn) hγ0
      have : G γ = 0 := by simp only [he,G,lt_self_iff_false,if_false,h0]; norm_num
      linarith [hq.1]
    · by_contra hn
      have he : γ = 1 := le_antisymm hγ1 (le_of_not_gt hn)
      have : G γ = 1 := by simp only [he,G,lt_self_iff_false,if_false,h1]; norm_num
      linarith [hq.2]
  have hGinside : G γ = F γ := by
    simp only [G,if_neg (by linarith [hγint.1] : ¬γ < 0),if_neg (by linarith [hγint.2] : ¬1 < γ)]
  exact ⟨hγint,hGinside.symm.trans hGq⟩
/-- Assume [continuity on the indicated set (`ContinuousOn p (Set.Icc 0 1)`)](hyp:hp); [the equality `∫ (y : ℝ) in 0..1, p y = 1`](hyp:hmass); [the numerical bounds `0 < q ∧ q < 1`](hyp:hq). Then [The capped cumulative quantile is interior to the unit interval and its cumulative density integral equals the confidence level](goal).

In notation: `have γ := StatLean.HypothesisTesting.quantile (fun y => if y < 0 then 0 else if 1 < y then 1 else ∫ (z : ℝ) in 0..y, p z) q; γ ∈ Set.Ioo 0 1 ∧ ∫ (y : ℝ) in 0..γ, p y = q`. -/
lemma density_quantile_level (p : ℝ → ℝ) (hp : ContinuousOn p (Set.Icc (0 : ℝ) 1))
    (hmass : (∫ y in (0 : ℝ)..1, p y) = 1) (q : ℝ) (hq : 0 < q ∧ q < 1) :
    let γ := StatLean.HypothesisTesting.quantile
      (fun y => if y < 0 then 0 else if 1 < y then 1 else ∫ z in (0 : ℝ)..y, p z) q
    γ ∈ Set.Ioo (0 : ℝ) 1 ∧ (∫ y in (0 : ℝ)..γ, p y) = q := by
  have hi : IntervalIntegrable p volume (0 : ℝ) 1 := hp.intervalIntegrable_of_Icc (by norm_num)
  have hF : ContinuousOn (fun y => ∫ z in (0 : ℝ)..y, p z) (Set.Icc (0 : ℝ) 1) := by
    simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
      (hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)).continuousOn
  exact capped_quantile_level _ hF (by simp) hmass q hq

end Papers.GeneralFunctional.UnivariateInvariantComponents
