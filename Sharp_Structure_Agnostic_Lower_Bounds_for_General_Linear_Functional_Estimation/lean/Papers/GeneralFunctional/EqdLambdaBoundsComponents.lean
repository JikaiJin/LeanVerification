module
public import Papers.GeneralFunctional.EqdTreatmentComponents
/-!
# Uniform first-treatment and first/second-outcome quotient bounds

All bounds concern the original removable quotient and actual normalized
selected anchor. Segment averages handle the center without a shrinking
distance denominator. The treatment derivative uses the already proved moving
averages; outcome derivatives use the original mixed fields through third
outcome order. No fourth outcome derivative is assumed.

Nonzero density normalization leaves both original exponential components
unchanged. The full extension's derivative bounds and feasible T24 path remain
separate proof obligations.
-/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.EqdLambdaBoundsComponents
/-- Assume [continuity expressed by `ContinuousOn p (Set.Icc (0 : ℝ) 1)`](hyp:hp), and [membership or inclusion `a ∈ Set.Icc (0 : ℝ) 1`](hyp:ha), and [membership or inclusion `y ∈ Set.Icc (0 : ℝ) 1`](hyp:hy), and [the quantified bounds and implications `∀ z ∈ Set.Icc (0 : ℝ) 1, l ≤ p z ∧ p z ≤ u`](hyp:hb). Then [The segment average of the density lies between l and u](goal).

The conclusion in notation is `l ≤ ∫ (s : ℝ) in 0..1, p (a + s * (y - a)) ∧ ∫ (s : ℝ) in 0..1, p (a + s * (y - a)) ≤ u`. -/
lemma segment_average_bounds (p : ℝ → ℝ) (a y l u : ℝ)
    (hp : ContinuousOn p (Set.Icc (0 : ℝ) 1))
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ z ∈ Set.Icc (0 : ℝ) 1, l ≤ p z ∧ p z ≤ u) :
    l ≤ (∫ s in (0 : ℝ)..1, p (a+s*(y-a))) ∧
      (∫ s in (0 : ℝ)..1, p (a+s*(y-a))) ≤ u := by
  have hc : ContinuousOn (fun s => p (a+s*(y-a))) (Set.Icc (0 : ℝ) 1) := by
    simpa only [one_mul] using UnivariateAverageComponents.weighted_section_continuous p
      (fun _ : ℝ => (1 : ℝ)) a 0 1 y hp continuousOn_const ha hy
  exact EqdInvariantBoundsComponents.section_marginal_bounds _ l u hc
    (fun s hs => hb _ (UnivariateAverageComponents.segment_mem a y s 0 1 ha hy hs))
/-- With [continuous differentiability of `p` on `(Icc 0 1)`](hyp:hp); [membership of `a` in `Ioo 0 1`](hyp:ha); [membership of `y` in `Ioo 0 1`](hyp:hy); [strict positivity of `l`](hyp:hl); [for every `z ∈ Icc 0 1`, the bound `l ≤ p z`](hyp:hLower), [The exact identity `Definitions.AlphaInvariantLambda p a y = (∫ (s : ℝ) in 0..1, iteratedDerivWithin 1 p (Icc 0 1) (a + s * (y - a))) / ∫ (s : ℝ) in 0..1, p (a + s * (y - a))` holds](goal). -/
lemma lambda_eq_within_segment_ratio (p : ℝ → ℝ) (a y l : ℝ)
    (hp : ContDiffOn ℝ 1 p (Set.Icc (0 : ℝ) 1))
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hl : 0 < l) (hLower : ∀ z ∈ Set.Icc (0 : ℝ) 1, l ≤ p z) :
    Definitions.AlphaInvariantLambda p a y =
      (∫ s in (0 : ℝ)..1, iteratedDerivWithin 1 p (Set.Icc 0 1) (a+s*(y-a))) /
      (∫ s in (0 : ℝ)..1, p (a+s*(y-a))) := by
  rw [EqdInvariantBoundsComponents.lambda_eq_segment_ratio p a y l hp
    (Set.Ioo_subset_Icc_self ha) (Set.Ioo_subset_Icc_self hy) hl hLower]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hs
  have hv := (convex_Ioo (0 : ℝ) 1).add_smul_sub_mem ha hy hs'
  have hpd := ((hp.differentiableOn (by norm_num)) _ (Set.Ioo_subset_Icc_self hv)).differentiableAt
    (Icc_mem_nhds hv.1 hv.2)
  simpa only [iteratedDerivWithin_one,smul_eq_mul] using
    (hpd.derivWithin (uniqueDiffOn_Icc_zero_one _ (Set.Ioo_subset_Icc_self hv))).symm
/-- With [strict positivity of `l`](hyp:hl); [the bound `l ≤ B` and the bound `B ≤ u`](hyp:hB); [the bound `|A| ≤ M`](hyp:hA); [the bound `|Ap| ≤ CA`](hyp:hAp); [the bound `|Bp| ≤ CB`](hyp:hBp); [nonnegativity of `M`](hyp:hM); [nonnegativity of `CA`](hyp:hCA); [nonnegativity of `CB`](hyp:hCB), [The bound `|(Ap * B - A * Bp) / B ^ 2| ≤ (CA * u + M * CB) / l ^ 2` holds](goal). -/
lemma quotient_derivative_abs_bound (A B Ap Bp l u M CA CB : ℝ)
    (hl : 0 < l) (hB : l ≤ B ∧ B ≤ u) (hA : |A| ≤ M)
    (hAp : |Ap| ≤ CA) (hBp : |Bp| ≤ CB)
    (hM : 0 ≤ M) (hCA : 0 ≤ CA) (hCB : 0 ≤ CB) :
    |(Ap*B-A*Bp)/B^2| ≤ (CA*u+M*CB)/l^2 := by
  have hBpos : 0 < B := hl.trans_le hB.1
  have hu : 0 ≤ u := hBpos.le.trans hB.2
  have hnum : |Ap*B-A*Bp| ≤ CA*u+M*CB := by
    exact (abs_sub _ _).trans (add_le_add
      (by rw [abs_mul,abs_of_pos hBpos]; exact mul_le_mul hAp hB.2 hBpos.le hCA)
      (by rw [abs_mul]; exact mul_le_mul hA hBp (abs_nonneg _) hM))
  rw [abs_div,abs_of_pos (sq_pos_of_pos hBpos)]
  exact (div_le_div_of_nonneg_right hnum (sq_nonneg B)).trans
    (div_le_div_of_nonneg_left (add_nonneg (mul_nonneg hCA hu) (mul_nonneg hM hCB))
      (sq_pos_of_pos hl) (by nlinarith [hB.1]))
/-- Assume [existence, continuity, and bounds of the EQD mixed density derivatives (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hm); [the parameterwise continuity or differentiability requirements `∀ (x : X), ContDiffOn ℝ 1 (γ x) (Set.Icc 0 1)`](hyp:hγ); [the quantified membership requirements `∀ (x : X), ∀ t ∈ Set.Icc 0 1, γ x t ∈ Set.Ioo 0 1`](hyp:hBand); [nonnegativity of `K`](hyp:hK); [positivity of `l`](hyp:hl); [the quantified bounds `∀ (x : X), ∀ t ∈ Set.Icc 0 1, |derivWithin (γ x) (Set.Icc 0 1) t| ≤ K`](hyp:hBound); [the quantified bounds `∀ (x : X), ∀ t ∈ Set.Icc 0 1, ∀ y ∈ Set.Icc 0 1, l ≤ p ((x, t), y) ∧ p ((x, t), y) ≤ u`](hyp:hDensity). Then [One nonnegative constant uniformly bounds the treatment within-derivative of the mixed lambda family at every physical dose and interior outcome](goal).

In notation: `∃ C, 0 ≤ C ∧ ∀ (x : X), ∀ y ∈ Set.Ioo 0 1, ∀ t ∈ Set.Icc 0 1, |derivWithin (fun v => Definitions.AlphaInvariantLambda (fun z => p ((x, v), z)) (γ x v) y) (Set.Icc 0 1) t| ≤ C`. -/
lemma mixed_lambda_treatment_uniform_bound {X : Type*} (p : (X × ℝ) × ℝ → ℝ)
    (hm : Assumptions.EqdDensityMixedDerivatives p) (γ : X → ℝ → ℝ)
    (hγ : ∀ x, ContDiffOn ℝ 1 (γ x) (Set.Icc (0 : ℝ) 1))
    (hBand : ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → γ x t ∈ Set.Ioo (0 : ℝ) 1)
    (K l u : ℝ) (hK : 0 ≤ K) (hl : 0 < l)
    (hBound : ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → |derivWithin (γ x) (Set.Icc 0 1) t| ≤ K)
    (hDensity : ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ y ∈ Set.Icc (0 : ℝ) 1,
      l ≤ p ((x,t),y) ∧ p ((x,t),y) ≤ u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, y ∈ Set.Ioo (0 : ℝ) 1 → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |derivWithin (fun v => Definitions.AlphaInvariantLambda (fun z => p ((x,v),z)) (γ x v) y)
        (Set.Icc 0 1) t| ≤ C := by
  obtain ⟨CA,hCA,hAprime⟩ := EqdTreatmentComponents.moving_segment_average_uniform_bound
    p hm 1 (by decide) γ hγ hBand K hK hBound
  obtain ⟨CB,hCB,hBprime⟩ := EqdTreatmentComponents.moving_segment_average_uniform_bound
    p hm 0 (by decide) γ hγ hBand K hK hBound
  obtain ⟨M,hM⟩ := hm (0 : Fin 2) (1 : Fin 4)
  let C := (CA*|u|+|M| * CB)/l^2
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro x y hy t ht
  let A := fun v => ∫ s in (0 : ℝ)..1,
    iteratedDerivWithin 1 (fun z => p ((x,v),z)) (Set.Icc 0 1) (γ x v+s*(y-γ x v))
  let B := fun v => ∫ s in (0 : ℝ)..1, p ((x,v),γ x v+s*(y-γ x v))
  have hA := (EqdTreatmentComponents.moving_segment_average_regular p hm x 1 (by decide) (γ x) (hγ x) (hBand x) y hy).1
  have hB : ContDiffOn ℝ 1 B (Set.Icc (0 : ℝ) 1) := by
    simpa only [iteratedDerivWithin_zero] using
      (EqdTreatmentComponents.moving_segment_average_regular p hm x 0 (by decide) (γ x) (hγ x) (hBand x) y hy).1
  have hpC (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) := EqdInvariantMeasurableComponents.mixed_y_C3 p hm x v hv
  have hBB (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) : l ≤ B v ∧ B v ≤ |u| := by
    have hh := segment_average_bounds _ (γ x v) y l u (hpC v hv).continuousOn
      (Set.Ioo_subset_Icc_self (hBand x v hv)) (Set.Ioo_subset_Icc_self hy) (hDensity x v hv)
    exact ⟨hh.1,hh.2.trans (le_abs_self u)⟩
  have hAB : |A t| ≤ |M| := by
    apply EqdInvariantBoundsComponents.segment_average_abs _ (γ x t) y |M|
      (Set.Ioo_subset_Icc_self (hBand x t ht)) (Set.Ioo_subset_Icc_self hy)
    intro z hz
    have hh := (hM x).2.2 t ht z hz
    simpa only [Fin.val_zero,Fin.val_one,iteratedDerivWithin_zero] using hh.trans (le_abs_self M)
  have hEq (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
      Definitions.AlphaInvariantLambda (fun z => p ((x,v),z)) (γ x v) y = A v/B v :=
    lambda_eq_within_segment_ratio _ (γ x v) y l ((hpC v hv).of_le (by norm_num))
      (hBand x v hv) hy hl (fun z hz => (hDensity x v hv z hz).1)
  have hD := (((hA.differentiableOn (by norm_num)) t ht).hasDerivWithinAt).div
    (((hB.differentiableOn (by norm_num)) t ht).hasDerivWithinAt) (hl.trans_le (hBB t ht).1).ne'
  have hDL := hD.congr hEq (hEq t ht)
  rw [hDL.derivWithin (uniqueDiffOn_Icc_zero_one t ht)]
  apply quotient_derivative_abs_bound (A t) (B t) _ _ l |u| |M| CA CB hl (hBB t ht) hAB
    (hAprime x y hy t ht) _ (abs_nonneg M) hCA hCB
  simpa only [iteratedDerivWithin_zero] using hBprime x y hy t ht
/-- Assume [nonvanishing or inequality `m ≠ 0`](hyp:hm). Then [Dividing the density by the positive normalization constant leaves the alpha-invariant delta function unchanged](goal).

The conclusion in notation is `Definitions.AlphaInvariantDelta (fun v => p v / m) a = Definitions.AlphaInvariantDelta p a`. -/
lemma delta_div_const (p : ℝ → ℝ) (a m : ℝ) (hm : m ≠ 0) :
    Definitions.AlphaInvariantDelta (fun v => p v/m) a = Definitions.AlphaInvariantDelta p a := by
  unfold Definitions.AlphaInvariantDelta
  simp_rw [EqdTreatmentComponents.lambda_div_const p a _ m hm]
-- keep: Currently unused saved-checkpoint/API compatibility endpoint anchor_lambda_treatment_uniform_bound in EqdLambdaBoundsComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [the numerical bounds `0 < q ∧ q < 1`](hyp:hq); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p`)](hyp:hp); [the EQD density differentiability requirements (`Assumptions.EqdDensityDifferentiability p`)](hyp:hc); [the EQD density lower and upper bounds (`Assumptions.EqdDensityBounds μX p l u`)](hyp:hb); [the EQD density derivative bounds (`Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂`)](hyp:hd); [existence, continuity, and bounds of the EQD mixed density derivatives (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hmixed). Then [One nonnegative constant uniformly bounds the treatment within-derivative of the normalized anchor lambda at every physical dose and interior outcome](goal).

In notation: `have pa := eqdAnchorDensity μX P l u CX CY₁ CY₂; ∃ C, 0 ≤ C ∧ ∀ (x : X), ∀ y ∈ Set.Ioo 0 1, ∀ t ∈ Set.Icc 0 1, |derivWithin (fun v => Definitions.AlphaInvariantLambda (fun z => pa ((x, v), z) / eqdMarginal pa (x, v)) (eqdQuantileRaw pa q (x, v)) y) (Set.Icc 0 1) t| ≤ C`. -/
lemma anchor_lambda_treatment_uniform_bound {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, y ∈ Set.Ioo (0 : ℝ) 1 → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |derivWithin (fun v => Definitions.AlphaInvariantLambda
        (fun z => pa ((x,v),z)/eqdMarginal pa (x,v)) (eqdQuantileRaw pa q (x,v)) y)
        (Set.Icc 0 1) t| ≤ C := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨hs,_hcpa,hmpa,hB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  obtain ⟨r,hr,_hsmall,hBand⟩ := EqdInvariantMeasurableComponents.anchor_quantile_common_band
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  have hγBand (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      eqdQuantileRaw pa q (x,t) ∈ Set.Ioo (0 : ℝ) 1 := by
    have hh := hBand x t ht
    constructor <;> linarith [hh.1,hh.2]
  have hγBound (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      |derivWithin (fun v => eqdQuantileRaw pa q (x,v)) (Set.Icc 0 1) t| ≤ 2*CX/l := by
    have hh := EqdGammaX1DerivativeRegularAnchor μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed x t ht
    rw [hh.1.derivWithin (uniqueDiffOn_Icc_zero_one t ht)]
    exact hh.2
  obtain ⟨C,hC,hRaw⟩ := mixed_lambda_treatment_uniform_bound pa hmpa
    (fun x t => eqdQuantileRaw pa q (x,t))
    (EqdTreatmentComponents.anchor_quantile_C1 μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed)
    hγBand (2*CX/l) l u (div_nonneg (mul_nonneg (by norm_num) hd.1.le) hb.1.le) hb.1 hγBound (fun x t ht y hy => hB x t y ht hy)
  refine ⟨C,hC,?_⟩
  intro x y hy t ht
  have hEq (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
      Definitions.AlphaInvariantLambda (fun z => pa ((x,v),z)/eqdMarginal pa (x,v))
        (eqdQuantileRaw pa q (x,v)) y =
      Definitions.AlphaInvariantLambda (fun z => pa ((x,v),z)) (eqdQuantileRaw pa q (x,v)) y := by
    have hm := EqdInvariantBoundsComponents.section_marginal_bounds _ l u
      ((hs x).2.1 v hv).continuousOn (hB x v · hv ·)
    exact EqdTreatmentComponents.lambda_div_const _ _ _ _ (hb.1.trans_le hm.1).ne'
  rw [derivWithin_congr hEq (hEq t ht)]
  exact hRaw x y hy t ht
/-- Assume [existence of outcome derivatives through order three and treatment derivatives of those sections, with joint physical-section continuity and uniform bounds for treatment order below two and outcome order below four (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hm), and [membership or inclusion `t ∈ Set.Icc (0 : ℝ) 1`](hyp:ht), and [the quantitative bound `n < 3`](hyp:hn), and [membership or inclusion `a ∈ Set.Ioo (0 : ℝ) 1`](hyp:ha), and [membership or inclusion `y ∈ Set.Ioo (0 : ℝ) 1`](hyp:hy), and [continuity expressed by `ContinuousOn w (Set.Icc (0 : ℝ) 1)`](hyp:hw). Then [The outcome derivative of the weighted segment average is the displayed segment average of the next outcome derivative with the additional segment factor](goal).

The conclusion in notation is `HasDerivAt (fun y => ∫ (s : ℝ) in 0..1, w s * iteratedDerivWithin n (fun z => p ((x, t), z)) (Set.Icc 0 1) (a + s * (y - a))) (∫ (s : ℝ) in 0..1, w s * s * iteratedDerivWithin (n + 1) (fun z => p ((x, t), z)) (Set.Icc 0 1) (a + s * (y - a))) y`. -/
lemma mixed_weighted_average_outcome_derivative {X : Type*} (p : (X × ℝ) × ℝ → ℝ)
    (hm : Assumptions.EqdDensityMixedDerivatives p) (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (hn : n < 3) (a y : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (w : ℝ → ℝ) (hw : ContinuousOn w (Set.Icc (0 : ℝ) 1)) :
    HasDerivAt (fun y => ∫ s in (0 : ℝ)..1,
      w s * iteratedDerivWithin n (fun z => p ((x,t),z)) (Set.Icc 0 1) (a+s*(y-a)))
      (∫ s in (0 : ℝ)..1,
        (w s*s) * iteratedDerivWithin (n+1) (fun z => p ((x,t),z)) (Set.Icc 0 1) (a+s*(y-a))) y := by
  let L := min a y/2
  let U := (1+max a y)/2
  have hmin : 0 < min a y := lt_min ha.1 hy.1
  have hmax : max a y < 1 := max_lt ha.2 hy.2
  have hL0 : 0 < L := by dsimp only [L]; positivity
  have hU1 : U < 1 := by dsimp only [U]; linarith
  have hLa : L < a := by dsimp only [L]; linarith [min_le_left a y]
  have hLy : L < y := by dsimp only [L]; linarith [min_le_right a y]
  have haU : a < U := by dsimp only [U]; linarith [le_max_left a y]
  have hyU : y < U := by dsimp only [U]; linarith [le_max_right a y]
  have hsub : Set.Icc L U ⊆ Set.Ioo (0 : ℝ) 1 := fun z hz => ⟨hL0.trans_le hz.1,hz.2.trans_lt hU1⟩
  have hc (k : ℕ) (hk : k < 4) :
      ContinuousOn (iteratedDerivWithin k (fun z => p ((x,t),z)) (Set.Icc 0 1)) (Set.Icc L U) := by
    have hh := EqdAnchorComponents.mixed_continuity p hm x (0 : Fin 2) (⟨k,hk⟩ : Fin 4)
    simp only [Fin.val_zero,iteratedDerivWithin_zero] at hh
    exact hh.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz => ⟨ht,Set.Ioo_subset_Icc_self (hsub hz)⟩)
  obtain ⟨_C,hD⟩ := hm (0 : Fin 2) (⟨n,by omega⟩ : Fin 4)
  apply UnivariateAverageComponents.weighted_average_derivative _ _ w a L U y
    (hc n (by omega)) (hc (n+1) (by omega)) _ hw ⟨hLa.le,haU.le⟩ ⟨hLy,hyU⟩
  intro z hz
  exact (((hD x).1 t ht z (Set.Ioo_subset_Icc_self (hsub hz))).1 hn).hasDerivAt
    (Icc_mem_nhds (hsub hz).1 (hsub hz).2)
/-- With [membership of `a` in `Icc 0 1`](hyp:ha); [membership of `y` in `Icc 0 1`](hyp:hy); [nonnegativity of `C`](hyp:_hC); [for every `z ∈ Icc 0 1`, the bound `|g z| ≤ C`](hyp:hg); [for every `s ∈ Icc 0 1`, the bound `|w s| ≤ 1`](hyp:hw), [The bound `|∫ (s : ℝ) in 0..1, w s * g (a + s * (y - a))| ≤ C` holds](goal). -/
lemma weighted_segment_abs_bound (g w : ℝ → ℝ) (a y C : ℝ)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (_hC : 0 ≤ C)
    (hg : ∀ z ∈ Set.Icc (0 : ℝ) 1, |g z| ≤ C)
    (hw : ∀ s ∈ Set.Icc (0 : ℝ) 1, |w s| ≤ 1) :
    |∫ s in (0 : ℝ)..1, w s*g (a+s*(y-a))| ≤ C := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := C)
    (f := fun s => w s*g (a+s*(y-a))) (fun s hs => by
      have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨by simpa using hs.1.le,by simpa using hs.2⟩
      rw [Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul (hw s hs') (hg _ (UnivariateAverageComponents.segment_mem a y s 0 1 ha hy hs'))
        (abs_nonneg _) (by norm_num)).trans_eq (one_mul C))
  simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one] using hh
set_option backward.isDefEq.respectTransparency false in
/-- Assume [for every `v ∈ Set.Ioo (0 : ℝ) 1`, `A` has derivative `(A1 v)` at `v`](hyp:hA); [for every `v ∈ Set.Ioo (0 : ℝ) 1`, `B` has derivative `(B1 v)` at `v`](hyp:hB); [`A1` has derivative `(A2 y)` at `y`](hyp:hA1); [`B1` has derivative `(B2 y)` at `y`](hyp:hB1); [`y` belongs to `Set.Ioo (0 : ℝ) 1`](hyp:hy); [for every `v ∈ Set.Ioo (0 : ℝ) 1`, `B v` differs from `0`](hyp:hBne). Then [The first and second derivatives of the quotient equal the stated quotient-rule expressions in the numerator and denominator derivatives](goal). -/
lemma quotient_second_derivative (A B A1 B1 A2 B2 : ℝ → ℝ) (y : ℝ)
    (hA : ∀ v ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt A (A1 v) v)
    (hB : ∀ v ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt B (B1 v) v)
    (hA1 : HasDerivAt A1 (A2 y) y) (hB1 : HasDerivAt B1 (B2 y) y)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hBne : ∀ v ∈ Set.Ioo (0 : ℝ) 1, B v ≠ 0) :
    deriv (fun v => A v/B v) y = (A1 y*B y-A y*B1 y)/(B y)^2 ∧
    deriv (deriv (fun v => A v/B v)) y =
      (((A2 y*B y-A y*B2 y))*(B y)^2-
        (A1 y*B y-A y*B1 y)*(2*B y*B1 y))/((B y)^2)^2 := by
  have hN : HasDerivAt (fun v => A1 v*B v-A v*B1 v) (A2 y*B y-A y*B2 y) y := by
    convert ((hA1.mul (hB y hy)).sub ((hA y hy).mul hB1)) using 1 <;> first | rfl | ring
  have hDen : HasDerivAt (fun v => (B v)^2) (2*B y*B1 y) y := by
    convert (hB y hy).mul (hB y hy) using 1 <;> first | rfl | (funext v; change B v ^ 2 = B v*B v; ring) | ring
  have hD := hN.div hDen (pow_ne_zero _ (hBne y hy))
  have hEq : deriv (fun v => A v/B v) =ᶠ[𝓝 y]
      (fun v => (A1 v*B v-A v*B1 v)/(B v)^2) := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with v hv
    exact ((hA v hv).div (hB v hv) (hBne v hv)).deriv
  exact ⟨((hA y hy).div (hB y hy) (hBne y hy)).deriv,hEq.deriv_eq.trans hD.deriv⟩
/-- Assume [positivity of `l`](hyp:hl); [nonnegativity of `u`](hyp:hu); [the numerical bounds `l ≤ B ∧ B ≤ u`](hyp:hB); [the numerical bounds `|A| ≤ M`](hyp:hA); [the numerical bounds `|A1| ≤ M1`](hyp:hA1); [the numerical bounds `|A2| ≤ M2`](hyp:hA2); [the numerical bounds `|B1| ≤ N1`](hyp:hB1); [the numerical bounds `|B2| ≤ N2`](hyp:hB2); [nonnegativity of `M`](hyp:hM); [nonnegativity of `M1`](hyp:hM1); [nonnegativity of `M2`](hyp:hM2); [nonnegativity of `N1`](hyp:hN1); [nonnegativity of `N2`](hyp:hN2). Then [The second quotient-rule coefficient is bounded by the explicit expression formed from the positive denominator margin and the value, first-derivative, and second-derivative envelopes](goal).

In notation: `|((A2 * B - A * B2) * B ^ 2 - (A1 * B - A * B1) * (2 * B * B1)) / (B ^ 2) ^ 2| ≤ ((M2 * u + M * N2) * u ^ 2 + (M1 * u + M * N1) * (2 * u * N1)) / (l ^ 2) ^ 2`. -/
lemma quotient_second_derivative_abs_bound (A B A1 B1 A2 B2 l u M M1 M2 N1 N2 : ℝ)
    (hl : 0 < l) (hu : 0 ≤ u) (hB : l ≤ B ∧ B ≤ u)
    (hA : |A| ≤ M) (hA1 : |A1| ≤ M1) (hA2 : |A2| ≤ M2)
    (hB1 : |B1| ≤ N1) (hB2 : |B2| ≤ N2)
    (hM : 0 ≤ M) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hN1 : 0 ≤ N1) (hN2 : 0 ≤ N2) :
    |((A2*B-A*B2)*B^2-(A1*B-A*B1)*(2*B*B1))/(B^2)^2| ≤
      ((M2*u+M*N2)*u^2+(M1*u+M*N1)*(2*u*N1))/(l^2)^2 := by
  have hBpos : 0 < B := hl.trans_le hB.1
  have hNum : |A1*B-A*B1| ≤ M1*u+M*N1 :=
    (abs_sub _ _).trans (add_le_add
      (by rw [abs_mul,abs_of_pos hBpos]; exact mul_le_mul hA1 hB.2 hBpos.le hM1)
      (by rw [abs_mul]; exact mul_le_mul hA hB1 (abs_nonneg _) hM))
  have hNumPrime : |A2*B-A*B2| ≤ M2*u+M*N2 :=
    (abs_sub _ _).trans (add_le_add
      (by rw [abs_mul,abs_of_pos hBpos]; exact mul_le_mul hA2 hB.2 hBpos.le hM2)
      (by rw [abs_mul]; exact mul_le_mul hA hB2 (abs_nonneg _) hM))
  have hDenPrime : |2*B*B1| ≤ 2*u*N1 := by
    rw [abs_mul,abs_mul,abs_of_pos hBpos,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hB.2 (by norm_num)) hB1 (abs_nonneg _) (by positivity)
  exact quotient_derivative_abs_bound _ (B^2) _ _ (l^2) (u^2) _ _ _
    (sq_pos_of_pos hl) ⟨by nlinarith [hB.1],by nlinarith [hB.2]⟩ hNum hNumPrime hDenPrime
    (by positivity) (by positivity) (by positivity)
/-- Assume [`p` has the specified mixed treatment orders zero to one and outcome orders zero to three, with continuous uniformly bounded mixed sections and the required genuine within derivatives](hyp:hm); [for every `x t`, `t` belongs to `Set.Icc (0 : ℝ) 1` implies `γ x t` belongs to `Set.Ioo (0 : ℝ) 1`](hyp:hBand); [`l` is positive](hyp:hl); [for every `x t`, `t` belongs to `Set.Icc (0 : ℝ) 1` implies for every `y ∈ Set.Icc (0 : ℝ) 1`, `l` is at most `p ((x,t),y)` and `p ((x,t),y)` is at most `u`](hyp:hDensity). Then [The lambda family has uniformly bounded first and second outcome derivatives on every physical treatment section and interior outcome](goal). -/
lemma mixed_lambda_outcome_uniform_bounds {X : Type*} (p : (X × ℝ) × ℝ → ℝ)
    (hm : Assumptions.EqdDensityMixedDerivatives p) (γ : X → ℝ → ℝ)
    (hBand : ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → γ x t ∈ Set.Ioo (0 : ℝ) 1)
    (l u : ℝ) (hl : 0 < l)
    (hDensity : ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ y ∈ Set.Icc (0 : ℝ) 1,
      l ≤ p ((x,t),y) ∧ p ((x,t),y) ≤ u) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      |deriv (Definitions.AlphaInvariantLambda (fun v => p ((x,t),v)) (γ x t)) y| ≤ C ∧
      |deriv (deriv (Definitions.AlphaInvariantLambda (fun v => p ((x,t),v)) (γ x t))) y| ≤ D := by
  obtain ⟨M1,hM1⟩ := hm (0 : Fin 2) (1 : Fin 4)
  obtain ⟨M2,hM2⟩ := hm (0 : Fin 2) (2 : Fin 4)
  obtain ⟨M3,hM3⟩ := hm (0 : Fin 2) (3 : Fin 4)
  let U := |u|
  let C1 := |M1|
  let C2 := |M2|
  let C3 := |M3|
  let C := (C2*U+C1*C1)/l^2
  let D := ((C3*U+C1*C2)*U^2+(C2*U+C1*C1)*(2*U*C1))/(l^2)^2
  have hC1 : 0 ≤ C1 := abs_nonneg _
  have hC2 : 0 ≤ C2 := abs_nonneg _
  have hC3 : 0 ≤ C3 := abs_nonneg _
  have hU : 0 ≤ U := abs_nonneg _
  refine ⟨C,D,by dsimp only [C]; positivity,by dsimp only [D]; positivity,?_⟩
  intro x t ht y hy
  let a := γ x t
  let f := fun v => p ((x,t),v)
  let F := fun n => iteratedDerivWithin n f (Set.Icc (0 : ℝ) 1)
  let avg := fun (n : ℕ) (w : ℝ → ℝ) v => ∫ s in (0 : ℝ)..1, w s*F n (a+s*(v-a))
  let A := avg 1 (fun _ => 1)
  let B := avg 0 (fun _ => 1)
  let A1 := avg 2 (fun s => s)
  let B1 := avg 1 (fun s => s)
  let A2 := avg 3 (fun s => s*s)
  let B2 := avg 2 (fun s => s*s)
  have hField1 (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) : |F 1 v| ≤ C1 := by
    have hh := (hM1 x).2.2 t ht v hv
    change |F 1 v| ≤ M1 at hh
    exact hh.trans (le_abs_self M1)
  have hField2 (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) : |F 2 v| ≤ C2 := by
    have hh := (hM2 x).2.2 t ht v hv
    change |F 2 v| ≤ M2 at hh
    exact hh.trans (le_abs_self M2)
  have hField3 (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) : |F 3 v| ≤ C3 := by
    have hh := (hM3 x).2.2 t ht v hv
    change |F 3 v| ≤ M3 at hh
    exact hh.trans (le_abs_self M3)
  have hDa (v : ℝ) (hv : v ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt A (A1 v) v := by
    simpa only [A,A1,avg,F,f,one_mul] using
      mixed_weighted_average_outcome_derivative p hm x t ht 1 (by decide) a v (hBand x t ht) hv
        (fun _ : ℝ => (1 : ℝ)) continuousOn_const
  have hDb (v : ℝ) (hv : v ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt B (B1 v) v := by
    simpa only [B,B1,avg,F,f,one_mul] using
      mixed_weighted_average_outcome_derivative p hm x t ht 0 (by decide) a v (hBand x t ht) hv
        (fun _ : ℝ => (1 : ℝ)) continuousOn_const
  have hDa1 : HasDerivAt A1 (A2 y) y :=
    mixed_weighted_average_outcome_derivative p hm x t ht 2 (by decide) a y (hBand x t ht) hy
      (fun s => s) continuous_id.continuousOn
  have hDb1 : HasDerivAt B1 (B2 y) y :=
    mixed_weighted_average_outcome_derivative p hm x t ht 1 (by decide) a y (hBand x t ht) hy
      (fun s => s) continuous_id.continuousOn
  have hpC := EqdInvariantMeasurableComponents.mixed_y_C3 p hm x t ht
  have hBB (v : ℝ) (hv : v ∈ Set.Ioo (0 : ℝ) 1) : l ≤ B v ∧ B v ≤ U := by
    have hh := segment_average_bounds f a v l u hpC.continuousOn
      (Set.Ioo_subset_Icc_self (hBand x t ht)) (Set.Ioo_subset_Icc_self hv) (hDensity x t ht)
    simpa only [B,avg,F,iteratedDerivWithin_zero,one_mul] using ⟨hh.1,hh.2.trans (le_abs_self u)⟩
  have hWeight1 (s : ℝ) (_hs : s ∈ Set.Icc (0 : ℝ) 1) : |(1 : ℝ)| ≤ 1 := by norm_num
  have hWeightS (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2
  have hWeightSS (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : |s*s| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hs.1]
    nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
  have hAv : |A y| ≤ C1 := weighted_segment_abs_bound (F 1) (fun _ => 1) a y C1
    (Set.Ioo_subset_Icc_self (hBand x t ht)) (Set.Ioo_subset_Icc_self hy) hC1 hField1 hWeight1
  have hA1v : |A1 y| ≤ C2 := weighted_segment_abs_bound (F 2) (fun s => s) a y C2
    (Set.Ioo_subset_Icc_self (hBand x t ht)) (Set.Ioo_subset_Icc_self hy) hC2 hField2 hWeightS
  have hA2v : |A2 y| ≤ C3 := weighted_segment_abs_bound (F 3) (fun s => s*s) a y C3
    (Set.Ioo_subset_Icc_self (hBand x t ht)) (Set.Ioo_subset_Icc_self hy) hC3 hField3 hWeightSS
  have hB1v : |B1 y| ≤ C1 := weighted_segment_abs_bound (F 1) (fun s => s) a y C1
    (Set.Ioo_subset_Icc_self (hBand x t ht)) (Set.Ioo_subset_Icc_self hy) hC1 hField1 hWeightS
  have hB2v : |B2 y| ≤ C2 := weighted_segment_abs_bound (F 2) (fun s => s*s) a y C2
    (Set.Ioo_subset_Icc_self (hBand x t ht)) (Set.Ioo_subset_Icc_self hy) hC2 hField2 hWeightSS
  have hQ := quotient_second_derivative A B A1 B1 A2 B2 y hDa hDb hDa1 hDb1 hy
    (fun v hv => (hl.trans_le (hBB v hv).1).ne')
  have hEq : Definitions.AlphaInvariantLambda f a =ᶠ[𝓝 y] (fun v => A v/B v) := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with v hv
    simpa only [A,B,avg,F,iteratedDerivWithin_zero,one_mul] using
      lambda_eq_within_segment_ratio f a v l (hpC.of_le (by norm_num)) (hBand x t ht) hv hl
        (fun z hz => (hDensity x t ht z hz).1)
  rw [hEq.deriv_eq,hEq.deriv.deriv_eq,hQ.1,hQ.2]
  exact ⟨quotient_derivative_abs_bound _ _ _ _ l U C1 C2 C1 hl (hBB y hy) hAv hA1v hB1v hC1 hC2 hC1,
    quotient_second_derivative_abs_bound _ _ _ _ _ _ l U C1 C2 C3 C1 C2 hl hU
      (hBB y hy) hAv hA1v hA2v hB1v hB2v hC1 hC2 hC3 hC1 hC2⟩
/-- Assume [`q` is positive and `q` is strictly less than `1`](hyp:hq); [`p` represents the density of `P` relative to `((μX.prod intervalReference).prod intervalReference)`](hyp:hp); [`p` has two genuine treatment derivatives and one genuine outcome derivative within the closed unit intervals](hyp:hc); [the positive constants `l u` bound `p` almost everywhere under the product reference based on `μX`](hyp:hb); [the positive budgets `CX CY₁ CY₂` bound the treatment, first outcome, and second outcome derivatives of `p` almost everywhere under the reference based on `μX`](hyp:hd); [`p` has the specified mixed treatment orders zero to one and outcome orders zero to three, with continuous uniformly bounded mixed sections and the required genuine within derivatives](hyp:hmixed). Then [The normalized anchor lambda has uniformly bounded first and second outcome derivatives on every physical treatment section and interior outcome](goal). -/
lemma anchor_lambda_outcome_uniform_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      let L := Definitions.AlphaInvariantLambda (fun v => pa ((x,t),v)/eqdMarginal pa (x,t))
        (eqdQuantileRaw pa q (x,t))
      |deriv L y| ≤ C ∧ |deriv (deriv L) y| ≤ D := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨hs,_hcpa,hmpa,hB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  obtain ⟨r,hr,_hsmall,hBand⟩ := EqdInvariantMeasurableComponents.anchor_quantile_common_band
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  have hγBand (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      eqdQuantileRaw pa q (x,t) ∈ Set.Ioo (0 : ℝ) 1 := by
    have hh := hBand x t ht
    constructor <;> linarith [hh.1,hh.2]
  obtain ⟨C,D,hC,hD,hRaw⟩ := mixed_lambda_outcome_uniform_bounds pa hmpa
    (fun x t => eqdQuantileRaw pa q (x,t)) hγBand l u hb.1 (fun x t ht y hy => hB x t y ht hy)
  refine ⟨C,D,hC,hD,?_⟩
  intro x t ht y hy
  have hm := EqdInvariantBoundsComponents.section_marginal_bounds _ l u
    ((hs x).2.1 t ht).continuousOn (hB x t · ht ·)
  have hEq : Definitions.AlphaInvariantLambda (fun v => pa ((x,t),v)/eqdMarginal pa (x,t))
      (eqdQuantileRaw pa q (x,t)) =
      Definitions.AlphaInvariantLambda (fun v => pa ((x,t),v)) (eqdQuantileRaw pa q (x,t)) := by
    funext v
    exact EqdTreatmentComponents.lambda_div_const _ _ _ _ (hb.1.trans_le hm.1).ne'
  dsimp only
  rw [hEq]
  exact hRaw x t ht y hy
end Papers.GeneralFunctional.EqdLambdaBoundsComponents
