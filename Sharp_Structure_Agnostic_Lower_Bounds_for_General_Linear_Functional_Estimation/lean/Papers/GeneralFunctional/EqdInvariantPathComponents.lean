module
public import Papers.GeneralFunctional.EqdSmoothDirectionComponents
public import Papers.GeneralFunctional.EqdFeasibilityComponents
/-!
# Actual affine-path feasibility and quantile location

A positive common step controls every original density/derivative budget and
the quantile buffer. The literal affine path has the original smooth domain,
represents the actual selected signedPathLaw, and keeps its actual perturbed
quantile in the invariant-extension bracket. All closed step/coordinate
boundaries and both signs are retained.
-/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.EqdInvariantPathComponents
/-- With [strict positivity of `l`](hyp:hl); [strict positivity of `u`](hyp:hu); [strict positivity of `CX`](hyp:hx); [strict positivity of `CY`](hyp:hy); [strict positivity of `CYY`](hyp:hyy); [strict positivity of `r`](hyp:hr); [nonnegativity of `C0`](hyp:h0); [nonnegativity of `CT`](hyp:ht); [nonnegativity of `HY`](hyp:hY); [nonnegativity of `HYY`](hyp:hYY), [There is a strictly positive common time cap ct such that every |s|≤ct simultaneously satisfies |s|C0≤l/2, |s|C0≤u, |s|CT≤CX, |s|HY≤CY, |s|HYY≤CYY, and |s|C0≤rl](goal). -/
lemma common_step (l u CX CY CYY r C0 CT HY HYY : ℝ)
    (hl : 0 < l) (hu : 0 < u) (hx : 0 < CX) (hy : 0 < CY) (hyy : 0 < CYY) (hr : 0 < r)
    (h0 : 0 ≤ C0) (ht : 0 ≤ CT) (hY : 0 ≤ HY) (hYY : 0 ≤ HYY) :
    ∃ ct : ℝ, 0 < ct ∧ ∀ s, |s| ≤ ct →
      |s| * C0 ≤ l/2 ∧ |s| * C0 ≤ u ∧ |s| * CT ≤ CX ∧ |s| * HY ≤ CY ∧
      |s| * HYY ≤ CYY ∧ |s| * C0 ≤ r*l := by
  let M := min (l/2) (min u (min CX (min CY (min CYY (r*l)))))
  let D := 1+C0+CT+HY+HYY
  have hM : 0 < M := by dsimp only [M]; exact lt_min (by positivity) (lt_min hu (lt_min hx (lt_min hy (lt_min hyy (mul_pos hr hl)))))
  have hD : 0 < D := by dsimp only [D]; linarith
  refine ⟨M/D,div_pos hM hD,?_⟩
  intro s hs
  have hBound (c : ℝ) (hc : 0 ≤ c) (hcD : c ≤ D) : |s| * c ≤ M := by
    calc
      _ ≤ (M/D)*D := mul_le_mul hs hcD hc (div_pos hM hD).le
      _ = M := div_mul_cancel₀ M hD.ne'
  have h0B := hBound C0 h0 (by dsimp only [D]; linarith)
  have hTB := hBound CT ht (by dsimp only [D]; linarith)
  have hYB := hBound HY hY (by dsimp only [D]; linarith)
  have hYYB := hBound HYY hYY (by dsimp only [D]; linarith)
  have hMl : M ≤ l/2 := min_le_left _ _
  have hMu : M ≤ u := (min_le_right _ _).trans (min_le_left _ _)
  have hMx : M ≤ CX := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hMy : M ≤ CY := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hMyy : M ≤ CYY := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hMr : M ≤ r*l := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  exact ⟨h0B.trans hMl,h0B.trans hMu,hTB.trans hMx,hYB.trans hMy,hYYB.trans hMyy,h0B.trans hMr⟩
/-- Assume [C1 treatment sections, C2 outcome sections, the density box [l/2,2u], and the doubled treatment and first two outcome derivative budgets at every physical point (`EqdSmoothDomain l u (CX/2) (CY/2) (CYY/2) p`)](hyp:hp), and [the quantified bounds and implications `∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ y ∈ Set.Icc (0 : ℝ) 1, l ≤ p ((x,t),y) ∧ p ((x,t),y) ≤ u`](hyp:hpB), and [the pointwise continuous differentiability `∀ x y, ContDiffOn ℝ 1 (fun t => h ((x,t),y)) (Set.Icc (0 : ℝ) 1)`](hyp:hT), and [the pointwise continuous differentiability `∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → ContDiff ℝ 2 (fun y => h ((x,t),y))`](hyp:hY), and [the quantified bounds and implications `∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ y, |h ((x,t),y)| ≤ C0 ∧ |derivWithin (fun v => h ((x,v),y)) (Set.Icc 0 1) t| ≤ CT ∧ |deriv (fun v => h ((x,t),v)) y| ≤ HY ∧ |deriv (deriv (fun v => h ((x,t),v))) y| ≤ HYY`](hyp:hB), and [the quantitative bound `|s| * C0 ≤ l/2 ∧ |s| * C0 ≤ u ∧ |s| * CT ≤ CX ∧ |s| * HY ≤ CY ∧ |s| * HYY ≤ CYY`](hyp:hStep). Then [The affine perturbation remains in the specified smooth EQD domain](goal).

The conclusion in notation is `EqdSmoothDomain l u CX CY CYY fun o => p o + s * h o`. -/
lemma affine_smooth_domain {X : Type*} (p h : (X × ℝ) × ℝ → ℝ)
    (l u CX CY CYY C0 CT HY HYY s : ℝ)
    (hp : EqdSmoothDomain l u (CX/2) (CY/2) (CYY/2) p)
    (hpB : ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ y ∈ Set.Icc (0 : ℝ) 1, l ≤ p ((x,t),y) ∧ p ((x,t),y) ≤ u)
    (hT : ∀ x y, ContDiffOn ℝ 1 (fun t => h ((x,t),y)) (Set.Icc (0 : ℝ) 1))
    (hY : ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → ContDiff ℝ 2 (fun y => h ((x,t),y)))
    (hB : ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ y,
      |h ((x,t),y)| ≤ C0 ∧ |derivWithin (fun v => h ((x,v),y)) (Set.Icc 0 1) t| ≤ CT ∧
      |deriv (fun v => h ((x,t),v)) y| ≤ HY ∧ |deriv (deriv (fun v => h ((x,t),v))) y| ≤ HYY)
    (hStep : |s| * C0 ≤ l/2 ∧ |s| * C0 ≤ u ∧ |s| * CT ≤ CX ∧ |s| * HY ≤ CY ∧ |s| * HYY ≤ CYY) :
    EqdSmoothDomain l u CX CY CYY (fun o => p o+s*h o) := by
  intro x
  refine ⟨?_,?_,?_⟩
  · intro y hy
    exact ((hp x).1 y hy).add (contDiffOn_const.mul (hT x y))
  · intro t ht
    exact ((hp x).2.1 t ht).add (contDiffOn_const.mul (hY x t ht).contDiffOn)
  · intro t ht y hy
    have hpb := (hp x).2.2 t ht y hy
    have hhb := hB x t ht y
    have hAbs : |s*h ((x,t),y)| ≤ |s| * C0 := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hhb.1 (abs_nonneg s)
    have hDT := ((((hp x).1 y hy).differentiableOn (by norm_num)) t ht).hasDerivWithinAt.add
      ((((hT x y).differentiableOn (by norm_num)) t ht).hasDerivWithinAt.const_mul s)
    have hTV : derivWithin (fun v => p ((x,v),y)+s*h ((x,v),y)) (Set.Icc 0 1) t =
        derivWithin (fun v => p ((x,v),y)) (Set.Icc 0 1) t+
          s*derivWithin (fun v => h ((x,v),y)) (Set.Icc 0 1) t := hDT.derivWithin (uniqueDiffOn_Icc_zero_one t ht)
    have hYV (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
        derivWithin (fun w => p ((x,t),w)+s*h ((x,t),w)) (Set.Icc 0 1) v =
        derivWithin (fun w => p ((x,t),w)) (Set.Icc 0 1) v+s*deriv (fun w => h ((x,t),w)) v := by
      have hh := ((((hp x).2.1 t ht).differentiableOn (by norm_num)) v hv).hasDerivWithinAt.add
        (((hY x t ht).differentiable (by norm_num) v).hasDerivAt.hasDerivWithinAt.const_mul s)
      exact hh.derivWithin (uniqueDiffOn_Icc_zero_one v hv)
    have hpPrime : ContDiffOn ℝ 1 (derivWithin (fun w => p ((x,t),w)) (Set.Icc 0 1)) (Set.Icc (0 : ℝ) 1) :=
      ((hp x).2.1 t ht).derivWithin uniqueDiffOn_Icc_zero_one (by norm_num)
    have hDYY := (((hpPrime.differentiableOn (by norm_num)) y hy).hasDerivWithinAt).add
      (((hY x t ht).differentiable_deriv_two y).hasDerivAt.hasDerivWithinAt.const_mul s)
    have hYYV : derivWithin (fun v => derivWithin (fun w => p ((x,t),w)+s*h ((x,t),w)) (Set.Icc 0 1) v)
        (Set.Icc 0 1) y =
        derivWithin (derivWithin (fun w => p ((x,t),w)) (Set.Icc 0 1)) (Set.Icc 0 1) y+
          s*deriv (deriv (fun w => h ((x,t),w))) y := by
      rw [derivWithin_congr hYV (hYV y hy)]
      exact hDYY.derivWithin (uniqueDiffOn_Icc_zero_one y hy)
    have hpT : |derivWithin (fun v => p ((x,v),y)) (Set.Icc 0 1) t| ≤ CX := by
      simpa only [show 2*(CX/2)=CX by ring] using hpb.2.2.1
    have hpY : |derivWithin (fun v => p ((x,t),v)) (Set.Icc 0 1) y| ≤ CY := by
      simpa only [show 2*(CY/2)=CY by ring] using hpb.2.2.2.1
    have hpYY : |derivWithin (derivWithin (fun w => p ((x,t),w)) (Set.Icc 0 1)) (Set.Icc 0 1) y| ≤ CYY := by
      simpa only [show 2*(CYY/2)=CYY by ring] using hpb.2.2.2.2
    refine ⟨?_,?_,?_,?_,?_⟩
    · have hh := hpB x t ht y hy
      have hn := neg_abs_le (s*h ((x,t),y))
      linarith [hStep.1]
    · have hh := hpB x t ht y hy
      have hu := le_abs_self (s*h ((x,t),y))
      linarith [hStep.2.1]
    · rw [hTV]
      have hh : |s*derivWithin (fun v => h ((x,v),y)) (Set.Icc 0 1) t| ≤ CX := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left hhb.2.1 (abs_nonneg s)).trans hStep.2.2.1
      exact (abs_add_le _ _).trans ((add_le_add hpT hh).trans_eq (by ring))
    · rw [hYV y hy]
      have hh : |s*deriv (fun v => h ((x,t),v)) y| ≤ CY := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left hhb.2.2.1 (abs_nonneg s)).trans hStep.2.2.2.1
      exact (abs_add_le _ _).trans ((add_le_add hpY hh).trans_eq (by ring))
    · rw [hYYV]
      have hh : |s*deriv (deriv (fun v => h ((x,t),v))) y| ≤ CYY := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left hhb.2.2.2 (abs_nonneg s)).trans hStep.2.2.2.2
      exact (abs_add_le _ _).trans ((add_le_add hpYY hh).trans_eq (by ring))
/-- [The conclusion gives for almost every `z` under `μX.prod intervalReference`, membership of `z.2` in `Icc 0 1`](goal). -/
lemma reference_treatment_ae {X : Type*} [MeasurableSpace X] (μX : Measure X) :
    ∀ᵐ z ∂μX.prod intervalReference, z.2 ∈ Set.Icc (0 : ℝ) 1 := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference]; infer_instance
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_snd)).mpr
  exact Filter.Eventually.of_forall (fun _ => ae_restrict_mem measurableSet_Icc)
/-- [Both physical real coordinates belong to the closed unit interval almost everywhere under the triple reference](goal).

The conclusion in notation is `∀ᵐ (o : (X × ℝ) × ℝ) ∂(μX.prod intervalReference).prod intervalReference, o.1.2 ∈ Set.Icc 0 1 ∧ o.2 ∈ Set.Icc 0 1`. -/
lemma reference_points_ae {X : Type*} [MeasurableSpace X] (μX : Measure X) :
    ∀ᵐ o ∂(μX.prod intervalReference).prod intervalReference,
      o.1.2 ∈ Set.Icc (0 : ℝ) 1 ∧ o.2 ∈ Set.Icc (0 : ℝ) 1 := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference]; infer_instance
  have hm : MeasurableSet {o : (X × ℝ) × ℝ | o.1.2 ∈ Set.Icc (0 : ℝ) 1 ∧ o.2 ∈ Set.Icc (0 : ℝ) 1} :=
    (measurableSet_Icc.preimage measurable_fst.snd).inter (measurableSet_Icc.preimage measurable_snd)
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  filter_upwards [reference_treatment_ae μX] with z hz
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  exact ⟨hz,hy⟩
/-- Assume [`h` is integrable under `((μX.prod intervalReference).prod intervalReference)`](hyp:hi); [for every `x t`, `t` belongs to `Set.Icc (0 : ℝ) 1` implies `(∫ y in (0 : ℝ)..1, h ((x,t),y))` equals `0`](hyp:h0). Then [Zero outcome-section mass gives zero joint reference integral](goal). -/
lemma integral_zero_of_outcome_mass_zero {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [SigmaFinite μX] (h : (X × ℝ) × ℝ → ℝ)
    (hi : Integrable h ((μX.prod intervalReference).prod intervalReference))
    (h0 : ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → (∫ y in (0 : ℝ)..1, h ((x,t),y)) = 0) :
    (∫ o, h o ∂(μX.prod intervalReference).prod intervalReference) = 0 := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference]; infer_instance
  rw [integral_prod h hi]
  apply integral_eq_zero_of_ae
  filter_upwards [reference_treatment_ae μX] with z hz
  have hEq : (∫ y, h (z,y) ∂intervalReference) = ∫ y in (0 : ℝ)..1, h (z,y) := by
    dsimp only [intervalReference]
    rw [intervalIntegral.integral_of_le (by norm_num),← integral_Icc_eq_integral_Ioc]
  rw [hEq]
  exact h0 z.1 z.2 hz
/-- Assume [`p` represents the density of `P` relative to `((μX.prod intervalReference).prod intervalReference)`](hyp:hp); [`h` is measurable](hyp:hm); [`h` is integrable under `((μX.prod intervalReference).prod intervalReference)`](hyp:hi); [`((μX.prod intervalReference).prod intervalReference).withDensityᵥ h` equals `H`](hyp:hH); [for every `x t`, `t` belongs to `Set.Icc (0 : ℝ) 1` implies `(∫ y in (0 : ℝ)..1, h ((x,t),y))` equals `0`](hyp:h0); [for every `x t`, `t` belongs to `Set.Icc (0 : ℝ) 1` implies for every `y ∈ Set.Icc (0 : ℝ) 1`, `p ((x,t),y)+s*h ((x,t),y)` is nonnegative](hyp:hn). Then [The literal affine density represents the actual signed-path probability law](goal). -/
lemma affine_actual_pathlaw {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p h : (X × ℝ) × ℝ → ℝ)
    (H : SignedMeasure ((X × ℝ) × ℝ))
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hm : Measurable h) (hi : Integrable h ((μX.prod intervalReference).prod intervalReference))
    (hH : ((μX.prod intervalReference).prod intervalReference).withDensityᵥ h = H)
    (h0 : ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → (∫ y in (0 : ℝ)..1, h ((x,t),y)) = 0)
    (s : ℝ) (hn : ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p ((x,t),y)+s*h ((x,t),y)) :
    RepresentsDensity ((μX.prod intervalReference).prod intervalReference) (signedPathLaw P H s)
      (fun o => p o+s*h o) := by
  have hNonneg : ∀ᵐ o ∂(μX.prod intervalReference).prod intervalReference, 0 ≤ p o+s*h o := by
    filter_upwards [reference_points_ae μX] with o ho
    exact hn o.1.1 o.1.2 ho.1 o.2 ho.2
  obtain ⟨R,hSigned,hRep⟩ := EqdFeasibilityComponents.affine_probability _ P p h hp hm hi
    (integral_zero_of_outcome_mass_zero μX h hi h0) s hNonneg
  rw [hH] at hSigned
  have hSelected := signedPathLaw_realizes P H s ⟨R,hSigned⟩
  have hEq : (signedPathLaw P H s : Measure ((X × ℝ) × ℝ)) = R :=
    Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp (hSelected.trans hSigned.symm)
  exact ⟨hRep.1,hRep.2.1,hRep.2.2.trans hEq.symm⟩
/-- Assume [continuity on the indicated set (`ContinuousOn f (Set.Icc 0 1)`)](hyp:hf); [the quantified bounds `∀ y ∈ Set.Icc 0 1, l ≤ f y`](hyp:hl); [membership `a ∈ Set.Icc 0 1`](hyp:ha); [membership `b ∈ Set.Icc 0 1`](hyp:hb); [the numerical bounds `a ≤ b`](hyp:hab). Then [The increase of the prefix integral between ordered endpoints is at least their distance times the density lower bound](goal).

In notation: `l * (b - a) ≤ (∫ (y : ℝ) in 0..b, f y) - ∫ (y : ℝ) in 0..a, f y`. -/
lemma prefix_difference_lower (f : ℝ → ℝ) (l a b : ℝ)
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hl : ∀ y ∈ Set.Icc (0 : ℝ) 1, l ≤ f y)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) :
    l*(b-a) ≤ (∫ y in (0 : ℝ)..b, f y)-(∫ y in (0 : ℝ)..a, f y) := by
  have hi (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) : IntervalIntegrable f volume 0 v :=
    (hf.mono (Set.Icc_subset_Icc le_rfl hv.2)).intervalIntegrable_of_Icc hv.1
  rw [intervalIntegral.integral_interval_sub_left (hi b hb) (hi a ha)]
  have hc := hf.mono (Set.Icc_subset_Icc ha.1 hb.2)
  have hh := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => l) volume a b)
    (hc.intervalIntegrable_of_Icc hab) (fun y hy => hl y ⟨ha.1.trans hy.1,hy.2.trans hb.2⟩)
  simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm] using hh
/-- Assume [continuity on the indicated set (`ContinuousOn f (Set.Icc 0 1)`)](hyp:hf); [continuity on the indicated set (`ContinuousOn h (Set.Icc 0 1)`)](hyp:hh); [the numerical bounds `0 < q ∧ q < 1`](hyp:hq); [positivity of `l`](hyp:hl); [positivity of `r`](hyp:hr); [the numerical bounds `r ≤ 1 / 16`](hyp:hsmall); [nonnegativity of `C`](hyp:hC); [the quantified bounds `∀ y ∈ Set.Icc 0 1, l ≤ f y`](hyp:hLower); [the quantified bounds `∀ y ∈ Set.Icc 0 1, |h y| ≤ C`](hyp:hB); [the equality `∫ (y : ℝ) in 0..1, h y = 0`](hyp:h0); [membership `γ ∈ Set.Icc (4 * r) (1 - 4 * r)`](hyp:hΓ); [the equality `∫ (y : ℝ) in 0..γ, f y = q * ∫ (y : ℝ) in 0..1, f y`](hyp:hRoot); [the numerical bounds `|s| * C ≤ r * l`](hyp:hStep); [the quantified bounds `∀ y ∈ Set.Icc 0 1, 0 < f y + s * h y`](hyp:hPos). Then [The affine conditional quantile stays in the closed interval between twice the margin and one minus twice the margin](goal).

In notation: `StatLean.HypothesisTesting.quantile (fun y => if y < 0 then 0 else if 1 < y then 1 else (∫ (v : ℝ) in 0..y, f v + s * h v) / ∫ (v : ℝ) in 0..1, f v + s * h v) q ∈ Set.Icc (2 * r) (1 - 2 * r)`. -/
lemma affine_quantile_location (f h : ℝ → ℝ) (q l r C s γ : ℝ)
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (hh : ContinuousOn h (Set.Icc (0 : ℝ) 1))
    (hq : 0 < q ∧ q < 1) (hl : 0 < l) (hr : 0 < r) (hsmall : r ≤ 1/16) (hC : 0 ≤ C)
    (hLower : ∀ y ∈ Set.Icc (0 : ℝ) 1, l ≤ f y)
    (hB : ∀ y ∈ Set.Icc (0 : ℝ) 1, |h y| ≤ C)
    (h0 : (∫ y in (0 : ℝ)..1, h y) = 0)
    (hΓ : γ ∈ Set.Icc (4*r) (1-4*r))
    (hRoot : (∫ y in (0 : ℝ)..γ, f y) = q*(∫ y in (0 : ℝ)..1, f y))
    (hStep : |s| * C ≤ r*l)
    (hPos : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < f y+s*h y) :
    StatLean.HypothesisTesting.quantile
      (fun y => if y < 0 then 0 else if 1 < y then 1 else
        (∫ v in (0 : ℝ)..y, f v+s*h v)/(∫ v in (0 : ℝ)..1, f v+s*h v)) q ∈
        Set.Icc (2*r) (1-2*r) := by
  let m := ∫ y in (0 : ℝ)..1, f y
  let g := fun y => f y+s*h y
  let G := fun y => if y < 0 then 0 else if 1 < y then 1 else (∫ v in (0 : ℝ)..y, g v)/(∫ v in (0 : ℝ)..1, g v)
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hγ01 : γ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hΓ.1],by linarith [hΓ.2]⟩
  have hLo : 2*r ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity,by linarith⟩
  have hHi : 1-2*r ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith,by linarith⟩
  have hml := prefix_difference_lower f l 0 1 hf hLower (by norm_num) (by norm_num) h01
  have hml' : l ≤ m := by simpa only [m,sub_zero,mul_one,intervalIntegral.integral_same] using hml
  have hm : 0 < m := hl.trans_le hml' 
  have hGapL := prefix_difference_lower f l (2*r) γ hf hLower hLo hγ01 (by linarith [hΓ.1])
  have hGapR := prefix_difference_lower f l γ (1-2*r) hf hLower hγ01 hHi (by linarith [hΓ.2])
  have hIntEq (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
      (∫ v in (0 : ℝ)..y, g v) = (∫ v in (0 : ℝ)..y, f v)+s*(∫ v in (0 : ℝ)..y, h v) := by
    rw [intervalIntegral.integral_add
      ((hf.mono (Set.Icc_subset_Icc le_rfl hy.2)).intervalIntegrable_of_Icc hy.1)
      (((hh.mono (Set.Icc_subset_Icc le_rfl hy.2)).intervalIntegrable_of_Icc hy.1).const_mul s),intervalIntegral.integral_const_mul]
  have hMass : (∫ v in (0 : ℝ)..1, g v) = m := by rw [hIntEq 1 (by norm_num),h0,mul_zero,add_zero]
  have hError (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) : |s*(∫ v in (0 : ℝ)..y, h v)| ≤ r*l := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left
      (EqdInvariantBoundsComponents.signed_integral_abs_bound h 0 y C (by norm_num) hy hC hB) (abs_nonneg s)).trans hStep
  have hLow : (∫ v in (0 : ℝ)..2*r, g v) < q*m := by
    rw [hIntEq (2*r) hLo]
    have he := le_abs_self (s*(∫ v in (0 : ℝ)..2*r, h v))
    have hgap : 2*r*l ≤ (∫ v in (0 : ℝ)..γ, f v)-(∫ v in (0 : ℝ)..2*r, f v) := by
      nlinarith [mul_nonneg hl.le (by linarith [hΓ.1] : 0 ≤ γ-4*r)]
    dsimp only [m] at *
    nlinarith [hError (2*r) hLo,mul_pos hr hl]
  have hHigh : q*m < (∫ v in (0 : ℝ)..1-2*r, g v) := by
    rw [hIntEq (1-2*r) hHi]
    have he := neg_abs_le (s*(∫ v in (0 : ℝ)..1-2*r, h v))
    have hgap : 2*r*l ≤ (∫ v in (0 : ℝ)..1-2*r, f v)-(∫ v in (0 : ℝ)..γ, f v) := by
      nlinarith [mul_nonneg hl.le (by linarith [hΓ.2] : 0 ≤ 1-4*r-γ)]
    dsimp only [m] at *
    nlinarith [hError (1-2*r) hHi,mul_pos hr hl]
  have hgC : ContinuousOn g (Set.Icc (0 : ℝ) 1) := hf.add (continuousOn_const.mul hh)
  obtain ⟨hmono,hcont,hne,hbdd⟩ := EqdInvariantMeasurableComponents.normalized_cdf_properties g hgC hPos q hq
  have hGLow : G (2*r) < q := by
    dsimp only [G]
    rw [if_neg (by linarith : ¬2*r < 0),if_neg (by linarith : ¬1 < 2*r),hMass]
    exact (div_lt_iff₀ hm).mpr hLow
  have hGHigh : q ≤ G (1-2*r) := by
    dsimp only [G]
    rw [if_neg (by linarith : ¬1-2*r < 0),if_neg (by linarith : ¬1 < 1-2*r),hMass]
    exact (le_div_iff₀ hm).mpr hHigh.le
  have hLowQ : ¬StatLean.HypothesisTesting.quantile G q ≤ 2*r := by
    intro hqLow
    exact (not_le_of_gt hGLow) ((StatLean.HypothesisTesting.quantile_le_iff hmono (fun y => hcont.continuousWithinAt) hne hbdd).mp hqLow)
  exact ⟨(lt_of_not_ge hLowQ).le,
    (StatLean.HypothesisTesting.quantile_le_iff hmono (fun y => hcont.continuousWithinAt) hne hbdd).mpr hGHigh⟩

end Papers.GeneralFunctional.EqdInvariantPathComponents
