module
public import Papers.GeneralFunctional.EqdExponentialComponents
public import Mathlib.Analysis.Calculus.Deriv.Support
/-!
# One bounded regular moment extension and actual smooth signed direction

The same fixed cutoff, bumps and moment formula carry measurability, moments,
separate treatment C1/outcome C2 regularity and all uniform derivative bounds.
Mass scaling then gives one actual H/h with integrability, finite infinity norm,
zero outcome mass and positive original prefix. The normalized h/m retains the
same invariant extension. Treatment and outcome endpoints are included where
required, using only the original third outcome derivative.

The positive common step, affine-path feasibility and perturbed-quantile
invariance required by T24 are still separate proof obligations.
-/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.EqdSmoothDirectionComponents
/-- With [continuity of `χ`](hyp:hχ); [continuity of `d` on `(Icc a b)`](hyp:hd); [inclusion of `tsupport χ` in `Ioo a b`](hyp:hs), [The function `fun y => χ y * d y` is continuous](goal). -/
lemma cutoff_continuous (χ d : ℝ → ℝ) (a b : ℝ) (hχ : Continuous χ)
    (hd : ContinuousOn d (Set.Icc a b)) (hs : tsupport χ ⊆ Set.Ioo a b) :
    Continuous (fun y => χ y*d y) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  by_cases hy : y ∈ Set.Ioo a b
  · exact hχ.continuousAt.mul (hd.continuousAt (Icc_mem_nhds hy.1 hy.2))
  · have hout : y ∉ tsupport χ := fun h => hy (hs h)
    apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hout] with z hz
    simp [hz]
/-- Assume [membership or inclusion `tsupport χ ⊆ Set.Ioo a b`](hyp:hs), and [the pointwise continuous differentiability `∀ y ∈ Set.Icc a b, ContDiffOn ℝ 1 (fun t => d (t,y)) (Set.Icc (0 : ℝ) 1)`](hyp:hd). Then [For every outcome, multiplying the treatment section by the outcome cutoff gives a C1 treatment function](goal).

The conclusion in notation is `ContDiffOn ℝ 1 (fun t => χ y * d (t, y)) (Set.Icc 0 1)`. -/
lemma cutoff_treatment_C1 (χ : ℝ → ℝ) (d : ℝ × ℝ → ℝ) (a b : ℝ)
    (hs : tsupport χ ⊆ Set.Ioo a b)
    (hd : ∀ y ∈ Set.Icc a b, ContDiffOn ℝ 1 (fun t => d (t,y)) (Set.Icc (0 : ℝ) 1)) :
    ∀ y, ContDiffOn ℝ 1 (fun t => χ y*d (t,y)) (Set.Icc (0 : ℝ) 1) := by
  intro y
  by_cases hy : y ∈ Set.Icc a b
  · exact contDiffOn_const.mul (hd y hy)
  · have hz : χ y = 0 := by
      apply Function.notMem_support.mp
      intro hn
      exact hy (Set.Ioo_subset_Icc_self (hs (subset_closure hn)))
    simpa only [hz,zero_mul] using (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ => (0 : ℝ)) (Set.Icc (0 : ℝ) 1))
/-- With [inclusion of `tsupport χ` in `Ioo a b`](hyp:hs); [for every `y ∈ Icc a b`, continuous differentiability of `(fun t => d (t, y))` on `(Icc 0 1)`](hyp:hd); [membership of `t` in `Icc 0 1`](hyp:ht), [The exact identity `derivWithin (fun v => χ y * d (v, y)) (Icc 0 1) t = χ y * derivWithin (fun v => d (v, y)) (Icc 0 1) t` holds](goal). -/
lemma cutoff_treatment_derivative (χ : ℝ → ℝ) (d : ℝ × ℝ → ℝ) (a b : ℝ)
    (hs : tsupport χ ⊆ Set.Ioo a b)
    (hd : ∀ y ∈ Set.Icc a b, ContDiffOn ℝ 1 (fun t => d (t,y)) (Set.Icc (0 : ℝ) 1))
    (t y : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    derivWithin (fun v => χ y*d (v,y)) (Set.Icc 0 1) t =
      χ y*derivWithin (fun v => d (v,y)) (Set.Icc 0 1) t := by
  by_cases hy : y ∈ Set.Icc a b
  · exact derivWithin_const_mul (χ y) (((hd y hy).differentiableOn (by norm_num)) t ht)
  · have hz : χ y = 0 := by
      apply Function.notMem_support.mp
      intro hn
      exact hy (Set.Ioo_subset_Icc_self (hs (subset_closure hn)))
    simp only [hz,zero_mul]
    exact (hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) (0 : ℝ)).derivWithin
      (uniqueDiffOn_Icc_zero_one t ht)
/-- Assume [`r` belongs to `Set.Icc (0 : ℝ) 1`](hyp:hr); [`C` is nonnegative](hyp:hC); [for every `y ∈ Set.Icc (0 : ℝ) 1`, `(fun t => e (t,y))` is C`1` on `(Set.Icc (0 : ℝ) 1)` over `ℝ`](hyp:hT); [for every `t ∈ Set.Icc (0 : ℝ) 1`, `(fun y => e (t,y))` is continuous on `(Set.Icc (0 : ℝ) 1)`](hyp:hY); [for every `t ∈ Set.Icc (0 : ℝ) 1`, `(fun y => derivWithin (fun v => e (v,y)) (Set.Icc 0 1) t)` is continuous on `(Set.Icc (0 : ℝ) 1)`](hyp:hYT); [for every `t ∈ Set.Icc (0 : ℝ) 1`, for every `y ∈ Set.Icc (0 : ℝ) 1`, `|derivWithin (fun v => e (v,y)) (Set.Icc 0 1) t|` is at most `C`](hyp:hB). Then [The fixed-prefix integral is C1 in treatment, its within derivative is the integral of the treatment derivative, and that derivative has absolute value at most `C`](goal). -/
lemma prefix_treatment_regular (e : ℝ × ℝ → ℝ) (r C : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hC : 0 ≤ C)
    (hT : ∀ y ∈ Set.Icc (0 : ℝ) 1, ContDiffOn ℝ 1 (fun t => e (t,y)) (Set.Icc (0 : ℝ) 1))
    (hY : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContinuousOn (fun y => e (t,y)) (Set.Icc (0 : ℝ) 1))
    (hYT : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContinuousOn
      (fun y => derivWithin (fun v => e (v,y)) (Set.Icc 0 1) t) (Set.Icc (0 : ℝ) 1))
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |derivWithin (fun v => e (v,y)) (Set.Icc 0 1) t| ≤ C) :
    ContDiffOn ℝ 1 (fun t => ∫ y in (0 : ℝ)..r, e (t,y)) (Set.Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun v => ∫ y in (0 : ℝ)..r, e (v,y))
          (∫ y in (0 : ℝ)..r, derivWithin (fun v => e (v,y)) (Set.Icc 0 1) t) (Set.Icc 0 1) t ∧
        |derivWithin (fun v => ∫ y in (0 : ℝ)..r, e (v,y)) (Set.Icc 0 1) t| ≤ C := by
  let S := Set.Icc (0 : ℝ) 1
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) r)
  have : IsFiniteMeasure ν := by dsimp only [ν]; infer_instance
  have hsub : Set.Icc (0 : ℝ) r ⊆ S := Set.Icc_subset_Icc le_rfl hr.2
  have hInt (t : ℝ) (ht : t ∈ S) : Integrable (fun y => e (t,y)) ν := (hY t ht |>.mono hsub).integrableOn_Icc
  have hD (t : ℝ) (ht : t ∈ S) :
      HasDerivWithinAt (fun v => ∫ y, e (v,y) ∂ν)
        (∫ y, derivWithin (fun v => e (v,y)) S t ∂ν) S t := by
    apply EqdImplicitComponents.integral_hasDerivWithinAt_of_dominated_slopes ν S t ht
      (fun v y => e (v,y)) (fun y => derivWithin (fun v => e (v,y)) S t) C hInt _ _ (integrable_const _)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      exact (((hT y (hsub hy)).differentiableOn (by norm_num)) t ht).hasDerivWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      intro a ha b hb
      have hh := Convex.norm_image_sub_le_of_norm_derivWithin_le
        ((hT y (hsub hy)).differentiableOn (by norm_num))
        (fun v hv => by simpa only [Real.norm_eq_abs] using hB v hv y (hsub hy)) (convex_Icc (0 : ℝ) 1) hb ha
      simpa only [Real.norm_eq_abs] using hh
  have hDC : ContinuousOn (fun t => ∫ y, derivWithin (fun v => e (v,y)) S t ∂ν) S := by
    apply continuousOn_of_dominated (bound := fun _ => C)
    · intro t ht
      exact (hYT t ht |>.mono hsub).integrableOn_Icc.aestronglyMeasurable
    · intro t ht
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      simpa only [Real.norm_eq_abs] using hB t ht y (hsub hy)
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      exact ((contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mp (hT y (hsub hy))).2
  have hEq (g : ℝ → ℝ) : (∫ y, g y ∂ν) = ∫ y in (0 : ℝ)..r, g y := by
    dsimp only [ν]
    rw [intervalIntegral.integral_of_le hr.1,← integral_Icc_eq_integral_Ioc]
  have hDer (t : ℝ) (ht : t ∈ S) := hD t ht
  simp_rw [hEq] at hDer hDC
  constructor
  · apply (contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mpr
    exact ⟨fun t ht => (hDer t ht).differentiableWithinAt,
      hDC.congr (fun t ht => (hDer t ht).derivWithin (uniqueDiffOn_Icc_zero_one t ht))⟩
  · intro t ht
    refine ⟨hDer t ht,?_⟩
    rw [(hDer t ht).derivWithin (uniqueDiffOn_Icc_zero_one t ht)]
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := r) (C := C)
      (f := fun y => derivWithin (fun v => e (v,y)) S t) (fun y hy => by
        have hy' : y ∈ S := ⟨(Set.uIoc_of_le hr.1 ▸ hy).1.le,(Set.uIoc_of_le hr.1 ▸ hy).2.trans hr.2⟩
        simpa only [Real.norm_eq_abs] using hB t ht y hy')
    have hLen : |r| ≤ 1 := by rw [abs_of_nonneg hr.1]; exact hr.2
    have hh' : |∫ y in (0 : ℝ)..r, derivWithin (fun v => e (v,y)) S t| ≤ C*|r| := by
      simpa only [Real.norm_eq_abs,sub_zero] using hh
    exact hh'.trans ((mul_le_mul_of_nonneg_left hLen hC).trans_eq (mul_one C))
/-- Assume [nonnegativity of `M`](hyp:hM); [the quantified bounds `∀ (y : ℝ), 0 ≤ χ y ∧ χ y ≤ 1`](hyp:hχ); [the set inclusion `tsupport χ ⊆ Set.Ioo a b`](hyp:hs); [the quantified bounds `∀ y ∈ Set.Icc a b, |d y| ≤ M`](hyp:hd). Then [Multiplication by the cutoff preserves the absolute bound on the indicated domain](goal).

In notation: `|χ y * d y| ≤ M`. -/
lemma cutoff_product_bound_on (χ d : ℝ → ℝ) (a b M : ℝ) (hM : 0 ≤ M)
    (hχ : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1) (hs : tsupport χ ⊆ Set.Ioo a b)
    (hd : ∀ y ∈ Set.Icc a b, |d y| ≤ M) : ∀ y, |χ y*d y| ≤ M := by
  intro y
  by_cases hz : χ y = 0
  · simpa only [hz,zero_mul,abs_zero] using hM
  · have hy := Set.Ioo_subset_Icc_self (hs (subset_closure (Function.mem_support.mpr hz)))
    rw [abs_mul,abs_of_nonneg (hχ y).1]
    exact (mul_le_mul (hχ y).2 (hd y hy) (abs_nonneg _) (by norm_num)).trans_eq (one_mul M)
/-- Assume [membership or inclusion `r ∈ Set.Icc (0 : ℝ) 1`](hyp:hr), and [nonnegativity `0 ≤ C`](hyp:hC), and [nonnegativity `0 ≤ CD`](hyp:_hCD), and [the pointwise continuous differentiability `∀ y, ContDiffOn ℝ 1 (fun t => e (t,y)) (Set.Icc (0 : ℝ) 1)`](hyp:hT), and [the quantified identities and implications `∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (fun y => e (t,y))`](hyp:hY), and [the quantified identities and implications `∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (fun y => derivWithin (fun v => e (v,y)) (Set.Icc 0 1) t)`](hyp:hYT), and [the quantified bounds and implications `∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y, |derivWithin (fun v => e (v,y)) (Set.Icc 0 1) t| ≤ C`](hyp:hB), and [the order of continuous differentiability specified by `ContDiffOn ℝ 1 dLeft (Set.Icc (0 : ℝ) 1)`](hyp:hL), and [the quantified bounds and implications `∀ t ∈ Set.Icc (0 : ℝ) 1, |derivWithin dLeft (Set.Icc 0 1) t| ≤ CD`](hyp:hLB). Then [The left and right moment-correction coefficients are C1 throughout the closed treatment interval and their within-derivatives are bounded by CD+C and C+(CD+C) respectively](goal).

The conclusion in notation is `have A := fun t => dLeft t - ∫ (y : ℝ) in 0..r, e (t, y); have B := fun t => (-∫ (y : ℝ) in 0..1, e (t, y)) - A t; ContDiffOn ℝ 1 A (Set.Icc 0 1) ∧ ContDiffOn ℝ 1 B (Set.Icc 0 1) ∧ ∀ t ∈ Set.Icc 0 1, |derivWithin A (Set.Icc 0 1) t| ≤ CD + C ∧ |derivWithin B (Set.Icc 0 1) t| ≤ C + (CD + C)`. -/
lemma moment_coefficients_regular (e : ℝ × ℝ → ℝ) (dLeft : ℝ → ℝ) (r C CD : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hC : 0 ≤ C) (_hCD : 0 ≤ CD)
    (hT : ∀ y, ContDiffOn ℝ 1 (fun t => e (t,y)) (Set.Icc (0 : ℝ) 1))
    (hY : ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (fun y => e (t,y)))
    (hYT : ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous
      (fun y => derivWithin (fun v => e (v,y)) (Set.Icc 0 1) t))
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y,
      |derivWithin (fun v => e (v,y)) (Set.Icc 0 1) t| ≤ C)
    (hL : ContDiffOn ℝ 1 dLeft (Set.Icc (0 : ℝ) 1))
    (hLB : ∀ t ∈ Set.Icc (0 : ℝ) 1, |derivWithin dLeft (Set.Icc 0 1) t| ≤ CD) :
    let A := fun t => dLeft t-∫ y in (0 : ℝ)..r, e (t,y)
    let B := fun t => -(∫ y in (0 : ℝ)..1, e (t,y))-A t
    ContDiffOn ℝ 1 A (Set.Icc (0 : ℝ) 1) ∧ ContDiffOn ℝ 1 B (Set.Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |derivWithin A (Set.Icc 0 1) t| ≤ CD+C ∧
        |derivWithin B (Set.Icc 0 1) t| ≤ C+(CD+C) := by
  have hP (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) := prefix_treatment_regular e s C hs hC
    (fun y _hy => hT y) (fun t ht => (hY t ht).continuousOn) (fun t ht => (hYT t ht).continuousOn)
    (fun t ht y _hy => hB t ht y)
  let A := fun t => dLeft t-∫ y in (0 : ℝ)..r, e (t,y)
  let B := fun t => -(∫ y in (0 : ℝ)..1, e (t,y))-A t
  have hA : ContDiffOn ℝ 1 A (Set.Icc (0 : ℝ) 1) := hL.sub (hP r hr).1
  have hBC : ContDiffOn ℝ 1 B (Set.Icc (0 : ℝ) 1) := (hP 1 (by norm_num)).1.neg.sub hA
  refine ⟨hA,hBC,?_⟩
  intro t ht
  have hLA := ((hL.differentiableOn (by norm_num)) t ht).hasDerivWithinAt
  have hRA := ((hP r hr).1.differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have hRB := ((hP 1 (by norm_num)).1.differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have hAT := hLA.sub hRA
  have hAVal : |derivWithin A (Set.Icc 0 1) t| ≤ CD+C := by
    have hVal : derivWithin A (Set.Icc 0 1) t = derivWithin dLeft (Set.Icc 0 1) t -
        derivWithin (fun v => ∫ y in (0 : ℝ)..r, e (v,y)) (Set.Icc 0 1) t :=
      hAT.derivWithin (uniqueDiffOn_Icc_zero_one t ht)
    rw [hVal]
    exact (abs_sub _ _).trans (add_le_add (hLB t ht) ((hP r hr).2 t ht).2)
  refine ⟨hAVal,?_⟩
  have hBT := hRB.neg.sub (((hA.differentiableOn (by norm_num)) t ht).hasDerivWithinAt)
  have hVal : derivWithin B (Set.Icc 0 1) t =
      -derivWithin (fun v => ∫ y in (0 : ℝ)..1, e (v,y)) (Set.Icc 0 1) t-derivWithin A (Set.Icc 0 1) t :=
    hBT.derivWithin (uniqueDiffOn_Icc_zero_one t ht)
  change |derivWithin B (Set.Icc 0 1) t| ≤ C+(CD+C)
  rw [hVal]
  exact (abs_sub _ _).trans (add_le_add (by simpa only [abs_neg] using ((hP 1 (by norm_num)).2 t ht).2) hAVal)
/-- Assume [membership or inclusion `r ∈ Set.Icc (0 : ℝ) 1`](hyp:hr), and [nonnegativity `0 ≤ C`](hyp:hC), and [nonnegativity `0 ≤ CD`](hyp:hCD), and [the pointwise continuous differentiability `∀ y, ContDiffOn ℝ 1 (fun t => e (t,y)) (Set.Icc (0 : ℝ) 1)`](hyp:hT), and [the quantified identities and implications `∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (fun y => e (t,y))`](hyp:hY), and [the quantified identities and implications `∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (fun y => derivWithin (fun v => e (v,y)) (Set.Icc 0 1) t)`](hyp:hYT), and [the quantified bounds and implications `∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y, |derivWithin (fun v => e (v,y)) (Set.Icc 0 1) t| ≤ C`](hyp:hB), and [the order of continuous differentiability specified by `ContDiffOn ℝ 1 dLeft (Set.Icc (0 : ℝ) 1)`](hyp:hL), and [the quantified bounds and implications `∀ t ∈ Set.Icc (0 : ℝ) 1, |derivWithin dLeft (Set.Icc 0 1) t| ≤ CD`](hyp:hLB), and [the quantified bounds and implications `∀ y, |ηL y| ≤ L`](hyp:hηL), and [the quantified bounds and implications `∀ y, |ηR y| ≤ R`](hyp:hηR). Then [The corrected extension has C1 treatment sections and the displayed uniform treatment-derivative bound](goal).

The conclusion in notation is `ContDiffOn ℝ 1 (fun t => EqdInvariantExtensionComponents.momentCorrection (fun v => e (t, v)) (dLeft t) r ηL ηR y) (Set.Icc 0 1) ∧ ∀ t ∈ Set.Icc 0 1, |derivWithin (fun t => EqdInvariantExtensionComponents.momentCorrection (fun v => e (t, v)) (dLeft t) r ηL ηR y) (Set.Icc 0 1) t| ≤ C + (CD + C) * L + (C + (CD + C)) * R`. -/
lemma momentCorrection_treatment_regular (e : ℝ × ℝ → ℝ) (dLeft ηL ηR : ℝ → ℝ)
    (r C CD L R : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hC : 0 ≤ C) (hCD : 0 ≤ CD)
    (hT : ∀ y, ContDiffOn ℝ 1 (fun t => e (t,y)) (Set.Icc (0 : ℝ) 1))
    (hY : ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (fun y => e (t,y)))
    (hYT : ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous
      (fun y => derivWithin (fun v => e (v,y)) (Set.Icc 0 1) t))
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y, |derivWithin (fun v => e (v,y)) (Set.Icc 0 1) t| ≤ C)
    (hL : ContDiffOn ℝ 1 dLeft (Set.Icc (0 : ℝ) 1))
    (hLB : ∀ t ∈ Set.Icc (0 : ℝ) 1, |derivWithin dLeft (Set.Icc 0 1) t| ≤ CD)
    (hηL : ∀ y, |ηL y| ≤ L) (hηR : ∀ y, |ηR y| ≤ R) :
    ∀ y, ContDiffOn ℝ 1 (fun t => EqdInvariantExtensionComponents.momentCorrection
        (fun v => e (t,v)) (dLeft t) r ηL ηR y) (Set.Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |derivWithin (fun t => EqdInvariantExtensionComponents.momentCorrection
        (fun v => e (t,v)) (dLeft t) r ηL ηR y) (Set.Icc 0 1) t| ≤
        C+(CD+C)*L+(C+(CD+C))*R := by
  let A := fun t => dLeft t-∫ y in (0 : ℝ)..r, e (t,y)
  let B := fun t => -(∫ y in (0 : ℝ)..1, e (t,y))-A t
  have hReg := moment_coefficients_regular e dLeft r C CD hr hC hCD hT hY hYT hB hL hLB
  intro y
  have hc : ContDiffOn ℝ 1 (fun t => e (t,y)+A t*ηL y+B t*ηR y) (Set.Icc (0 : ℝ) 1) :=
    ((hT y).add (hReg.1.mul contDiffOn_const)).add (hReg.2.1.mul contDiffOn_const)
  refine ⟨hc,?_⟩
  intro t ht
  have hD := ((((hT y).differentiableOn (by norm_num)) t ht).hasDerivWithinAt.add
    ((((hReg.1.differentiableOn (by norm_num)) t ht).hasDerivWithinAt).mul_const (ηL y))).add
    ((((hReg.2.1.differentiableOn (by norm_num)) t ht).hasDerivWithinAt).mul_const (ηR y))
  have hVal : derivWithin (fun t => EqdInvariantExtensionComponents.momentCorrection
      (fun v => e (t,v)) (dLeft t) r ηL ηR y) (Set.Icc 0 1) t =
      derivWithin (fun v => e (v,y)) (Set.Icc 0 1) t + derivWithin A (Set.Icc 0 1) t*ηL y +
      derivWithin B (Set.Icc 0 1) t*ηR y := hD.derivWithin (uniqueDiffOn_Icc_zero_one t ht)
  rw [hVal]
  have hNorm := hReg.2.2 t ht
  calc
    _ ≤ |derivWithin (fun v => e (v,y)) (Set.Icc 0 1) t|+
      |derivWithin A (Set.Icc 0 1) t*ηL y|+|derivWithin B (Set.Icc 0 1) t*ηR y| := by
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [abs_mul,abs_mul]
      exact add_le_add (add_le_add (hB t ht y)
        (mul_le_mul hNorm.1 (hηL y) (abs_nonneg _) (add_nonneg hCD hC)))
        (mul_le_mul hNorm.2 (hηR y) (abs_nonneg _) (by positivity))
/-- Assume [positivity `0 < q ∧ q < 1`](hyp:hq), and [the density representation `RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p`](hyp:hp), and [twice within-differentiable treatment sections and once within-differentiable outcome sections at all physical points (`Assumptions.EqdDensityDifferentiability p`)](hyp:hc), and [positive lower and upper density bounds holding almost everywhere under the triple reference (`Assumptions.EqdDensityBounds μX p l u`)](hyp:hb), and [positive treatment and first two outcome derivative budgets bounding their actual within-derivatives almost everywhere (`Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂`)](hyp:hd), and [existence of outcome derivatives through order three and treatment derivatives of those sections, with joint physical-section continuity and uniform bounds for treatment order below two and outcome order below four (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hmixed). Then [There is one r strictly positive and at most 1/16, nonnegative bounds CD,Ce and a compactly supported C2 cutoff between zero and one, equal to one on [2r,1−2r] and supported in (r/2,1−r/2), with all physical anchor quantiles in [4r,1−4r]. The same cutoff direction is C1 in treatment and globally C2 in outcome, its treatment derivative is outcome-continuous and bounded by Ce, the left exponential coefficient is C1 with derivative bounded by CD, and both moment-correction coefficients are C1 with derivative bounds CD+Ce and Ce+(CD+Ce)](goal).

The conclusion in notation is `have pa := eqdAnchorDensity μX P l u CX CY₁ CY₂; ∃ r CD Ce χ, 0 < r ∧ r ≤ 1 / 16 ∧ 0 ≤ CD ∧ 0 ≤ Ce ∧ ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧ (∀ (y : ℝ), 0 ≤ χ y ∧ χ y ≤ 1) ∧ (∀ y ∈ Set.Icc (2 * r) (1 - 2 * r), χ y = 1) ∧ tsupport χ ⊆ Set.Ioo (r / 2) (1 - r / 2) ∧ (∀ (x : X), ∀ t ∈ Set.Icc 0 1, eqdQuantileRaw pa q (x, t) ∈ Set.Icc (4 * r) (1 - 4 * r)) ∧ ∀ (x : X), have e := fun z => χ z.2 * (Definitions.AlphaInvariantDelta (fun v => pa ((x, z.1), v) / eqdMarginal pa (x, z.1)) (eqdQuantileRaw pa q (x, z.1))).2 z.2; have dLeft := fun t => (Definitions.AlphaInvariantDelta (fun v => pa ((x, t), v) / eqdMarginal pa (x, t)) (eqdQuantileRaw pa q (x, t))).1 (2 * r); have A := fun t => dLeft t - ∫ (y : ℝ) in 0..2 * r, e (t, y); have B := fun t => (-∫ (y : ℝ) in 0..1, e (t, y)) - A t; (∀ (y : ℝ), ContDiffOn ℝ 1 (fun t => e (t, y)) (Set.Icc 0 1)) ∧ (∀ t ∈ Set.Icc 0 1, ContDiff ℝ 2 fun y => e (t, y)) ∧ (∀ t ∈ Set.Icc 0 1, Continuous fun y => derivWithin (fun v => e (v, y)) (Set.Icc 0 1) t) ∧ (∀ t ∈ Set.Icc 0 1, ∀ (y : ℝ), |derivWithin (fun v => e (v, y)) (Set.Icc 0 1) t| ≤ Ce) ∧ ContDiffOn ℝ 1 dLeft (Set.Icc 0 1) ∧ (∀ t ∈ Set.Icc 0 1, |derivWithin dLeft (Set.Icc 0 1) t| ≤ CD) ∧ ContDiffOn ℝ 1 A (Set.Icc 0 1) ∧ ContDiffOn ℝ 1 B (Set.Icc 0 1) ∧ ∀ t ∈ Set.Icc 0 1, |derivWithin A (Set.Icc 0 1) t| ≤ CD + Ce ∧ |derivWithin B (Set.Icc 0 1) t| ≤ Ce + (CD + Ce)`. -/
lemma anchor_cutoff_moments_regular {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∃ r CD Ce : ℝ, ∃ χ : ℝ → ℝ,
      0 < r ∧ r ≤ 1/16 ∧ 0 ≤ CD ∧ 0 ≤ Ce ∧ ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧
      (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
      (∀ y ∈ Set.Icc (2*r) (1-2*r), χ y = 1) ∧ tsupport χ ⊆ Set.Ioo (r/2) (1-r/2) ∧
      (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → eqdQuantileRaw pa q (x,t) ∈ Set.Icc (4*r) (1-4*r)) ∧
      ∀ x,
        let e := fun z : ℝ × ℝ => χ z.2*(Definitions.AlphaInvariantDelta
          (fun v => pa ((x,z.1),v)/eqdMarginal pa (x,z.1)) (eqdQuantileRaw pa q (x,z.1))).2 z.2
        let dLeft := fun t => (Definitions.AlphaInvariantDelta
          (fun v => pa ((x,t),v)/eqdMarginal pa (x,t)) (eqdQuantileRaw pa q (x,t))).1 (2*r)
        let A := fun t => dLeft t-∫ y in (0 : ℝ)..2*r, e (t,y)
        let B := fun t => -(∫ y in (0 : ℝ)..1, e (t,y))-A t
        (∀ y, ContDiffOn ℝ 1 (fun t => e (t,y)) (Set.Icc (0 : ℝ) 1)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 2 (fun y => e (t,y))) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous
          (fun y => derivWithin (fun v => e (v,y)) (Set.Icc 0 1) t)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y, |derivWithin (fun v => e (v,y)) (Set.Icc 0 1) t| ≤ Ce) ∧
        ContDiffOn ℝ 1 dLeft (Set.Icc (0 : ℝ) 1) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, |derivWithin dLeft (Set.Icc 0 1) t| ≤ CD) ∧
        ContDiffOn ℝ 1 A (Set.Icc (0 : ℝ) 1) ∧ ContDiffOn ℝ 1 B (Set.Icc (0 : ℝ) 1) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, |derivWithin A (Set.Icc 0 1) t| ≤ CD+Ce ∧
          |derivWithin B (Set.Icc 0 1) t| ≤ Ce+(CD+Ce)) := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨r,CD,Ce,hr,hsmall,hCD,hCe,hBand,hReg⟩ := EqdExponentialComponents.anchor_exp_treatment_regular
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  obtain ⟨χ,hχ,hχcomp,hχrange,hχone,hχsupp⟩ := EqdInvariantExtensionComponents.fixed_cutoff r hr hsmall
  obtain ⟨hs,_hcpa,hmpa,hB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  refine ⟨r,CD,Ce,χ,hr,hsmall,hCD,hCe,hχ,hχcomp,hχrange,hχone,hχsupp,hBand,?_⟩
  intro x
  let γ := fun t => eqdQuantileRaw pa q (x,t)
  let d := fun z : ℝ × ℝ => (Definitions.AlphaInvariantDelta
    (fun v => pa ((x,z.1),v)/eqdMarginal pa (x,z.1)) (γ z.1)).2 z.2
  let e := fun z : ℝ × ℝ => χ z.2*d z
  let dLeft := fun t => (Definitions.AlphaInvariantDelta
    (fun v => pa ((x,t),v)/eqdMarginal pa (x,t)) (γ t)).1 (2*r)
  let a := r/2
  let b := 1-r/2
  have ha : 0 < a := by dsimp only [a]; positivity
  have hb1 : b < 1 := by dsimp only [b]; linarith
  have hab : a < b := by dsimp only [a,b]; linarith
  have hΓ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : γ t ∈ Set.Ioo a b := by
    have hh := hBand x t ht
    dsimp only [a,b]
    constructor <;> linarith [hh.1,hh.2]
  have hΓ01 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : γ t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨ha.trans (hΓ t ht).1,(hΓ t ht).2.trans hb1⟩
  have hdT (y : ℝ) (hy : y ∈ Set.Icc a b) : ContDiffOn ℝ 1 (fun t => d (t,y)) (Set.Icc (0 : ℝ) 1) :=
    (hReg x y hy).2.1
  have heT : ∀ y, ContDiffOn ℝ 1 (fun t => e (t,y)) (Set.Icc (0 : ℝ) 1) :=
    cutoff_treatment_C1 χ d a b hχsupp hdT
  have hdC2 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ContDiffOn ℝ 2 (fun y => d (t,y)) (Set.Icc a b) := by
    let f := fun v => pa ((x,t),v)/eqdMarginal pa (x,t)
    have hN := EqdInvariantMeasurableComponents.normalized_anchor_sections
      μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed x t ht
    have hL : ContDiffOn ℝ 2 (Definitions.AlphaInvariantLambda f (γ t)) (Set.Icc a b) :=
      UnivariateAverageComponents.removable_ratio_C2 f (γ t) a b (l/u) hN.2.1
        (div_pos hb.1 hb.2.1) hN.2.2 ha (hΓ t ht).1 (hΓ t ht).2 hb1
    exact (EqdInvariantExtensionComponents.exp_primitive_C2 _ (γ t) a b hab
      (Set.Ioo_subset_Icc_self (hΓ t ht)) hL).2
  have heC2 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ContDiff ℝ 2 (fun y => e (t,y)) :=
    EqdInvariantExtensionComponents.cutoff_C2 χ _ a b hχ (hdC2 t ht) hχsupp
  have hmPos (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < eqdMarginal pa (x,t) := by
    have hm := EqdInvariantBoundsComponents.section_marginal_bounds _ l u
      ((hs x).2.1 t ht).continuousOn (hB x t · ht ·)
    exact hb.1.trans_le hm.1
  let F := fun z : ℝ × ℝ => Definitions.AlphaInvariantLambda (fun v => pa ((x,z.1),v)) (γ z.1) z.2
  let Ft := fun z : ℝ × ℝ => derivWithin (fun v => F (v,z.2)) (Set.Icc 0 1) z.1
  have hγC := EqdTreatmentComponents.anchor_quantile_C1 μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed x
  have hJoint := EqdExponentialComponents.mixed_lambda_joint_regular pa hmpa x γ hγC hΓ01 a b l ha hb1 hb.1
    (fun t ht y hy => (hB x t y ht hy).1)
  have hD (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Set.Icc a b) :
      HasDerivWithinAt (fun t => F (t,y)) (Ft (t,y)) (Set.Icc 0 1) t :=
    ((EqdTreatmentComponents.mixed_lambda_treatment_C1 pa hmpa x γ hγC hΓ01 y l
      ⟨ha.trans_le hy.1,hy.2.trans_lt hb1⟩ hb.1 (fun t ht v hv => (hB x t v ht hv).1)).differentiableOn
      (by norm_num) t ht).hasDerivWithinAt
  have hExp := EqdExponentialComponents.exponential_joint_regular F Ft a b hab hJoint.1 hJoint.2 hD γ hγC hΓ
  have hdtY (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ContinuousOn
      (fun y => derivWithin (fun v => d (v,y)) (Set.Icc 0 1) t) (Set.Icc a b) := by
    have hRaw := hExp.2.2.2.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨ht,hy⟩)
    apply hRaw.congr
    intro y _hy
    have hEq (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) : d (v,y) =
        F (v,y)*Real.exp (∫ u in γ v..y, F (v,u)) := by
      dsimp only [d]
      rw [EqdLambdaBoundsComponents.delta_div_const _ _ _ (hmPos v hv).ne']
      rfl
    exact derivWithin_congr hEq (hEq t ht)
  have heYT (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      Continuous (fun y => derivWithin (fun v => e (v,y)) (Set.Icc 0 1) t) := by
    have hEq : (fun y => derivWithin (fun v => e (v,y)) (Set.Icc 0 1) t) =
        (fun y => χ y*derivWithin (fun v => d (v,y)) (Set.Icc 0 1) t) := by
      funext y
      exact cutoff_treatment_derivative χ d a b hχsupp hdT t y ht
    rw [hEq]
    exact cutoff_continuous χ _ a b hχ.continuous (hdtY t ht) hχsupp
  have heTB (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) :
      |derivWithin (fun v => e (v,y)) (Set.Icc 0 1) t| ≤ Ce := by
    rw [cutoff_treatment_derivative χ d a b hχsupp hdT t y ht]
    exact cutoff_product_bound_on χ _ a b Ce hCe hχrange hχsupp
      (fun y hy => ((hReg x y hy).2.2 t ht).2) y
  have h2r : 2*r ∈ Set.Icc a b := by dsimp only [a,b]; constructor <;> linarith
  have hDl : ContDiffOn ℝ 1 dLeft (Set.Icc (0 : ℝ) 1) := (hReg x (2*r) h2r).1
  have hDlB (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : |derivWithin dLeft (Set.Icc 0 1) t| ≤ CD :=
    ((hReg x (2*r) h2r).2.2 t ht).1
  have hCoef := moment_coefficients_regular e dLeft (2*r) Ce CD (by constructor <;> linarith) hCe hCD
    heT (fun t ht => (heC2 t ht).continuous) heYT heTB hDl hDlB
  exact ⟨heT,heC2,heYT,heTB,hDl,hDlB,hCoef⟩
/-- Assume [the order of continuous differentiability specified by `ContDiff ℝ 2 f`](hyp:hf), and [compact support of `f`](hyp:hs). Then [A compactly supported C2 function and its first two derivatives have finite nonnegative uniform bounds](goal).

The conclusion in notation is `∃ C0 C1 C2, 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧ ∀ (y : ℝ), |f y| ≤ C0 ∧ |deriv f y| ≤ C1 ∧ |deriv (deriv f) y| ≤ C2`. -/
lemma compact_C2_jet_bounds (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f) :
    ∃ C0 C1 C2 : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧ ∀ y,
      |f y| ≤ C0 ∧ |deriv f y| ≤ C1 ∧ |deriv (deriv f) y| ≤ C2 := by
  have hf1 : ContDiff ℝ 1 (deriv f) := hf.deriv'
  obtain ⟨C0,h0⟩ := hs.exists_bound_of_continuous hf.continuous
  obtain ⟨C1,h1⟩ := hs.deriv.exists_bound_of_continuous hf1.continuous
  obtain ⟨C2,h2⟩ := hs.deriv.deriv.exists_bound_of_continuous (hf1.continuous_deriv (by norm_num))
  refine ⟨|C0|,|C1|,|C2|,abs_nonneg _,abs_nonneg _,abs_nonneg _,?_⟩
  intro y
  exact ⟨by simpa only [Real.norm_eq_abs] using (h0 y).trans (le_abs_self C0),
    by simpa only [Real.norm_eq_abs] using (h1 y).trans (le_abs_self C1),
    by simpa only [Real.norm_eq_abs] using (h2 y).trans (le_abs_self C2)⟩
/-- Assume [`χ` is C`2` over `ℝ`](hyp:hχ); [`d` is C`2` on `(Set.Icc a b)` over `ℝ`](hyp:hd); [`tsupport χ` is contained in `Set.Ioo a b`](hyp:hs); [`C0` is nonnegative and `C1` is nonnegative and `C2` is nonnegative](hyp:hC); [`M0` is nonnegative and `M1` is nonnegative and `M2` is nonnegative](hyp:hM); [for every `y`, `|χ y|` is at most `C0` and `|deriv χ y|` is at most `C1` and `|deriv (deriv χ) y|` is at most `C2`](hyp:hχB); [for every `y ∈ Set.Icc a b`, `|d y|` is at most `M0` and `|deriv d y|` is at most `M1` and `|deriv (deriv d) y|` is at most `M2`](hyp:hdB). Then [The cutoff product and its first two derivatives obey the product-rule bounds in the corresponding cutoff and direction derivative budgets](goal). -/
lemma cutoff_outcome_jet_bounds (χ d : ℝ → ℝ) (a b C0 C1 C2 M0 M1 M2 : ℝ)
    (hχ : ContDiff ℝ 2 χ) (hd : ContDiffOn ℝ 2 d (Set.Icc a b)) (hs : tsupport χ ⊆ Set.Ioo a b)
    (hC : 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C2) (hM : 0 ≤ M0 ∧ 0 ≤ M1 ∧ 0 ≤ M2)
    (hχB : ∀ y, |χ y| ≤ C0 ∧ |deriv χ y| ≤ C1 ∧ |deriv (deriv χ) y| ≤ C2)
    (hdB : ∀ y ∈ Set.Icc a b, |d y| ≤ M0 ∧ |deriv d y| ≤ M1 ∧ |deriv (deriv d) y| ≤ M2) :
    ∀ y, |χ y*d y| ≤ C0*M0 ∧
      |deriv (fun v => χ v*d v) y| ≤ C1*M0+C0*M1 ∧
      |deriv (deriv (fun v => χ v*d v)) y| ≤ C2*M0+2*C1*M1+C0*M2 := by
  have hC0 := hC.1
  have hC1 := hC.2.1
  have hC2 := hC.2.2
  have hM0 := hM.1
  have hM1 := hM.2.1
  have hM2 := hM.2.2
  let e := fun v => χ v*d v
  have hχd (y : ℝ) := (hχ.differentiable (by norm_num) y).hasDerivAt
  have hχdd (y : ℝ) := (hχ.differentiable_deriv_two y).hasDerivAt
  have hdd (y : ℝ) (hy : y ∈ Set.Ioo a b) :=
    (((hd.differentiableOn (by norm_num)) y (Set.Ioo_subset_Icc_self hy)).differentiableAt
      (Icc_mem_nhds hy.1 hy.2)).hasDerivAt
  have hdprime : ContDiffOn ℝ 1 (deriv d) (Set.Ioo a b) :=
    (hd.mono Set.Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hddd (y : ℝ) (hy : y ∈ Set.Ioo a b) :=
    (((hdprime.differentiableOn (by norm_num)) y hy).differentiableAt (Ioo_mem_nhds hy.1 hy.2)).hasDerivAt
  have hFirst (y : ℝ) (hy : y ∈ Set.Ioo a b) :
      deriv e y = deriv χ y*d y+χ y*deriv d y := ((hχd y).mul (hdd y hy)).deriv
  intro y
  by_cases hy : y ∈ Set.Ioo a b
  · have hEq : deriv e =ᶠ[𝓝 y] (fun v => deriv χ v*d v+χ v*deriv d v) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with v hv
      exact hFirst v hv
    have hSecond : deriv (deriv e) y = deriv (deriv χ) y*d y+2*deriv χ y*deriv d y+χ y*deriv (deriv d) y := by
      have hD := ((hχdd y).mul (hdd y hy)).add ((hχd y).mul (hddd y hy))
      have hVal : deriv (fun v => deriv χ v*d v+χ v*deriv d v) y =
          deriv (deriv χ) y*d y+deriv χ y*deriv d y+(deriv χ y*deriv d y+χ y*deriv (deriv d) y) := hD.deriv
      rw [hEq.deriv_eq,hVal]
      ring
    have hc := hχB y
    have hv := hdB y (Set.Ioo_subset_Icc_self hy)
    change |e y| ≤ _ ∧ |deriv e y| ≤ _ ∧ |deriv (deriv e) y| ≤ _
    rw [hFirst y hy,hSecond]
    refine ⟨?_,?_,?_⟩
    · rw [show e y = χ y*d y from rfl,abs_mul]
      exact mul_le_mul hc.1 hv.1 (abs_nonneg _) hC.1
    · exact (abs_add_le _ _).trans (add_le_add
        (by rw [abs_mul]; exact mul_le_mul hc.2.1 hv.1 (abs_nonneg _) hC.2.1)
        (by rw [abs_mul]; exact mul_le_mul hc.1 hv.2.1 (abs_nonneg _) hC.1))
    · exact (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add
          (by rw [abs_mul]; exact mul_le_mul hc.2.2 hv.1 (abs_nonneg _) hC.2.2)
          (by rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)];
              exact mul_le_mul (mul_le_mul_of_nonneg_left hc.2.1 (by norm_num)) hv.2.1 (abs_nonneg _) (by positivity))))
        (by rw [abs_mul]; exact mul_le_mul hc.1 hv.2.2 (abs_nonneg _) hC.1))
  · have hχout : y ∉ tsupport χ := fun h => hy (hs h)
    have hEq : e =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hχout] with v hv
      change χ v = 0 at hv
      change χ v*d v = 0
      rw [hv,zero_mul]
    have h0 : e y = 0 := hEq.self_of_nhds
    have h1 : deriv e y = 0 := by simpa using hEq.deriv_eq
    have h2 : deriv (deriv e) y = 0 := by simpa using hEq.deriv.deriv_eq
    change |e y| ≤ _ ∧ |deriv e y| ≤ _ ∧ |deriv (deriv e) y| ≤ _
    rw [h0,h1,h2,abs_zero]
    exact ⟨by positivity,by positivity,by positivity⟩
/-- Assume [`p` is C`3` on `(Set.Icc (0 : ℝ) 1)` over `ℝ`](hyp:hp); [`lp` is positive](hyp:hlp); [for every `y ∈ Set.Icc (0 : ℝ) 1`, `lp` is at most `p y`](hyp:hLower); [`a` is positive](hyp:ha); [`a` is strictly less than `center`](hyp:hac); [`center` is strictly less than `b`](hyp:hcb); [`b` is strictly less than `1`](hyp:hb). Then [The second component of the invariant delta is C2 on the specified closed outcome interval](goal). -/
lemma delta_C2_on (p : ℝ → ℝ) (center a b lp : ℝ)
    (hp : ContDiffOn ℝ 3 p (Set.Icc (0 : ℝ) 1)) (hlp : 0 < lp)
    (hLower : ∀ y ∈ Set.Icc (0 : ℝ) 1, lp ≤ p y)
    (ha : 0 < a) (hac : a < center) (hcb : center < b) (hb : b < 1) :
    ContDiffOn ℝ 2 (Definitions.AlphaInvariantDelta p center).2 (Set.Icc a b) := by
  have hL := UnivariateAverageComponents.removable_ratio_C2 p center a b lp hp hlp hLower ha hac hcb hb
  exact (EqdInvariantExtensionComponents.exp_primitive_C2 _ center a b (hac.trans hcb) ⟨hac.le,hcb.le⟩ hL).2
/-- Assume [`q` is positive and `q` is strictly less than `1`](hyp:hq); [`p` represents the density of `P` relative to `((μX.prod intervalReference).prod intervalReference)`](hyp:hp); [`p` has two genuine treatment derivatives and one genuine outcome derivative within the closed unit intervals](hyp:hc); [the positive constants `l u` bound `p` almost everywhere under the product reference based on `μX`](hyp:hb); [the positive budgets `CX CY₁ CY₂` bound the treatment, first outcome, and second outcome derivatives of `p` almost everywhere under the reference based on `μX`](hyp:hd); [`p` has the specified mixed treatment orders zero to one and outcome orders zero to three, with continuous uniformly bounded mixed sections and the required genuine within derivatives](hyp:hmixed); [`r` is positive](hyp:hr); [`χ` is C`2` over `ℝ`](hyp:hχ); [`χ` has compact support](hyp:hχcomp); [`tsupport χ` is contained in `Set.Ioo (r/2) (1-r/2)`](hyp:hχsupp); [for every `x t`, `t` belongs to `Set.Icc (0 : ℝ) 1` implies `eqdQuantileRaw (eqdAnchorDensity μX P l u CX CY₁ CY₂) q (x,t)` belongs to `Set.Icc (4*r) (1-4*r)`](hyp:hBand). Then [The cutoff anchor direction and its first two outcome derivatives admit finite nonnegative bounds uniform over covariates, physical treatments, and all real outcomes](goal). -/
lemma anchor_cutoff_outcome_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p)
    (r : ℝ) (hr : 0 < r) (χ : ℝ → ℝ) (hχ : ContDiff ℝ 2 χ) (hχcomp : HasCompactSupport χ)
    (hχsupp : tsupport χ ⊆ Set.Ioo (r/2) (1-r/2))
    (hBand : ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
      eqdQuantileRaw (eqdAnchorDensity μX P l u CX CY₁ CY₂) q (x,t) ∈ Set.Icc (4*r) (1-4*r)) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∃ E0 E1 E2 : ℝ, 0 ≤ E0 ∧ 0 ≤ E1 ∧ 0 ≤ E2 ∧
      ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ y,
        let e := fun v => χ v*(Definitions.AlphaInvariantDelta
          (fun w => pa ((x,t),w)/eqdMarginal pa (x,t)) (eqdQuantileRaw pa q (x,t))).2 v
        |e y| ≤ E0 ∧ |deriv e y| ≤ E1 ∧ |deriv (deriv e) y| ≤ E2 := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨C0,C1,C2,hC0,hC1,hC2,hχB⟩ := compact_C2_jet_bounds χ hχ hχcomp
  obtain ⟨M1,M2,hM1,hM2,hY⟩ := EqdExponentialComponents.anchor_delta_outcome_uniform_bounds
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  have hZero := EqdInvariantBoundsComponents.normalized_anchor_formula_bounds
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  let K := (CY₁/l)/(l/u)
  let M0 := K*Real.exp K
  have hK : 0 ≤ K := hZero.1
  have hM0 : 0 ≤ M0 := mul_nonneg hK (Real.exp_pos K).le
  refine ⟨C0*M0,C1*M0+C0*M1,C2*M0+2*C1*M1+C0*M2,by positivity,by positivity,by positivity,?_⟩
  intro x t ht y
  let f := fun v => pa ((x,t),v)/eqdMarginal pa (x,t)
  let center := eqdQuantileRaw pa q (x,t)
  let d := (Definitions.AlphaInvariantDelta f center).2
  let a := r/2
  let b := 1-r/2
  have ha : 0 < a := by dsimp only [a]; positivity
  have hb1 : b < 1 := by dsimp only [b]; linarith
  have hΓ : center ∈ Set.Ioo a b := by
    have hh := hBand x t ht
    dsimp only [a,b]
    constructor <;> linarith [hh.1,hh.2]
  have hN := EqdInvariantMeasurableComponents.normalized_anchor_sections
    μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed x t ht
  have hdC2 : ContDiffOn ℝ 2 d (Set.Icc a b) := delta_C2_on f center a b (l/u) hN.2.1
    (div_pos hb.1 hb.2.1) hN.2.2 ha hΓ.1 hΓ.2 hb1
  have hdB (v : ℝ) (hv : v ∈ Set.Icc a b) : |d v| ≤ M0 ∧ |deriv d v| ≤ M1 ∧ |deriv (deriv d) v| ≤ M2 := by
    have hv01 : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.trans_le hv.1,hv.2.trans_lt hb1⟩
    have hval := (hZero.2 x t ht v (Set.Ioo_subset_Icc_self hv01)).2.2
    exact ⟨hval,hY x t ht v hv01⟩
  exact cutoff_outcome_jet_bounds χ d a b C0 C1 C2 M0 M1 M2 hχ hdC2 hχsupp
    ⟨hC0,hC1,hC2⟩ ⟨hM0,hM1,hM2⟩ hχB hdB y
/-- Assume [continuous differentiability to the indicated order (`ContDiff ℝ 2 e`)](hyp:he); [continuous differentiability to the indicated order (`ContDiff ℝ 2 ηL`)](hyp:hL); [continuous differentiability to the indicated order (`ContDiff ℝ 2 ηR`)](hyp:hR); [the numerical bounds `|a| ≤ A ∧ |b| ≤ B`](hyp:hab); [the quantified bounds `∀ (y : ℝ), |e y| ≤ E0 ∧ |deriv e y| ≤ E1 ∧ |deriv (deriv e) y| ≤ E2`](hyp:heB); [the quantified bounds `∀ (y : ℝ), |ηL y| ≤ L0 ∧ |deriv ηL y| ≤ L1 ∧ |deriv (deriv ηL) y| ≤ L2`](hyp:hLB); [the quantified bounds `∀ (y : ℝ), |ηR y| ≤ R0 ∧ |deriv ηR y| ≤ R1 ∧ |deriv (deriv ηR) y| ≤ R2`](hyp:hRB). Then [The corrected linear combination is C2 and its value, first derivative, and second derivative obey the respective sum-of-envelope bounds](goal).

In notation: `(ContDiff ℝ 2 fun y => e y + a * ηL y + b * ηR y) ∧ ∀ (y : ℝ), |e y + a * ηL y + b * ηR y| ≤ E0 + A * L0 + B * R0 ∧ |deriv (fun y => e y + a * ηL y + b * ηR y) y| ≤ E1 + A * L1 + B * R1 ∧ |deriv (deriv fun y => e y + a * ηL y + b * ηR y) y| ≤ E2 + A * L2 + B * R2`. -/
lemma linear_C2_jet_bounds (e ηL ηR : ℝ → ℝ) (a b A B E0 E1 E2 L0 L1 L2 R0 R1 R2 : ℝ)
    (he : ContDiff ℝ 2 e) (hL : ContDiff ℝ 2 ηL) (hR : ContDiff ℝ 2 ηR)
    (hab : |a| ≤ A ∧ |b| ≤ B)
    (heB : ∀ y, |e y| ≤ E0 ∧ |deriv e y| ≤ E1 ∧ |deriv (deriv e) y| ≤ E2)
    (hLB : ∀ y, |ηL y| ≤ L0 ∧ |deriv ηL y| ≤ L1 ∧ |deriv (deriv ηL) y| ≤ L2)
    (hRB : ∀ y, |ηR y| ≤ R0 ∧ |deriv ηR y| ≤ R1 ∧ |deriv (deriv ηR) y| ≤ R2) :
    ContDiff ℝ 2 (fun y => e y+a*ηL y+b*ηR y) ∧ ∀ y,
      |e y+a*ηL y+b*ηR y| ≤ E0+A*L0+B*R0 ∧
      |deriv (fun y => e y+a*ηL y+b*ηR y) y| ≤ E1+A*L1+B*R1 ∧
      |deriv (deriv (fun y => e y+a*ηL y+b*ηR y)) y| ≤ E2+A*L2+B*R2 := by
  let f := fun y => e y+a*ηL y+b*ηR y
  have hf : ContDiff ℝ 2 f := (he.add (contDiff_const.mul hL)).add (contDiff_const.mul hR)
  have hA : 0 ≤ A := (abs_nonneg a).trans hab.1
  have hB : 0 ≤ B := (abs_nonneg b).trans hab.2
  have hTriple (u v w U V W : ℝ) (hu : |u| ≤ U) (hv : |v| ≤ V) (hw : |w| ≤ W) :
      |u+a*v+b*w| ≤ U+A*V+B*W := by
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hu
      (by rw [abs_mul]; exact mul_le_mul hab.1 hv (abs_nonneg _) hA)))
      (by rw [abs_mul]; exact mul_le_mul hab.2 hw (abs_nonneg _) hB))
  have hD1 (y : ℝ) : deriv f y = deriv e y+a*deriv ηL y+b*deriv ηR y :=
    ((((he.differentiable (by norm_num) y).hasDerivAt).add
      (((hL.differentiable (by norm_num) y).hasDerivAt).const_mul a)).add
      (((hR.differentiable (by norm_num) y).hasDerivAt).const_mul b)).deriv
  have hDfun : deriv f = (fun y => deriv e y+a*deriv ηL y+b*deriv ηR y) := funext hD1
  have hD2 (y : ℝ) : deriv (deriv f) y = deriv (deriv e) y+a*deriv (deriv ηL) y+b*deriv (deriv ηR) y := by
    rw [hDfun]
    exact ((((he.differentiable_deriv_two y).hasDerivAt).add
      (((hL.differentiable_deriv_two y).hasDerivAt).const_mul a)).add
      (((hR.differentiable_deriv_two y).hasDerivAt).const_mul b)).deriv
  refine ⟨hf,?_⟩
  intro y
  change |f y| ≤ _ ∧ |deriv f y| ≤ _ ∧ |deriv (deriv f) y| ≤ _
  rw [hD1 y,hD2 y]
  exact ⟨hTriple _ _ _ _ _ _ (heB y).1 (hLB y).1 (hRB y).1,
    hTriple _ _ _ _ _ _ (heB y).2.1 (hLB y).2.1 (hRB y).2.1,
    hTriple _ _ _ _ _ _ (heB y).2.2 (hLB y).2.2 (hRB y).2.2⟩
set_option maxHeartbeats 1000000 in
/-- Assume [positivity `0 < q ∧ q < 1`](hyp:hq), and [the density representation `RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p`](hyp:hp), and [twice within-differentiable treatment sections and once within-differentiable outcome sections at all physical points (`Assumptions.EqdDensityDifferentiability p`)](hyp:hc), and [positive lower and upper density bounds holding almost everywhere under the triple reference (`Assumptions.EqdDensityBounds μX p l u`)](hyp:hb), and [positive treatment and first two outcome derivative budgets bounding their actual within-derivatives almost everywhere (`Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂`)](hyp:hd), and [existence of outcome derivatives through order three and treatment derivatives of those sections, with joint physical-section continuity and uniform bounds for treatment order below two and outcome order below four (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hmixed). Then [There is one r strictly positive and at most 1/16, four finite nonnegative bounds, and one jointly measurable extension family: all anchor quantiles lie in [4r,1−4r]; the family is C1 in treatment and globally C2 in outcome with uniform value and treatment/first-outcome/second-outcome derivative bounds; each section satisfies the normalized alpha-invariant extension property on [2r,1−2r] and has prefix integral one at the actual anchor quantile](goal).

The conclusion in notation is `have pa := eqdAnchorDensity μX P l u CX CY₁ CY₂; ∃ r C0 CT CY CYY, 0 < r ∧ r ≤ 1 / 16 ∧ 0 ≤ C0 ∧ 0 ≤ CT ∧ 0 ≤ CY ∧ 0 ≤ CYY ∧ (∀ (x : X), ∀ t ∈ Set.Icc 0 1, eqdQuantileRaw pa q (x, t) ∈ Set.Icc (4 * r) (1 - 4 * r)) ∧ ∃ bar, Measurable bar ∧ (∀ (x : X) (y : ℝ), ContDiffOn ℝ 1 (fun t => bar ((x, t), y)) (Set.Icc 0 1)) ∧ (∀ (x : X), ∀ t ∈ Set.Icc 0 1, ContDiff ℝ 2 fun y => bar ((x, t), y)) ∧ (∀ (x : X), ∀ t ∈ Set.Icc 0 1, ∀ (y : ℝ), |bar ((x, t), y)| ≤ C0 ∧ |derivWithin (fun v => bar ((x, v), y)) (Set.Icc 0 1) t| ≤ CT ∧ |deriv (fun v => bar ((x, t), v)) y| ≤ CY ∧ |deriv (deriv fun v => bar ((x, t), v)) y| ≤ CYY) ∧ ∀ (x : X), ∀ t ∈ Set.Icc 0 1, Assumptions.AlphaInvariantExtension (fun y => pa ((x, t), y) / eqdMarginal pa (x, t)) (fun y => bar ((x, t), y)) (eqdQuantileRaw pa q (x, t)) (2 * r) (1 - 2 * r) ∧ ∫ (y : ℝ) in 0..eqdQuantileRaw pa q (x, t), bar ((x, t), y) = 1`. -/
lemma anchor_bounded_regular_extension {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∃ r C0 CT CY CYY : ℝ, 0 < r ∧ r ≤ 1/16 ∧
      0 ≤ C0 ∧ 0 ≤ CT ∧ 0 ≤ CY ∧ 0 ≤ CYY ∧
      (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → eqdQuantileRaw pa q (x,t) ∈ Set.Icc (4*r) (1-4*r)) ∧
      ∃ bar : (X × ℝ) × ℝ → ℝ, Measurable bar ∧
        (∀ x y, ContDiffOn ℝ 1 (fun t => bar ((x,t),y)) (Set.Icc (0 : ℝ) 1)) ∧
        (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → ContDiff ℝ 2 (fun y => bar ((x,t),y))) ∧
        (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ y,
          |bar ((x,t),y)| ≤ C0 ∧
          |derivWithin (fun v => bar ((x,v),y)) (Set.Icc 0 1) t| ≤ CT ∧
          |deriv (fun v => bar ((x,t),v)) y| ≤ CY ∧
          |deriv (deriv (fun v => bar ((x,t),v))) y| ≤ CYY) ∧
        (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
          Assumptions.AlphaInvariantExtension (fun y => pa ((x,t),y)/eqdMarginal pa (x,t))
            (fun y => bar ((x,t),y)) (eqdQuantileRaw pa q (x,t)) (2*r) (1-2*r) ∧
          (∫ y in (0 : ℝ)..eqdQuantileRaw pa q (x,t), bar ((x,t),y)) = 1) := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨r,CD,Ce,χ,hr,hsmall,hCD,hCe,hχ,hχcomp,hχrange,hχone,hχsupp,hBand,hReg⟩ :=
    anchor_cutoff_moments_regular μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  obtain ⟨ηL,ηR,hL,hR,hLcomp,hRcomp,_hsL,_hsR,hL1,hR1,hLl,hRl,hzero⟩ :=
    EqdInvariantExtensionComponents.fixed_bumps r hr hsmall
  obtain ⟨L0,L1,L2,hL0,hL1n,hL2,hLB⟩ := compact_C2_jet_bounds ηL hL hLcomp
  obtain ⟨R0,R1,R2,hR0,hR1n,hR2,hRB⟩ := compact_C2_jet_bounds ηR hR hRcomp
  obtain ⟨E0,E1,E2,hE0,hE1,hE2,heB⟩ := anchor_cutoff_outcome_bounds
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed r hr χ hχ hχcomp hχsupp hBand
  let K := (CY₁/l)/(l/u)
  let A0 := Real.exp K+E0
  let B0 := E0+A0
  have hA0 : 0 ≤ A0 := add_nonneg (Real.exp_pos K).le hE0
  have hB0 : 0 ≤ B0 := add_nonneg hE0 hA0
  let C0 := E0+A0*L0+B0*R0
  let CT := Ce+(CD+Ce)*L0+(Ce+(CD+Ce))*R0
  let CY := E1+A0*L1+B0*R1
  let CYY := E2+A0*L2+B0*R2
  let e := fun (x : X) (z : ℝ × ℝ) => χ z.2*(Definitions.AlphaInvariantDelta
    (fun v => pa ((x,z.1),v)/eqdMarginal pa (x,z.1)) (eqdQuantileRaw pa q (x,z.1))).2 z.2
  let dl := fun (x : X) t => (Definitions.AlphaInvariantDelta
    (fun v => pa ((x,t),v)/eqdMarginal pa (x,t)) (eqdQuantileRaw pa q (x,t))).1 (2*r)
  let raw := fun (x : X) t y => EqdInvariantExtensionComponents.momentCorrection
    (fun v => e x (t,v)) (dl x t) (2*r) ηL ηR y
  have hRawT (x : X) (y : ℝ) : ContDiffOn ℝ 1 (fun t => raw x t y) (Set.Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |derivWithin (fun v => raw x v y) (Set.Icc 0 1) t| ≤ CT := by
    rcases hReg x with ⟨heT,heC2,heYT,heTB,hdlT,hdlB,_hA,_hB,_hAB⟩
    exact momentCorrection_treatment_regular (e x) (dl x) ηL ηR (2*r) Ce CD L0 R0
      (by constructor <;> linarith) hCe hCD heT (fun t ht => (heC2 t ht).continuous) heYT heTB hdlT hdlB
      (fun y => (hLB y).1) (fun y => (hRB y).1) y
  have hZero := EqdInvariantBoundsComponents.normalized_anchor_formula_bounds
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  have hCoeff (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      |dl x t-∫ y in (0 : ℝ)..2*r, e x (t,y)| ≤ A0 ∧
      |-(∫ y in (0 : ℝ)..1, e x (t,y))-(dl x t-∫ y in (0 : ℝ)..2*r, e x (t,y))| ≤ B0 := by
    have hI2 := EqdInvariantBoundsComponents.signed_integral_abs_bound (fun y => e x (t,y)) 0 (2*r) E0
      (by norm_num) (by constructor <;> linarith) hE0 (fun y _hy => (heB x t ht y).1)
    have hI1 := EqdInvariantBoundsComponents.signed_integral_abs_bound (fun y => e x (t,y)) 0 1 E0
      (by norm_num) (by norm_num) hE0 (fun y _hy => (heB x t ht y).1)
    have hDl : |dl x t| ≤ Real.exp K := (hZero.2 x t ht (2*r) (by constructor <;> linarith)).2.1
    have hA : |dl x t-∫ y in (0 : ℝ)..2*r, e x (t,y)| ≤ A0 :=
      (abs_sub _ _).trans (add_le_add hDl hI2)
    exact ⟨hA,(abs_sub _ _).trans (add_le_add (by simpa only [abs_neg] using hI1) hA)⟩
  have hRawY (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ContDiff ℝ 2 (raw x t) ∧ ∀ y, |raw x t y| ≤ C0 ∧ |deriv (raw x t) y| ≤ CY ∧
        |deriv (deriv (raw x t)) y| ≤ CYY := by
    have heC2 := (hReg x).2.1 t ht
    exact linear_C2_jet_bounds (fun y => e x (t,y)) ηL ηR
      (dl x t-∫ y in (0 : ℝ)..2*r, e x (t,y))
      (-(∫ y in (0 : ℝ)..1, e x (t,y))-(dl x t-∫ y in (0 : ℝ)..2*r, e x (t,y))) A0 B0 E0 E1 E2 L0 L1 L2 R0 R1 R2
      heC2 hL hR (hCoeff x t ht) (heB x t ht) hLB hRB
  let eF : (X × Set.Icc (0 : ℝ) 1) × ℝ → ℝ := fun z => e z.1.1 (z.1.2,z.2)
  let dlF : X × Set.Icc (0 : ℝ) 1 → ℝ := fun z => dl z.1 z.2
  have hMeas := EqdInvariantMeasurableComponents.measurable_anchor_exp_delta
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  have heMeas : Measurable eF := (hχ.continuous.measurable.comp measurable_snd).mul hMeas.2
  have hEval : Measurable (fun z : X × Set.Icc (0 : ℝ) 1 => (z,(2*r : ℝ))) := measurable_id.prodMk measurable_const
  have hdlMeas := hMeas.1.comp hEval
  change Measurable dlF at hdlMeas
  let frame : (X × Set.Icc (0 : ℝ) 1) × ℝ → ℝ := fun z =>
    EqdInvariantExtensionComponents.momentCorrection (fun v => eF (z.1,v)) (dlF z.1) (2*r) ηL ηR z.2
  have hFrame : Measurable frame := EqdInvariantExtensionComponents.measurable_momentCorrection eF heMeas dlF hdlMeas
    (2*r) ηL ηR hL.continuous.measurable hR.continuous.measurable
  let clamp : ℝ → Set.Icc (0 : ℝ) 1 := Set.projIcc 0 1 (by norm_num)
  have hClamp : Measurable clamp := continuous_projIcc.measurable
  let cmap : X × ℝ → X × Set.Icc (0 : ℝ) 1 := fun z => (z.1,clamp z.2)
  have hCmap : Measurable cmap := measurable_fst.prodMk (hClamp.comp measurable_snd)
  let bar : (X × ℝ) × ℝ → ℝ := fun z => frame (cmap z.1,z.2)
  have hBar : Measurable bar := hFrame.comp ((hCmap.comp measurable_fst).prodMk measurable_snd)
  have hOn (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : (fun y => bar ((x,t),y)) = raw x t := by
    funext y
    simp only [bar,frame,eF,dlF,cmap,clamp,Set.projIcc_of_mem _ ht]
    rfl
  have hAt (x : X) (y t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : bar ((x,t),y) = raw x t y := congrFun (hOn x t ht) y
  refine ⟨r,C0,CT,CY,CYY,hr,hsmall,by dsimp only [C0]; positivity,
    by dsimp only [CT]; positivity,by dsimp only [CY]; positivity,by dsimp only [CYY]; positivity,hBand,bar,hBar,?_,?_,?_,?_⟩
  · intro x y
    exact (hRawT x y).1.congr (fun t ht => hAt x y t ht)
  · intro x t ht
    rw [hOn x t ht]
    exact (hRawY x t ht).1
  · intro x t ht y
    have hY := (hRawY x t ht).2 y
    have hT := (hRawT x y).2 t ht
    change |bar ((x,t),y)| ≤ C0 ∧ _
    rw [hAt x y t ht]
    have hTVal := derivWithin_congr (fun v hv => hAt x y v hv) (hAt x y t ht)
    rw [hTVal,hOn x t ht]
    exact ⟨hY.1,hT,hY.2⟩
  · intro x t ht
    rw [hOn x t ht]
    let f := fun y => pa ((x,t),y)/eqdMarginal pa (x,t)
    let γ := eqdQuantileRaw pa q (x,t)
    have hΓ : 2*r < γ ∧ γ < 1-2*r := by
      have hh := hBand x t ht
      constructor <;> linarith [hh.1,hh.2]
    have heC2 := (hReg x).2.1 t ht
    have hmom := EqdInvariantExtensionComponents.momentCorrection_moments (fun y => e x (t,y)) ηL ηR
      (dl x t) (2*r) (by constructor <;> linarith) heC2.continuous.continuousOn.integrableOn_Icc
      hL.continuous.continuousOn.integrableOn_Icc hR.continuous.continuousOn.integrableOn_Icc hL1 hR1 hLl hRl
    have hmatch (y : ℝ) (hy : y ∈ Set.Icc (2*r) (1-2*r)) :
        raw x t y = (Definitions.AlphaInvariantDelta f γ).2 y := by
      change EqdInvariantExtensionComponents.momentCorrection _ _ _ _ _ y = _
      rw [EqdInvariantExtensionComponents.momentCorrection_matches _ ηL ηR _ _ _ hzero y hy]
      change χ y*(Definitions.AlphaInvariantDelta f γ).2 y = _
      rw [hχone y hy,one_mul]
    have hExt : Assumptions.AlphaInvariantExtension f (raw x t) γ (2*r) (1-2*r) :=
      ⟨(hRawY x t ht).1.contDiffOn,hmatch,hmom⟩
    have hN := EqdInvariantMeasurableComponents.normalized_anchor_sections
      μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed x t ht
    have hLam := UnivariateAverageComponents.removable_ratio_C2 f γ (2*r) (1-2*r) (l/u) hN.2.1
      (div_pos hb.1 hb.2.1) hN.2.2 (by positivity) hΓ.1 hΓ.2 (by linarith)
    have hDer := UnivariateInvariantComponents.exp_primitive_within (Definitions.AlphaInvariantLambda f γ)
      γ (2*r) (1-2*r) (hΓ.1.trans hΓ.2) ⟨hΓ.1.le,hΓ.2.le⟩ hLam.continuousOn
    have hpref := UnivariateInvariantComponents.matching_extension_integral
      (Definitions.AlphaInvariantDelta f γ).1 (Definitions.AlphaInvariantDelta f γ).2 (raw x t)
      (2*r) (1-2*r) (by positivity) (by linarith) (hΓ.1.trans hΓ.2) hDer
      (hRawY x t ht).1.continuous.continuousOn hmatch hmom.1 γ ⟨hΓ.1.le,hΓ.2.le⟩
    exact ⟨hExt,hpref.trans (by simp [Definitions.AlphaInvariantDelta])⟩

/-- Assume [continuous differentiability to the indicated order (`ContDiff ℝ 2 f`)](hyp:hf); [membership `y ∈ Set.Icc 0 1`](hyp:hy). Then [At an interior point, the first and second within-interval derivative jets equal their ordinary derivative jets](goal).

In notation: `derivWithin f (Set.Icc 0 1) y = deriv f y ∧ derivWithin (fun v => derivWithin f (Set.Icc 0 1) v) (Set.Icc 0 1) y = deriv (deriv f) y`. -/
lemma C2_within_jets (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    derivWithin f (Set.Icc 0 1) y = deriv f y ∧
    derivWithin (fun v => derivWithin f (Set.Icc 0 1) v) (Set.Icc 0 1) y = deriv (deriv f) y := by
  have hEq (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) : derivWithin f (Set.Icc 0 1) v = deriv f v :=
    (hf.differentiable (by norm_num) v).derivWithin (uniqueDiffOn_Icc_zero_one v hv)
  refine ⟨hEq y hy,?_⟩
  rw [derivWithin_congr hEq (hEq y hy)]
  exact (hf.differentiable_deriv_two y).derivWithin (uniqueDiffOn_Icc_zero_one y hy)
set_option maxHeartbeats 1000000 in
/-- Assume [the numerical bounds `0 < q ∧ q < 1`](hyp:hq); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p`)](hyp:hp); [the EQD density differentiability requirements (`Assumptions.EqdDensityDifferentiability p`)](hyp:hc); [the EQD density lower and upper bounds (`Assumptions.EqdDensityBounds μX p l u`)](hyp:hb); [the EQD density derivative bounds (`Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂`)](hyp:hd); [existence, continuity, and bounds of the EQD mixed density derivatives (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hmixed). Then [There is a positive quantile margin at most one sixteenth and a measurable integrable signed density direction with finite essential norm, physical dose C1 and outcome C2 regularity, common bounds for its value and three derivatives, alpha-invariant extensions, zero full row integral, and prefix integral equal to the positive anchor marginal](goal). -/
lemma anchor_smooth_direction {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    let ν := (μX.prod intervalReference).prod intervalReference
    ∃ r C0 CT CY CYY : ℝ, 0 < r ∧ r ≤ 1/16 ∧ 0 ≤ C0 ∧ 0 ≤ CT ∧ 0 ≤ CY ∧ 0 ≤ CYY ∧
      (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → eqdQuantileRaw pa q (x,t) ∈ Set.Icc (4*r) (1-4*r)) ∧
      ∃ H : SignedMeasure ((X × ℝ) × ℝ), ∃ h : (X × ℝ) × ℝ → ℝ,
        Measurable h ∧ Integrable h ν ∧ ν.withDensityᵥ h = H ∧ eLpNorm h ⊤ ν < ⊤ ∧
        (∀ x y, ContDiffOn ℝ 1 (fun t => h ((x,t),y)) (Set.Icc (0 : ℝ) 1)) ∧
        (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → ContDiff ℝ 2 (fun y => h ((x,t),y))) ∧
        (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ y,
          |h ((x,t),y)| ≤ C0 ∧ |derivWithin (fun v => h ((x,v),y)) (Set.Icc 0 1) t| ≤ CT ∧
          |deriv (fun v => h ((x,t),v)) y| ≤ CY ∧ |deriv (deriv (fun v => h ((x,t),v))) y| ≤ CYY) ∧
        (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
          Assumptions.AlphaInvariantExtension (fun y => pa ((x,t),y)/eqdMarginal pa (x,t))
            (fun y => h ((x,t),y)/eqdMarginal pa (x,t)) (eqdQuantileRaw pa q (x,t)) (2*r) (1-2*r)) ∧
        (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → (∫ y in (0 : ℝ)..1, h ((x,t),y)) = 0) ∧
        (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
          (∫ y in (0 : ℝ)..eqdQuantileRaw pa q (x,t), h ((x,t),y)) = eqdMarginal pa (x,t) ∧
          0 < eqdMarginal pa (x,t)) := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  let ν := (μX.prod intervalReference).prod intervalReference
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference]; infer_instance
  obtain ⟨r,B0,BT,BY,BYY,hr,hsmall,hB0,hBT,hBY,hBYY,hBand,bar,hBar,hBarT,hBarY,hBarB,hExt⟩ :=
    anchor_bounded_regular_extension μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  obtain ⟨hs,_hcpa,hmpa,hB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  have hpa := eqdAnchorDensity_represents μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  have hmMeas : Measurable (eqdMarginal pa) := WeakIntervalComponents.measurable_interval_integral pa hpa.1
    (fun _ => 0) (fun _ => 1) measurable_const measurable_const (fun _ => by norm_num)
  have hmB (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : l ≤ eqdMarginal pa (x,t) ∧ eqdMarginal pa (x,t) ≤ u :=
    EqdInvariantBoundsComponents.section_marginal_bounds _ l u ((hs x).2.1 t ht).continuousOn (hB x t · ht ·)
  have hmPos (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < eqdMarginal pa (x,t) := hb.1.trans_le (hmB x t ht).1
  have hmReg (x : X) : ContDiffOn ℝ 1 (fun t => eqdMarginal pa (x,t)) (Set.Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |derivWithin (fun v => eqdMarginal pa (x,v)) (Set.Icc 0 1) t| ≤ CX := by
    have hCont := EqdAnchorComponents.mixed_basic_continuity pa hmpa x
    have hPX (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ContinuousOn
        (fun y => derivWithin (fun v => pa ((x,v),y)) (Set.Icc 0 1) t) (Set.Icc (0 : ℝ) 1) :=
      hCont.2.1.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨ht,hy⟩)
    have hXB (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
        |derivWithin (fun v => pa ((x,v),y)) (Set.Icc 0 1) t| ≤ CX := by
      have hh := ((hs x).2.2 t ht y hy).2.2.1
      simpa only [show 2*(CX/2)=CX by ring] using hh
    have hP := prefix_treatment_regular (fun z => pa ((x,z.1),z.2)) 1 CX (by norm_num) hd.1.le
      (fun y hy => (hs x).1 y hy) (fun t ht => ((hs x).2.1 t ht).continuousOn) hPX hXB
    exact ⟨hP.1,fun t ht => (hP.2 t ht).2⟩
  let clamp : ℝ → Set.Icc (0 : ℝ) 1 := Set.projIcc 0 1 (by norm_num)
  have hClamp : Measurable clamp := continuous_projIcc.measurable
  let cmap : X × ℝ → X × ℝ := fun z => (z.1,clamp z.2)
  have hCmap : Measurable cmap := measurable_fst.prodMk ((measurable_subtype_coe.comp hClamp).comp measurable_snd)
  let h : (X × ℝ) × ℝ → ℝ := fun z => eqdMarginal pa (cmap z.1)*bar (cmap z.1,z.2)
  have hMeas : Measurable h := ((hmMeas.comp hCmap).comp measurable_fst).mul
    (hBar.comp ((hCmap.comp measurable_fst).prodMk measurable_snd))
  have hBound (z : (X × ℝ) × ℝ) : |h z| ≤ u*B0 := by
    dsimp only [h]
    rw [abs_mul,abs_of_pos (hmPos z.1.1 (clamp z.1.2) (clamp z.1.2).property)]
    exact mul_le_mul (hmB z.1.1 (clamp z.1.2) (clamp z.1.2).property).2
      (hBarB z.1.1 (clamp z.1.2) (clamp z.1.2).property z.2).1 (abs_nonneg _) hb.2.1.le
  have hInt : Integrable h ν := (integrable_const (u*B0)).mono' hMeas.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun z => by simpa only [Real.norm_eq_abs] using hBound z))
  have hNorm : eLpNorm h ⊤ ν ≤ ENNReal.ofReal (u*B0) := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall
      (fun z => by simpa only [Real.norm_eq_abs] using hBound z))
  have hOn (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      (fun y => h ((x,t),y)) = (fun y => eqdMarginal pa (x,t)*bar ((x,t),y)) := by
    funext y
    simp only [h,cmap,clamp,Set.projIcc_of_mem _ ht]
  have hAt (x : X) (y t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      h ((x,t),y) = eqdMarginal pa (x,t)*bar ((x,t),y) := congrFun (hOn x t ht) y
  have hu0 : 0 ≤ u := hb.2.1.le
  have hCX0 : 0 ≤ CX := hd.1.le
  refine ⟨r,u*B0,CX*B0+u*BT,u*BY,u*BYY,hr,hsmall,by positivity,by positivity,by positivity,by positivity,
    hBand,ν.withDensityᵥ h,h,hMeas,hInt,rfl,hNorm.trans_lt ENNReal.ofReal_lt_top,?_,?_,?_,?_,?_,?_⟩
  · intro x y
    exact ((hmReg x).1.mul (hBarT x y)).congr (fun t ht => hAt x y t ht)
  · intro x t ht
    rw [hOn x t ht]
    exact contDiff_const.mul (hBarY x t ht)
  · intro x t ht y
    have hBase := hBarB x t ht y
    have hT := ((((hmReg x).1.differentiableOn (by norm_num)) t ht).hasDerivWithinAt).mul
      (((hBarT x y).differentiableOn (by norm_num)) t ht).hasDerivWithinAt
    have hTv : derivWithin (fun v => eqdMarginal pa (x,v)*bar ((x,v),y)) (Set.Icc 0 1) t =
        derivWithin (fun v => eqdMarginal pa (x,v)) (Set.Icc 0 1) t*bar ((x,t),y) +
        eqdMarginal pa (x,t)*derivWithin (fun v => bar ((x,v),y)) (Set.Icc 0 1) t :=
      hT.derivWithin (uniqueDiffOn_Icc_zero_one t ht)
    refine ⟨hBound ((x,t),y),?_,?_,?_⟩
    · rw [derivWithin_congr (fun v hv => hAt x y v hv) (hAt x y t ht),hTv]
      exact (abs_add_le _ _).trans (add_le_add
        (by rw [abs_mul]; exact mul_le_mul ((hmReg x).2 t ht) hBase.1 (abs_nonneg _) hd.1.le)
        (by rw [abs_mul,abs_of_pos (hmPos x t ht)]; exact mul_le_mul (hmB x t ht).2 hBase.2.1 (abs_nonneg _) hb.2.1.le))
    · rw [hOn x t ht,deriv_const_mul_field,abs_mul,abs_of_pos (hmPos x t ht)]
      exact mul_le_mul (hmB x t ht).2 hBase.2.2.1 (abs_nonneg _) hb.2.1.le
    · rw [hOn x t ht,deriv_const_mul_field',deriv_const_mul_field,abs_mul,abs_of_pos (hmPos x t ht)]
      exact mul_le_mul (hmB x t ht).2 hBase.2.2.2 (abs_nonneg _) hb.2.1.le
  · intro x t ht
    have hDiv : (fun y => h ((x,t),y)/eqdMarginal pa (x,t)) = (fun y => bar ((x,t),y)) := by
      funext y
      rw [hAt x y t ht]
      field_simp [(hmPos x t ht).ne']
    rw [hDiv]
    exact (hExt x t ht).1
  · intro x t ht
    rw [hOn x t ht,intervalIntegral.integral_const_mul,(hExt x t ht).1.2.2.2,mul_zero]
  · intro x t ht
    rw [hOn x t ht,intervalIntegral.integral_const_mul,(hExt x t ht).2,mul_one]
    exact ⟨rfl,hmPos x t ht⟩
end Papers.GeneralFunctional.EqdSmoothDirectionComponents
