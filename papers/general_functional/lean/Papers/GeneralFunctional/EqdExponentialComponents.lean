module
public import Papers.GeneralFunctional.EqdLambdaBoundsComponents
/-!
# Closed-treatment exponential calculus and outcome derivative bounds

Joint segment-average continuity gives continuity of the original quotient and
its treatment derivative on each fixed-X interior rectangle. Within-filter
Leibniz calculus retains the moving lower endpoint and both treatment endpoints.
The actual normalized D/delta family is C1 in treatment with uniform derivative
bounds on one common bracket, whose radius also retains the quantile band.
Outcome derivative bounds for actual delta require only the original third
outcome derivative. No full extension/path feasibility is asserted here.
-/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.EqdExponentialComponents
/-- Assume [continuity expressed by `ContinuousOn F ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc L U)`](hyp:hF), and [continuity expressed by `ContinuousOn γ (Set.Icc (0 : ℝ) 1)`](hyp:hγ), and [the quantified membership and closure requirements `∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Set.Icc L U`](hyp:hBand), and [continuity expressed by `ContinuousOn w (Set.Icc (0 : ℝ) 1)`](hyp:hw), and [the quantitative bound `L ≤ a`](hyp:ha), and [the quantitative bound `b ≤ U`](hyp:hb). Then [The displayed weighted segment average is jointly continuous on the physical treatment-outcome rectangle](goal).

The conclusion in notation is `ContinuousOn (fun z => ∫ (s : ℝ) in 0..1, w s * F (z.1, γ z.1 + s * (z.2 - γ z.1))) (Set.Icc 0 1 ×ˢ Set.Icc a b)`. -/
lemma segment_average_joint_continuous (F : ℝ × ℝ → ℝ) (L U : ℝ)
    (hF : ContinuousOn F ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc L U))
    (γ : ℝ → ℝ) (hγ : ContinuousOn γ (Set.Icc (0 : ℝ) 1))
    (hBand : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Set.Icc L U)
    (w : ℝ → ℝ) (hw : ContinuousOn w (Set.Icc (0 : ℝ) 1))
    (a b : ℝ) (ha : L ≤ a) (hb : b ≤ U) :
    ContinuousOn (fun z : ℝ × ℝ => ∫ s in (0 : ℝ)..1,
      w s*F (z.1,γ z.1+s*(z.2-γ z.1))) ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc a b) := by
  let S := Set.Icc (0 : ℝ) 1
  let T := S ×ˢ Set.Icc a b
  let ν : Measure ℝ := volume.restrict S
  have : IsFiniteMeasure ν := by dsimp only [ν,S]; infer_instance
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF
  obtain ⟨W,hW⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  have hArg (z : ℝ × ℝ) (hz : z ∈ T) (s : ℝ) (hs : s ∈ S) :
      γ z.1+s*(z.2-γ z.1) ∈ Set.Icc L U :=
    UnivariateAverageComponents.segment_mem _ _ _ L U (hBand z.1 hz.1)
      ⟨ha.trans hz.2.1,hz.2.2.trans hb⟩ hs
  have hsection (z : ℝ × ℝ) (hz : z ∈ T) :
      ContinuousOn (fun s => w s*F (z.1,γ z.1+s*(z.2-γ z.1))) S := by
    apply hw.mul (hF.comp (continuous_const.prodMk
      (continuous_const.add (continuous_id.mul continuous_const))).continuousOn
      (fun s hs => ⟨hz.1,hArg z hz s hs⟩))
  have hγComp : ContinuousOn (fun z : ℝ × ℝ => γ z.1) T :=
    hγ.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hResult : ContinuousOn (fun z : ℝ × ℝ => ∫ s,
      w s*F (z.1,γ z.1+s*(z.2-γ z.1)) ∂ν) T := by
    apply continuousOn_of_dominated (bound := fun _ => |W| * |C|)
    · intro z hz
      exact (hsection z hz).integrableOn_Icc.aestronglyMeasurable
    · intro z hz
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [norm_mul]
      exact mul_le_mul ((hW s hs).trans (le_abs_self W))
        ((hC (z.1,γ z.1+s*(z.2-γ z.1)) ⟨hz.1,hArg z hz s hs⟩).trans (le_abs_self C)) (norm_nonneg _) (abs_nonneg _)
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact continuousOn_const.mul (hF.comp (continuous_fst.continuousOn.prodMk
        (hγComp.add (continuousOn_const.mul (continuous_snd.continuousOn.sub hγComp))))
        (fun z hz => ⟨hz.1,hArg z hz s hs⟩))
  have hEq (g : ℝ → ℝ) : (∫ s, g s ∂ν) = ∫ s in (0 : ℝ)..1, g s := by
    dsimp only [ν,S]
    rw [intervalIntegral.integral_of_le (by norm_num),← integral_Icc_eq_integral_Ioc]
  simpa only [hEq,T,S] using hResult
/-- Assume [continuity on the indicated set (`ContinuousOn F (Set.Icc 0 1 ×ˢ Set.Icc 0 1)`)](hyp:hF); [continuity on the indicated set (`ContinuousOn G (Set.Icc 0 1 ×ˢ Set.Icc 0 1)`)](hyp:hG); [continuous differentiability to the indicated order on the indicated set (`ContDiffOn ℝ 1 γ (Set.Icc 0 1)`)](hyp:hγ); [the quantified membership requirements `∀ t ∈ Set.Icc 0 1, γ t ∈ Set.Icc 0 1`](hyp:hBand); [nonnegativity of `a`](hyp:ha); [the numerical bounds `b ≤ 1`](hyp:hb). Then [The integral of the differentiated segment-average integrand is jointly continuous on the physical rectangle](goal).

In notation: `ContinuousOn (fun z => ∫ (s : ℝ) in 0..1, F (z.1, γ z.1 + s * (z.2 - γ z.1)) + G (z.1, γ z.1 + s * (z.2 - γ z.1)) * ((1 - s) * derivWithin γ (Set.Icc 0 1) z.1)) (Set.Icc 0 1 ×ˢ Set.Icc a b)`. -/
lemma segment_average_derivative_joint_continuous (F G : ℝ × ℝ → ℝ)
    (hF : ContinuousOn F ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1))
    (hG : ContinuousOn G ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1))
    (γ : ℝ → ℝ) (hγ : ContDiffOn ℝ 1 γ (Set.Icc (0 : ℝ) 1))
    (hBand : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Set.Icc (0 : ℝ) 1)
    (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) :
    ContinuousOn (fun z : ℝ × ℝ => ∫ s in (0 : ℝ)..1,
      F (z.1,γ z.1+s*(z.2-γ z.1)) +
        G (z.1,γ z.1+s*(z.2-γ z.1))*((1-s)*derivWithin γ (Set.Icc 0 1) z.1))
      ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc a b) := by
  have hA := segment_average_joint_continuous F 0 1 hF γ hγ.continuousOn hBand
    (fun _ : ℝ => (1 : ℝ)) continuousOn_const a b ha hb
  have hB := segment_average_joint_continuous G 0 1 hG γ hγ.continuousOn hBand
    (fun s => 1-s) (continuous_const.sub continuous_id).continuousOn a b ha hb
  simp only [one_mul] at hA
  have hγprime := (contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mp hγ |>.2
  have hD : ContinuousOn (fun z : ℝ × ℝ => derivWithin γ (Set.Icc 0 1) z.1)
      ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc a b) :=
    hγprime.comp continuous_fst.continuousOn (fun z hz => hz.1)
  apply (hA.add (hD.mul hB)).congr
  intro z hz
  have hzY : z.2 ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.trans hz.2.1,hz.2.2.trans hb⟩
  have hMap : Set.MapsTo (fun s => (z.1,γ z.1+s*(z.2-γ z.1))) (Set.Icc (0 : ℝ) 1)
      ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1) := fun s hs =>
    ⟨hz.1,UnivariateAverageComponents.segment_mem _ _ _ 0 1 (hBand z.1 hz.1) hzY hs⟩
  have hFc : ContinuousOn (fun s : ℝ => F (z.1,γ z.1+s*(z.2-γ z.1))) (Set.Icc 0 1) := hF.comp (continuous_const.prodMk
    (continuous_const.add (continuous_id.mul continuous_const))).continuousOn hMap
  have hGc : ContinuousOn (fun s : ℝ => G (z.1,γ z.1+s*(z.2-γ z.1))) (Set.Icc 0 1) := hG.comp (continuous_const.prodMk
    (continuous_const.add (continuous_id.mul continuous_const))).continuousOn hMap
  have hWc : ContinuousOn (fun s : ℝ => (1-s)*G (z.1,γ z.1+s*(z.2-γ z.1))) (Set.Icc 0 1) :=
    (continuous_const.sub continuous_id).continuousOn.mul hGc
  calc
    _ = ∫ s in (0 : ℝ)..1, F (z.1,γ z.1+s*(z.2-γ z.1)) +
      derivWithin γ (Set.Icc 0 1) z.1*((1-s)*G (z.1,γ z.1+s*(z.2-γ z.1))) := by
        apply intervalIntegral.integral_congr; intro s _hs; ring
    _ = _ := by
      change (∫ s in (0 : ℝ)..1, F (z.1,γ z.1+s*(z.2-γ z.1)) +
        derivWithin γ (Set.Icc 0 1) z.1*((1-s)*G (z.1,γ z.1+s*(z.2-γ z.1)))) =
        (∫ s in (0 : ℝ)..1, F (z.1,γ z.1+s*(z.2-γ z.1))) +
        derivWithin γ (Set.Icc 0 1) z.1*(∫ s in (0 : ℝ)..1, (1-s)*G (z.1,γ z.1+s*(z.2-γ z.1)))
      rw [intervalIntegral.integral_add (hFc.intervalIntegrable_of_Icc (by norm_num))
        (hWc.intervalIntegrable_of_Icc (by norm_num) |>.const_mul _),intervalIntegral.integral_const_mul]
/-- Assume [existence, continuity, and bounds of the EQD mixed density derivatives (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hm); [continuous differentiability to the indicated order on the indicated set (`ContDiffOn ℝ 1 γ (Set.Icc 0 1)`)](hyp:hγ); [the quantified membership requirements `∀ t ∈ Set.Icc 0 1, γ t ∈ Set.Ioo 0 1`](hyp:hBand); [positivity of `a`](hyp:ha); [the numerical bounds `b < 1`](hyp:hb); [positivity of `l`](hyp:hl); [the quantified bounds `∀ t ∈ Set.Icc 0 1, ∀ y ∈ Set.Icc 0 1, l ≤ p ((x, t), y)`](hyp:hLower). Then [The alpha-invariant lambda function and its treatment within-derivative are jointly continuous on the physical rectangle](goal).

In notation: `ContinuousOn (fun z => Definitions.AlphaInvariantLambda (fun y => p ((x, z.1), y)) (γ z.1) z.2) (Set.Icc 0 1 ×ˢ Set.Icc a b) ∧ ContinuousOn (fun z => derivWithin (fun t => Definitions.AlphaInvariantLambda (fun y => p ((x, t), y)) (γ t) z.2) (Set.Icc 0 1) z.1) (Set.Icc 0 1 ×ˢ Set.Icc a b)`. -/
lemma mixed_lambda_joint_regular {X : Type*} (p : (X × ℝ) × ℝ → ℝ)
    (hm : Assumptions.EqdDensityMixedDerivatives p) (x : X)
    (γ : ℝ → ℝ) (hγ : ContDiffOn ℝ 1 γ (Set.Icc (0 : ℝ) 1))
    (hBand : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Set.Ioo (0 : ℝ) 1)
    (a b l : ℝ) (ha : 0 < a) (hb : b < 1) (hl : 0 < l)
    (hLower : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, l ≤ p ((x,t),y)) :
    ContinuousOn (fun z : ℝ × ℝ => Definitions.AlphaInvariantLambda (fun y => p ((x,z.1),y)) (γ z.1) z.2)
      ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc a b) ∧
    ContinuousOn (fun z : ℝ × ℝ => derivWithin
      (fun t => Definitions.AlphaInvariantLambda (fun y => p ((x,t),y)) (γ t) z.2) (Set.Icc 0 1) z.1)
      ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc a b) := by
  let S := Set.Icc (0 : ℝ) 1
  let T := S ×ˢ Set.Icc a b
  let F := fun (n : ℕ) (z : ℝ × ℝ) => iteratedDerivWithin n (fun y => p ((x,z.1),y)) S z.2
  let Ft := fun (n : ℕ) (z : ℝ × ℝ) => derivWithin (fun t => F n (t,z.2)) S z.1
  let A := fun (n : ℕ) (z : ℝ × ℝ) => ∫ s in (0 : ℝ)..1, F n (z.1,γ z.1+s*(z.2-γ z.1))
  let D := fun (n : ℕ) (z : ℝ × ℝ) => ∫ s in (0 : ℝ)..1,
    Ft n (z.1,γ z.1+s*(z.2-γ z.1)) +
      F (n+1) (z.1,γ z.1+s*(z.2-γ z.1))*((1-s)*derivWithin γ S z.1)
  have hcF (n : ℕ) (hn : n < 4) : ContinuousOn (F n) (S ×ˢ S) := by
    simpa only [F,S,Fin.val_zero,iteratedDerivWithin_zero] using
      EqdAnchorComponents.mixed_continuity p hm x (0 : Fin 2) (⟨n,hn⟩ : Fin 4)
  have hcFt (n : ℕ) (hn : n < 4) : ContinuousOn (Ft n) (S ×ˢ S) := by
    simpa only [Ft,F,S,Fin.val_one,iteratedDerivWithin_one] using
      EqdAnchorComponents.mixed_continuity p hm x (1 : Fin 2) (⟨n,hn⟩ : Fin 4)
  have hAc (n : ℕ) (hn : n < 4) : ContinuousOn (A n) T := by
    simpa only [A,one_mul] using segment_average_joint_continuous (F n) 0 1 (hcF n hn) γ hγ.continuousOn
      (fun t ht => Set.Ioo_subset_Icc_self (hBand t ht)) (fun _ : ℝ => (1 : ℝ)) continuousOn_const a b ha.le hb.le
  have hDc (n : ℕ) (hn : n < 3) : ContinuousOn (D n) T :=
    segment_average_derivative_joint_continuous (Ft n) (F (n+1)) (hcFt n (by omega)) (hcF (n+1) (by omega))
      γ hγ (fun t ht => Set.Ioo_subset_Icc_self (hBand t ht)) a b ha.le hb.le
  have hY (y : ℝ) (hy : y ∈ Set.Icc a b) : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.trans_le hy.1,hy.2.trans_lt hb⟩
  have hpC (t : ℝ) (ht : t ∈ S) := EqdInvariantMeasurableComponents.mixed_y_C3 p hm x t ht
  have hPos (z : ℝ × ℝ) (hz : z ∈ T) : 0 < A 0 z := by
    have hh := EqdInvariantBoundsComponents.segment_average_lower _ (γ z.1) z.2 l
      (hpC z.1 hz.1).continuousOn (Set.Ioo_subset_Icc_self (hBand z.1 hz.1))
      (Set.Ioo_subset_Icc_self (hY z.2 hz.2)) (hLower z.1 hz.1)
    exact hl.trans_le hh
  have hEq (t : ℝ) (ht : t ∈ S) (y : ℝ) (hy : y ∈ Set.Icc a b) :
      Definitions.AlphaInvariantLambda (fun v => p ((x,t),v)) (γ t) y = A 1 (t,y)/A 0 (t,y) := by
    simpa only [A,F,S,iteratedDerivWithin_zero] using
      EqdLambdaBoundsComponents.lambda_eq_within_segment_ratio _ (γ t) y l
        ((hpC t ht).of_le (by norm_num)) (hBand t ht) (hY y hy) hl (hLower t ht)
  have hDeriv (z : ℝ × ℝ) (hz : z ∈ T) : HasDerivWithinAt
      (fun t => Definitions.AlphaInvariantLambda (fun v => p ((x,t),v)) (γ t) z.2)
      ((D 1 z*A 0 z-A 1 z*D 0 z)/(A 0 z)^2) S z.1 := by
    have hA1 := (EqdTreatmentComponents.moving_segment_average_regular p hm x 1 (by decide) γ hγ hBand z.2 (hY z.2 hz.2)).2 z.1 hz.1
    have hA0 := (EqdTreatmentComponents.moving_segment_average_regular p hm x 0 (by decide) γ hγ hBand z.2 (hY z.2 hz.2)).2 z.1 hz.1
    exact (hA1.div hA0 (hPos z hz).ne').congr
      (fun t ht => hEq t ht z.2 hz.2) (hEq z.1 hz.1 z.2 hz.2)
  constructor
  · exact ((hAc 1 (by decide)).div (hAc 0 (by decide)) (fun z hz => (hPos z hz).ne')).congr
      (fun z hz => hEq z.1 hz.1 z.2 hz.2)
  · have hQ := (((hDc 1 (by decide)).mul (hAc 0 (by decide))).sub
      ((hAc 1 (by decide)).mul (hDc 0 (by decide)))).div ((hAc 0 (by decide)).pow 2)
      (fun z hz => pow_ne_zero _ (hPos z hz).ne')
    exact hQ.congr (fun z hz => (hDeriv z hz).derivWithin (uniqueDiffOn_Icc_zero_one z.1 hz.1))
/-- Assume [`a` is at most `b`](hyp:hab); [`F` is continuous on `((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc a b)`](hyp:hF). Then [The parameter-dependent prefix integral is jointly continuous on the stated closed rectangle](goal). -/
lemma prefix_joint_continuous (F : ℝ × ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hF : ContinuousOn F ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc a b)) :
    ContinuousOn (fun z : ℝ × ℝ => ∫ v in a..z.2, F (z.1,v))
      ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc a b) := by
  have hA := segment_average_joint_continuous F a b hF (fun _ => a) continuousOn_const
    (fun _ _ => ⟨le_rfl,hab⟩) (fun _ : ℝ => (1 : ℝ)) continuousOn_const a b le_rfl le_rfl
  simp only [one_mul] at hA
  have hFactor : ContinuousOn (fun z : ℝ × ℝ => z.2-a)
      ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc a b) := (continuous_snd.sub continuous_const).continuousOn
  apply (hFactor.mul hA).congr
  intro z _hz
  change (∫ v in a..z.2, F (z.1,v)) = (z.2-a)*(∫ s in (0 : ℝ)..1, F (z.1,a+s*(z.2-a)))
  by_cases hz : z.2 = a
  · simp [hz]
  · have hh := UnivariateAverageComponents.segment_average_rescale (fun v => F (z.1,v)) a z.2 hz
    rw [hh]
    change (∫ v in a..z.2, F (z.1,v)) = (z.2-a)*((∫ v in a..z.2, F (z.1,v))/(z.2-a))
    field_simp
/-- Assume [`F` is continuous on `((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc a b)`](hyp:hF); [`Ft` is continuous on `((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc a b)`](hyp:hFt); [for every `t ∈ Set.Icc (0 : ℝ) 1`, for every `y ∈ Set.Icc a b`, `(fun v => F (v,y))` has derivative `(Ft (t,y))` within `(Set.Icc 0 1)` at `t`](hyp:hD); [`y` belongs to `Set.Icc a b`](hyp:hy); [`t` belongs to `Set.Icc (0 : ℝ) 1`](hyp:ht). Then [The parameter derivative of the fixed prefix integral equals the prefix integral of the parameter derivative, as a derivative within the treatment interval](goal). -/
lemma fixed_prefix_derivative (F Ft : ℝ × ℝ → ℝ) (a b : ℝ)
    (hF : ContinuousOn F ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc a b))
    (hFt : ContinuousOn Ft ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc a b))
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc a b,
      HasDerivWithinAt (fun v => F (v,y)) (Ft (t,y)) (Set.Icc 0 1) t)
    (y t : ℝ) (hy : y ∈ Set.Icc a b) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun v => ∫ u in a..y, F (v,u))
      (∫ u in a..y, Ft (t,u)) (Set.Icc 0 1) t := by
  let ν : Measure ℝ := volume.restrict (Set.Icc a y)
  have : IsFiniteMeasure ν := by dsimp only [ν]; infer_instance
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hFt
  have hsub : Set.Icc a y ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl hy.2
  have hInt (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) : Integrable (fun u => F (v,u)) ν :=
    (hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun u hu => ⟨hv,hsub hu⟩)).integrableOn_Icc
  have hDeriv : ∀ᵐ u ∂ν, HasDerivWithinAt (fun v => F (v,u)) (Ft (t,u)) (Set.Icc 0 1) t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact hD t ht u (hsub hu)
  have hLip : ∀ᵐ u ∂ν, ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1,
      |F (v,u)-F (w,u)| ≤ |C| * |v-w| := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    intro v hv w hw
    have hh := Convex.norm_image_sub_le_of_norm_derivWithin_le
      (fun v hv => (hD v hv u (hsub hu)).differentiableWithinAt)
      (fun v hv => by
        rw [(hD v hv u (hsub hu)).derivWithin (uniqueDiffOn_Icc_zero_one v hv)]
        exact (hC (v,u) ⟨hv,hsub hu⟩).trans (le_abs_self C)) (convex_Icc (0 : ℝ) 1) hw hv
    simpa only [Real.norm_eq_abs] using hh
  have hh := EqdImplicitComponents.integral_hasDerivWithinAt_of_dominated_slopes ν (Set.Icc 0 1) t ht
    (fun v u => F (v,u)) (fun u => Ft (t,u)) |C| hInt hDeriv hLip (integrable_const _)
  have hEq (g : ℝ → ℝ) : (∫ u, g u ∂ν) = ∫ u in a..y, g u := by
    dsimp only [ν]
    rw [intervalIntegral.integral_of_le hy.1,← integral_Icc_eq_integral_Ioc]
  simpa only [hEq] using hh
/-- With [continuity of `Fy` on `(Icc 0 1 ×ˢ Icc aY bY)`](hyp:hFy); [for every `t ∈ Icc 0 1`, for every `y ∈ Icc aY bY`, `(fun v => F (t, v))` having derivative `(Fy (t, y))` within `(Icc aY bY)` at `y`](hyp:hD_y); [for every `t ∈ Icc 0 1`, membership of `γ t` in `Ioo aY bY`](hyp:hBand); [membership of `t0` in `Icc 0 1`](hyp:ht0); [`(fun t => F (t, γ t0))` having derivative `a` within `(Icc 0 1)` at `t0`](hyp:hDt); [`γ` having derivative `b` within `(Icc 0 1)` at `t0`](hyp:hDγ), [The conclusion gives `(fun t => F (t, γ t))` having derivative `(a + Fy (t0, γ t0) * b)` within `(Icc 0 1)` at `t0`](goal). -/
lemma moving_section_derivative_on (F Fy : ℝ × ℝ → ℝ) (γ : ℝ → ℝ) (aY bY : ℝ)
    (hFy : ContinuousOn Fy ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc aY bY))
    (hD_y : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc aY bY,
      HasDerivWithinAt (fun v => F (t,v)) (Fy (t,y)) (Set.Icc aY bY) y)
    (hBand : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Set.Ioo aY bY)
    (t0 a b : ℝ) (ht0 : t0 ∈ Set.Icc (0 : ℝ) 1)
    (hDt : HasDerivWithinAt (fun t => F (t,γ t0)) a (Set.Icc 0 1) t0)
    (hDγ : HasDerivWithinAt γ b (Set.Icc 0 1) t0) :
    HasDerivWithinAt (fun t => F (t,γ t)) (a + Fy (t0,γ t0) * b) (Set.Icc 0 1) t0 := by
  classical
  let S := Set.Icc (0 : ℝ) 1
  have hu (v w : ℝ) (hv : v ∈ Set.Ioo aY bY) (hw : w ∈ Set.Ioo aY bY) :
      Set.uIcc v w ⊆ Set.Ioo aY bY := by
    intro y hy
    rcases Set.mem_uIcc.mp hy with h | h
    · exact ⟨hv.1.trans_le h.1,h.2.trans_lt hw.2⟩
    · exact ⟨hw.1.trans_le h.1,h.2.trans_lt hv.2⟩
  have hex (t : ℝ) : ∃ c : ℝ, t ∈ S → c ∈ Set.uIcc (γ t0) (γ t) ∧
      F (t,γ t) - F (t,γ t0) = Fy (t,c) * (γ t-γ t0) := by
    by_cases ht : t ∈ S
    · have hsub : Set.uIcc (γ t0) (γ t) ⊆ Set.Ioo aY bY :=
        hu _ _ (hBand t0 ht0) (hBand t ht)
      have hcont : ContinuousOn (fun y => Fy (t,y)) (Set.Icc aY bY) :=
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
      (𝓝[(S ×ˢ Set.Icc aY bY)] (t0,γ t0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [← nhds_prod_eq] using hid.prodMk hcL
    · filter_upwards [hmem] with t ht
      exact ⟨ht.1,Set.Ioo_subset_Icc_self
        (hu _ _ (hBand t0 ht0) (hBand t ht.1) (hc t ht.1).1)⟩
  have hFyL : Tendsto (fun t => Fy (t,c t)) L (𝓝 (Fy (t0,γ t0))) :=
    (show Tendsto Fy (𝓝[(S ×ˢ Set.Icc aY bY)] (t0,γ t0))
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
/-- Assume [the quantitative bound `a < b`](hyp:hab), and [continuity expressed by `ContinuousOn F ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc a b)`](hyp:hF), and [continuity expressed by `ContinuousOn Ft ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc a b)`](hyp:hFt), and [the pointwise derivative identities `∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc a b, HasDerivWithinAt (fun v => F (v,y)) (Ft (t,y)) (Set.Icc 0 1) t`](hyp:hD), and [the order of continuous differentiability specified by `ContDiffOn ℝ 1 γ (Set.Icc (0 : ℝ) 1)`](hyp:hγ), and [the quantified membership and closure requirements `∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Set.Ioo a b`](hyp:hBand), and [membership or inclusion `y ∈ Set.Icc a b`](hyp:hy). Then [The moving-endpoint integral is C1 on the treatment interval and its within-derivative is the integral of the treatment derivative minus the moving-lower-endpoint term](goal).

The conclusion in notation is `ContDiffOn ℝ 1 (fun t => ∫ (u : ℝ) in γ t..y, F (t, u)) (Set.Icc 0 1) ∧ ∀ t ∈ Set.Icc 0 1, HasDerivWithinAt (fun t => ∫ (u : ℝ) in γ t..y, F (t, u)) ((∫ (u : ℝ) in γ t..y, Ft (t, u)) - F (t, γ t) * derivWithin γ (Set.Icc 0 1) t) (Set.Icc 0 1) t`. -/
lemma moving_interval_regular (F Ft : ℝ × ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hF : ContinuousOn F ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc a b))
    (hFt : ContinuousOn Ft ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc a b))
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc a b,
      HasDerivWithinAt (fun v => F (v,y)) (Ft (t,y)) (Set.Icc 0 1) t)
    (γ : ℝ → ℝ) (hγ : ContDiffOn ℝ 1 γ (Set.Icc (0 : ℝ) 1))
    (hBand : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Set.Ioo a b)
    (y : ℝ) (hy : y ∈ Set.Icc a b) :
    ContDiffOn ℝ 1 (fun t => ∫ u in γ t..y, F (t,u)) (Set.Icc (0 : ℝ) 1) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => ∫ u in γ t..y, F (t,u))
      ((∫ u in γ t..y, Ft (t,u))-F (t,γ t)*derivWithin γ (Set.Icc 0 1) t) (Set.Icc 0 1) t := by
  let S := Set.Icc (0 : ℝ) 1
  let H := fun (t v : ℝ) => ∫ u in a..v, F (t,u)
  have hSection (G : ℝ × ℝ → ℝ) (hG : ContinuousOn G (S ×ˢ Set.Icc a b)) (t : ℝ) (ht : t ∈ S) :
      ContinuousOn (fun v => G (t,v)) (Set.Icc a b) :=
    hG.comp (continuous_const.prodMk continuous_id).continuousOn (fun v hv => ⟨ht,hv⟩)
  have hSubtract (G : ℝ × ℝ → ℝ) (hG : ContinuousOn G (S ×ˢ Set.Icc a b)) (t : ℝ) (ht : t ∈ S) :
      (∫ u in a..y, G (t,u))-(∫ u in a..γ t, G (t,u)) = ∫ u in γ t..y, G (t,u) := by
    have hi (v : ℝ) (hv : v ∈ Set.Icc a b) : IntervalIntegrable (fun u => G (t,u)) volume a v :=
      ((hSection G hG t ht).mono (Set.Icc_subset_Icc le_rfl hv.2)).intervalIntegrable_of_Icc hv.1
    exact intervalIntegral.integral_interval_sub_left (hi y hy) (hi (γ t) (Set.Ioo_subset_Icc_self (hBand t ht)))
  have hHy (t : ℝ) (ht : t ∈ S) (v : ℝ) (hv : v ∈ Set.Icc a b) :
      HasDerivWithinAt (H t) (F (t,v)) (Set.Icc a b) v := by
    have : Fact (v ∈ Set.Icc a b) := ⟨hv⟩
    have hc := hSection F hF t ht
    have hi : IntervalIntegrable (fun u => F (t,u)) volume a v :=
      (hc.mono (Set.Icc_subset_Icc le_rfl hv.2)).intervalIntegrable_of_Icc hv.1
    exact intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Icc a b) (t := Set.Icc a b)
      hi (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc v) (hc v hv)
  let Q := fun t => (∫ u in a..y, Ft (t,u))-
    ((∫ u in a..γ t, Ft (t,u))+F (t,γ t)*derivWithin γ S t)
  have hDeriv (t : ℝ) (ht : t ∈ S) : HasDerivWithinAt (fun v => ∫ u in γ v..y, F (v,u)) (Q t) S t := by
    have hFixed := fixed_prefix_derivative F Ft a b hF hFt hD y t hy ht
    have hMoved := moving_section_derivative_on (fun z => H z.1 z.2) F γ a b hF hHy hBand t
      (∫ u in a..γ t, Ft (t,u)) (derivWithin γ S t) ht
      (fixed_prefix_derivative F Ft a b hF hFt hD (γ t) t (Set.Ioo_subset_Icc_self (hBand t ht)) ht)
      (((hγ.differentiableOn (by norm_num)) t ht).hasDerivWithinAt)
    exact (hFixed.sub hMoved).congr (fun v hv => (hSubtract F hF v hv).symm) (hSubtract F hF t ht).symm
  have hPref := prefix_joint_continuous Ft a b hab.le hFt
  have hFixedCont : ContinuousOn (fun t => ∫ u in a..y, Ft (t,u)) S :=
    hPref.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht,hy⟩)
  have hMovedCont : ContinuousOn (fun t => ∫ u in a..γ t, Ft (t,u)) S :=
    hPref.comp (continuousOn_id.prodMk hγ.continuousOn) (fun t ht => ⟨ht,Set.Ioo_subset_Icc_self (hBand t ht)⟩)
  have hCenter : ContinuousOn (fun t => F (t,γ t)) S :=
    hF.comp (continuousOn_id.prodMk hγ.continuousOn) (fun t ht => ⟨ht,Set.Ioo_subset_Icc_self (hBand t ht)⟩)
  have hPrime := (contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mp hγ |>.2
  have hQ : ContinuousOn Q S := hFixedCont.sub (hMovedCont.add (hCenter.mul hPrime))
  constructor
  · apply (contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mpr
    exact ⟨fun t ht => (hDeriv t ht).differentiableWithinAt,
      hQ.congr (fun t ht => (hDeriv t ht).derivWithin (uniqueDiffOn_Icc_zero_one t ht))⟩
  · intro t ht
    apply (hDeriv t ht).congr_deriv
    dsimp only [Q]
    rw [← hSubtract Ft hFt t ht]
    ring
/-- Assume [`a` is strictly less than `b`](hyp:hab); [`F` is continuous on `((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc a b)`](hyp:hF); [`Ft` is continuous on `((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc a b)`](hyp:hFt); [for every `t ∈ Set.Icc (0 : ℝ) 1`, for every `y ∈ Set.Icc a b`, `(fun v => F (v,y))` has derivative `(Ft (t,y))` within `(Set.Icc 0 1)` at `t`](hyp:hD); [`γ` is C`1` on `(Set.Icc (0 : ℝ) 1)` over `ℝ`](hyp:hγ); [for every `t ∈ Set.Icc (0 : ℝ) 1`, `γ t` belongs to `Set.Ioo a b`](hyp:hBand); [`y` belongs to `Set.Icc a b`](hyp:hy). Then [The exponential moving-interval integral and its product with the section value are C1 in treatment, with within derivatives given by the moving-endpoint Leibniz rule and the product rule](goal). -/
lemma exponential_interval_regular (F Ft : ℝ × ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hF : ContinuousOn F ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc a b))
    (hFt : ContinuousOn Ft ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc a b))
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc a b,
      HasDerivWithinAt (fun v => F (v,y)) (Ft (t,y)) (Set.Icc 0 1) t)
    (γ : ℝ → ℝ) (hγ : ContDiffOn ℝ 1 γ (Set.Icc (0 : ℝ) 1))
    (hBand : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Set.Ioo a b)
    (y : ℝ) (hy : y ∈ Set.Icc a b) :
    let J := fun t => ∫ u in γ t..y, F (t,u)
    let D := fun t => Real.exp (J t)
    ContDiffOn ℝ 1 D (Set.Icc (0 : ℝ) 1) ∧
      ContDiffOn ℝ 1 (fun t => F (t,y)*D t) (Set.Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        let jt := (∫ u in γ t..y, Ft (t,u))-F (t,γ t)*derivWithin γ (Set.Icc 0 1) t
        HasDerivWithinAt D (D t*jt) (Set.Icc 0 1) t ∧
        HasDerivWithinAt (fun t => F (t,y)*D t) ((Ft (t,y)+F (t,y)*jt)*D t) (Set.Icc 0 1) t := by
  obtain ⟨hJ,hJd⟩ := moving_interval_regular F Ft a b hab hF hFt hD γ hγ hBand y hy
  have hFyCont : ContinuousOn (fun t => Ft (t,y)) (Set.Icc (0 : ℝ) 1) :=
    hFt.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht,hy⟩)
  have hFyC1 : ContDiffOn ℝ 1 (fun t => F (t,y)) (Set.Icc (0 : ℝ) 1) := by
    apply (contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mpr
    exact ⟨fun t ht => (hD t ht y hy).differentiableWithinAt,
      hFyCont.congr (fun t ht => (hD t ht y hy).derivWithin (uniqueDiffOn_Icc_zero_one t ht))⟩
  refine ⟨hJ.exp,hFyC1.mul hJ.exp,?_⟩
  intro t ht
  have hd := (hJd t ht).exp
  refine ⟨hd,?_⟩
  convert (hD t ht y hy).mul hd using 1 <;> first | rfl | ring
/-- With [the strict bound `a < b`](hyp:hab); [nonnegativity of `a`](hyp:ha); [the bound `b ≤ 1`](hyp:hb); [continuity of `F` on `(Icc 0 1 ×ˢ Icc a b)`](hyp:hF); [continuity of `Ft` on `(Icc 0 1 ×ˢ Icc a b)`](hyp:hFt); [for every `t ∈ Icc 0 1`, for every `y ∈ Icc a b`, `(fun v => F (v, y))` having derivative `(Ft (t, y))` within `(Icc 0 1)` at `t`](hyp:hD); [continuous differentiability of `γ` on `(Icc 0 1)`](hyp:hγ); [for every `t ∈ Icc 0 1`, membership of `γ t` in `Ioo a b`](hyp:hBand); [nonnegativity of `K`](hyp:hK); [nonnegativity of `C`](hyp:hC); [nonnegativity of `Kg`](hyp:hKg); [for every `t ∈ Icc 0 1`, for every `y ∈ Icc a b`, the bound `|F (t, y)| ≤ K`](hyp:hFB); [for every `t ∈ Icc 0 1`, for every `y ∈ Icc a b`, the bound `|Ft (t, y)| ≤ C`](hyp:hFtB); [for every `t ∈ Icc 0 1`, the bound `|derivWithin γ (Icc 0 1) t| ≤ Kg`](hyp:hγB), [The conclusion gives the bound `|derivWithin (fun v => Real.exp (∫ (u : ℝ) in γ v..y, F (v, u))) (Icc 0 1) t| ≤ Real.exp K * (C + K * Kg)` and the bound `|derivWithin (fun v => F (v, y) * Real.exp (∫ (u : ℝ) in γ v..y, F (v, u))) (Icc 0 1) t| ≤ (C + K * (C + K * Kg)) * Real.exp K`](goal). -/
lemma exponential_interval_derivative_bounds (F Ft : ℝ × ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (ha : 0 ≤ a) (hb : b ≤ 1)
    (hF : ContinuousOn F ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc a b))
    (hFt : ContinuousOn Ft ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc a b))
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc a b,
      HasDerivWithinAt (fun v => F (v,y)) (Ft (t,y)) (Set.Icc 0 1) t)
    (γ : ℝ → ℝ) (hγ : ContDiffOn ℝ 1 γ (Set.Icc (0 : ℝ) 1))
    (hBand : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Set.Ioo a b)
    (K C Kg : ℝ) (hK : 0 ≤ K) (hC : 0 ≤ C) (hKg : 0 ≤ Kg)
    (hFB : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc a b, |F (t,y)| ≤ K)
    (hFtB : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc a b, |Ft (t,y)| ≤ C)
    (hγB : ∀ t ∈ Set.Icc (0 : ℝ) 1, |derivWithin γ (Set.Icc 0 1) t| ≤ Kg) :
    ∀ y ∈ Set.Icc a b, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |derivWithin (fun v => Real.exp (∫ u in γ v..y, F (v,u))) (Set.Icc 0 1) t| ≤
        Real.exp K*(C+K*Kg) ∧
      |derivWithin (fun v => F (v,y)*Real.exp (∫ u in γ v..y, F (v,u))) (Set.Icc 0 1) t| ≤
        (C+K*(C+K*Kg))*Real.exp K := by
  intro y hy t ht
  have hInt (G : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hGB : ∀ u ∈ Set.Icc a b, |G u| ≤ M) :
      |∫ u in γ t..y, G u| ≤ M := by
    have hLen : |y-γ t| ≤ 1 := abs_le.mpr
      ⟨by linarith [hy.1,(hBand t ht).2],by linarith [hy.2,(hBand t ht).1]⟩
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := γ t) (b := y) (C := M)
      (f := G) (fun u hu => by
        have hu' := Set.uIcc_subset_Icc (Set.Ioo_subset_Icc_self (hBand t ht)) hy (Set.uIoc_subset_uIcc hu)
        simpa only [Real.norm_eq_abs] using hGB u hu')
    have hh' : |∫ u in γ t..y, G u| ≤ M*|y-γ t| := by simpa only [Real.norm_eq_abs] using hh
    exact hh'.trans ((mul_le_mul_of_nonneg_left hLen hM).trans_eq (mul_one M))
  let J := ∫ u in γ t..y, F (t,u)
  let jt := (∫ u in γ t..y, Ft (t,u))-F (t,γ t)*derivWithin γ (Set.Icc 0 1) t
  have hJ : |J| ≤ K := hInt _ K hK (hFB t ht)
  have hExp : |Real.exp J| ≤ Real.exp K := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self J).trans hJ)
  have hjt : |jt| ≤ C+K*Kg := by
    exact (abs_sub _ _).trans (add_le_add (hInt _ C hC (hFtB t ht))
      (by
        rw [abs_mul]
        exact mul_le_mul (hFB t ht _ (Set.Ioo_subset_Icc_self (hBand t ht))) (hγB t ht) (abs_nonneg _) hK))
  have hReg := exponential_interval_regular F Ft a b hab hF hFt hD γ hγ hBand y hy
  have hDer := hReg.2.2 t ht
  rw [hDer.1.derivWithin (uniqueDiffOn_Icc_zero_one t ht),hDer.2.derivWithin (uniqueDiffOn_Icc_zero_one t ht)]
  constructor
  · rw [abs_mul]
    exact mul_le_mul hExp hjt (abs_nonneg _) (Real.exp_pos K).le
  · rw [abs_mul]
    have hSum : |Ft (t,y)+F (t,y)*jt| ≤ C+K*(C+K*Kg) :=
      (abs_add_le _ _).trans (add_le_add (hFtB t ht y hy)
        (by rw [abs_mul]; exact mul_le_mul (hFB t ht y hy) hjt (abs_nonneg _) hK))
    exact mul_le_mul hSum hExp (abs_nonneg _) (by positivity)
/-- Assume [positivity `0 < q ∧ q < 1`](hyp:hq), and [the density representation `RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p`](hyp:hp), and [twice within-differentiable treatment sections and once within-differentiable outcome sections at all physical points (`Assumptions.EqdDensityDifferentiability p`)](hyp:hc), and [positive lower and upper density bounds holding almost everywhere under the triple reference (`Assumptions.EqdDensityBounds μX p l u`)](hyp:hb), and [positive treatment and first two outcome derivative budgets bounding their actual within-derivatives almost everywhere (`Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂`)](hyp:hd), and [existence of outcome derivatives through order three and treatment derivatives of those sections, with joint physical-section continuity and uniform bounds for treatment order below two and outcome order below four (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hmixed). Then [There is a common r strictly positive and at most 1/16 and nonnegative bounds CD,Cd such that every physical anchor quantile lies in [4r,1−4r], and the normalized alpha-invariant exponential and direction coefficients are C1 in treatment with within-derivatives bounded by CD and Cd for every covariate and every outcome in [r/2,1−r/2]](goal).

The conclusion in notation is `have pa := eqdAnchorDensity μX P l u CX CY₁ CY₂; ∃ r CD Cd, 0 < r ∧ r ≤ 1 / 16 ∧ 0 ≤ CD ∧ 0 ≤ Cd ∧ (∀ (x : X), ∀ t ∈ Set.Icc 0 1, eqdQuantileRaw pa q (x, t) ∈ Set.Icc (4 * r) (1 - 4 * r)) ∧ ∀ (x : X), ∀ y ∈ Set.Icc (r / 2) (1 - r / 2), have D := fun t => (Definitions.AlphaInvariantDelta (fun v => pa ((x, t), v) / eqdMarginal pa (x, t)) (eqdQuantileRaw pa q (x, t))).1 y; have d := fun t => (Definitions.AlphaInvariantDelta (fun v => pa ((x, t), v) / eqdMarginal pa (x, t)) (eqdQuantileRaw pa q (x, t))).2 y; ContDiffOn ℝ 1 D (Set.Icc 0 1) ∧ ContDiffOn ℝ 1 d (Set.Icc 0 1) ∧ ∀ t ∈ Set.Icc 0 1, |derivWithin D (Set.Icc 0 1) t| ≤ CD ∧ |derivWithin d (Set.Icc 0 1) t| ≤ Cd`. -/
lemma anchor_exp_treatment_regular {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∃ r CD Cd : ℝ, 0 < r ∧ r ≤ 1/16 ∧ 0 ≤ CD ∧ 0 ≤ Cd ∧
      (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
        eqdQuantileRaw pa q (x,t) ∈ Set.Icc (4*r) (1-4*r)) ∧
      ∀ x y, y ∈ Set.Icc (r/2) (1-r/2) →
        let D := fun t => (Definitions.AlphaInvariantDelta
          (fun v => pa ((x,t),v)/eqdMarginal pa (x,t)) (eqdQuantileRaw pa q (x,t))).1 y
        let d := fun t => (Definitions.AlphaInvariantDelta
          (fun v => pa ((x,t),v)/eqdMarginal pa (x,t)) (eqdQuantileRaw pa q (x,t))).2 y
        ContDiffOn ℝ 1 D (Set.Icc (0 : ℝ) 1) ∧ ContDiffOn ℝ 1 d (Set.Icc (0 : ℝ) 1) ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1, |derivWithin D (Set.Icc 0 1) t| ≤ CD ∧
            |derivWithin d (Set.Icc 0 1) t| ≤ Cd := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨hs,_hcpa,hmpa,hB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  obtain ⟨r,hr,hsmall,hBand⟩ := EqdInvariantMeasurableComponents.anchor_quantile_common_band
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  let γ := fun (x : X) t => eqdQuantileRaw pa q (x,t)
  have hγC := EqdTreatmentComponents.anchor_quantile_C1 μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  have hγBand (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : γ x t ∈ Set.Ioo (0 : ℝ) 1 := by
    have hh := hBand x t ht
    constructor <;> linarith [hh.1,hh.2]
  let Kg := 2*CX/l
  have hKg : 0 ≤ Kg := div_nonneg (mul_nonneg (by norm_num) hd.1.le) hb.1.le
  have hγB (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : |derivWithin (γ x) (Set.Icc 0 1) t| ≤ Kg := by
    have hh := EqdGammaX1DerivativeRegularAnchor μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed x t ht
    rw [hh.1.derivWithin (uniqueDiffOn_Icc_zero_one t ht)]
    exact hh.2
  obtain ⟨C,hC,hCt⟩ := EqdLambdaBoundsComponents.mixed_lambda_treatment_uniform_bound pa hmpa γ hγC hγBand
    Kg l u hKg hb.1 hγB (fun x t ht y hy => hB x t y ht hy)
  let K := (CY₁/l)/(l/u)
  have hZeroBounds := EqdInvariantBoundsComponents.normalized_anchor_formula_bounds
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  have hK : 0 ≤ K := hZeroBounds.1
  have hmPos (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < eqdMarginal pa (x,t) := by
    have hm := EqdInvariantBoundsComponents.section_marginal_bounds _ l u
      ((hs x).2.1 t ht).continuousOn (hB x t · ht ·)
    exact hb.1.trans_le hm.1
  have hFB (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
      |Definitions.AlphaInvariantLambda (fun v => pa ((x,t),v)) (γ x t) y| ≤ K := by
    have hh := (hZeroBounds.2 x t ht y hy).1
    rw [EqdTreatmentComponents.lambda_div_const _ _ _ _ (hmPos x t ht).ne'] at hh
    exact hh
  let CD := Real.exp K*(C+K*Kg)
  let Cd := (C+K*(C+K*Kg))*Real.exp K
  refine ⟨r,CD,Cd,hr,hsmall,by dsimp only [CD]; positivity,by dsimp only [Cd]; positivity,hBand,?_⟩
  intro x y hy
  let a := r/4
  let b := 1-r/4
  have hab : a < b := by dsimp only [a,b]; linarith
  have ha : 0 < a := by dsimp only [a]; positivity
  have hb1 : b < 1 := by dsimp only [b]; linarith
  have hY : y ∈ Set.Icc a b := by dsimp only [a,b]; constructor <;> linarith [hy.1,hy.2]
  have hΓ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : γ x t ∈ Set.Ioo a b := by
    have hh := hBand x t ht
    dsimp only [a,b]
    constructor <;> linarith [hh.1,hh.2]
  let F := fun z : ℝ × ℝ => Definitions.AlphaInvariantLambda (fun v => pa ((x,z.1),v)) (γ x z.1) z.2
  let Ft := fun z : ℝ × ℝ => derivWithin (fun v => F (v,z.2)) (Set.Icc 0 1) z.1
  have hJoint := mixed_lambda_joint_regular pa hmpa x (γ x) (hγC x) (hγBand x) a b l ha hb1 hb.1
    (fun t ht v hv => (hB x t v ht hv).1)
  have hD (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (v : ℝ) (hv : v ∈ Set.Icc a b) :
      HasDerivWithinAt (fun t => F (t,v)) (Ft (t,v)) (Set.Icc 0 1) t := by
    have hv01 : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.trans_le hv.1,hv.2.trans_lt hb1⟩
    exact ((EqdTreatmentComponents.mixed_lambda_treatment_C1 pa hmpa x (γ x) (hγC x) (hγBand x) v l hv01 hb.1
      (fun t ht z hz => (hB x t z ht hz).1)).differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have hReg := exponential_interval_regular F Ft a b hab hJoint.1 hJoint.2 hD (γ x) (hγC x) hΓ y hY
  have hBounds := exponential_interval_derivative_bounds F Ft a b hab ha.le hb1.le hJoint.1 hJoint.2 hD
    (γ x) (hγC x) hΓ K C Kg hK hC hKg
    (fun t ht v hv => hFB x t ht v ⟨ha.le.trans hv.1,hv.2.trans hb1.le⟩)
    (fun t ht v hv => hCt x v ⟨ha.trans_le hv.1,hv.2.trans_lt hb1⟩ t ht) (hγB x) y hY
  have hEqD (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      (Definitions.AlphaInvariantDelta (fun v => pa ((x,t),v)/eqdMarginal pa (x,t)) (γ x t)).1 y =
        Real.exp (∫ u in γ x t..y, F (t,u)) := by
    rw [EqdLambdaBoundsComponents.delta_div_const _ _ _ (hmPos x t ht).ne']
    rfl
  have hEqd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      (Definitions.AlphaInvariantDelta (fun v => pa ((x,t),v)/eqdMarginal pa (x,t)) (γ x t)).2 y =
        F (t,y)*Real.exp (∫ u in γ x t..y, F (t,u)) := by
    rw [EqdLambdaBoundsComponents.delta_div_const _ _ _ (hmPos x t ht).ne']
    rfl
  refine ⟨hReg.1.congr hEqD,hReg.2.1.congr hEqd,?_⟩
  intro t ht
  rw [derivWithin_congr hEqD (hEqD t ht),derivWithin_congr hEqd (hEqd t ht)]
  exact hBounds t ht
/-- Assume [the numerical bounds `a < b`](hyp:hab); [continuity on the indicated set (`ContinuousOn F (Set.Icc 0 1 ×ˢ Set.Icc a b)`)](hyp:hF); [continuity on the indicated set (`ContinuousOn Ft (Set.Icc 0 1 ×ˢ Set.Icc a b)`)](hyp:hFt); [the quantified membership requirements `∀ t ∈ Set.Icc 0 1, ∀ y ∈ Set.Icc a b, HasDerivWithinAt (fun v => F (v, y)) (Ft (t, y)) (Set.Icc 0 1) t`](hyp:hD); [continuous differentiability to the indicated order on the indicated set (`ContDiffOn ℝ 1 γ (Set.Icc 0 1)`)](hyp:hγ); [the quantified membership requirements `∀ t ∈ Set.Icc 0 1, γ t ∈ Set.Ioo a b`](hyp:hBand). Then [The moving-endpoint exponential primitive, its integrand-weighted value, and both of their treatment within-derivatives are jointly continuous on the physical rectangle](goal).

In notation: `ContinuousOn (fun z => Real.exp (∫ (u : ℝ) in γ z.1..z.2, F (z.1, u))) (Set.Icc 0 1 ×ˢ Set.Icc a b) ∧ ContinuousOn (fun z => F z * Real.exp (∫ (u : ℝ) in γ z.1..z.2, F (z.1, u))) (Set.Icc 0 1 ×ˢ Set.Icc a b) ∧ ContinuousOn (fun z => derivWithin (fun v => Real.exp (∫ (u : ℝ) in γ v..z.2, F (v, u))) (Set.Icc 0 1) z.1) (Set.Icc 0 1 ×ˢ Set.Icc a b) ∧ ContinuousOn (fun z => derivWithin (fun v => F (v, z.2) * Real.exp (∫ (u : ℝ) in γ v..z.2, F (v, u))) (Set.Icc 0 1) z.1) (Set.Icc 0 1 ×ˢ Set.Icc a b)`. -/
lemma exponential_joint_regular (F Ft : ℝ × ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hF : ContinuousOn F ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc a b))
    (hFt : ContinuousOn Ft ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc a b))
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc a b,
      HasDerivWithinAt (fun v => F (v,y)) (Ft (t,y)) (Set.Icc 0 1) t)
    (γ : ℝ → ℝ) (hγ : ContDiffOn ℝ 1 γ (Set.Icc (0 : ℝ) 1))
    (hBand : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Set.Ioo a b) :
    ContinuousOn (fun z : ℝ × ℝ => Real.exp (∫ u in γ z.1..z.2, F (z.1,u)))
      ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc a b) ∧
    ContinuousOn (fun z : ℝ × ℝ => F z*Real.exp (∫ u in γ z.1..z.2, F (z.1,u)))
      ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc a b) ∧
    ContinuousOn (fun z : ℝ × ℝ => derivWithin
      (fun v => Real.exp (∫ u in γ v..z.2, F (v,u))) (Set.Icc 0 1) z.1)
      ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc a b) ∧
    ContinuousOn (fun z : ℝ × ℝ => derivWithin
      (fun v => F (v,z.2)*Real.exp (∫ u in γ v..z.2, F (v,u))) (Set.Icc 0 1) z.1)
      ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc a b) := by
  let S := Set.Icc (0 : ℝ) 1
  let T := S ×ˢ Set.Icc a b
  let gm := fun z : ℝ × ℝ => (z.1,γ z.1)
  have hgm : ContinuousOn gm T := continuous_fst.continuousOn.prodMk
    (hγ.continuousOn.comp continuous_fst.continuousOn (fun _ hz => hz.1))
  have hm : Set.MapsTo gm T T := fun z hz => ⟨hz.1,Set.Ioo_subset_Icc_self (hBand z.1 hz.1)⟩
  let H := fun (G : ℝ × ℝ → ℝ) (z : ℝ × ℝ) => ∫ u in a..z.2, G (z.1,u)
  have hH := prefix_joint_continuous F a b hab.le hF
  have hHt := prefix_joint_continuous Ft a b hab.le hFt
  let J := fun z => H F z-H F (gm z)
  let Jt := fun z => H Ft z-H Ft (gm z)-F (gm z)*derivWithin γ S z.1
  have hJ : ContinuousOn J T := hH.sub (hH.comp hgm hm)
  have hγPrime : ContinuousOn (fun z : ℝ × ℝ => derivWithin γ S z.1) T :=
    ((contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mp hγ).2.comp
      continuous_fst.continuousOn (fun _ hz => hz.1)
  have hJt : ContinuousOn Jt T := (hHt.sub (hHt.comp hgm hm)).sub ((hF.comp hgm hm).mul hγPrime)
  have hExp : ContinuousOn (fun z => Real.exp (J z)) T := Real.continuous_exp.comp_continuousOn hJ
  have hEq (G : ℝ × ℝ → ℝ) (hG : ContinuousOn G T) (z : ℝ × ℝ) (hz : z ∈ T) :
      (∫ u in γ z.1..z.2, G (z.1,u)) = H G z-H G (gm z) := by
    have hc : ContinuousOn (fun u => G (z.1,u)) (Set.Icc a b) :=
      hG.comp (continuous_const.prodMk continuous_id).continuousOn (fun u hu => ⟨hz.1,hu⟩)
    have hi (v : ℝ) (hv : v ∈ Set.Icc a b) : IntervalIntegrable (fun u => G (z.1,u)) volume a v :=
      (hc.mono (Set.Icc_subset_Icc le_rfl hv.2)).intervalIntegrable_of_Icc hv.1
    exact (intervalIntegral.integral_interval_sub_left (hi z.2 hz.2)
      (hi (γ z.1) (Set.Ioo_subset_Icc_self (hBand z.1 hz.1)))).symm
  refine ⟨hExp.congr (fun z hz => by rw [hEq F hF z hz]),
    (hF.mul hExp).congr (fun z hz => by rw [hEq F hF z hz]; rfl),?_,?_⟩
  · apply (hExp.mul hJt).congr
    intro z hz
    have hd := (exponential_interval_regular F Ft a b hab hF hFt hD γ hγ hBand z.2 hz.2).2.2 z.1 hz.1
    change derivWithin (fun v => Real.exp (∫ u in γ v..z.2, F (v,u))) (Set.Icc 0 1) z.1 = Real.exp (J z)*Jt z
    rw [hd.1.derivWithin (uniqueDiffOn_Icc_zero_one z.1 hz.1)]
    dsimp only
    rw [hEq F hF z hz,hEq Ft hFt z hz]
  · apply ((hFt.add (hF.mul hJt)).mul hExp).congr
    intro z hz
    have hd := (exponential_interval_regular F Ft a b hab hF hFt hD γ hγ hBand z.2 hz.2).2.2 z.1 hz.1
    change derivWithin (fun v => F (v,z.2)*Real.exp (∫ u in γ v..z.2, F (v,u))) (Set.Icc 0 1) z.1 =
      (Ft z+F z*Jt z)*Real.exp (J z)
    rw [hd.2.derivWithin (uniqueDiffOn_Icc_zero_one z.1 hz.1)]
    dsimp only
    rw [hEq F hF z hz,hEq Ft hFt z hz]
/-- Assume [the quantitative bound `L < U`](hyp:hLU), and [membership or inclusion `a ∈ Set.Icc L U`](hyp:ha), and [the order of continuous differentiability specified by `ContDiffOn ℝ 2 g (Set.Icc L U)`](hyp:hg), and [membership or inclusion `y ∈ Set.Ioo L U`](hyp:hy). Then [Writing D(y)=exp(∫ from a to y of g), the first derivative of gD is (g′+g²)D and its second derivative is (g″+3gg′+g³)D at y](goal).

The conclusion in notation is `have D := fun v => Real.exp (∫ (u : ℝ) in a..v, g u); deriv (fun v => g v * D v) y = (deriv g y + g y ^ 2) * D y ∧ deriv (deriv fun v => g v * D v) y = (deriv (deriv g) y + 3 * g y * deriv g y + g y ^ 3) * D y`. -/
lemma exponential_product_outcome_derivatives (g : ℝ → ℝ) (a L U : ℝ) (hLU : L < U)
    (ha : a ∈ Set.Icc L U) (hg : ContDiffOn ℝ 2 g (Set.Icc L U))
    (y : ℝ) (hy : y ∈ Set.Ioo L U) :
    let D := fun v => Real.exp (∫ u in a..v, g u)
    deriv (fun v => g v*D v) y = (deriv g y+(g y)^2)*D y ∧
    deriv (deriv (fun v => g v*D v)) y =
      (deriv (deriv g) y+3*g y*deriv g y+(g y)^3)*D y := by
  let D := fun v => Real.exp (∫ u in a..v, g u)
  have hGD (v : ℝ) (hv : v ∈ Set.Ioo L U) : HasDerivAt g (deriv g v) v :=
    (((hg.differentiableOn (by norm_num)) v (Set.Ioo_subset_Icc_self hv)).differentiableAt
      (Icc_mem_nhds hv.1 hv.2)).hasDerivAt
  have hDD (v : ℝ) (hv : v ∈ Set.Ioo L U) : HasDerivAt D (g v*D v) v :=
    (UnivariateInvariantComponents.exp_primitive_within g a L U hLU ha hg.continuousOn v
      (Set.Ioo_subset_Icc_self hv)).hasDerivAt (Icc_mem_nhds hv.1 hv.2)
  have hδD (v : ℝ) (hv : v ∈ Set.Ioo L U) :
      HasDerivAt (fun v => g v*D v) ((deriv g v+(g v)^2)*D v) v := by
    convert (hGD v hv).mul (hDD v hv) using 1 <;> first | rfl | ring
  have hGp : ContDiffOn ℝ 1 (deriv g) (Set.Ioo L U) :=
    (hg.mono Set.Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hGpD := (((hGp.differentiableOn (by norm_num)) y hy).differentiableAt (Ioo_mem_nhds hy.1 hy.2)).hasDerivAt
  have hSecond : HasDerivAt (fun v => (deriv g v+g v*g v)*D v)
      ((deriv (deriv g) y+3*g y*deriv g y+(g y)^3)*D y) y := by
    convert (hGpD.add ((hGD y hy).mul (hGD y hy))).mul (hDD y hy) using 1 <;> first | rfl | (simp only [Pi.add_apply,Pi.mul_apply]; ring)
  have hEq : deriv (fun v => g v*D v) =ᶠ[𝓝 y] (fun v => (deriv g v+g v*g v)*D v) := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with v hv
    simpa only [pow_two] using (hδD v hv).deriv
  exact ⟨(hδD y hy).deriv,hEq.deriv_eq.trans hSecond.deriv⟩
/-- Assume [nonnegativity `0 ≤ K`](hyp:hK), and [nonnegativity `0 ≤ K1`](hyp:hK1), and [nonnegativity `0 ≤ K2`](hyp:hK2), and [nonnegativity `0 ≤ E`](hyp:_hE), and [the quantitative bound `|g| ≤ K`](hyp:hg), and [the quantitative bound `|g1| ≤ K1`](hyp:hg1), and [the quantitative bound `|g2| ≤ K2`](hyp:hg2), and [the quantitative bound `|D| ≤ E`](hyp:hD). Then [The displayed second and third exponential-product coefficients are bounded by (K1+K²)E and (K2+3KK1+K³)E respectively](goal).

The conclusion in notation is `|(g1 + g ^ 2) * D| ≤ (K1 + K ^ 2) * E ∧ |(g2 + 3 * g * g1 + g ^ 3) * D| ≤ (K2 + 3 * K * K1 + K ^ 3) * E`. -/
lemma exponential_product_outcome_bounds (g g1 g2 D K K1 K2 E : ℝ)
    (hK : 0 ≤ K) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (_hE : 0 ≤ E)
    (hg : |g| ≤ K) (hg1 : |g1| ≤ K1) (hg2 : |g2| ≤ K2) (hD : |D| ≤ E) :
    |(g1+g^2)*D| ≤ (K1+K^2)*E ∧
    |(g2+3*g*g1+g^3)*D| ≤ (K2+3*K*K1+K^3)*E := by
  have hSquare : |g|^2 ≤ K^2 := by nlinarith [abs_nonneg g]
  have hCube : |g|^3 ≤ K^3 := by
    calc
      |g|^3 = |g|^2*|g| := by ring
      _ ≤ K^2*K := mul_le_mul hSquare hg (abs_nonneg _) (sq_nonneg _)
      _ = K^3 := by ring
  constructor
  · rw [abs_mul]
    have hTerm : |g1+g^2| ≤ K1+K^2 :=
      (abs_add_le _ _).trans (add_le_add hg1 (by simpa only [abs_pow] using hSquare))
    exact mul_le_mul hTerm hD (abs_nonneg _) (by positivity)
  · rw [abs_mul]
    have hMiddle : |3*g*g1| ≤ 3*K*K1 := by
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hg (by norm_num)) hg1 (abs_nonneg _) (by positivity)
    have hTerm : |g2+3*g*g1+g^3| ≤ K2+3*K*K1+K^3 :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hg2 hMiddle))
        (by simpa only [abs_pow] using hCube))
    exact mul_le_mul hTerm hD (abs_nonneg _) (by positivity)
/-- Assume [the numerical bounds `0 < q ∧ q < 1`](hyp:hq); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p`)](hyp:hp); [the EQD density differentiability requirements (`Assumptions.EqdDensityDifferentiability p`)](hyp:hc); [the EQD density lower and upper bounds (`Assumptions.EqdDensityBounds μX p l u`)](hyp:hb); [the EQD density derivative bounds (`Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂`)](hyp:hd); [existence, continuity, and bounds of the EQD mixed density derivatives (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hmixed). Then [Two nonnegative constants uniformly bound the first and second outcome derivatives of the anchor normalized alpha-invariant delta function on every physical fibre](goal).

In notation: `have pa := eqdAnchorDensity μX P l u CX CY₁ CY₂; ∃ C Cd, 0 ≤ C ∧ 0 ≤ Cd ∧ ∀ (x : X), ∀ t ∈ Set.Icc 0 1, ∀ y ∈ Set.Ioo 0 1, have d := (Definitions.AlphaInvariantDelta (fun v => pa ((x, t), v) / eqdMarginal pa (x, t)) (eqdQuantileRaw pa q (x, t))).2; |deriv d y| ≤ C ∧ |deriv (deriv d) y| ≤ Cd`. -/
lemma anchor_delta_outcome_uniform_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∃ C Cd : ℝ, 0 ≤ C ∧ 0 ≤ Cd ∧ ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      let d := (Definitions.AlphaInvariantDelta (fun v => pa ((x,t),v)/eqdMarginal pa (x,t))
        (eqdQuantileRaw pa q (x,t))).2
      |deriv d y| ≤ C ∧ |deriv (deriv d) y| ≤ Cd := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨K1,K2,hK1,hK2,hY⟩ := EqdLambdaBoundsComponents.anchor_lambda_outcome_uniform_bounds
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  have hZero := EqdInvariantBoundsComponents.normalized_anchor_formula_bounds
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  let K := (CY₁/l)/(l/u)
  have hK : 0 ≤ K := hZero.1
  let C := (K1+K^2)*Real.exp K
  let Cd := (K2+3*K*K1+K^3)*Real.exp K
  obtain ⟨r,hr,_hsmall,hBand⟩ := EqdInvariantMeasurableComponents.anchor_quantile_common_band
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  refine ⟨C,Cd,by dsimp only [C]; positivity,by dsimp only [Cd]; positivity,?_⟩
  intro x t ht y hy
  let f := fun v => pa ((x,t),v)/eqdMarginal pa (x,t)
  let a := eqdQuantileRaw pa q (x,t)
  let g := Definitions.AlphaInvariantLambda f a
  have ha : a ∈ Set.Ioo (0 : ℝ) 1 := by
    have hh := hBand x t ht
    constructor <;> linarith [hh.1,hh.2]
  have hN := EqdInvariantMeasurableComponents.normalized_anchor_sections
    μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed x t ht
  let L := min a y/2
  let U := (1+max a y)/2
  have hMin : 0 < min a y := lt_min ha.1 hy.1
  have hMax : max a y < 1 := max_lt ha.2 hy.2
  have hL0 : 0 < L := by dsimp only [L]; positivity
  have hU1 : U < 1 := by dsimp only [U]; linarith
  have hLa : L < a := by dsimp only [L]; linarith [min_le_left a y]
  have hLy : L < y := by dsimp only [L]; linarith [min_le_right a y]
  have haU : a < U := by dsimp only [U]; linarith [le_max_left a y]
  have hyU : y < U := by dsimp only [U]; linarith [le_max_right a y]
  have hg : ContDiffOn ℝ 2 g (Set.Icc L U) :=
    UnivariateAverageComponents.removable_ratio_C2 f a L U (l/u) hN.2.1
      (div_pos hb.1 hb.2.1) hN.2.2 hL0 hLa haU hU1
  have hReg := exponential_product_outcome_derivatives g a L U (hLa.trans haU) ⟨hLa.le,haU.le⟩ hg y ⟨hLy,hyU⟩
  have hVal := hZero.2 x t ht y (Set.Ioo_subset_Icc_self hy)
  have hDer := hY x t ht y hy
  change |deriv (fun v => g v*Real.exp (∫ u in a..v, g u)) y| ≤ C ∧
    |deriv (deriv (fun v => g v*Real.exp (∫ u in a..v, g u))) y| ≤ Cd
  rw [hReg.1,hReg.2]
  exact exponential_product_outcome_bounds _ _ _ _ K K1 K2 (Real.exp K) hK hK1 hK2 (Real.exp_pos K).le
    hVal.1 hDer.1 hDer.2 hVal.2.1
end Papers.GeneralFunctional.EqdExponentialComponents
