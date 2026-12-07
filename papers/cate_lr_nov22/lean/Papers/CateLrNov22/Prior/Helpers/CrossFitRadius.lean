module
public import Papers.CateLrNov22.Prior.Helpers.SpectralComplexity
public import Papers.CateLrNov22.Prior.Helpers.FoldWeights

/-! Calibration of the actual spectral confidence radius for balanced folds.
The scalar enlargement argument is adapted from the preserved CriticalRadius
proof. The zero spectrum is treated directly, without a positive-mode premise.
-/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped BigOperators

namespace ScalarCriticalRadius
variable {ι : Type*}

/-- For [nonnegative spectral values](hyp:hlam) with [finite sum](hyp:hs),
if [r is positive](hyp:hr) and [s is at least r](hyp:hrs), then [the spectral sum
of the minimum of the squared radius and four times R squared times each spectral
value, divided by the squared radius, is no larger at s than at r](goal). -/
theorem cutoff_ratio_antitone (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hs : Summable lam)
    (R : ℝ) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    cutoffSum lam R s / s ^ 2 ≤ cutoffSum lam R r / r ^ 2 := by
  have hspos : 0 < s := hr.trans_le hrs
  have hsq : r ^ 2 ≤ s ^ 2 := (sq_le_sq₀ hr.le hspos.le).mpr hrs
  change (∑' i, min (s ^ 2) (4 * R ^ 2 * lam i)) / s ^ 2 ≤
    (∑' i, min (r ^ 2) (4 * R ^ 2 * lam i)) / r ^ 2
  rw [← tsum_div_const, ← tsum_div_const]
  apply Summable.tsum_le_tsum _
    ((cutoff_summable lam hlam hs R s).div_const (s ^ 2))
    ((cutoff_summable lam hlam hs R r).div_const (r ^ 2))
  intro i
  rw [← min_div_div_right (sq_nonneg s), ← min_div_div_right (sq_nonneg r),
    div_self (sq_pos_of_pos hspos).ne', div_self (sq_pos_of_pos hr).ne']
  exact min_le_min_left 1
    (div_le_div_of_nonneg_left (mul_nonneg (by positivity) (hlam i))
      (sq_pos_of_pos hr) hsq)


/-- If [r is positive](hyp:hr), then [the spectral complexity profile divided by r
equals C₀ times the square root of the spectral cutoff sum divided by n and by
r squared](goal). -/
theorem profile_div_radius (lam : ι → ℝ) (R C₀ : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    profile lam R C₀ n r / r =
      C₀ * Real.sqrt ((n : ℝ)⁻¹ * (cutoffSum lam R r / r ^ 2)) := by
  have he : Real.sqrt (((n : ℝ)⁻¹ * cutoffSum lam R r) / r ^ 2) =
      Real.sqrt ((n : ℝ)⁻¹ * cutoffSum lam R r) / r := by
    rw [Real.sqrt_div' _ (sq_nonneg r), Real.sqrt_sq hr.le]
  change (C₀ * Real.sqrt ((n : ℝ)⁻¹ * cutoffSum lam R r)) / r = _
  rw [mul_div_assoc, ← he]
  congr 2
  ring


/-- For [nonnegative spectral values](hyp:hlam) with [finite sum](hyp:hs) and
[nonnegative profile multiplier C₀](hyp:hC), if [r is positive](hyp:hr) and
[s is at least r](hyp:hrs), then [the spectral complexity profile divided by its
radius is no larger at s than at r](goal). -/
theorem profile_div_radius_antitone (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hs : Summable lam)
    (R C₀ : ℝ) (hC : 0 ≤ C₀) (n : ℕ) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    profile lam R C₀ n s / s ≤ profile lam R C₀ n r / r := by
  rw [profile_div_radius lam R C₀ n (hr.trans_le hrs), profile_div_radius lam R C₀ n hr]
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.sqrt_le_sqrt
  exact mul_le_mul_of_nonneg_left (cutoff_ratio_antitone lam hlam hs R hr hrs) (by positivity)


/-- For [nonnegative spectral values](hyp:hlam) with [finite sum](hyp:hs) and
[nonnegative profile multiplier C₀](hyp:hC), if [r is positive and its spectral
complexity profile is at most r squared](hyp:hr) and [s is at least r](hyp:hrs),
then [s is positive and its spectral complexity profile is at most s squared](goal). -/
theorem admissible_mono (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hs : Summable lam)
    (R C₀ : ℝ) (hC : 0 ≤ C₀) (n : ℕ) {r s : ℝ}
    (hr : r ∈ admissible lam R C₀ n) (hrs : r ≤ s) : s ∈ admissible lam R C₀ n := by
  have hspos := hr.1.trans_le hrs
  refine ⟨hspos, ?_⟩
  have hdiv : profile lam R C₀ n r / r ≤ r :=
    (div_le_iff₀ hr.1).mpr (by simpa only [pow_two] using hr.2)
  have hdivs := (profile_div_radius_antitone lam hlam hs R C₀ hC n hr.1 hrs).trans (hdiv.trans hrs)
  simpa only [pow_two] using (div_le_iff₀ hspos).mp hdivs


end ScalarCriticalRadius

/-- For [nonnegative spectral values](hyp:hlambda) with [finite sum](hyp:hsum),
[positive ball radius R](hyp:hR), [positive multiplier C0](hyp:hC0), and
[positive sample size n](hyp:hn), if [rho is positive](hyp:_hrho) and
[at least the infimum critical radius](hyp:hle), then [C0 times the square root
of the spectral cutoff sum at rho divided by n is at most rho squared](goal). -/
lemma critical_radius_enlargement (lambda : ℕ → ℝ)
    (hlambda : ∀ j, 0 ≤ lambda j) (hsum : Summable lambda)
    (R C0 : ℝ) (hR : 0 < R) (hC0 : 0 < C0)
    (L n : ℕ) (hn : 0 < n) (delta rho : ℝ) (_hrho : 0 < rho)
    (hle : (critical_radius lambda R C0 L n delta).1 ≤ rho) :
    C0*Real.sqrt ((∑' j, min (rho^2) (4*R^2*lambda j))/(n : ℝ)) ≤ rho^2 := by
  by_cases hpos : ∃ j, 0 < lambda j
  · obtain ⟨r, hr⟩ := ScalarCriticalRadius.exists_least_positive_radius
      lambda hlambda hsum R C0 hR hC0 n hn hpos
    have heq : (critical_radius lambda R C0 L n delta).1 = r := by
      change Causalean.Stat.Concentration.criticalRadius _ = r
      rw [Causalean.Stat.Concentration.criticalRadius]
      simpa only [ScalarCriticalRadius.admissible, ScalarCriticalRadius.profile,
        ScalarCriticalRadius.cutoffSum, div_eq_mul_inv, mul_comm] using hr.csInf_eq
    have hlarge := ScalarCriticalRadius.admissible_mono lambda hlambda hsum
      R C0 hC0.le n hr.1 (heq ▸ hle)
    simpa only [ScalarCriticalRadius.admissible, ScalarCriticalRadius.profile,
      ScalarCriticalRadius.cutoffSum, div_eq_mul_inv, mul_comm] using hlarge.2
  · have hz (j : ℕ) : lambda j = 0 :=
      le_antisymm (le_of_not_gt (fun hj => hpos ⟨j, hj⟩)) (hlambda j)
    simp only [hz, mul_zero, min_eq_right (sq_nonneg rho), tsum_zero,
      zero_div, Real.sqrt_zero, mul_zero]
    exact sq_nonneg rho

/-- With [positive multiplier C0](hyp:hC0), [a positive number L of folds](hyp:hL),
[positive sample size n](hyp:hn), and [delta positive](hyp:hd) and [less than
one](hyp:hd1), [the confidence-adjusted radius is positive, is at least the
infimum critical radius, and has square at least C0 times the logarithm of
eight L divided by delta, divided by n](goal). -/
lemma critical_radius_confidence_budget (lambda : ℕ → ℝ) (R C0 : ℝ)
    (hC0 : 0 < C0) (L n : ℕ) (hL : 0 < L) (hn : 0 < n)
    (delta : ℝ) (hd : 0 < delta) (hd1 : delta < 1) :
    let rho := (critical_radius lambda R C0 L n delta).2
    0 < rho ∧ (critical_radius lambda R C0 L n delta).1 ≤ rho ∧
      C0*Real.log (8*(L : ℝ)/delta)/(n : ℝ) ≤ rho^2 := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 < Real.log (8*(L : ℝ)/delta) :=
    Real.log_pos ((lt_div_iff₀ hd).mpr (by nlinarith))
  have hbudget : 0 < C0*Real.log (8*(L : ℝ)/delta)/(n : ℝ) :=
    div_pos (mul_pos hC0 hlog) hnR
  have hbase := Causalean.Stat.Concentration.criticalRadius_nonneg
    (fun r => C0*Real.sqrt ((∑' j, min (r^2) (4*R^2*lambda j))/(n : ℝ)))
  change 0 < _ + Real.sqrt _ ∧ _ ≤ _ + Real.sqrt _ ∧ _ ≤ (_ + Real.sqrt _)^2
  refine ⟨add_pos_of_nonneg_of_pos hbase (Real.sqrt_pos.mpr hbudget),
    le_add_of_nonneg_right (Real.sqrt_nonneg _), ?_⟩
  have hsq := Real.sq_sqrt hbudget.le
  nlinarith [mul_nonneg hbase (Real.sqrt_nonneg
    (C0*Real.log (8*(L : ℝ)/delta)/(n : ℝ))), sq_nonneg
    (Causalean.Stat.Concentration.criticalRadius
      (fun r => C0*Real.sqrt ((∑' j, min (r^2) (4*R^2*lambda j))/(n : ℝ))))]

/-- If [the folds form a balanced partition](hyp:hfold), [the sample size is at
least twice the number L of folds](hyp:hn), and [S is nonnegative](hyp:hS), then
[the square root of S divided by any fold's size is at most the square root of
two L times the square root of S divided by the full sample size](goal). -/
lemma balancedFold_sqrt_budget {n L : ℕ} (fold : Fin L → Finset (Fin n))
    (hfold : balancedFolds fold) (hn : 2*L ≤ n) (k : Fin L)
    (S : ℝ) (hS : 0 ≤ S) :
    Real.sqrt (S/((fold k).card : ℝ)) ≤
      Real.sqrt (2*(L : ℝ))*Real.sqrt (S/(n : ℝ)) := by
  have hL : 0 < (L : ℝ) := by exact_mod_cast (by have := hfold.1; omega : 0 < L)
  have hnR : 0 < (n : ℝ) := by
    exact_mod_cast (by have := hfold.1; omega : 0 < n)
  have hsize := balancedFolds_card_lower fold hfold hn k
  have hm : 0 < ((fold k).card : ℝ) := (div_pos hnR (by positivity)).trans_le hsize
  have hi : 1/((fold k).card : ℝ) ≤ (2*(L : ℝ))/(n : ℝ) := by
    apply (div_le_div_iff₀ hm hnR).mpr
    have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 2*L)).mp hsize
    nlinarith
  calc
    _ ≤ Real.sqrt ((2*(L : ℝ))*(S/(n : ℝ))) := by
      apply Real.sqrt_le_sqrt
      convert mul_le_mul_of_nonneg_right hi hS using 1 <;> first | rfl | ring
    _ = _ := Real.sqrt_mul (by positivity) _

/-- Assume [the RKHS is separable with continuous kernel and square-root diagonal
supremum kappa](hyp:hk), [R is positive](hyp:hR), [C0 is positive](hyp:hC0),
and [cAB and CAB are nonnegative](hyp:hcAB,hCAB). If [the folds form a balanced
partition](hyp:hfold), [n is at least twice their number L](hyp:hn),
[the square root of four L is at most cAB times C0](hyp:hlocal),
[two L times CAB is at most C0](hyp:hconf), and [delta is positive](hyp:hd)
and [less than one](hyp:hd1), then [the confidence-adjusted spectral radius is
positive and, for every specified Mercer ordering, ball center, and fold, bounds
the localized Rademacher average of the shifted RKHS ball by cAB times its square
and bounds CAB times the logarithm of eight L divided by delta, divided by the
fold size, by its square](goal). -/
lemma master_fold_radius_conditions {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Cube d) ℝ]
    (kappa R C0 cAB CAB : ℝ) (hk : assumption_rkhs_setup H kappa)
    (hR : 0 < R) (hC0 : 0 < C0) (hcAB : 0 ≤ cAB) (hCAB : 0 ≤ CAB)
    {n L : ℕ} (fold : Fin L → Finset (Fin n)) (hfold : balancedFolds fold)
    (hn : 2*L ≤ n)
    (hlocal : Real.sqrt (4*(L : ℝ)) ≤ cAB*C0)
    (hconf : 2*(L : ℝ)*CAB ≤ C0)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
    (center : rkhs_ball H R) (delta : ℝ) (hd : 0 < delta) (hd1 : delta < 1) (k : Fin L) :
    let rho := (critical_radius eigen.1.1 R C0 L n delta).2
    0 < rho ∧ assumption_local_loss_process_radii (cubeMeasure d)
      {f | ∃ theta : H, ‖theta‖ ≤ R ∧ f = fun x => theta x-center.element.1 x}
      cAB CAB rho (delta/(L : ℝ)) (fold k).card := by
  have hL : 0 < L := by have := hfold.1; omega
  have hn0 : 0 < n := by omega
  have hLR : 0 < (L : ℝ) := by exact_mod_cast hL
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hsize := balancedFolds_card_lower fold hfold hn k
  have hmR : 0 < ((fold k).card : ℝ) := (div_pos hnR (by positivity)).trans_le hsize
  have hm : 1 ≤ (fold k).card := by exact_mod_cast hmR
  let rho := (critical_radius eigen.1.1 R C0 L n delta).2
  have hbudget := critical_radius_confidence_budget eigen.1.1 R C0 hC0 L n hL hn0 delta hd hd1
  have hrho : 0 < rho := hbudget.1
  have hcriterion := critical_radius_enlargement eigen.1.1 eigen.2.1
    (spectral_eigenvalues_summable kappa hk eigen) R C0 hR hC0 L n hn0 delta rho
    hrho hbudget.2.1
  let S := ∑' j, min (rho^2) (4*R^2*eigen.1.1 j)
  have hS : 0 ≤ S := tsum_nonneg (fun j =>
    le_min (sq_nonneg _) (mul_nonneg (by positivity) (eigen.2.1 j)))
  refine ⟨hrho, ?_, ?_⟩
  · have hspectral := crit_spectral kappa R hk eigen hR eigen.2.2.2.2.2.2.1
      center rho hrho (fold k).card hm
    have hfoldscale := balancedFold_sqrt_budget fold hfold hn k S hS
    have hscale : Real.sqrt 2*Real.sqrt (2*(L : ℝ)) = Real.sqrt (4*(L : ℝ)) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    have hcoef : Real.sqrt (4*(L : ℝ))*Real.sqrt (S/(n : ℝ)) ≤ cAB*rho^2 := by
      calc
        _ ≤ (cAB*C0)*Real.sqrt (S/(n : ℝ)) :=
          mul_le_mul_of_nonneg_right hlocal (Real.sqrt_nonneg _)
        _ = cAB*(C0*Real.sqrt (S/(n : ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hcriterion hcAB
    apply hspectral.trans
    change Real.sqrt 2*Real.sqrt (S/((fold k).card : ℝ)) ≤ _
    calc
      _ ≤ Real.sqrt 2*(Real.sqrt (2*(L : ℝ))*Real.sqrt (S/(n : ℝ))) :=
        mul_le_mul_of_nonneg_left hfoldscale (Real.sqrt_nonneg _)
      _ = Real.sqrt (4*(L : ℝ))*Real.sqrt (S/(n : ℝ)) := by rw [← mul_assoc, hscale]
      _ ≤ _ := hcoef
  · have hlog : 0 ≤ Real.log (8*(L : ℝ)/delta) := by
      apply Real.log_nonneg
      apply (le_div_iff₀ hd).mpr
      have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
      nlinarith
    have hi : 1/((fold k).card : ℝ) ≤ (2*(L : ℝ))/(n : ℝ) := by
      apply (div_le_div_iff₀ hmR hnR).mpr
      have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 2*L)).mp hsize
      nlinarith
    have heq : 8/(delta/(L : ℝ)) = 8*(L : ℝ)/delta := by
      field_simp
    rw [heq]
    calc
      _ ≤ (2*(L : ℝ)*CAB)*(Real.log (8*(L : ℝ)/delta)/(n : ℝ)) := by
        convert mul_le_mul_of_nonneg_left hi (mul_nonneg hCAB hlog) using 1 <;> first | rfl | ring
      _ ≤ C0*(Real.log (8*(L : ℝ)/delta)/(n : ℝ)) :=
        mul_le_mul_of_nonneg_right hconf (div_nonneg hlog hnR.le)
      _ = C0*Real.log (8*(L : ℝ)/delta)/(n : ℝ) := by ring
      _ ≤ _ := hbudget.2.2

/-- If [cAB is positive](hyp:hcAB), then [there exists a positive C0 such that
the square root of four times the number L of folds is at most cAB times C0,
and two L times CAB is at most C0](goal). -/
lemma master_radius_constant (cAB CAB : ℝ) (hcAB : 0 < cAB) (L : ℕ) :
    ∃ C0 : ℝ, 0 < C0 ∧ Real.sqrt (4*(L : ℝ)) ≤ cAB*C0 ∧
      2*(L : ℝ)*CAB ≤ C0 := by
  let C0 := max 1 (max (Real.sqrt (4*(L : ℝ))/cAB) (2*(L : ℝ)*CAB))
  have hone : 1 ≤ C0 := le_max_left _ _
  have hlocal : Real.sqrt (4*(L : ℝ))/cAB ≤ C0 :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hconf : 2*(L : ℝ)*CAB ≤ C0 :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C0, lt_of_lt_of_le zero_lt_one hone, ?_, hconf⟩
  simpa only [mul_comm] using (div_le_iff₀ hcAB).mp hlocal

/-- If [the ball radius R is positive](hyp:hR), [cAB is positive](hyp:hcAB), and
[CAB is nonnegative](hyp:hCAB), then [there exists a positive C0 such that, for
every RKHS satisfying the kernel assumptions, every ordered Mercer system and
ball center, every balanced L-fold partition with sample size at least two L,
and every confidence error strictly between zero and one, the confidence-adjusted
spectral radius is positive and satisfies both the localized Rademacher bound
with coefficient cAB and the squared confidence budget with coefficient CAB at
the fold size and error delta divided by L](goal). -/
lemma master_calibrated_fold_radii (R cAB CAB : ℝ) (hR : 0 < R)
    (hcAB : 0 < cAB) (hCAB : 0 ≤ CAB) (L : ℕ) :
    ∃ C0 : ℝ, 0 < C0 ∧
    ∀ (d : ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ] (kappa : ℝ),
      assumption_rkhs_setup H kappa →
    ∀ (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
      (center : rkhs_ball H R) (n : ℕ) (fold : Fin L → Finset (Fin n)),
      balancedFolds fold → 2*L ≤ n →
    ∀ delta : ℝ, 0 < delta → delta < 1 → ∀ k : Fin L,
      let rho := (critical_radius eigen.1.1 R C0 L n delta).2
      0 < rho ∧ assumption_local_loss_process_radii (cubeMeasure d)
        {f | ∃ theta : H, ‖theta‖ ≤ R ∧ f = fun x => theta x-center.element.1 x}
        cAB CAB rho (delta/(L : ℝ)) (fold k).card := by
  obtain ⟨C0, hC0, hlocal, hconf⟩ := master_radius_constant cAB CAB hcAB L
  refine ⟨C0, hC0, ?_⟩
  intro d H _ _ _ _ kappa hk eigen center n fold hfold hn delta hd hd1 k
  exact master_fold_radius_conditions kappa R C0 cAB CAB hk hR hC0 hcAB.le hCAB
    fold hfold hn hlocal hconf eigen center delta hd hd1 k

end Papers.CateLrNov22.Prior
