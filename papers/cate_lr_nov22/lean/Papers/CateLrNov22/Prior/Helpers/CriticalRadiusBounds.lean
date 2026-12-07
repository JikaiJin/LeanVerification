module
public import Papers.CateLrNov22.Prior.Helpers.ProcessDefinitions
public import Papers.CateLrNov22.Prior.Helpers.KernelCases
public import Papers.CateLrNov22.Prior.Helpers.SpectralComplexity
public import Papers.CateLrNov22.Prior.Helpers.ScalarCriticalRadius
public import Papers.CateLrNov22.Prior.Helpers.PolynomialCriticalRadius
public import Papers.CateLrNov22.Prior.Helpers.GaussianCriticalRadius
public import Papers.CateLrNov22.Prior.Helpers.MercerIsometry
public import Papers.CateLrNov22.Prior.T19
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal
variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
/-- If [the dimension is at least one](hyp:hd), [the integer cutoff is at least
one](hyp:hJ), and [the decay constant is positive](hyp:hc), [the Gaussian
spectral-tail integral above the cutoff equals the integral after the change of
variable $y=u^d$, with lower limit $J^{1/d}$ and Jacobian $d u^{d-1}$](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma gaussian_tail_substitution (hd : 1 ≤ d) (J : ℕ) (hJ : 1 ≤ J) (c : ℝ) (hc : 0 < c) :
    (∫ y in Set.Ioi (J : ℝ), Real.exp (-c*y^(1/(d : ℝ))*Real.log (Real.exp 1+y))) =
      (d : ℝ) * ∫ u in Set.Ioi ((J : ℝ)^(1/(d : ℝ))),
        u^((d : ℝ)-1)*Real.exp (-c*u*Real.log (Real.exp 1+u^d)) := by
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
  have hJnonneg : 0 ≤ (J : ℝ) := Nat.cast_nonneg J
  have hsub := integral_comp_rpow_Ioi_of_pos'
    (g := fun y : ℝ => Real.exp (-c*y^(1/(d : ℝ))*Real.log (Real.exp 1+y)))
    hdpos hJnonneg
  rw [one_div]
  calc
    _ = ∫ u in Set.Ioi ((J : ℝ)^((d : ℝ)⁻¹)),
        ((d : ℝ)*u^((d : ℝ)-1)) *
          Real.exp (-c*(u^(d : ℝ))^((d : ℝ)⁻¹)*Real.log (Real.exp 1+u^(d : ℝ))) := by
      simpa only [smul_eq_mul, one_div] using hsub.symm
    _ = ∫ u in Set.Ioi ((J : ℝ)^((d : ℝ)⁻¹)),
        (d : ℝ)*(u^((d : ℝ)-1)*Real.exp (-c*u*Real.log (Real.exp 1+u^d))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      have hu0 : 0 ≤ u := (Real.rpow_nonneg hJnonneg _).trans (le_of_lt hu)
      dsimp only
      rw [← Real.rpow_mul hu0, mul_inv_cancel₀ hdpos.ne', Real.rpow_one,
        Real.rpow_natCast]
      exact mul_assoc _ _ _
    _ = _ := integral_const_mul _ _
/-- For [a positive RKHS ball radius](hyp:hR), [a positive complexity
constant](hyp:hC0), [at least one fold](hyp:hL), [at least one
observation](hyp:hn), and [a confidence error strictly between zero and
one](hyp:hdelta,hdelta1), assume [the RKHS is separable with continuous kernel
and bounded square-root diagonal of supremum $\kappa$](hyp:hk) and [the RKHS
contains a nonzero function](hyp:hnonzero). Then [the spectral critical radius
is positive, satisfies the spectral fixed-point inequality, is no larger than
any other positive radius satisfying that inequality, and has a positive
confidence-inflated radius](goal). -/
lemma critical_radius_minimal (R C0 kappa : ℝ) (hR : 0 < R) (hC0 : 0 < C0)
    (L n : ℕ) (hL : 1 ≤ L) (hn : 1 ≤ n) (delta : ℝ) (hdelta : 0 < delta) (hdelta1 : delta < 1)
    (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data}) (hnonzero : ∃ f : H, f ≠ 0) :
    let data := mercer_system (cubeMeasure d) eigen
    let radius := (critical_radius data.1 R C0 L n delta).1
    0 < radius ∧ C0*Real.sqrt ((∑' j, min (radius^2) (4*R^2*data.1 j))/n) ≤ radius^2 ∧
    (∀ rho : ℝ, 0 < rho →
      C0*Real.sqrt ((∑' j, min (rho^2) (4*R^2*data.1 j))/n) ≤ rho^2 → radius ≤ rho) ∧
    0 < (critical_radius data.1 R C0 L n delta).2 := by
  have hpos : ∃ j, 0 < eigen.1.1 j := by
    by_contra h
    have hz (j : ℕ) : eigen.1.2 j = 0 := by
      apply (eigen.2.2.2.1 j).mp
      exact le_antisymm (le_of_not_gt (fun hj => h ⟨j, hj⟩)) (eigen.2.1 j)
    obtain ⟨f, hf⟩ := hnonzero
    have hexp := eigen.2.2.2.2.2.2.1 f
    simp only [hz, smul_zero] at hexp
    exact hf (hexp.unique hasSum_zero)
  have hs := spectral_eigenvalues_summable kappa hk eigen
  have hleast := ScalarCriticalRadius.exists_least_positive_radius
    eigen.1.1 eigen.2.1 hs R C0 hR hC0 n (by omega) hpos
  obtain ⟨r, hr⟩ := hleast
  have heq : Causalean.Stat.Concentration.criticalRadius
      (fun rho => C0*Real.sqrt ((∑' j, min (rho^2) (4*R^2*eigen.1.1 j))/(n : ℝ))) = r := by
    rw [Causalean.Stat.Concentration.criticalRadius]
    simpa only [ScalarCriticalRadius.admissible, ScalarCriticalRadius.profile,
      ScalarCriticalRadius.cutoffSum, div_eq_mul_inv, mul_comm] using hr.csInf_eq
  change 0 < (critical_radius eigen.1.1 R C0 L n delta).1 ∧ _
  simp only [mercer_system, critical_radius, heq]
  have hp : 0 < r := hr.1.1
  have hbound : C0*Real.sqrt ((∑' j, min (r^2) (4*R^2*eigen.1.1 j))/(n : ℝ)) ≤ r^2 := by
    simpa only [ScalarCriticalRadius.admissible, Set.mem_ofPred_eq,
      ScalarCriticalRadius.profile, ScalarCriticalRadius.cutoffSum, div_eq_mul_inv,
      mul_comm] using hr.1.2
  refine ⟨hp, hbound, ?_, add_pos_of_pos_of_nonneg hp (Real.sqrt_nonneg _)⟩
  intro rho hrho hineq
  apply hr.2
  refine ⟨hrho, ?_⟩
  simpa only [ScalarCriticalRadius.profile, ScalarCriticalRadius.cutoffSum,
    div_eq_mul_inv, mul_comm] using hineq

/-- Assume [a positive RKHS ball radius](hyp:hR), [a positive complexity
constant](hyp:hC0), [at least one fold](hyp:hL), [a separable RKHS with continuous
kernel and bounded square-root diagonal of supremum $\kappa$](hyp:hk),
[a nonzero function in the RKHS](hyp:hnonzero), and [Mercer eigenvalues bounded
by a positive constant times $(j+1)^{-1/p}$, with $0<p<1$](hyp:hcap).
Then [there are a positive constant and a sample-size threshold, independent of
confidence, above which the squared confidence radius is bounded by that constant
times $R^{2p/(1+p)}n^{-1/(1+p)}+\log(8L/\delta)/n$ for every confidence error
strictly between zero and one](goal). -/
lemma critical_radii_polynomial (R C0 kappa p CLambda : ℝ)
    (hR : 0 < R) (hC0 : 0 < C0) (L : ℕ) (hL : 1 ≤ L)
    (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
    (hnonzero : ∃ f : H, f ≠ 0) (hcap : capacityAt eigen.1.1 p CLambda) :
    assumption_pin_10 (fun n delta => (critical_radius eigen.1.1 R C0 L n delta).2)
      (fun n => R^(2*p/(1+p))*(n : ℝ)^(-1/(1+p))) L := by
  let A := (C0 * PolynomialCriticalRadius.cutoffConstant p CLambda)^(2/(1+p))
  have hA : 0 ≤ A := Real.rpow_nonneg
    (mul_pos hC0 (PolynomialCriticalRadius.cutoffConstant_pos p CLambda)).le _
  refine ⟨2*(A+C0), by positivity, 1, ?_⟩
  intro n hn0 hn delta hd hd1
  have hnpos : 0 < n := by omega
  have hmin := critical_radius_minimal R C0 kappa hR hC0 L n hL hn delta hd hd1
    hk eigen hnonzero
  let r := (critical_radius eigen.1.1 R C0 L n delta).1
  have hr : IsLeast (ScalarCriticalRadius.admissible eigen.1.1 R C0 n) r := by
    refine ⟨⟨hmin.1, ?_⟩, ?_⟩
    · simpa only [ScalarCriticalRadius.profile, ScalarCriticalRadius.cutoffSum,
        div_eq_mul_inv, mul_comm, mercer_system, r] using hmin.2.1
    · intro t ht
      apply hmin.2.2.1 t ht.1
      simpa only [ScalarCriticalRadius.profile, ScalarCriticalRadius.cutoffSum,
        div_eq_mul_inv, mul_comm, mercer_system] using ht.2
  have hlog : 0 ≤ Real.log (8*(L : ℝ)/delta) := by
    apply Real.log_nonneg
    apply (le_div_iff₀ hd).2
    have hLreal : (1 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  have hb := PolynomialCriticalRadius.confidence_radius_sq_le eigen.1.1 eigen.2.1
    (spectral_eigenvalues_summable kappa hk eigen) p CLambda R C0 n
    hcap.1 hcap.2.1 hcap.2.2.1.le hC0 hR hnpos
    (by simpa only [neg_div, one_div] using hcap.2.2.2) r hr
    (Real.log (8*(L : ℝ)/delta)) hlog
  change (r + Real.sqrt (C0*Real.log (8*(L : ℝ)/delta)/(n : ℝ)))^2 ≤ _
  have hT : 0 ≤ R^(2*p/(1+p))*(n : ℝ)^(-1/(1+p)) := by positivity
  have hQ : 0 ≤ Real.log (8*(L : ℝ)/delta)/(n : ℝ) :=
    div_nonneg hlog (Nat.cast_nonneg n)
  apply hb.trans
  change 2*A*R^(2*p/(1+p))*(n : ℝ)^(-(1/(1+p))) +
    2*C0*Real.log (8*(L : ℝ)/delta)/(n : ℝ) ≤ _
  have hcross := add_nonneg (mul_nonneg hC0.le hT) (mul_nonneg hA hQ)
  apply sub_nonneg.mp
  convert mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hcross using 1 <;>
    first | rfl | (simp only [neg_div]; ring)

/-- Assume [the dimension is at least one](hyp:hd), [the RKHS ball radius is
positive](hyp:hR), [the complexity constant is positive](hyp:hC0), [there is at
least one fold](hyp:hL), [the RKHS is separable with continuous kernel and bounded
square-root diagonal of supremum $\kappa$](hyp:hk), [the RKHS contains a
nonzero function](hyp:hnonzero), and [it is pointwise isometric to the Gaussian
RKHS with positive bandwidth](hyp:hgauss). Then [there are a positive constant
and a sample-size threshold, independent of confidence, above which the squared
confidence radius is bounded by that constant times the sum of the Gaussian rate
$\ell(nR^2)^d/n$ and $\log(8L/\delta)/n$, uniformly over
confidence errors strictly between zero and one](goal). -/
lemma critical_radii_gaussian (hd : 1 ≤ d) (R C0 kappa sigma : ℝ)
    (hR : 0 < R) (hC0 : 0 < C0) (L : ℕ) (hL : 1 ≤ L)
    (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
    (hnonzero : ∃ f : H, f ≠ 0)
    (hgauss : assumption_lr_minimax_gaussian_case d sigma (H := H)) :
    assumption_pin_10 (fun n delta => (critical_radius eigen.1.1 R C0 L n delta).2)
      (fun n => gauss_scale (n*R^2)^(d : ℝ)/n) L := by
  obtain ⟨hsigma, e, he⟩ := hgauss
  have heval : ∀ f x, (e f) x = f x := he
  let geigen : {data : (ℕ → ℝ) × (ℕ → GaussianH d sigma) //
      orderedMercer (cubeMeasure d) data} :=
    ⟨(eigen.1.1, fun j => e (eigen.1.2 j)),
      orderedMercer_isometry (cubeMeasure d) e heval eigen.1 eigen.2⟩
  have hs := spectral_eigenvalues_summable kappa hk eigen
  obtain ⟨Cs, cs, hCs, hcs, hupper⟩ := gaussian_mercer_upper d (by omega) sigma hsigma
  have hcap (j : ℕ) (hj : 1 ≤ j) : eigen.1.1 j ≤
      Cs * Real.exp (-cs * GaussianSpectralTail.indexGrowth d (j+1)) := by
    simpa only [geigen, GaussianSpectralTail.indexGrowth,
      GaussianSpectralCounting.indexRoot, mul_assoc, Nat.cast_add, Nat.cast_one] using hupper geigen j
  obtain ⟨B, hB, T, hT, hbudget⟩ := GaussianCriticalRadius.spectral_cutoff_budgets
    d (by omega) eigen.1.1 hs Cs cs hCs hcs hcap
  let D := GaussianCriticalRadius.quadraticConstant C0 B T
  have hD : 1 ≤ D := (GaussianCriticalRadius.quadraticConstant_bounds C0 B T hB.le hT.le).1
  obtain ⟨n0, hn0, hsize⟩ := GaussianCriticalRadius.exists_sample_threshold R hR
  refine ⟨2*D+2*C0, by positivity, n0, ?_⟩
  intro n hn0n hn delta hd0 hd1
  have hnpos : 0 < n := hn0.trans_le hn0n
  have hmin := critical_radius_minimal R C0 kappa hR hC0 L n hL hn delta hd0 hd1
    hk eigen hnonzero
  let r := (critical_radius eigen.1.1 R C0 L n delta).1
  have hr : IsLeast (ScalarCriticalRadius.admissible eigen.1.1 R C0 n) r := by
    refine ⟨⟨hmin.1, ?_⟩, ?_⟩
    · simpa only [ScalarCriticalRadius.profile, ScalarCriticalRadius.cutoffSum,
        div_eq_mul_inv, mul_comm, mercer_system, r] using hmin.2.1
    · intro t ht
      apply hmin.2.2.1 t ht.1
      simpa only [ScalarCriticalRadius.profile, ScalarCriticalRadius.cutoffSum,
        div_eq_mul_inv, mul_comm, mercer_system] using ht.2
  have hscale : 1 ≤ gauss_scale ((n : ℝ)*R^2)^d :=
    one_le_pow₀ (GaussianLogScale.one_le_ell (by positivity))
  have hb := GaussianCriticalRadius.least_radius_sq_le eigen.1.1 eigen.2.1 hs
    R C0 B T (gauss_scale ((n : ℝ)*R^2)^d) n hR hC0 hB.le hT.le hscale hnpos
    (hbudget _ (hsize n hn0n)) r hr
  have hlog : 0 ≤ Real.log (8*(L : ℝ)/delta) := by
    apply Real.log_nonneg
    apply (le_div_iff₀ hd0).2
    have hLreal : (1 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  have hc := GaussianCriticalRadius.confidence_bound r D C0
    (gauss_scale ((n : ℝ)*R^2)^d) (Real.log (8*(L : ℝ)/delta)) n
    (zero_le_one.trans hD) hC0.le (zero_le_one.trans hscale) hlog hnpos hb
  change (r + Real.sqrt (C0*Real.log (8*(L : ℝ)/delta)/(n : ℝ)))^2 ≤ _
  simpa only [Real.rpow_natCast] using hc

/-- Assume [the dimension is at least one](hyp:hd), [the RKHS ball radius is
positive](hyp:hR), [the complexity constant is positive](hyp:hC0), [there is at
least one fold](hyp:hL), [the RKHS is separable with continuous kernel and bounded
square-root diagonal of supremum $\kappa$](hyp:hk), and [the RKHS contains a
nonzero function](hyp:hnonzero). Then [polynomial eigenvalue decay gives a
squared confidence-radius bound of order
$R^{2p/(1+p)}n^{-1/(1+p)}+\log(8L/\delta)/n$, and a pointwise Gaussian RKHS
isometry gives the corresponding bound of order
$\ell(nR^2)^d/n+\log(8L/\delta)/n$; each bound has a
positive constant and a sample-size threshold uniform in confidence](goal). -/
lemma critical_radii (hd : 1 ≤ d) (R C0 kappa p CLambda sigma : ℝ)
    (hR : 0 < R) (hC0 : 0 < C0) (L : ℕ) (hL : 1 ≤ L)
    (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data}) (hnonzero : ∃ f : H, f ≠ 0)
    : let data := mercer_system (cubeMeasure d) eigen
    (capacityAt data.1 p CLambda →
      assumption_pin_10 (fun n delta => (critical_radius data.1 R C0 L n delta).2)
        (fun n => R^(2*p/(1+p))*(n : ℝ)^(-1/(1+p))) L) ∧
    (assumption_lr_minimax_gaussian_case d sigma (H := H) →
      assumption_pin_10 (fun n delta => (critical_radius data.1 R C0 L n delta).2)
        (fun n => gauss_scale (n*R^2)^(d : ℝ)/n) L) := by
  constructor
  · intro hcap
    exact critical_radii_polynomial R C0 kappa p CLambda hR hC0 L hL hk eigen hnonzero hcap
  · intro hgauss
    exact critical_radii_gaussian hd R C0 kappa sigma hR hC0 L hL hk eigen hnonzero hgauss

end Papers.CateLrNov22.Prior
