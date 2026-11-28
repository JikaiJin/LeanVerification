module
public import Papers.CateLrNov22.Prior.Helpers.GaussianSpectralUpper
public import Mathlib.Algebra.Order.Floor.Semiring

/-! Conversion of rectangular Gaussian feature ranks to one-based spectral decay.
The floor and logarithm comparison arguments are adapted from the preserved
GaussianSpectralCounting source; all spectral inputs below are proved locally.
-/

@[expose] public section

namespace Papers.CateLrNov22.Prior.GaussianSpectralCounting
open MeasureTheory Module StatLean.NonparametricStatistics
open scoped BigOperators
noncomputable section

/-- For [dimension d](hyp:d) and [index j](hyp:j), the [counting root](goal)
is j raised to the power 1/d. -/
def indexRoot (d j : ℕ) : ℝ := (j : ℝ) ^ (1 / (d : ℝ))

/-- [The counting root j^(1/d) is nonnegative for every dimension d and index j](goal). -/
theorem indexRoot_nonneg (d j : ℕ) : 0 ≤ indexRoot d j := by
  unfold indexRoot
  positivity

/-- If [the dimension d is positive](hyp:hd), [raising the counting root
j^(1/d) to the d-th power gives j](goal). -/
theorem indexRoot_pow (d : ℕ) (hd : 0 < d) (j : ℕ) : indexRoot d j ^ d = (j : ℝ) := by
  simpa only [indexRoot, one_div] using
    Real.rpow_inv_natCast_pow (x := (j : ℝ)) (n := d) (by positivity) (Nat.ne_of_gt hd)

/-- For [a real number u](hyp:u), the [finite-feature cutoff](goal) is the
natural-number floor of u/4. -/
def cutoff (u : ℝ) : ℕ := Nat.floor (u / 4)

/-- If [u is at least eight](hyp:hu), [the cutoff is at least u/8 and the
cutoff plus one is at most u/2](goal). -/
theorem cutoff_bounds (u : ℝ) (hu : 8 ≤ u) :
    u / 8 ≤ (cutoff u : ℝ) ∧ (cutoff u : ℝ) + 1 ≤ u / 2 := by
  have hfloor := Nat.floor_le (by linarith : 0 ≤ u / 4)
  have hlt := Nat.lt_floor_add_one (u / 4)
  change (cutoff u : ℝ) ≤ u / 4 at hfloor
  change u / 4 < (cutoff u : ℝ) + 1 at hlt
  constructor <;> nlinarith

/-- If [the dimension d is positive](hyp:hd) and [the counting root j^(1/d)
is at least eight](hyp:hu), [the retained-feature count, equal to the cutoff
plus one raised to the d-th power, is strictly less than j](goal). -/
theorem cutoff_rank_lt (d : ℕ) (hd : 0 < d) (j : ℕ) (hu : 8 ≤ indexRoot d j) :
    (cutoff (indexRoot d j) + 1) ^ d < j := by
  have hb := cutoff_bounds (indexRoot d j) hu
  have hlt : (cutoff (indexRoot d j) : ℝ) + 1 < indexRoot d j := by linarith
  have hp := pow_lt_pow_left₀ hlt (by positivity) (Nat.ne_of_gt hd)
  rw [indexRoot_pow d hd j] at hp
  exact_mod_cast hp

/-- For [dimension d](hyp:d), the [logarithmic comparison factor](goal) is
d + log(1 + 8^d). -/
def countFactor (d : ℕ) : ℝ := (d : ℝ) + Real.log (1 + (8 : ℝ) ^ d)

/-- If [the dimension d is positive](hyp:hd), [the comparison factor
d + log(1 + 8^d) is strictly positive](goal). -/
theorem countFactor_pos (d : ℕ) (hd : 0 < d) : 0 < countFactor d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hlog : 0 ≤ Real.log (1 + (8 : ℝ) ^ d) :=
    Real.log_nonneg (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 8) d])
  unfold countFactor
  linarith

/-- If [the dimension d is positive](hyp:hd) and [the counting root j^(1/d)
is at most eight times m](hyp:hcover), [log(e + j) is at most the
dimension-dependent comparison factor times log(e + m)](goal). -/
theorem log_index_le_cutoff (d : ℕ) (hd : 0 < d) (j m : ℕ)
    (hcover : indexRoot d j ≤ 8 * (m : ℝ)) :
    Real.log (Real.exp 1 + (j : ℝ)) ≤ countFactor d * Real.log (Real.exp 1 + (m : ℝ)) := by
  have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
  have hv1 : (1 : ℝ) ≤ Real.exp 1 + (m : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hjpow : (j : ℝ) ≤ (8 : ℝ) ^ d * (m : ℝ) ^ d := by
    calc
      _ = indexRoot d j ^ d := (indexRoot_pow d hd j).symm
      _ ≤ (8 * (m : ℝ)) ^ d := pow_le_pow_left₀ (indexRoot_nonneg d j) hcover d
      _ = _ := mul_pow _ _ _
  have hepow : Real.exp 1 ≤ (Real.exp 1 + (m : ℝ)) ^ d :=
    (le_add_of_nonneg_right (Nat.cast_nonneg m)).trans (le_self_pow₀ hv1 (Nat.ne_of_gt hd))
  have hmpow : (m : ℝ) ^ d ≤ (Real.exp 1 + (m : ℝ)) ^ d :=
    pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_pos 1]) d
  have hmul := mul_le_mul_of_nonneg_left hmpow (pow_nonneg (by norm_num : (0 : ℝ) ≤ 8) d)
  have htotal : Real.exp 1 + (j : ℝ) ≤
      (1 + (8 : ℝ) ^ d) * (Real.exp 1 + (m : ℝ)) ^ d := by nlinarith
  have hlog := Real.log_le_log (by positivity : 0 < Real.exp 1 + (j : ℝ)) htotal
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  have hL : 1 ≤ Real.log (Real.exp 1 + (m : ℝ)) := by
    have h := Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right (Nat.cast_nonneg m))
    simpa only [Real.log_exp] using h
  have hD : 0 ≤ Real.log (1 + (8 : ℝ) ^ d) :=
    Real.log_nonneg (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 8) d])
  have hprod := mul_le_mul_of_nonneg_left hL hD
  unfold countFactor
  nlinarith

/-- If [the dimension d is positive](hyp:hd) and [the counting root j^(1/d)
is at least eight](hyp:hu), [j^(1/d) log(e + j) is at most eight times the
comparison factor times m log(e + m), where m is the cutoff of the counting root](goal). -/
theorem large_index_exponent (d : ℕ) (hd : 0 < d) (j : ℕ) (hu : 8 ≤ indexRoot d j) :
    indexRoot d j * Real.log (Real.exp 1 + (j : ℝ)) ≤
      8 * countFactor d * (cutoff (indexRoot d j) : ℝ) *
        Real.log (Real.exp 1 + (cutoff (indexRoot d j) : ℝ)) := by
  have hb := (cutoff_bounds (indexRoot d j) hu).1
  have hcover : indexRoot d j ≤ 8 * (cutoff (indexRoot d j) : ℝ) := by linarith
  have hlog := log_index_le_cutoff d hd j (cutoff (indexRoot d j)) hcover
  have hLj : 0 ≤ Real.log (Real.exp 1 + (j : ℝ)) := by
    apply Real.log_nonneg
    have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
    linarith [Nat.cast_nonneg (α := ℝ) j]
  calc
    _ ≤ (8 * (cutoff (indexRoot d j) : ℝ)) *
        (countFactor d * Real.log (Real.exp 1 + (cutoff (indexRoot d j) : ℝ))) :=
      mul_le_mul hcover hlog hLj (by positivity)
    _ = _ := by ring

/-- If [the dimension d is positive](hyp:hd) and [the counting root j^(1/d)
is at most eight](hyp:hu), [j^(1/d) log(e + j) is at most
8 log(e + 8^d)](goal). -/
theorem small_index_exponent (d : ℕ) (hd : 0 < d) (j : ℕ) (hu : indexRoot d j ≤ 8) :
    indexRoot d j * Real.log (Real.exp 1 + (j : ℝ)) ≤
      8 * Real.log (Real.exp 1 + (8 : ℝ) ^ d) := by
  have hj : (j : ℝ) ≤ (8 : ℝ) ^ d := by
    rw [← indexRoot_pow d hd j]
    exact pow_le_pow_left₀ (indexRoot_nonneg d j) hu d
  have hlog := Real.log_le_log (by positivity : 0 < Real.exp 1 + (j : ℝ))
    (show Real.exp 1 + (j : ℝ) ≤ Real.exp 1 + (8 : ℝ) ^ d by linarith)
  have hLj : 0 ≤ Real.log (Real.exp 1 + (j : ℝ)) := by
    apply Real.log_nonneg
    have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
    linarith [Nat.cast_nonneg (α := ℝ) j]
  exact mul_le_mul hu hlog hLj (by norm_num)


end
end Papers.CateLrNov22.Prior.GaussianSpectralCounting

namespace Papers.CateLrNov22.Prior
open MeasureTheory Module StatLean.NonparametricStatistics GaussianSpectralCounting

/-- If [the Gaussian bandwidth is positive](hyp:hsigma), [every eigenvalue
in any ordered Gaussian Mercer system is at most one](goal). -/
lemma gaussian_mercer_eigenvalue_le_one (d : ℕ) (sigma : ℝ) (hsigma : 0 < sigma)
    (eigen : {data : (ℕ → ℝ) × (ℕ → GaussianH d sigma) //
      orderedMercer (cubeMeasure d) data}) (n : ℕ) : eigen.1.1 n ≤ 1 := by
  have h := mercer_finite_rank_upper 1 (gaussian_setup d sigma hsigma) eigen 0
    (0 : GaussianH d sigma →ₗ[ℝ] (Fin 0 → ℝ)) (by simp) 1
    (fun f _ => kernelL2_norm_le (GaussianH d sigma) 1 (gaussian_setup d sigma hsigma) f)
  exact (eigen.2.2.1 (Nat.zero_le n)).trans (by simpa using h)

/-- If [the dimension d is positive](hyp:hd) and [the Gaussian bandwidth is
positive](hyp:hsigma), [there are positive constants C and c such that the
eigenvalue at every zero-based index n in every ordered Gaussian Mercer system
is at most C times exp of minus c times (n+1)^(1/d) log(e+n+1)](goal). -/
lemma gaussian_mercer_upper (d : ℕ) (hd : 0 < d) (sigma : ℝ) (hsigma : 0 < sigma) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ eigen : {data : (ℕ → ℝ) × (ℕ → GaussianH d sigma) //
        orderedMercer (cubeMeasure d) data}, ∀ n : ℕ,
      eigen.1.1 n ≤ C * Real.exp
        (-c * ((n+1 : ℕ) : ℝ)^(1/(d : ℝ)) * Real.log (Real.exp 1+(n+1))) := by
  obtain ⟨Csrc, hCsrc, hsrc⟩ := gaussian_mercer_rectangular_upper d sigma hsigma
  have hK := countFactor_pos d hd
  let c : ℝ := 1/(32*countFactor d)
  have hc : 0 < c := by dsimp [c]; positivity
  let B : ℝ := 8*Real.log (Real.exp 1+(8 : ℝ)^d)
  let C : ℝ := max Csrc (Real.exp (c*B))
  have hC : 0 < C := hCsrc.trans_le (le_max_left _ _)
  refine ⟨C, c, hC, hc, fun eigen n => ?_⟩
  let j := n+1
  let u : ℝ := indexRoot d j
  simp only [← Nat.cast_add_one]
  change eigen.1.1 n ≤ C*Real.exp (-c*u*Real.log (Real.exp 1+(j : ℝ)))
  by_cases hu : 8 ≤ u
  · let m : ℕ := cutoff u
    have hrank : (m+1)^d ≤ n := Nat.le_of_lt_succ (cutoff_rank_lt d hd j hu)
    have hF : u*Real.log (Real.exp 1+(j : ℝ)) ≤
        8*countFactor d*(m : ℝ)*Real.log (Real.exp 1+(m : ℝ)) :=
      large_index_exponent d hd j hu
    have hden : 0 < 32*countFactor d := by positivity
    have hrate : c*(u*Real.log (Real.exp 1+(j : ℝ))) ≤
        (1/4 : ℝ)*(m : ℝ)*Real.log (Real.exp 1+(m : ℝ)) := by
      calc
        _ = (u*Real.log (Real.exp 1+(j : ℝ)))/(32*countFactor d) := by dsimp [c]; ring
        _ ≤ (8*countFactor d*(m : ℝ)*Real.log (Real.exp 1+(m : ℝ)))/
            (32*countFactor d) := div_le_div_of_nonneg_right hF hden.le
        _ = _ := by field_simp [hK.ne']; ring
    have he : Real.exp (-(1/4 : ℝ)*(m : ℝ)*Real.log (Real.exp 1+(m : ℝ))) ≤
        Real.exp (-c*u*Real.log (Real.exp 1+(j : ℝ))) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    calc
      _ ≤ Csrc*Real.exp (-(1/4 : ℝ)*(m : ℝ)*Real.log (Real.exp 1+(m : ℝ))) :=
        hsrc eigen m n hrank
      _ ≤ Csrc*Real.exp (-c*u*Real.log (Real.exp 1+(j : ℝ))) :=
        mul_le_mul_of_nonneg_left he hCsrc.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have hF : u*Real.log (Real.exp 1+(j : ℝ)) ≤ B :=
      small_index_exponent d hd j (lt_of_not_ge hu).le
    have he : 1 ≤ Real.exp (c*B)*Real.exp (-c*u*Real.log (Real.exp 1+(j : ℝ))) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp_iff.mpr
      have h := mul_le_mul_of_nonneg_left hF hc.le
      nlinarith
    calc
      _ ≤ 1 := gaussian_mercer_eigenvalue_le_one d sigma hsigma eigen n
      _ ≤ Real.exp (c*B)*Real.exp (-c*u*Real.log (Real.exp 1+(j : ℝ))) := he
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end Papers.CateLrNov22.Prior
