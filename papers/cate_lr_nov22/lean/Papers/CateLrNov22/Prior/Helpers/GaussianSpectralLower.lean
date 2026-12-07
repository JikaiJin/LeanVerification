module
public import Papers.CateLrNov22.Prior.Helpers.GaussianPolynomialLower
public import Papers.CateLrNov22.Prior.Helpers.GaussianSpectralCounting
@[expose] public section
namespace Papers.CateLrNov22.Prior.GaussianSpectralCounting
open GaussianPolynomialGrowth
noncomputable section
/-- For [dimension d](hyp:d) and [index j](hyp:j), [the lower polynomial
cutoff](goal) is the smallest natural number at least j^(1/d). -/
def lowerCutoff (d j : ℕ) : ℕ := Nat.ceil (indexRoot d j)

/-- If [the dimension d is positive](hyp:hd) and [the source index j is at
least one](hyp:hj), [the counting root j^(1/d) is at least one](goal). -/
theorem one_le_indexRoot (d : ℕ) (hd : 0 < d) (j : ℕ) (hj : 1 ≤ j) :
    1 ≤ indexRoot d j := by
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  by_contra hn
  have hu : indexRoot d j < 1 := lt_of_not_ge hn
  have hp := pow_lt_pow_left₀ hu (indexRoot_nonneg d j) (Nat.ne_of_gt hd)
  rw [indexRoot_pow d hd j, one_pow] at hp
  linarith

/-- If [the dimension d is positive](hyp:hd) and [the source index j is at
least one](hyp:hj), [the counting root j^(1/d) is at most j](goal). -/
theorem indexRoot_le_index (d : ℕ) (hd : 0 < d) (j : ℕ) (hj : 1 ≤ j) :
    indexRoot d j ≤ (j : ℝ) := by
  calc
    _ ≤ indexRoot d j ^ d := le_self_pow₀ (one_le_indexRoot d hd j hj) (Nat.ne_of_gt hd)
    _ = _ := indexRoot_pow d hd j

/-- If [the dimension d is positive](hyp:hd) and [the source index j is at
least one](hyp:hj), [the lower cutoff is at least j^(1/d), and the lower
cutoff plus one is at most three times j^(1/d)](goal). -/
theorem lowerCutoff_bounds (d : ℕ) (hd : 0 < d) (j : ℕ) (hj : 1 ≤ j) :
    indexRoot d j ≤ (lowerCutoff d j : ℝ) ∧
      (lowerCutoff d j : ℝ) + 1 ≤ 3 * indexRoot d j := by
  have hle := Nat.le_ceil (indexRoot d j)
  have hlt := Nat.ceil_lt_add_one (indexRoot_nonneg d j)
  have hu := one_le_indexRoot d hd j hj
  change indexRoot d j ≤ (lowerCutoff d j : ℝ) at hle
  change (lowerCutoff d j : ℝ) < indexRoot d j + 1 at hlt
  exact ⟨hle, by linarith⟩

/-- If [the dimension d is positive](hyp:hd) and [the source index j is at
least one](hyp:hj), [the lower polynomial cutoff is at most j](goal). -/
theorem lowerCutoff_le_index (d : ℕ) (hd : 0 < d) (j : ℕ) (hj : 1 ≤ j) :
    lowerCutoff d j ≤ j :=
  Nat.ceil_le.mpr (indexRoot_le_index d hd j hj)

/-- If [the dimension d is positive](hyp:hd) and [the source index j is at
least one](hyp:hj), [j is at most the polynomial-box dimension, equal to the
lower cutoff plus one raised to the d-th power](goal). -/
theorem lowerCutoff_card_ge (d : ℕ) (hd : 0 < d) (j : ℕ) (hj : 1 ≤ j) :
    j ≤ (lowerCutoff d j + 1) ^ d := by
  have hb := (lowerCutoff_bounds d hd j hj).1
  have hreal : (j : ℝ) ≤ ((lowerCutoff d j : ℝ) + 1) ^ d := by
    calc
      _ = indexRoot d j ^ d := (indexRoot_pow d hd j).symm
      _ ≤ _ := pow_le_pow_left₀ (indexRoot_nonneg d j) (by linarith) d
  exact_mod_cast hreal

/-- If [the dimension d is positive](hyp:hd) and [the source index j is at
least one](hyp:hj), [log(e + m) is at most twice log(e + j), where m is the
lower polynomial cutoff](goal). -/
theorem lowerCutoff_log_le (d : ℕ) (hd : 0 < d) (j : ℕ) (hj : 1 ≤ j) :
    Real.log (Real.exp 1 + (lowerCutoff d j : ℝ)) ≤
      2 * Real.log (Real.exp 1 + (j : ℝ)) := by
  have hmj : (lowerCutoff d j : ℝ) ≤ (j : ℝ) := by
    exact_mod_cast lowerCutoff_le_index d hd j hj
  have hlog := Real.log_le_log (by positivity : 0 < Real.exp 1 + (lowerCutoff d j : ℝ))
    (show Real.exp 1 + (lowerCutoff d j : ℝ) ≤ Real.exp 1 + (j : ℝ) by linarith)
  have hL := GaussianPolynomialGrowth.one_le_log_input (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
  linarith

/-- If [the dimension d is positive](hyp:hd) and [the source index j is at
least one](hyp:hj), [(m + 1) log(e + m) is at most six times
j^(1/d) log(e + j), where m is the lower polynomial cutoff](goal). -/
theorem lowerCutoff_exponent_le (d : ℕ) (hd : 0 < d) (j : ℕ) (hj : 1 ≤ j) :
    ((lowerCutoff d j : ℝ) + 1) * Real.log (Real.exp 1 + (lowerCutoff d j : ℝ)) ≤
      6 * indexRoot d j * Real.log (Real.exp 1 + (j : ℝ)) := by
  have hm := (lowerCutoff_bounds d hd j hj).2
  have hl := lowerCutoff_log_le d hd j hj
  have hl0 : 0 ≤ Real.log (Real.exp 1 + (lowerCutoff d j : ℝ)) :=
    zero_le_one.trans (GaussianPolynomialGrowth.one_le_log_input (Nat.cast_nonneg _))
  calc
    _ ≤ (3 * indexRoot d j) * (2 * Real.log (Real.exp 1 + (j : ℝ))) :=
      mul_le_mul hm hl hl0 (mul_nonneg (by norm_num) (indexRoot_nonneg d j))
    _ = _ := by ring


end
end Papers.CateLrNov22.Prior.GaussianSpectralCounting
namespace Papers.CateLrNov22.Prior
open GaussianSpectralCounting GaussianPolynomialGrowth GaussianPolynomialLower
open MeasureTheory
noncomputable section
/-- If [the dimension d is positive](hyp:hd) and [the Gaussian bandwidth is
positive](hyp:hsigma), [there are positive constants c1 and C1 such that the
eigenvalue at every zero-based index j in every ordered Gaussian Mercer system
is at least c1 times exp of minus C1 times (j+1)^(1/d) log(e+j+1)](goal). -/
lemma gaussian_mercer_lower (d : ℕ) (hd : 0 < d) (sigma : ℝ) (hsigma : 0 < sigma) :
    ∃ c1 C1 : ℝ, 0 < c1 ∧ 0 < C1 ∧
      ∀ eigen : {data : (ℕ → ℝ) × (ℕ → GaussianH d sigma) //
        orderedMercer (cubeMeasure d) data}, ∀ j : ℕ,
      c1 * Real.exp (-C1 * ((j+1 : ℕ) : ℝ)^(1/(d : ℝ)) *
        Real.log (Real.exp 1+((j+1 : ℕ) : ℝ))) ≤ eigen.1.1 j := by
  letI : Fact (0 < sigma) := ⟨hsigma⟩
  refine ⟨1, 6 * growthConstant d sigma, by norm_num,
    mul_pos (by norm_num) (growthConstant_pos d sigma), ?_⟩
  intro eigen j
  have hcard := lowerCutoff_card_ge d hd (j+1) (by omega)
  have hlower := gaussian_mercer_polynomial_lower d sigma eigen
    (lowerCutoff d (j+1)) j (by omega)
  have hcount := lowerCutoff_exponent_le d hd (j+1) (by omega)
  have hscaled := mul_le_mul_of_nonneg_left hcount (growthConstant_pos d sigma).le
  simp only [one_mul]
  calc
    _ ≤ Real.exp (-(growthConstant d sigma *
        ((lowerCutoff d (j+1) : ℝ)+1) *
        Real.log (Real.exp 1+(lowerCutoff d (j+1) : ℝ)))) := by
      apply Real.exp_le_exp.mpr
      dsimp [indexRoot] at hscaled
      nlinarith
    _ ≤ (polynomialFactor d sigma (lowerCutoff d (j+1)))⁻¹ :=
      polynomialFactor_inv_ge_exp d sigma (lowerCutoff d (j+1))
    _ ≤ eigen.1.1 j := hlower
end
end Papers.CateLrNov22.Prior
