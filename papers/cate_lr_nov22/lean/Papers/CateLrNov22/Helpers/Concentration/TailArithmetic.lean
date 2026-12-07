module
public import Papers.CateLrNov22.Helpers.Concentration.Contraction

/-! Evaluation of the concentration infimum at alpha equal to one. -/

public section

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open scoped ENNReal BigOperators

-- @node: boundedClassTailArithmetic
/-- If [the scale is nonnegative](hyp:hk), [the envelope is nonnegative](hyp:hw), [the radius is nonnegative](hyp:hrho), [the tail parameter is nonnegative](hyp:hx), [the sample size is positive](hyp:hn), [the complexity bound is nonnegative](hyp:hR), [the expected supremum is nonnegative](hyp:hS) and [at most four times the scale times the complexity bound](hyp:hSR), and [the width is nonnegative](hyp:hwidth) and [at most twice the envelope](hyp:hwidthw), [the infimum over positive tuning parameters of twice one plus that parameter times the expected supremum, plus the square root of twice the squared scale times the squared radius times the tail parameter divided by sample size, plus the width times one third plus the reciprocal tuning parameter times the tail parameter divided by sample size, is at most 32 times the sum of the scale times the complexity bound, the scale times the radius times the square root of the tail parameter divided by sample size, and the envelope times the tail parameter divided by sample size](goal). -/
lemma boundedClassTailArithmetic (k w rho x n R S width : ℝ)
    (hk : 0 ≤ k) (hw : 0 ≤ w) (hrho : 0 ≤ rho) (hx : 0 ≤ x) (hn : 0 < n)
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hSR : S ≤ 4*k*R)
    (hwidth : 0 ≤ width) (hwidthw : width ≤ 2*w) :
    sInf {z : ℝ | ∃ alpha : ℝ, 0 < alpha ∧ z =
      2*(1+alpha)*S + Real.sqrt (2*(k^2*rho^2)*x/n) +
        width*(1/3+1/alpha)*x/n} ≤
      32*(k*R + (k*rho*Real.sqrt (x/n)+w*x/n)) := by
  have hlow : BddBelow {z : ℝ | ∃ alpha : ℝ, 0 < alpha ∧ z =
      2*(1+alpha)*S + Real.sqrt (2*(k^2*rho^2)*x/n) +
        width*(1/3+1/alpha)*x/n} := by
    refine ⟨0, ?_⟩
    rintro z ⟨a, ha, rfl⟩
    positivity
  have h := csInf_le hlow (show
      2*(1+(1:ℝ))*S + Real.sqrt (2*(k^2*rho^2)*x/n) +
        width*(1/3+1/(1:ℝ))*x/n ∈ _ from ⟨1, by norm_num, rfl⟩)
  have hsqrt : Real.sqrt (2*(k^2*rho^2)*x/n) ≤ 2*k*rho*Real.sqrt (x/n) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hs := Real.sq_sqrt (div_nonneg hx hn.le)
    have hid : (2*k*rho*Real.sqrt (x/n))^2 = 4*(k^2*rho^2)*(x/n) := by
      rw [mul_pow, mul_pow, mul_pow, hs]
      ring
    rw [hid]
    have hp : 0 ≤ (k^2*rho^2)*(x/n) := by positivity
    simp only [div_eq_mul_inv] at hp ⊢
    nlinarith
  have hlast : width*(1/3+1/(1:ℝ))*x/n ≤ (8/3:ℝ)*w*x/n := by
    have hh := mul_le_mul_of_nonneg_right hwidthw (div_nonneg hx hn.le)
    norm_num at ⊢
    simp only [div_eq_mul_inv] at hh ⊢
    nlinarith
  have hterm : 0 ≤ k*rho*Real.sqrt (x/n) := by positivity
  have hterm' : 0 ≤ w*x/n := by positivity
  have hterm'' : 0 ≤ k*R := by positivity
  apply h.trans
  norm_num
  norm_num at hlast
  simp only [div_eq_mul_inv] at hsqrt hlast hterm hterm' ⊢
  ring_nf at hSR hsqrt hlast hterm hterm' hterm'' ⊢
  linarith only [hSR, hsqrt, hlast, hterm, hterm', hterm'']

end Papers.CateLrNov22
