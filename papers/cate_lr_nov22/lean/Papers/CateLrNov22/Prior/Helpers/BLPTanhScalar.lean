module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic

/-! Scalar tanh bounds for the BLP Bernoulli sampling construction. -/

public section

set_option autoImplicit false
namespace Papers.CateLrNov22.Prior.BLPTanhScalar
/-- [At every real x, the derivative of tanh is the reciprocal of the square
of the hyperbolic cosine of x](goal). -/
lemma tanh_hasDerivAt (x : ℝ) : HasDerivAt Real.tanh (1/(Real.cosh x)^2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have hFun : Real.sinh / Real.cosh=Real.tanh := by
    funext y
    change Real.sinh y/Real.cosh y=Real.tanh y
    rw [Real.tanh_eq_sinh_div_cosh]
  rw [hFun] at h
  simpa only [← pow_two,Real.cosh_sq_sub_sinh_sq] using h
/-- [At every real x, the derivative of tanh is one minus the square of tanh x](goal). -/
lemma tanh_hasDerivAt_form (x : ℝ) : HasDerivAt Real.tanh (1-(Real.tanh x)^2) x := by
  have hId : 1/(Real.cosh x)^2=1-(Real.tanh x)^2 := by
    rw [Real.tanh_eq_sinh_div_cosh,div_pow]
    field_simp [(Real.cosh_pos x).ne'] <;> nlinarith [Real.cosh_sq_sub_sinh_sq x]
  simpa only [hId] using tanh_hasDerivAt x
/-- [The hyperbolic tangent is Lipschitz with constant one: the absolute
difference between its values never exceeds the absolute difference between
its arguments](goal). -/
lemma tanh_lipschitz : LipschitzWith 1 Real.tanh := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun x => (tanh_hasDerivAt x).differentiableAt)
  intro x
  change ‖deriv Real.tanh x‖ ≤ (1 : ℝ)
  rw [(tanh_hasDerivAt x).deriv,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ (sq_pos_of_pos (Real.cosh_pos x))).mpr
  nlinarith [Real.one_le_cosh x,sq_nonneg (Real.cosh x-1)]
/-- [For every real x, the absolute value of tanh x is at most |x|](goal). -/
lemma abs_tanh_le_abs (x : ℝ) : |Real.tanh x| ≤ |x| := by
  have h := tanh_lipschitz.dist_le_mul x 0
  simpa [Real.dist_eq] using h
/-- [The absolute value of tanh x is at most one for every real x](goal). -/
lemma abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  have hSq : (Real.tanh x)^2 ≤ 1 := by
    rw [Real.tanh_eq_sinh_div_cosh,div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos (Real.cosh_pos x))).mpr
    nlinarith [Real.cosh_sq_sub_sinh_sq x]
  nlinarith [sq_abs (Real.tanh x),sq_nonneg (|Real.tanh x|-1)]
/-- If [x is strictly less than y](hyp:hxy), [the product of tanh x minus tanh y
and x minus y is at least (1 − x² − y²) times (x − y)²](goal). -/
lemma tanh_secant_lower_ordered (x y : ℝ) (hxy : x < y) :
    (1-x^2-y^2)*(x-y)^2 ≤ (Real.tanh x-Real.tanh y)*(x-y) := by
  have hDiff : Differentiable ℝ Real.tanh := fun z => (tanh_hasDerivAt_form z).differentiableAt
  obtain ⟨c,hc,hSlope⟩ := exists_hasDerivAt_eq_slope Real.tanh (fun z => 1-(Real.tanh z)^2)
    hxy hDiff.continuous.continuousOn (fun z _ => tanh_hasDerivAt_form z)
  have hcSq : c^2 ≤ x^2+y^2 := by
    by_cases hc0 : 0 ≤ c
    · have hy0 : 0 ≤ y := hc0.trans hc.2.le
      have hs := (sq_le_sq₀ hc0 hy0).mpr hc.2.le
      nlinarith [sq_nonneg x]
    · have hcneg : c ≤ 0 := (lt_of_not_ge hc0).le
      have hxneg : x ≤ 0 := hc.1.le.trans hcneg
      have hs := (sq_le_sq₀ (neg_nonneg.mpr hcneg) (neg_nonneg.mpr hxneg)).mpr (neg_le_neg hc.1.le)
      nlinarith [sq_nonneg y]
  have hTanSq : (Real.tanh c)^2 ≤ c^2 := by
    have hs := (sq_le_sq₀ (abs_nonneg (Real.tanh c)) (abs_nonneg c)).mpr (abs_tanh_le_abs c)
    simpa only [sq_abs] using hs
  have hLower : 1-x^2-y^2 ≤ 1-(Real.tanh c)^2 := by linarith
  have hMul : (1-(Real.tanh c)^2)*(y-x)=Real.tanh y-Real.tanh x :=
    (eq_div_iff (ne_of_gt (sub_pos.mpr hxy))).mp hSlope
  calc
    _ = (1-x^2-y^2)*(y-x)^2 := by ring
    _ ≤ (1-(Real.tanh c)^2)*(y-x)^2 := mul_le_mul_of_nonneg_right hLower (sq_nonneg _)
    _ = ((1-(Real.tanh c)^2)*(y-x))*(y-x) := by ring
    _ = (Real.tanh y-Real.tanh x)*(y-x) := by rw [hMul]
    _ = _ := by ring
/-- [For any real x and y, the product of tanh x minus tanh y and x minus y
is at least (1 − x² − y²) times (x − y)²](goal). -/
lemma tanh_secant_lower (x y : ℝ) :
    (1-x^2-y^2)*(x-y)^2 ≤ (Real.tanh x-Real.tanh y)*(x-y) := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact tanh_secant_lower_ordered x y hxy
  · simp
  · have h := tanh_secant_lower_ordered y x hyx
    convert h using 1 <;> ring
end Papers.CateLrNov22.Prior.BLPTanhScalar

