module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Rates
public import Papers.CateLrNov22.Prior.Helpers.GaussianLogScale

/-! Current paper statements over the preserved Prior development. -/

public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open scoped ENNReal BigOperators Topology
noncomputable section

-- @node: logRatio_monotoneOn
/-- [The ratio $y/\log(e+y)$ is nondecreasing for nonnegative y](goal). -/
lemma logRatio_monotoneOn :
    MonotoneOn (fun y : ℝ => y / Real.log (Real.exp 1 + y)) (Set.Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have he := Real.exp_pos (1 : ℝ)
  have hxlog := Prior.GaussianLogScale.one_le_log_input hx
  have hylog := Prior.GaussianLogScale.one_le_log_input hy
  have hxp : 0 < Real.exp 1 + x := by positivity
  have hyp : 0 < Real.exp 1 + y := by positivity
  have ht := Real.log_le_sub_one_of_pos (div_pos hyp hxp)
  rw [Real.log_div hyp.ne' hxp.ne'] at ht
  have ht' : (Real.log (Real.exp 1 + y) - Real.log (Real.exp 1 + x)) *
      (Real.exp 1 + x) ≤ y - x := by
    have hm := mul_le_mul_of_nonneg_right ht hxp.le
    simp only [sub_mul, div_mul_cancel₀ _ hxp.ne', one_mul] at hm
    linarith
  apply (div_le_div_iff₀ (by linarith : 0 < Real.log (Real.exp 1 + x))
    (by linarith : 0 < Real.log (Real.exp 1 + y))).2
  have hsmall : x ≤ Real.exp 1 + x := by linarith
  have hbound : Real.log (Real.exp 1 + y) - Real.log (Real.exp 1 + x) ≤
      (y-x) / (Real.exp 1 + x) := (le_div_iff₀ hxp).2 ht'
  have hb := mul_le_mul_of_nonneg_left hbound hx
  have hfrac : x / (Real.exp 1 + x) ≤ 1 := (div_le_one hxp).2 hsmall
  have hc := mul_le_mul_of_nonneg_left hfrac (sub_nonneg.mpr hxy)
  have hd := mul_le_mul_of_nonneg_left hxlog (sub_nonneg.mpr hxy)
  nlinarith

-- @node: log_le_sqrt_of_one_le
/-- If [x is at least one](hyp:hx), [its natural logarithm is at most its square root](goal). -/
lemma log_le_sqrt_of_one_le {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ Real.sqrt x := by
  have hp : 0 < Real.sqrt x := Real.sqrt_pos.2 (by linarith)
  have h := Real.log_le_sub_one_of_pos (div_pos hp (by norm_num : (0 : ℝ) < 2))
  rw [Real.log_div hp.ne' (by norm_num), Real.log_sqrt (by linarith)] at h
  have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

-- @node: gaussScale_monotoneOn
/-- [The Gaussian scale $1+\log(e+z)/\log(e+\log(e+z))$ is nondecreasing for nonnegative z](goal). -/
lemma gaussScale_monotoneOn : MonotoneOn gaussScale (Set.Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have hxL := Prior.GaussianLogScale.one_le_log_input hx
  have hyL := Prior.GaussianLogScale.one_le_log_input hy
  have h := logRatio_monotoneOn (by linarith : 0 ≤ Real.log (Real.exp 1+x))
    (by linarith : 0 ≤ Real.log (Real.exp 1+y))
    (Real.log_le_log (by positivity) (by linarith))
  change 1 + _ ≤ 1 + _
  linarith

-- @node: gaussScale_mul_bounds
/-- If [z is nonnegative](hyp:hz) and [b is at least one](hyp:hb), [the Gaussian scale
at bz lies between the scale at z and $(1+\log b)$ times the scale at z](goal). -/
lemma gaussScale_mul_bounds {z b : ℝ} (hz : 0 ≤ z) (hb : 1 ≤ b) :
    gaussScale z ≤ gaussScale (b*z) ∧
      gaussScale (b*z) ≤ (1+Real.log b)*gaussScale z := by
  have hb0 : 0 < b := by linarith
  have hlogb : 0 ≤ Real.log b := Real.log_nonneg hb
  have hL := Prior.GaussianLogScale.one_le_log_input hz
  have hden := Prior.GaussianLogScale.denominator_pos hz
  have harg : Real.exp 1+b*z ≤ b*(Real.exp 1+z) := by
    nlinarith [Real.exp_pos (1 : ℝ)]
  have hlog := Real.log_le_log (by positivity : 0 < Real.exp 1+b*z) harg
  rw [Real.log_mul hb0.ne' (by positivity)] at hlog
  have hCL : Real.log (Real.exp 1+b*z) ≤ (1+Real.log b)*Real.log (Real.exp 1+z) := by
    nlinarith
  have hmono := logRatio_monotoneOn
    (by linarith [Prior.GaussianLogScale.one_le_log_input (mul_nonneg hb0.le hz)] :
      0 ≤ Real.log (Real.exp 1+b*z))
    (by positivity : 0 ≤ (1+Real.log b)*Real.log (Real.exp 1+z)) hCL
  have hdenle : Real.log (Real.exp 1+Real.log (Real.exp 1+z)) ≤
      Real.log (Real.exp 1+(1+Real.log b)*Real.log (Real.exp 1+z)) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hdiv := div_le_div_of_nonneg_left
    (show 0 ≤ (1+Real.log b)*Real.log (Real.exp 1+z) by positivity) hden hdenle
  refine ⟨gaussScale_monotoneOn hz (mul_nonneg hb0.le hz) (by nlinarith), ?_⟩
  change 1 + _ ≤ (1+Real.log b)*(1+_)
  calc
    _ ≤ 1 + ((1+Real.log b)*Real.log (Real.exp 1+z)) /
        Real.log (Real.exp 1+Real.log (Real.exp 1+z)) := by linarith
    _ ≤ _ := by rw [mul_div_assoc]; nlinarith

-- @node: gaussScale_half_log_le
/-- If [z is nonnegative](hyp:hz), [one half of $\log(e+z)$ is at most the Gaussian
scale at z multiplied by the logarithm of e plus that scale](goal). -/
lemma gaussScale_half_log_le {z : ℝ} (hz : 0 ≤ z) :
    (1/2)*Real.log (Real.exp 1+z) ≤
      gaussScale z*Real.log (Real.exp 1+gaussScale z) := by
  let L := Real.log (Real.exp 1+z)
  let D := Real.log (Real.exp 1+L)
  let s := Real.sqrt (Real.exp 1+L)
  have hL : 1 ≤ L := Prior.GaussianLogScale.one_le_log_input hz
  have hD : 0 < D := Prior.GaussianLogScale.denominator_pos hz
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hs : 0 < s := Real.sqrt_pos.2 (by dsimp [L]; positivity)
  have hs2 : s^2 = Real.exp 1+L := Real.sq_sqrt (by positivity)
  have hDs : D ≤ s := log_le_sqrt_of_one_le (by linarith)
  have hell := Prior.GaussianLogScale.ell_mul_denominator hz
  change gaussScale z * D = D+L at hell
  have hell1 : 1 ≤ gaussScale z := Prior.GaussianLogScale.one_le_ell hz
  have hprod : L ≤ gaussScale z * s := by nlinarith
  have harg : s ≤ Real.exp 1+gaussScale z := by
    have hsq : 0 ≤ (s-1)^2 := sq_nonneg _
    nlinarith
  have hlog := Real.log_le_log hs harg
  dsimp [s] at hlog
  rw [Real.log_sqrt (by positivity)] at hlog
  change D/2 ≤ Real.log (Real.exp 1+gaussScale z) at hlog
  have hm := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ gaussScale z)
  change (1/2)*L ≤ _
  nlinarith

-- PRIOR: Papers.CateLrNov22.Prior.GaussianLogScale.one_le_ell, Papers.CateLrNov22.Prior.GaussianLogScale.scaleGrowth_le_six_log
-- @node: lem:ell-properties
/-- [The Gaussian scale is nondecreasing and at least one on nonnegative arguments;
for nonnegative z and b at least one, its value at bz lies between its value at z
and $(1+\log b)$ times that value. Its value at z times the logarithm of e plus
that value lies between one half and six times $\log(e+z)$; moreover, for every
positive b there are positive constants c and C bounding its value at bz below by
c times its value at z and above by C times its value at z for all nonnegative z](goal). -/
lemma Results.ellProperties :
    MonotoneOn gaussScale (Set.Ici 0) ∧ (∀ z : ℝ, 0 ≤ z → 1 ≤ gaussScale z) ∧
    (∀ z b : ℝ, 0 ≤ z → 1 ≤ b →
      gaussScale z ≤ gaussScale (b*z) ∧ gaussScale (b*z) ≤ (1+Real.log b)*gaussScale z) ∧
    (∀ z : ℝ, 0 ≤ z →
      (1/2)*Real.log (Real.exp 1+z) ≤ gaussScale z*Real.log (Real.exp 1+gaussScale z) ∧
      gaussScale z*Real.log (Real.exp 1+gaussScale z) ≤ 6*Real.log (Real.exp 1+z)) ∧
    Assumptions.pin10 := by
  refine ⟨gaussScale_monotoneOn, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact Prior.GaussianLogScale.one_le_ell hz
  · intro z b hz hb
    exact gaussScale_mul_bounds hz hb
  · intro z hz
    exact ⟨gaussScale_half_log_le hz, Prior.GaussianLogScale.scaleGrowth_le_six_log hz⟩
  · intro b hb
    by_cases hb1 : 1 ≤ b
    · refine ⟨1, 1+Real.log b, by norm_num, by positivity [Real.log_nonneg hb1], ?_⟩
      intro z hz
      simpa only [one_mul] using gaussScale_mul_bounds hz hb1
    · have hinv : 1 ≤ 1/b := (one_le_div hb).2 (le_of_not_ge hb1)
      have hC : 0 < 1+Real.log (1/b) := by positivity [Real.log_nonneg hinv]
      refine ⟨(1+Real.log (1/b))⁻¹, 1, inv_pos.mpr hC, by norm_num, ?_⟩
      intro z hz
      have h := gaussScale_mul_bounds (mul_nonneg hb.le hz) hinv
      have heq : (1/b)*(b*z) = z := by field_simp
      rw [heq] at h
      constructor
      · exact (inv_mul_le_iff₀ hC).2 h.2
      · simpa only [one_mul] using h.1

end
end Papers.CateLrNov22
