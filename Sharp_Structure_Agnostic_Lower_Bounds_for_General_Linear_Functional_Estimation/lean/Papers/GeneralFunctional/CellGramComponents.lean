module
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.Linarith

public section
open MeasureTheory
namespace Papers.GeneralFunctional.CellGramComponents
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- [The real L2 inner product equals the integral of the ordinary product](goal) for [two real functions](hyp:f,g) with [their L2 membership certificates](hyp:hf,hg) under the fixed reference measure. -/
lemma inner_toLp_eq_integral_mul (f g : Ω → ℝ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]
  simp [mul_comm]

/-- [The absolute integral of the product is at most the common squared-norm budget](goal). Use [two real functions with L2 membership](hyp:f,g,hf,hg), [a nonnegative budget](hyp:B,hB), and [the two squared-integral bounds](hyp:hfB,hgB). The conclusion includes a zero budget. -/
theorem abs_integral_mul_le_of_square_bounds
    (f g : Ω → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (B : ℝ) (hB : 0 ≤ B)
    (hfB : (∫ x, f x ^ 2 ∂μ) ≤ B)
    (hgB : (∫ x, g x ^ 2 ∂μ) ≤ B) :
    |∫ x, f x * g x ∂μ| ≤ B := by
  have hcs := real_inner_mul_inner_self_le (hf.toLp f) (hg.toLp g)
  rw [inner_toLp_eq_integral_mul f g hf hg,
    inner_toLp_eq_integral_mul f f hf hf,
    inner_toLp_eq_integral_mul g g hg hg] at hcs
  have hfg : (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) ≤ B * B :=
    mul_le_mul hfB hgB (integral_nonneg fun x => sq_nonneg (g x)) hB
  simp_rw [← pow_two] at hcs
  nlinarith [sq_abs (∫ x, f x * g x ∂μ), abs_nonneg (∫ x, f x * g x ∂μ)]

/-- [Dividing the cell correlation by its positive mass bounds its absolute value by b](goal). Use [two L2 functions](hyp:f,g,hf,hg), [a positive mass](hyp:mass,hmass), [a nonnegative coefficient](hyp:b,hb), and [squared integrals bounded by b times that mass](hyp:hfB,hgB). -/
theorem normalized_cell_gram_bound
    (f g : Ω → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (mass b : ℝ) (hmass : 0 < mass) (hb : 0 ≤ b)
    (hfB : (∫ x, f x ^ 2 ∂μ) ≤ b * mass)
    (hgB : (∫ x, g x ^ 2 ∂μ) ≤ b * mass) :
    |(∫ x, f x * g x ∂μ) / mass| ≤ b := by
  rw [abs_div, abs_of_pos hmass]
  exact (div_le_iff₀ hmass).mpr
    (abs_integral_mul_le_of_square_bounds f g hf hg (b * mass)
      (mul_nonneg hb hmass.le) hfB hgB)

end Papers.GeneralFunctional.CellGramComponents
