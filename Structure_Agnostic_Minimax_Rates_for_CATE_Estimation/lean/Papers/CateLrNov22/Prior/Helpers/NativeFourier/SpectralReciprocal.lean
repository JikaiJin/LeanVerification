module
public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.Basic
public import Mathlib.Tactic
public section
namespace Papers.CateLrNov22.Prior.NativeFourier.TIPacketSpectralBound
/-- If [c is positive](hyp:hc) and [u is at least $c(1+r^2)^{-α}$](hyp:h),
then [the reciprocal of u is at most $c^{-1}(1+r^2)^α$](goal). -/
lemma inverse_spectral (r α c u : ℝ) (hc : 0 < c)
    (h : c*(1+r^2)^(-α) ≤ u) : u⁻¹ ≤ c⁻¹*(1+r^2)^α := by
  have hb : 0 < (1+r^2)^(-α) := Real.rpow_pos_of_pos (by positivity) _
  have hi := one_div_le_one_div_of_le (mul_pos hc hb) h
  simpa only [one_div,mul_inv,Real.rpow_neg (by positivity : (0:ℝ)≤1+r^2),inv_inv] using hi
end Papers.CateLrNov22.Prior.NativeFourier.TIPacketSpectralBound
