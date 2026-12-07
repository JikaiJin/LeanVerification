module
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import Papers.CateLrNov22.Prior.Helpers.GaussianPacket

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators Topology
noncomputable section
variable (d : ℕ) (hd : 1 ≤ d) (sigma : ℝ) (hsigma : 0 < sigma)
include hd hsigma

/-- In positive dimension, with positive Gaussian bandwidth,
if [Gaussian feature truncations converge in RKHS norm](hyp:hconv), then
[there are uniform positive constants such that for each integer m at least two
there is a nonnegative Gaussian RKHS function with native norm at most
exp(C m log(e + m)), L1 norm comparable to m to the power −2d, L2 norm comparable
to m to the power −d, and essential supremum bounded above and away from zero;
its L2-to-L1 norm ratio is comparable to m to the power d and its
supremum-to-L1 norm ratio is at most a constant times m to the power 2d](goal). -/
theorem gaussian_packet (hconv : assumption_pin_22 d sigma) :
    ∃ C c1 C1 c2 C2 ci Ci cr Cr Cir : ℝ,
      0 < C ∧ 0 < c1 ∧ 0 < C1 ∧ 0 < c2 ∧ 0 < C2 ∧ 0 < ci ∧ 0 < Ci ∧
      0 < cr ∧ 0 < Cr ∧ 0 < Cir ∧
      ∀ m : ℕ, 2 ≤ m → ∃ F : GaussianH d sigma,
        (∀ x, 0 ≤ RKHS.coeCLM ℝ F x) ∧ ‖F‖ ≤ Real.exp (C*m*Real.log (Real.exp 1+m)) ∧
        c1*(m : ℝ)^(-2*(d : ℝ)) ≤ kernelNorm (cubeMeasure d) 1 F ∧
        normBound (cubeMeasure d) 1 (fun x => RKHS.coeCLM ℝ F x) (C1*(m : ℝ)^(-2*(d : ℝ))) ∧
        c2*(m : ℝ)^(-(d : ℝ)) ≤ kernelNorm (cubeMeasure d) 2 F ∧
        normBound (cubeMeasure d) 2 (fun x => RKHS.coeCLM ℝ F x) (C2*(m : ℝ)^(-(d : ℝ))) ∧
        ci ≤ kernelNorm (cubeMeasure d) ⊤ F ∧ normBound (cubeMeasure d) ⊤ (fun x => RKHS.coeCLM ℝ F x) Ci ∧
        cr*(m : ℝ)^d ≤ kernelNorm (cubeMeasure d) 2 F/kernelNorm (cubeMeasure d) 1 F ∧
        kernelNorm (cubeMeasure d) 2 F/kernelNorm (cubeMeasure d) 1 F ≤ Cr*(m : ℝ)^d ∧
        kernelNorm (cubeMeasure d) ⊤ F/kernelNorm (cubeMeasure d) 1 F ≤ Cir*(m : ℝ)^(2*d) := by
  letI : Fact (0 < sigma) := ⟨hsigma⟩
  obtain ⟨a, ha, b, hb, cInf, hcInf, C, hC, h⟩ := GaussianPacket.gaussian_packet d sigma
  refine ⟨C, a, b, Real.sqrt a, Real.sqrt b, cInf, 1,
    Real.sqrt a / b, Real.sqrt b / a, 1 / a,
    hC, ha, hb, Real.sqrt_pos.mpr ha, Real.sqrt_pos.mpr hb, hcInf,
    by norm_num, div_pos (Real.sqrt_pos.mpr ha) hb,
    div_pos (Real.sqrt_pos.mpr hb) ha, div_pos one_pos ha, ?_⟩
  intro m hm
  obtain ⟨hn, hmem, h1, h2, h3, h4, h5, h6, hnorm, hpos, hr1, hr2, hr3⟩ := h m hm
  have hp1 : (m : ℝ)^(-2*(d : ℝ)) = ((m : ℝ)^(2*d))⁻¹ := by
    rw [show -2*(d : ℝ) = -((2*d : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg (Nat.cast_nonneg m), Real.rpow_natCast]
  have hp2 : (m : ℝ)^(-(d : ℝ)) = ((m : ℝ)^d)⁻¹ := by
    rw [Real.rpow_neg (Nat.cast_nonneg m), Real.rpow_natCast]
  have hupper (r : ℝ≥0∞) (B : ℝ) (hB : 0 ≤ B)
      (hbound : GaussianPacket.packetNorm d sigma m r ≤ B) :
      normBound (cubeMeasure d) r
        (fun x => RKHS.coeCLM ℝ (GaussianPacket.packetMember d sigma m) x) B := by
    apply (normBound_toReal_iff _ _ _ _ hB).mpr
    exact ⟨(hmem r).eLpNorm_lt_top, hbound⟩
  refine ⟨GaussianPacket.packetMember d sigma m, hn, hnorm, ?_, ?_, ?_, ?_, h5,
    hupper ⊤ 1 zero_le_one h6, hr1, hr2, hr3⟩
  · simpa only [hp1, div_eq_mul_inv, GaussianPacket.packetNorm, kernelNorm, populationNorm] using h1
  · apply hupper _ _ (by positivity)
    simpa only [hp1, div_eq_mul_inv] using h2
  · simpa only [hp2, div_eq_mul_inv, GaussianPacket.packetNorm, kernelNorm, populationNorm] using h3
  · apply hupper _ _ (by positivity)
    simpa only [hp2, div_eq_mul_inv] using h4

end
end Papers.CateLrNov22.Prior
