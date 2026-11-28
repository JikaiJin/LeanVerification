module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Gaussian.Definitions
public import Papers.CateLrNov22.Prior.Helpers.GaussianFeatures
public import Papers.CateLrNov22.Prior.Helpers.GaussianPacket

/-! Current paper statements over the preserved Prior development. -/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open scoped ENNReal BigOperators Topology
noncomputable section

-- PRIOR: Papers.CateLrNov22.Prior.gaussian_packet
-- @node: prop:gaussian-packet
/-- In [positive dimension](hyp:hd), with [positive Gaussian bandwidth](hyp:hsigma), [there are positive constants such that at every integer order m at least two the canonical Gaussian packet is nonnegative, has RKHS norm at most the exponential of a constant times m times log of e plus m, has population L¹ norm comparable to m to the power minus twice the dimension and L² norm comparable to m to the power minus the dimension, and has essential supremum bounded above and away from zero](goal). -/
theorem Results.gaussianPacket (d : ℕ) (hd : 1 ≤ d) (sigma : ℝ) (hsigma : 0 < sigma) :
    letI : Fact (0 < sigma) := ⟨hsigma⟩
    ∃ C c1 C1 c2 C2 ci Ci : ℝ,
      0 < C ∧ 0 < c1 ∧ 0 < C1 ∧ 0 < c2 ∧ 0 < C2 ∧ 0 < ci ∧ 0 < Ci ∧
      ∀ m : ℕ, 2 ≤ m →
        let F := Prior.GaussianPacket.packetMember d sigma m
        (∀ x, 0 ≤ F x) ∧ ‖F‖ ≤ Real.exp (C*m*Real.log (Real.exp 1+m)) ∧
        c1*(m : ℝ)^(-2*(d : ℝ)) ≤ Prior.kernelNorm (cubeMeasure d) 1 F ∧
        Prior.normBound (cubeMeasure d) 1 (fun x => F x) (C1*(m : ℝ)^(-2*(d : ℝ))) ∧
        c2*(m : ℝ)^(-(d : ℝ)) ≤ Prior.kernelNorm (cubeMeasure d) 2 F ∧
        Prior.normBound (cubeMeasure d) 2 (fun x => F x) (C2*(m : ℝ)^(-(d : ℝ))) ∧
        ci ≤ Prior.kernelNorm (cubeMeasure d) ⊤ F ∧ Prior.normBound (cubeMeasure d) ⊤ (fun x => F x) Ci := by
  let : Fact (0 < sigma) := ⟨hsigma⟩
  obtain ⟨a, ha, b, hb, ci, hci, C, hC, hpacket⟩ :=
    Prior.GaussianPacket.gaussian_packet d sigma
  refine ⟨C, a, b, Real.sqrt a, Real.sqrt b, ci, 1,
    hC, ha, hb, Real.sqrt_pos.mpr ha, Real.sqrt_pos.mpr hb, hci, zero_lt_one, ?_⟩
  intro m hm
  obtain ⟨hnonneg, hmem, h1lo, h1hi, h2lo, h2hi, hinflo, hinfhi, hnorm, _⟩ :=
    hpacket m hm
  have hexp1 : (m : ℝ) ^ (-2 * (d : ℝ)) = ((m : ℝ) ^ (2 * d))⁻¹ := by
    rw [show -2 * (d : ℝ) = -((2 * d : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg (Nat.cast_nonneg m), Real.rpow_natCast]
  have hexp2 : (m : ℝ) ^ (-(d : ℝ)) = ((m : ℝ) ^ d)⁻¹ := by
    rw [Real.rpow_neg (Nat.cast_nonneg m), Real.rpow_natCast]
  have hbounds (p : ℝ≥0∞) (B : ℝ) (hB : 0 ≤ B)
      (h : Prior.GaussianPacket.packetNorm d sigma m p ≤ B) :
      Prior.normBound (cubeMeasure d) p
        (fun x => Prior.GaussianPacket.packetMember d sigma m x) B := by
    apply (Prior.normBound_toReal_iff _ _ _ _ hB).2
    exact ⟨(hmem p).eLpNorm_lt_top, h⟩
  refine ⟨hnonneg, hnorm, ?_, ?_, ?_, ?_, hinflo, hbounds ⊤ 1 zero_le_one hinfhi⟩
  · simpa only [hexp1, div_eq_mul_inv, Prior.kernelNorm, Prior.populationNorm,
      Prior.GaussianPacket.packetNorm] using h1lo
  · apply hbounds _ _ (by positivity)
    simpa only [hexp1, div_eq_mul_inv] using h1hi
  · simpa only [hexp2, div_eq_mul_inv, Prior.kernelNorm, Prior.populationNorm,
      Prior.GaussianPacket.packetNorm] using h2lo
  · apply hbounds _ _ (by positivity)
    simpa only [hexp2, div_eq_mul_inv] using h2hi

/-- In [dimension d](hyp:d), with [Gaussian bandwidth sigma](hyp:σ) [that is positive](hyp:hσ), the [canonical Gaussian packet](goal) of [integer order m](hyp:m) is the Gaussian RKHS realization of the Gaussian weight times the tensor product of the packet polynomials. -/
abbrev gaussianPacket := @Prior.GaussianPacket.packetMember -- @realizes F_m(canonical Gaussian realization of the weight times the tensor product of those packet polynomials)

end
end Papers.CateLrNov22
