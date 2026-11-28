module
public import Papers.CateLrNov22.Prior.Helpers.MercerInterpolation

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

/-- For [a spectral exponent p](hyp:p), [a polynomial eigenvalue bound CLambda](hyp:CLambda),
and [an eigenfunction bound Bphi](hyp:Bphi), [there is a positive interpolation
constant, uniform over probability spaces and RKHSs, such that any ordered
Mercer system with the specified polynomial eigenvalue decay, bounded
eigenfunctions, and Hilbert-space reconstruction satisfies the following bound:
every RKHS function's essential supremum is at most this constant times its RKHS
norm to the power p times its population L2 norm to the power $1-p$](goal). -/
lemma bounded_eigen_interp (p CLambda Bphi : ℝ) : ∃ CInfinity : ℝ, 0 < CInfinity ∧
    ∀ (X H : Type) [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] [RKHS ℝ H X ℝ] (PX : Measure X) [IsProbabilityMeasure PX]
      (data : (ℕ → ℝ) × (ℕ → H)),
      orderedMercer PX data → capacityAt data.1 p CLambda →
      assumption_bounded_eigen_interp_eigenfunctions PX data Bphi →
      assumption_pin_20 PX data → assumption_l_infty PX H p CInfinity := by
  let C : ℝ := 1 + |Bphi| *
    (Real.sqrt 2 * max 1 ((Real.sqrt CLambda)^p) + Real.sqrt (CLambda / (1-p)))
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro X H _ _ _ _ _ PX _ data hd hcap hb hexpand
  refine ⟨hC, ?_⟩
  intro f
  by_cases hf : f = 0
  · subst f
    unfold normBound
    rw [RKHS.coe_zero, eLpNorm_zero]
    exact bot_le
  have hR : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have ht : 0 < ‖kernelL2 PX f‖ :=
    norm_pos_iff.mpr (orderedMercer_L2_ne_zero PX data hexpand f hf)
  have hD : 0 ≤ CLambda / (1-p) := div_nonneg hcap.2.2.1.le (by linarith [hcap.2.1])
  have hkappa : 0 < Real.sqrt CLambda := Real.sqrt_pos.mpr hcap.2.2.1
  have hae : ∀ᵐ x ∂PX,
      |f x| ≤ C * ‖f‖^p * kernelNorm PX 2 f^(1-p) := by
    filter_upwards [orderedMercer_eigenfunctions_bound_ae PX data hd Bphi hb] with x hx
    have hsplit (N : ℕ) (hN : 1 ≤ N) :=
      orderedMercer_polynomial_split_bound PX data hd hexpand p CLambda hcap
        Bphi hb.1 f N hN x hx
    have h := PolynomialInterpolation.interpolation_numeric |f x| ‖f‖ ‖kernelL2 PX f‖
      Bphi (CLambda / (1-p)) (Real.sqrt CLambda) p hR ht hb.1 hD hkappa
      hcap.1 hcap.2.1 (orderedMercer_embedding_le PX data hd p CLambda hcap f) hsplit
    simpa only [C, abs_of_nonneg hb.1, orderedMercer_norm_L2 PX data hexpand f] using h
  unfold normBound
  rw [eLpNorm_exponent_top]
  exact eLpNormEssSup_le_of_ae_bound (hae.mono fun x hx => by
    simpa only [Real.norm_eq_abs] using hx)
end Papers.CateLrNov22.Prior
