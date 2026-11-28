module
public import Papers.CateLrNov22.Prior.Helpers.TIProfileBounds

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory StatLean.NonparametricStatistics
open scoped ENNReal BigOperators Topology
noncomputable section
variable (d : ℕ) (hd : 1 ≤ d)
include hd

/-- In positive dimension, assume [a continuous positive definite
stationary kernel profile represented by its positive integrable spectral density](hyp:hkernel),
[two-sided polynomial spectral decay of order α above half the dimension](hyp:hspectrum),
and [a bounded measurable domain with nonempty interior, null boundary, and design
density bounded above and away from zero](hyp:hdomain). Then [there are uniform
positive constants such that every sufficiently small positive dilation ε admits
a measurable restricted native-space function of norm at most one, with L2 norm
comparable to ε to the power α, L1 norm comparable to ε to the power α plus half
the dimension, sup norm bounded by a constant times ε to the power α minus half
the dimension, and L1 norm comparable to its L2 norm to the power 1 + d/(2α)](goal). -/
theorem ti_packet (Phi mu : Euclid d → ℝ) [Fact (IsKernelFun (fun x y => Phi (x-y)))]
    (alpha cMinus cPlus cX CX : ℝ) (PX : Measure (Euclid d)) [IsProbabilityMeasure PX]
    (Omega : Set (Euclid d)) (pX : Euclid d → ℝ)
    (hkernel : assumption_ti_packet_kernel d Phi mu)
    (hspectrum : assumption_ti_packet_spectrum d mu alpha cMinus cPlus)
    (hdomain : assumption_ti_packet_domain d PX Omega pX cX CX) :
    assumption_pin_35 d Phi PX Omega alpha := by
  obtain ⟨f, hfb, hfs, hfc, hI1, hI2⟩ := ti_packet_profile_exists d
  obtain ⟨b, B, hb, hB, hFamily⟩ := ti_normalized_bump_family hd Phi mu
    alpha cMinus cPlus hkernel hspectrum f (fun x => (hfb x).1) hfs hI1 hfc
  obtain ⟨x0, r, hr, hball⟩ := bump_placement d Omega hdomain.2.2.1
  have hm : 0 < cX := hdomain.2.2.2.2.1
  have hM : 0 < CX := hm.trans_le hdomain.2.2.2.2.2.1
  have halpha : 0 < alpha := (div_nonneg (Nat.cast_nonneg d) (by norm_num)).trans_lt hspectrum.1
  let I1 := ∫ x, f x
  let I2 := ∫ x, (f x)^2
  let c2 := Real.sqrt (cX*b^2*I2)
  let C2 := Real.sqrt (CX*B^2*I2)
  let c1 := cX*b*I1
  let C1 := CX*B*I1
  let t := 1+(d:ℝ)/(2*alpha)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hc2 : 0 < c2 := Real.sqrt_pos.mpr (by dsimp [I2]; positivity)
  have hC2 : 0 < C2 := Real.sqrt_pos.mpr (by dsimp [I2]; positivity)
  have hc1 : 0 < c1 := by dsimp [c1, I1]; positivity
  have hC1 : 0 < C1 := by dsimp [C1, I1]; positivity
  have hC2pow : 0 < C2^t := Real.rpow_pos_of_pos hC2 _
  have hc2pow : 0 < c2^t := Real.rpow_pos_of_pos hc2 _
  refine ⟨min r 1, c2, C2, c1, C1, B, c1/(C2^t), C1/(c2^t),
    lt_min hr zero_lt_one, hc2, hC2, hc1, hC1, hB,
    div_pos hc1 hC2pow, div_pos hC1 hc2pow, ?_⟩
  intro a ha ha0
  have ha1 : a ≤ 1 := ha0.trans (min_le_right r 1)
  have har : a ≤ r := ha0.trans (min_le_left r 1)
  obtain ⟨F, amp, hFnorm, hamp, hloAmp, hupAmp, hF⟩ := hFamily x0 a ha ha1
  let g : Euclid d → ℝ := fun x => amp*f (a⁻¹ • (x-x0))
  let h : Omega → ℝ := fun x => g x.1
  have hg : Continuous g := by fun_prop
  have hSupp : Function.support g ⊆ Omega := by
    intro x hx
    have hne : f (a⁻¹ • (x-x0)) ≠ 0 := by
      intro hz
      exact hx (by change amp*f (a⁻¹ • (x-x0)) = 0; rw [hz, mul_zero])
    have hh := hfs (subset_closure (show a⁻¹ • (x-x0) ∈ Function.support f from hne))
    rw [Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ha.le), ← div_eq_inv_mul] at hh
    have hxball : x ∈ Metric.ball x0 r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsmall : ‖x-x0‖ / a < 1 := hh.trans (by norm_num)
      exact ((div_lt_one ha).mp hsmall).trans_le har
    exact interior_subset (hball (subset_closure hxball))
  have hNorms := ti_normalized_physical_bounds Omega PX pX cX CX hdomain
    f f.continuous hfc hfb x0 a b B alpha amp ha hb hB hamp hloAmp hupAmp hSupp
  dsimp only at hNorms
  rcases hNorms with ⟨h1, h2, htop, hlo2, hup2, hlo1, hup1, hinf⟩
  have he (q : ℝ≥0∞) : eLpNorm h q (PX.comap Subtype.val) = eLpNorm g q PX :=
    ti_restricted_eLpNorm hdomain g hg q
  have hreal (q : ℝ≥0∞) : populationNorm (PX.comap Subtype.val) q h =
      populationNorm PX q g := congrArg ENNReal.toReal (he q)
  have hNorm : nativeRestrictionNorm d Phi Omega h ≤ 1 :=
    (nativeRestrictionNorm_le d Phi Omega h F (fun x => hF x.1)).trans hFnorm
  have hb2 : normBound (PX.comap Subtype.val) 2 h (C2*a^alpha) := by
    apply (normBound_toReal_iff _ _ _ _ (by positivity)).mpr
    rw [he, hreal]
    exact ⟨h2.eLpNorm_lt_top, hup2⟩
  have hb1 : normBound (PX.comap Subtype.val) 1 h (C1*a^(alpha+(d:ℝ)/2)) := by
    apply (normBound_toReal_iff _ _ _ _ (by positivity)).mpr
    rw [he, hreal]
    exact ⟨h1.eLpNorm_lt_top, hup1⟩
  refine ⟨h, ⟨F, fun x => hF x.1⟩, hNorm, ?_, ?_, hb2, ?_, hb1, ?_, ?_, ?_⟩
  · exact hg.measurable.comp measurable_subtype_coe
  · rw [hreal]; exact hlo2
  · rw [hreal]; exact hlo1
  · change eLpNorm h ⊤ (PX.comap Subtype.val) ≤ _
    rw [he]
    exact hinf
  · rw [hreal, hreal]
    have hpow := Real.rpow_le_rpow ENNReal.toReal_nonneg hup2 ht
    rw [Real.mul_rpow hC2.le (Real.rpow_nonneg ha.le _)] at hpow
    rw [ti_packet_ratio_power a alpha d ha halpha] at hpow
    calc
      _ ≤ (c1/(C2^t))*(C2^t*a^(alpha+(d:ℝ)/2)) :=
        mul_le_mul_of_nonneg_left hpow (div_nonneg hc1.le hC2pow.le)
      _ = c1*a^(alpha+(d:ℝ)/2) := by field_simp
      _ ≤ _ := hlo1
  · rw [hreal, hreal]
    have hpow := Real.rpow_le_rpow (mul_nonneg hc2.le (Real.rpow_nonneg ha.le _)) hlo2 ht
    rw [Real.mul_rpow hc2.le (Real.rpow_nonneg ha.le _)] at hpow
    rw [ti_packet_ratio_power a alpha d ha halpha] at hpow
    calc
      _ ≤ C1*a^(alpha+(d:ℝ)/2) := hup1
      _ = (C1/(c2^t))*(c2^t*a^(alpha+(d:ℝ)/2)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (div_nonneg hC1.le hc2pow.le)

end
end Papers.CateLrNov22.Prior
