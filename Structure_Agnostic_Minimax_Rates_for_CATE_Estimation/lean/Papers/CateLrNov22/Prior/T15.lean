module
public import Papers.CateLrNov22.Prior.T14
public import Papers.CateLrNov22.Prior.Helpers.SobolevNativeComparison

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

/-- In positive dimension, for [a nonnegative Sobolev order](hyp:s)
[above half the dimension](hyp:hs),
assume [a bounded measurable domain with nonempty interior, null boundary, and
design density bounded above and away from zero](hyp:hdomain), and
[a continuous stationary kernel with positive integrable spectral density bounded
above and below by multiples of (1 + squared frequency norm) to minus the Sobolev
order](hyp:hkernel). Then [the stationary kernel and spectral assumptions hold,
the restricted native space equals the Sobolev restriction space with equivalent
norms, d/(2s) lies strictly between zero and one, and the restriction space admits
localized functions with L2 norm comparable to τ, L1 norm comparable to τ to the
power 1 + d/(2s), and sup norm bounded by a constant times τ to the power
1 − d/(2s), uniformly for small positive τ](goal). -/
theorem sobolev_as_propti (Phi mu : Euclid d → ℝ) [Fact (IsKernelFun (fun x y => Phi (x-y)))]
    (s : {s : ℝ // 0 ≤ s}) (hs : (d : ℝ)/2 < s.1) (cMinus cPlus cX CX : ℝ)
    (PX : Measure (Euclid d)) [IsProbabilityMeasure PX] (Omega : Set (Euclid d)) (pX : Euclid d → ℝ)
    (hdomain : assumption_sobolev_as_propti_domain d PX Omega pX cX CX)
    (hkernel : assumption_sobolev_as_propti_kernel d Phi mu s.1 cMinus cPlus) :
    assumption_ti_packet_kernel d Phi mu ∧ assumption_ti_packet_spectrum d mu s.1 cMinus cPlus ∧
    matern_rkhs d Phi Omega = sobolevRestriction d s hs Omega ∧
    (∃ c1 c2 : ℝ, 0 < c1 ∧ 0 < c2 ∧ ∀ f ∈ sobolevRestriction d s hs Omega,
      c1*sobolevRestrictionNorm d s hs Omega f ≤ nativeRestrictionNorm d Phi Omega f ∧
      nativeRestrictionNorm d Phi Omega f ≤ c2*sobolevRestrictionNorm d s hs Omega f) ∧
    (0 < (d : ℝ)/(2*s.1) ∧ (d : ℝ)/(2*s.1) < 1) ∧
    restrictionLocalization d PX Omega (matern_rkhs d Phi Omega)
      (nativeRestrictionNorm d Phi Omega) ((d : ℝ)/(2*s.1)) := by
  have hspos : 0 < s.1 := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ (d : ℝ)/2) hs
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
  have hp : 0 < (d : ℝ)/(2*s.1) ∧ (d : ℝ)/(2*s.1) < 1 :=
    ⟨div_pos hdpos (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩
  refine ⟨hkernel.1, hkernel.2,
    matern_sobolev_restrictions_eq Phi mu s hs cMinus cPlus hkernel Omega,
    matern_sobolev_restriction_norms Phi mu s hs cMinus cPlus hkernel Omega, hp, ?_⟩
  obtain ⟨eps0, c2, C2, c1, C1, Ci, cr, Cr, heps0, hc2, hC2, hc1, hC1,
    hCi, hcr, hCr, hpacket⟩ :=
    ti_packet d hd Phi mu s.1 cMinus cPlus cX CX PX Omega pX hkernel.1 hkernel.2 hdomain
  refine ⟨eps0^s.1, c2, C2, c1, C1, Ci, Real.rpow_pos_of_pos heps0 _,
    hc2, hC2, hc1, hC1, hCi, ?_⟩
  intro tau htau htau0
  let eps := tau^(s.1)⁻¹
  have heps : 0 < eps := Real.rpow_pos_of_pos htau _
  have hepscap : eps ≤ eps0 := by
    have h := Real.rpow_le_rpow htau.le htau0 (inv_pos.mpr hspos).le
    have he : (eps0^s.1)^(s.1)⁻¹ = eps0 := by
      rw [← Real.rpow_mul heps0.le, mul_inv_cancel₀ hspos.ne', Real.rpow_one]
    exact h.trans_eq he
  have hpow : eps^s.1 = tau ∧
      eps^(s.1+(d : ℝ)/2) = tau^(1+(d : ℝ)/(2*s.1)) ∧
      eps^(s.1-(d : ℝ)/2) = tau^(1-(d : ℝ)/(2*s.1)) := by
    dsimp only [eps]
    constructor
    · rw [← Real.rpow_mul htau.le, inv_mul_cancel₀ hspos.ne', Real.rpow_one]
    constructor <;> rw [← Real.rpow_mul htau.le] <;> congr 1 <;> field_simp <;> ring
  obtain ⟨h, hmem, hnorm, hmeas, hlo2, hup2, hlo1, hup1, hinf, _⟩ :=
    hpacket eps heps hepscap
  rw [hpow.1] at hlo2 hup2
  rw [hpow.2.1] at hlo1 hup1
  rw [hpow.2.2] at hinf
  exact ⟨h, hmem, hnorm, hmeas, hlo2, hup2, hlo1, hup1, hinf⟩

end
end Papers.CateLrNov22.Prior
