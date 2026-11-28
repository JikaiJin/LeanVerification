module
public import Papers.CateLrNov22.Helpers.Fourier.SpectralVersion
public import Papers.CateLrNov22.Prior.Helpers.TiledNative

/-! Pointwise support separation for the native tiled construction.

The Prior assembly exports only almost-everywhere separation, which cannot imply
pointwise separation on an arbitrary restriction domain. We reuse its grid,
normalized energy and physical norm lemmas, retaining their pointwise supports.
-/

public section

namespace Papers.CateLrNov22
open MeasureTheory StatLean.NonparametricStatistics Prior
open scoped BigOperators ENNReal Topology
noncomputable section

-- @node: nativeRestrictionTiling_pointwise
/-- If [a continuous positive semidefinite kernel profile is represented by an
everywhere positive, measurable, integrable spectral density](hyp:hK), [the density
is bounded above and below by positive constants times (1 + squared frequency
norm) to the power minus α, with α above half the dimension](hyp:hS), and [the
design has a measurable density bounded above and away from zero on a bounded
measurable domain with nonempty interior and null boundary](hyp:hD), then [the
restricted native RKHS admits packets with pointwise disjoint supports and
restriction norm at most one: for all sufficiently small positive τ, their
number is at least a positive constant times τ to the power −d/α, their design
L2 norms are bounded above and below by positive constants times τ, their L1
norms by positive constants times τ to the power 1 + d/(2α), and their essential
suprema by a constant times τ to the power 1 − d/(2α); the squared restriction
norm of any linear combination is bounded by a fixed constant times the sum of
squared coefficients](goal). -/
lemma nativeRestrictionTiling_pointwise {d : ℕ}
    (Phi mu : Euclid d → ℝ) [Fact (IsKernelFun (fun x y => Phi (x - y)))]
    (alpha cMinus cPlus cX CX : ℝ) (PX : Measure (Euclid d)) [IsProbabilityMeasure PX]
    (Omega : Set (Euclid d)) (pX : Euclid d → ℝ)
    (hK : Prior.assumption_ti_packet_kernel d Phi mu)
    (hS : Prior.assumption_ti_packet_spectrum d mu alpha cMinus cPlus)
    (hD : Prior.assumption_ti_packet_domain d PX Omega pX cX CX) :
    restrictionTiling d PX Omega (Prior.matern_rkhs d Phi Omega)
      (Prior.nativeRestrictionNorm d Phi Omega) ((d : ℝ)/(2*alpha)) := by
  classical
  obtain ⟨phi, hfb, hfs, hfc, hI1, hI2⟩ := ti_packet_profile_exists d
  obtain ⟨c0, hc0, henergy⟩ :=
    tiled_normalized_restriction_energy Phi mu alpha cMinus cPlus hK hS phi Omega
  obtain ⟨L, hL, hgrid⟩ := tiled_physical_grid_family Omega hD.2.2.1 phi hfc hfs
  have hm : 0 < cX := hD.2.2.2.2.1
  have hM : 0 < CX := hm.trans_le hD.2.2.2.2.2.1
  have halpha : 0 < alpha := (div_nonneg (Nat.cast_nonneg d) (by norm_num)).trans_lt hS.1
  let c2 := Real.sqrt (cX*c0^2*(∫ x, (phi x)^2))
  let C2 := Real.sqrt (CX*c0^2*(∫ x, (phi x)^2))
  let c1 := cX*c0*(∫ x, phi x)
  let C1 := CX*c0*(∫ x, phi x)
  have hc2 : 0 < c2 := Real.sqrt_pos.mpr (by positivity)
  have hC2 : 0 < C2 := Real.sqrt_pos.mpr (by positivity)
  have hc1 : 0 < c1 := by dsimp [c1]; positivity
  have hC1 : 0 < C1 := by dsimp [C1]; positivity
  have hcut : 0 < min L 1 := lt_min hL zero_lt_one
  refine ⟨(min L 1)^alpha, (L/2)^d, 1, c2, C2, c1, C1, c0,
    Real.rpow_pos_of_pos hcut _, pow_pos (by positivity) _, zero_lt_one,
    hc2, hC2, hc1, hC1, hc0, ?_⟩
  intro tau htau htau0
  let eps := tau^alpha⁻¹
  have heps : 0 < eps := Real.rpow_pos_of_pos htau _
  have heps0 : eps ≤ min L 1 :=
    (Real.rpow_inv_le_iff_of_pos htau.le hcut.le halpha).mpr htau0
  have hepsL : eps ≤ L := heps0.trans (min_le_left _ _)
  have heps1 : eps ≤ 1 := heps0.trans (min_le_right _ _)
  have hTau : eps^alpha = tau := Real.rpow_inv_rpow htau.le halpha.ne'
  have hpow (r : ℝ) : tau^r = eps^(alpha*r) := by
    rw [← hTau, ← Real.rpow_mul heps.le]
  have hcountpow : eps^(-(d : ℝ)) = tau^(-2*((d : ℝ)/(2*alpha))) := by
    rw [hpow]
    congr 1
    field_simp
  have h1pow : eps^(alpha+(d : ℝ)/2) = tau^(1+(d : ℝ)/(2*alpha)) := by
    rw [hpow]
    congr 1
    field_simp
  have hinfpow : eps^(alpha-(d : ℝ)/2) = tau^(1-(d : ℝ)/(2*alpha)) := by
    rw [hpow]
    congr 1
    field_simp
  obtain ⟨N, centers, F, hcount, hF, hsupp, hdisjoint⟩ := hgrid eps heps hepsL
  let amp := c0*eps^(alpha-(d : ℝ)/2)
  let g : Fin N → Euclid d → ℝ := fun k x => amp*F k x
  let h : Fin N → Omega → ℝ := fun k x => g k x.1
  have hamp : 0 < amp := mul_pos hc0 (Real.rpow_pos_of_pos heps _)
  have hg (k) : Continuous (g k) := by fun_prop
  have hsum := henergy (Fin N) eps heps heps1 centers F hF hdisjoint
  have hsingle (k : Fin N) : h k ∈ matern_rkhs d Phi Omega ∧
      nativeRestrictionNorm d Phi Omega (h k)^2 ≤ 1 := by
    simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0)] using
      hsum (fun j => if j=k then 1 else 0)
  refine ⟨N, h, ?_, ?_, ?_, ?_⟩
  · rw [← hcountpow]
    exact hcount
  · intro k
    have hsupport : Function.support (fun x => amp*phi (eps⁻¹ • (x-centers k))) ⊆ Omega := by
      intro x hx
      apply hsupp k
      apply subset_closure
      change F k x ≠ 0
      intro hz
      exact hx (by
        change amp*phi (eps⁻¹ • (x-centers k)) = 0
        rw [← hF k x, hz, mul_zero])
    have hNorms := ti_normalized_physical_bounds Omega PX pX cX CX hD
      phi phi.continuous hfc hfb (centers k) eps c0 c0 alpha amp
      heps hc0 hc0 hamp le_rfl le_rfl hsupport
    dsimp only at hNorms
    have hgval : (fun x => amp*phi (eps⁻¹ • (x-centers k))) = g k := by
      funext x
      dsimp [g]
      rw [hF k x]
    rw [hgval] at hNorms
    rcases hNorms with ⟨hm1, hm2, hmtop, hlo2, hup2, hlo1, hup1, hinf⟩
    have he (r : ℝ≥0∞) : eLpNorm (h k) r (PX.comap Subtype.val) = eLpNorm (g k) r PX :=
      ti_restricted_eLpNorm hD (g k) (hg k) r
    have hreal (r : ℝ≥0∞) : populationNorm (PX.comap Subtype.val) r (h k) =
        populationNorm PX r (g k) := congrArg ENNReal.toReal (he r)
    refine ⟨(hsingle k).1, ?_, (hg k).measurable.comp measurable_subtype_coe,
      ?_, ?_, ?_, ?_, ?_⟩
    · nlinarith [(hsingle k).2]
    · rw [hreal, ← hTau]
      exact hlo2
    · apply (normBound_toReal_iff _ _ _ _ (by positivity)).mpr
      rw [he, hreal, ← hTau]
      exact ⟨hm2.eLpNorm_lt_top, hup2⟩
    · rw [hreal, ← h1pow]
      exact hlo1
    · apply (normBound_toReal_iff _ _ _ _ (by positivity)).mpr
      rw [he, hreal, ← h1pow]
      exact ⟨hm1.eLpNorm_lt_top, hup1⟩
    · change eLpNorm (h k) ⊤ (PX.comap Subtype.val) ≤ _
      rw [he, ← hinfpow]
      exact hinf
  · intro j k hjk
    apply Set.disjoint_left.mpr
    intro x hxj hxk
    have hx : h j x ≠ 0 ∧ h k x ≠ 0 := ⟨hxj, hxk⟩
    have hj : x.1 ∈ tsupport (F j) := subset_closure (by
      change F j x.1 ≠ 0
      intro hz
      exact hx.1 (by change amp*F j x.1 = 0; rw [hz, mul_zero]))
    have hk : x.1 ∈ tsupport (F k) := subset_closure (by
      change F k x.1 ≠ 0
      intro hz
      exact hx.2 (by change amp*F k x.1 = 0; rw [hz, mul_zero]))
    exact Set.disjoint_left.mp (hdisjoint hjk) hj hk
  · intro b
    simpa only [one_mul] using (hsum b).2


end
end Papers.CateLrNov22
