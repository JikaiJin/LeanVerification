module
public import Papers.CateLrNov22.Prior.Helpers.PeriodicTiledRealization
public import Papers.CateLrNov22.Prior.Helpers.PeriodicPacketNorms
public import Papers.CateLrNov22.Prior.Helpers.TiledGeometry

/-! Assembly of the periodic tiled packet from physical bumps and uniform Fourier energy.
This assembly still depends on the open periodic_space_identification obligation.
-/

public section

set_option linter.style.whitespace false

namespace Papers.CateLrNov22.Prior
open MeasureTheory StatLean.NonparametricStatistics
open scoped BigOperators ENNReal
noncomputable section

/-- For [smoothness s](hyp:s) [greater than half the dimension](hyp:hs),
[the periodic RKHS under the uniform cube measure satisfies the tiled packet
assumption with exponent $d/(2s)$: at every sufficiently small positive scale,
there are sufficiently many functions with disjoint supports, the required L1,
L2 and essential-supremum bounds, and a uniform bound on the RKHS energy of
every linear combination](goal). -/
theorem tiled_packet_periodic {d : ℕ} (s : ℝ) (hs : (d : ℝ)/2 < s) :
    assumption_tiled_packet (cubeMeasure d) (PeriodicH d s hs) ((d : ℝ)/(2*s)) := by
  classical
  obtain ⟨phi, hfb, hfs, hfc, hI1, hI2⟩ := ti_packet_profile_exists d
  obtain ⟨c0, hc0, henergy⟩ := periodic_tiled_normalized_realization phi s hs
  let Omega : Set (Euclid d) := {x | ∀ j, x j ∈ Set.Ioo (0 : ℝ) 1}
  have hopen : IsOpen Omega := by
    have ho : IsOpen (⋂ j : Fin d, {x : Euclid d | x j ∈ Set.Ioo (0 : ℝ) 1}) :=
      isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (by fun_prop)
    simpa only [Omega, Set.ofPred_forall] using ho
  have hOmega : (interior Omega).Nonempty := by
    rw [hopen.interior_eq]
    refine ⟨WithLp.toLp 2 (fun _ => (1/2 : ℝ)), ?_⟩
    intro j
    norm_num
  obtain ⟨L, hL, hgrid⟩ := tiled_physical_grid_family Omega hOmega phi hfc hfs
  have hspos : 0 < s := (by positivity : (0 : ℝ) ≤ (d : ℝ)/2).trans_lt hs
  let c2 := Real.sqrt (c0^2*(∫ x, (phi x)^2))
  let c1 := c0*(∫ x, phi x)
  have hc2 : 0 < c2 := Real.sqrt_pos.mpr (by positivity)
  have hc1 : 0 < c1 := by dsimp only [c1]; positivity
  have hcut : 0 < min L 1 := lt_min hL zero_lt_one
  refine ⟨(min L 1)^s, (L/2)^d, 1, c2, c2, c1, c1, c0,
    Real.rpow_pos_of_pos hcut _, pow_pos (by positivity) _, zero_lt_one,
    hc2, hc2, hc1, hc1, hc0, ?_⟩
  intro tau htau htau0
  let eps := tau^s⁻¹
  have heps : 0 < eps := Real.rpow_pos_of_pos htau _
  have heps0 : eps ≤ min L 1 :=
    (Real.rpow_inv_le_iff_of_pos htau.le hcut.le hspos).mpr htau0
  have hepsL : eps ≤ L := heps0.trans (min_le_left _ _)
  have heps1 : eps ≤ 1 := heps0.trans (min_le_right _ _)
  have hTau : eps^s = tau := Real.rpow_inv_rpow htau.le hspos.ne'
  have hpow (r : ℝ) : tau^r = eps^(s*r) := by
    rw [← hTau, ← Real.rpow_mul heps.le]
  have hcountpow : eps^(-(d : ℝ)) = tau^(-2*((d : ℝ)/(2*s))) := by
    rw [hpow]
    congr 1
    field_simp
  have h1pow : eps^(s+(d : ℝ)/2) = tau^(1+(d : ℝ)/(2*s)) := by
    rw [hpow]
    congr 1
    field_simp
  have hinfpow : eps^(s-(d : ℝ)/2) = tau^(1-(d : ℝ)/(2*s)) := by
    rw [hpow]
    congr 1
    field_simp
  obtain ⟨N, centers, F, hcount, hF, hsupp, hdisjoint⟩ := hgrid eps heps hepsL
  obtain ⟨h, hval, hsum⟩ := henergy (Fin N) eps heps heps1 centers F hF hdisjoint hsupp
  have hsingle (k : Fin N) : ‖h k‖^2 ≤ 1 := by
    simpa only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0)] using
      hsum (fun j => if j=k then 1 else 0)
  refine ⟨N, h, ?_, ?_, ?_, ?_⟩
  · rw [← hcountpow]
    exact hcount
  · intro j k hjk
    have hzero : {x : Cube d | h j x ≠ 0 ∧ h k x ≠ 0} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hj : cubeEuclid d x ∈ tsupport (F j) := subset_closure (by
        change F j (cubeEuclid d x) ≠ 0
        intro hz
        exact hx.1 (by rw [hval, hz, mul_zero]))
      have hk : cubeEuclid d x ∈ tsupport (F k) := subset_closure (by
        change F k (cubeEuclid d x) ≠ 0
        intro hz
        exact hx.2 (by rw [hval, hz, mul_zero]))
      exact Set.disjoint_left.mp (hdisjoint hjk) hj hk
    rw [hzero, measure_empty]
  · intro k
    have hphysical := periodic_packet_physical_norms phi (F k) (centers k) eps c0 s
      heps hc0 hfb (hF k) (fun x hx j => Set.Ioo_subset_Icc_self (hsupp k hx j))
      (fun x => h k x) (hval k)
    rcases hphysical with ⟨hm1, hm2, hnorm1, hnorm2, hinf⟩
    have hm : AEStronglyMeasurable (fun x => h k x) (cubeMeasure d) := hm2.1
    refine ⟨?_, hm, ?_, ?_, ?_, ?_, ?_⟩
    · nlinarith [hsingle k, norm_nonneg (h k)]
    · change c2*tau ≤ populationNorm (cubeMeasure d) 2 (fun x => h k x)
      rw [hnorm2, hTau]
    · apply (normBound_toReal_iff _ _ _ _ (by positivity)).mpr
      refine ⟨hm2.eLpNorm_lt_top, ?_⟩
      rw [hnorm2, hTau]
    · change c1*tau^(1+(d : ℝ)/(2*s)) ≤ populationNorm (cubeMeasure d) 1 (fun x => h k x)
      rw [hnorm1, h1pow]
    · apply (normBound_toReal_iff _ _ _ _ (by positivity)).mpr
      refine ⟨hm1.eLpNorm_lt_top, ?_⟩
      rw [hnorm1, h1pow]
    · rw [← hinfpow]
      exact hinf
  · intro b
    simpa only [one_mul] using hsum b

end
end Papers.CateLrNov22.Prior
