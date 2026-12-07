module
public import Papers.CateLrNov22.Prior.Helpers.TiledSamplingFlat
public import Papers.CateLrNov22.Prior.Helpers.TiledSamplingScale

/-! Sampling-family case (b), with uniform constants and every exponent up to infinity. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators

/-- If [the tiled packet exponent p lies strictly between zero and one](hyp:hexp) and
[the RKHS admits uniformly bounded disjoint packet families at every sufficiently small
positive scale, with size at least a constant times the scale to power minus twice p and
an all-coefficient Hilbert energy bound](hyp:htiled), then [there are positive uniform L2,
signed-sum, and size constants such that every norm exponent at least two, including
infinity, and every positive RKHS radius admit localized packing families for all
sufficiently large positive sample sizes; the square root of the ratio of family size to
sample size is at least the size constant times the radius to power p divided by one
plus p, times sample size to power minus one divided by twice one plus p](goal). -/
lemma tiled_sampling_families (X H : Type*) [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (PX : Measure X) [IsProbabilityMeasure PX] (p : ℝ)
    (hexp : assumption_tiled_packet_exponent p) (htiled : assumption_tiled_packet PX H p) :
    ∃ cR CR Gamma cS : ℝ, 0 < cR ∧ 0 < CR ∧ 0 < Gamma ∧ 0 < cS ∧
      ∀ r : ℝ≥0∞, 2 ≤ r → ∀ Rstar : ℝ, 0 < Rstar → ∃ n0 : ℕ,
        ∀ n : ℕ, n0 ≤ n → 1 ≤ n →
          ∃ J : ℕ, ∃ psi : Fin J → H, ∃ Lambda : ℝ,
            assumption_localized_rkhs_packing_family PX r n J psi cR CR Gamma Lambda Rstar ∧
            cS*Rstar^(p/(1+p))*(n : ℝ)^(-1/(2*(1+p))) ≤ Real.sqrt (J/(n : ℝ)) := by
  classical
  obtain ⟨tau0, cN, CH, c2, C2, c1, C1, Ci, htau0, hcN, hCH, hc2, hC2,
    hc1, hC1, hCi, hfamily⟩ := htiled
  obtain ⟨D, hD, hscale⟩ := tiled_sampling_scale p tau0 cN CH hexp.1 htau0 hcN hCH
  have hcR : 0 < c2^2 := sq_pos_of_pos hc2
  have hCR : 0 < C2^2 := sq_pos_of_pos hC2
  have hGamma : 0 < Ci/Real.sqrt cN := div_pos hCi (Real.sqrt_pos.2 hcN)
  refine ⟨c2^2, C2^2, Ci/Real.sqrt cN, Real.sqrt D,
    hcR, hCR, hGamma, Real.sqrt_pos.2 hD, ?_⟩
  intro r hr Rstar hRstar
  obtain ⟨n0, hn0⟩ := hscale Rstar hRstar
  refine ⟨n0, ?_⟩
  intro n hn hn1
  obtain ⟨tau, htau, htauMax, hlarge, hbudget, hsize⟩ := hn0 n hn hn1
  obtain ⟨N, h, hcount, hd, hp, henergy⟩ := hfamily tau htau htauMax
  let J := ⌈cN*tau^(-2*p)⌉₊
  have hJN : J ≤ N := Nat.ceil_le.2 hcount
  let e : Fin J → Fin N := Fin.castLE hJN
  have he : Function.Injective e := Fin.castLE_injective hJN
  have hJcount : cN*tau^(-2*p) ≤ (J : ℝ) := Nat.le_ceil _
  have hJ : 1 ≤ J := by exact_mod_cast (hlarge.trans hJcount)
  have hd' : assumption_pin_17 PX (fun j => h (e j)) := by
    intro i j hij
    exact hd (e i) (e j) (fun h => hij (he h))
  have hp' (j : Fin J) := hp (e j)
  have henergy' := tiled_sampling_subfamily_energy h e he CH henergy
  have hflat := tiled_sampling_flat PX (fun j => h (e j)) p tau cN CH c2 C2 c1 C1 Ci
    htau hcN hc2 hC2 hCi hJcount hd' hp' henergy'
  refine ⟨J, fun j => tau⁻¹ • h (e j), CH/tau^2, ?_, ?_⟩
  · refine ⟨hJ, hcR, hCR, hGamma, by positivity, ?_, hbudget⟩
    refine ⟨hflat.1, ?_, hflat.2.2⟩
    intro omega
    refine ⟨(hflat.2.1 omega).1, ?_⟩
    have hm (j : Fin J) : MemLp (fun x => h (e j) x) 2 PX :=
      ⟨(hp' j).2.1, normBound_finite PX 2 _ _ (hp' j).2.2.2.1⟩
    have hsum : MemLp
        (fun x => (∑ j, sign (omega j) • (tau⁻¹ • h (e j))) x) 2 PX := by
      simp_rw [tiled_sampling_eval_sum]
      apply memLp_finsetSum
      intro j _
      simpa only [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul] using
        ((hm j).const_smul tau⁻¹).const_mul (sign (omega j))
    exact (eLpNorm_le_eLpNorm_of_exponent_le le_top hsum.aestronglyMeasurable).trans
      (hflat.2.1 omega).2
  · apply polynomial_sampling_size p D Rstar J n hD hRstar hexp.1 hn1
    rw [← hsize]
    exact hJcount

end Papers.CateLrNov22.Prior
