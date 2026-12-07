module
public import Papers.CateLrNov22.Prior.Helpers.MercerSamplingFlat
public import Papers.CateLrNov22.Prior.Helpers.MercerSamplingScale

/-! Sampling-family case (a), using the initial Mercer modes and the polynomial cutoff. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal

/-- If [the square root of the kernel diagonal is bounded by kappa](hyp:hdiag),
[the ordered Mercer eigenvalues satisfy the two-sided polynomial capacity bounds with
exponent p and constants cLambda and CLambda](hyp:hcap), and [every RKHS function
has the supplied Mercer expansion](hyp:hexpand), then [there are positive constants
cR, CR, Gamma and cS such that, for every positive radius Rstar and all sufficiently
large positive sample sizes n, a finite initial Mercer family satisfies the localized
L2 packing conditions and its square-root size-to-sample ratio is at least
cS times Rstar to the power p/(1+p) times n to the power -1/(2(1+p))](goal). -/
lemma mercer_sampling_families (X H : Type*) [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (PX : Measure X) [IsProbabilityMeasure PX] (p cLambda CLambda kappa : ℝ)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer PX data})
    (hdiag : ∀ x, Real.sqrt (StatLean.NonparametricStatistics.scalarKernel H x x) ≤ kappa)
    (hcap : assumption_capacity_two_sided (mercer_system PX eigen).1 p cLambda CLambda)
    (hexpand : assumption_pin_20 PX (mercer_system PX eigen)) :
    ∃ cR CR Gamma cS : ℝ, 0 < cR ∧ 0 < CR ∧ 0 < Gamma ∧ 0 < cS ∧
      ∀ Rstar : ℝ, 0 < Rstar → ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → 1 ≤ n →
        ∃ J : ℕ, ∃ psi : Fin J → H, ∃ Lambda : ℝ,
          assumption_localized_rkhs_packing_family PX 2 n J psi cR CR Gamma Lambda Rstar ∧
          cS*Rstar^(p/(1+p))*(n : ℝ)^(-1/(2*(1+p))) ≤ Real.sqrt (J/(n : ℝ)) := by
  let data := mercer_system PX eigen
  have hd : orderedMercer PX data := eigen.2
  have hp : 0 < p := hcap.1
  have hc : 0 < cLambda := hcap.2.2.1
  have hlow (j : ℕ) : cLambda*((j+1 : ℕ) : ℝ)^(-1/p) ≤ data.1 j :=
    (hcap.2.2.2.2 j).1
  have hpos (j : ℕ) : 0 < data.1 j :=
    lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)) (hlow j)
  obtain ⟨D, hD, hscale⟩ := mercer_sampling_scale p cLambda hp hc
  refine ⟨1, 1, 1, Real.sqrt D, by norm_num, by norm_num, by norm_num,
    Real.sqrt_pos.2 hD, ?_⟩
  intro Rstar hRstar
  obtain ⟨n0, hn0⟩ := hscale Rstar hRstar
  refine ⟨n0, ?_⟩
  intro n hn hn1
  obtain ⟨J, hJ, hcount, hbudget⟩ := hn0 n hn hn1
  refine ⟨J, fun j => data.2 j, 1/data.1 (J-1), ?_,
    polynomial_sampling_size p D Rstar J n hD hRstar hp hn1 hcount⟩
  refine ⟨hJ, by norm_num, by norm_num, by norm_num, div_pos one_pos (hpos _),
    mercer_sampling_flat PX data hd hpos J hJ, ?_⟩
  have hjpos : (0 : ℝ) < J := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hJ)
  have hlo : cLambda*(J : ℝ)^(-1/p) ≤ data.1 (J-1) := by
    simpa only [Nat.sub_add_cancel hJ] using hlow (J-1)
  have hinv : 1/data.1 (J-1) ≤ (J : ℝ)^(1/p)/cLambda := by
    calc
      1/data.1 (J-1) ≤ 1/(cLambda*(J : ℝ)^(-1/p)) :=
        one_div_le_one_div_of_le (by positivity) hlo
      _ = (J : ℝ)^(1/p)/cLambda := by
        rw [neg_div, Real.rpow_neg hjpos.le]
        field_simp
  exact (mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg J)).trans hbudget

end Papers.CateLrNov22.Prior
