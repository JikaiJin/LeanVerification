module
public import Papers.CateLrNov22.Prior.Helpers.GeneralMercer
public import Papers.CateLrNov22.Prior.Helpers.TestingDefinitions
public import Papers.CateLrNov22.Prior.Helpers.KernelCases
public import Papers.CateLrNov22.Prior.Helpers.GaussianSampling
public import Papers.CateLrNov22.Prior.Helpers.MercerSampling
public import Papers.CateLrNov22.Prior.Helpers.TiledSampling

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal
/-- [Localized RKHS packing families with uniform sampling-rate lower bounds exist in
each of three settings](goal): an ordered Mercer system with a uniform diagonal kernel
bound, two-sided polynomial capacity bounds and
the Mercer reconstruction assumption at exponent two; a tiled packet system with its
admissible exponent at every norm exponent at least two; and a Gaussian kernel on a
positive-dimensional cube with positive bandwidth and convergence of rectangular feature
truncations in RKHS norm
at every norm exponent at least two. In each setting there are positive packing constants
and a positive size comparison constant, chosen before the positive effective radius,
such that for every sufficiently large positive sample size a packing family exists and
the square root of its dimension over sample size is at least the comparison constant
times the sampling rate: the effective radius to the power p divided by one plus p times
sample size to the power minus one over twice one plus p in the first two settings,
and inverse square root sample size times the Gaussian logarithmic scale at sample size
times squared effective radius to the power half the dimension in the Gaussian setting. -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma sampling_families :
    (∀ (X H : Type) [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] [RKHS ℝ H X ℝ] (PX : Measure X) [IsProbabilityMeasure PX]
      (p cLambda CLambda kappa : ℝ)
      (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer PX data})
      (hdiag : ∀ x, Real.sqrt (StatLean.NonparametricStatistics.scalarKernel H x x) ≤ kappa),
      let data := mercer_system PX eigen
      assumption_capacity_two_sided data.1 p cLambda CLambda →
      assumption_pin_20 PX data →
      ∃ cR CR Gamma cS : ℝ, 0 < cR ∧ 0 < CR ∧ 0 < Gamma ∧ 0 < cS ∧
      ∀ Rstar : ℝ, 0 < Rstar → ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → 1 ≤ n →
        ∃ J : ℕ, ∃ psi : Fin J → H, ∃ Lambda : ℝ,
          assumption_localized_rkhs_packing_family PX 2 n J psi cR CR Gamma Lambda Rstar ∧
          cS*Rstar^(p/(1+p))*(n : ℝ)^(-1/(2*(1+p))) ≤ Real.sqrt (J/(n : ℝ))) ∧
    (∀ (X H : Type) [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] [RKHS ℝ H X ℝ] (PX : Measure X) [IsProbabilityMeasure PX] (p : ℝ),
      assumption_tiled_packet_exponent p → assumption_tiled_packet PX H p →
      ∃ cR CR Gamma cS : ℝ, 0 < cR ∧ 0 < CR ∧ 0 < Gamma ∧ 0 < cS ∧
      ∀ r : ℝ≥0∞, 2 ≤ r → ∀ Rstar : ℝ, 0 < Rstar → ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → 1 ≤ n →
        ∃ J : ℕ, ∃ psi : Fin J → H, ∃ Lambda : ℝ,
          assumption_localized_rkhs_packing_family PX r n J psi cR CR Gamma Lambda Rstar ∧
          cS*Rstar^(p/(1+p))*(n : ℝ)^(-1/(2*(1+p))) ≤ Real.sqrt (J/(n : ℝ))) ∧
    (∀ (d : ℕ) (sigma : ℝ), 1 ≤ d → 0 < sigma → assumption_pin_22 d sigma →
      ∃ cR CR Gamma cS : ℝ, 0 < cR ∧ 0 < CR ∧ 0 < Gamma ∧ 0 < cS ∧
      ∀ r : ℝ≥0∞, 2 ≤ r → ∀ Rstar : ℝ, 0 < Rstar → ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → 1 ≤ n →
        ∃ J : ℕ, ∃ psi : Fin J → GaussianH d sigma, ∃ Lambda : ℝ,
          assumption_localized_rkhs_packing_family (cubeMeasure d) r n J psi cR CR Gamma Lambda Rstar ∧
          cS*(n : ℝ)^(-1/2:ℝ)*gauss_scale (n*Rstar^2)^((d : ℝ)/2) ≤ Real.sqrt (J/(n : ℝ))) := by
  exact ⟨mercer_sampling_families, tiled_sampling_families, gaussian_sampling_families⟩
end Papers.CateLrNov22.Prior
