module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Kernel
public import Papers.CateLrNov22.Prior.Helpers.GaussianSpectralLower

/-! Current paper statements over the preserved Prior development. -/

public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open StatLean.NonparametricStatistics
open scoped ENNReal BigOperators Topology
noncomputable section

-- PRIOR: Papers.CateLrNov22.Prior.gauss_spectrum
-- @node: prop:gauss-spectrum
/-- In [positive dimension](hyp:hd), with [positive Gaussian bandwidth](hyp:hs), [the eigenvalues of the padded Mercer system under uniform cube design lie between positive constant multiples of exponentials whose negative exponents are positive constants times the eigenvalue index to the power reciprocal dimension times log of e plus that index; this holds at every index starting from one](goal). -/
theorem Results.gaussSpectrum (d : ℕ) (hd : 1 ≤ d) (sigma : ℝ) (hs : 0 < sigma) : -- @realizes \sigma(fixed strictly positive Gaussian bandwidth)
    let data := paddedMercer (Prior.GaussianH d sigma) (gaussianCurrentSetup d sigma hs)
    ∃ c1 C1 C2 c2 : ℝ, 0 < c1 ∧ 0 < C1 ∧ 0 < C2 ∧ 0 < c2 ∧ ∀ j : ℕ, -- @realizes j(zero-based representation of the positive ordered spectral index j plus one) ; @realizes c_1(positive lower spectral prefactor uniform over every positive eigenvalue index) ; @realizes C_1(positive lower spectral exponential comparison constant) ; @realizes c_2(positive upper spectral exponential comparison constant) ; @realizes C_2(positive upper spectral prefactor)
      c1*Real.exp (-C1*((j+1 : ℕ) : ℝ)^(1/(d : ℝ))*Real.log (Real.exp 1+(j+1))) ≤ data.1.1 j ∧
      data.1.1 j ≤ C2*Real.exp (-c2*((j+1 : ℕ) : ℝ)^(1/(d : ℝ))*Real.log (Real.exp 1+(j+1))) := by
  obtain ⟨C2, c2, hC2, hc2, hupper⟩ := Prior.gaussian_mercer_upper d hd sigma hs
  obtain ⟨c1, C1, hc1, hC1, hlower⟩ := Prior.gaussian_mercer_lower d hd sigma hs
  refine ⟨c1, C1, C2, c2, hc1, hC1, hC2, hc2, fun j => ?_⟩
  exact ⟨by simpa only [Nat.cast_add, Nat.cast_one] using
      hlower (paddedMercer (Prior.GaussianH d sigma) (gaussianCurrentSetup d sigma hs)) j,
    hupper (paddedMercer (Prior.GaussianH d sigma) (gaussianCurrentSetup d sigma hs)) j⟩

end
end Papers.CateLrNov22
