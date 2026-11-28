module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Kernel
public import Papers.CateLrNov22.Helpers.Localization
public import Papers.CateLrNov22.Prior.Helpers.FlatHypercubeLower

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

-- PRIOR: Papers.CateLrNov22.Prior.localized_rkhs_packing
-- @node: lem:localized-rkhs-packing
/-- For [a positive failure probability](hyp:hg) [below one half](hyp:hg1), [a positive KL comparison constant](hyp:hKL), and [positive lower](hyp:hcR) [and upper flat-family constants](hyp:hCR), [there is a positive constant, uniform over dimensions, RKHSs, and observation spaces, such that every positive-radius local class with exponent at least two, a positive sample size, the quadratic product-law KL bound, and a flat family has minimax L² error quantile at least that constant times the smaller of the local radius divided by the flat-family norm constant and the square root of family size divided by sample size](goal). -/
lemma Results.localizedRkhsPacking (gamma CKL cR CR : ℝ) -- @realizes C_{\rm KL}(positive uniform pairwise product-law KL constant)
    (hg : 0 < gamma) (hg1 : gamma < 1/2) (hKL : 0 < CKL) (hcR : 0 < cR) (hCR : 0 < CR) :
    ∃ cg : ℝ, 0 < cg ∧ ∀ (d : ℕ) (H Z : Type*) [MeasurableSpace Z]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
      (hk : Assumptions.rkhsSetup H) (PX : Measure (Cube d)) [IsProbabilityMeasure PX] (P : H → Measure Z) -- @realizes P_f(function-indexed one-observation probability laws)
      (r : ℝ≥0∞) (R0 ci t : ℝ) (n J : ℕ) (psi : Fin J → H) (Gamma Lambda : ℝ), -- @realizes t(positive Lr radius of the local function class) ; @realizes R_0(fixed strictly positive Hilbert norm bound) ; @realizes c_\infty(fixed strictly positive population essential-supremum bound)
      2 ≤ r → 0 < R0 → 0 < ci → 0 < t → 1 ≤ n →
      Assumptions.flatKl PX r R0 ci t CKL n P →
      Assumptions.flatFamily PX r n J psi cR CR Gamma Lambda
        (flatRadius R0 ci (kernelBound H)) →
      ENNReal.ofReal (cg*min (t/Gamma) (Real.sqrt (J/(n : ℝ)))) ≤
        ⨅ T : {T : (Fin n → Z) → L2 PX // Measurable T},
          ⨆ f ∈ Prior.auxiliaryClass PX r R0 ci t,
            Prior.nonnegativeQuantile (sampleLaw (P f) n) (1-gamma)
              (fun s => ‖T.1 s-Prior.kernelL2 PX f‖) := by
  obtain ⟨cg, hcg, hpacking⟩ :=
    Prior.localized_rkhs_packing gamma CKL cR CR hg hg1 hKL hcR hCR
  refine ⟨cg, hcg, ?_⟩
  intro d H Z _ _ _ _ _ hk PX _ P r R0 ci t n J psi Gamma Lambda
    hr hR0 hci ht hn hkl hfamily
  have hsetup := priorKernelSetup H hk
  apply hpacking (Cube d) H Z PX P r R0 ci (kernelBound H) t n J psi Gamma Lambda
    hr hR0 hci hsetup.2.2.1 ht hn
  · intro f
    first
    | fun_prop
    | exact (Prior.kernel_measurable_memLp_probability (PX := PX)
        (kernelBound H) hsetup f r).1
  · exact hsetup.2.2.2.1
  · exact hkl.1
  · refine ⟨hKL, ?_⟩
    intro f hf g hg'
    have hbound := hkl.2 f hf g hg'
    simpa only [EReal.toENNReal_coe, EReal.real_coe_toENNReal] using
      EReal.toENNReal_le_toENNReal hbound
  · exact hfamily

end
end Papers.CateLrNov22
