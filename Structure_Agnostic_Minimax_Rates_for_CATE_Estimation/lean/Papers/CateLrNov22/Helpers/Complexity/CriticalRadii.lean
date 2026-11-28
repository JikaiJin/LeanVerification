module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Kernel
public import Papers.CateLrNov22.Helpers.Rates
public import Papers.CateLrNov22.Prior.Helpers.CriticalRadiusBounds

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

-- PRIOR: Papers.CateLrNov22.Prior.critical_radii
-- @node: lem:critical-radii
/-- In [positive dimension](hyp:hdim), under [the RKHS kernel setup assumptions](hyp:hk), with [positive RKHS and critical-radius constants](hyp:hR,hC0) and [at least one fold](hyp:hL), [the squared critical radius is eventually bounded, uniformly over confidence levels, by a constant times the sum of the sampling term and the log-confidence term: the sampling term is the RKHS radius to the power 2p/(1+p) times sample size to the power −1/(1+p) under the capacity condition, and the Gaussian scale at sample size times squared radius, raised to the dimension, divided by sample size in the Gaussian case](goal). -/
lemma Results.criticalRadii {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ] (hdim : 1 ≤ d) (hk : Assumptions.rkhsSetup H)
    (data : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer (cubeMeasure d) data})
    (R C0 : ℝ) (hR : 0 < R) (hC0 : 0 < C0) (L : ℕ) (hL : 1 ≤ L) (p Cl sigma : ℝ) :
    (Assumptions.capacityCond data.1.1 p Cl →
      ∃ C : ℝ, 0 < C ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ hn : 1 ≤ n,
        ∀ delta : ℝ, ∀ hd : 0 < delta, ∀ hd1 : delta < 1,
          (criticalRadius H hk (cubeMeasure d) data R C0 hR hC0 L n hL hn delta hd hd1).2^2 ≤
            C*(R^(2*p/(1+p))*(n : ℝ)^(-1/(1+p))+Real.log (8*L/delta)/n)) ∧
    (Prior.assumption_lr_minimax_gaussian_case d sigma (H := H) →
      ∃ C : ℝ, 0 < C ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ hn : 1 ≤ n,
        ∀ delta : ℝ, ∀ hd : 0 < delta, ∀ hd1 : delta < 1,
          (criticalRadius H hk (cubeMeasure d) data R C0 hR hC0 L n hL hn delta hd hd1).2^2 ≤
            C*(gaussScale (n*R^2)^d/n+Real.log (8*L/delta)/n))  := by
  have hnonzero : ∃ f : H, f ≠ 0 := by
    obtain ⟨x, y, hxy⟩ := hk.2.2
    refine ⟨kernelFun H y, ?_⟩
    intro hz
    apply hxy
    simp only [scalarKernel, hz, RKHS.coe_zero, Pi.zero_apply]
  have hprior := Prior.critical_radii hdim R C0 (kernelBound H) p Cl sigma
    hR hC0 L hL (priorKernelSetup H hk) data hnonzero
  simpa only [Assumptions.capacityCond, criticalRadius, gaussScale,
    Prior.mercer_system, Prior.assumption_pin_10, Real.rpow_natCast] using hprior

end
end Papers.CateLrNov22
