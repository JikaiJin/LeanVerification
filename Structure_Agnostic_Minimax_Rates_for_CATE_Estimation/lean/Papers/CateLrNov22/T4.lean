module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.BinaryModel
public import Papers.CateLrNov22.Helpers.Kernel
public import Papers.CateLrNov22.Helpers.Localization
public import Papers.CateLrNov22.Helpers.Projection
public import Papers.CateLrNov22.Helpers.Testing
public import Papers.CateLrNov22.Prior.Helpers.Experiments
public import Papers.CateLrNov22.Prior.Helpers.GaussianFeatures
public import Papers.CateLrNov22.Prior.Helpers.Kernel
public import Papers.CateLrNov22.Prior.Helpers.Rates
public import Papers.CateLrNov22.Prior.T4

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

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

-- PRIOR: Papers.CateLrNov22.Prior.rkhs_sampling_lb
-- @node: prop:rkhs-sampling-lb
/-- For [a population norm exponent](hyp:r), suppose [the covariate dimension is positive](hyp:hd), [the exponent is at least two](hyp:hr), [the RKHS radius is positive](hyp:hR), [the failure probability is positive](hyp:hg) [and below one half](hyp:hg1), and [the RKHS is separable with a continuous nonzero kernel](hyp:hk). Then [under tiled-packet assumptions, or two-sided polynomial capacity when the exponent equals two, or the Gaussian kernel assumptions, there is a positive constant such that for every positive interior radius up to the RKHS radius, every measurable bounded reference pair with a nondegenerate projection has local minimax risk at least that constant times the smaller of the positive regression error radius and the corresponding polynomial or Gaussian sampling scale, uniformly over nonnegative propensity radii and sufficiently large positive sample sizes](goal). -/
theorem Results.rkhsSamplingLb (hd : 1 ≤ d) (r : ℝ≥0∞) (hr : 2 ≤ r) (R c gamma : ℝ)
    (hR : 0 < R) (hg : 0 < gamma) (hg1 : gamma < 1/2) (hk : Assumptions.rkhsSetup H)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer (cubeMeasure d) data})
    (p cLambda CLambda sigma : ℝ) :
    let data := mercer_system (cubeMeasure d) eigen
    ∀ S : ℝ → ℕ → ℝ,
      ((((Assumptions.tiledPacketIndex p ∧ Assumptions.tiledPacket (H := H) (cubeMeasure d) p) ∨
        (r = 2 ∧ Assumptions.capacityTwoSided data.1 p cLambda CLambda)) ∧
        S = fun (rhoH : ℝ) (n : ℕ) => rhoH^(p/(1+p))*(n : ℝ)^(-1/(2*(1+p)))) ∨
       (assumption_lr_minimax_gaussian_case d sigma (H := H) ∧
        S = fun (rhoH : ℝ) (n : ℕ) => (n : ℝ)^(-1/2:ℝ)*gauss_scale (n*rhoH^2)^((d : ℝ)/2))) →
    ∃ a : ℝ, 0 < a ∧ ∀ rhoH : ℝ, 0 < rhoH → rhoH ≤ R →
      ∃ n0 : ℕ, ∀ ref : Candidate (Cube d), measurablePair ref →
      Assumptions.estimatorBounded (cubeMeasure d) c ref →
      Assumptions.projectionNondegenerate (H := H) (cubeMeasure d) R rhoH ref.2 →
      ∀ n : ℕ, n0 ≤ n → 1 ≤ n → ∀ eg em : ℝ, 0 < eg → 0 ≤ em →
        ENNReal.ofReal (a*min eg (S rhoH n)) ≤
          localMinimaxRisk n gamma r c eg em ref (ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR) := by
  dsimp only
  intro S hcase
  apply Prior.rkhs_sampling_lb hd r hr R c gamma (kernelBound H) hR hg hg1
    (priorKernelSetup H hk) eigen p cLambda CLambda sigma S
  rcases hcase with ⟨hpoly, hS⟩ | hgauss
  · refine Or.inl ⟨?_, hS⟩
    rcases hpoly with ⟨hindex, htiled⟩ | hcap
    · exact Or.inl ⟨hindex, tiledPacket_to_prior (cubeMeasure d) p htiled⟩
    · exact Or.inr hcap
  · exact Or.inr hgauss

end
end Papers.CateLrNov22
