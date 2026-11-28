module
public import Papers.CateLrNov22.Prior.Helpers.RKHSLearners
public import Papers.CateLrNov22.Prior.Helpers.FlatHypercubeLower
public import Papers.CateLrNov22.Prior.Helpers.SamplingFamilies
public import Papers.CateLrNov22.Prior.Helpers.SamplingLower
public import Papers.CateLrNov22.Prior.Helpers.SamplingFamilyScale

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

/-- In [positive dimension](hyp:hd), for [a population norm exponent](hyp:r)
[at least two](hyp:hr), assume [a positive RKHS radius](hyp:hR),
[positive confidence error](hyp:hg) [below one half](hyp:hg1), and
[the separable continuous-kernel RKHS setup with bounded kernel diagonal](hyp:hk).
Then [under the polynomial spectral sampling assumptions with the polynomial
sampling formula, or the Gaussian assumptions with the Gaussian sampling formula,
a positive constant bounds the local minimax risk below by that constant times
the smaller of the regression radius and the sampling scale at any positive
interior RKHS radius at most R, for sufficiently large samples, measurable bounded
reference pairs with nondegenerate projection, positive regression radii, and
nonnegative propensity radii](goal). -/
theorem rkhs_sampling_lb (hd : 1 ≤ d) (r : ℝ≥0∞) (hr : 2 ≤ r) (R c gamma kappa : ℝ)
    (hR : 0 < R) (hg : 0 < gamma) (hg1 : gamma < 1/2) (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
    (p cLambda CLambda sigma : ℝ) :
    let data := mercer_system (cubeMeasure d) eigen
    ∀ S : ℝ → ℕ → ℝ,
      ((assumption_rkhs_sampling_polynomial_case (H := H) (cubeMeasure d) data.1 r p cLambda CLambda ∧
        S = fun (rhoH : ℝ) (n : ℕ) => rhoH^(p/(1+p))*(n : ℝ)^(-1/(2*(1+p)))) ∨
       (assumption_lr_minimax_gaussian_case d sigma (H := H) ∧
        S = fun (rhoH : ℝ) (n : ℕ) => (n : ℝ)^(-1/2:ℝ)*gauss_scale (n*rhoH^2)^((d : ℝ)/2))) →
    ∃ a : ℝ, 0 < a ∧ ∀ rhoH : ℝ, 0 < rhoH → rhoH ≤ R →
      ∃ n0 : ℕ, ∀ ref : Candidate (Cube d), measurablePair ref →
      assumption_estimator_bounded (cubeMeasure d) c ref →
      assumption_projection_nondegenerate (H := H) (cubeMeasure d) R rhoH ref.2 →
      ∀ n : ℕ, n0 ≤ n → 1 ≤ n → ∀ eg em : ℝ, 0 < eg → 0 ≤ em →
        ENNReal.ofReal (a*min eg (S rhoH n)) ≤
          local_minimax_risk n gamma r c eg em ref (ballProjection H kappa R hk hR) := by
  dsimp only
  intro S hcase
  by_cases hc : 0 < c ∧ c < 1/4
  · obtain ⟨cR, CR, Gamma, B, hcR, hCR, hGamma, hB, hfamily⟩ :=
      sampling_case_families hd r hr R c kappa p cLambda CLambda sigma hR hc.1 hk eigen S hcase
    obtain ⟨cg, hcg, hpack⟩ := sampling_lower_from_family r hr R c gamma kappa cR CR
      hR hc.1 hc.2 hg hg1 hk hcR hCR
    refine ⟨cg*min (1/Gamma) B, mul_pos hcg (lt_min (by positivity) hB), ?_⟩
    intro rhoH hrho hrhoR
    obtain ⟨n0, hn0⟩ := hfamily rhoH hrho hrhoR
    refine ⟨n0, ?_⟩
    intro ref href hmarg hproj n hn hn1 eg em heg hem
    obtain ⟨hS, J, psi, Lambda, hfam, hscale⟩ := hn0 n hn hn1
    have hlower := hpack rhoH hrho ref href hmarg hproj n hn1 eg em heg hem
      J psi Gamma Lambda hfam
    apply le_trans _ hlower
    apply ENNReal.ofReal_le_ofReal
    have hh := mul_le_mul_of_nonneg_left
      (sampling_min_rate eg (S rhoH n) (Real.sqrt (J/(n : ℝ))) Gamma B
        heg.le hS hGamma hB hscale) hcg.le
    simpa only [mul_assoc] using hh
  · refine ⟨1, zero_lt_one, fun rhoH hrho hrhoR => ⟨0, ?_⟩⟩
    intro ref href hmarg
    exact False.elim (hc ⟨hmarg.1, hmarg.2.1⟩)

end
end Papers.CateLrNov22.Prior
