module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.BinaryModel
public import Papers.CateLrNov22.Helpers.Kernel
public import Papers.CateLrNov22.Helpers.Linear
public import Papers.CateLrNov22.Helpers.Testing
public import Papers.CateLrNov22.Prior.Helpers.ProductLower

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

-- PRIOR: Papers.CateLrNov22.Prior.generic_product_lower_bound_rkhs, Papers.CateLrNov22.Prior.generic_product_lower_bound_blp
-- @node: lem:generic-product-lower
/-- For [a population norm exponent](hyp:r), suppose [the covariate dimension is positive](hyp:hd), [the population
norm exponent is at least two](hyp:hr), [the overlap margin is positive](hyp:hc)
[and below one quarter](hyp:hc1), [the tail probability is positive](hyp:hg)
[and below one half](hyp:hg1), [the regression and propensity error radii are
nonnegative](hyp:heg,hem), [there is at least one observation](hyp:hn),
[the propensity perturbation is measurable](hyp:hu), [the outcome perturbation
is measurable](hyp:hv), and [the perturbations satisfy the lower-experiment
Lr and essential supremum bounds](hyp:h). Then [for every positive-radius ball in a separable RKHS with
continuous kernel nonzero somewhere, and for every measurable finite feature
map with square-integrable coordinates and positive definite second-moment
matrix, the local minimax quantile risk around the constant reference after
the corresponding projection is at least one quarter of the projected
population L² norm of twice the product of the perturbations](goal). -/
lemma Results.genericProductLower {d : ℕ} (hd : 1 ≤ d) (r : ℝ≥0∞) (hr : 2 ≤ r)
    (c gamma eg em : ℝ) (hc : 0 < c) (hc1 : c < 1/4) (hg : 0 < gamma) (hg1 : gamma < 1/2)
    (heg : 0 ≤ eg) (hem : 0 ≤ em) (n : ℕ) (hn : 1 ≤ n) (u v : Cube d → ℝ) -- @realizes u(bounded measurable scalar factors of the nuisance product) -- @realizes v(bounded measurable scalar factors of the nuisance product)
    (hu : Measurable u) (hv : Measurable v) (h : Assumptions.lrLowerConstraints r c eg em u v) :
    (∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [RKHS ℝ H (Cube d) ℝ] (R : ℝ) (hR : 0 < R) (hk : Assumptions.rkhsSetup H),
      ENNReal.ofReal ((1/4)*‖Prior.ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR
        (Prior.candidateTarget (fun _ => 1/2, fun a x => if a then 2*u x*v x else 0))‖) ≤
      localMinimaxRisk n gamma r c eg em (Prior.constantPair (Cube d))
        (Prior.ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR)) ∧
    (∀ (k : ℕ) (eta : Cube d → Euclid k), Measurable eta → linearClass (cubeMeasure d) eta →
      ENNReal.ofReal ((1/4)*‖Prior.featureProjection (cubeMeasure d) eta
        (Prior.candidateTarget (fun _ => 1/2, fun a x => if a then 2*u x*v x else 0))‖) ≤
      localMinimaxRisk n gamma r c eg em (Prior.constantPair (Cube d))
        (Prior.featureProjection (cubeMeasure d) eta)) := by
  have hpoint (proj : L2 (cubeMeasure d) → L2 (cubeMeasure d)) :
      ENNReal.ofReal ((1/4)*‖proj
        (Prior.candidateTarget (fun _ => 1/2, fun a x => if a then 2*u x*v x else 0))‖) ≤
      Prior.generic_product_lower r c eg em proj := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/4)]
    norm_num only [ENNReal.ofReal_div_of_pos, ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat]
    unfold Prior.generic_product_lower
    gcongr
    exact le_iSup_of_le u (le_iSup_of_le v (le_iSup_of_le h le_rfl))
  constructor
  · intro H _ _ _ _ R hR hk
    exact (hpoint _).trans
      (Prior.generic_product_lower_bound_rkhs hd r hr R c gamma (kernelBound H) eg em
        hR hc hc1 hg hg1 heg hem (priorKernelSetup H hk) n hn)
  · intro k eta heta hlinear
    exact (hpoint _).trans
      (Prior.generic_product_lower_bound_blp hd r hr k eta heta
        hlinear.moments.1 hlinear.moments.2 c gamma eg em hc hc1 hg hg1 heg hem n hn)

end
end Papers.CateLrNov22
