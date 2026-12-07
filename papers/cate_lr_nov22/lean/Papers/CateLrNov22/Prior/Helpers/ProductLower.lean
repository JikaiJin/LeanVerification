module
public import Papers.CateLrNov22.Prior.Helpers.TestingDefinitions
public import Papers.CateLrNov22.Prior.Helpers.Kernel
public import Papers.CateLrNov22.Prior.Helpers.Features
public import Papers.CateLrNov22.Prior.Helpers.MixtureCollision
public import Papers.CateLrNov22.Prior.Helpers.MixtureTesting
public import Papers.CateLrNov22.Prior.Helpers.PerturbationBounds
public import Papers.CateLrNov22.Prior.Helpers.ProductMixture

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

@[expose] public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false
-- The core construction is intentionally realized by a proof-valued def.
set_option linter.defProp false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators Topology
noncomputable section
variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

/-- In [positive covariate dimension](hyp:hd), for [an Lr exponent](hyp:r)
[at least two](hyp:hr), assume [a positive RKHS radius](hyp:hR),
[a positive overlap constant](hyp:hc) [below one quarter](hyp:hc1),
[a positive confidence level](hyp:hg) [below one half](hyp:hg1),
[nonnegative regression and propensity error radii](hyp:heg,hem),
[the separable RKHS setup with continuous kernel and its exact diagonal bound](hyp:hk),
and [at least one observation](hyp:hn). Then [the product lower bound for projection onto
the RKHS ball is no greater than the local minimax risk around the constant reference pair](goal). -/
lemma generic_product_lower_bound_rkhs (hd : 1 ≤ d) (r : ℝ≥0∞) (hr : 2 ≤ r)
    (R c gamma kappa eg em : ℝ) (hR : 0 < R) (hc : 0 < c) (hc1 : c < 1/4)
    (hg : 0 < gamma) (hg1 : gamma < 1/2) (heg : 0 ≤ eg) (hem : 0 ≤ em)
    (hk : assumption_rkhs_setup H kappa) (n : ℕ) (hn : 1 ≤ n) :
    generic_product_lower r c eg em (ballProjection H kappa R hk hR) ≤
      local_minimax_risk n gamma r c eg em (constantPair (Cube d)) (ballProjection H kappa R hk hR) := by
  have hzL : kernelL2 (cubeMeasure d) (0 : H) = 0 := by
    simp [kernelL2, RKHS.coe_zero]
  have hzero : ballProjection H kappa R hk hR 0 = 0 := by
    simpa only [hzL] using ballProjection_kernelL2 kappa R hk hR (0 : H)
      (by simpa only [norm_zero] using hR.le)
  exact generic_product_lower_bound_of_zero hd r c gamma eg em hc hc1 hg hg1 heg hem
    n (ballProjection H kappa R hk hR) hzero
/-- In [positive covariate dimension](hyp:hd), for [an Lr exponent](hyp:r)
[at least two](hyp:hr), suppose [the feature map is measurable](hyp:heta),
[each feature is square integrable](hyp:hmom), and [its population covariance satisfies
the BLP feature covariance assumption](hyp:hcov). With [a positive overlap constant](hyp:hc)
[below one quarter](hyp:hc1), [a positive confidence level](hyp:hg) [below one half](hyp:hg1),
[nonnegative regression and propensity error radii](hyp:heg,hem), and [at least one observation](hyp:hn),
[the product lower bound for feature-span projection is no greater than the local minimax risk
around the constant reference pair](goal). -/
lemma generic_product_lower_bound_blp (hd : 1 ≤ d) (r : ℝ≥0∞) (hr : 2 ≤ r)
    (k : ℕ) (eta : Cube d → Euclid k) (heta : Measurable eta)
    (hmom : ∀ j, MemLp (fun x => eta x j) 2 (cubeMeasure d))
    (hcov : assumption_lr_blp_feature_covariance (cubeMeasure d) eta)
    (c gamma eg em : ℝ) (hc : 0 < c) (hc1 : c < 1/4)
    (hg : 0 < gamma) (hg1 : gamma < 1/2) (heg : 0 ≤ eg) (hem : 0 ≤ em) (n : ℕ) (hn : 1 ≤ n) :
    generic_product_lower r c eg em (featureProjection (cubeMeasure d) eta) ≤
      local_minimax_risk n gamma r c eg em (constantPair (Cube d)) (featureProjection (cubeMeasure d) eta) := by
  have hzero : featureProjection (cubeMeasure d) eta 0 = 0 := by
    apply Causalean.Mathlib.Analysis.convexProj_eq_self
    exact (featureSpan (cubeMeasure d) eta).zero_mem
  exact generic_product_lower_bound_of_zero hd r c gamma eg em hc hc1 hg hg1 heg hem
    n (featureProjection (cubeMeasure d) eta) hzero
/-- In [positive covariate dimension](hyp:hd), for [an Lr exponent](hyp:r)
[at least two](hyp:hr), [overlap, confidence, regression-error, and propensity-error parameters](hyp:c,gamma,eg,em)
with [positive overlap](hyp:hc) [below one quarter](hyp:hc1), [positive confidence](hyp:hg)
[below one half](hyp:hg1), and [nonnegative error radii](hyp:heg,hem), and
[a sample size](hyp:n) [of at least one](hyp:hn), [the joint product lower-bound assertion](goal)
establishes the inequality against local minimax risk around the constant reference pair
[for every positive-radius RKHS ball satisfying the RKHS setup](step:1) and
[for every measurable, square-integrable feature map satisfying the BLP covariance assumption](step:2). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
def generic_product_lower_assertion (hd : 1 ≤ d) (r : ℝ≥0∞) (hr : 2 ≤ r)
    (c gamma eg em : ℝ) (hc : 0 < c) (hc1 : c < 1/4)
    (hg : 0 < gamma) (hg1 : gamma < 1/2) (heg : 0 ≤ eg) (hem : 0 ≤ em)
    (n : ℕ) (hn : 1 ≤ n) :
    (∀ (R kappa : ℝ) (hR : 0 < R) (hk : assumption_rkhs_setup H kappa),
      generic_product_lower r c eg em (ballProjection H kappa R hk hR) ≤
        local_minimax_risk n gamma r c eg em (constantPair (Cube d)) (ballProjection H kappa R hk hR)) ∧
    (∀ (k : ℕ) (eta : Cube d → Euclid k) (heta : Measurable eta)
      (hmom : ∀ j, MemLp (fun x => eta x j) 2 (cubeMeasure d))
      (hcov : assumption_lr_blp_feature_covariance (cubeMeasure d) eta),
      generic_product_lower r c eg em (featureProjection (cubeMeasure d) eta) ≤
        local_minimax_risk n gamma r c eg em (constantPair (Cube d)) (featureProjection (cubeMeasure d) eta)) :=
  ⟨fun R kappa hR hk => generic_product_lower_bound_rkhs hd r hr R c gamma kappa eg em
      hR hc hc1 hg hg1 heg hem hk n hn,
    fun k eta heta hmom hcov => generic_product_lower_bound_blp hd r hr k eta heta hmom hcov
      c gamma eg em hc hc1 hg hg1 heg hem n hn⟩
/-- For [an Lr exponent](hyp:r) [at least two](hyp:hr),
[a positive overlap constant](hyp:hc) [below one quarter](hyp:hc1), and
[nonnegative regression and propensity error radii](hyp:heg,hem),
[the product lower bound is finite for every nonempty closed convex projection target](goal). -/
lemma generic_product_lower_finite (r : ℝ≥0∞) (hr : 2 ≤ r) (c eg em : ℝ)
    (hc : 0 < c) (hc1 : c < 1/4) (heg : 0 ≤ eg) (hem : 0 ≤ em)
    (proj : MetricProjection (cubeMeasure d)) : generic_product_lower r c eg em proj < ⊤ := by
  classical
  let B : ℝ := 2*(c/4)*(c/8)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have htarget (u v : Cube d → ℝ)
      (h : assumption_lr_lower_constraints r c eg em u v) :
      ‖candidateTarget (fun _ => 1/2, fun a x => if a then 2*u x*v x else 0)‖ ≤ B := by
    have hnorm : eLpNorm (fun x => 2*u x*v x) 2 (cubeMeasure d) ≤ ENNReal.ofReal B := by
      rw [← (capped_product (cubeMeasure d) (c/4) (c/8)
        (by positivity) (by positivity) u v h.2.2.2.2.1 h.2.2.2.2.2.2).2]
      have hcap : ∀ᵐ x ∂cubeMeasure d,
          ‖2*capped (c/4) u x*capped (c/8) v x‖ ≤ B := by
        exact Filter.Eventually.of_forall fun x => by
          simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left
            (capped_bounds _ (by positivity) u x) (by norm_num))
            (capped_bounds _ (by positivity) v x) (abs_nonneg _) (by positivity)
      simpa only [measure_univ, ENNReal.one_rpow, one_mul] using
        (eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) hcap)
    simp only [candidateTarget, candidateTargetGeneral, Bool.false_eq_true, eq_self, ite_true, ite_false, sub_zero]
    split_ifs with hm
    · rw [Lp.norm_toLp]
      exact ENNReal.toReal_le_of_le_ofReal hB hnorm
    · simpa using hB
  have hsup : (⨆ u : Cube d → ℝ, ⨆ v : Cube d → ℝ,
      ⨆ (_ : assumption_lr_lower_constraints r c eg em u v),
        ENNReal.ofReal ‖proj (candidateTarget (fun _ => 1/2,
          fun a x => if a then 2*u x*v x else 0))‖) ≤
      ENNReal.ofReal (B+‖proj 0‖) := by
    refine iSup_le fun u => iSup_le fun v => iSup_le fun h => ?_
    apply ENNReal.ofReal_le_ofReal
    have hlip : ‖proj (candidateTarget (fun _ => 1/2,
        fun a x => if a then 2*u x*v x else 0))-proj 0‖ ≤
        ‖candidateTarget (fun _ => 1/2, fun a x => if a then 2*u x*v x else 0)‖ := by
      simpa only [projection, dist_eq_norm, sub_zero, NNReal.coe_one, one_mul] using
        (Causalean.Mathlib.Analysis.convexProj_lipschitz
          proj.1 proj.2.1 proj.2.2.1 proj.2.2.2).dist_le_mul
          (candidateTarget (fun _ => 1/2, fun a x => if a then 2*u x*v x else 0)) 0
    exact (norm_le_norm_sub_add _ _).trans (add_le_add (hlip.trans (htarget u v h)) le_rfl)
  unfold generic_product_lower
  exact lt_of_le_of_lt (mul_le_mul_right hsup _) (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)
/-- For [an Lr exponent](hyp:r) [at least two](hyp:hr),
[overlap and regression and propensity error parameters](hyp:c,eg,em) with
[positive overlap](hyp:hc) [below one quarter](hyp:hc1) and
[nonnegative error radii](hyp:heg,hem), and [a metric projection](hyp:proj),
[the product separation](goal) is the finite nonnegative real value of one quarter
of the supremum of projected product-target norms over the feasible perturbations. -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
def productSeparation (r : ℝ≥0∞) (hr : 2 ≤ r) (c eg em : ℝ)
    (hc : 0 < c) (hc1 : c < 1/4) (heg : 0 ≤ eg) (hem : 0 ≤ em)
    (proj : MetricProjection (cubeMeasure d)) : NNReal :=
  ENNReal.neTopEquivNNReal ⟨generic_product_lower r c eg em proj,
    ne_of_lt (generic_product_lower_finite r hr c eg em hc hc1 heg hem proj)⟩

end
end Papers.CateLrNov22.Prior
