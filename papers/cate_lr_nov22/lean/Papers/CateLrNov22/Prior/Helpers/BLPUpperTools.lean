module
public import Papers.CateLrNov22.Prior.Helpers.BLPProductBounds

/-! Exact coefficient-loss and nuisance rescaling identities for the BLP upper bound. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

/-- If [the features are measurable](hyp:heta) and [their population second-moment
matrix is positive definite](hyp:hcov), [the population L² norm of any linear
combination of the features equals the covariance norm of its coefficient vector](goal). -/
lemma feature_sum_norm {X : Type*} [MeasurableSpace X] (PX : Measure X)
    [IsProbabilityMeasure PX] {k : ℕ} (eta : X → Euclid k) (heta : Measurable eta)
    (hcov : assumption_lr_blp_feature_covariance PX eta) (v : Euclid k) :
    ‖∑ j, v j • featureL2 PX eta j‖ = coefficientNorm PX eta v := by
  rw [← Real.sqrt_sq (norm_nonneg (∑ j, v j • featureL2 PX eta j)),
    ← real_inner_self_eq_norm_sq]
  unfold coefficientNorm
  congr 1
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_left, inner_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_smul_right, featureL2_inner_featureL2 PX eta heta hcov]
  simp only [conj_trivial]
  ring

/-- If [the features are measurable](hyp:heta) and [their population second-moment
matrix is positive definite](hyp:hcov), [the L² distance between the feature-span
projections of a linear prediction and a target equals the covariance norm of the
difference between its coefficients and the target's best linear predictor coefficients](goal). -/
lemma feature_projection_loss {X : Type*} [MeasurableSpace X] (PX : Measure X)
    [IsProbabilityMeasure PX] {k : ℕ} (eta : X → Euclid k) (heta : Measurable eta)
    (hcov : assumption_lr_blp_feature_covariance PX eta) (v : Euclid k) (f : L2 PX) :
    ‖featureProjection PX eta (∑ j, v j • featureL2 PX eta j) -
        featureProjection PX eta f‖ = coefficientNorm PX eta (v-(blp PX eta f).1) := by
  have hmem : (∑ j, v j • featureL2 PX eta j) ∈ featureSpan PX eta :=
    Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  have hfix : featureProjection PX eta (∑ j, v j • featureL2 PX eta j) =
      ∑ j, v j • featureL2 PX eta j :=
    Causalean.Mathlib.Analysis.convexProj_eq_self
      ((featureSpan PX eta : Submodule ℝ (L2 PX)) : Set (L2 PX))
      (featureSpan_nonempty PX eta) (featureSpan_closed PX eta)
      (featureSpan_convex PX eta) _ hmem
  have htarget := blp_projection_identity PX eta heta hcov f
  generalize hw : (blp PX eta f).1 = w at htarget ⊢
  rw [hfix, htarget]
  calc
    _ = ‖∑ j, (v-w) j • featureL2 PX eta j‖ := by
      congr 1
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      exact (sub_smul _ _ _).symm
    _ = _ := feature_sum_norm PX eta heta hcov _

/-- For [population norm exponent r](hyp:r), if [the divisor is positive](hyp:ht), [the population Lʳ norm of a function is
bounded by b](hyp:hf), and [b divided by the divisor is at most B](hyp:hb),
[the population Lʳ norm of the divided function is bounded by B](goal). -/
lemma normBound_rescale {X : Type*} [MeasurableSpace X] (PX : Measure X)
    (r : ℝ≥0∞) (f : X → ℝ) {b B t : ℝ} (ht : 0 < t)
    (hf : normBound PX r f b) (hb : b / t ≤ B) :
    normBound PX r (fun x => f x / t) B := by
  have heq : (fun x => f x / t) = t⁻¹ • f := by ext x; simp [div_eq_mul_inv, mul_comm]
  change eLpNorm _ _ _ ≤ _
  rw [heq, eLpNorm_const_smul, Real.enorm_eq_ofReal (inv_nonneg.mpr ht.le)]
  calc
    _ ≤ ENNReal.ofReal t⁻¹ * ENNReal.ofReal b := mul_le_mul' le_rfl hf
    _ = ENNReal.ofReal (b/t) := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le)]
      congr 1
      simp [div_eq_mul_inv, mul_comm]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hb

/-- For [norm exponent r](hyp:r), suppose [U is positive](hyp:hU), [V is
positive](hyp:hV), [the first Lʳ radius divided by U is at most its new radius](hyp:hum),
[the second Lʳ radius divided by V is at most its new radius](hyp:hug),
[the first essential-supremum cap divided by U is at most its new cap](hyp:hUm), and
[the second essential-supremum cap divided by V is at most its new cap](hyp:hVg).
Then [the supremum norm of the population mean of the product times the whitened
features under the original radii and caps is at most U times V times the
corresponding supremum under the new radii and caps](goal). -/
lemma blp_product_rescale {X : Type*} [MeasurableSpace X] (PX : Measure X)
    {k : ℕ} (eta : X → Euclid k) (r : ℝ≥0∞)
    (em eg Mm Mg em' eg' Mm' Mg' U V : ℝ) (hU : 0 < U) (hV : 0 < V)
    (hum : em/U ≤ em') (hug : eg/V ≤ eg') (hUm : Mm/U ≤ Mm') (hVg : Mg/V ≤ Mg') :
    blp_product PX eta r em eg Mm Mg ≤ ENNReal.ofReal (U*V) *
      blp_product PX eta r em' eg' Mm' Mg' := by
  unfold blp_product
  refine iSup_le fun u => iSup_le fun hu => iSup_le fun v => iSup_le fun hv => ?_
  let u' := fun x => u x/U
  let v' := fun x => v x/V
  have hu' : Measurable u' ∧ normBound PX r u' em' ∧ normBound PX ⊤ u' Mm' :=
    ⟨hu.1.div_const U, normBound_rescale PX r u hU hu.2.1 hum,
      normBound_rescale PX ⊤ u hU hu.2.2 hUm⟩
  have hv' : Measurable v' ∧ normBound PX r v' eg' ∧ normBound PX ⊤ v' Mg' :=
    ⟨hv.1.div_const V, normBound_rescale PX r v hV hv.2.1 hug,
      normBound_rescale PX ⊤ v hV hv.2.2 hVg⟩
  have hfun : (fun x => (u x*v x) • whitenedFeature PX eta x) =
      fun x => (U*V) • ((u' x*v' x) • whitenedFeature PX eta x) := by
    funext x
    rw [smul_smul]
    congr 1
    dsimp [u', v']
    field_simp
  rw [hfun, integral_smul, norm_smul,
    Real.norm_eq_abs, abs_of_pos (mul_pos hU hV), ENNReal.ofReal_mul (mul_pos hU hV).le]
  exact mul_le_mul' le_rfl (le_iSup_of_le u' (le_iSup_of_le hu'
    (le_iSup_of_le v' (le_iSup_of_le hv' le_rfl))))

/-- For [norm exponent r](hyp:r), if [c is positive](hyp:hc), [eg is
nonnegative](hyp:heg), and [em is nonnegative](hyp:hem), [the product supremum with
Lʳ radii em and 2eg/c and essential-supremum caps 1 and 2/c is at most
max(2, 4/c) times max(4/c, 16/c²) times the product supremum with radii em/2
and eg/2 and caps c/4 and c/8](goal). -/
lemma blp_product_upper_rescale {X : Type*} [MeasurableSpace X] (PX : Measure X)
    {k : ℕ} (eta : X → Euclid k) (r : ℝ≥0∞) (c eg em : ℝ)
    (hc : 0 < c) (heg : 0 ≤ eg) (hem : 0 ≤ em) :
    blp_product PX eta r em (2*eg/c) 1 (2/c) ≤
      ENNReal.ofReal (max 2 (4/c) * max (4/c) (16/c^2)) *
        blp_product PX eta r (em/2) (eg/2) (c/4) (c/8) := by
  let U := max 2 (4/c)
  let V := max (4/c) (16/c^2)
  have hU : 0 < U := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hV : 0 < V := lt_of_lt_of_le (div_pos (by norm_num) hc) (le_max_left _ _)
  have hU2 : 2 ≤ U := le_max_left _ _
  have hUc : 4/c ≤ U := le_max_right _ _
  have hVc : 4/c ≤ V := le_max_left _ _
  have hVcc : 16/c^2 ≤ V := le_max_right _ _
  apply blp_product_rescale PX eta r em (2*eg/c) 1 (2/c)
    (em/2) (eg/2) (c/4) (c/8) U V hU hV
  · apply (div_le_iff₀ hU).mpr
    nlinarith [mul_nonneg hem (sub_nonneg.mpr hU2)]
  · apply (div_le_iff₀ hV).mpr
    have hh := mul_le_mul_of_nonneg_left hVc (show 0 ≤ eg/2 by positivity)
    calc
      _ = (eg/2)*(4/c) := by ring
      _ ≤ _ := hh
  · apply (div_le_iff₀ hU).mpr
    have hh := (div_le_iff₀ hc).mp hUc
    nlinarith
  · apply (div_le_iff₀ hV).mpr
    have hh := mul_le_mul_of_nonneg_left hVcc (show 0 ≤ c/8 by positivity)
    calc
      _ = (c/8)*(16/c^2) := by field_simp; ring
      _ ≤ _ := hh

end
end Papers.CateLrNov22.Prior
