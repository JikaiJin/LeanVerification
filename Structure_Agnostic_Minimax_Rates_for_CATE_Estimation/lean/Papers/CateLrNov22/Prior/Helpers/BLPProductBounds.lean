module
public import Papers.CateLrNov22.Prior.Helpers.FeatureGeometry
public import Papers.CateLrNov22.Prior.Helpers.ProductLower

/-! Product-functional bounds for the population best linear projection. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

/-- If [the covariate dimension is positive](hyp:hd), [the features are measurable](hyp:heta),
[their second-moment matrix is positive definite](hyp:hcov), and [each feature has a finite
second moment under the uniform cube law](hyp:hmom), then, for [the nuisance exponent r](hyp:r)
[at least two](hyp:hr), [overlap constant c strictly between zero and one quarter](hyp:hc,hc1),
[tail probability gamma strictly between zero and one half](hyp:hg,hg1),
[nonnegative regression and propensity error radii](hyp:heg,hem), and [at least one observation](hyp:hn),
[the local minimax BLP risk is at least one quarter of the product functional with propensity
radius em/2, regression radius eg/2, and respective uniform caps c/4 and c/8](goal). -/
lemma blp_nuisance_lower {d k : ℕ} (hd : 1 ≤ d)
    (eta : Cube d → Euclid k) (heta : Measurable eta)
    (hcov : assumption_lr_blp_feature_covariance (cubeMeasure d) eta)
    (hmom : assumption_lr_blp_second_moments (cubeMeasure d) eta)
    (r : ℝ≥0∞) (hr : 2 ≤ r) (c gamma eg em : ℝ)
    (hc : 0 < c) (hc1 : c < 1 / 4) (hg : 0 < gamma) (hg1 : gamma < 1 / 2)
    (heg : 0 ≤ eg) (hem : 0 ≤ em) (n : ℕ) (hn : 1 ≤ n) :
    (1/4 : ℝ≥0∞) * blp_product (cubeMeasure d) eta r (em/2) (eg/2) (c/4) (c/8) ≤
      local_minimax_risk n gamma r c eg em (constantPair (Cube d))
        (featureProjection (cubeMeasure d) eta) := by
  classical
  apply le_trans ?_ (generic_product_lower_bound_blp hd r hr k eta heta hmom.1
    hcov c gamma eg em hc hc1 hg hg1 heg hem n hn)
  unfold generic_product_lower
  refine mul_le_mul' le_rfl ?_
  unfold blp_product
  refine iSup_le fun u => iSup_le fun hu => iSup_le fun v => iSup_le fun hv => ?_
  have hconstraints : assumption_lr_lower_constraints r c eg em u v :=
    ⟨hr, hu.1, hv.1, hu.2.1, hu.2.2, hv.2.1, hv.2.2⟩
  have huTop : MemLp u ⊤ (cubeMeasure d) :=
    ⟨hu.1.aestronglyMeasurable, normBound_finite _ _ _ _ hu.2.2⟩
  have hvTop : MemLp v ⊤ (cubeMeasure d) :=
    ⟨hv.1.aestronglyMeasurable, normBound_finite _ _ _ _ hv.2.2⟩
  have huv : MemLp (fun x => u x * v x) 2 (cubeMeasure d) :=
    (hvTop.mul' huTop (r := ⊤)).mono_exponent le_top
  have htwo : MemLp (fun x => 2 * u x * v x) 2 (cubeMeasure d) := by
    simpa only [mul_assoc] using huv.const_mul 2
  have htarget : candidateTarget (fun _ => 1/2,
      fun a x => if a then 2*u x*v x else 0) = htwo.toLp _ := by
    unfold candidateTarget candidateTargetGeneral
    split_ifs with h
    · apply h.toLp_congr htwo
      exact Filter.Eventually.of_forall fun x => by simp
    · exact (h (by simpa using htwo)).elim
  have hprojection : ‖featureProjection (cubeMeasure d) eta
      (candidateTarget (fun _ => 1/2, fun a x => if a then 2*u x*v x else 0))‖ =
      featureProductNorm (cubeMeasure d) eta (fun x => 2*u x*v x) := by
    rw [htarget]
    exact (feature_product_projection (cubeMeasure d) eta heta hcov _ htwo).symm
  have hscale : featureProductNorm (cubeMeasure d) eta (fun x => 2*u x*v x) =
      2 * featureProductNorm (cubeMeasure d) eta (fun x => u x*v x) := by
    unfold featureProductNorm
    have heq : (fun x => (2*u x*v x) • whitenedFeature (cubeMeasure d) eta x) =
        (fun x => (2 : ℝ) • ((u x*v x) • whitenedFeature (cubeMeasure d) eta x)) := by
      funext x
      rw [smul_smul, mul_assoc]
    rw [heq, integral_smul, norm_smul]
    norm_num
  refine le_trans ?_ (le_iSup_of_le u (le_iSup_of_le v
    (le_iSup_of_le hconstraints le_rfl)))
  rw [hprojection, hscale]
  apply ENNReal.ofReal_le_ofReal
  exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)

/-- For [an exponent r, possibly infinite](hyp:r), [strictly greater than two](hyp:hr),
[two Lr factors have product exponent r/2, whose Hölder conjugate is r/(r−2) for finite r
and one for infinite r](goal). -/
lemma blp_holder_exponents (r : ℝ≥0∞) (hr : 2 < r) :
    ENNReal.HolderTriple r r (r/2) ∧
      ENNReal.HolderConjugate (r/2) (if r = ⊤ then 1 else r/(r-2)) := by
  by_cases ht : r = ⊤
  · subst r
    constructor <;> constructor <;> simp [ENNReal.top_div]
  · have hR : 2 < r.toReal := by
      simpa using (ENNReal.toReal_lt_toReal (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ht).2 hr
    have hRpos : 0 < r.toReal := by linarith
    have hd : 0 < r.toReal - 2 := by linarith
    constructor
    · apply ENNReal.HolderTriple.of_toReal
      simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat]
      refine ⟨?_, hRpos, hRpos⟩
      field_simp
      ring
    · apply ENNReal.HolderTriple.of_toReal
      simp only [if_neg ht, ENNReal.toReal_div,
        ENNReal.toReal_sub_of_le hr.le ht, ENNReal.toReal_ofNat, ENNReal.toReal_one]
      refine ⟨?_, div_pos hRpos (by norm_num), div_pos hRpos hd⟩
      field_simp
      ring

/-- If [the features are measurable](hyp:heta) and [their second-moment matrix is positive
definite](hyp:hcov), then, for [a nuisance exponent r](hyp:r) [strictly greater than two](hyp:hr)
and [a nonnegative propensity error radius em](hyp:hem), [the BLP product functional is at most
eg times em times the largest directional norm of the whitened features at exponent r/(r−2),
with exponent one when r is infinite](goal). -/
lemma blp_product_holder {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] {k : ℕ}
    (eta : X → Euclid k) (heta : Measurable eta)
    (hcov : assumption_lr_blp_feature_covariance PX eta)
    (r : ℝ≥0∞) (hr : 2 < r) (eg em Mm Mg : ℝ) (hem : 0 ≤ em) :
    blp_product PX eta r em eg Mm Mg ≤ ENNReal.ofReal (eg*em) *
      ⨆ a : {a : Euclid k // ‖a‖ = 1},
        eLpNorm (fun x => inner ℝ a.1 (whitenedFeature PX eta x))
          (if r = ⊤ then 1 else r/(r-2)) PX := by
  classical
  have hZ : MemLp (whitenedFeature PX eta) 2 PX := by
    apply memLp_piLp_iff.mpr
    intro i
    change MemLp (fun x => ∑ j, inverseSqrt (featureCovariance PX eta) i j * eta x j) 2 PX
    exact memLp_finsetSum _ (fun j _ =>
      (feature_coordinate_memLp PX eta heta hcov j).const_mul _)
  let : ENNReal.HolderTriple r r (r/2) := (blp_holder_exponents r hr).1
  let : ENNReal.HolderConjugate (r/2) (if r = ⊤ then 1 else r/(r-2)) :=
    (blp_holder_exponents r hr).2
  unfold blp_product
  refine iSup_le fun u => iSup_le fun hu => iSup_le fun v => iSup_le fun hv => ?_
  have huTop : MemLp u ⊤ PX :=
    ⟨hu.1.aestronglyMeasurable, normBound_finite _ _ _ _ hu.2.2⟩
  have hvTop : MemLp v ⊤ PX :=
    ⟨hv.1.aestronglyMeasurable, normBound_finite _ _ _ _ hv.2.2⟩
  have huvTop : MemLp (fun x => u x*v x) ⊤ PX := hvTop.mul' huTop
  have hI : Integrable (fun x => (u x*v x) • whitenedFeature PX eta x) PX :=
    (hZ.smul (r := 2) huvTop).integrable (by norm_num)
  let w : Euclid k := ∫ x, (u x*v x) • whitenedFeature PX eta x ∂PX
  by_cases hw : w = 0
  · change ENNReal.ofReal ‖w‖ ≤ _
    rw [hw, norm_zero, ENNReal.ofReal_zero]
    exact bot_le
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  let a : {a : Euclid k // ‖a‖ = 1} := ⟨(‖w‖⁻¹ : ℝ) • w, by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ hn⟩
  have ha : inner ℝ a.1 w = ‖w‖ := by
    change inner ℝ ((‖w‖⁻¹ : ℝ) • w) w = _
    rw [inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial, pow_two, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  have hinner : (∫ x, (u x*v x)*inner ℝ a.1 (whitenedFeature PX eta x) ∂PX) = ‖w‖ := by
    have heq : (fun x => (u x*v x)*inner ℝ a.1 (whitenedFeature PX eta x)) =
        (fun x => inner ℝ a.1 ((u x*v x) • whitenedFeature PX eta x)) := by
      funext x
      rw [inner_smul_right]
    rw [heq, integral_inner hI]
    exact ha
  have huvBound : eLpNorm (fun x => u x*v x) (r/2) PX ≤
      ENNReal.ofReal em * ENNReal.ofReal eg := by
    exact (eLpNorm_smul_le_mul_eLpNorm (𝕜 := ℝ) (E := ℝ)
      (p := r) (q := r) (r := r/2) hv.1.aestronglyMeasurable
      hu.1.aestronglyMeasurable).trans (mul_le_mul' hu.2.1 hv.2.1)
  have hZm := hZ.1
  have hdirMeas : AEStronglyMeasurable
      (fun x => inner ℝ a.1 (whitenedFeature PX eta x)) PX := by
    fun_prop
  have hdir : ENNReal.ofReal ‖w‖ ≤ (ENNReal.ofReal em * ENNReal.ofReal eg) *
      eLpNorm (fun x => inner ℝ a.1 (whitenedFeature PX eta x))
        (if r = ⊤ then 1 else r/(r-2)) PX := by
    calc
      _ = ‖∫ x, (u x*v x)*inner ℝ a.1 (whitenedFeature PX eta x) ∂PX‖ₑ := by
        rw [hinner, Real.enorm_eq_ofReal (norm_nonneg _)]
      _ ≤ eLpNorm (fun x => (u x*v x)*inner ℝ a.1 (whitenedFeature PX eta x)) 1 PX := by
        rw [eLpNorm_one_eq_lintegral_enorm]
        exact enorm_integral_le_lintegral_enorm _
      _ ≤ eLpNorm (fun x => u x*v x) (r/2) PX *
          eLpNorm (fun x => inner ℝ a.1 (whitenedFeature PX eta x))
            (if r = ⊤ then 1 else r/(r-2)) PX :=
        eLpNorm_smul_le_mul_eLpNorm (𝕜 := ℝ) (E := ℝ) (p := r/2)
          (q := if r = ⊤ then 1 else r/(r-2)) (r := 1) hdirMeas huvTop.1
      _ ≤ _ := mul_le_mul' huvBound le_rfl
  have hradii : ENNReal.ofReal em * ENNReal.ofReal eg = ENNReal.ofReal (eg*em) := by
    rw [← ENNReal.ofReal_mul hem, mul_comm em eg]
  rw [hradii] at hdir
  exact hdir.trans (mul_le_mul' le_rfl (le_iSup
    (fun b : {b : Euclid k // ‖b‖ = 1} =>
      eLpNorm (fun x => inner ℝ b.1 (whitenedFeature PX eta x))
        (if r = ⊤ then 1 else r/(r-2)) PX) a))

end
end Papers.CateLrNov22.Prior
