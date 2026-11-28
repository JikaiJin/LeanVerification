module
public import Papers.CateLrNov22.Helpers.LinearWhitening
public import Papers.CateLrNov22.Prior.T6
public import StatLean.ConcentrationInequalities.Orlicz.Attainment

/-! Analytic comparisons for the linear minimax assembly. -/

public section

namespace Papers.CateLrNov22
open MeasureTheory
open scoped ENNReal NNReal
noncomputable section

-- @node: linearClass_orlicz_formula
/-- Under a population probability distribution, if [the feature map is measurable](hyp:heta),
then [the uncentered sub-Gaussian norm of every unit-direction whitened projection
equals the infimum of positive scales for which the expected exponential of its
squared value divided by the squared scale is at most two](goal). -/
lemma linearClass_orlicz_formula {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] {k : ℕ} (eta : X → Euclid k)
    (heta : Measurable eta) : Prior.assumption_pin_16 PX eta := by
  intro u hu
  let f := fun x => inner ℝ u (Prior.whitenedFeature PX eta x)
  have hf : Measurable f := by
    dsimp [f, Prior.whitenedFeature]
    fun_prop
  apply le_antisymm
  · apply le_sInf
    rintro t ⟨a, ha, rfl, h⟩
    let aNN : NNReal := ⟨a, ha.le⟩
    have haNN : 0 < aNN := ha
    have hexp : (∫⁻ x, ENNReal.ofReal (Real.exp ((f x / (aNN : ℝ))^2)) ∂PX) ≤ 2 := by
      change (∫⁻ x, ENNReal.ofReal (Real.exp ((f x / a)^2)) ∂PX) ≤ 2
      simpa only [f, div_pow] using h
    have h' := StatLean.ConcentrationInequalities.subGaussianNorm_le_of_lintegral_exp_sq_le_two
      haNN hexp
    have heq : (aNN : ℝ≥0∞) = ENNReal.ofReal a := by
      exact (ENNReal.ofReal_eq_coe_nnreal ha.le).symm
    exact heq ▸ h'
  · apply ENNReal.le_of_forall_pos_le_add
    intro eps heps hfin
    let b := StatLean.ConcentrationInequalities.subGaussianNorm f PX
    let K : ℝ≥0 := b.toNNReal + eps
    have hK : 0 < K := lt_of_lt_of_le heps (le_add_of_nonneg_left (by positivity))
    have hb : b ≤ (K : ℝ≥0∞) := by
      dsimp [K]
      rw [ENNReal.coe_toNNReal (show b ≠ ⊤ from hfin.ne)]
      exact le_self_add
    have h := StatLean.ConcentrationInequalities.lintegral_exp_sq_le_two_of_subGaussianNorm_le
      hf.aemeasurable hK hb
    have hm : (K : ℝ≥0∞) ∈ {t : ℝ≥0∞ | ∃ a : ℝ, 0 < a ∧ t = ENNReal.ofReal a ∧
        (∫⁻ x, ENNReal.ofReal (Real.exp ((f x)^2/a^2)) ∂PX) ≤ 2} := by
      exact ⟨K, hK, (by simp), by simpa [div_pow] using h⟩
    have hs := sInf_le hm
    simpa [K, b, f, ENNReal.coe_toNNReal hfin.ne] using hs

-- @node: blpProductInterior_le_radius
/-- For [a population norm exponent](hyp:r), if [the feature map is measurable](hyp:heta), [its coordinates have finite second
moments and a positive definite second-moment matrix](hyp:hlinear), [the norm exponent
is at least two](hyp:hr), [the overlap margin is positive](hyp:hc) and [less than one
quarter](hyp:hc1), and [the regression radius is nonnegative](hyp:heg), then
[the interior BLP product functional is at most the regression radius](goal). -/
lemma blpProductInterior_le_radius {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] {k : ℕ} (eta : X → Euclid k)
    (heta : Measurable eta) (hlinear : linearClass PX eta) (r : ℝ≥0∞) (hr : 2 ≤ r)
    (c eg em : ℝ) (hc : 0 < c) (hc1 : c < 1 / 4) (heg : 0 ≤ eg) :
    blpProductInterior PX eta r eg em c hlinear ≤ ENNReal.ofReal eg := by
  unfold blpProductInterior blpProduct Prior.blp_product
  refine iSup_le fun u => iSup_le fun hu => iSup_le fun v => iSup_le fun hv => ?_
  have huTop : MemLp u ⊤ PX :=
    ⟨hu.1.aestronglyMeasurable, Prior.normBound_finite _ _ _ _ hu.2.2⟩
  have hvTop : MemLp v ⊤ PX :=
    ⟨hv.1.aestronglyMeasurable, Prior.normBound_finite _ _ _ _ hv.2.2⟩
  have huv : MemLp (fun x => u x*v x) 2 PX :=
    (hvTop.mul' huTop (r := ⊤)).mono_exponent le_top
  change ENNReal.ofReal (Prior.featureProductNorm PX eta (fun x => u x*v x)) ≤ _
  rw [Prior.feature_product_projection PX eta heta hlinear.moments.2 _ huv]
  let proj := Prior.featureProjection PX eta
  have hz : proj 0 = 0 := by
    exact Causalean.Mathlib.Analysis.convexProj_eq_self _ _ _ _ 0
      (Prior.featureSpan PX eta).zero_mem
  have hcontract : ‖proj (huv.toLp _)‖ ≤ ‖huv.toLp _‖ := by
    have h :=
      (Causalean.Mathlib.Analysis.convexProj_lipschitz proj.1 proj.2.1
        proj.2.2.1 proj.2.2.2).dist_le_mul (huv.toLp _) 0
    change dist (proj (huv.toLp _)) (proj 0) ≤ 1 * dist (huv.toLp _) 0 at h
    simpa only [dist_eq_norm, hz, sub_zero, one_mul] using h
  calc
    _ ≤ ‖huv.toLp _‖ₑ := by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hcontract
    _ = eLpNorm (fun x => u x*v x) 2 PX := Lp.enorm_toLp huv
    _ ≤ eLpNorm u ⊤ PX * eLpNorm v 2 PX := by
      simpa using eLpNorm_le_eLpNorm_top_mul_eLpNorm 2 u hv.1.aestronglyMeasurable
        (fun a b : ℝ => a*b) 1 (Filter.Eventually.of_forall fun x => by simp)
    _ ≤ ENNReal.ofReal (c/4) * ENNReal.ofReal (eg/2) :=
      mul_le_mul' hu.2.2 ((eLpNorm_le_eLpNorm_of_exponent_le hr
        hv.1.aestronglyMeasurable).trans hv.2.1)
    _ ≤ ENNReal.ofReal eg := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ c/4)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith

end
end Papers.CateLrNov22
