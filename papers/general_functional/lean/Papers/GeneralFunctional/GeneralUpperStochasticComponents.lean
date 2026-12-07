module
public import Papers.GeneralFunctional.IIDMeanComponents
public import Papers.GeneralFunctional.CellGramComponents
/-!
# Full two-sample fluctuation for the general first-order estimator

The fitted score needs only the original L2 bound. No pointwise bounded-score
assumption is added. Zero norm bounds and every positive confidence parameter
are included. The final lemma uses the actual jointSampleLaw/DmlEstimator and
exact coefficient sqrt(2/delta)*(Cm+A*Crho).

The population-bias argument and full T4 theorem remain separate obligations.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators
namespace Papers.GeneralFunctional.GeneralUpperStochasticComponents
variable {Ω : Type*} [MeasurableSpace Ω]
/-- Assume [`f` belongs to L`2` under `μ`](hyp:hf); [`B` is nonnegative](hyp:hB); [`eLpNorm f 2 μ` is at most `ENNReal.ofReal B`](hyp:hNorm). Then [The variance is at most the square of the L2 bound `B`](goal). -/
lemma variance_le_L2_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ)
    (hf : MemLp f 2 μ) (B : ℝ) (hB : 0 ≤ B) (hNorm : eLpNorm f 2 μ ≤ ENNReal.ofReal B) :
    variance f μ ≤ B^2 := by
  have hInner := real_inner_self_eq_norm_sq (hf.toLp f)
  rw [CellGramComponents.inner_toLp_eq_integral_mul f f hf hf,Lp.norm_toLp] at hInner
  have hSq : (∫ x, f x^2 ∂μ) = (eLpNorm f 2 μ).toReal^2 := by simpa only [pow_two] using hInner
  have hReal : (eLpNorm f 2 μ).toReal ≤ B := by
    simpa only [ENNReal.toReal_ofReal hB] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm
  have hV := variance_le_expectation_sq hf.aestronglyMeasurable
  change variance f μ ≤ ∫ x, f x^2 ∂μ at hV
  rw [hSq] at hV
  exact hV.trans (by nlinarith [ENNReal.toReal_nonneg (a := eLpNorm f 2 μ)])
/-- Assume [positivity `0 < n`](hyp:hn), and [measurability of `f`](hyp:hm), and [finite Lp membership `MemLp f 2 μ`](hyp:hf), and [nonnegativity `0 ≤ B`](hyp:hB), and [the quantitative bound `eLpNorm f 2 μ ≤ ENNReal.ofReal B`](hyp:hNorm), and [positivity `0 < t`](hyp:ht). Then [The IID empirical mean is within t of its expectation with probability at least 1−B²/(nt²)](goal).

The conclusion in notation is `(Measure.pi fun x => μ).real {s | |IIDMeanComponents.iidMean n f s - ∫ (o : Ω), f o ∂μ| ≤ t} ≥ 1 - B ^ 2 / (↑n * t ^ 2)`. -/
lemma l2_mean_tail (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 0 < n) (f : Ω → ℝ) (hm : Measurable f) (hf : MemLp f 2 μ)
    (B t : ℝ) (hB : 0 ≤ B) (hNorm : eLpNorm f 2 μ ≤ ENNReal.ofReal B) (ht : 0 < t) :
    (Measure.pi (fun _ : Fin n => μ)).real
      {s | |IIDMeanComponents.iidMean n f s-∫ o, f o ∂μ| ≤ t} ≥ 1-B^2/((n : ℝ)*t^2) := by
  have hfi : Integrable f μ := hf.integrable (by norm_num)
  let μN : Measure (Fin n → Ω) := Measure.pi (fun _ : Fin n => μ)
  have hV := variance_le_L2_bound μ f hf B hB hNorm
  have hC := meas_ge_le_variance_div_sq (IIDMeanComponents.mean_memLp μ n f hf) ht
  rw [IIDMeanComponents.mean_integral μ n hn f hfi,IIDMeanComponents.mean_variance μ n hn f hf] at hC
  have hTail : μN {s | t ≤ |IIDMeanComponents.iidMean n f s-∫ o, f o ∂μ|} ≤
      ENNReal.ofReal (B^2/((n : ℝ)*t^2)) := by
    apply hC.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_div]
    exact div_le_div_of_nonneg_right hV (by positivity)
  let G : Set (Fin n → Ω) := {s | |IIDMeanComponents.iidMean n f s-∫ o, f o ∂μ| ≤ t}
  have hG : MeasurableSet G := by
    apply measurableSet_le _ measurable_const
    simpa only [Real.norm_eq_abs] using ((IIDMeanComponents.mean_measurable n f hm).sub_const (∫ o, f o ∂μ)).norm
  have hBad : μN Gᶜ ≤ ENNReal.ofReal (B^2/((n : ℝ)*t^2)) := by
    apply (measure_mono ?_).trans hTail
    intro s hs
    change ¬|IIDMeanComponents.iidMean n f s-∫ o, f o ∂μ| ≤ t at hs
    exact le_of_lt (lt_of_not_ge hs)
  have hBadReal : μN.real Gᶜ ≤ B^2/((n : ℝ)*t^2) := by
    simpa only [measureReal_def,ENNReal.toReal_ofReal (by positivity : 0 ≤ B^2/((n : ℝ)*t^2))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hBad
  have hSum : μN.real G+μN.real Gᶜ = 1 := by simpa using measureReal_add_measureReal_compl (μ := μN) hG
  change 1-B^2/((n : ℝ)*t^2) ≤ μN.real G
  linarith
/-- Assume [positivity of `n`](hyp:hn); [measurability (`Measurable f`)](hyp:hm); [finite Lp membership (`MemLp f 2 μ`)](hyp:hf); [nonnegativity of `B`](hyp:hB); [the numerical bounds `eLpNorm f 2 μ ≤ ENNReal.ofReal B`](hyp:hNorm); [positivity of `δ`](hyp:hδ). Then [The IID sample mean differs from its population mean by at most the stated inverse-square-root confidence radius with probability at least one minus the tolerance](goal).

In notation: `(Measure.pi fun x => μ).real {s | |IIDMeanComponents.iidMean n f s - ∫ (o : Ω), f o ∂μ| ≤ √(1 / δ) * B * (√↑n)⁻¹} ≥ 1 - δ`. -/
lemma l2_mean_confidence (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 0 < n) (f : Ω → ℝ) (hm : Measurable f) (hf : MemLp f 2 μ)
    (B δ : ℝ) (hB : 0 ≤ B) (hNorm : eLpNorm f 2 μ ≤ ENNReal.ofReal B) (hδ : 0 < δ) :
    (Measure.pi (fun _ : Fin n => μ)).real
      {s | |IIDMeanComponents.iidMean n f s-∫ o, f o ∂μ| ≤ Real.sqrt (1/δ)*B*(Real.sqrt n)⁻¹} ≥ 1-δ := by
  let μN : Measure (Fin n → Ω) := Measure.pi (fun _ : Fin n => μ)
  by_cases hZero : B = 0
  · have hVar0 : variance f μ = 0 := by
      have hh := variance_le_L2_bound μ f hf B hB hNorm
      rw [hZero,zero_pow (by decide : 2 ≠ 0)] at hh
      exact le_antisymm hh (variance_nonneg _ _)
    have hMeanVar0 : variance (IIDMeanComponents.iidMean n f) μN = 0 := by
      rw [IIDMeanComponents.mean_variance μ n hn f hf,hVar0,zero_div]
    have hAE := ae_eq_integral_of_variance_eq_zero (IIDMeanComponents.mean_memLp μ n f hf) hMeanVar0
    rw [IIDMeanComponents.mean_integral μ n hn f (hf.integrable (by norm_num))] at hAE
    let G : Set (Fin n → Ω) := {s | |IIDMeanComponents.iidMean n f s-∫ o, f o ∂μ| ≤ Real.sqrt (1/δ)*B*(Real.sqrt n)⁻¹}
    have hG : G =ᵐ[μN] Set.univ := by
      filter_upwards [hAE] with s hs
      apply propext
      constructor
      · intro _; trivial
      · intro _
        change |IIDMeanComponents.iidMean n f s-∫ o, f o ∂μ| ≤ _
        simp only [hs,sub_self,abs_zero,hZero,mul_zero,zero_mul,le_refl]
    have hFull : μN G = 1 := by simpa only [measure_univ] using measure_congr hG
    change 1-δ ≤ μN.real G
    rw [measureReal_def,hFull,ENNReal.toReal_one]
    linarith
  · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hZero)
    let t := Real.sqrt (1/δ)*B*(Real.sqrt n)⁻¹
    have ht : 0 < t := by dsimp only [t]; positivity
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hDen : (n : ℝ)*t^2 = B^2/δ := by
      dsimp only [t]
      simp only [mul_pow,inv_pow,Real.sq_sqrt (by positivity : 0 ≤ 1/δ),Real.sq_sqrt (Nat.cast_nonneg n)]
      field_simp
    have hTail : B^2/((n : ℝ)*t^2) = δ := by rw [hDen]; field_simp
    have hh := l2_mean_tail μ n hn f hm hf B t hB hNorm ht
    rw [hTail] at hh
    exact hh
/-- Assume [positivity `0 < n`](hyp:hn), and [measurability of `f`](hyp:hmf), and [measurability of `g`](hyp:hmg), and [finite Lp membership `MemLp f 2 μ`](hyp:hf), and [finite Lp membership `MemLp g 2 ν`](hyp:hg), and [nonnegativity `0 ≤ Bf`](hyp:hBf), and [nonnegativity `0 ≤ Bg`](hyp:hBg), and [the quantitative bound `eLpNorm f 2 μ ≤ ENNReal.ofReal Bf`](hyp:hfB), and [the quantitative bound `eLpNorm g 2 ν ≤ ENNReal.ofReal Bg`](hyp:hgB), and [positivity `0 < δ`](hyp:hδ). Then [The sum of the two independent IID empirical means differs from the sum of their expectations by at most √(2/δ)(Bf+Bg)/√n with probability at least 1−δ](goal).

The conclusion in notation is `((Measure.pi fun x => μ).prod (Measure.pi fun x => ν)).real {s | |IIDMeanComponents.iidMean n f s.1 + IIDMeanComponents.iidMean n g s.2 - (∫ (o : Ω), f o ∂μ + ∫ (o : Ξ), g o ∂ν)| ≤ √(2 / δ) * (Bf + Bg) * (√↑n)⁻¹} ≥ 1 - δ`. -/
lemma two_sample_confidence {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (n : ℕ) (hn : 0 < n) (f : Ω → ℝ) (g : Ξ → ℝ) (hmf : Measurable f) (hmg : Measurable g)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) (Bf Bg δ : ℝ) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (hfB : eLpNorm f 2 μ ≤ ENNReal.ofReal Bf) (hgB : eLpNorm g 2 ν ≤ ENNReal.ofReal Bg) (hδ : 0 < δ) :
    ((Measure.pi (fun _ : Fin n => μ)).prod (Measure.pi (fun _ : Fin n => ν))).real
      {s | |IIDMeanComponents.iidMean n f s.1+IIDMeanComponents.iidMean n g s.2-
        ((∫ o, f o ∂μ)+(∫ o, g o ∂ν))| ≤ Real.sqrt (2/δ)*(Bf+Bg)*(Real.sqrt n)⁻¹} ≥ 1-δ := by
  let μN := Measure.pi (fun _ : Fin n => μ)
  let νN := Measure.pi (fun _ : Fin n => ν)
  let K := Real.sqrt (2/δ)
  let A := {s : Fin n → Ω | |IIDMeanComponents.iidMean n f s-∫ o, f o ∂μ| ≤ K*Bf*(Real.sqrt n)⁻¹}
  let B := {s : Fin n → Ξ | |IIDMeanComponents.iidMean n g s-∫ o, g o ∂ν| ≤ K*Bg*(Real.sqrt n)⁻¹}
  have hAlg : 1/(δ/2) = 2/δ := by field_simp
  have hA : 1-δ/2 ≤ μN.real A := by
    simpa only [μN,A,K,hAlg] using l2_mean_confidence μ n hn f hmf hf Bf (δ/2) hBf hfB (by positivity)
  have hB : 1-δ/2 ≤ νN.real B := by
    simpa only [νN,B,K,hAlg] using l2_mean_confidence ν n hn g hmg hg Bg (δ/2) hBg hgB (by positivity)
  have hA1 : μN.real A ≤ 1 := measureReal_le_one
  have hB1 : νN.real B ≤ 1 := measureReal_le_one
  have hProd : (μN.prod νN).real (A ×ˢ B) = μN.real A*νN.real B := by
    simp only [measureReal_def,Measure.prod_prod,ENNReal.toReal_mul]
  have hRect : 1-δ ≤ (μN.prod νN).real (A ×ˢ B) := by
    rw [hProd]
    nlinarith [mul_nonneg (sub_nonneg.mpr hA1) (sub_nonneg.mpr hB1)]
  apply hRect.trans (measureReal_mono ?_)
  intro s hs
  have hTri : |IIDMeanComponents.iidMean n f s.1+IIDMeanComponents.iidMean n g s.2-
      ((∫ o, f o ∂μ)+(∫ o, g o ∂ν))| ≤
      |IIDMeanComponents.iidMean n f s.1-∫ o, f o ∂μ|+|IIDMeanComponents.iidMean n g s.2-∫ o, g o ∂ν| := by
    convert abs_add_le (IIDMeanComponents.iidMean n f s.1-∫ o, f o ∂μ)
      (IIDMeanComponents.iidMean n g s.2-∫ o, g o ∂ν) using 1
    congr 1
    ring
  exact hTri.trans ((add_le_add hs.1 hs.2).trans_eq (by dsimp only [K]; ring))
/-- With [measurability of `f`](hyp:hmf); [measurability of `w`](hyp:hmw); [square integrability of `f` under `μ`](hyp:hf); [nonnegativity of `A`](hyp:hA); [nonnegativity of `B`](hyp:_hB); [for almost every `o` under `μ`, the bound `|w o| ≤ A`](hyp:hw); [the bound `eLpNorm f 2 μ ≤ ENNReal.ofReal B`](hyp:hfB), [The bound `MemLp (fun o => w o * f o) 2 μ ∧ eLpNorm (fun o => w o * f o) 2 μ ≤ ENNReal.ofReal (A * B)` holds](goal). -/
lemma bounded_weight_L2 (μ : Measure Ω) (f w : Ω → ℝ) (hmf : Measurable f) (hmw : Measurable w)
    (hf : MemLp f 2 μ) (A B : ℝ) (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hw : ∀ᵐ o ∂μ, |w o| ≤ A) (hfB : eLpNorm f 2 μ ≤ ENNReal.ofReal B) :
    MemLp (fun o => w o*f o) 2 μ ∧ eLpNorm (fun o => w o*f o) 2 μ ≤ ENNReal.ofReal (A*B) := by
  have hDom : ∀ᵐ o ∂μ, ‖w o*f o‖ ≤ A*‖f o‖ := by
    filter_upwards [hw] with o ho
    rw [Real.norm_eq_abs,abs_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ho (abs_nonneg _)
  have hLp := (hf.norm.const_mul A).mono' (hmw.mul hmf).aestronglyMeasurable hDom
  have hNorm := eLpNorm_mono_ae_real (p := (2 : ℝ≥0∞)) hDom
  have hFn : (fun o => A*‖f o‖) = A • (fun o => ‖f o‖) := rfl
  rw [hFn,eLpNorm_const_smul,eLpNorm_norm,Real.enorm_of_nonneg hA] at hNorm
  refine ⟨hLp,hNorm.trans ?_⟩
  simpa only [ENNReal.ofReal_mul hA] using mul_le_mul_of_nonneg_left hfB (by positivity : 0 ≤ ENNReal.ofReal A)
/-- Assume [`(fun o => ρ o (γhat o.1))` is measurable and `αhat` is measurable and `(fun z => m₁ z γhat)` is measurable](hyp:hMeas); [the two nonnegative constants bound both auxiliary functions and the fitted operator values pointwise (`Assumptions.UpperUniformBounds m₁ γhat αhat α A Cm`)](hyp:hU); [the nonnegative score budget bounds the L2 norm of the fitted score under the actual training law (`Assumptions.UpperScoreSecondMoment P ρ γhat Cρ`)](hyp:hM); [`n` is positive](hyp:hn); [`δ` is positive](hyp:hδ). Then [With probability at least `1 - δ` under the actual joint sample law, the fitted DML estimator differs from its fitted population expectation by at most `sqrt (2/δ) * (Cm + A * Cρ) / sqrt n`](goal). -/
lemma fitted_estimator_fluctuation {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (γhat αhat α : Z → ℝ)
    (A Cm Cρ : ℝ)
    (hMeas : Measurable (fun o => ρ o (γhat o.1)) ∧ Measurable αhat ∧ Measurable (fun z => m₁ z γhat))
    (hU : Assumptions.UpperUniformBounds m₁ γhat αhat α A Cm)
    (hM : Assumptions.UpperScoreSecondMoment P ρ γhat Cρ)
    (n : ℕ) (hn : 0 < n) (δ : ℝ) (hδ : 0 < δ) :
    (jointSampleLaw P Q n).real {sample |
      |Definitions.DmlEstimator n hn m₁ ρ γhat αhat sample.1 sample.2-
        ((∫ z, m₁ z γhat ∂(Q : Measure Z))+(∫ o, αhat o.1*ρ o (γhat o.1) ∂(P : Measure (Z × W))))| ≤
          Real.sqrt (2/δ)*(Cm+A*Cρ)*(Real.sqrt n)⁻¹} ≥ 1-δ := by
  let f := fun o : Z × W => ρ o (γhat o.1)
  let F := fun o : Z × W => αhat o.1*f o
  let G := fun z => m₁ z γhat
  have hfMeas : Measurable f := hMeas.1
  have hwMeas : Measurable (fun o : Z × W => αhat o.1) := hMeas.2.1.comp measurable_fst
  have hFMeas : Measurable F := hwMeas.mul hfMeas
  have hGMeas : Measurable G := hMeas.2.2
  have hf : MemLp f 2 (P : Measure (Z × W)) := ⟨hfMeas.aestronglyMeasurable,hM.2.trans_lt ENNReal.ofReal_lt_top⟩
  have hWF := bounded_weight_L2 (P : Measure (Z × W)) f (fun o => αhat o.1) hfMeas hwMeas hf A Cρ hU.1 hM.1
    (Filter.Eventually.of_forall (fun o => (hU.2.2 o.1).1)) hM.2
  have hGB : ∀ᵐ z ∂(Q : Measure Z), ‖G z‖ ≤ Cm := Filter.Eventually.of_forall (fun z => by
    simpa only [Real.norm_eq_abs] using (hU.2.2 z).2.2)
  have hg : MemLp G 2 (Q : Measure Z) := (memLp_top_of_bound hGMeas.aestronglyMeasurable Cm hGB).mono_exponent le_top
  have hgNorm : eLpNorm G 2 (Q : Measure Z) ≤ ENNReal.ofReal Cm := by
    simpa only [measure_univ,ENNReal.one_rpow,one_mul] using eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) hGB
  have hConf := two_sample_confidence (P : Measure (Z × W)) (Q : Measure Z) n hn F G hFMeas hGMeas hWF.1 hg
    (A*Cρ) Cm δ (mul_nonneg hU.1 hM.1) hU.2.1 hWF.2 hgNorm hδ
  have hEst (sample : JointSample Z W n) : Definitions.DmlEstimator n hn m₁ ρ γhat αhat sample.1 sample.2 =
      IIDMeanComponents.iidMean n F sample.1+IIDMeanComponents.iidMean n G sample.2 := by
    unfold Definitions.DmlEstimator IIDMeanComponents.iidMean F G f
    ring
  have hSet : {sample : JointSample Z W n |
      |Definitions.DmlEstimator n hn m₁ ρ γhat αhat sample.1 sample.2-
        ((∫ z, G z ∂(Q : Measure Z))+(∫ o, F o ∂(P : Measure (Z × W))))| ≤
          Real.sqrt (2/δ)*(Cm+A*Cρ)*(Real.sqrt n)⁻¹} =
      {sample : JointSample Z W n |
        |IIDMeanComponents.iidMean n F sample.1+IIDMeanComponents.iidMean n G sample.2-
          ((∫ o, F o ∂(P : Measure (Z × W)))+(∫ z, G z ∂(Q : Measure Z)))| ≤
            Real.sqrt (2/δ)*(A*Cρ+Cm)*(Real.sqrt n)⁻¹} := by
    ext sample
    simp only [Set.mem_ofPred_eq]
    rw [hEst sample]
    rw [add_comm (∫ z, G z ∂(Q : Measure Z)) (∫ o, F o ∂(P : Measure (Z × W))),add_comm Cm (A*Cρ)]
  change (jointSampleLaw P Q n).real {sample |
      |Definitions.DmlEstimator n hn m₁ ρ γhat αhat sample.1 sample.2-
        ((∫ z, G z ∂(Q : Measure Z))+(∫ o, F o ∂(P : Measure (Z × W))))| ≤
          Real.sqrt (2/δ)*(Cm+A*Cρ)*(Real.sqrt n)⁻¹} ≥ 1-δ
  rw [hSet]
  exact hConf
end Papers.GeneralFunctional.GeneralUpperStochasticComponents
