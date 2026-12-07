module

public import Papers.GeneralFunctional.T23
public import Papers.GeneralFunctional.EqdInvariantPathComponents

/-!
# A nonzero EQD density-at-quantile preserving direction
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional


set_option maxHeartbeats 1000000 in
/-- Assume [positivity `0 < q ∧ q < 1`](hyp:hq), and [the density representation `RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p`](hyp:hp), and [twice within-differentiable treatment sections and once within-differentiable outcome sections at all physical points (`Assumptions.EqdDensityDifferentiability p`)](hyp:hc), and [positive lower and upper density bounds holding almost everywhere under the triple reference (`Assumptions.EqdDensityBounds μX p l u`)](hyp:hb), and [positive treatment and first two outcome derivative budgets bounding their actual within-derivatives almost everywhere (`Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂`)](hyp:hd), and [existence of outcome derivatives through order three and treatment derivatives of those sections, with joint physical-section continuity and uniform bounds for treatment order below two and outcome order below four (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hmixed). Then [There is one measurable integrable finite-essential-norm zero-row-mass density direction representing H and a positive common path cap with the literal affine path pa+s h. Throughout both signs of that closed interval, the actual signed probability law has that density in both the weak and smooth EQD domains, the perturbed density at its own conditional quantile equals the anchor density at the anchor quantile, and the direction's anchor-quantile prefix mass equals the strictly positive anchor marginal at every physical covariate-dose point](goal).

One measurable direction has all three properties on the same literal
anchor path. Positive cumulative mass precludes a zero-direction substitute.

The conclusion in notation is `have pa := eqdAnchorDensity μX P l u CX CY₁ CY₂; ∃ H h, Measurable h ∧ Integrable h ((μX.prod intervalReference).prod intervalReference) ∧ ((μX.prod intervalReference).prod intervalReference).withDensityᵥ h = H ∧ eLpNorm h ⊤ ((μX.prod intervalReference).prod intervalReference) < ⊤ ∧ ∃ ct, 0 < ct ∧ ∃ rawPath, Assumptions.NewPin63 pa h ct rawPath ∧ (∀ (x : X), ∀ t ∈ Set.Icc 0 1, ∫ (y : ℝ) in 0..1, h ((x, t), y) = 0) ∧ (∀ (s : ℝ), |s| ≤ ct → RepresentsDensity ((μX.prod intervalReference).prod intervalReference) (signedPathLaw P H s) (rawPath s) ∧ EqdWeakDomain μX l u CX CY₁ CY₂ (rawPath s) ∧ EqdSmoothDomain l u CX CY₁ CY₂ (rawPath s) ∧ ∀ (x : X), ∀ t ∈ Set.Icc 0 1, have γs := eqdQuantileRaw (rawPath s) q (x, t); rawPath s ((x, t), γs) = pa ((x, t), eqdQuantileRaw pa q (x, t))) ∧ ∀ (x : X), ∀ t ∈ Set.Icc 0 1, ∫ (y : ℝ) in 0..eqdQuantileRaw pa q (x, t), h ((x, t), y) = eqdMarginal pa (x, t) ∧ 0 < eqdMarginal pa (x, t)`. -/
theorem CorEqdAlphaInvariantPerturbation {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    -- @realizes \hat H_0(constructed feasible signed training measure)
    -- @realizes \hat h_0(single measurable signed density shared by all three conclusions)
    ∃ H : SignedMeasure ((X × ℝ) × ℝ), ∃ h : (X × ℝ) × ℝ → ℝ,
      Measurable h ∧ Integrable h ((μX.prod intervalReference).prod intervalReference) ∧
      ((μX.prod intervalReference).prod intervalReference).withDensityᵥ h = H ∧
      eLpNorm h ⊤ ((μX.prod intervalReference).prod intervalReference) < ⊤ ∧
      ∃ ct : ℝ, 0 < ct ∧
      ∃ rawPath : ℝ → (X × ℝ) × ℝ → ℝ,
      Assumptions.NewPin63 pa h ct rawPath ∧
      (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → (∫ y in (0 : ℝ)..1, h ((x, t), y)) = 0) ∧
      (∀ s : ℝ, |s| ≤ ct →
        RepresentsDensity ((μX.prod intervalReference).prod intervalReference)
          (signedPathLaw P H s) (rawPath s) ∧
        EqdWeakDomain μX l u CX CY₁ CY₂ (rawPath s) ∧
        EqdSmoothDomain l u CX CY₁ CY₂ (rawPath s) ∧
        ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
          let γs := eqdQuantileRaw (rawPath s) q (x, t)
          rawPath s ((x, t), γs) = pa ((x, t), eqdQuantileRaw pa q (x, t))) ∧
      (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
        (∫ y in (0 : ℝ)..eqdQuantileRaw pa q (x, t), h ((x, t), y)) =
          eqdMarginal pa (x, t) ∧ 0 < eqdMarginal pa (x, t)) := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨r,C0,CT,CY,CYY,hr,hsmall,hC0,hCT,hCY,hCYY,hBand,H,h,hm,hi,hH,hnorm,hT,hY,hB,hExt,h0,hPref⟩ :=
    EqdSmoothDirectionComponents.anchor_smooth_direction μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  obtain ⟨hpa,_hcpa,_hmpa,hpaB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  have hpaRep := eqdAnchorDensity_represents μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  obtain ⟨ct,hct,hStep⟩ := EqdInvariantPathComponents.common_step l u CX CY₁ CY₂ r C0 CT CY CYY
    hb.1 hb.2.1 hd.1 hd.2.1 hd.2.2.1 hr hC0 hCT hCY hCYY
  let rawPath := fun (s : ℝ) (o : (X × ℝ) × ℝ) => pa o+s*h o
  refine ⟨H,h,hm,hi,hH,hnorm,ct,hct,rawPath,?_,h0,?_,hPref⟩
  · intro s _hs
    rfl
  · intro s hs
    have hstep := hStep s hs
    have hSmooth : EqdSmoothDomain l u CX CY₁ CY₂ (rawPath s) :=
      EqdInvariantPathComponents.affine_smooth_domain pa h l u CX CY₁ CY₂ C0 CT CY CYY s hpa (fun x t ht y hy => hpaB x t y ht hy) hT hY hB
        ⟨hstep.1,hstep.2.1,hstep.2.2.1,hstep.2.2.2.1,hstep.2.2.2.2.1⟩
    have hPos (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
        0 < rawPath s ((x,t),y) := by
      have hh := ((hSmooth x).2.2 t ht y hy).1
      linarith [hb.1]
    have hMeas : Measurable (rawPath s) := hpaRep.1.add (measurable_const.mul hm)
    have hLaw := EqdInvariantPathComponents.affine_actual_pathlaw μX P pa h H hpaRep hm hi hH h0 s (fun x t ht y hy => (hPos x t ht y hy).le)
    have hWeak := eqd_smooth_domain_subset_weak μX l u CX CY₁ CY₂ (rawPath s) hMeas hSmooth
    refine ⟨hLaw,hWeak,hSmooth,?_⟩
    intro x t ht
    let m := eqdMarginal pa (x,t)
    let f := fun y => pa ((x,t),y)/m
    let bar := fun y => h ((x,t),y)/m
    have hmPos : 0 < m := (hPref x t ht).2
    have hN := EqdInvariantMeasurableComponents.normalized_anchor_sections
      μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed x t ht
    have hBase : Assumptions.AlphaInvariantDensity f (l/u) :=
      ⟨hN.1,hN.2.1,div_pos hb.1 hb.2.1,hN.2.2⟩
    have hQ0 := EqdInvariantMeasurableComponents.normalized_quantile_eq pa (x,t) q hN.1 hq
    have hInterval : Assumptions.AlphaInvariantInterval (2*r)
        (Definitions.UnivariateQuantile f q hBase.1 hq) (1-2*r) := by
      rw [hQ0]
      have hh := hBand x t ht
      exact ⟨by positivity,by linarith [hh.1],by linarith [hh.2],by linarith⟩
    have hExtension : Assumptions.AlphaInvariantExtension f bar
        (Definitions.UnivariateQuantile f q hBase.1 hq) (2*r) (1-2*r) := by
      rw [hQ0]
      exact hExt x t ht
    have hBar0 : (∫ y in (0 : ℝ)..1, bar y) = 0 := by
      rw [intervalIntegral.integral_div,h0 x t ht,zero_div]
    have hAlg (y : ℝ) : f y+s*bar y = rawPath s ((x,t),y)/m := by
      dsimp only [f,bar,rawPath]
      rw [add_div,mul_div_assoc]
    have hPertC : ContinuousOn (fun y => f y+s*bar y) (Set.Icc (0 : ℝ) 1) :=
      hBase.2.1.continuousOn.add (continuousOn_const.mul hExtension.1.continuousOn)
    have hFi : IntervalIntegrable f volume 0 1 := hBase.2.1.continuousOn.intervalIntegrable_of_Icc (by norm_num)
    have hBi : IntervalIntegrable bar volume 0 1 := hExtension.1.continuousOn.intervalIntegrable_of_Icc (by norm_num)
    have hPert : unitIntervalDensity (fun y => f y+s*bar y) := by
      refine ⟨hPertC.integrableOn_Icc,?_,?_⟩
      · intro y hy
        change 0 ≤ f y+s*bar y
        rw [hAlg y]
        exact div_nonneg (hPos x t ht y hy).le hmPos.le
      · rw [intervalIntegral.integral_add hFi (hBi.const_mul s),intervalIntegral.integral_const_mul,
          hBase.1.2.2,hBar0,mul_zero,add_zero]
    have hMass : eqdMarginal (rawPath s) (x,t) = m := by
      change (∫ y in (0 : ℝ)..1, pa ((x,t),y)+s*h ((x,t),y)) = m
      rw [intervalIntegral.integral_add (((hpa x).2.1 t ht).continuousOn.intervalIntegrable_of_Icc (by norm_num))
        (((hY x t ht).continuous.continuousOn.intervalIntegrable_of_Icc (by norm_num)).const_mul s),
        intervalIntegral.integral_const_mul,h0 x t ht,mul_zero,add_zero]
      rfl
    have hNormFn : (fun y => f y+s*bar y) = (fun y => rawPath s ((x,t),y)/eqdMarginal (rawPath s) (x,t)) := by
      funext y
      rw [hMass]
      exact hAlg y
    have hUnit : unitIntervalDensity (fun y => rawPath s ((x,t),y)/eqdMarginal (rawPath s) (x,t)) := by
      rw [← hNormFn]
      exact hPert
    have hQpert : Definitions.AlphaInvariantPerturbedQuantile f bar s q hPert hq = eqdQuantileRaw (rawPath s) q (x,t) := by
      have hh := EqdInvariantMeasurableComponents.normalized_quantile_eq (rawPath s) (x,t) q hUnit hq
      unfold Definitions.UnivariateQuantile at hh
      rw [← hNormFn] at hh
      exact hh
    have hRootData := EqdAnchorComponents.positive_density_quantile_root ((hpa x).2.1 t ht).continuousOn
      (fun y hy => hb.1.trans_le (hpaB x t y ht hy).1) q hq
    have hRoot : (∫ y in (0 : ℝ)..eqdQuantileRaw pa q (x,t), pa ((x,t),y)) = q*m := hRootData.2.1
    have hLoc : eqdQuantileRaw (rawPath s) q (x,t) ∈ Set.Icc (2*r) (1-2*r) :=
      EqdInvariantPathComponents.affine_quantile_location (fun y => pa ((x,t),y)) (fun y => h ((x,t),y)) q l r C0 s
        (eqdQuantileRaw pa q (x,t)) ((hpa x).2.1 t ht).continuousOn (hY x t ht).continuous.continuousOn
        hq hb.1 hr hsmall hC0 (fun y hy => (hpaB x t y ht hy).1) (fun y _hy => (hB x t ht y).1)
        (h0 x t ht) (hBand x t ht) hRoot hstep.2.2.2.2.2 (hPos x t ht)
    have hAlphaLoc : Assumptions.AlphaInvariantQuantileLocation
        (Definitions.AlphaInvariantPerturbedQuantile f bar s q hPert hq) (2*r) (1-2*r) := by
      rw [hQpert]
      exact hLoc
    have hInv := AlphaInvariantPerturbation f bar q (l/u) s (2*r) (1-2*r)
      hBase hq hInterval hExtension hPert hAlphaLoc
    rw [hQpert,hQ0] at hInv
    have hScaled := congrArg (fun v : ℝ => v*m) hInv
    dsimp only [f,bar] at hScaled
    field_simp [hmPos.ne'] at hScaled
    exact hScaled

end Papers.GeneralFunctional
