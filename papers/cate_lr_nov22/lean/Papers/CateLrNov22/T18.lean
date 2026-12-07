module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Fourier.SpectralVersion
public import Papers.CateLrNov22.Prior.T15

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

-- PRIOR: Papers.CateLrNov22.Prior.sobolev_as_propti
-- @node: prop:sobolev-as-propti
/-- For [a nonnegative Sobolev order](hyp:s), in [positive dimension](hyp:hd), suppose [the Sobolev order exceeds half the dimension](hyp:hs), [the kernel and its spectral density satisfy the Sobolev spectral representation and polynomial bounds](hyp:hkernel), [the density is bounded above and below by positive constants times one plus squared frequency norm raised to minus the Sobolev order](hyp:hspectrum), [the domain is bounded and measurable up to a null set with nonempty interior and null boundary](hyp:hdomain), and [the design is a probability law on the domain with density bounded above and away from zero](hyp:hdesign). Then [the whole-space RKHS and the continuous representatives of the Sobolev space contain exactly the same functions and have equivalent norms, their restrictions to the domain also coincide with equivalent restriction norms, and the restricted RKHS satisfies the localization condition with exponent dimension divided by twice the Sobolev order](goal). -/
theorem Results.sobolevAsPropti (d : ℕ) (hd : 1 ≤ d) (Phi mu : Euclid d → ℝ)
    [Fact (IsKernelFun (fun x y => Phi (x-y)))] (s : {s : ℝ // 0 ≤ s})
    (cm cp cx Cx : ℝ) (PX : Measure (Euclid d)) (Omega : Set (Euclid d)) (pX : Euclid d → ℝ)
    (hs : Assumptions.sobolevSmoothness d s.1)
    (hkernel : Assumptions.sobolevKernel d Phi mu s.1 cm cp)
    (hspectrum : Assumptions.maternSpectrum d mu s.1 cm cp)
    (hdomain : Assumptions.tiPacketDomain d Omega)
    (hdesign : Assumptions.tiPacketDesign d PX Omega pX cx Cx) :
    (∀ f : Euclid d → ℝ,
      (∃ F : Prior.WholeNative d Phi, (fun x => F x) = f) ↔
      ∃ u : sobolevElement d s, (fun x => Prior.sobolevContinuous d s hs u x) = f) ∧
    (∃ c1 c2 : ℝ, 0 < c1 ∧ c1 ≤ c2 ∧
      ∀ (F : Prior.WholeNative d Phi) (u : sobolevElement d s),
        (∀ x, F x = Prior.sobolevContinuous d s hs u x) →
        c1*Prior.sobolevNorm d s u ≤ ‖F‖ ∧ ‖F‖ ≤ c2*Prior.sobolevNorm d s u) ∧
    Prior.matern_rkhs d Phi Omega = Prior.sobolevRestriction d s hs Omega ∧
    (∃ c1 c2 : ℝ, 0 < c1 ∧ c1 ≤ c2 ∧
      ∀ f ∈ Prior.sobolevRestriction d s hs Omega,
        c1*Prior.sobolevRestrictionNorm d s hs Omega f ≤ Prior.nativeRestrictionNorm d Phi Omega f ∧
        Prior.nativeRestrictionNorm d Phi Omega f ≤ c2*Prior.sobolevRestrictionNorm d s hs Omega f) ∧
    Prior.restrictionLocalization d PX Omega (Prior.matern_rkhs d Phi Omega)
      (Prior.nativeRestrictionNorm d Phi Omega) ((d : ℝ)/(2*s.1))  := by
  let : IsProbabilityMeasure PX := hdesign.1
  obtain ⟨mu', _, hK, hS⟩ :=
    tiPacketSpectrum_priorVersion d Phi mu s.1 cm cp hkernel
  obtain ⟨pX', hpX, hD⟩ := tiPacketDomainDesign_to_prior d PX Omega pX cx Cx hdomain hdesign
  have hprior := Prior.sobolev_as_propti d hd Phi mu' s hs cm cp cx Cx
    PX Omega pX' hD ⟨hK, hS⟩
  refine ⟨?_, ?_, hprior.2.2.1, ?_, hprior.2.2.2.2.2⟩
  · intro f
    constructor
    · rintro ⟨F, rfl⟩
      obtain ⟨u, hu, _⟩ := Prior.matern_native_to_sobolev Phi mu' s hs cm cp ⟨hK, hS⟩ F
      exact ⟨u, funext hu⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨F, hF, _⟩ := Prior.matern_sobolev_to_native Phi mu' s hs cm cp ⟨hK, hS⟩ u
      exact ⟨F, funext hF⟩
  · let B := Real.sqrt (cp*(2*Real.pi)^d)
    let D := Real.sqrt (((2*Real.pi)^d)⁻¹/cm)
    have hB : 0 < B := Real.sqrt_pos.mpr (mul_pos (hS.2.1.trans_le hS.2.2.1) (by positivity))
    refine ⟨B⁻¹, max B⁻¹ D, inv_pos.mpr hB, le_max_left _ _, ?_⟩
    intro F u hFu
    obtain ⟨v, hv, hvN⟩ := Prior.matern_native_to_sobolev Phi mu' s hs cm cp ⟨hK, hS⟩ F
    have helem : v.element.1 = u.element.1 := by
      apply Lp.ext
      filter_upwards [(Prior.sobolevContinuous_spec d s hs v).1,
        (Prior.sobolevContinuous_spec d s hs u).1] with x hvx hux
      rw [← hvx, ← hux, hv x, hFu x]
    have hnorm : Prior.sobolevNorm d s v = Prior.sobolevNorm d s u := by
      unfold Prior.sobolevNorm Prior.sobolevFourierEnergy
      rw [helem]
    rw [hnorm] at hvN
    obtain ⟨G, hG, hGN⟩ := Prior.matern_sobolev_to_native Phi mu' s hs cm cp ⟨hK, hS⟩ u
    have hGF : G = F := DFunLike.ext _ _ (fun x => (hG x).trans (hFu x).symm)
    rw [hGF] at hGN
    constructor
    · rw [inv_mul_eq_div]
      exact (div_le_iff₀ hB).mpr (hvN.trans_eq (mul_comm B ‖F‖))
    · exact hGN.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.sqrt_nonneg _))
  · obtain ⟨c1, c2, hc1, hc2, hn⟩ := hprior.2.2.2.1
    refine ⟨min c1 c2, c2, ?_, min_le_right _ _, ?_⟩
    · exact lt_min hc1 hc2
    · intro f hf
      refine ⟨?_, (hn f hf).2⟩
      apply le_trans _ (hn f hf).1
      apply mul_le_mul_of_nonneg_right (min_le_left _ _)
      apply le_csInf
      · obtain ⟨u, hu⟩ := hf
        exact ⟨_, u, hu, rfl⟩
      · rintro t ⟨u, _, rfl⟩
        exact Real.sqrt_nonneg _

end
end Papers.CateLrNov22
