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

-- PRIOR: Papers.CateLrNov22.Prior.ti_packet
-- @node: prop:ti-packet
/-- In [positive dimension](hyp:hd), suppose [the translation-invariant kernel has a positive integrable spectral density comparable to one plus squared frequency norm raised to minus alpha, with alpha greater than half the dimension](hyp:hspectrum), [the domain is bounded and measurable up to a null set, has nonempty interior, and has null boundary](hyp:hdomain), and [the design is a probability law on that domain with density bounded above and bounded away from zero](hyp:hdesign). Then [at every sufficiently small positive spatial scale there is a measurable restricted RKHS function of restriction norm at most one, with L² norm comparable to the scale to the power alpha, L¹ norm comparable to the scale to the power alpha plus half the dimension, and essential supremum at most a constant times the scale to the power alpha minus half the dimension; moreover, the restricted RKHS satisfies the localization condition with exponent dimension divided by twice alpha](goal). -/
theorem Results.tiPacket (d : ℕ) (hd : 1 ≤ d) (Phi mu : Euclid d → ℝ)
    [Fact (IsKernelFun (fun x y => Phi (x-y)))] (alpha cm cp cx Cx : ℝ)
    (PX : Measure (Euclid d)) (Omega : Set (Euclid d)) (pX : Euclid d → ℝ)
    (hspectrum : Assumptions.tiPacketSpectrum d Phi mu alpha cm cp)
    (hdomain : Assumptions.tiPacketDomain d Omega)
    (hdesign : Assumptions.tiPacketDesign d PX Omega pX cx Cx) :
    (∃ eps0 ch Ch : ℝ, 0 < eps0 ∧ 0 < ch ∧ ch ≤ Ch ∧ -- @realizes \eps_0(positive spatial threshold chosen before all dilations)
      ∀ eps : ℝ, 0 < eps → eps ≤ eps0 → ∃ h : restrictedRkhs d Phi Omega, -- @realizes \eps(positive spatial dilation parameter) ; @realizes h_\eps(actual restricted RKHS packet at the specified spatial scale)
        Prior.nativeRestrictionNorm d Phi Omega h.1 ≤ 1 ∧ Measurable h.1 ∧
        ch*eps^alpha ≤ Prior.populationNorm (PX.comap Subtype.val) 2 h.1 ∧
        Prior.normBound (PX.comap Subtype.val) 2 h.1 (Ch*eps^alpha) ∧
        ch*eps^(alpha+(d : ℝ)/2) ≤ Prior.populationNorm (PX.comap Subtype.val) 1 h.1 ∧
        Prior.normBound (PX.comap Subtype.val) 1 h.1 (Ch*eps^(alpha+(d : ℝ)/2)) ∧
        Prior.normBound (PX.comap Subtype.val) ⊤ h.1 (Ch*eps^(alpha-(d : ℝ)/2))) ∧
    Prior.restrictionLocalization d PX Omega (Prior.matern_rkhs d Phi Omega)
      (Prior.nativeRestrictionNorm d Phi Omega) ((d : ℝ)/(2*alpha)) := by
  let : IsProbabilityMeasure PX := hdesign.1
  obtain ⟨mu', _, hK, hS⟩ :=
    tiPacketSpectrum_priorVersion d Phi mu alpha cm cp hspectrum
  obtain ⟨pX', hpX, hD⟩ := tiPacketDomainDesign_to_prior d PX Omega pX cx Cx hdomain hdesign
  have hpacket := Prior.ti_packet d hd Phi mu' alpha cm cp cx Cx PX Omega pX' hK hS hD
  have halpha : 0 < alpha :=
    (div_nonneg (Nat.cast_nonneg d) (by norm_num)).trans_lt hS.1
  have hlocalized := (Prior.sobolev_as_propti d hd Phi mu' ⟨alpha, halpha.le⟩
    hS.1 cm cp cx Cx PX Omega pX' hD ⟨hK, hS⟩).2.2.2.2.2
  refine ⟨?_, hlocalized⟩
  obtain ⟨eps0, c2, C2, c1, C1, Ci, cr, Cr,
    heps0, hc2, hC2, hc1, hC1, hCi, hcr, hCr, hf⟩ := hpacket
  let ch := min c2 c1
  let Ch := max ch (max C2 (max C1 Ci))
  have hC2Ch : C2 ≤ Ch := (le_max_left _ _).trans (le_max_right _ _)
  have hC1Ch : C1 ≤ Ch :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCiCh : Ci ≤ Ch :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨eps0, ch, Ch, heps0, lt_min hc2 hc1, le_max_left _ _, ?_⟩
  intro eps heps hsmall
  obtain ⟨h, hmem, hn, hm, h2lo, h2hi, h1lo, h1hi, hinf, _⟩ := hf eps heps hsmall
  refine ⟨⟨h, hmem⟩, hn, hm, ?_, ?_, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Real.rpow_nonneg heps.le _)).trans h2lo
  · exact h2hi.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hC2Ch (Real.rpow_nonneg heps.le _)))
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (Real.rpow_nonneg heps.le _)).trans h1lo
  · exact h1hi.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hC1Ch (Real.rpow_nonneg heps.le _)))
  · exact hinf.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hCiCh (Real.rpow_nonneg heps.le _)))

end
end Papers.CateLrNov22
