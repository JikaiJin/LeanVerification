module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Fourier.Definitions
public import Papers.CateLrNov22.Helpers.Localization
public import Papers.CateLrNov22.Helpers.Fourier.TiledNative
public import Papers.CateLrNov22.Helpers.Fourier.TiledPeriodic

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

-- PRIOR: Papers.CateLrNov22.Prior.tiled_packet
-- @node: prop:tiled-packet
/-- In [positive dimension](hyp:hd), [the restricted RKHS of every translation-invariant kernel with polynomially bounded positive spectral density of order alpha above half the dimension admits tiled packets with exponent dimension divided by twice alpha whenever the bounded domain is measurable up to a null set with nonempty interior and null boundary and the design density is bounded above and away from zero; the periodic Sobolev RKHS under uniform cube design also admits tiled packets with exponent dimension divided by twice its order whenever that order exceeds half the dimension](goal). -/
theorem Results.tiledPacket (d : ℕ) (hd : 1 ≤ d) :
    (∀ (Phi mu : Euclid d → ℝ) [Fact (IsKernelFun (fun x y => Phi (x-y)))]
      (alpha cm cp cx Cx : ℝ) (PX : Measure (Euclid d)) (Omega : Set (Euclid d)) (pX : Euclid d → ℝ),
      Assumptions.tiPacketSpectrum d Phi mu alpha cm cp → Assumptions.tiPacketDomain d Omega →
      Assumptions.tiPacketDesign d PX Omega pX cx Cx →
      restrictionTiling d PX Omega (Prior.matern_rkhs d Phi Omega)
        (Prior.nativeRestrictionNorm d Phi Omega) ((d : ℝ)/(2*alpha))) ∧
    (∀ (PX : Measure (Cube d)) (s : ℝ) (hs : Assumptions.periodicSobolevSetting d PX s),
      Assumptions.tiledPacket (H := periodicSobolev d s hs.2.1) (cubeMeasure d) ((d : ℝ)/(2*s))) := by
  constructor
  · intro Phi mu inst alpha cm cp cx Cx PX Omega pX hS hD hX
    let : IsProbabilityMeasure PX := hX.1
    obtain ⟨mu', heq, hK, hS'⟩ :=
      tiPacketSpectrum_priorVersion d Phi mu alpha cm cp hS
    obtain ⟨pX', hpX, hdomain⟩ := tiPacketDomainDesign_to_prior d PX Omega pX cx Cx hD hX
    exact nativeRestrictionTiling_pointwise Phi mu' alpha cm cp cx Cx PX Omega pX' hK hS' hdomain
  · intro PX s hs
    exact periodicTiling_pointwise d s hs.2.1

end
end Papers.CateLrNov22
