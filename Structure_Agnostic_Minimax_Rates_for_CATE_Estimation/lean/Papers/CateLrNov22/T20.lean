module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Fourier.Definitions
public import Papers.CateLrNov22.Helpers.Kernel
public import Papers.CateLrNov22.Helpers.Localization
public import Papers.CateLrNov22.Prior.T17

/-! Current paper statements over the preserved Prior development. -/

public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open scoped ENNReal BigOperators Topology
noncomputable section

-- PRIOR: Papers.CateLrNov22.Prior.periodic_sobolev
-- @node: prop:periodic-sobolev
/-- If [the covariate dimension is positive, the Sobolev order exceeds half the dimension, and the design law is uniform on the cube](hyp:hsetting), then [the periodic Sobolev RKHS and its padded Mercer system satisfy polynomial capacity, two-sided polynomial eigenvalue bounds, the uniform interpolation inequality, and the localized-packet condition, all with exponent dimension divided by twice the Sobolev order](goal). -/
theorem Results.periodicSobolev (d : ℕ) (PX : Measure (Cube d)) (s : ℝ)
    (hsetting : Assumptions.periodicSobolevSetting d PX s) :
    let H := periodicSobolev d s hsetting.2.1
    let data := paddedMercer H (periodicCurrentSetup d s hsetting.2.1)
    ∃ cl Cl Ci : ℝ,
      Assumptions.capacityCond data.1.1 ((d : ℝ)/(2*s)) Cl ∧
      Assumptions.capacityTwoSided data.1.1 ((d : ℝ)/(2*s)) cl Cl ∧
      Assumptions.lInfty (cubeMeasure d) H ((d : ℝ)/(2*s)) Ci ∧
      Assumptions.localizedPacket (H := H) (cubeMeasure d) ((d : ℝ)/(2*s)) := by
  dsimp only
  obtain ⟨cl, Cl, Ci, hcap, htwo, hinfty, hpacket⟩ :=
    Prior.periodic_sobolev d hsetting.1 s hsetting.2.1
      (paddedMercer (Papers.CateLrNov22.periodicSobolev d s hsetting.2.1)
        (periodicCurrentSetup d s hsetting.2.1))
  exact ⟨cl, Cl, Ci, hcap, htwo, hinfty,
    localizedPacket_of_prior (cubeMeasure d) ((d : ℝ)/(2*s)) hpacket⟩

end
end Papers.CateLrNov22
