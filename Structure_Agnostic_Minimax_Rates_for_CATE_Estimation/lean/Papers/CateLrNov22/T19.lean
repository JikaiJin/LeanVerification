module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Fourier.Definitions
public import Papers.CateLrNov22.Helpers.Kernel
public import Papers.CateLrNov22.Helpers.Localization
public import Papers.CateLrNov22.Helpers.Fourier.CubePackets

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

-- PRIOR: Papers.CateLrNov22.Prior.sobolev_cube
-- @node: prop:sobolev-cube
/-- In [positive dimension](hyp:hd), suppose [the domain is the open unit cube, its design law is uniform, and the kernel has the Sobolev spectral representation at an order above half the dimension](hyp:hsetting), and [the spectral density is bounded above and below by positive constants times one plus squared frequency norm raised to minus that order](hyp:hspectrum). Then [for the given ordered Mercer system of the cube RKHS, there are capacity and interpolation constants such that polynomial capacity, the uniform interpolation inequality, localized packets, and tiled packets all hold with exponent dimension divided by twice the Sobolev order](goal). -/
theorem Results.sobolevCube (d : ℕ) (hd : 1 ≤ d) (Phi mu : Euclid d → ℝ)
    [Fact (IsKernelFun (fun x y => Phi (x-y)))] (s cm cp : ℝ)
    (PX : Measure (Euclid d)) (Omega : Set (Euclid d))
    (hsetting : Assumptions.sobolevCubeSetting d PX Omega Phi mu s cm cp)
    (hspectrum : Assumptions.maternSpectrum d mu s cm cp)
    (data : {data : (ℕ → ℝ) × (ℕ → Prior.CubeNativeH d Phi) //
      Prior.orderedMercer (cubeMeasure d) data}) :
    let H := Prior.CubeNativeH d Phi
    ∃ Cl Ci : ℝ,
      Assumptions.capacityCond data.1.1 ((d : ℝ)/(2*s)) Cl ∧
      Assumptions.lInfty (cubeMeasure d) H ((d : ℝ)/(2*s)) Ci ∧
      Assumptions.localizedPacket (H := H) (cubeMeasure d) ((d : ℝ)/(2*s)) ∧
      Assumptions.tiledPacket (H := H) (cubeMeasure d) ((d : ℝ)/(2*s)) := by
  obtain ⟨mu', heq, hK, hS⟩ :=
    tiPacketSpectrum_priorVersion d Phi mu s cm cp hsetting.2.2
  have hsetting' : Prior.assumption_sobolev_cube_setting d PX Omega Phi mu' s cm cp :=
    ⟨hsetting.1, hsetting.2.1, hK, hS⟩
  obtain ⟨Cl, Ci, hcap, hinfty, hlocal, htiled⟩ :=
    Prior.sobolev_cube d hd Phi mu' s cm cp PX Omega hsetting' data
  refine ⟨Cl, Ci, hcap, hinfty,
    localizedPacket_of_prior (cubeMeasure d) ((d : ℝ)/(2*s)) hlocal, ?_⟩
  exact tiledPacket_of_prior_of_continuous (cubeMeasure d) ((d : ℝ)/(2*s))
    (continuous_coe_of_continuous_scalarKernel (Prior.cubeNative_setup d Phi hK.1).2.1)
    htiled

end
end Papers.CateLrNov22
