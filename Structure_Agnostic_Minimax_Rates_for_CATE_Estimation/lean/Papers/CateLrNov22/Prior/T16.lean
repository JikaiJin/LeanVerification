module
public import Papers.CateLrNov22.Prior.T18
public import Papers.CateLrNov22.Prior.T15
public import Papers.CateLrNov22.Prior.Helpers.CubeNativeExtension
public import Papers.CateLrNov22.Prior.Helpers.CubeLocalAverage
public import Papers.CateLrNov22.Prior.Helpers.CubePolynomialFourier
public import Papers.CateLrNov22.Prior.Helpers.SobolevAveragingIntegral
public import Papers.CateLrNov22.Prior.Helpers.MercerInterpolationCapacity
public import Papers.CateLrNov22.Prior.Helpers.CubeFourierRemainder
public import Papers.CateLrNov22.Prior.Helpers.CubeNativeInterpolation
public import Papers.CateLrNov22.Prior.Helpers.CubeNativePackets

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory StatLean.NonparametricStatistics
open scoped ENNReal BigOperators Topology
noncomputable section
variable (d : ℕ) (hd : 1 ≤ d)
include hd

/-- In positive dimension, under [the uniform-cube Sobolev setting with
a stationary kernel whose spectral density has two-sided polynomial decay of
order s above half the dimension](hyp:hsetting), [every ordered Mercer system of
the cube native RKHS admits constants giving the capacity bound and sup-norm
interpolation inequality at exponent d/(2s), and that RKHS admits both localized
and tiled packets at the same exponent](goal). -/
theorem sobolev_cube (Phi mu : Euclid d → ℝ) [Fact (IsKernelFun (fun x y => Phi (x-y)))]
    (s cMinus cPlus : ℝ) (PX : Measure (Euclid d)) (Omega : Set (Euclid d))
    (hsetting : assumption_sobolev_cube_setting d PX Omega Phi mu s cMinus cPlus)
    :
    let H := CubeNativeH d Phi
    ∀ eigen : {data : (ℕ → ℝ) × (ℕ → CubeNativeH d Phi) // orderedMercer (cubeMeasure d) data},
    let data := mercer_system (cubeMeasure d) eigen
    ∃ CLambda CInfinity : ℝ,
      capacityAt data.1 ((d : ℝ)/(2*s)) CLambda ∧
      assumption_l_infty (cubeMeasure d) H ((d : ℝ)/(2*s)) CInfinity ∧
      assumption_localized_packet (cubeMeasure d) H ((d : ℝ)/(2*s)) ∧
      assumption_tiled_packet (cubeMeasure d) H ((d : ℝ)/(2*s)) := by
  dsimp only
  intro eigen
  obtain ⟨CLambda, CInfinity, hcapacity, hinterp⟩ :=
    cubeNative_capacity_interpolation d hd Phi mu s cMinus cPlus hsetting.2.2 eigen
  have htiled := cubeNative_tiled_packet Phi mu s cMinus cPlus hsetting.2.2
  exact ⟨CLambda, CInfinity, hcapacity, hinterp,
    localized_packet_of_tiled (cubeMeasure d) _ htiled, htiled⟩

end
end Papers.CateLrNov22.Prior
