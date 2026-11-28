module
public import Papers.CateLrNov22.Prior.T15
public import Papers.CateLrNov22.Prior.T17
public import Papers.CateLrNov22.Prior.Helpers.TiledNative
public import Papers.CateLrNov22.Prior.Helpers.PeriodicEnergyInterpolation
public import Papers.CateLrNov22.Prior.Helpers.PeriodicParseval
public import Papers.CateLrNov22.Prior.Helpers.PeriodicTiledPacket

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

/-- In positive dimension, [both stationary native spaces and periodic
Sobolev spaces admit tiled packets: for a continuous stationary kernel with
positive integrable spectral density of two-sided polynomial decay of order α
above half the dimension, on a bounded domain with nonempty interior, null
boundary, and design density bounded above and away from zero, the restricted
native space has restriction tilings at exponent d/(2α); for every periodic
Sobolev order s above half the dimension, the periodic RKHS under uniform cube
measure has tiled packets at exponent d/(2s)](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
theorem tiled_packet :
    (∀ (Phi mu : Euclid d → ℝ) [Fact (IsKernelFun (fun x y => Phi (x-y)))]
      (alpha cMinus cPlus cX CX : ℝ) (PX : Measure (Euclid d)) [IsProbabilityMeasure PX]
      (Omega : Set (Euclid d)) (pX : Euclid d → ℝ),
      assumption_ti_packet_kernel d Phi mu → assumption_ti_packet_spectrum d mu alpha cMinus cPlus →
      assumption_ti_packet_domain d PX Omega pX cX CX →
      restrictionTiling d PX Omega (matern_rkhs d Phi Omega)
        (nativeRestrictionNorm d Phi Omega) ((d : ℝ)/(2*alpha))) ∧
    (∀ s : ℝ, ∀ hs : (d : ℝ)/2 < s,
      assumption_tiled_packet (cubeMeasure d) (PeriodicH d s hs) ((d : ℝ)/(2*s))) := by
  constructor
  · intro Phi mu _ alpha cMinus cPlus cX CX PX _ Omega pX hK hS hD
    exact tiled_packet_native Phi mu alpha cMinus cPlus cX CX PX Omega pX hK hS hD
  · intro s hs
    exact tiled_packet_periodic s hs

end
end Papers.CateLrNov22.Prior
