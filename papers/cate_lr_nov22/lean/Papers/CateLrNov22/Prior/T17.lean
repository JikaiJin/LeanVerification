module
public import Papers.CateLrNov22.Prior.Helpers.SobolevSpaces
public import Papers.CateLrNov22.Prior.Helpers.PeriodicInterpolation
public import Papers.CateLrNov22.Prior.Helpers.PeriodicCapacity
public import Papers.CateLrNov22.Prior.Helpers.PeriodicTiledPacket
public import Papers.CateLrNov22.Prior.Helpers.LocalizedPacketFromTiling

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

omit hd in
/-- If [the periodic Sobolev order exceeds half the dimension](hyp:hs), then
[the periodic Sobolev RKHS under uniform cube measure admits localized packets
at exponent d/(2s)](goal). -/
lemma periodic_localized_packet (s : ℝ) (hs : (d : ℝ)/2 < s) :
    assumption_localized_packet (cubeMeasure d) (PeriodicH d s hs) ((d : ℝ)/(2*s)) :=
  localized_packet_of_tiled (cubeMeasure d) _ (tiled_packet_periodic s hs)

/-- In positive dimension, if [the periodic Sobolev order exceeds half
the dimension](hyp:hs), then [every ordered Mercer system of the periodic Sobolev
RKHS under uniform cube measure admits constants for the capacity bound, two-sided
eigenvalue bounds, and sup-norm interpolation at exponent d/(2s), and the RKHS
admits localized packets at that exponent](goal). -/
theorem periodic_sobolev (s : ℝ) (hs : (d : ℝ)/2 < s) :
    let H := PeriodicH d s hs
    ∀ eigen : {data : (ℕ → ℝ) × (ℕ → PeriodicH d s hs) // orderedMercer (cubeMeasure d) data},
    let data := mercer_system (cubeMeasure d) eigen
    ∃ cLambda CLambda CInfinity : ℝ,
      capacityAt data.1 ((d : ℝ)/(2*s)) CLambda ∧
      assumption_capacity_two_sided data.1 ((d : ℝ)/(2*s)) cLambda CLambda ∧
      assumption_l_infty (cubeMeasure d) H ((d : ℝ)/(2*s)) CInfinity ∧
      assumption_localized_packet (cubeMeasure d) H ((d : ℝ)/(2*s)) := by
  dsimp only
  intro eigen
  have hpacket := periodic_localized_packet d s hs
  obtain ⟨cLambda, CLambda, hcap, htwo⟩ := periodic_capacity d hd s hs eigen
  suffices h : ∃ CInfinity : ℝ,
      assumption_l_infty (cubeMeasure d) (PeriodicH d s hs) ((d : ℝ)/(2*s)) CInfinity by
    obtain ⟨CInfinity, hinfty⟩ := h
    exact ⟨cLambda, CLambda, CInfinity, hcap, htwo, hinfty, hpacket⟩
  exact periodic_interpolation d hd s hs

end
end Papers.CateLrNov22.Prior
