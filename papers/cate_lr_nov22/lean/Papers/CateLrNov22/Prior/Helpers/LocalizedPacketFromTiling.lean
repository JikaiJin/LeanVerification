module
public import Papers.CateLrNov22.Prior.Helpers.Kernel

/-! A single localized packet selected from a nonempty tiled family. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
noncomputable section

/-- If [the RKHS admits tiled packets at the given spectral exponent under the
population measure](hyp:ht), then [it admits a localized packet with uniform
norm-comparison constants at every sufficiently small positive scale](goal). -/
lemma localized_packet_of_tiled {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ]
    (PX : Measure X) (p : ℝ) (ht : assumption_tiled_packet PX H p) :
    assumption_localized_packet PX H p := by
  obtain ⟨tau0, cN, CH, c2, C2, c1, C1, Ci,
    htau0, hcN, hCH, hc2, hC2, hc1, hC1, hCi, ht⟩ := ht
  refine ⟨tau0, c2, C2, c1, C1, Ci, htau0, hc2, hC2, hc1, hC1, hCi, ?_⟩
  intro tau htau htau0'
  obtain ⟨N, h, hcount, _, hsingle, _⟩ := ht tau htau htau0'
  have hN : 0 < N := by
    have hpos : (0 : ℝ) < N := (mul_pos hcN (Real.rpow_pos_of_pos htau _)).trans_le hcount
    exact_mod_cast hpos
  exact ⟨h ⟨0, hN⟩, hsingle ⟨0, hN⟩⟩


end
end Papers.CateLrNov22.Prior
