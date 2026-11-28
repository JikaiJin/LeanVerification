module
public import Papers.CateLrNov22.Helpers.Localization
public import Papers.CateLrNov22.Helpers.Fourier.SpectralVersion
public import Papers.CateLrNov22.Prior.T16

/-! Transfer Prior tilings of continuous functions to pointwise disjoint packets. -/

public section

namespace Papers.CateLrNov22
open MeasureTheory StatLean.NonparametricStatistics
open scoped ENNReal BigOperators Topology
noncomputable section

-- @node: tiledPacket_of_prior_of_continuous
/-- Under a covariate measure that assigns positive mass to every nonempty open set, if [every RKHS function is continuous](hyp:hcont) and [the RKHS admits the prior tiled packets with almost surely disjoint nonzero sets and the specified size and norm bounds](hyp:htiled), [it admits tiled packets with pointwise disjoint nonzero sets and the required size and norm bounds](goal). -/
lemma tiledPacket_of_prior_of_continuous {X H : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H X ℝ] (PX : Measure X) [PX.IsOpenPosMeasure] (p : ℝ)
    (hcont : ∀ f : H, Continuous (fun x => f x))
    (htiled : Prior.assumption_tiled_packet PX H p) :
    Assumptions.tiledPacket (H := H) PX p := by
  obtain ⟨tau0, cN, CH, c2, C2, c1, C1, Ci,
    htau0, hcN, hCH, hc2, hC2, hc1, hC1, hCi, hf⟩ := htiled
  let ch := min c2 c1
  let Ch := max ch (max C2 (max C1 Ci))
  have hch : 0 < ch := lt_min hc2 hc1
  have hC2Ch : C2 ≤ Ch := (le_max_left _ _).trans (le_max_right _ _)
  have hC1Ch : C1 ≤ Ch :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCiCh : Ci ≤ Ch :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨tau0, cN, CH, ch, Ch, htau0, hcN, hCH, hch, le_max_left _ _, ?_⟩
  intro tau htau hsmall
  obtain ⟨N, h, hN, hdj, hb, he⟩ := hf tau htau hsmall
  refine ⟨N, h, hN, ?_, ?_, he⟩
  · intro j k hjk
    have hopen : IsOpen {x | h j x ≠ 0 ∧ h k x ≠ 0} :=
      (isOpen_ne_fun (hcont (h j)) continuous_const).inter
        (isOpen_ne_fun (hcont (h k)) continuous_const)
    have hempty := hopen.eq_empty_of_measure_zero (hdj j k hjk)
    apply Set.disjoint_left.mpr
    intro x hxj hxk
    have hx : x ∈ ({x | h j x ≠ 0 ∧ h k x ≠ 0} : Set X) := ⟨hxj, hxk⟩
    rw [hempty] at hx
    exact hx
  · intro k
    obtain ⟨hn, hm, h2lo, h2hi, h1lo, h1hi, hinfty⟩ := hb k
    refine ⟨hn, hm, ?_, ?_, ?_, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) htau.le).trans h2lo
    · exact h2hi.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hC2Ch htau.le))
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (Real.rpow_nonneg htau.le _)).trans h1lo
    · exact h1hi.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hC1Ch (Real.rpow_nonneg htau.le _)))
    · exact hinfty.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hCiCh (Real.rpow_nonneg htau.le _)))

end
end Papers.CateLrNov22
