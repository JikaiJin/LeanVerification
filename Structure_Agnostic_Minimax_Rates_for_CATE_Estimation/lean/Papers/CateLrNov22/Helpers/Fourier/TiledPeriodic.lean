module
public import Papers.CateLrNov22.Helpers.Localization
public import Papers.CateLrNov22.Helpers.Fourier.Definitions
public import Papers.CateLrNov22.Prior.Helpers.PeriodicTiledPacket
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! Transfer of Prior periodic tilings to pointwise disjoint supports. -/

public section

namespace Papers.CateLrNov22
open MeasureTheory StatLean.NonparametricStatistics Prior
open scoped BigOperators ENNReal Topology
noncomputable section

/-- For a design measure assigning positive mass to every nonempty open set, if
[every function in the RKHS is continuous](hyp:hc) and [the RKHS admits packets
with almost-everywhere disjoint supports, packet count of order at least τ to
the power −2p, bounded RKHS norms, two-sided L2 bounds proportional to τ,
two-sided L1 bounds proportional to τ to the power 1 + p, essential-supremum
bounds proportional to τ to the power 1 − p, and a squared RKHS norm bound for
linear combinations by the sum of squared coefficients](hyp:ht), then [it admits
such packets with pointwise disjoint supports and shared positive lower and
upper constants for the L1 and L2 bounds and the essential-supremum upper
bound](goal). -/
-- @node: tiledPacket_of_prior_continuous
lemma tiledPacket_of_prior_continuous {X H : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H X ℝ] (PX : Measure X) [PX.IsOpenPosMeasure] (p : ℝ)
    (hc : ∀ h : H, Continuous (fun x => h x))
    (ht : Prior.assumption_tiled_packet PX H p) : Assumptions.tiledPacket (H := H) PX p := by
  classical
  obtain ⟨tau0, cN, CH, c2, C2, c1, C1, Ci,
    htau0, hcN, hCH, hc2, hC2, hc1, hC1, hCi, hf⟩ := ht
  let ch := min c2 c1
  let Ch := max ch (max C2 (max C1 Ci))
  have hch : 0 < ch := lt_min hc2 hc1
  have hchCh : ch ≤ Ch := le_max_left _ _
  have hC2Ch : C2 ≤ Ch := (le_max_left _ _).trans (le_max_right _ _)
  have hC1Ch : C1 ≤ Ch :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCiCh : Ci ≤ Ch :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨tau0, cN, CH, ch, Ch, htau0, hcN, hCH, hch, hchCh, ?_⟩
  intro tau htau hsmall
  obtain ⟨N, h, hN, hdj, hb, he⟩ := hf tau htau hsmall
  refine ⟨N, h, hN, ?_, ?_, he⟩
  · intro j k hjk
    have hae : (fun x => h j x * h k x) =ᵐ[PX] (fun _ => 0) := by
      have hnull := hdj j k hjk
      have hnot : ∀ᵐ x ∂PX, ¬ (h j x ≠ 0 ∧ h k x ≠ 0) := by
        exact ae_iff.mpr (by simpa only [not_not] using hnull)
      filter_upwards [hnot] with x hx
      by_cases hj : h j x = 0
      · rw [hj, zero_mul]
      · rw [not_not.mp (fun hk => hx ⟨hj, hk⟩), mul_zero]
    have hzero : (fun x => h j x * h k x) = (fun _ => 0) :=
      (Continuous.ae_eq_iff_eq PX ((hc (h j)).mul (hc (h k))) continuous_const).mp hae
    exact Set.disjoint_left.mpr (fun x hxj hxk =>
      (mul_ne_zero hxj hxk) (congrFun hzero x))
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

-- @node: periodicTiling_pointwise
/-- If [the Sobolev order s exceeds half the dimension d](hyp:hs), then [the
periodic Sobolev RKHS on the unit cube with uniform design admits packets with
pointwise disjoint supports: at every sufficiently small positive scale τ their
number is at least a positive constant times τ to the power −d/s, their RKHS
norms are uniformly bounded, their L2 norms are bounded above and below by
positive constants times τ, their L1 norms by positive constants times τ to the
power 1 + d/(2s), and their essential suprema by a constant times τ to the power
1 − d/(2s); every linear combination has squared RKHS norm bounded by a fixed
constant times the sum of squared coefficients](goal). -/
lemma periodicTiling_pointwise (d : ℕ) (s : ℝ) (hs : (d : ℝ) / 2 < s) :
    Assumptions.tiledPacket (H := periodicSobolev d s hs)
      (cubeMeasure d) ((d : ℝ)/(2*s)) := by
  apply tiledPacket_of_prior_continuous (cubeMeasure d) ((d : ℝ)/(2*s))
  · intro h
    exact continuous_coe_of_continuous_scalarKernel
      (Prior.PeriodicNativeSpectrum.continuous_kernel d s hs) h
  · exact Prior.tiled_packet_periodic s hs

end
end Papers.CateLrNov22
