module
public import Papers.GeneralFunctional.InvariantSelectionComponents
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section
open MeasureTheory Matrix
open scoped BigOperators Matrix
namespace Papers.GeneralFunctional.InvariantMomentComponents
open InvariantSelectionComponents
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- Assume [`u` is measurable](hyp:hu); [`v` is measurable](hyp:hv); [for every `i`, `(φ i)` is measurable](hyp:hφ); [for every `i`, `(φ i)` is integrable under `ν`](hyp:hφint); [for every `i`, there exists `B : ℝ` such that for every `w`, `|φ i w|` is at most `B`](hyp:hφbound); [for every `z i`, `(fun w => F z w * φ i w)` is integrable under `ν`](hyp:hFint); [for every `z i`, `u z i` equals `∫ w, φ i w ∂ν`](hyp:hurow); [for every `z i`, `v z i` equals `∫ w, F z w * φ i w ∂ν`](hyp:hvrow); [for every `a : Vec3`, `a` differs from `0` implies `ν {w | ∑ i, a i * φ i w = 0}` equals `0`](hyp:hnd). Then [A bounded nondegenerate three-function family gives a jointly measurable bounded direction annihilating both normalization and one conditional moment](goal). -/
theorem exists_bounded_moment_annihilator
    (ν : Measure W) (φ : Fin 3 → W → ℝ) (F : Z → W → ℝ)
    (u v : Z → Vec3) (hu : Measurable u) (hv : Measurable v)
    (hφ : ∀ i, Measurable (φ i)) (hφint : ∀ i, Integrable (φ i) ν)
    (hφbound : ∀ i, ∃ B : ℝ, ∀ w, |φ i w| ≤ B)
    (hFint : ∀ z i, Integrable (fun w => F z w * φ i w) ν)
    (hurow : ∀ z i, u z i = ∫ w, φ i w ∂ν)
    (hvrow : ∀ z i, v z i = ∫ w, F z w * φ i w ∂ν)
    (hnd : ∀ a : Vec3, a ≠ 0 → ν {w | ∑ i, a i * φ i w = 0} = 0) :
    ∃ h : Z × W → ℝ, Measurable h ∧ ∃ C : ℝ, 0 < C ∧
      (∀ zw, |h zw| ≤ C) ∧
      (∀ z, (∫ w, h (z, w) ∂ν) = 0) ∧
      (∀ z, (∫ w, F z w * h (z, w) ∂ν) = 0) ∧
      (∀ z, ν {w | h (z, w) = 0} = 0) := by
  classical
  obtain ⟨c, hc, hc0, hcker, hcbound⟩ := exists_measurable_bounded_kernel u v hu hv
  let B : Fin 3 → ℝ := fun i => Classical.choose (hφbound i)
  have hB (i : Fin 3) (w : W) : |φ i w| ≤ B i := Classical.choose_spec (hφbound i) w
  let h : Z × W → ℝ := fun zw => ∑ i, c zw.1 i * φ i zw.2
  have hm : Measurable h := by
    apply Finset.measurable_fun_sum
    intro i _
    exact (((measurable_pi_apply i).comp hc).comp measurable_fst).mul
      ((hφ i).comp measurable_snd)
  have hbound (zw : Z × W) : |h zw| ≤ 1 + ∑ i, |B i| := by
    have hterm (i : Fin 3) : |c zw.1 i * φ i zw.2| ≤ |B i| := by
      calc
        |c zw.1 i * φ i zw.2| = |c zw.1 i| * |φ i zw.2| := abs_mul _ _
        _ ≤ 1 * |φ i zw.2| :=
          mul_le_mul_of_nonneg_right (hcbound zw.1 i) (abs_nonneg _)
        _ ≤ |B i| := by simpa only [one_mul] using (hB i zw.2).trans (le_abs_self _)
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => hterm i).trans (by linarith))
  have hzero (z : Z) : (∫ w, h (z, w) ∂ν) = 0 := by
    change (∫ w, ∑ i, c z i * φ i w ∂ν) = 0
    rw [integral_finsetSum _ (fun i _ => (hφint i).const_mul (c z i))]
    simp only [integral_const_mul]
    have he := (hcker z).1
    dsimp [dotProduct] at he
    simp_rw [hurow z] at he
    simpa only [mul_comm] using he
  have hFzero (z : Z) : (∫ w, F z w * h (z, w) ∂ν) = 0 := by
    have heq : (fun w => F z w * h (z, w)) =
        (fun w => ∑ i, c z i * (F z w * φ i w)) := by
      funext w
      dsimp [h]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [heq, integral_finsetSum _ (fun i _ => (hFint z i).const_mul (c z i))]
    simp only [integral_const_mul]
    have he := (hcker z).2
    dsimp [dotProduct] at he
    simp_rw [hvrow z] at he
    simpa only [mul_comm] using he
  refine ⟨h, hm, 1 + ∑ i, |B i|, ?_, hbound, hzero, hFzero, ?_⟩
  · have hs : 0 ≤ ∑ i : Fin 3, |B i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  · intro z
    exact hnd (c z) (hc0 z)

/-- With [the equality `a = α * b`](hyp:hbase); [the equality `da = α * db`](hyp:hmoment); [nonvanishing of `b + t * db`](hyp:hden), [The combined centered moment is exactly what is needed to keep a ratio
constant along an affine density path](goal). -/
lemma affine_ratio_eq (a b da db α t : ℝ)
    (hbase : a = α * b) (hmoment : da = α * db) (hden : b + t * db ≠ 0) :
    (a + t * da) / (b + t * db) = α := by
  apply (div_eq_iff hden).mpr
  rw [hbase, hmoment]
  ring

end Papers.GeneralFunctional.InvariantMomentComponents
