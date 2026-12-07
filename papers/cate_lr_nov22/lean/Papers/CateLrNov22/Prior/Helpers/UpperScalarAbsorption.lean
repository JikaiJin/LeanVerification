module
public import Papers.CateLrNov22.Prior.Helpers.KernelCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Product and scalar bounds for the nuisance-interaction steps of the RKHS upper proof.
Adapted from the checked revised-paper support proofs; no old-paper imports. -/

public section

namespace Papers.CateLrNov22.Prior

/-- If [t is nonnegative](hyp:ht), [A is nonnegative](hyp:hA),
[B is nonnegative](hyp:hB), [β is nonnegative](hyp:hβ), and
[t squared is at most A squared plus B times t to the power 1 − β](hyp:h), then
[t is at most twice A plus the power 1 / (1 + β) of twice B](goal). -/
theorem polynomial_absorption {t A B β : ℝ}
    (ht : 0 ≤ t) (hA : 0 ≤ A) (hB : 0 ≤ B) (hβ : 0 ≤ β)
    (h : t ^ 2 ≤ A ^ 2 + B * t ^ (1 - β)) :
    t ≤ 2 * A + (2 * B) ^ (1 / (1 + β)) := by
  by_cases hsmall : t ≤ 2 * A
  · exact hsmall.trans (le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _))
  have htpos : 0 < t := by linarith
  have hgap := mul_nonneg (by linarith : 0 ≤ t - 2 * A)
    (by linarith : 0 ≤ t + 2 * A)
  have hsplit : t ^ 2 ≤ 2 * B * t ^ (1 - β) := by nlinarith [sq_nonneg A]
  have hid : t ^ (1 + β) * t ^ (1 - β) = t ^ 2 := by
    rw [← Real.rpow_add htpos]
    norm_num
  have hpow : t ^ (1 + β) ≤ 2 * B := by
    refine le_of_mul_le_mul_right (a := t ^ (1 - β)) ?_
      (Real.rpow_pos_of_pos htpos (1 - β))
    simpa only [hid] using hsplit
  have hexp : 0 < 1 + β := by linarith
  have hroot : ((2 * B) ^ (1 / (1 + β))) ^ (1 + β) = 2 * B := by
    rw [← Real.rpow_mul (by positivity)]
    rw [div_mul_cancel₀ 1 hexp.ne', Real.rpow_one]
  have hbound : t ≤ (2 * B) ^ (1 / (1 + β)) := by
    apply (Real.rpow_le_rpow_iff ht (Real.rpow_nonneg (by positivity) _) hexp).mp
    rwa [hroot]
  exact hbound.trans (le_add_of_nonneg_left (by positivity))

/-- If [t is nonnegative](hyp:ht), [A is nonnegative](hyp:hA),
[C is nonnegative](hyp:hC), [q is nonnegative](hyp:hq),
[L is at least one on nonnegative arguments](hyp:hL),
[L is nonincreasing on positive arguments](hyp:hanti), and
[t squared is at most A squared plus C times q times t times L at t](hyp:h), then
[t is at most A plus the larger of one and C times q times L at q](goal). -/
theorem decreasing_profile_absorption {t A C q : ℝ} (L : ℝ → ℝ)
    (ht : 0 ≤ t) (hA : 0 ≤ A) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hL : ∀ x, 0 ≤ x → 1 ≤ L x) (hanti : AntitoneOn L (Set.Ioi 0))
    (h : t ^ 2 ≤ A ^ 2 + C * q * t * L t) :
    t ≤ A + max 1 C * q * L q := by
  let B := C * q * L t
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hC hq) (by linarith [hL t ht])
  have hquad : t ^ 2 ≤ A ^ 2 + B * t := by dsimp [B]; nlinarith only [h]
  have hsolve : t ≤ A + B := by
    by_contra hn
    have hgap : 0 < t - A - B := by linarith
    have hsum : 0 < t + A := by linarith
    have hp := mul_pos hgap hsum
    nlinarith [mul_nonneg hA hB]
  by_cases hzero : q = 0
  · simpa [B, hzero] using hsolve
  have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hzero)
  have hLq : 0 ≤ L q := le_trans zero_le_one (hL q hq)
  by_cases hsmall : t ≤ q
  · have hqL : q ≤ q * L q := by nlinarith [hL q hq]
    have hK : q * L q ≤ max 1 C * q * L q := by
      have hp := mul_nonneg (sub_nonneg.mpr (le_max_left 1 C)) (mul_nonneg hq hLq)
      nlinarith
    exact hsmall.trans (hqL.trans (hK.trans (le_add_of_nonneg_left hA)))
  have htpos : 0 < t := hqpos.trans (lt_of_not_ge hsmall)
  have hprofile : L t ≤ L q := hanti hqpos htpos (le_of_not_ge hsmall)
  have hcompare : B ≤ max 1 C * q * L q := by
    calc
      B ≤ C * q * L q := mul_le_mul_of_nonneg_left hprofile (mul_nonneg hC hq)
      _ ≤ max 1 C * q * L q :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right 1 C) hq) hLq
  exact hsolve.trans (add_le_add le_rfl hcompare)

end Papers.CateLrNov22.Prior

