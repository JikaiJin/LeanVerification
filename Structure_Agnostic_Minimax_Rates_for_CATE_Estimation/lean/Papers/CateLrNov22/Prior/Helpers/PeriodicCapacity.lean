module
public import Papers.CateLrNov22.Prior.Helpers.PeriodicSpectralComparison
public import Papers.CateLrNov22.Prior.Helpers.PeriodicCapacityPower

/-! Exact two-sided polynomial capacity for every ordered periodic Mercer system. -/

public section

noncomputable section
namespace Papers.CateLrNov22.Prior

/-- In [positive dimension](hyp:hd), with [Sobolev order s greater than half the
dimension](hyp:hs), [every ordered periodic Mercer system has positive constants
c and C, with c at most C, bounding its j-th eigenvalue below and above by
c and C times $(j+1)^{-2s/d}$, respectively, and satisfies the capacity upper
bound with exponent $d/(2s)$ strictly between zero and one](goal). -/
lemma periodic_capacity (d : ℕ) (hd : 1 ≤ d) (s : ℝ) (hs : (d : ℝ)/2 < s)
    (eigen : {data : (ℕ → ℝ) × (ℕ → PeriodicH d s hs) //
      orderedMercer (cubeMeasure d) data}) :
    ∃ c C : ℝ, capacityAt eigen.1.1 ((d : ℝ)/(2*s)) C ∧
      assumption_capacity_two_sided eigen.1.1 ((d : ℝ)/(2*s)) c C := by
  have hd0 : 0 < d := Nat.zero_lt_of_lt hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hs0 : 0 < s := lt_of_le_of_lt (by positivity) hs
  obtain ⟨c, C, hc, hcC, hbounds⟩ := PeriodicCapacityPower.source_bounds d hd0 s hs0
    eigen.1.1 eigen.2.2.1
    (PeriodicSpectralComparison.ordered_upper_box hd0.ne' hs eigen)
    (PeriodicSpectralComparison.ordered_lower_box hd0.ne' hs eigen)
  have hp : 0 < (d : ℝ)/(2*s) := div_pos hdR (by positivity)
  have hp1 : (d : ℝ)/(2*s) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have he : -1/((d : ℝ)/(2*s)) = -(2*s/(d : ℝ)) := by
    field_simp
  have hb (j : ℕ) :
      c * ((j+1 : ℕ) : ℝ)^(-1/((d : ℝ)/(2*s))) ≤ eigen.1.1 j ∧
      eigen.1.1 j ≤ C * ((j+1 : ℕ) : ℝ)^(-1/((d : ℝ)/(2*s))) := by
    rw [he]
    simpa only [Nat.add_sub_cancel] using hbounds (j+1) (by omega)
  exact ⟨c, C, ⟨hp, hp1, hc.trans_le hcC, fun j => (hb j).2⟩,
    ⟨hp, hp1, hc, hcC, hb⟩⟩

end Papers.CateLrNov22.Prior
