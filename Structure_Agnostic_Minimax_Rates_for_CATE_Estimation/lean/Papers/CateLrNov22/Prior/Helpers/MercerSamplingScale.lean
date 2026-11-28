module
public import Papers.CateLrNov22.Prior.Helpers.TiledSamplingScale

/-! Rounding down the polynomial Mercer cutoff while retaining its exact budget. -/

public section

namespace Papers.CateLrNov22.Prior
open Filter
open scoped Topology

/-- If [p is positive](hyp:hp) and [c is positive](hyp:hc), then [there is a positive
constant D such that, for every positive radius R and all sufficiently large positive
sample sizes n, some integer J is at least one, is at least D times n R squared raised
to p/(1+p), and satisfies J times J to the power 1/p divided by c at most n R squared](goal). -/
lemma mercer_sampling_scale (p c : ℝ) (hp : 0 < p) (hc : 0 < c) :
    ∃ D : ℝ, 0 < D ∧ ∀ R : ℝ, 0 < R → ∃ n0 : ℕ,
      ∀ n : ℕ, n0 ≤ n → 1 ≤ n → ∃ J : ℕ,
        1 ≤ J ∧ D*((n : ℝ)*R^2)^(p/(1+p)) ≤ (J : ℝ) ∧
        (J : ℝ)*((J : ℝ)^(1/p)/c) ≤ (n : ℝ)*R^2 := by
  let q := p/(1+p)
  let A := c^q
  have hp1 : 0 < 1+p := by linarith
  have hq : 0 < q := div_pos hp hp1
  have hA : 0 < A := Real.rpow_pos_of_pos hc _
  have ha : 0 < 1+1/p := by positivity
  have hqa : q*(1+1/p) = 1 := by dsimp [q]; field_simp; ring
  refine ⟨A/2, by positivity, ?_⟩
  intro R hR
  have hz : Tendsto (fun n : ℕ => (n : ℝ)*R^2) atTop atTop :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).atTop_mul_const
      (sq_pos_of_pos hR)
  have hlarge := (((tendsto_rpow_atTop hq).comp hz).const_mul_atTop hA).eventually
    (eventually_ge_atTop 2)
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 hlarge
  refine ⟨n0, ?_⟩
  intro n hn hn1
  let z := (n : ℝ)*R^2
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hzpos : 0 < z := mul_pos hnpos (sq_pos_of_pos hR)
  let t := A*z^q
  let J := ⌊t⌋₊
  have ht : 2 ≤ t := hn0 n hn
  have hfloor : (J : ℝ) ≤ t := Nat.floor_le (by dsimp [t]; positivity)
  have hfloor' : t-1 < (J : ℝ) := Nat.sub_one_lt_floor t
  have hJ : 1 ≤ J := by
    have : (1 : ℝ) ≤ J := by linarith
    exact_mod_cast this
  have hJpos : (0 : ℝ) < J := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hJ)
  refine ⟨J, hJ, ?_, ?_⟩
  · change A/2*z^q ≤ (J : ℝ)
    have : A/2*z^q = t/2 := by dsimp [t]; ring
    rw [this]
    linarith
  · have htenergy : t^(1+1/p) = c*z := by
      dsimp only [t, A]
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hc.le, ← Real.rpow_mul hzpos.le, hqa, Real.rpow_one, Real.rpow_one]
    calc
      (J : ℝ)*((J : ℝ)^(1/p)/c) = (J : ℝ)^(1+1/p)/c := by
        rw [Real.rpow_add hJpos, Real.rpow_one]
        ring
      _ ≤ t^(1+1/p)/c := div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) hfloor ha.le) hc.le
      _ = z := by rw [htenergy]; field_simp

end Papers.CateLrNov22.Prior
