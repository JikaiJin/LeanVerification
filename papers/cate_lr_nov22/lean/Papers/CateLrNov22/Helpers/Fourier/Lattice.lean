module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Prior.Helpers.PeriodicLatticeCounting

/-! Current paper statements over the preserved Prior development. -/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open scoped ENNReal BigOperators Topology
noncomputable section

/-- In [dimension d](hyp:d), the [lattice counting function](goal) counts integer
lattice points whose Euclidean norm is at most [the nonnegative radius L](hyp:L). -/
def latticeCountingFunction (d : ℕ) (L : NNReal) : ℕ := -- @realizes N(count of integer lattice points in the closed Euclidean ball of nonnegative radius L)
  Set.ncard {k : Fin d → ℤ | ‖WithLp.toLp 2 (fun i => (k i : ℝ))‖ ≤ (L : ℝ)}

-- @node: latticeNormSq
/-- For any integer lattice point, [its squared Euclidean norm equals the sum
of the squares of its coordinates](goal). -/
lemma latticeNormSq {d : ℕ} (k : Fin d → ℤ) :
    ‖WithLp.toLp 2 (fun i => (k i : ℝ))‖^2 =
      PeriodicLatticeCounting.energy k := by
  exact EuclideanSpace.real_norm_sq_eq _

-- @node: latticeMemBall
/-- [An integer lattice point belongs to the finite lattice ball of integer
radius n exactly when its Euclidean norm is at most n](goal). -/
lemma latticeMemBall {d n : ℕ} (k : Fin d → ℤ) :
    k ∈ PeriodicLatticeCounting.ball d n ↔
      ‖WithLp.toLp 2 (fun i => (k i : ℝ))‖ ≤ (n : ℝ) := by
  rw [PeriodicLatticeCounting.mem_ball, ← latticeNormSq]
  exact sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)

-- @node: latticePrefixCard
/-- If [a complete enumeration of integer lattice points has nondecreasing
Euclidean norms](hyp:he) and [its point with index j has norm at most the integer
radius n](hyp:hn), then [the lattice ball of radius n contains at least j + 1
points](goal), with enumeration indices starting at zero. -/
lemma latticePrefixCard {d : ℕ} (e : ℕ ≃ (Fin d → ℤ))
    (he : Monotone (fun j => ‖WithLp.toLp 2 (fun i => (e j i : ℝ))‖))
    (j n : ℕ) (hn : ‖WithLp.toLp 2 (fun i => (e j i : ℝ))‖ ≤ (n : ℝ)) :
    j+1 ≤ (PeriodicLatticeCounting.ball d n).card := by
  classical
  have h := Finset.card_le_card_of_injOn e
    (s := Finset.range (j+1)) (t := PeriodicLatticeCounting.ball d n)
    (fun i hi => (latticeMemBall _).mpr ((he (by simpa using hi)).trans hn))
    (fun _ _ _ _ hij => e.injective hij)
  simpa using h

-- @node: latticeNormLeOfCard
/-- If [a complete enumeration of integer lattice points has nondecreasing
Euclidean norms](hyp:he) and [j is smaller than the number of points in the lattice
ball of integer radius n](hyp:hn), then [the point with index j has Euclidean
norm at most n](goal), with enumeration indices starting at zero. -/
lemma latticeNormLeOfCard {d : ℕ} (e : ℕ ≃ (Fin d → ℤ))
    (he : Monotone (fun j => ‖WithLp.toLp 2 (fun i => (e j i : ℝ))‖))
    (j n : ℕ) (hn : j < (PeriodicLatticeCounting.ball d n).card) :
    ‖WithLp.toLp 2 (fun i => (e j i : ℝ))‖ ≤ (n : ℝ) := by
  classical
  by_contra h
  have hlt : (n : ℝ) < ‖WithLp.toLp 2 (fun i => (e j i : ℝ))‖ := lt_of_not_ge h
  have hc := Finset.card_le_card_of_injOn e.symm
    (s := PeriodicLatticeCounting.ball d n) (t := Finset.range j)
    (fun k hk => by
      apply Finset.mem_range.mpr
      by_contra hj
      have hm := he (Nat.le_of_not_gt hj)
      simp only [Equiv.apply_symm_apply] at hm
      exact (not_le_of_gt hlt) (hm.trans ((latticeMemBall k).mp hk)))
    (fun _ _ _ _ hij => e.symm.injective hij)
  have : (PeriodicLatticeCounting.ball d n).card ≤ j := by simpa using hc
  omega

-- PRIOR: Papers.CateLrNov22.Prior.PeriodicLatticeCounting.polynomial_count
-- @node: lem:lattice-count
/-- If [the dimension d is at least one](hyp:hd), then [there are positive
constants c and C such that, for every complete enumeration of integer lattice
points in nondecreasing Euclidean norm and every index j starting at zero,
the square root of one plus the squared norm of point j lies between c and C
times (j + 1) to the power 1/d](goal). -/
lemma Results.latticeCount (d : ℕ) (hd : 1 ≤ d) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ e : ℕ ≃ (Fin d → ℤ), -- @realizes k_j(complete nondecreasing-norm enumeration of integer lattice points)
      Monotone (fun j => ‖WithLp.toLp 2 (fun i => (e j i : ℝ))‖) →
      ∀ j : ℕ,
        c*((j+1 : ℕ) : ℝ)^(1/(d : ℝ)) ≤
          Real.sqrt (1+‖WithLp.toLp 2 (fun i => (e j i : ℝ))‖^2) ∧
        Real.sqrt (1+‖WithLp.toLp 2 (fun i => (e j i : ℝ))‖^2) ≤
          C*((j+1 : ℕ) : ℝ)^(1/(d : ℝ))  := by
  have hd0 : d ≠ 0 := by omega
  have hdr : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨1/9, 2*(d : ℝ)+1, by norm_num, by positivity, ?_⟩
  intro e he j
  let R := ‖WithLp.toLp 2 (fun i => (e j i : ℝ))‖
  let t : ℝ := ((j+1 : ℕ) : ℝ)^(1/(d : ℝ))
  have hR : 0 ≤ R := norm_nonneg _
  have ht : 0 ≤ t := Real.rpow_nonneg (by positivity) _
  have ht1 : 1 ≤ t := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ j+1 by omega))
    (by positivity)
  have htpow : t^d = ((j+1 : ℕ) : ℝ) := by
    dsimp [t]
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) hd0]
  have hs : 0 ≤ Real.sqrt (1+R^2) := Real.sqrt_nonneg _
  have hs2 : (Real.sqrt (1+R^2))^2 = 1+R^2 := Real.sq_sqrt (by positivity)
  have hs1 : 1 ≤ Real.sqrt (1+R^2) := by nlinarith [sq_nonneg R]
  have hsR : R ≤ Real.sqrt (1+R^2) := by nlinarith
  constructor
  · let n : ℕ := ⌈R⌉₊ + 1
    have hn : 1 ≤ n := by dsimp [n]; omega
    have hRn : R ≤ (n : ℝ) := by
      have := Nat.le_ceil R
      dsimp [n]
      push_cast
      linarith
    have hnR : (n : ℝ) ≤ R+2 := by
      have := Nat.ceil_lt_add_one hR
      dsimp [n]
      push_cast
      linarith
    have hc := latticePrefixCard e he j n hRn
    have hb := (PeriodicLatticeCounting.polynomial_count d n hd hn).2
    have hp : t^d ≤ (3*(n : ℝ))^d := by
      rw [htpow, mul_pow]
      have hcReal : ((j+1 : ℕ) : ℝ) ≤ ((PeriodicLatticeCounting.ball d n).card : ℝ) := by
        exact_mod_cast hc
      exact hcReal.trans hb
    have htn : t ≤ 3*(n : ℝ) :=
      (pow_le_pow_iff_left₀ ht (by positivity) hd0).mp hp
    change 1/9*t ≤ Real.sqrt (1+R^2)
    nlinarith
  · let n : ℕ := ⌈t⌉₊
    have hn : 1 ≤ n := (Nat.one_le_ceil_iff).mpr (by linarith)
    have htn : t ≤ (n : ℝ) := Nat.le_ceil t
    have hnt : (n : ℝ) ≤ t+1 := (Nat.ceil_lt_add_one ht).le
    have hb := (PeriodicLatticeCounting.polynomial_count d (d*n) hd
      (by nlinarith)).1
    have hpow : ((j+1 : ℕ) : ℝ) ≤ ((PeriodicLatticeCounting.ball d (d*n)).card : ℝ) := by
      calc
        ((j+1 : ℕ) : ℝ) = t^d := htpow.symm
        _ ≤ (n : ℝ)^d := pow_le_pow_left₀ ht htn d
        _ = ((d*n : ℕ) / (d : ℝ))^d := by
          push_cast
          rw [mul_div_cancel_left₀ _ (ne_of_gt hdr)]
        _ ≤ _ := hb
    have hc : j < (PeriodicLatticeCounting.ball d (d*n)).card := by
      have : j+1 ≤ (PeriodicLatticeCounting.ball d (d*n)).card := by exact_mod_cast hpow
      omega
    have hbound := latticeNormLeOfCard e he j (d*n) hc
    have hupper : R ≤ (d : ℝ)*(n : ℝ) := by simpa [R] using hbound
    have hroot : Real.sqrt (1+R^2) ≤ R+1 := by nlinarith
    change Real.sqrt (1+R^2) ≤ (2*(d : ℝ)+1)*t
    nlinarith [mul_nonneg (le_of_lt hdr) (sub_nonneg.mpr hnt),
      mul_nonneg (le_of_lt hdr) (sub_nonneg.mpr ht1)]

end
end Papers.CateLrNov22
