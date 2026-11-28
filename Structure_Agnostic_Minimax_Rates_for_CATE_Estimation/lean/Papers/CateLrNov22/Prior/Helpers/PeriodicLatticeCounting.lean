module
public import Papers.CateLrNov22.Prior.Helpers.PeriodicKernelIntegrals
public import Papers.CateLrNov22.Prior.Helpers.PeriodicFourierPairing

/-! Finite lattice counts for the periodic spectrum, retaining real-mode multiplicities. -/

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Papers.CateLrNov22.Prior.PeriodicLatticeCounting

/-- In [dimension d](hyp:d), the [integer frequency box](goal) consists of all
integer vectors whose coordinates lie between minus [the integer radius n](hyp:n)
and n. -/
def box (d n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(n : ℤ)) (n : ℤ))

/-- [An integer frequency vector belongs to the box of radius n if and only if
each coordinate lies between −n and n, inclusive](goal). -/
lemma mem_box {d n : ℕ} {k : Fin d → ℤ} :
    k ∈ box d n ↔ ∀ j, -(n : ℤ) ≤ k j ∧ k j ≤ n := by
  simp [box, Fintype.mem_piFinset]

/-- [The integer frequency box of radius n in dimension d contains exactly
(2n + 1)ᵈ vectors](goal). -/
lemma card_box (d n : ℕ) : (box d n).card = (2*n+1)^d := by
  have hc : (Finset.Icc (-(n : ℤ)) (n : ℤ)).card = 2*n+1 := by
    rw [Int.card_Icc]
    omega
  simp only [box, Fintype.card_piFinset_const, hc]

/-- The [energy](goal) of [an integer frequency vector k](hyp:k) is the sum
of its squared coordinates, or equivalently its squared Euclidean length. -/
def energy {d : ℕ} (k : Fin d → ℤ) : ℝ := ∑ j, (k j : ℝ)^2

/-- [The squared Euclidean length of every integer frequency vector is
nonnegative](goal). -/
lemma energy_nonneg {d : ℕ} (k : Fin d → ℤ) : 0 ≤ energy k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- [The square of any one coordinate of an integer frequency vector is at
most its squared Euclidean length](goal). -/
lemma coordinate_sq_le {d : ℕ} (k : Fin d → ℤ) (j : Fin d) :
    (k j : ℝ)^2 ≤ energy k :=
  Finset.single_le_sum (fun i _ => sq_nonneg (k i : ℝ)) (Finset.mem_univ j)

/-- If [an integer frequency vector has squared Euclidean length at most
n²](hyp:hk), then [it belongs to the coordinate box of radius n](goal). -/
lemma box_of_energy_le {d n : ℕ} {k : Fin d → ℤ}
    (hk : energy k ≤ (n : ℝ)^2) : k ∈ box d n := by
  apply mem_box.mpr
  intro j
  have hj := (coordinate_sq_le k j).trans hk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlo : -(n : ℝ) ≤ (k j : ℝ) := by nlinarith
  have hhi : (k j : ℝ) ≤ (n : ℝ) := by nlinarith
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

/-- If [an integer frequency vector belongs to the coordinate box of radius
n](hyp:hk), then [its squared Euclidean length is at most d times n²](goal),
where d is the dimension. -/
lemma energy_le_of_box {d n : ℕ} {k : Fin d → ℤ} (hk : k ∈ box d n) :
    energy k ≤ (d : ℝ)*(n : ℝ)^2 := by
  have hb := mem_box.mp hk
  calc
    energy k ≤ ∑ _j : Fin d, (n : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro j _
      have hlo : -(n : ℝ) ≤ (k j : ℝ) := by exact_mod_cast (hb j).1
      have hhi : (k j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hb j).2
      nlinarith [sq_nonneg ((k j : ℝ) - (n : ℝ)),
        mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hlo)]
    _ = _ := by simp

/-- In [dimension d](hyp:d), the [lattice ball](goal) consists of all integer
vectors with Euclidean length at most [the integer radius n](hyp:n). -/
def ball (d n : ℕ) : Finset (Fin d → ℤ) :=
  (box d n).filter (fun k => energy k ≤ (n : ℝ)^2)

/-- [An integer frequency vector belongs to the lattice ball of radius n if
and only if its squared Euclidean length is at most n²](goal). -/
lemma mem_ball {d n : ℕ} {k : Fin d → ℤ} :
    k ∈ ball d n ↔ energy k ≤ (n : ℝ)^2 := by
  simp only [ball, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨box_of_energy_le h, h⟩⟩

/-- [The lattice ball of radius n in dimension d contains at most
(2n + 1)ᵈ integer vectors](goal). -/
lemma card_ball_upper (d n : ℕ) : (ball d n).card ≤ (2*n+1)^d := by
  rw [← card_box d n]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- If [the dimension d is at least one](hyp:hd), then [the lattice ball of
radius dn contains at least (2n + 1)ᵈ integer vectors](goal). -/
lemma card_ball_lower_scaled (d n : ℕ) (hd : 1 ≤ d) :
    (2*n+1)^d ≤ (ball d (d*n)).card := by
  rw [← card_box d n]
  apply Finset.card_le_card
  intro k hk
  apply mem_ball.mpr
  have he := energy_le_of_box hk
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn : (0 : ℝ) ≤ (n : ℝ)^2 := sq_nonneg _
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.mpr hd') (by positivity : (0 : ℝ) ≤ d),
    mul_nonneg (by nlinarith : (0 : ℝ) ≤ (d : ℝ)^2-d) hn]

/-- In [dimension d](hyp:d), the [finite set of real Fourier modes](goal)
contains exactly the modes whose signed integer frequencies have Euclidean
length at most [the integer radius n](hyp:n), retaining sine and cosine
multiplicities. -/
def modes (d n : ℕ) : Finset (PeriodicRealBasis.Index d) :=
  (ball d n).map (PeriodicFourierPairing.frequencyEquiv d).symm.toEmbedding

/-- [The number of real Fourier modes with signed frequency length at most
n equals the number of integer vectors in the lattice ball of radius n](goal). -/
lemma card_modes (d n : ℕ) : (modes d n).card = (ball d n).card :=
  Finset.card_map _

/-- [A real Fourier mode belongs to the finite set at radius n if and only
if its signed frequency has squared Euclidean length at most n²](goal). -/
lemma mem_modes {d n : ℕ} {i : PeriodicRealBasis.Index d} :
    i ∈ modes d n ↔ energy (PeriodicFourierPairing.signedFrequency i) ≤ (n : ℝ)^2 := by
  simp only [modes, Finset.mem_map_equiv, mem_ball]
  rfl

/-- [The signed frequency of a real Fourier mode and its frequency used in
the kernel weight have the same squared Euclidean length](goal). -/
lemma signed_energy {d : ℕ} (i : PeriodicRealBasis.Index d) :
    energy (PeriodicFourierPairing.signedFrequency i) =
      energy (PeriodicKernelIntegrals.frequency i) := by
  cases i with
  | none => rfl
  | some p =>
    rcases p with ⟨k,b⟩
    cases b <;> simp [energy, PeriodicFourierPairing.signedFrequency,
      PeriodicKernelIntegrals.frequency]

/-- If [n is at most m](hyp:hnm), then [every integer vector in the lattice
ball of radius n also belongs to the lattice ball of radius m](goal). -/
lemma ball_mono {d n m : ℕ} (hnm : n ≤ m) : ball d n ⊆ ball d m := by
  intro k hk
  apply mem_ball.mpr
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  exact (mem_ball.mp hk).trans (by nlinarith [show (0 : ℝ) ≤ n by positivity])

/-- If [the dimension d is at least one](hyp:hd), then [the lattice ball of
radius n contains at least (2⌊n/d⌋ + 1)ᵈ integer vectors](goal). -/
lemma card_ball_lower (d n : ℕ) (hd : 1 ≤ d) :
    (2*(n/d)+1)^d ≤ (ball d n).card :=
  (card_ball_lower_scaled d (n/d) hd).trans
    (Finset.card_le_card (ball_mono (Nat.mul_div_le n d)))

/-- If [the dimension d is at least one](hyp:hd) and [the integer radius n
is at least one](hyp:hn), then [the number of integer vectors in the lattice
ball of radius n lies between (n/d)ᵈ and 3ᵈnᵈ, inclusive](goal). -/
lemma polynomial_count (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    ((n : ℝ)/(d : ℝ))^d ≤ ((ball d n).card : ℝ) ∧
      ((ball d n).card : ℝ) ≤ (3 : ℝ)^d*(n : ℝ)^d := by
  have hdpos : 0 < d := lt_of_lt_of_le Nat.zero_lt_one hd
  have hdreal : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdiv : (n : ℝ)/(d : ℝ) ≤ (2*(n/d)+1 : ℕ) := by
    apply (div_le_iff₀ hdreal).mpr
    have hlt : (n : ℝ) < (d : ℝ)*((n/d : ℕ)+1) := by
      exact_mod_cast (Nat.lt_mul_div_succ n hdpos)
    push_cast
    nlinarith [show (0 : ℝ) ≤ (n/d : ℕ) by positivity]
  constructor
  · exact (pow_le_pow_left₀ (by positivity) hdiv d).trans
      (by exact_mod_cast (card_ball_lower d n hd))
  · calc
      ((ball d n).card : ℝ) ≤ ((2*n+1 : ℕ) : ℝ)^d := by
        exact_mod_cast (card_ball_upper d n)
      _ ≤ (3*(n : ℝ))^d := by
        apply pow_le_pow_left₀ (by positivity)
        push_cast
        linarith
      _ = _ := mul_pow _ _ _

/-- [The periodic kernel eigenvalue of a real Fourier mode is
(1 + 4π² times the squared Euclidean length of its signed frequency)
raised to the power −s](goal). -/
lemma eigenvalue_eq {d : ℕ} (s : ℝ) (i : PeriodicRealBasis.Index d) :
    PeriodicKernelIntegrals.eigenvalue d s i =
      (1+4*Real.pi^2*energy (PeriodicFourierPairing.signedFrequency i))^(-s) := by
  rw [signed_energy]
  rfl

/-- If [the smoothness s is positive](hyp:hs), then [a real Fourier mode
belongs to the finite set at radius n if and only if its kernel eigenvalue
is at least (1 + 4π²n²) raised to the power −s](goal), including equality
at the threshold. -/
lemma mem_modes_iff_eigenvalue {d n : ℕ} (s : ℝ) (hs : 0 < s)
    (i : PeriodicRealBasis.Index d) :
    i ∈ modes d n ↔ (1+4*Real.pi^2*(n : ℝ)^2)^(-s) ≤
      PeriodicKernelIntegrals.eigenvalue d s i := by
  rw [mem_modes, eigenvalue_eq]
  have he := energy_nonneg (PeriodicFourierPairing.signedFrequency i)
  rw [Real.rpow_le_rpow_iff_of_neg (by positivity) (by positivity) (by linarith)]
  have hpi : 0 < 4*Real.pi^2 := by positivity
  constructor <;> intro h <;> nlinarith

/-- If [the dimension d is at least one](hyp:hd) and [the integer radius n
is at least one](hyp:hn), then [the number of real Fourier modes with signed
frequency length at most n lies between (n/d)ᵈ and 3ᵈnᵈ, inclusive](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma spectral_count (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    ((n : ℝ)/(d : ℝ))^d ≤ ((modes d n).card : ℝ) ∧
      ((modes d n).card : ℝ) ≤ (3 : ℝ)^d*(n : ℝ)^d := by
  rw [card_modes]
  exact polynomial_count d n hd hn

end Papers.CateLrNov22.Prior.PeriodicLatticeCounting
