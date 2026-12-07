module
public import Papers.CateLrNov22.Prior.Helpers.GaussianFlatGrid

/-! Uniform pointwise envelopes for the actual separated Gaussian packets.
The nearest center is bounded by one and all other centers use the proved
inverse-fourth-power lattice sum. -/

public section

namespace Papers.CateLrNov22.Prior.GaussianFlatScalar
open MeasureTheory LocalizedPolynomialNorms GaussianFlatAngles GaussianFlatGram
open scoped BigOperators
noncomputable section

/-- If [the cutoff is at least two](hyp:hm), [the spacing parameter is
positive](hyp:hA), [the grid size times that parameter does not exceed the
cutoff](hyp:hJA), and [the evaluation angle lies in $[0,\pi]$](hyp:ht), then
[the sum of the translated angular packets over the grid is at most
$1+(4/A)^4\sum_{n\in\mathbb Z}1/n^4$](goal), with the zero-index summand
taken to be zero. -/
lemma anglePacket_grid_sum_bound (m J : ℕ) (hm : 2 ≤ m) (A : ℝ)
    (hA : 0 < A) (hJA : (J : ℝ) * A ≤ m) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) Real.pi) :
    (∑ k : Fin J, anglePacket m (t-gridCenter J k)) ≤
      1 + (4/A)^4 * (∑' n : ℤ, 1/(n : ℝ)^4) := by
  classical
  by_cases hJ : J = 0
  · subst J
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    positivity
  have hJpos : 0 < J := Nat.pos_of_ne_zero hJ
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin J))
    (fun k => |t-gridCenter J k|) ⟨⟨0, hJpos⟩, Finset.mem_univ _⟩
  have htail (l : Fin J) (hl : l ∈ Finset.univ.erase k) :
      anglePacket m (t-gridCenter J l) ≤
        (4/A)^4 * (1/((k : ℝ)-(l : ℝ))^4) := by
    have hkl : k ≠ l := (Finset.mem_erase.mp hl).1.symm
    have hd : 0 < |gridCenter J k-gridCenter J l| :=
      abs_pos.mpr (sub_ne_zero.mpr (fun h => hkl (gridCenter_injective J h)))
    have hdist : |gridCenter J k-gridCenter J l|/2 ≤ |t-gridCenter J l| := by
      have htri : |gridCenter J k-gridCenter J l| ≤
          |t-gridCenter J k| + |t-gridCenter J l| := by
        calc
          _ = |(t-gridCenter J l)-(t-gridCenter J k)| := by congr 1; ring
          _ ≤ _ := (abs_sub _ _).trans_eq (add_comm _ _)
      linarith [hk l (Finset.mem_univ l)]
    have hcenter := gridCenter_interior J l
    have hpi : |t-gridCenter J l| ≤ Real.pi :=
      abs_le.mpr ⟨by linarith [ht.1, hcenter.2, Real.pi_pos],
        by linarith [ht.2, hcenter.1, Real.pi_pos]⟩
    have h := anglePacket_tail_of_distance m hm _ _ (by positivity) hdist hpi
    have he : Real.pi/((m : ℝ)*(|gridCenter J k-gridCenter J l|/2)) =
        2*Real.pi/((m : ℝ)*|gridCenter J k-gridCenter J l|) := by ring
    rw [he] at h
    exact h.trans (grid_overlap_decay m J A hA hJA k l hkl)
  calc
    _ = anglePacket m (t-gridCenter J k) +
        ∑ l ∈ Finset.univ.erase k, anglePacket m (t-gridCenter J l) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
      exact add_comm _ _
    _ ≤ 1 + ∑ l ∈ Finset.univ.erase k,
        (4/A)^4 * (1/((k : ℝ)-(l : ℝ))^4) :=
      add_le_add (anglePacket_le_one m hm _) (Finset.sum_le_sum htail)
    _ = 1 + (4/A)^4 *
        (∑ l ∈ Finset.univ.erase k, 1/((k : ℝ)-(l : ℝ))^4) := by rw [Finset.mul_sum]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (grid_inverse_fourth_sum_bound J k) (by positivity : 0 ≤ (4/A)^4))

/-- If [the cutoff is at least two](hyp:hm), [the spacing parameter is
positive](hyp:hA), [the grid size times that parameter does not exceed the
cutoff](hyp:hJA), and [the grid size does not exceed the cutoff](hyp:hJm), then
[the sum of the scalar packets over the grid at any point of the unit interval
is at most $\sqrt m(257+(4/A)^4\sum_{n\in\mathbb Z}1/n^4)$](goal), with the
zero-index summand taken to be zero. -/
lemma scalarPacket_grid_sum_bound (m J : ℕ) (hm : 2 ≤ m) (sigma A : ℝ)
    (hA : 0 < A) (hJA : (J : ℝ) * A ≤ m) (hJm : J ≤ m) (x : unitInterval) :
    (∑ k : Fin J, scalarPacket m sigma (gridCenter J k) x) ≤
      Real.sqrt m * (257 + (4/A)^4 * (∑' n : ℤ, 1/(n : ℝ)^4)) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  let t := Real.arccos (2*(x : ℝ)-1)
  have ht : t ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hg : Real.exp (-(x : ℝ)^2/(2*sigma^2)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hpoint (k : Fin J) : scalarPacket m sigma (gridCenter J k) x ≤
      Real.sqrt m * reflectedPacket m (gridCenter J k) t := by
    change Real.sqrt m * Real.exp _ * _ ≤ _
    simpa only [one_mul, mul_assoc] using mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hg (reflectedPacket_nonneg m (gridCenter J k) t))
      (Real.sqrt_nonneg (m : ℝ))
  have hreflect : (∑ k : Fin J, anglePacket m (t+gridCenter J k)) ≤
      (J : ℝ)*(4/(m : ℝ))^4 := by
    calc
      _ ≤ ∑ _k : Fin J, (4/(m : ℝ))^4 := Finset.sum_le_sum fun k _ =>
        anglePacket_reflected_tail m hm t _ ht (gridCenter_interior J k)
      _ = _ := by simp
  have htail : (J : ℝ)*(4/(m : ℝ))^4 ≤ 256 := by
    calc
      _ ≤ (m : ℝ)*(4/(m : ℝ))^4 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hJm) (by positivity)
      _ = 256/(m : ℝ)^3 := by field_simp; ring
      _ ≤ 256/1 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (one_le_pow₀ hm1)
      _ = 256 := by norm_num
  calc
    _ ≤ ∑ k : Fin J, Real.sqrt m * reflectedPacket m (gridCenter J k) t :=
      Finset.sum_le_sum fun k _ => hpoint k
    _ = Real.sqrt m * ((∑ k : Fin J, anglePacket m (t-gridCenter J k)) +
        ∑ k : Fin J, anglePacket m (t+gridCenter J k)) := by
      simp only [← Finset.mul_sum, reflectedPacket, Finset.sum_add_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      have h := anglePacket_grid_sum_bound m J hm A hA hJA t ht
      linarith [hreflect.trans htail]) (Real.sqrt_nonneg _)

/-- Suppose [the cutoff is at least two](hyp:hm), [the spacing parameter is
positive](hyp:hA), [the grid size times that parameter is at most the
cutoff](hyp:hJA), [the grid size is at most the cutoff](hyp:hJm),
[the grid size is at least the cutoff divided by twice the spacing
parameter](hyp:hcount), and [all coefficients have absolute value at most
one](hyp:homega). Then [at every point of the unit cube, the absolute sum of
the scalar-packet tensor products with these coefficients is at most
$((257+(4/A)^4\sum_{n\in\mathbb Z}1/n^4)\sqrt{2A})^d\sqrt{J^d}$](goal),
with the zero-index summand taken to be zero. -/
lemma scalarPacket_tensor_signed_bound (m J : ℕ) (hm : 2 ≤ m) (sigma A : ℝ)
    (hA : 0 < A) (hJA : (J : ℝ) * A ≤ m) (hJm : J ≤ m)
    (hcount : (m : ℝ) / (2 * A) ≤ J) (d : ℕ)
    (omega : (Fin d → Fin J) → ℝ) (homega : ∀ k, |omega k| ≤ 1)
    (x : Cube d) :
    |∑ k, omega k * tensorFunction
      (fun j : Fin J => scalarPacket m sigma (gridCenter J j)) d k x| ≤
      ((257 + (4/A)^4 * (∑' n : ℤ, 1/(n : ℝ)^4)) * Real.sqrt (2*A))^d *
        Real.sqrt (J^d : ℕ) := by
  let B := 257 + (4/A)^4 * (∑' n : ℤ, 1/(n : ℝ)^4)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hsize : (m : ℝ) ≤ (2*A)*(J : ℝ) := by
    simpa only [mul_comm] using
      (div_le_iff₀ (by positivity : 0 < 2*A)).mp hcount
  have hsqrt : Real.sqrt (m : ℝ) ≤ Real.sqrt (2*A) * Real.sqrt (J : ℝ) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2*A)]
    exact Real.sqrt_le_sqrt hsize
  have hsqrtpow : Real.sqrt ((J : ℝ)^d) = (Real.sqrt (J : ℝ))^d := by
    suffices h : ∀ n : ℕ, Real.sqrt ((J : ℝ)^n) = (Real.sqrt (J : ℝ))^n from h d
    intro n
    induction n with
    | zero => simp
    | succ d ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  calc
    _ ≤ (Real.sqrt (m : ℝ)*B)^d := tensorFunction_signed_sum_bound _ _
      (fun j t => scalarPacket_nonneg m sigma _ t)
      (fun t => scalarPacket_grid_sum_bound m J hm sigma A hA hJA hJm t) d omega homega x
    _ ≤ ((Real.sqrt (2*A)*Real.sqrt (J : ℝ))*B)^d :=
      pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hB)
        (mul_le_mul_of_nonneg_right hsqrt hB) d
    _ = (B*Real.sqrt (2*A))^d * Real.sqrt (J^d : ℕ) := by
      rw [Nat.cast_pow, hsqrtpow, ← mul_pow]
      congr 1
      ring

/-- For any Gaussian scale and dimension, [there exist a spacing parameter
$A\geq2$, a cutoff threshold at least $\max(7,2A)$, and positive constants
$c_R,C_R,\Gamma$ such that, for every cutoff $m$ above the threshold, the grid
size $J=\lfloor m/A\rfloor$ satisfies $J^d\geq(m/(2A))^d$; every linear
combination of the scalar-packet tensor products has squared integral under
the uniform cube law between $c_R$ and $C_R$ times the sum of squared
coefficients; and every combination with coefficients of absolute value at
most one is bounded in absolute value by $\Gamma\sqrt{J^d}$ throughout the
cube](goal). -/
lemma scalarPacket_uniform_tensor_physical_bounds (sigma : ℝ) (d : ℕ) :
    ∃ A : ℝ, 2 ≤ A ∧ ∃ m0 : ℕ, max 7 (2*A) ≤ m0 ∧
      ∃ cR CR Gamma : ℝ, 0 < cR ∧ 0 < CR ∧ 0 < Gamma ∧
        ∀ m : ℕ, m0 ≤ m → let J := ⌊(m : ℝ)/A⌋₊;
          ((m : ℝ)/(2*A))^d ≤ (J^d : ℕ) ∧
          (∀ b : (Fin d → Fin J) → ℝ,
            cR * (∑ k, b k^2) ≤
              (∫ x, (∑ k, b k * tensorFunction
                (fun j : Fin J => scalarPacket m sigma (gridCenter J j)) d k x)^2
                ∂cubeMeasure d) ∧
            (∫ x, (∑ k, b k * tensorFunction
              (fun j : Fin J => scalarPacket m sigma (gridCenter J j)) d k x)^2
              ∂cubeMeasure d) ≤ CR * (∑ k, b k^2)) ∧
          (∀ omega : (Fin d → Fin J) → ℝ, (∀ k, |omega k| ≤ 1) →
            ∀ x : Cube d, |∑ k, omega k * tensorFunction
              (fun j : Fin J => scalarPacket m sigma (gridCenter J j)) d k x| ≤
                Gamma * Real.sqrt (J^d : ℕ)) := by
  obtain ⟨A, hA, m0, hm0, hgram⟩ := scalarPacket_uniform_gram_bounds sigma
  have hApos : 0 < A := lt_of_lt_of_le (by norm_num) hA
  let B := 257 + (4/A)^4 * (∑' n : ℤ, 1/(n : ℝ)^4)
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨A, hA, m0, hm0, (diagonalLower sigma/2)^d,
    (4*Real.pi+diagonalLower sigma/2)^d, (B*Real.sqrt (2*A))^d,
    pow_pos (by have h := diagonalLower_pos sigma; positivity) d,
    pow_pos (by have h := diagonalLower_pos sigma; positivity) d,
    pow_pos (mul_pos hB (Real.sqrt_pos.mpr (by positivity))) d, ?_⟩
  intro m hm
  dsimp only
  let J := ⌊(m : ℝ)/A⌋₊
  obtain ⟨hcount, hlo, hup, hrow⟩ := hgram m hm
  have hmmR : (m0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm7 : 7 ≤ m := by
    have h := (le_max_left (7 : ℝ) (2*A)).trans (hm0.trans hmmR)
    exact_mod_cast h
  have hJA : (J : ℝ)*A ≤ m :=
    (le_div_iff₀ hApos).mp (Nat.floor_le (by positivity : 0 ≤ (m : ℝ)/A))
  have hJm : J ≤ m := by
    have h : (J : ℝ) ≤ (J : ℝ)*A :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
    exact_mod_cast h.trans hJA
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Nat.cast_pow] using pow_le_pow_left₀
      (by positivity : 0 ≤ (m : ℝ)/(2*A)) hcount d
  · intro b
    have h := tensorFunction_riesz_of_row_bounds
      (fun j : Fin J => scalarPacket m sigma (gridCenter J j))
      (diagonalLower sigma) (4*Real.pi) (diagonalLower sigma/2)
      (by have h := diagonalLower_pos sigma; linarith)
      (by have h := diagonalLower_pos sigma; positivity)
      (fun k => ⟨hlo k, hup k⟩) hrow d b
    have he : diagonalLower sigma-diagonalLower sigma/2 = diagonalLower sigma/2 := by ring
    simpa only [he] using h
  · intro omega homega x
    exact scalarPacket_tensor_signed_bound m J (by omega) sigma A hApos hJA hJm
      hcount d omega homega x

end
end Papers.CateLrNov22.Prior.GaussianFlatScalar
