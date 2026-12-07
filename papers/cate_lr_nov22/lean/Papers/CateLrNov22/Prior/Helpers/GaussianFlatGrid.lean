module
public import Papers.CateLrNov22.Prior.Helpers.GaussianFlatScalar
public import Papers.CateLrNov22.Prior.Helpers.GaussianFlatTensor
public import Mathlib.Analysis.PSeries

/-! Separated interior centers and the actual scalar Gram row estimates for the
Gaussian flat family. Integer differences retain all grid multiplicities. -/

@[expose] public section

set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22.Prior.GaussianFlatScalar
open MeasureTheory LocalizedPolynomialNorms GaussianFlatAngles GaussianFlatGram
open scoped BigOperators
noncomputable section

/-- For [a grid of J points](hyp:J) and [an index k among those points](hyp:k),
[the angular grid center](goal) is π/4 plus k+1/2 times the spacing π/(2J). -/
def gridCenter (J : ℕ) (k : Fin J) : ℝ :=
  Real.pi/4 + ((k : ℝ)+1/2)*Real.pi/(2*(J : ℝ))

/-- [Every angular grid center lies between π/4 and 3π/4](goal). -/
lemma gridCenter_interior (J : ℕ) (k : Fin J) :
    gridCenter J k ∈ Set.Icc (Real.pi/4) (3*Real.pi/4) := by
  have hJ : (0 : ℝ) < J := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt)
  have hk : (k : ℝ) < J := by exact_mod_cast k.isLt
  have hk1 : (k : ℝ)+1 ≤ J := by exact_mod_cast (Nat.succ_le_of_lt k.isLt)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  dsimp only [gridCenter]
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · have hratio : ((k : ℝ)+1/2)*Real.pi/(2*(J : ℝ)) ≤ Real.pi/2 := by
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2*J)).mpr
      nlinarith [Real.pi_pos]
    linarith

/-- [The distance between two angular grid centers equals π/(2J) times the
absolute difference of their indices](goal). -/
lemma gridCenter_distance (J : ℕ) (k l : Fin J) :
    |gridCenter J k-gridCenter J l| = Real.pi/(2*(J : ℝ))*|(k : ℝ)-(l : ℝ)| := by
  have he : gridCenter J k-gridCenter J l = Real.pi/(2*(J : ℝ))*((k : ℝ)-(l : ℝ)) := by
    dsimp only [gridCenter]
    ring
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi/(2*(J : ℝ)))]

/-- [Distinct indices in an angular grid have distinct centers](goal). -/
lemma gridCenter_injective (J : ℕ) : Function.Injective (gridCenter J) := by
  intro k l h
  have hJ : (0 : ℝ) < J := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt)
  have hzero : |gridCenter J k-gridCenter J l| = 0 := by rw [h, sub_self, abs_zero]
  rw [gridCenter_distance] at hzero
  have hdiff : (k : ℝ) = (l : ℝ) := sub_eq_zero.mp
    (abs_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (by positivity)))
  exact Fin.ext (Nat.cast_injective hdiff)

/-- [For any grid index, the sum over the other indices of inverse fourth
powers of index differences is at most the sum of inverse fourth powers
over all integers, with the zero term taken to be zero](goal). -/
lemma grid_inverse_fourth_sum_bound (J : ℕ) (k : Fin J) :
    (∑ l ∈ Finset.univ.erase k, 1/((k : ℝ)-(l : ℝ))^4) ≤
      ∑' n : ℤ, 1/(n : ℝ)^4 := by
  let e : Fin J ↪ ℤ := ⟨fun l => (k : ℤ)-(l : ℤ), by
    intro i j hij
    exact Fin.ext (Int.ofNat_inj.mp (sub_right_injective hij))⟩
  have hsum := Real.summable_one_div_int_pow.mpr (show 1 < 4 by norm_num)
  have h := hsum.sum_le_tsum (Finset.univ.map e) (fun n _ => by positivity)
  rw [Finset.sum_map] at h
  have he : (∑ l : Fin J, 1/((k : ℝ)-(l : ℝ))^4) =
      ∑ l ∈ Finset.univ.erase k, 1/((k : ℝ)-(l : ℝ))^4 := by
    rw [← Finset.sum_erase_add (s := Finset.univ) (f := fun l : Fin J => 1/((k : ℝ)-(l : ℝ))^4)
      (Finset.mem_univ k)]
    simp
  change (∑ l : Fin J, 1/(((k : ℤ)-(l : ℤ) : ℤ) : ℝ)^4) ≤ _ at h
  simpa only [Int.cast_sub, Int.cast_natCast, he] using h

/-- If [A is positive](hyp:hA), [J times A is at most m](hyp:hJA), and
[k and l are distinct grid indices](hyp:hkl), then [the fourth power of
2π divided by the product of m and the distance between their centers is at
most (4/A) to the fourth power divided by the fourth power of their index
difference](goal). -/
lemma grid_overlap_decay (m J : ℕ) (A : ℝ) (hA : 0 < A)
    (hJA : (J : ℝ)*A ≤ m) (k l : Fin J) (hkl : k ≠ l) :
    (2*Real.pi/((m : ℝ)*|gridCenter J k-gridCenter J l|))^4 ≤
      (4/A)^4 * (1/((k : ℝ)-(l : ℝ))^4) := by
  have hJ : (0 : ℝ) < J := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt)
  have hm : (0 : ℝ) < m := (mul_pos hJ hA).trans_le hJA
  have hne : (k : ℝ) ≠ (l : ℝ) := fun h => hkl (Fin.ext (Nat.cast_injective h))
  have hd : 0 < |(k : ℝ)-(l : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hratio : 2*Real.pi/((m : ℝ)*|gridCenter J k-gridCenter J l|) ≤
      4/(A*|(k : ℝ)-(l : ℝ)|) := by
    rw [gridCenter_distance]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hmul := mul_le_mul_of_nonneg_right hJA
      (show 0 ≤ (2*Real.pi)*|(k : ℝ)-(l : ℝ)|/(J : ℝ) by positivity)
    field_simp at hmul ⊢
    nlinarith
  calc
    _ ≤ (4/(A*|(k : ℝ)-(l : ℝ)|))^4 := pow_le_pow_left₀ (by positivity) hratio _
    _ = _ := by
      simp only [div_pow, mul_pow, Even.pow_abs (by decide : Even (4 : ℕ))]
      field_simp

/-- If [m is at least seven](hyp:hm), [A is positive](hyp:hA),
[J times A is at most m](hyp:hJA), and [J is at most m](hyp:hJm), then
[the sum of absolute off-diagonal population inner products in row k of the
scalar packet Gram matrix is at most 2π times (4/A) to the fourth power times
the integer inverse-fourth-power sum, plus m times the sum of
2π times (4/m) to the fourth power and πm/2 times (4/m) to the eighth power](goal). -/
lemma scalarPacket_grid_row_bound (m J : ℕ) (hm : 7 ≤ m) (sigma A : ℝ)
    (hA : 0 < A) (hJA : (J : ℝ)*A ≤ m) (hJm : J ≤ m) (k : Fin J) :
    (∑ l ∈ Finset.univ.erase k,
      |∫ x : unitInterval, scalarPacket m sigma (gridCenter J k) x *
        scalarPacket m sigma (gridCenter J l) x|) ≤
      2*Real.pi*(4/A)^4*(∑' n : ℤ, 1/(n : ℝ)^4) +
        (m : ℝ)*(2*Real.pi*(4/(m : ℝ))^4 + Real.pi*(m : ℝ)/2*(4/(m : ℝ))^8) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let D := 2*Real.pi*(4/(m : ℝ))^4 + Real.pi*(m : ℝ)/2*(4/(m : ℝ))^8
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hpoint (l : Fin J) (hl : l ∈ Finset.univ.erase k) :
      |∫ x : unitInterval, scalarPacket m sigma (gridCenter J k) x *
        scalarPacket m sigma (gridCenter J l) x| ≤
      (2*Real.pi*(4/A)^4)*(1/((k : ℝ)-(l : ℝ))^4) + D := by
    have hne : k ≠ l := (Finset.mem_erase.mp hl).1.symm
    have hov := scalarPacket_gram_off_diagonal m (by omega) sigma
      (gridCenter J k) (gridCenter J l) (gridCenter_interior J k) (gridCenter_interior J l)
      (fun h => hne (gridCenter_injective J h))
    have hdec := grid_overlap_decay m J A hA hJA k l hne
    have hdec' := mul_le_mul_of_nonneg_left hdec (show 0 ≤ 2*Real.pi by positivity)
    have he : (m : ℝ)/2 * ((4*Real.pi/(m : ℝ))*
        (2*Real.pi/((m : ℝ)*|gridCenter J k-gridCenter J l|))^4 +
        (4/(m : ℝ))^4 * (4*Real.pi/(m : ℝ)) + Real.pi*(4/(m : ℝ))^8) =
        2*Real.pi*(2*Real.pi/((m : ℝ)*|gridCenter J k-gridCenter J l|))^4 + D := by
      dsimp only [D]
      field_simp
      <;> ring
    rw [he] at hov
    exact hov.trans (by nlinarith only [hdec'])
  calc
    _ ≤ ∑ l ∈ Finset.univ.erase k,
        ((2*Real.pi*(4/A)^4)*(1/((k : ℝ)-(l : ℝ))^4) + D) := Finset.sum_le_sum hpoint
    _ = (2*Real.pi*(4/A)^4)*(∑ l ∈ Finset.univ.erase k, 1/((k : ℝ)-(l : ℝ))^4) +
        ((Finset.univ.erase k).card : ℝ)*D := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    _ ≤ (2*Real.pi*(4/A)^4)*(∑' n : ℤ, 1/(n : ℝ)^4) + (m : ℝ)*D := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (grid_inverse_fourth_sum_bound J k) (by positivity)
      · apply mul_le_mul_of_nonneg_right _ hD
        exact_mod_cast ((Finset.card_erase_le (s := Finset.univ) (a := k)).trans (by simpa using hJm))
    _ = _ := by rfl

/-- [There exist a separation A of at least two and a cutoff threshold at
least both seven and 2A such that, for every later cutoff m, the grid of
floor(m/A) centers has at least m/(2A) points, every scalar packet's squared
population L2 norm lies between the bandwidth-dependent diagonal lower bound
and 4π, and every row's sum of absolute off-diagonal Gram entries is at most
half that lower bound](goal). -/
lemma scalarPacket_uniform_gram_bounds (sigma : ℝ) :
    ∃ A : ℝ, 2 ≤ A ∧ ∃ m0 : ℕ, max 7 (2*A) ≤ m0 ∧
      ∀ m : ℕ, m0 ≤ m → let J := ⌊(m : ℝ)/A⌋₊;
        (m : ℝ)/(2*A) ≤ J ∧
        (∀ k : Fin J, diagonalLower sigma ≤
          ∫ x : unitInterval, (scalarPacket m sigma (gridCenter J k) x)^2) ∧
        (∀ k : Fin J, (∫ x : unitInterval, (scalarPacket m sigma (gridCenter J k) x)^2) ≤ 4*Real.pi) ∧
        (∀ k : Fin J, (∑ l ∈ Finset.univ.erase k,
          |∫ x : unitInterval, scalarPacket m sigma (gridCenter J k) x *
            scalarPacket m sigma (gridCenter J l) x|) ≤ diagonalLower sigma/2) := by
  let c := diagonalLower sigma
  have hc : 0 < c := diagonalLower_pos sigma
  let Z : ℝ := ∑' n : ℤ, 1/(n : ℝ)^4
  have hZ : 0 ≤ Z := tsum_nonneg fun _ => by positivity
  let A := max 2 (8*Real.pi*4^4*Z/c+1)
  have hA2 : 2 ≤ A := le_max_left _ _
  have hA : 0 < A := lt_of_lt_of_le (by norm_num) hA2
  have hA1 : 1 ≤ A := by linarith
  have hApow : A ≤ A^4 := le_self_pow₀ hA1 (by norm_num)
  have hAsize : 8*Real.pi*4^4*Z ≤ c*A := by
    have h' : 8*Real.pi*4^4*Z/c ≤ A := by
      have h := le_max_right (2 : ℝ) (8*Real.pi*4^4*Z/c+1)
      dsimp only [A]
      linarith
    have h'' := (div_le_iff₀ hc).mp h'
    nlinarith only [h'']
  have hAsmall : 2*Real.pi*(4/A)^4*Z ≤ c/4 := by
    calc
      _ = (2*Real.pi*4^4*Z)/A^4 := by ring
      _ ≤ (2*Real.pi*4^4*Z)/A :=
        div_le_div_of_nonneg_left (by positivity) hA hApow
      _ ≤ c/4 := (div_le_iff₀ hA).mpr (by nlinarith only [hAsize])
  let K : ℝ := 2*Real.pi*4^4 + Real.pi*4^8/2
  obtain ⟨m0, hm0⟩ := exists_nat_gt (max (max (7 : ℝ) (2*A)) (4*K/c))
  have hm07 : (7 : ℝ) < m0 := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hm0)
  have hm0A : 2*A < m0 := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hm0)
  have hm0K : 4*K/c < m0 := (le_max_right _ _).trans_lt hm0
  refine ⟨A, hA2, m0, max_le hm07.le hm0A.le, ?_⟩
  intro m hmm
  dsimp only
  let J := ⌊(m : ℝ)/A⌋₊
  have hmmR : (m0 : ℝ) ≤ m := by exact_mod_cast hmm
  have hmR : (7 : ℝ) ≤ m := hm07.le.trans hmmR
  have hm : 7 ≤ m := by exact_mod_cast hmR
  have hmpos : (0 : ℝ) < m := by linarith
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hmA : 2*A ≤ m := hm0A.le.trans hmmR
  have hmK : 4*K/c ≤ m := hm0K.le.trans hmmR
  have hJA : (J : ℝ)*A ≤ m :=
    (le_div_iff₀ hA).mp (Nat.floor_le (by positivity : 0 ≤ (m : ℝ)/A))
  have hJmR : (J : ℝ) ≤ m := by
    have h : (J : ℝ) ≤ (J : ℝ)*A := le_mul_of_one_le_right (Nat.cast_nonneg _) hA1
    exact h.trans hJA
  have hJm : J ≤ m := by exact_mod_cast hJmR
  have hJlo : (m : ℝ)/(2*A) ≤ J := by
    have hfloor := Nat.lt_floor_add_one ((m : ℝ)/A)
    have hquot : 2 ≤ (m : ℝ)/A := (le_div_iff₀ hA).mpr hmA
    have hf1 : (1 : ℝ) ≤ J := by linarith
    have hhalf : (m : ℝ)/A/2 ≤ J := by linarith
    convert hhalf using 1 <;> ring
  have htail : (m : ℝ)*(2*Real.pi*(4/(m : ℝ))^4 +
      Real.pi*(m : ℝ)/2*(4/(m : ℝ))^8) ≤ c/4 := by
    calc
      _ = (2*Real.pi*4^4)/(m : ℝ)^3 + (Real.pi*4^8/2)/(m : ℝ)^6 := by field_simp <;> ring
      _ ≤ (2*Real.pi*4^4)/(m : ℝ) + (Real.pi*4^8/2)/(m : ℝ) := by
        apply add_le_add
        · exact div_le_div_of_nonneg_left (by positivity) hmpos (le_self_pow₀ hm1 (by norm_num))
        · exact div_le_div_of_nonneg_left (by positivity) hmpos (le_self_pow₀ hm1 (by norm_num))
      _ = K/(m : ℝ) := by dsimp only [K]; ring
      _ ≤ c/4 := (div_le_iff₀ hmpos).mpr (by
        have h := (div_le_iff₀ hc).mp hmK
        nlinarith only [h])
  refine ⟨hJlo, ?_, ?_, ?_⟩
  · intro k
    exact scalarPacket_gram_diagonal_lower m hm sigma _ (gridCenter_interior J k)
  · intro k
    exact scalarPacket_gram_diagonal_upper m (by omega) sigma _
  · intro k
    exact (scalarPacket_grid_row_bound m J hm sigma A hA hJA hJm k).trans
      (by change 2*Real.pi*(4/A)^4*Z + _ ≤ c/2; linarith only [hAsmall, htail])

/-- [There exist a separation A of at least two and a cutoff threshold at
least both seven and 2A such that, for every later cutoff m, the d-dimensional
tensor grid has floor(m/A) to the power d points, at least (m/(2A)) to the
power d, and every linear combination of its tensor packets has squared
population L2 norm between the d-th powers of half the scalar diagonal lower
bound and of 4π plus half that bound, each multiplied by the sum of squared
coefficients](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma scalarPacket_uniform_tensor_riesz (sigma : ℝ) (d : ℕ) :
    ∃ A : ℝ, 2 ≤ A ∧ ∃ m0 : ℕ, max 7 (2*A) ≤ m0 ∧
      ∀ m : ℕ, m0 ≤ m → let J := ⌊(m : ℝ)/A⌋₊;
        ((m : ℝ)/(2*A))^d ≤ (J^d : ℕ) ∧
        ∀ b : (Fin d → Fin J) → ℝ,
          (diagonalLower sigma/2)^d * (∑ k, b k^2) ≤
            (∫ x, (∑ k, b k * tensorFunction
              (fun j : Fin J => scalarPacket m sigma (gridCenter J j)) d k x)^2 ∂cubeMeasure d) ∧
          (∫ x, (∑ k, b k * tensorFunction
            (fun j : Fin J => scalarPacket m sigma (gridCenter J j)) d k x)^2 ∂cubeMeasure d) ≤
            (4*Real.pi+diagonalLower sigma/2)^d * (∑ k, b k^2) := by
  obtain ⟨A, hA, m0, hm0, hgram⟩ := scalarPacket_uniform_gram_bounds sigma
  refine ⟨A, hA, m0, hm0, ?_⟩
  intro m hm
  dsimp only
  obtain ⟨hcount, hlo, hup, hrow⟩ := hgram m hm
  constructor
  · simpa only [Nat.cast_pow] using pow_le_pow_left₀
      (by positivity : 0 ≤ (m : ℝ)/(2*A)) hcount d
  · intro b
    have hc := (diagonalLower_pos sigma).le
    have h := tensorFunction_riesz_of_row_bounds
      (fun j : Fin ⌊(m : ℝ)/A⌋₊ => scalarPacket m sigma (gridCenter _ j))
      (diagonalLower sigma) (4*Real.pi) (diagonalLower sigma/2)
      (by linarith) (by positivity) (fun i => ⟨hlo i, hup i⟩) hrow d b
    have he : diagonalLower sigma-diagonalLower sigma/2 = diagonalLower sigma/2 := by ring
    simpa only [he] using h

end
end Papers.CateLrNov22.Prior.GaussianFlatScalar
