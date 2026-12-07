module
public import Papers.CateLrNov22.Prior.Helpers.MercerInterpolation
public import Papers.CateLrNov22.Prior.Helpers.TestingDefinitions

/-! Finite initial Mercer families, with exact population and Hilbert energies. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]

/-- If [every RKHS function has the supplied Mercer expansion under the population
measure](hyp:hexpand), then [the map taking RKHS functions to their population L2
representatives is real-linear](goal). -/
lemma mercer_sampling_linear (PX : Measure X) (data : (ℕ → ℝ) × (ℕ → H))
    (hexpand : assumption_pin_20 PX data) : IsLinearMap ℝ (kernelL2 (H := H) PX) := by
  have hm := orderedMercer_memLp PX data hexpand
  constructor
  · intro f g
    simp only [kernelL2, dif_pos (hm (f+g)), dif_pos (hm f), dif_pos (hm g)]
    simpa only [RKHS.coe_add] using (hm f).toLp_add (hm g)
  · intro a f
    simp only [kernelL2, dif_pos (hm (a • f)), dif_pos (hm f)]
    simpa only [RKHS.coe_smul] using (hm f).toLp_const_smul a

/-- If [the eigenvalues and eigenfunctions form ordered Mercer data](hyp:hd) and
[every eigenvalue is positive](hyp:hpos), then [any linear combination of the first J
eigenfunctions has squared population L2 norm equal to the sum of squared coefficients
and squared RKHS norm equal to the sum of squared coefficients divided by their eigenvalues](goal). -/
lemma mercer_sampling_energies (PX : Measure X) (data : (ℕ → ℝ) × (ℕ → H))
    (hd : orderedMercer PX data) (hpos : ∀ j, 0 < data.1 j)
    (J : ℕ) (b : Fin J → ℝ) :
    kernelNorm PX 2 (∑ j, b j • data.2 j)^2 = ∑ j, b j^2 ∧
    ‖∑ j, b j • data.2 j‖^2 = ∑ j, b j^2 / data.1 j := by
  classical
  obtain ⟨hnonneg, hanti, hzero, horth, heigen, hexpand, hparseval, henergy⟩ := hd
  have ho : Orthonormal ℝ (fun j => kernelL2 PX (data.2 j)) :=
    horth.comp (fun j => ⟨j, hpos j⟩) (fun i j hij => congrArg Subtype.val hij)
  let L : H →ₗ[ℝ] L2 PX := (mercer_sampling_linear PX data hexpand).mk' _
  have hmap : kernelL2 PX (∑ j, b j • data.2 j) =
      ∑ j, b j • kernelL2 PX (data.2 j) := by
    change L (∑ j, b j • data.2 j) = _
    rw [map_sum]
    simp only [map_smul]
    rfl
  have hcoeff (k : ℕ) :
      inner ℝ (kernelL2 PX (data.2 k)) (kernelL2 PX (∑ j, b j • data.2 j)) =
        if hk : k < J then b ⟨k, hk⟩ else 0 := by
    rw [hmap, inner_sum]
    simp only [inner_smul_right, orthonormal_iff_ite.mp ho]
    by_cases hk : k < J
    · simp [hk, show ∀ j : Fin J, k = (j : ℕ) ↔ (⟨k, hk⟩ : Fin J) = j by
        intro j; exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩]
    · have hne (j : Fin J) : k ≠ (j : ℕ) := fun he => hk (he ▸ j.isLt)
      simp [hk, hne]
  have hsum (F : ℕ → ℝ → ℝ) (hF : ∀ k, F k 0 = 0) :
      (∑' k, F k (inner ℝ (kernelL2 PX (data.2 k))
        (kernelL2 PX (∑ j, b j • data.2 j)))) = ∑ j : Fin J, F j (b j) := by
    rw [tsum_eq_sum (s := Finset.range J)]
    · rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j _
      rw [hcoeff, dif_pos j.isLt]
    · intro k hk
      rw [hcoeff, dif_neg (by simpa using hk), hF]
  constructor
  · rw [← orderedMercer_norm_L2 PX data hexpand, hparseval]
    exact hsum (fun _ a => a^2) (by simp)
  · rw [henergy]
    exact hsum (fun k a => a^2 / data.1 k) (by simp)

/-- If [the eigenvalues and eigenfunctions form ordered Mercer data](hyp:hd),
[all eigenvalues are positive](hyp:hpos), and [J is at least one](hyp:hJ), then
[the first J eigenfunctions form a flat L2 family with both Riesz constants and the
signed L2 constant equal to one, and RKHS energy constant equal to the inverse
of the last eigenvalue in the family](goal). -/
lemma mercer_sampling_flat (PX : Measure X) (data : (ℕ → ℝ) × (ℕ → H))
    (hd : orderedMercer PX data) (hpos : ∀ j, 0 < data.1 j)
    (J : ℕ) (hJ : 1 ≤ J) :
    flat_family PX 2 J (fun j => data.2 j) 1 1 1 (1 / data.1 (J-1)) := by
  have he := mercer_sampling_energies PX data hd hpos J
  have hm := orderedMercer_memLp PX data hd.2.2.2.2.2.1
  have hsign (omega : Fin J → Bool) (j : Fin J) : sign (omega j)^2 = 1 := by
    cases omega j <;> norm_num [sign]
  have hcount (omega : Fin J → Bool) : (∑ j, sign (omega j)^2) = (J : ℝ) := by
    simp only [hsign, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · intro b
    rw [(he b).1]
    exact ⟨(hm _).eLpNorm_lt_top, by simp, by simp⟩
  · intro omega
    refine ⟨by positivity, ?_⟩
    apply (normBound_toReal_iff PX 2 _ _ (by positivity)).2
    refine ⟨(hm _).eLpNorm_lt_top, ?_⟩
    change kernelNorm PX 2 _ ≤ _
    have heq := (he (fun j => sign (omega j))).1
    rw [hcount] at heq
    rw [one_mul, ← heq, Real.sqrt_sq (show 0 ≤ kernelNorm PX 2 _ from ENNReal.toReal_nonneg)]
  · intro omega
    rw [(he _).2, ← hcount omega, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [hsign]
    have hj : (j : ℕ) ≤ J-1 := by omega
    have hle := hd.2.1 hj
    simpa only [one_mul, mul_one] using one_div_le_one_div_of_le (hpos (J-1)) hle

end Papers.CateLrNov22.Prior
