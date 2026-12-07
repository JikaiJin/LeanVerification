module

public import Causalean.Stat.Concentration.Rademacher.Contraction

/-!
Coordinatewise absolute Rademacher contraction for arbitrary class indices,
using the actual FoML/Causalean normalized finite-sign averages. Boundedness
is required only at the fixed data sample. An empty class is handled explicitly;
otherwise both real supremum families are bounded before the epsilon argument.

For each fixed sample and each of its finitely many sign vectors, choose an
epsilon-approximate maximizing index. Their finite collection permits use of
the existing finite-class theorem. No maximizer attainment, countability, or
measurability of these auxiliary choices is assumed. No sample-law or multiplier
independence assumption enters this deterministic empirical inequality.
-/

public section

namespace Papers.CateLrNov22.Prior.CoordinatewiseContraction

open Causalean.Stat.Concentration
open scoped BigOperators

noncomputable section

variable {ι 𝒳 : Type*}

/-- If [M is nonnegative](hyp:hM) and [every class value at every sample point has absolute value at most M](hyp:hF),
then [each absolute signed sample average, normalized by the sample size, is at most M](goal). -/
theorem sampled_absInner_le {n : ℕ} (F : ι → 𝒳 → ℝ) (S : Fin n → 𝒳)
    (M : ℝ) (hM : 0 ≤ M) (hF : ∀ i k, |F i (S k)| ≤ M) (σ : Signs n) (i : ι) :
    |(n : ℝ)⁻¹ * ∑ k : Fin n, (σ k : ℝ) * F i (S k)| ≤ M := by
  simpa only [id_eq] using absInner_le_of_bound
    (fun (i : ι) (k : Fin n) => F i (S k)) hM hF n id σ i

/-- If [M is nonnegative](hyp:hM) and [every class value at every sample point has absolute value at most M](hyp:hF),
then [the absolute normalized signed sample averages are bounded above over the class indices](goal). -/
theorem sampled_absInner_bddAbove {n : ℕ} (F : ι → 𝒳 → ℝ) (S : Fin n → 𝒳)
    (M : ℝ) (hM : 0 ≤ M) (hF : ∀ i k, |F i (S k)| ≤ M) (σ : Signs n) :
    BddAbove (Set.range (fun i =>
      |(n : ℝ)⁻¹ * ∑ k : Fin n, (σ k : ℝ) * F i (S k)|)) := by
  refine ⟨M, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact sampled_absInner_le F S M hM hF σ i

/-- If [L is nonnegative](hyp:hL), [each coordinate transformation fixes zero and is Lipschitz with constant L](hyp:hφ),
[M is nonnegative](hyp:hM), and [all class values at the sample points have absolute value at most M](hyp:hF),
then [the transformed absolute normalized signed sample averages are bounded above over the class indices](goal). -/
theorem coordinate_absInner_bddAbove {n : ℕ}
    (φ : Fin n → ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hφ : ∀ k, LipschitzAt0 (φ k) L)
    (F : ι → 𝒳 → ℝ) (S : Fin n → 𝒳)
    (M : ℝ) (hM : 0 ≤ M) (hF : ∀ i k, |F i (S k)| ≤ M) (σ : Signs n) :
    BddAbove (Set.range (fun i =>
      |(n : ℝ)⁻¹ * ∑ k : Fin n, (σ k : ℝ) * φ k (F i (S k))|)) := by
  let H : ι → Fin n → ℝ := fun i k => φ k (F i (S k))
  have hH (i : ι) (k : Fin n) : |H i k| ≤ L * M := by
    have h := (hφ k).2 (F i (S k)) 0
    rw [(hφ k).1, sub_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hF i k) hL)
  simpa only [H, id_eq] using
    absInner_bddAbove H (mul_nonneg hL hM) hH n id σ

/-- For an empty function class, [both the coordinatewise transformed absolute Rademacher average and the empirical Rademacher complexity equal zero](goal). -/
theorem empty_class_averages [IsEmpty ι] {n : ℕ} (φ : Fin n → ℝ → ℝ)
    (F : ι → 𝒳 → ℝ) (S : Fin n → 𝒳) :
    coordinateRademacherAverage n φ F S = 0 ∧ empiricalRademacherComplexity n F S = 0 := by
  simp [coordinateRademacherAverage, empiricalRademacherComplexity, Real.iSup_of_isEmpty]

/-- If [the sample size is positive](hyp:hn), [each coordinate transformation fixes zero and is Lipschitz with constant L](hyp:hφ),
and [all class values at the sample points have absolute value at most M](hyp:hF), then
[the transformed absolute Rademacher average is at most twice L times the original empirical Rademacher complexity](goal). -/
theorem coordinateRademacherAverage_contraction_abs_of_bddAbove
    {n : ℕ} (hn : 0 < n) (φ : Fin n → ℝ → ℝ) {L : ℝ}
    (hφ : ∀ k, LipschitzAt0 (φ k) L)
    (F : ι → 𝒳 → ℝ) (S : Fin n → 𝒳) (M : ℝ)
    (hF : ∀ i k, |F i (S k)| ≤ M) :
    coordinateRademacherAverage n φ F S ≤
      2 * L * empiricalRademacherComplexity n F S := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hι =>
    let : IsEmpty ι := hι
    rw [(empty_class_averages φ F S).1, (empty_class_averages φ F S).2]
    simp
  | inr hι =>
    let : Nonempty ι := hι
    let k0 : Fin n := ⟨0, hn⟩
    have hM : 0 ≤ M :=
      (abs_nonneg (F (Classical.arbitrary ι) (S k0))).trans (hF _ k0)
    have hL : 0 ≤ L := by
      have h := (hφ k0).2 0 1
      norm_num [(hφ k0).1] at h
      exact (abs_nonneg _).trans h
    let : Nonempty (Signs n) := ⟨fun _ => ⟨1, by decide⟩⟩
    have hcard : (0 : ℝ) < (Fintype.card (Signs n) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Signs n)
    have hbaseBound (σ : Signs n) := sampled_absInner_bddAbove F S M hM hF σ
    have htargetBound (σ : Signs n) :=
      coordinate_absInner_bddAbove φ L hL hφ F S M hM hF σ
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    have hex : ∀ σ : Signs n, ∃ i : ι,
        (⨆ j, |(n : ℝ)⁻¹ * ∑ k : Fin n, (σ k : ℝ) * φ k (F j (S k))|) - ε <
          |(n : ℝ)⁻¹ * ∑ k : Fin n, (σ k : ℝ) * φ k (F i (S k))| := by
      intro σ
      exact (lt_ciSup_iff (htargetBound σ)).mp (sub_lt_self _ hε)
    choose iσ hiσ using hex
    let T : Finset ι := Finset.image iσ Finset.univ
    let : Nonempty {i // i ∈ T} :=
      ⟨⟨iσ (Classical.arbitrary (Signs n)),
        Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩⟩
    have hfinite := rademacher_contraction_abs_coordinatewise
      (ι := {i // i ∈ T}) φ hφ (fun i => F i.val) S
    have hbase : empiricalRademacherComplexity n (fun i : {i // i ∈ T} => F i.val) S ≤
        empiricalRademacherComplexity n F S := by
      unfold empiricalRademacherComplexity
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by positivity)
      intro σ _
      exact ciSup_le (fun i => le_ciSup (hbaseBound σ) i.val)
    have hrecover : coordinateRademacherAverage n φ F S ≤
        coordinateRademacherAverage n φ (fun i : {i // i ∈ T} => F i.val) S + ε := by
      unfold coordinateRademacherAverage
      have hpoint (σ : Signs n) :
          (⨆ i, |(n : ℝ)⁻¹ * ∑ k : Fin n, (σ k : ℝ) * φ k (F i (S k))|) ≤
            (⨆ i : {i // i ∈ T},
              |(n : ℝ)⁻¹ * ∑ k : Fin n, (σ k : ℝ) * φ k (F i.val (S k))|) + ε := by
        have hmem : iσ σ ∈ T := Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩
        have hbdd : BddAbove (Set.range (fun i : {i // i ∈ T} =>
            |(n : ℝ)⁻¹ * ∑ k : Fin n, (σ k : ℝ) * φ k (F i.val (S k))|)) :=
          Finite.bddAbove_range _
        have hle := le_ciSup hbdd (⟨iσ σ, hmem⟩ : {i // i ∈ T})
        have hi := hiσ σ
        linarith
      calc
        _ ≤ (Fintype.card (Signs n) : ℝ)⁻¹ * ∑ σ : Signs n,
            ((⨆ i : {i // i ∈ T},
              |(n : ℝ)⁻¹ * ∑ k : Fin n, (σ k : ℝ) * φ k (F i.val (S k))|) + ε) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun σ _ => hpoint σ)) (by positivity)
        _ = (Fintype.card (Signs n) : ℝ)⁻¹ * ∑ σ : Signs n,
            (⨆ i : {i // i ∈ T},
              |(n : ℝ)⁻¹ * ∑ k : Fin n, (σ k : ℝ) * φ k (F i.val (S k))|) +
            (Fintype.card (Signs n) : ℝ)⁻¹ * (Fintype.card (Signs n) : ℝ) * ε := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
        _ = _ := by rw [inv_mul_cancel₀ (ne_of_gt hcard)]; ring
    calc
      _ ≤ coordinateRademacherAverage n φ (fun i : {i // i ∈ T} => F i.val) S + ε := hrecover
      _ ≤ 2 * L * empiricalRademacherComplexity n (fun i : {i // i ∈ T} => F i.val) S + ε :=
        add_le_add hfinite (le_refl ε)
      _ ≤ 2 * L * empiricalRademacherComplexity n F S + ε :=
        add_le_add (mul_le_mul_of_nonneg_left hbase
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hL)) (le_refl ε)

/-- If [the sample size is positive](hyp:hn), [each coordinate multiplier has absolute value at most A](hyp:hξ),
and [all class values at the sample points have absolute value at most M](hyp:hF), then
[the absolute Rademacher average after coordinatewise multiplication is at most twice A times the original empirical Rademacher complexity](goal). -/
theorem coordinate_multiplier_contraction {n : ℕ} (hn : 0 < n)
    (F : ι → 𝒳 → ℝ) (S : Fin n → 𝒳) (ξ : Fin n → ℝ) (A M : ℝ)
    (hξ : ∀ k, |ξ k| ≤ A) (hF : ∀ i k, |F i (S k)| ≤ M) :
    coordinateRademacherAverage n (fun k t => ξ k * t) F S ≤
      2 * A * empiricalRademacherComplexity n F S := by
  have hφ (k : Fin n) : LipschitzAt0 (fun t => ξ k * t) A := by
    refine ⟨mul_zero _, ?_⟩
    intro x y
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right (hξ k) (abs_nonneg _)
  exact coordinateRademacherAverage_contraction_abs_of_bddAbove hn _ hφ F S M hF

/-- If [the sample size is positive](hyp:hn), [the multiplier has absolute value at most A at each sample point](hyp:hξ),
and [all class values at those points have absolute value at most M](hyp:hF), then
[the empirical Rademacher complexity of the multiplied class is at most twice A times that of the original class](goal). -/
theorem sampled_multiplier_contraction {n : ℕ} (hn : 0 < n)
    (F : ι → 𝒳 → ℝ) (S : Fin n → 𝒳) (ξ : 𝒳 → ℝ) (A M : ℝ)
    (hξ : ∀ k, |ξ (S k)| ≤ A) (hF : ∀ i k, |F i (S k)| ≤ M) :
    empiricalRademacherComplexity n (fun i x => ξ x * F i x) S ≤
      2 * A * empiricalRademacherComplexity n F S := by
  change coordinateRademacherAverage n (fun k t => ξ (S k) * t) F S ≤ _
  exact coordinate_multiplier_contraction hn F S (fun k => ξ (S k)) A M hξ hF

end

end Papers.CateLrNov22.Prior.CoordinatewiseContraction
