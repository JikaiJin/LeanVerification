module

public import Causalean.Stat.Concentration.Rademacher.Contraction.Absolute
public import Causalean.Stat.Concentration.Rademacher.Contraction.Coordinatewise
public import Causalean.Stat.Concentration.Rademacher.Contraction.Signed
public import FoML.Defs
public import FoML.Symmetrization
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.GroupWithZero.NeZero
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Nat.Cast.Basic
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.SetLike.Basic
public import Mathlib.Logic.IsEmpty.Basic
public import Mathlib.Logic.IsEmpty.Defs
public import Mathlib.Logic.Nonempty
public import Mathlib.Order.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Lattice
public import Mathlib.Order.RelClasses
public import Mathlib.Order.SetNotation
public import Mathlib.Tactic.CancelDenoms.Core
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.Linarith.Preprocessing
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common

/-!
# Toolkit.Tricks.Probability.Concentration.Contraction

Coordinatewise contraction inequalities for empirical Rademacher complexity over arbitrary bounded classes.
-/

public section

namespace Toolkit.Tricks.Probability.Concentration

noncomputable section

open Causalean.Stat.Concentration
open scoped BigOperators
variable {ι 𝒳 : Type*}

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

/-- If [the sample size is positive](hyp:hn), [each coordinate transformation fixes zero and is Lipschitz with constant L](hyp:hφ),
and [all class values at the sample points have absolute value at most M](hyp:hF), then
[the transformed absolute Rademacher average is at most twice L times the original empirical Rademacher complexity](goal). -/
theorem coordinate_rademacher_contraction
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

end

end Toolkit.Tricks.Probability.Concentration
