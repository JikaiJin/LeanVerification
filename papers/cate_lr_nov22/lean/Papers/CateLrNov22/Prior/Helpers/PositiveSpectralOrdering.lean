module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Monotone.Basic

/-!
Ordering of a summable real family by its positive labels, preserving repeated
values as separate labels. The selection is defined by proved finite-level-set
maxima. It pads with `none`, hence value zero, after exhaustion. No operator,
spectral value, infinite-rank assumption, or finrank convention is introduced.
The construction actually works on any index type: summability itself supplies
the finite positive superlevel sets needed for exhaustive enumeration.
-/

@[expose] public section

namespace Papers.CateLrNov22.Prior.PositiveSpectralOrdering

open Filter Set Function
open scoped Topology

noncomputable section

variable {ι : Type*} (w : ι → ℝ) (hw : Summable w)

include hw

/-- For a summable real family and a [strictly positive threshold](hyp:hε),
[only finitely many labels have values at least that threshold](goal). -/
theorem finite_superlevel {ε : ℝ} (hε : 0 < ε) : {i | ε ≤ w i}.Finite := by
  have h : ∀ᶠ i in cofinite, w i < ε := hw.tendsto_cofinite_zero.eventually_lt_const hε
  simpa only [not_lt] using Filter.eventually_cofinite.mp h

/-- For a summable real family, if [some label outside the finite used set
has a positive value](hyp:h), then [there is an unused label with a positive value
at least as large as the value of every unused label](goal). -/
theorem exists_maximal_unused (s : Finset ι)
    (h : ∃ i, i ∉ s ∧ 0 < w i) :
    ∃ i, i ∉ s ∧ 0 < w i ∧ ∀ j, j ∉ s → w j ≤ w i := by
  classical
  obtain ⟨i₀, hi₀, hw₀⟩ := h
  let S := ((finite_superlevel w hw hw₀).toFinset).filter (fun i => i ∉ s)
  have hmem (i : ι) : i ∈ S ↔ w i₀ ≤ w i ∧ i ∉ s := by
    simp [S]
  have hS : S.Nonempty := ⟨i₀, (hmem i₀).2 ⟨le_rfl, hi₀⟩⟩
  obtain ⟨i, hi, hmax⟩ := S.exists_max_image w hS
  have hi' := (hmem i).1 hi
  refine ⟨i, hi'.2, hw₀.trans_le hi'.1, ?_⟩
  intro j hj
  by_cases hlevel : w i₀ ≤ w j
  · exact hmax j ((hmem j).2 ⟨hlevel, hj⟩)
  · exact (le_of_not_ge hlevel).trans hi'.1

/-- For a [real family of label values](hyp:w) that is [summable](hyp:hw) and a
[finite set of used labels](hyp:s), [the next selection](goal) chooses an unused
label with maximal value if any unused positive value remains, and otherwise
records that no label is selected. -/
def next (s : Finset ι) : Option ι := by
  classical
  exact if h : ∃ i, i ∉ s ∧ 0 < w i then
    some (exists_maximal_unused w hw s h).choose else none

/-- For a summable real family, if [the next selection chooses label
i](hyp:hnext), then [i is unused, its value is positive, and its value is at least
as large as that of every unused label](goal). -/
theorem next_some_spec {s : Finset ι} {i : ι} (hnext : next w hw s = some i) :
    i ∉ s ∧ 0 < w i ∧ ∀ j, j ∉ s → w j ≤ w i := by
  classical
  unfold next at hnext
  split_ifs at hnext with h
  · have hi := Option.some.inj hnext
    simpa only [hi] using (exists_maximal_unused w hw s h).choose_spec

/-- For a summable real family, [the next selection chooses no label
exactly when every label outside the finite used set has a nonpositive value](goal). -/
theorem next_none_iff (s : Finset ι) :
    next w hw s = none ↔ ∀ i, i ∉ s → w i ≤ 0 := by
  classical
  constructor
  · intro hn i hi
    by_contra hwi
    have h : ∃ j, j ∉ s ∧ 0 < w j := ⟨i, hi, lt_of_not_ge hwi⟩
    simp [next, h] at hn
  · intro h
    cases hn : next w hw s with
    | none => rfl
    | some i =>
      have hi := next_some_spec w hw hn
      exact False.elim ((not_lt_of_ge (h i hi.1)) hi.2.1)

/-- For a summable real family, if [label i is unused](hyp:hi) and
[its value is positive](hyp:hwi), then [the next selection chooses a label whose
value is at least the value of i](goal). -/
theorem next_some_of_available {s : Finset ι} {i : ι} (hi : i ∉ s) (hwi : 0 < w i) :
    ∃ j, next w hw s = some j ∧ w i ≤ w j := by
  cases hn : next w hw s with
  | none => exact False.elim ((not_lt_of_ge ((next_none_iff w hw s).1 hn i hi)) hwi)
  | some j => exact ⟨j, rfl, (next_some_spec w hw hn).2.2 i hi⟩

/-- For a [real family of label values](hyp:w) that is [summable](hyp:hw),
[the finite set of previously selected labels](goal) at [selection time n](hyp:n)
starts empty and is updated by [leaving it unchanged when no label is selected](step:1)
or [adding the selected label otherwise](step:2). -/
def used (n : ℕ) : Finset ι := by
  classical
  exact Nat.rec ∅ (fun _ s => match next w hw s with
    | none => s
    | some i => insert i s) n

/-- For a [real family of label values](hyp:w) that is [summable](hyp:hw),
[the selection at time n](goal), for [a nonnegative integer time n](hyp:n), is the
next maximal positive label outside the set of previously selected labels, or an
indication that no such label remains. -/
def selected (n : ℕ) : Option ι := next w hw (used w hw n)

/-- For a summable real family, [the set of previously selected labels
is empty at time zero](goal). -/
theorem used_zero : used w hw 0 = ∅ := rfl

/-- For a summable real family, [the used set at time n + 1 equals the
used set at time n if no label is selected at time n, and otherwise equals that
set with the selected label added](goal). -/
theorem used_succ (n : ℕ) : used w hw (n+1) =
    match selected w hw n with
    | none => used w hw n
    | some i => by classical exact insert i (used w hw n) := by
  classical
  rfl

/-- For a summable real family, if [label i is selected at time n](hyp:h),
then [i has not previously been used, has a positive value, and has value at least
as large as every label not previously used](goal). -/
theorem selected_some_spec {n : ℕ} {i : ι} (h : selected w hw n = some i) :
    i ∉ used w hw n ∧ 0 < w i ∧ ∀ j, j ∉ used w hw n → w j ≤ w i :=
  next_some_spec w hw h

/-- For a summable real family, [every label used before time n is also
in the used set at time n + 1](goal). -/
theorem used_subset_succ (n : ℕ) : used w hw n ⊆ used w hw (n+1) := by
  classical
  rw [used_succ]
  cases selected w hw n <;> simp

-- keep: Public RKHS/spectral interface retained for standalone checks and reuse.
/-- For a summable real family, [label i belongs to the used set at
time n exactly when it was selected at some time strictly before n](goal). -/
theorem mem_used_iff (i : ι) (n : ℕ) :
    i ∈ used w hw n ↔ ∃ k < n, selected w hw k = some i := by
  classical
  induction n with
  | zero => simp [used_zero]
  | succ n ih =>
    rw [used_succ]
    cases hn : selected w hw n with
    | none =>
      simp only [ih]
      constructor
      · rintro ⟨k, hk, hs⟩
        exact ⟨k, by omega, hs⟩
      · rintro ⟨k, hk, hs⟩
        have hkn : k ≠ n := by intro he; subst k; simp [hn] at hs
        exact ⟨k, by omega, hs⟩
    | some j =>
      simp only [Finset.mem_insert, ih]
      constructor
      · rintro (he | ⟨k, hk, hs⟩)
        · subst i
          exact ⟨n, Nat.lt_succ_self n, hn⟩
        · exact ⟨k, by omega, hs⟩
      · rintro ⟨k, hk, hs⟩
        by_cases hkn : k = n
        · subst k
          exact Or.inl (Option.some.inj (hs.symm.trans hn))
        · exact Or.inr ⟨k, by omega, hs⟩

/-- For a summable real family, if [label i is selected at time n](hyp:hn)
and [the same label is selected at time m](hyp:hm), then [the two times are equal](goal). -/
theorem selected_injective {n m : ℕ} {i : ι}
    (hn : selected w hw n = some i) (hm : selected w hw m = some i) : n = m := by
  rcases lt_trichotomy n m with hnm | he | hmn
  · exact False.elim ((selected_some_spec w hw hm).1
      ((mem_used_iff w hw i m).2 ⟨n, hnm, hn⟩))
  · exact he
  · exact False.elim ((selected_some_spec w hw hn).1
      ((mem_used_iff w hw i n).2 ⟨m, hmn, hm⟩))

/-- For a summable real family, if [no label is selected at time n](hyp:hn),
then [no label is selected at time n + 1](goal). -/
theorem selected_none_succ {n : ℕ} (hn : selected w hw n = none) :
    selected w hw (n+1) = none := by
  unfold selected
  rw [used_succ, hn]
  exact hn

/-- For a [real family of label values](hyp:w) that is [summable](hyp:hw),
[the ordered value](goal) at [time n](hyp:n) is [zero when no label is selected](step:1)
and [the value of the selected label otherwise](step:2). -/
def orderedValue (n : ℕ) : ℝ := match selected w hw n with
  | none => 0
  | some i => w i

/-- For a summable real family, [the ordered value at every time n is
nonnegative](goal). -/
theorem orderedValue_nonneg (n : ℕ) : 0 ≤ orderedValue w hw n := by
  cases hn : selected w hw n with
  | none => simp [orderedValue, hn]
  | some i => simpa [orderedValue, hn] using (selected_some_spec w hw hn).2.1.le

/-- For a summable real family, [the ordered values are nonincreasing
with time](goal). -/
theorem orderedValue_antitone : Antitone (orderedValue w hw) := by
  apply antitone_nat_of_succ_le
  intro n
  cases hn : selected w hw n with
  | none => simp [orderedValue, hn, selected_none_succ w hw hn]
  | some i =>
    cases hm : selected w hw (n+1) with
    | none => simpa [orderedValue, hn, hm] using (selected_some_spec w hw hn).2.1.le
    | some j =>
      have hj : j ∉ used w hw n := fun hj =>
        (selected_some_spec w hw hm).1 ((used_subset_succ w hw n) hj)
      simpa [orderedValue, hn, hm] using (selected_some_spec w hw hn).2.2 j hj

/-- For a summable real family, if [label i has a positive value](hyp:hi),
then [i is selected at some finite time](goal). -/
theorem selected_exhaustive {i : ι} (hi : 0 < w i) :
    ∃ n, selected w hw n = some i := by
  classical
  by_contra h
  have hn : ∀ n, selected w hw n ≠ some i := not_exists.mp h
  have hnot (n : ℕ) : i ∉ used w hw n := by
    intro himem
    obtain ⟨k, _, hk⟩ := (mem_used_iff w hw i n).1 himem
    exact hn k hk
  have hall (n : ℕ) : ∃ j, selected w hw n = some j ∧ w i ≤ w j :=
    next_some_of_available w hw (hnot n) hi
  choose f hf hge using hall
  have hinj : Function.Injective f := by
    intro n m hnm
    exact selected_injective w hw (hf n) (by simpa only [hnm] using hf m)
  have hfinite : (Set.range f).Finite := (finite_superlevel w hw hi).subset (by
    rintro j ⟨n, rfl⟩
    exact hge n)
  exact (Set.infinite_range_of_injective hinj) hfinite

/-- Given a [real family of ordering values](hyp:w) that is [summable](hyp:hw)
and [a family f indexed by the same labels, with values in a type having a zero](hyp:f),
[the reindexed value](goal) at [time n](hyp:n) is [zero if no label is selected](step:1)
and [the value of f at the selected label otherwise](step:2). -/
def reindex {E : Type*} [Zero E] (f : ι → E) (n : ℕ) : E :=
  match selected w hw n with
  | none => 0
  | some i => f i

/-- For a summable real family of ordering values, if
[the reindexed value of a label-indexed family f at time n is nonzero](hyp:hn),
then [some label is selected at time n](goal). -/
theorem exists_selected_of_reindex_ne_zero {E : Type*} [Zero E]
    (f : ι → E) {n : ℕ} (hn : reindex w hw f n ≠ 0) :
    ∃ i, selected w hw n = some i := by
  cases hs : selected w hw n with
  | none => simp [reindex, hs] at hn
  | some i => exact ⟨i, rfl⟩

/-- For a summable real family of ordering values, if [a label-indexed
family f sums to a](hyp:hf) and [every label where f is nonzero has a positive
ordering value](hyp:hsupport), then [the reindexed family, padded with zeros after
selection ends, also sums to a](goal). -/
theorem hasSum_reindex {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ι → E} {a : E} (hf : HasSum f a)
    (hsupport : ∀ i, f i ≠ 0 → 0 < w i) : HasSum (reindex w hw f) a := by
  classical
  let g := reindex w hw f
  let label : Function.support g → ι := fun n =>
    (exists_selected_of_reindex_ne_zero w hw f n.property).choose
  have hlabel (n : Function.support g) : selected w hw n.val = some (label n) :=
    (exists_selected_of_reindex_ne_zero w hw f n.property).choose_spec
  have hinj : Function.Injective label := by
    intro n m hnm
    apply Subtype.ext
    exact selected_injective w hw (hlabel n) (by simpa only [hnm] using hlabel m)
  have hcover : Function.support f ⊆ Set.range label := by
    intro i hi
    obtain ⟨n, hn⟩ := selected_exhaustive w hw (hsupport i hi)
    have hgn : g n ≠ 0 := by simpa [g, reindex, hn] using hi
    refine ⟨⟨n, hgn⟩, ?_⟩
    exact Option.some.inj ((hlabel ⟨n, hgn⟩).symm.trans hn)
  have hvalues (n : Function.support g) : f (label n) = g n := by
    simp [g, reindex, hlabel n]
  exact (hasSum_iff_hasSum_of_ne_zero_bij label hinj hcover hvalues).1 hf


end
end Papers.CateLrNov22.Prior.PositiveSpectralOrdering
