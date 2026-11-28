module

public import Papers.CateLrNov22.Prior.Helpers.SmoothDirectionalFolds
public import Papers.CateLrNov22.Prior.Helpers.EuclideanMultilinearEntries
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Tactic

/-! Real coordinate Schwartz characterization, adapted from preserved native proofs. -/

@[expose] public section

open scoped BigOperators ContDiff
noncomputable section
namespace Papers.CateLrNov22.Prior.CoordinateSchwartz
/-- [Euclidean space](goal) has [dimension d](hyp:d) and real coordinates. -/
abbrev Euclid (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- For [coordinate multiplicities β](hyp:β), the [canonical coordinate list](goal)
lists the coordinates in increasing order, repeating each according to its multiplicity. -/
def canonical {d : ℕ} (β : Fin d → ℕ) : List (Fin d) :=
  (List.finRange d).flatMap (fun j => List.replicate (β j) j)

/-- The [coordinate partial derivative](goal) of [a real-valued function f](hyp:f)
with [derivative orders β](hyp:β) applies coordinate derivatives in canonical order. -/
def coordinatePartial {d : ℕ} (β : Fin d → ℕ) (f : Euclid d → ℝ) : Euclid d → ℝ :=
  (canonical β).foldr (fun j g => fun x => fderiv ℝ g x (EuclideanSpace.single j 1)) f

/-- [Each coordinate j occurs in the canonical list exactly β times at j](goal). -/
lemma count_canonical {d : ℕ} (β : Fin d → ℕ) (j : Fin d) : (canonical β).count j = β j := by
  simp [canonical, List.count_flatMap, List.count_replicate, List.finRange, List.sum_ofFn]

/-- [Any coordinate list is a permutation of the canonical list formed from its coordinate counts](goal). -/
lemma perm_canonical {d : ℕ} (L : List (Fin d)) : L.Perm (canonical (fun j => L.count j)) := by
  apply List.perm_iff_count.mpr
  intro j
  rw [count_canonical]

/-- [The coordinate partial derivative with orders β equals the successive directional derivatives along the canonical list of coordinate unit vectors](goal). -/
lemma partial_eq_fold {d : ℕ} (β : Fin d → ℕ) (f : Euclid d → ℝ) :
    coordinatePartial β f = SmoothDirectionalFolds.fold
      ((canonical β).map (fun j => EuclideanSpace.single j 1)) f := by
  simp [coordinatePartial, SmoothDirectionalFolds.fold, List.foldr_map, SmoothDirectionalFolds.directional,
    Function.comp_def]
  rfl

/-- If [f is infinitely differentiable over the reals](hyp:hf), then
[its nth derivative evaluated along coordinate unit vectors equals the coordinate partial derivative whose orders count those directions](goal). -/
lemma iterated_entry {d : ℕ} (f : Euclid d → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (n : ℕ) (α : Fin n → Fin d) (x : Euclid d) :
    iteratedFDeriv ℝ n f x (fun i => EuclideanSpace.single (α i) 1) =
      coordinatePartial (fun j => (List.ofFn α).count j) f x := by
  have hp := (perm_canonical (List.ofFn α)).map (fun j => EuclideanSpace.single j (1 : ℝ))
  calc
    _ = SmoothDirectionalFolds.fold (List.ofFn (fun i => EuclideanSpace.single (α i) 1)) f x :=
      SmoothDirectionalFolds.iterated_apply_fold f hf n _ x
    _ = SmoothDirectionalFolds.fold ((List.ofFn α).map (fun j => EuclideanSpace.single j 1)) f x := by
      rw [List.map_ofFn]
      rfl
    _ = SmoothDirectionalFolds.fold
        ((canonical (fun j => (List.ofFn α).count j)).map (fun j => EuclideanSpace.single j 1)) f x :=
      congrArg (fun H : Euclid d → ℝ => H x) (SmoothDirectionalFolds.fold_perm f hf hp)
    _ = _ := congrArg (fun H : Euclid d → ℝ => H x) (partial_eq_fold _ f).symm

/-- For [dimension d](hyp:d), the [coordinate extraction map](goal) sends a
Euclidean vector to its real coordinate function and is linear. -/
def coordinates (d : ℕ) : Euclid d →ₗ[ℝ] (Fin d → ℝ) where
  toFun x j := x j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- [A Euclidean vector is uniquely determined by its coordinates](goal). -/
lemma coordinates_injective (d : ℕ) : Function.Injective (coordinates d) := by
  intro x y h
  ext j
  exact congrFun h j

/-- If [the dimension is positive](hyp:hd) and
[multiplying g by the kth power of any one coordinate gives a uniformly bounded norm](hyp:hb),
then [the kth power of the Euclidean norm times the norm of g has a nonnegative uniform bound](goal). -/
lemma radial_bound_of_coordinate_powers {d : ℕ} (hd : 0 < d) (g : Euclid d → ℝ) (k : ℕ)
    (hb : ∀ j : Fin d, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖(x j)^k • g x‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖x‖^k * ‖g x‖ ≤ C := by
  classical
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨K, hK, hAnti⟩ := (LinearMap.injective_iff_antilipschitz (coordinates d)).mp
    (coordinates_injective d)
  choose C hC0 hC using hb
  refine ⟨(K : ℝ)^k * ∑ j, C j,
    mul_nonneg (by positivity) (Finset.sum_nonneg (fun j _ => hC0 j)), ?_⟩
  intro x
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d))
    (fun j => |x j|) Finset.univ_nonempty
  have hPi : ‖coordinates d x‖ ≤ |x j| := by
    apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    intro i
    change ‖x i‖ ≤ |x j|
    rw [Real.norm_eq_abs]
    exact hmax i (Finset.mem_univ i)
  have hN : ‖x‖ ≤ (K : ℝ) * |x j| := by
    have h : ‖x‖ ≤ (K : ℝ) * ‖coordinates d x‖ := by
      simpa only [map_zero, dist_zero_right] using hAnti.le_mul_dist x 0
    exact h.trans (mul_le_mul_of_nonneg_left hPi (by positivity))
  have hPow : ‖x‖^k ≤ (K : ℝ)^k * |x j|^k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg x) hN k
  have hjBound : |x j|^k * ‖g x‖ ≤ C j := by
    have h := hC j x
    simpa only [norm_smul, Real.norm_eq_abs, abs_pow] using h
  calc
    _ ≤ ((K : ℝ)^k * |x j|^k) * ‖g x‖ := mul_le_mul_of_nonneg_right hPow (norm_nonneg _)
    _ = (K : ℝ)^k * (|x j|^k * ‖g x‖) := by ring
    _ ≤ (K : ℝ)^k * C j := mul_le_mul_of_nonneg_left hjBound (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i _ => hC0 i) hj) (by positivity)

/-- If [every coordinate monomial times g has uniformly bounded norm](hyp:hb), then
[for every natural power k, the kth power of the Euclidean norm times the norm of g has a nonnegative uniform bound](goal). -/
lemma radial_bound {d : ℕ} (g : Euclid d → ℝ)
    (hb : ∀ α : Fin d → ℕ, BddAbove (Set.range (fun x => ‖(∏ j, x j ^ α j) • g x‖))) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖x‖^k * ‖g x‖ ≤ C := by
  classical
  by_cases hd : d = 0
  · subst d
    obtain ⟨C, hC⟩ := hb (fun _ => 0)
    have hg (x : Euclid 0) : ‖g x‖ ≤ C := by simpa using hC (Set.mem_range_self x)
    refine ⟨C, (norm_nonneg _).trans (hg 0), ?_⟩
    intro x
    have hx : x = 0 := Subsingleton.elim _ _
    have hp : ‖x‖^k ≤ 1 := pow_le_one₀ (norm_nonneg _) (by rw [hx]; simp)
    exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans (by simpa using hg x)
  · apply radial_bound_of_coordinate_powers (Nat.pos_of_ne_zero hd) g k
    intro j
    obtain ⟨C, hC⟩ := hb (fun i => if i = j then k else 0)
    refine ⟨C, (norm_nonneg _).trans (hC (Set.mem_range_self 0)), ?_⟩
    intro x
    have h := hC (Set.mem_range_self x)
    simpa [apply_ite] using h

/-- If [f is infinitely differentiable over the reals](hyp:hf) and
[every coordinate monomial times every coordinate partial derivative of f has uniformly bounded norm](hyp:hdecay),
then [there is a Schwartz function agreeing with f at every point](goal). -/
lemma exists_map {d : ℕ} (f : Euclid d → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hdecay : ∀ α β : Fin d → ℕ,
      BddAbove (Set.range fun x => ‖(∏ j, x j ^ α j) • coordinatePartial β f x‖)) :
    ∃ F : SchwartzMap (Euclid d) ℝ, ∀ x, F x = f x := by
  classical
  refine ⟨⟨f, hf, ?_⟩, fun _ => rfl⟩
  intro k n
  have hbound (α : Fin n → Fin d) := radial_bound
    (coordinatePartial (fun j => (List.ofFn α).count j) f)
    (fun w => hdecay w (fun j => (List.ofFn α).count j)) k
  choose C hC0 hC using hbound
  obtain ⟨K, hK, hOp⟩ := EuclideanMultilinearEntries.norm_le_sum_entries d n
  refine ⟨K * ∑ α, C α, ?_⟩
  intro x
  calc
    _ ≤ ‖x‖^k * (K * ∑ α : Fin n → Fin d,
        ‖iteratedFDeriv ℝ n f x (fun i => EuclideanSpace.single (α i) 1)‖) :=
      mul_le_mul_of_nonneg_left (hOp (iteratedFDeriv ℝ n f x)) (pow_nonneg (norm_nonneg _) _)
    _ = K * ∑ α : Fin n → Fin d, ‖x‖^k *
        ‖iteratedFDeriv ℝ n f x (fun i => EuclideanSpace.single (α i) 1)‖ := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro α _
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hK.le
      apply Finset.sum_le_sum
      intro α _
      rw [iterated_entry f hf n α x]
      exact hC α x

end Papers.CateLrNov22.Prior.CoordinateSchwartz
