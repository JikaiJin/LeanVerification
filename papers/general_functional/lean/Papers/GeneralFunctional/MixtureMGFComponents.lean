module
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
namespace Papers.GeneralFunctional.MixtureMGFComponents
variable {Ω : Type*} [MeasurableSpace Ω]

/-- With [measurability of `X`](hyp:hX); [nonnegativity of `c`](hyp:hc); [for every `(x : Ω)`, the bound `|X x| ≤ c`](hyp:hbound); [the equality `∫ (x : Ω), X x ∂↑μ = 0`](hyp:hmean), [Hoeffding at t=1 for a bounded centered real random variable](goal). -/
lemma integral_exp_le_of_bounded_centered
    (μ : ProbabilityMeasure Ω) (X : Ω → ℝ) (hX : Measurable X)
    (c : ℝ) (hc : 0 ≤ c) (hbound : ∀ x, |X x| ≤ c)
    (hmean : (∫ x, X x ∂(μ : Measure Ω)) = 0) :
    (∫ x, Real.exp (X x) ∂(μ : Measure Ω)) ≤ Real.exp (c ^ 2 / 2) := by
  have hIcc : ∀ᵐ x ∂(μ : Measure Ω), X x ∈ Set.Icc (-c) c :=
    Filter.Eventually.of_forall fun x => (abs_le.mp (hbound x))
  have hs := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hX.aemeasurable hIcc hmean
  have h := hs.mgf_le 1
  simpa [mgf, sub_neg_eq_add, ← two_mul, Real.norm_eq_abs, abs_of_nonneg hc] using h

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, MeasurableSpace (E i)]

/-- Assume [the family of coordinate probability laws `μ`](hyp:μ); [the family of real coordinate functions `X`](hyp:X); [for every `i`, `(X i)` is measurable](hyp:hX); [for every `i`, `c i` is nonnegative](hyp:hc); [for every `i x`, `|X i x|` is at most `c i`](hyp:hbound); [for every `i`, `(∫ x, X i x ∂(μ i : Measure (E i)))` equals `0`](hyp:hmean). Then [Product-prior factorization of the bounded centered exponential bound](goal). -/
theorem product_integral_exp_sum_le
    (μ : ∀ i, ProbabilityMeasure (E i)) (X : ∀ i, E i → ℝ)
    (hX : ∀ i, Measurable (X i)) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hbound : ∀ i x, |X i x| ≤ c i)
    (hmean : ∀ i, (∫ x, X i x ∂(μ i : Measure (E i))) = 0) :
    (∫ x : ∀ i, E i, Real.exp (∑ i, X i (x i))
      ∂Measure.pi (fun i => (μ i : Measure (E i)))) ≤
      Real.exp (∑ i, c i ^ 2 / 2) := by
  classical
  calc
    _ = ∫ x : ∀ i, E i, ∏ i, Real.exp (X i (x i))
        ∂Measure.pi (fun i => (μ i : Measure (E i))) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        dsimp only
        rw [Real.exp_sum]
    _ = ∏ i, ∫ x, Real.exp (X i x) ∂(μ i : Measure (E i)) :=
      integral_fintype_prod_eq_prod (fun i x => Real.exp (X i x))
    _ ≤ ∏ i, Real.exp (c i ^ 2 / 2) := by
      apply Finset.prod_le_prod
      · intro i _
        exact integral_nonneg fun x => (Real.exp_pos _).le
      · intro i _
        exact integral_exp_le_of_bounded_centered (μ i) (X i) (hX i)
          (c i) (hc i) (hbound i) (hmean i)
    _ = Real.exp (∑ i, c i ^ 2 / 2) := by rw [Real.exp_sum]

/-- Assume [nonnegativity of `pmax`](hyp:hpmax); [the quantified bounds `∀ (s : Fin S) (j : Fin m), 0 ≤ p s j`](hyp:hp0); [the quantified bounds `∀ (s : Fin S) (j : Fin m), p s j ≤ pmax`](hyp:hp); [the quantified bounds `∀ (s : Fin S), ∑ j, p s j ≤ 1`](hyp:hrow). Then [The sum over cells of the squared sample-count-weighted cell masses is at most the squared total sample count times the maximum cell mass](goal).

The deterministic cell-mass estimate for heterogeneous sample counts.

In notation: `∑ j, (∑ s, ↑(n s) * p s j) ^ 2 ≤ (∑ s, ↑(n s)) ^ 2 * pmax`. -/
lemma sum_sq_column_mass_le {S m : ℕ} (n : Fin S → ℕ)
    (p : Fin S → Fin m → ℝ) (pmax : ℝ) (hpmax : 0 ≤ pmax)
    (hp0 : ∀ s j, 0 ≤ p s j) (hp : ∀ s j, p s j ≤ pmax)
    (hrow : ∀ s, ∑ j, p s j ≤ 1) :
    (∑ j, (∑ s, (n s : ℝ) * p s j) ^ 2) ≤
      (∑ s, (n s : ℝ)) ^ 2 * pmax := by
  let N : ℝ := ∑ s, (n s : ℝ)
  let t : Fin m → ℝ := fun j => ∑ s, (n s : ℝ) * p s j
  have hN : 0 ≤ N := Finset.sum_nonneg fun s _ => Nat.cast_nonneg _
  have ht0 (j : Fin m) : 0 ≤ t j :=
    Finset.sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (hp0 s j)
  have ht (j : Fin m) : t j ≤ N * pmax := by
    dsimp [t, N]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (hp s j) (Nat.cast_nonneg _)
  have hsum : ∑ j, t j ≤ N := by
    calc
      ∑ j, t j = ∑ s, (n s : ℝ) * ∑ j, p s j := by
        dsimp [t]
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ ≤ ∑ s, (n s : ℝ) * 1 := Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (hrow s) (Nat.cast_nonneg _)
      _ = N := by simp [N]
  change (∑ j, t j ^ 2) ≤ N ^ 2 * pmax
  calc
    ∑ j, t j ^ 2 ≤ ∑ j, (N * pmax) * t j := by
      apply Finset.sum_le_sum
      intro j _
      nlinarith [mul_le_mul_of_nonneg_right (ht j) (ht0 j)]
    _ = (N * pmax) * ∑ j, t j := (Finset.mul_sum _ _ _).symm
    _ ≤ (N * pmax) * N := mul_le_mul_of_nonneg_left hsum (mul_nonneg hN hpmax)
    _ = N ^ 2 * pmax := by ring

end Papers.GeneralFunctional.MixtureMGFComponents
