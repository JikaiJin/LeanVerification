module
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Tactic

/-! Least positive spectral critical radii, adapted from the preserved scalar proof.
The closed-set argument uses a positive spectral mode to exclude radii near zero. -/

@[expose] public section

namespace Papers.CateLrNov22.Prior.ScalarCriticalRadius
open scoped BigOperators
noncomputable section
variable {ι : Type*}

/-- For [spectral values lam](hyp:lam), [a scale R](hyp:R), and [a radius r](hyp:r),
[the cutoff sum](goal) sums the smaller of r squared and four times R squared times
each spectral value over all modes. -/
def cutoffSum (lam : ι → ℝ) (R r : ℝ) : ℝ := ∑' i, min (r ^ 2) (4 * R ^ 2 * lam i)

/-- For [spectral values lam](hyp:lam), [a scale R](hyp:R), [a multiplier C₀](hyp:C₀),
[a sample size n](hyp:n), and [a radius r](hyp:r), [the complexity profile](goal)
is C₀ times the square root of the cutoff sum divided by n, with the reciprocal of
zero taken to be zero. -/
def profile (lam : ι → ℝ) (R C₀ : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  C₀ * Real.sqrt ((n : ℝ)⁻¹ * cutoffSum lam R r)

/-- For [spectral values lam](hyp:lam), [a scale R](hyp:R), [a multiplier C₀](hyp:C₀),
and [a sample size n](hyp:n), [the admissible radii](goal) are those radii that
are [strictly positive](step:1) and [have complexity profile at most their square](step:2). -/
def admissible (lam : ι → ℝ) (R C₀ : ℝ) (n : ℕ) : Set ℝ :=
  {r | 0 < r ∧ profile lam R C₀ n r ≤ r ^ 2}

/-- If [every spectral value is nonnegative](hyp:hlam), then [the smaller of a
radius squared and four times the scale squared times any spectral value is
nonnegative](goal). -/
theorem cutoff_nonneg (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) (R r : ℝ) (i : ι) :
    0 ≤ min (r ^ 2) (4 * R ^ 2 * lam i) :=
  le_min (sq_nonneg r) (mul_nonneg (by positivity) (hlam i))

/-- If [the spectral values are nonnegative](hyp:hlam) and [their series is
summable](hyp:hs), then [the series obtained by truncating four times the scale
squared times each spectral value at the squared radius is summable](goal). -/
theorem cutoff_summable (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hs : Summable lam) (R r : ℝ) :
    Summable (fun i => min (r ^ 2) (4 * R ^ 2 * lam i)) :=
  Summable.of_nonneg_of_le (cutoff_nonneg lam hlam R r) (fun _ => min_le_right _ _)
    (hs.mul_left (4 * R ^ 2))

/-- If [the spectral values are nonnegative](hyp:hlam) and [summable](hyp:hs),
then [the cutoff sum is at most four times the scale squared times the sum of
the spectral values](goal). -/
theorem cutoffSum_le_trace (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hs : Summable lam) (R r : ℝ) :
    cutoffSum lam R r ≤ 4 * R ^ 2 * ∑' i, lam i := by
  calc
    _ ≤ ∑' i, 4 * R ^ 2 * lam i :=
      Summable.tsum_le_tsum (fun _ => min_le_right _ _)
        (cutoff_summable lam hlam hs R r) (hs.mul_left (4 * R ^ 2))
    _ = _ := tsum_mul_left

/-- If [the spectral values are nonnegative](hyp:hlam) and [summable](hyp:hs),
then [the cutoff sum is continuous as a function of the radius](goal). -/
theorem continuous_cutoffSum (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hs : Summable lam) (R : ℝ) :
    Continuous (cutoffSum lam R) := by
  apply continuous_tsum (fun i => (continuous_id.pow 2).min continuous_const)
    (hs.mul_left (4 * R ^ 2))
  intro i r
  change ‖min (r ^ 2) (4 * R ^ 2 * lam i)‖ ≤ 4 * R ^ 2 * lam i
  rw [Real.norm_eq_abs, abs_of_nonneg (cutoff_nonneg lam hlam R r i)]
  exact min_le_right _ _

/-- If [the spectral values are nonnegative](hyp:hlam) and [summable](hyp:hs),
then [the complexity profile is continuous as a function of the radius](goal). -/
theorem continuous_profile (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hs : Summable lam)
    (R C₀ : ℝ) (n : ℕ) : Continuous (profile lam R C₀ n) :=
  continuous_const.mul (Real.continuous_sqrt.comp
    (continuous_const.mul (continuous_cutoffSum lam hlam hs R)))

/-- If [the spectral values are nonnegative](hyp:hlam) and [summable](hyp:hs),
and [the profile multiplier is nonnegative](hyp:hC), then [there is a positive
radius whose complexity profile is at most its square](goal). -/
theorem admissible_nonempty (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hs : Summable lam)
    (R C₀ : ℝ) (hC : 0 ≤ C₀) (n : ℕ) : (admissible lam R C₀ n).Nonempty := by
  let B : ℝ := C₀ * Real.sqrt ((n : ℝ)⁻¹ * (4 * R ^ 2 * ∑' i, lam i))
  have hB : 0 ≤ B := mul_nonneg hC (Real.sqrt_nonneg _)
  have hbound (r : ℝ) : profile lam R C₀ n r ≤ B := by
    apply mul_le_mul_of_nonneg_left _ hC
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left (cutoffSum_le_trace lam hlam hs R r) (by positivity)
  refine ⟨B + 1, by linarith, ?_⟩
  exact (hbound (B + 1)).trans (by nlinarith [sq_nonneg B])

/-- If [the spectral values are nonnegative](hyp:hlam) and [summable](hyp:hs),
[the scale is positive](hyp:hR), [the profile multiplier is positive](hyp:hC),
[the sample size is positive](hyp:hn), and [at least one spectral value is
positive](hyp:hpos), then [a strictly positive lower bound holds for every
admissible radius](goal). -/
theorem exists_positive_gap (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hs : Summable lam)
    (R C₀ : ℝ) (hR : 0 < R) (hC : 0 < C₀) (n : ℕ) (hn : 0 < n)
    (hpos : ∃ i, 0 < lam i) :
    ∃ δ > 0, ∀ r ∈ admissible lam R C₀ n, δ ≤ r := by
  obtain ⟨i, hi⟩ := hpos
  let A : ℝ := 4 * R ^ 2 * lam i
  let k : ℝ := C₀ * Real.sqrt ((n : ℝ)⁻¹)
  have hA : 0 < A := by dsimp [A]; positivity
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hk : 0 < k := mul_pos hC (Real.sqrt_pos.mpr (inv_pos.mpr hnreal))
  refine ⟨min (Real.sqrt A) k, lt_min (Real.sqrt_pos.mpr hA) hk, ?_⟩
  intro r hr
  by_contra hle
  have hsmall : r < min (Real.sqrt A) k := lt_of_not_ge hle
  have hrA : r ^ 2 ≤ A :=
    (Real.le_sqrt hr.1.le hA.le).mp ((lt_of_lt_of_le hsmall (min_le_left _ _)).le)
  have hterm : r ^ 2 ≤ cutoffSum lam R r := by
    have hsingle := le_hasSum (cutoff_summable lam hlam hs R r).hasSum i
      (fun j _ => cutoff_nonneg lam hlam R r j)
    simpa only [A, cutoffSum, min_eq_left hrA] using hsingle
  have hroot : k * r ≤ profile lam R C₀ n r := by
    calc
      k * r = C₀ * Real.sqrt ((n : ℝ)⁻¹ * r ^ 2) := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ (n : ℝ)⁻¹), Real.sqrt_sq hr.1.le]
        dsimp [k]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hterm (by positivity))) hC.le
  have hrk : r < k := lt_of_lt_of_le hsmall (min_le_right _ _)
  have hstrict : r ^ 2 < k * r := by
    simpa only [pow_two] using mul_lt_mul_of_pos_right hrk hr.1
  exact (not_lt_of_ge (hroot.trans hr.2)) hstrict

/-- If [the spectral values are nonnegative](hyp:hlam) and [summable](hyp:hs),
and [a strictly positive number δ](hyp:hδ) [bounds every admissible radius from
below](hyp:hgap), then [the set of admissible radii is closed](goal). -/
theorem admissible_isClosed (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hs : Summable lam)
    (R C₀ : ℝ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ r ∈ admissible lam R C₀ n, δ ≤ r) :
    IsClosed (admissible lam R C₀ n) := by
  have heq : admissible lam R C₀ n =
      {r : ℝ | δ ≤ r ∧ profile lam R C₀ n r ≤ r ^ 2} := by
    ext r
    constructor
    · intro hr
      exact ⟨hgap r hr, hr.2⟩
    · intro hr
      exact ⟨hδ.trans_le hr.1, hr.2⟩
  rw [heq]
  exact (isClosed_le continuous_const continuous_id).inter
    (isClosed_le (continuous_profile lam hlam hs R C₀ n) (continuous_id.pow 2))

/-- If [the spectral values are nonnegative](hyp:hlam) and [summable](hyp:hs),
[the scale is positive](hyp:hR), [the profile multiplier is positive](hyp:hC),
[the sample size is positive](hyp:hn), and [some spectral value is positive](hyp:hpos),
then [there is a least positive radius whose complexity profile is at most its
square](goal). -/
theorem exists_least_positive_radius (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hs : Summable lam)
    (R C₀ : ℝ) (hR : 0 < R) (hC : 0 < C₀) (n : ℕ) (hn : 0 < n)
    (hpos : ∃ i, 0 < lam i) :
    ∃ ρ : ℝ, IsLeast (admissible lam R C₀ n) ρ := by
  obtain ⟨δ, hδ, hgap⟩ := exists_positive_gap lam hlam hs R C₀ hR hC n hn hpos
  have hclosed := admissible_isClosed lam hlam hs R C₀ n hδ hgap
  have hne := admissible_nonempty lam hlam hs R C₀ hC.le n
  have hb : BddBelow (admissible lam R C₀ n) := ⟨δ, hgap⟩
  exact ⟨sInf (admissible lam R C₀ n), hclosed.isLeast_csInf hne hb⟩

end
end Papers.CateLrNov22.Prior.ScalarCriticalRadius
