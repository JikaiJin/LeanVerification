module

public import Causalean.Stat.Concentration.Rademacher.Contraction
public import Toolkit.Tricks.Probability.Concentration.Contraction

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
  exact Toolkit.Tricks.Probability.Concentration.coordinate_rademacher_contraction hn _ hφ F S M hF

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
