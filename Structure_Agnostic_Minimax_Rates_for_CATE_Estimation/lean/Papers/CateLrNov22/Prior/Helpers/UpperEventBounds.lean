module
public import Papers.CateLrNov22.Prior.Helpers.UpperRKHSBounds

/-! Probability and sampling-scale assembly for the RKHS upper bound. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

/-- Under a probability measure, if [E is measurable](hyp:hE), [delta and deltaNuis are
at most one](hyp:hd,hn), [G has probability at least one minus delta](hyp:hG), and [E has
probability at least one minus deltaNuis](hyp:hN), then [their intersection has probability
at least the nonnegative part of one minus delta minus deltaNuis](goal). -/
lemma upper_probability_intersection {X : Type*} [MeasurableSpace X]
    (mu : Measure X) [IsProbabilityMeasure mu] (G E : Set X)
    (hE : MeasurableSet E) {delta deltaNuis : ℝ}
    (hd : delta ≤ 1) (hn : deltaNuis ≤ 1)
    (hG : ENNReal.ofReal (1-delta) ≤ mu G)
    (hN : ENNReal.ofReal (1-deltaNuis) ≤ mu E) :
    ENNReal.ofReal (1-delta-deltaNuis) ≤ mu (G ∩ E) := by
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr
  have hGr : 1-delta ≤ (mu G).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hG
  have hNr : 1-deltaNuis ≤ (mu E).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hN
  have hcomp : (mu E).toReal+(mu Eᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_add_measure_compl hE, measure_univ, ENNReal.toReal_one]
  have hsplit : (mu (G ∩ E)).toReal+(mu (G \ E)).toReal = (mu G).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_inter_add_sdiff G hE]
  have hsub : (mu (G \ E)).toReal ≤ (mu Eᶜ).toReal := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    exact measure_mono (fun x hx => hx.2)
  linarith

/-- If [the folds form a balanced partition of the sample](hyp:hfold), [the sample size
is at least one](hyp:hn), and [every fold-specific interaction has absolute value at most
B](hyp:hb), then [the sum of their absolute values weighted by their fold proportions
is at most B](goal). -/
lemma upper_weighted_interaction_bound {n L : ℕ} (fold : Fin L → Finset (Fin n))
    (hfold : balancedFolds fold) (hn : 1 ≤ n) (b : Fin L → ℝ) (B : ℝ)
    (hb : ∀ k, |b k| ≤ B) :
    ∑ k, ((fold k).card : ℝ)/n*|b k| ≤ B := by
  classical
  have hsum : ∑ k, ((fold k).card : ℝ)/n = 1 := by
    rw [← Finset.sum_div]
    have hc : ∑ k, ((fold k).card : ℝ) = n := by
      exact_mod_cast balancedFolds_sum_card fold hfold
    rw [hc, div_self (by exact_mod_cast (by omega : n ≠ 0))]
  calc
    _ ≤ ∑ k, ((fold k).card : ℝ)/n*B :=
      Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hb k) (by positivity))
    _ = B := by rw [← Finset.sum_mul, hsum, one_mul]

/-- For [a nuisance norm exponent r](hyp:r), if [the radius R is nonnegative](hyp:hR) and [the exponent p is nonnegative](hyp:hp),
then [the squared polynomial sampling scale equals R to power two p divided by one plus p,
times sample size to power minus one divided by one plus p](goal). -/
lemma upper_sampling_square_polynomial (r : ℝ≥0∞) {R p : ℝ}
    (hR : 0 ≤ R) (hp : 0 ≤ p) (n : ℕ) :
    (polynomialScales r R p).1 n ^ 2 =
      R^(2*p/(1+p))*(n : ℝ)^(-1/(1+p)) := by
  change (R^(p/(1+p))*(n : ℝ)^(-(1/(2*(1+p)))))^2 = _
  rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hR,
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg n)]
  congr 1 <;> congr 1 <;> field_simp <;> ring

/-- For [a nuisance norm exponent r](hyp:r), if [the radius R is nonnegative](hyp:hR) and [the sample size n is at least
one](hyp:hn), then [the squared Gaussian sampling scale equals the Gaussian scale
function evaluated at n times R squared, raised to the dimension, and divided by n](goal). -/
lemma upper_sampling_square_gaussian (r : ℝ≥0∞) {R : ℝ}
    (hR : 0 ≤ R) (n d : ℕ) (hn : 1 ≤ n) :
    (gaussianScales r R d).1 n ^ 2 = gauss_scale (n*R^2)^(d : ℝ)/n := by
  change ((n : ℝ)^(-(1/2 : ℝ))*gauss_scale ((n : ℝ)*R^2)^((d : ℝ)/2))^2 = _
  rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg n),
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul (gauss_scale_pos _ (by positivity)).le]
  norm_num only [show (-(1/2 : ℝ))*2 = -1 by norm_num,
    show (d : ℝ)/2*2 = d by ring, Real.rpow_neg_one]
  ring

/-- For [a nuisance norm exponent r](hyp:r), if [the sampling and nuisance scales are either the polynomial scales or the
Gaussian scales](hyp:hcase) and [the radius R is nonnegative](hyp:hR), then [the sampling
scale is nonnegative at every sample size](goal). -/
lemma upper_sampling_nonneg (r : ℝ≥0∞) (R p : ℝ) (d : ℕ) (sc : Scales)
    (hcase : sc = polynomialScales r R p ∨ sc = gaussianScales r R d)
    (hR : 0 ≤ R) (n : ℕ) : 0 ≤ sc.1 n := by
  rcases hcase with rfl | rfl
  · change 0 ≤ R^(p/(1+p))*(n : ℝ)^(-(1/(2*(1+p))))
    positivity
  · change 0 ≤ (n : ℝ)^(-(1/2 : ℝ))*gauss_scale ((n : ℝ)*R^2)^((d : ℝ)/2)
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (Real.rpow_nonneg (gauss_scale_pos _ (by positivity)).le _)

/-- If [t is nonnegative](hyp:ht), [S is nonnegative](hyp:hS), [Q is
nonnegative](hyp:hQ), [C and D are nonnegative](hyp:hC,hD), and [rho squared is at most D
times the sum of S squared and Q](hyp:hr), then [C times rho squared is at most the squared
product of the square root of the product C D and the sum of S and the square root of
Q](goal). -/
lemma upper_squared_radius_absorption {t rho S Q C D : ℝ}
    (ht : 0 ≤ t) (hS : 0 ≤ S) (hQ : 0 ≤ Q) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hr : rho^2 ≤ D*(S^2+Q)) :
    C*rho^2 ≤ (Real.sqrt (C*D)*(S+Real.sqrt Q))^2 := by
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hC hD)]
  have hsq : S^2+Q ≤ (S+Real.sqrt Q)^2 := by
    nlinarith [Real.sq_sqrt hQ, Real.sqrt_nonneg Q,
      mul_nonneg hS (Real.sqrt_nonneg Q)]
  exact (mul_le_mul_of_nonneg_left hr hC).trans
    (by nlinarith [mul_le_mul_of_nonneg_left hsq (mul_nonneg hC hD)])

end
end Papers.CateLrNov22.Prior
