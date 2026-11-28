module
public import Papers.CateLrNov22.Prior.Helpers.RKHSLearners
public import Papers.CateLrNov22.Prior.Helpers.FoldWeights
public import Papers.CateLrNov22.Prior.Helpers.ObservationBiasMoments

/-! Deterministic steps of the master inequality for the actual cross-fitted loss.
The population and deviation bounds remain separate proof obligations; none is
asserted here as a probabilistic conclusion.
-/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped BigOperators
noncomputable section

variable {X : Type*} [MeasurableSpace X] {n L : ℕ}

/-- If [the comparison set is nonempty](hyp:hne), [closed](hyp:hc), and
[convex](hyp:hconv), and [the candidate belongs to it](hyp:htheta), [the
population quadratic increment about the projection of the target is at least
the squared distance from the candidate to that projection minus twice the
absolute inner product of the bias with their difference](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma projected_population_increment_lower (PX : Measure X) (C : Set (L2 PX))
    (hne : C.Nonempty) (hc : IsClosed C) (hconv : Convex ℝ C)
    (target theta bias : L2 PX) (htheta : theta ∈ C) :
    let center := projected_cate PX C hne hc hconv target
    let f := theta-center
    ‖f‖^2-2*|inner ℝ bias f| ≤ ‖f‖^2+2*inner ℝ (center-target-bias) f := by
  dsimp only
  have hproj := projection_variational PX C hne hc hconv target theta htheta
  rw [inner_sub_left, inner_sub_left]
  rw [inner_sub_left] at hproj
  have habs := le_abs_self (inner ℝ bias (theta-projected_cate PX C hne hc hconv target))
  linarith

/-- If [the overlap constant is positive](hyp:hc), [the propensity lies between
that constant and one minus it everywhere](hyp:hm), [both outcome regressions
lie in the outcome interval everywhere](hyp:hg), and [the observed outcome lies
in that interval](hyp:hz), [the absolute doubly robust pseudo-outcome is at most
the interval width times one plus the reciprocal overlap constant](goal). -/
lemma dr_pseudo_outcome_interval_bound (g : Bool → X → ℝ) (m : X → ℝ)
    (co Ymin Ymax : ℝ) (hc : 0 < co)
    (hm : ∀ x, co ≤ m x ∧ m x ≤ 1-co)
    (hg : ∀ a x, Ymin ≤ g a x ∧ g a x ≤ Ymax)
    (z : Observation X) (hz : Ymin ≤ z.2.2 ∧ z.2.2 ≤ Ymax) :
    |dr_pseudo_outcome z g (inducedWeight m)| ≤ (Ymax-Ymin)*(1+1/co) := by
  have hcontrast : |g true z.1-g false z.1| ≤ Ymax-Ymin :=
    abs_le.mpr ⟨by linarith [(hg true z.1).1, (hg false z.1).2],
      by linarith [(hg true z.1).2, (hg false z.1).1]⟩
  have hresidual : |z.2.2-g z.2.1 z.1| ≤ Ymax-Ymin :=
    abs_le.mpr ⟨by linarith [(hg z.2.1 z.1).2, hz.1],
      by linarith [(hg z.2.1 z.1).1, hz.2]⟩
  have hw : |inducedWeight m z.2.1 z.1| ≤ 1/co := by
    simpa only [Real.norm_eq_abs] using inducedWeight_bound m co hc hm z.2.1 z.1
  calc
    _ ≤ |g true z.1-g false z.1| +
        |inducedWeight m z.2.1 z.1| * |z.2.2-g z.2.1 z.1| := by
      simpa only [dr_pseudo_outcome, abs_mul] using
        abs_add_le (g true z.1-g false z.1)
          (inducedWeight m z.2.1 z.1*(z.2.2-g z.2.1 z.1))
    _ ≤ (Ymax-Ymin)+(1/co)*(Ymax-Ymin) :=
      add_le_add hcontrast (mul_le_mul hw hresidual (abs_nonneg _) (by positivity))
    _ = _ := by ring

/-- If [the overlap constant is positive](hyp:hc), [it is no larger than one
minus itself](hyp:hc1), [the outcome interval has ordered endpoints](hyp:hinterval),
and [the observed outcome lies in that interval](hyp:hz), [the absolute doubly
robust pseudo-outcome formed from the clipped foldwise nuisance estimates is at
most the interval width times one plus the reciprocal overlap constant](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma clipped_pseudo_outcome_bound (fold : Fin L → Finset (Fin n))
    (rawG : FoldRegression (X := X) fold) (rawM : FoldPropensity (X := X) fold)
    (co Ymin Ymax : ℝ) (hc : 0 < co) (hc1 : co ≤ 1-co)
    (hinterval : Ymin ≤ Ymax) (s : Sample X n) (k : Fin L)
    (z : Observation X) (hz : Ymin ≤ z.2.2 ∧ z.2.2 ≤ Ymax) :
    |dr_pseudo_outcome z (clippedRegression fold rawG Ymin Ymax s k)
      (inducedWeight (clippedPropensity fold rawM co s k))| ≤
        (Ymax-Ymin)*(1+1/co) := by
  apply dr_pseudo_outcome_interval_bound _ _ co Ymin Ymax hc _ _ z hz
  · intro x
    exact ⟨le_min (le_max_right _ _) hc1, min_le_right _ _⟩
  · intro a x
    exact ⟨le_min (le_max_right _ _) hinterval, min_le_right _ _⟩

/-- [The difference between the cross-fitted squared losses of a candidate and
a center equals the sample-size-normalized sum over evaluation folds of the
squared candidate-minus-center difference plus twice that difference times the
center-minus-pseudo-outcome residual](goal). -/
lemma crossFitLoss_increment (fold : Fin L → Finset (Fin n))
    (rawG : FoldRegression (X := X) fold) (rawM : FoldPropensity (X := X) fold)
    (co Ymin Ymax : ℝ) (s : Sample X n) (theta center : X → ℝ) :
    crossFitLoss fold rawG rawM co Ymin Ymax s theta -
        crossFitLoss fold rawG rawM co Ymin Ymax s center =
      (n : ℝ)⁻¹ * ∑ k, ∑ i ∈ fold k,
        ((theta (s i).1-center (s i).1)^2 +
          2*(center (s i).1-dr_pseudo_outcome (s i)
            (clippedRegression fold rawG Ymin Ymax s k)
            (inducedWeight (clippedPropensity fold rawM co s k))) *
              (theta (s i).1-center (s i).1)) := by
  classical
  unfold crossFitLoss
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- If [the comparison center has RKHS norm at most the ball radius](hyp:hcenter),
[the sample-size-normalized sum of squared estimator-minus-center differences
plus twice those differences times the center-minus-pseudo-outcome residuals is
nonpositive for the empirical RKHS loss minimizer](goal). -/
lemma rkhsDrChoice_empirical_increment
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ]
    (R : ℝ) (fold : Fin L → Finset (Fin n))
    (rawG : FoldRegression (X := X) fold) (rawM : FoldPropensity (X := X) fold)
    (co Ymin Ymax : ℝ) (T : rkhsDrChoice (H := H) R fold rawG rawM co Ymin Ymax)
    (s : Sample X n) (center : H) (hcenter : ‖center‖ ≤ R) :
    (n : ℝ)⁻¹ * ∑ k, ∑ i ∈ fold k,
      ((T.1 s (s i).1-center (s i).1)^2 +
        2*(center (s i).1-dr_pseudo_outcome (s i)
          (clippedRegression fold rawG Ymin Ymax s k)
          (inducedWeight (clippedPropensity fold rawM co s k))) *
            (T.1 s (s i).1-center (s i).1)) ≤ 0 := by
  rw [← crossFitLoss_increment fold rawG rawM co Ymin Ymax s
    (fun x => T.1 s x) (fun x => center x)]
  exact sub_nonpos.mpr ((T.2.2 s).2 center hcenter)

/-- If [the evaluation folds are balanced](hyp:hfold) and [the sample size is
at least twice the number of folds](hyp:hn), [the fold averages weighted by their
sample shares equal the total sum over evaluation folds divided by the original
sample size](goal). -/
lemma fold_weighted_average (fold : Fin L → Finset (Fin n))
    (hfold : balancedFolds fold) (hn : 2*L ≤ n) (a : Fin L → Fin n → ℝ) :
    (∑ k, ((fold k).card : ℝ)/n *
      (((fold k).card : ℝ)⁻¹ * ∑ i ∈ fold k, a k i)) =
      (n : ℝ)⁻¹ * ∑ k, ∑ i ∈ fold k, a k i := by
  classical
  have hL : 0 < (L : ℝ) := by exact_mod_cast (by have := hfold.1; omega : 0 < L)
  have hnR : 0 < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by have := hfold.1; omega : 0 < L) hfold.2.1)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hc : 0 < ((fold k).card : ℝ) :=
    (div_pos hnR (by positivity : (0 : ℝ) < 2*L)).trans_le
      (balancedFolds_card_lower fold hfold hn k)
  field_simp

/-- Assume [balanced evaluation folds](hyp:hfold), [a sample size at least twice
the number of folds](hyp:hn), and [a comparison center in the RKHS ball](hyp:hcenter).
If [each fold's population increment is at least the squared error minus twice
its absolute bias](hyp:hpop) and [its population-minus-empirical increment is at
most one quarter of the squared error plus the remainder](hyp:hdev), [the
squared error is at most four thirds of the remainder plus eight thirds of the
sample-share-weighted absolute fold biases](goal). -/
lemma rkhsDrChoice_master_of_fold_bounds
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ]
    (R : ℝ) (fold : Fin L → Finset (Fin n))
    (hfold : balancedFolds fold) (hn : 2*L ≤ n)
    (rawG : FoldRegression (X := X) fold) (rawM : FoldPropensity (X := X) fold)
    (co Ymin Ymax : ℝ) (T : rkhsDrChoice (H := H) R fold rawG rawM co Ymin Ymax)
    (s : Sample X n) (center : H) (hcenter : ‖center‖ ≤ R)
    (population bias : Fin L → ℝ) (x err : ℝ)
    (hpop : ∀ k, x^2-2*|bias k| ≤ population k)
    (hdev : ∀ k, population k -
      ((fold k).card : ℝ)⁻¹ * ∑ i ∈ fold k,
        ((T.1 s (s i).1-center (s i).1)^2 +
          2*(center (s i).1-dr_pseudo_outcome (s i)
            (clippedRegression fold rawG Ymin Ymax s k)
            (inducedWeight (clippedPropensity fold rawM co s k))) *
              (T.1 s (s i).1-center (s i).1)) ≤ x^2/4+err) :
    x^2 ≤ (4/3 : ℝ)*err + (8/3 : ℝ)*∑ k, ((fold k).card : ℝ)/n * |bias k| := by
  classical
  let w : Fin L → ℝ := fun k => ((fold k).card : ℝ)/n
  let empirical : Fin L → ℝ := fun k =>
    ((fold k).card : ℝ)⁻¹ * ∑ i ∈ fold k,
      ((T.1 s (s i).1-center (s i).1)^2 +
        2*(center (s i).1-dr_pseudo_outcome (s i)
          (clippedRegression fold rawG Ymin Ymax s k)
          (inducedWeight (clippedPropensity fold rawM co s k))) *
            (T.1 s (s i).1-center (s i).1))
  have hw (k) : 0 ≤ w k := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hsum : ∑ k, w k = 1 := by
    dsimp only [w]
    rw [← Finset.sum_div]
    have hc : ∑ k, ((fold k).card : ℝ) = n := by
      exact_mod_cast balancedFolds_sum_card fold hfold
    rw [hc, div_self (by exact_mod_cast (by have := hfold.1; have := hfold.2.1; omega : n ≠ 0))]
  have hemp : ∑ k, w k * empirical k ≤ 0 := by
    rw [show (∑ k, w k * empirical k) = _ from
      fold_weighted_average fold hfold hn _]
    exact rkhsDrChoice_empirical_increment R fold rawG rawM co Ymin Ymax T s center hcenter
  have hlo : x^2-2*(∑ k, w k*|bias k|) ≤ ∑ k, w k*population k := by
    calc
      _ = ∑ k, w k*(x^2-2*|bias k|) := by
        simp_rw [mul_sub, mul_left_comm (w _) 2]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hpop k) (hw k))
  have hup : (∑ k, w k*population k) ≤ (∑ k, w k*empirical k)+(x^2/4+err) := by
    calc
      _ ≤ ∑ k, w k*(empirical k+(x^2/4+err)) :=
        Finset.sum_le_sum (fun k _ =>
          mul_le_mul_of_nonneg_left (by linarith [hdev k]) (hw k))
      _ = _ := by
        simp only [mul_add]
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
  change x^2 ≤ (4/3 : ℝ)*err+(8/3 : ℝ)*∑ k, w k*|bias k|
  linarith

end
end Papers.CateLrNov22.Prior
