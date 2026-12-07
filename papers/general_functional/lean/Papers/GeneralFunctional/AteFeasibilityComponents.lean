module
public import Papers.GeneralFunctional.Helpers.ATEModel
public import Papers.GeneralFunctional.PairedBumpComponents
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section
open MeasureTheory
open scoped NNReal ENNReal
namespace Papers.GeneralFunctional.AteFeasibilityComponents
variable {X : Type*} [MeasurableSpace X]

/-- Assume [the nonnegative radius `ε`](hyp:ε); [for every `x`, `|f x - g x|` is at most `(ε : ℝ)`](hyp:h). Then [The L2 error between `f` and `g` under the given probability law is at most the nonnegative tolerance `ε`](goal). -/
lemma l2_error_le_of_pointwise_bound (PX : ProbabilityMeasure X)
    (f g : X → ℝ) (ε : ℝ≥0) (h : ∀ x, |f x - g x| ≤ (ε : ℝ)) :
    l2Error (PX : Measure X) f g ≤ (ε : ℝ≥0∞) := by
  unfold l2Error
  calc
    _ ≤ eLpNorm (fun _ : X => (ε : ℝ)) 2 (PX : Measure X) :=
      eLpNorm_mono_ae (Filter.Eventually.of_forall fun x => by
        change |f x - g x| ≤ |(ε : ℝ)|
        exact (h x).trans (le_abs_self (ε : ℝ)))
    _ = _ := by
      rw [eLpNorm_const' (ε : ℝ) (by norm_num) (by norm_num)]
      simp

/-- Assume [the numerical bounds `c ≤ a ∧ a ≤ 1 - c`](hyp:ha); [nonnegativity of `ε`](hyp:hε0); [the numerical bounds `ε ≤ c`](hyp:hε); [the numerical bounds `|δ| ≤ 1`](hyp:hδ); [the numerical bounds `0 ≤ t ∧ t ≤ 1`](hyp:ht). Then [The scalar perturbation remains in the unit interval and differs from its base by at most the error radius](goal).

In notation: `(0 ≤ a + ε * δ * t ∧ a + ε * δ * t ≤ 1) ∧ |a - (a + ε * δ * t)| ≤ ε`. -/
lemma scalar_perturbation_range (a c ε δ t : ℝ)
    (ha : c ≤ a ∧ a ≤ 1 - c) (hε0 : 0 ≤ ε) (hε : ε ≤ c)
    (hδ : |δ| ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) :
    (0 ≤ a + ε * δ * t ∧ a + ε * δ * t ≤ 1) ∧
      |a - (a + ε * δ * t)| ≤ ε := by
  have hb : |ε * δ * t| ≤ ε := by
    rw [abs_mul, abs_mul, abs_of_nonneg hε0, abs_of_nonneg ht.1]
    simpa using mul_le_mul (mul_le_mul_of_nonneg_left hδ hε0) ht.2 ht.1
      (by simpa using hε0 : 0 ≤ ε * 1)
  have hsign := abs_le.mp hb
  refine ⟨⟨by linarith [ha.1, hsign.1], by linarith [ha.2, hsign.2]⟩, ?_⟩
  rw [show a - (a + ε * δ * t) = -(ε * δ * t) by ring, abs_neg]
  exact hb

/-- Assume [measurability of `mhat`](hyp:hmg), and [the measurability requirements `∀ d, Measurable (ghat d)`](hyp:hgg), and [one margin strictly between zero and one half bounding both fitted probabilities and both arm means away from zero and one (`Assumptions.EstimatorMargin mhat ghat c`)](hyp:hb), and [the scalar inputs `εm, εg`](hyp:εm,εg), and [both alternative error radii at most the overlap margin (`Assumptions.AteAlternativeRadiiSmall εm εg c`)](hyp:hs), and [positivity `0 < r`](hyp:hr), and [the measurable paired-cell partition with its prescribed disjointness and coverage (`Definitions.IsPairedPartition B`)](hyp:hB). Then [The literal paired-bump ATE alternative propensity and both arm means are measurable and lie in the closed unit interval, and their three unsquared L2 errors satisfy the stated propensity and arm-specific tolerances](goal).

The literal ATE alternatives remain probability-valued and satisfy all
three unsquared L2 tolerances, including zero tolerances.

The conclusion in notation is `have mg := Definitions.AteAlternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB signs); IsAteNuisancePair mg.1 mg.2 ∧ Assumptions.AteNuisanceEstimationError PX mg.1 mhat mg.2 ghat εm εg`. -/
theorem ate_alternatives_feasible
    (PX : ProbabilityMeasure X) (mhat : X → ℝ) (ghat : Bool → X → ℝ)
    (hmg : Measurable mhat) (hgg : ∀ d, Measurable (ghat d))
    (c : ℝ) (hb : Assumptions.EstimatorMargin mhat ghat c)
    (εm εg : ℝ≥0) (hs : Assumptions.AteAlternativeRadiiSmall εm εg c)
    (r : ℕ) (hr : 0 < r) (B : Fin (2 ^ (r - 1)) × Bool → Set X)
    (hB : Definitions.IsPairedPartition B) (signs : Fin (2 ^ (r - 1)) → Bool) :
    let mg := Definitions.AteAlternatives mhat ghat εm εg
      (Definitions.AtePairedBump r hr B hB signs)
    IsAteNuisancePair mg.1 mg.2 ∧
      Assumptions.AteNuisanceEstimationError PX mg.1 mhat mg.2 ghat εm εg := by
  have hm : 0 < 2 ^ (r - 1) := by positivity
  let Δ := Definitions.AtePairedBump r hr B hB signs
  let mg := Definitions.AteAlternatives mhat ghat εm εg Δ
  have hΔ : Measurable Δ := PairedBumpComponents.bump_measurable hm B hB signs
  have hΔbound (x : X) : |Δ x| ≤ 1 := by
    have hsq := PairedBumpComponents.bump_square_one hm B hB signs x
    change Δ x ^ 2 = 1 at hsq
    nlinarith [sq_abs (Δ x), abs_nonneg (Δ x)]
  have hmr (x : X) : (0 ≤ mg.1 x ∧ mg.1 x ≤ 1) ∧
      |mhat x - mg.1 x| ≤ (εm : ℝ) := by
    simpa [mg, Definitions.AteAlternatives] using scalar_perturbation_range
      (mhat x) c (εm : ℝ) (Δ x) 1 (hb.2.2.1 x) εm.2 hs.1 (hΔbound x) ⟨by norm_num, le_rfl⟩
  have hop (x : X) : 0 ≤ mhat x - (εm : ℝ) * Δ x ∧
      mhat x - (εm : ℝ) * Δ x ≤ 1 := by
    simpa using (scalar_perturbation_range (mhat x) c (εm : ℝ) (-Δ x) 1
      (hb.2.2.1 x) εm.2 hs.1 (by simpa using hΔbound x) ⟨by norm_num, le_rfl⟩).1
  let T : Bool → X → ℝ := fun d x => if d then mhat x - (εm : ℝ) * Δ x
    else 1 - mhat x + (εm : ℝ) * Δ x
  have hT (d : Bool) (x : X) : 0 ≤ T d x ∧ T d x ≤ 1 := by
    have hx := hop x
    cases d <;> simp only [T, Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith
  have hgr (d : Bool) (x : X) : (0 ≤ mg.2 d x ∧ mg.2 d x ≤ 1) ∧
      |ghat d x - mg.2 d x| ≤ (εg : ℝ) := by
    have h := scalar_perturbation_range (ghat d x) c (εg : ℝ) (Δ x) (T d x)
      (hb.2.2.2 d x) εg.2 hs.2 (hΔbound x) (hT d x)
    cases d <;> simpa [mg, Definitions.AteAlternatives, T] using h
  have hmm : Measurable mg.1 := by
    change Measurable (fun x => mhat x + (εm : ℝ) * Δ x)
    fun_prop
  have hgm : ∀ d, Measurable (mg.2 d) := by
    intro d
    cases d <;> simp only [mg, Definitions.AteAlternatives, Bool.false_eq_true, ↓reduceIte]
    all_goals fun_prop
  change IsAteNuisancePair mg.1 mg.2 ∧
    Assumptions.AteNuisanceEstimationError PX mg.1 mhat mg.2 ghat εm εg
  refine ⟨⟨hmm, hgm, fun x => (hmr x).1, fun d x => (hgr d x).1⟩, ?_⟩
  exact ⟨fun d => l2_error_le_of_pointwise_bound PX (ghat d) (mg.2 d) εg
    (fun x => (hgr d x).2),
    l2_error_le_of_pointwise_bound PX mhat mg.1 εm (fun x => (hmr x).2)⟩

end Papers.GeneralFunctional.AteFeasibilityComponents
