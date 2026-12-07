module
public import Papers.CateLrNov22.Prior.Helpers.Experiments

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal

/-- For [a cell assignment on the cube](hyp:cellOf), [a Boolean sign choice for
each cell](hyp:lam), and [any cube point](hyp:x), [the absolute value of the
assigned partition sign is one](goal). -/
lemma partitionSign_abs {d N : ℕ} (cellOf : Cube d → Fin N)
    (lam : Fin N → Bool) (x : Cube d) : |partitionSign cellOf lam x| = 1 := by
  unfold partitionSign sign
  cases lam (cellOf x) <;> norm_num

/-- If [a cell assignment](hyp:cellOf) [is measurable](hyp:hcell), then for
[any Boolean sign choice on the cells](hyp:lam), [the resulting partition sign
function is measurable](goal). -/
@[fun_prop] lemma measurable_partitionSign {d N : ℕ} (cellOf : Cube d → Fin N)
    (hcell : Measurable cellOf) (lam : Fin N → Bool) :
    Measurable (partitionSign cellOf lam) := by
  unfold partitionSign
  fun_prop

/-- For [propensity and outcome perturbations](hyp:u,v) and [a sign function](hyp:delta),
suppose [the propensity perturbation has absolute value at most one half
everywhere](hyp:hu) and [the sign function has absolute value one everywhere](hyp:hdelta).
At [any cube point](hyp:x), [the constructed propensity deviates from one half
by exactly the absolute propensity perturbation, and each constructed outcome
regression deviates from one half by at most the absolute outcome perturbation](goal). -/
lemma perturbationPair_deviations {d : ℕ} (u v delta : Cube d → ℝ)
    (hu : ∀ x, |u x| ≤ 1/2) (hdelta : ∀ x, |delta x| = 1) (x : Cube d) :
    |(perturbationPair u v delta).1 x - 1/2| = |u x| ∧
    ∀ a, |(perturbationPair u v delta).2 a x - 1/2| ≤ |v x| := by
  constructor
  · simp [perturbationPair, abs_mul, hdelta x]
  · intro a
    have hcoef : |(1/2 : ℝ) + (if a then -1 else 1)*u x*delta x| ≤ 1 := by
      calc
        _ ≤ |(1/2 : ℝ)| + |(if a then (-1 : ℝ) else 1)*u x*delta x| :=
          abs_add_le _ _
        _ = 1/2 + |u x| := by cases a <;> simp [abs_mul, hdelta x]
        _ ≤ 1 := by linarith [hu x]
    simpa [perturbationPair, abs_mul, hdelta x] using
      mul_le_mul_of_nonneg_right hcoef (abs_nonneg (v x))

/-- In [dimension at least one](hyp:hd), fix [a nuisance norm exponent](hyp:r),
[a margin c](hyp:c) that [is positive](hyp:hc) and [less than one quarter](hyp:hc1),
and [outcome and propensity radii](hyp:eg,em) that [are nonnegative](hyp:heg,hem).
Let [the propensity and outcome perturbations](hyp:u,v) [satisfy the lower-bound
constraints: exponent at least two, measurability, Lr norms at most half the
respective radii, and essential suprema at most c/4 and c/8](hyp:h).
For [a cell count](hyp:N) [of at least one](hyp:hN) and [a cell assignment](hyp:cellOf)
[forming an equal-mass partition](hyp:hpartition), [every Boolean cell-sign
choice yields a nuisance pair in the local set around the constant one-half
pair whose induced CATE equals the main lower-bound construction](goal). -/
lemma nuisance_radius_1 {d : ℕ} (hd : 1 ≤ d) (r : ℝ≥0∞) (c eg em : ℝ)
    (hc : 0 < c) (hc1 : c < 1/4) (heg : 0 ≤ eg) (hem : 0 ≤ em)
    (u v : Cube d → ℝ) (h : assumption_lr_lower_constraints r c eg em u v)
    (N : ℕ) (hN : 1 ≤ N) (cellOf : Cube d → Fin N)
    (hpartition : equalMassPartition N cellOf) : ∀ lam : Fin N → Bool,
    ∃ z : local_set_2 r c eg em (constantPair (Cube d)),
      z.pair.1 = cate_main_construction c u v N hd hN cellOf hpartition lam := by
  classical
  intro lam
  rcases h with ⟨hr, hu, hv, hur, huinf, hvr, hvinf⟩
  let U := capped (c/4) u
  let V := capped (c/8) v
  let delta := partitionSign cellOf lam
  let z := perturbationPair U V delta
  have hU : Measurable U := by fun_prop
  have hV : Measurable V := by fun_prop
  have hdelta : Measurable delta := by
    exact measurable_partitionSign cellOf hpartition.1 lam
  have hUcap : ∀ x, |U x| ≤ c/4 := capped_bounds _ (by positivity) u
  have hVcap : ∀ x, |V x| ≤ c/8 := capped_bounds _ (by positivity) v
  have hdev := perturbationPair_deviations U V delta
    (fun x => by linarith [hUcap x]) (partitionSign_abs cellOf lam)
  have hUr : normBound (cubeMeasure d) r U (em/2) := by
    unfold normBound
    rw [capped_eLpNorm _ _ (by positivity) u huinf]
    exact hur
  have hVr : normBound (cubeMeasure d) r V (eg/2) := by
    unfold normBound
    rw [capped_eLpNorm _ _ (by positivity) v hvinf]
    exact hvr
  have hmeas : measurablePair z := by
    constructor
    · dsimp [z, perturbationPair]
      fun_prop
    · intro a
      dsimp [z, perturbationPair]
      fun_prop
  have hgr : ∀ a, normBound (cubeMeasure d) r
      (fun x => z.2 a x - (constantPair (Cube d)).2 a x) eg := by
    intro a
    apply le_trans (eLpNorm_mono (g := V) (fun x => ?_))
      (hVr.trans (ENNReal.ofReal_le_ofReal (by linarith)))
    simpa only [Real.norm_eq_abs, constantPair, z] using (hdev x).2 a
  have hmr : normBound (cubeMeasure d) r
      (fun x => z.1 x - (constantPair (Cube d)).1 x) em := by
    apply le_trans (eLpNorm_mono (g := U) (fun x => ?_))
      (hUr.trans (ENNReal.ofReal_le_ofReal (by linarith)))
    simpa only [Real.norm_eq_abs, constantPair, z] using (hdev x).1.le
  have hmarg : ∀ x, c ≤ z.1 x ∧ z.1 x ≤ 1-c := by
    intro x
    have hx := abs_le.mp ((hdev x).1.le.trans (hUcap x))
    constructor <;> dsimp [z] <;> linarith
  have hgarg : ∀ a x, c ≤ z.2 a x ∧ z.2 a x ≤ 1-c := by
    intro a x
    have hx := abs_le.mp (((hdev x).2 a).trans (hVcap x))
    constructor <;> dsimp [z] <;> linarith
  refine ⟨⟨⟨z, ?_⟩⟩, rfl⟩
  exact ⟨lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 2) hr,
    hc, hc1, heg, hem, hmeas, hgr, hmr,
    Filter.Eventually.of_forall hmarg, fun a => Filter.Eventually.of_forall (hgarg a)⟩
end Papers.CateLrNov22.Prior
