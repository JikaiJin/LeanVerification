module
public import Papers.CateLrNov22.Prior.Helpers.PerturbationBounds
public import Causalean.Stat.EmpiricalProcess.Countable.ScalarSigns

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators
/-- [The average of a real function of one fixed coordinate over all N-bit vectors
equals half the sum of its values at true and false](goal). -/
lemma sign_coordinate_average (N : ℕ) (j : Fin N) (f : Bool → ℝ) :
    (∑ lam : Fin N → Bool, f (lam j)) / (2 : ℝ)^N =
      (f true + f false)/2 := by
  classical
  have hlinear (b : Bool) :
      f b = (f true + f false)/2 + (f true - f false)/2 * sign b := by
    cases b <;> simp [sign] <;> ring
  have hzero : (∑ lam : Fin N → Bool, sign (lam j)) = 0 :=
    Causalean.Stat.EmpiricalProcess.Countable.signCoordinate_sum j
  rw [show (∑ lam : Fin N → Bool, f (lam j)) =
      ∑ lam : Fin N → Bool,
        ((f true + f false)/2 + (f true - f false)/2 * sign (lam j)) from
    Finset.sum_congr rfl (fun lam _ => hlinear (lam j))]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hzero]
  simp [Fintype.card_fin, Fintype.card_bool]

/-- If [u has absolute value at most one half everywhere](hyp:hu),
[v has absolute value at most one half everywhere](hyp:hv), and
[δ has absolute value one everywhere](hyp:hdelta), then [the propensity and both
outcome regressions of the perturbed nuisance pair lie between zero and one at
every covariate point](goal). -/
lemma perturbationPair_unit_range {d : ℕ} (u v delta : Cube d → ℝ)
    (hu : ∀ x, |u x| ≤ 1/2) (hv : ∀ x, |v x| ≤ 1/2)
    (hdelta : ∀ x, |delta x| = 1) (x : Cube d) :
    (perturbationPair u v delta).1 x ∈ Set.Icc 0 1 ∧
      ∀ a, (perturbationPair u v delta).2 a x ∈ Set.Icc 0 1 := by
  have hdev := perturbationPair_deviations u v delta hu hdelta x
  constructor
  · have hx := abs_le.mp (hdev.1.le.trans (hu x))
    constructor <;> linarith
  · intro a
    have hx := abs_le.mp ((hdev.2 a).trans (hv x))
    constructor <;> linarith

/-- If [p lies between zero and one](hyp:hp), then [the Bernoulli mass assigned
to either Boolean outcome is nonnegative](goal). -/
lemma bitMass_nonneg (p : ℝ) (hp : p ∈ Set.Icc 0 1) (a : Bool) :
    0 ≤ bitMass p a := by
  cases a
  · exact sub_nonneg.mpr hp.2
  · exact hp.1

/-- In [positive dimension](hyp:hd), for [a population norm exponent](hyp:r),
[positive overlap](hyp:hc) [below one quarter](hyp:hc1), and
[perturbations satisfying the Lr lower-bound constraints](hyp:h), take
[at least one partition cell](hyp:hN) and [an equal-mass partition](hyp:hpartition).
If [each conditional treatment-outcome mass in the capped construction equals the
product of its treatment and outcome Bernoulli masses without probability clipping](hyp:hkernel),
then [averaging its conditional probability of any treatment-outcome pair over all
cell sign vectors gives one quarter at every covariate point](goal). -/
theorem lambda_avg_1 {d : ℕ} (hd : 1 ≤ d) (r : ℝ≥0∞) (c eg em : ℝ)
    (hc : 0 < c) (hc1 : c < 1/4) (u v : Cube d → ℝ)
    (h : assumption_lr_lower_constraints r c eg em u v) (N : ℕ) (hN : 1 ≤ N) (cellOf : Cube d → Fin N)
    (hpartition : equalMassPartition N cellOf)
    (hkernel : assumption_pin_11 c u v N hd hN cellOf hpartition) :
    ∀ (x : Cube d) (a y : Bool),
      (∑ lam : Fin N → Bool,
        binaryMeasure (cate_main_construction c u v N hd hN cellOf hpartition lam) x {(a,y)}) /
        (2 : ℝ≥0∞)^N = 1/4 := by
  classical
  intro x a y
  let U := capped (c/4) u
  let V := capped (c/8) v
  let f : Bool → ℝ := fun b =>
    bitMass (1/2 + U x * sign b) a *
      bitMass (1/2 + (1/2 + (if a then -1 else 1)*U x*sign b)*V x*sign b) y
  have htwo : (f true + f false)/2 = 1/4 := by
    cases a <;> cases y <;> simp [f, bitMass, sign] <;> ring
  have havg : (∑ lam : Fin N → Bool, f (lam (cellOf x))) / (2 : ℝ)^N = 1/4 :=
    (sign_coordinate_average N (cellOf x) f).trans htwo
  have hnonneg (lam : Fin N → Bool) : 0 ≤ f (lam (cellOf x)) := by
    have hrange := perturbationPair_unit_range U V (partitionSign cellOf lam)
      (fun x => by have h := capped_bounds (c/4) (by positivity) u x; dsimp [U]; linarith)
      (fun x => by have h := capped_bounds (c/8) (by positivity) v x; dsimp [V]; linarith)
      (partitionSign_abs cellOf lam) x
    exact mul_nonneg (bitMass_nonneg _ hrange.1 a) (bitMass_nonneg _ (hrange.2 a) y)
  have hmass (lam : Fin N → Bool) :
      binaryMeasure (cate_main_construction c u v N hd hN cellOf hpartition lam) x {(a,y)} =
        ENNReal.ofReal (f (lam (cellOf x))) := by
    exact hkernel lam x a y
  simp_rw [hmass]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun lam _ => hnonneg lam)]
  have hpow : ENNReal.ofReal ((2 : ℝ)^N) = (2 : ℝ≥0∞)^N := by simp
  rw [← hpow, ← ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < 2^N), havg]
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

end Papers.CateLrNov22.Prior
