module
public import Papers.GeneralFunctional.AteLowerComponents
/-!
# One-arm ATE lower bounds

Supporting proofs for the known-baseline remark in sections/main/main_result.tex:149–153.
The control response stays fixed in every alternative, and full-sample densities may vanish.
-/

public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators
namespace Papers.GeneralFunctional.AteOneArmComponents

/-- Assume [the function `m` of type `X → ℝ`](hyp:m); [the function `g` of type `Bool → X → ℝ`](hyp:g); [the nonnegative radiuss `εm εg`](hyp:εm,εg); [the function `Δ` of type `X → ℝ`](hyp:Δ). Then [Perturb the propensity and treated response while keeping the control response fixed](goal). -/
def alternatives {X : Type*} (m : X → ℝ) (g : Bool → X → ℝ)
    (εm εg : ℝ≥0) (Δ : X → ℝ) : (X → ℝ) × (Bool → X → ℝ) :=
  (fun x => m x + (εm : ℝ) * Δ x,
    fun d x => if d then g true x + (εg : ℝ) * Δ x * (m x - (εm : ℝ) * Δ x) else g false x)

/-- Assume [`m` is measurable](hyp:hmeas); [for every `d`, `(g d)` is measurable](hyp:hgmeas); [`c` is positive](hyp:hc); [for every `x`, `c` is at most `m x` and `m x` is at most `1 - c`](hyp:hm); [for every `x`, `c` is at most `g true x` and `g true x` is at most `1 - c`](hyp:hg); [for every `x`, `g false x` is nonnegative and `g false x` is at most `1`](hyp:hcontrol). Then [Propensity and treated margins, together with the control range, define a valid Bernoulli model](goal). -/
lemma baseline_valid {X : Type*} [MeasurableSpace X] (m : X → ℝ) (g : Bool → X → ℝ)
    (hmeas : Measurable m) (hgmeas : ∀ d, Measurable (g d)) (c : ℝ) (hc : 0 < c)
    (hm : ∀ x, c ≤ m x ∧ m x ≤ 1 - c)
    (hg : ∀ x, c ≤ g true x ∧ g true x ≤ 1 - c)
    (hcontrol : ∀ x, 0 ≤ g false x ∧ g false x ≤ 1) : IsAteNuisancePair m g := by
  refine ⟨hmeas, hgmeas, ?_, ?_⟩
  · intro x
    constructor <;> linarith [(hm x).1, (hm x).2]
  · intro d x
    cases d
    · exact hcontrol x
    · constructor <;> linarith [(hg x).1, (hg x).2]

/-- Assume [measurability and unit-interval ranges of the Bernoulli propensity and outcome means (`IsAteNuisancePair m g`)](hyp:hbase); [the quantified bounds `∀ (x : X), c ≤ m x ∧ m x ≤ 1 - c`](hyp:hm); [the quantified bounds `∀ (x : X), c ≤ g true x ∧ g true x ≤ 1 - c`](hyp:hg); [the nonnegative real parameter `εm`](hyp:εm,εg); [both nuisance radii being at most the overlap constant (`Assumptions.Pin7 εm εg c`)](hyp:hs); [positivity of `r`](hyp:hr); [measurable, pairwise disjoint paired cells covering the covariate space (`Definitions.IsPairedPartition B`)](hyp:hB). Then [The one-arm alternatives remain valid and satisfy both original nuisance error bounds, including zero radii](goal).

In notation: `have mg := AteOneArmComponents.alternatives m g εm εg (Definitions.AtePairedBump r hr B hB signs); IsAteNuisancePair mg.1 mg.2 ∧ Assumptions.AteNuisanceEstimationError PX mg.1 m mg.2 g εm εg`. -/
lemma alternatives_feasible {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (m : X → ℝ) (g : Bool → X → ℝ)
    (hbase : IsAteNuisancePair m g) (c : ℝ)
    (hm : ∀ x, c ≤ m x ∧ m x ≤ 1 - c)
    (hg : ∀ x, c ≤ g true x ∧ g true x ≤ 1 - c)
    (εm εg : ℝ≥0) (hs : Assumptions.Pin7 εm εg c)
    (r : ℕ) (hr : 0 < r) (B : Fin (2 ^ (r - 1)) × Bool → Set X)
    (hB : Definitions.IsPairedPartition B) (signs : Fin (2 ^ (r - 1)) → Bool) :
    let mg := alternatives m g εm εg (Definitions.AtePairedBump r hr B hB signs)
    IsAteNuisancePair mg.1 mg.2 ∧ Assumptions.AteNuisanceEstimationError PX mg.1 m mg.2 g εm εg := by
  have hcount : 0 < 2 ^ (r - 1) := by positivity
  let Δ := Definitions.AtePairedBump r hr B hB signs
  let mg := alternatives m g εm εg Δ
  have hΔ : Measurable Δ := PairedBumpComponents.bump_measurable hcount B hB signs
  have hΔbound (x : X) : |Δ x| ≤ 1 := by
    have hsq := PairedBumpComponents.bump_square_one hcount B hB signs x
    change Δ x ^ 2 = 1 at hsq
    nlinarith [sq_abs (Δ x), abs_nonneg (Δ x)]
  have hmr (x : X) : (0 ≤ mg.1 x ∧ mg.1 x ≤ 1) ∧ |m x - mg.1 x| ≤ (εm : ℝ) := by
    simpa [mg, alternatives] using AteFeasibilityComponents.scalar_perturbation_range
      (m x) c (εm : ℝ) (Δ x) 1 (hm x) εm.2 hs.1 (hΔbound x) ⟨by norm_num, le_rfl⟩
  have hop (x : X) : 0 ≤ m x - (εm : ℝ) * Δ x ∧ m x - (εm : ℝ) * Δ x ≤ 1 := by
    simpa using (AteFeasibilityComponents.scalar_perturbation_range (m x) c (εm : ℝ) (-Δ x) 1
      (hm x) εm.2 hs.1 (by simpa using hΔbound x) ⟨by norm_num, le_rfl⟩).1
  have hgr (d : Bool) (x : X) : (0 ≤ mg.2 d x ∧ mg.2 d x ≤ 1) ∧
      |g d x - mg.2 d x| ≤ (εg : ℝ) := by
    cases d
    · exact ⟨hbase.2.2.2 false x, by simp [mg, alternatives]⟩
    · simpa [mg, alternatives] using AteFeasibilityComponents.scalar_perturbation_range
        (g true x) c (εg : ℝ) (Δ x) (m x - (εm : ℝ) * Δ x)
        (hg x) εg.2 hs.2 (hΔbound x) (hop x)
  have hmMeas := hbase.1
  have hgMeas := hbase.2.1
  have hmm : Measurable mg.1 := by
    change Measurable (fun x => m x + (εm : ℝ) * Δ x)
    fun_prop
  have hgm : ∀ d, Measurable (mg.2 d) := by
    intro d
    cases d <;> simp only [mg, alternatives, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  exact ⟨⟨hmm, hgm, fun x => (hmr x).1, fun d x => (hgr d x).1⟩,
    fun d => AteFeasibilityComponents.l2_error_le_of_pointwise_bound PX (g d) (mg.2 d) εg
      (fun x => (hgr d x).2),
    AteFeasibilityComponents.l2_error_le_of_pointwise_bound PX m mg.1 εm (fun x => (hmr x).2)⟩

/-- With [the nonnegative parameter `εm, εg`](hyp:εm,εg); [strict positivity of `r`](hyp:hr); [measurability, pairwise disjointness and full coverage of the paired cells for `B`](hyp:hB), [Averaging the actual one-arm observation densities over the uniform signs recovers the baseline density](goal). -/
lemma mixture_centered {X : Type*} [MeasurableSpace X]
    (m : X → ℝ) (g : Bool → X → ℝ) (εm εg : ℝ≥0) (r : ℕ) (hr : 0 < r)
    (B : Fin (2 ^ (r - 1)) × Bool → Set X) (hB : Definitions.IsPairedPartition B)
    (o : (X × Bool) × Bool) :
    ateBinaryDensity m g o = ∫ signs, ateBinaryDensity
      (alternatives m g εm εg (Definitions.AtePairedBump r hr B hB signs)).1
      (alternatives m g εm εg (Definitions.AtePairedBump r hr B hB signs)).2 o
      ∂Definitions.AteMixingMeasure r hr := by
  classical
  let e : (Fin (2 ^ (r - 1)) → Bool) ≃ (Fin (2 ^ (r - 1)) → Bool) :=
    { toFun := fun a i => !(a i), invFun := fun a i => !(a i),
      left_inv := fun a => by funext i; simp, right_inv := fun a => by funext i; simp }
  have hflip (a : Fin (2 ^ (r - 1)) → Bool) (x : X) :
      Definitions.AtePairedBump r hr B hB (e a) x = -Definitions.AtePairedBump r hr B hB a x := by
    unfold Definitions.AtePairedBump
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases ha : a i <;> simp [e, ha]
  unfold Definitions.AteMixingMeasure
  symm
  apply UniformSymmetryComponents.uniform_integral_of_central_symmetry e
  intro a
  simp only [alternatives, hflip, ateBinaryDensity]
  cases hd : o.1.2 <;> cases hy : o.2 <;> simp <;> ring

/-- With [the nonnegative parameter `εm, εg`](hyp:εm,εg); [strict positivity of `r`](hyp:hr); [measurability, pairwise disjointness and full coverage of the paired cells for `B`](hyp:hB); [the equality `a j = b j`](hyp:hab); [membership of `o.1.1` in `B (j, false) ∪ B (j, true)`](hyp:ho), [Within each paired cell, the actual observation density depends only on its own sign coordinate](goal). -/
lemma alternatives_local {X : Type*} [MeasurableSpace X]
    (m : X → ℝ) (g : Bool → X → ℝ) (εm εg : ℝ≥0) (r : ℕ) (hr : 0 < r)
    (B : Fin (2 ^ (r - 1)) × Bool → Set X) (hB : Definitions.IsPairedPartition B)
    (a b : Fin (2 ^ (r - 1)) → Bool) (j : Fin (2 ^ (r - 1))) (hab : a j = b j)
    (o : (X × Bool) × Bool) (ho : o.1.1 ∈ B (j, false) ∪ B (j, true)) :
    ateBinaryDensity (alternatives m g εm εg (Definitions.AtePairedBump r hr B hB a)).1
      (alternatives m g εm εg (Definitions.AtePairedBump r hr B hB a)).2 o =
    ateBinaryDensity (alternatives m g εm εg (Definitions.AtePairedBump r hr B hB b)).1
      (alternatives m g εm εg (Definitions.AtePairedBump r hr B hB b)).2 o := by
  have hΔ := AteHellingerFoundations.bump_local_on_pair r hr B hB a b j hab o.1.1 ho
  simp only [ateBinaryDensity, alternatives, hΔ]

/-- Assume [the scalar inputs `εm, εg`](hyp:εm,εg), and [positivity `0 < r`](hyp:hr), and [the measurable paired-cell partition with its prescribed disjointness and coverage (`Definitions.IsPairedPartition B`)](hyp:hB), and [the family of admissible ATE nuisance pairs `∀ a, IsAteNuisancePair (alternatives m g εm εg (Definitions.AtePairedBump r hr B hB a)).1 (alternatives m g εm εg (Definitions.AtePairedBump r hr B hB a)).2`](hyp:hv). Then [The finite sign family of actual one-arm observation densities is jointly measurable](goal).

The conclusion in notation is `Measurable fun ax => ateBinaryDensity (AteOneArmComponents.alternatives m g εm εg (Definitions.AtePairedBump r hr B hB ax.1)).1 (AteOneArmComponents.alternatives m g εm εg (Definitions.AtePairedBump r hr B hB ax.1)).2 ax.2`. -/
lemma alternatives_joint_measurable {X : Type*} [MeasurableSpace X]
    (m : X → ℝ) (g : Bool → X → ℝ) (εm εg : ℝ≥0) (r : ℕ) (hr : 0 < r)
    (B : Fin (2 ^ (r - 1)) × Bool → Set X) (hB : Definitions.IsPairedPartition B)
    (hv : ∀ a, IsAteNuisancePair
      (alternatives m g εm εg (Definitions.AtePairedBump r hr B hB a)).1
      (alternatives m g εm εg (Definitions.AtePairedBump r hr B hB a)).2) :
    Measurable (fun ax : (Fin (2 ^ (r - 1)) → Bool) × ((X × Bool) × Bool) =>
      ateBinaryDensity (alternatives m g εm εg (Definitions.AtePairedBump r hr B hB ax.1)).1
        (alternatives m g εm εg (Definitions.AtePairedBump r hr B hB ax.1)).2 ax.2) := by
  exact measurable_from_prod_countable_right fun a =>
    AteHellingerFoundations.binary_density_measurable _ _ (hv a).1 (hv a).2.1

/-- Assume [`p` is positive](hyp:hp); [`b` is nonnegative](hyp:hb). Then [A shared nonnegative response factor scales the extended divergence, including a zero factor](goal). -/
lemma extended_divergence_scale (p q b : ℝ) (hp : 0 < p) (hb : 0 ≤ b) :
    extendedChiSquareIntegrand (p * b) (q * b) = ENNReal.ofReal b * extendedChiSquareIntegrand p q := by
  by_cases hz : b = 0
  · simp [hz, extendedChiSquareIntegrand]
  · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hz)
    rw [extendedChiSquareIntegrand, if_neg (ne_of_gt (mul_pos hp hbpos)),
      extendedChiSquareIntegrand, if_neg (ne_of_gt hp), ← ENNReal.ofReal_mul hb]
    congr 1
    field_simp

/-- Assume [measurability and unit-interval ranges of the Bernoulli propensity and outcome means (`IsAteNuisancePair m g`)](hyp:hbase); [the numerical bounds `0 < c ∧ c < 1 / 2`](hyp:hc); [the quantified bounds `∀ (x : X), c ≤ m x ∧ m x ≤ 1 - c`](hyp:hm); [the quantified bounds `∀ (x : X), c ≤ g true x ∧ g true x ≤ 1 - c`](hyp:hg); [the nonnegative error-radius parameters `εm, εg`](hyp:εm,εg); [measurability and unit-interval ranges of the Bernoulli propensity and outcome means (`IsAteNuisancePair (AteOneArmComponents.alternatives m g εm εg Δ).1 (AteOneArmComponents.alternatives m g εm εg Δ).2`)](hyp:hv). Then [The actual one-arm density divergence is bounded without a positive control-response margin](goal).

In notation: `extendedChiSquareIntegrand (ateBinaryDensity m g o) (ateBinaryDensity (AteOneArmComponents.alternatives m g εm εg Δ).1 (AteOneArmComponents.alternatives m g εm εg Δ).2 o) ≤ ENNReal.ofReal (c⁻¹ ^ 2)`. -/
lemma density_divergence_bound {X : Type*} [MeasurableSpace X]
    (m : X → ℝ) (g : Bool → X → ℝ) (hbase : IsAteNuisancePair m g)
    (c : ℝ) (hc : 0 < c ∧ c < 1 / 2) (hm : ∀ x, c ≤ m x ∧ m x ≤ 1 - c)
    (hg : ∀ x, c ≤ g true x ∧ g true x ≤ 1 - c)
    (εm εg : ℝ≥0) (Δ : X → ℝ)
    (hv : IsAteNuisancePair (alternatives m g εm εg Δ).1 (alternatives m g εm εg Δ).2)
    (o : (X × Bool) × Bool) :
    extendedChiSquareIntegrand (ateBinaryDensity m g o)
      (ateBinaryDensity (alternatives m g εm εg Δ).1 (alternatives m g εm εg Δ).2 o) ≤
      ENNReal.ofReal (c⁻¹ ^ 2) := by
  rcases o with ⟨⟨x, d⟩, y⟩
  cases d
  · let b : ℝ := if y then g false x else 1 - g false x
    have hb : 0 ≤ b ∧ b ≤ 1 := by
      cases y <;> simp only [b, Bool.false_eq_true, ↓reduceIte] <;>
        constructor <;> linarith [(hbase.2.2.2 false x).1, (hbase.2.2.2 false x).2]
    have hp : 0 < 1 - m x := hc.1.trans_le (by linarith [(hm x).2])
    have hc2 : c ^ 2 ≤ 1 - m x := by
      nlinarith [mul_pos hc.1 (show 0 < 1 - c by linarith [hc.2]), (hm x).2]
    have hD := AteHellingerFoundations.extended_divergence_point_bound
      (1 - m x) (1 - (alternatives m g εm εg Δ).1 x) c hc.1 hc2
      (by linarith [(hbase.2.2.1 x).1])
      ⟨by linarith [(hv.2.2.1 x).2], by linarith [(hv.2.2.1 x).1]⟩
    change extendedChiSquareIntegrand ((1 - m x) * b)
      ((1 - (alternatives m g εm εg Δ).1 x) * b) ≤ _
    rw [extended_divergence_scale _ _ b hp hb.1]
    calc
      _ ≤ ENNReal.ofReal b * ENNReal.ofReal (c⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_left hD bot_le
      _ ≤ 1 * ENNReal.ofReal (c⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hb.2) bot_le
      _ = _ := one_mul _
  · exact AteHellingerFoundations.extended_divergence_point_bound _ _ c hc.1
      (AteParametricComponents.true_density_lower m g c hc.1 (fun x => (hm x).1) hg x y)
      (AteHellingerFoundations.binary_density_range m g hbase.2.2.1 hbase.2.2.2 _).2
      (AteHellingerFoundations.binary_density_range _ _ hv.2.2.1 hv.2.2.2 _)

/-- Assume [measurability of the propensity and both arm means and their pointwise values in the closed unit interval (`IsAteNuisancePair m g`)](hyp:hbase), and [positivity `0 < c ∧ c < 1 / 2`](hyp:hc), and [the quantified bounds and implications `∀ x, c ≤ m x ∧ m x ≤ 1 - c`](hyp:hm), and [the quantified bounds and implications `∀ x, c ≤ g true x ∧ g true x ≤ 1 - c`](hyp:hg), and [the scalar inputs `εm, εg`](hyp:εm,εg), and [measurability of the propensity and both arm means and their pointwise values in the closed unit interval (`IsAteNuisancePair (alternatives m g εm εg Δ).1 (alternatives m g εm εg Δ).2`)](hyp:hv). Then [Each actual alternative vanishes wherever the baseline observation density vanishes](goal).

The conclusion in notation is `ateBinaryDensity (AteOneArmComponents.alternatives m g εm εg Δ).1 (AteOneArmComponents.alternatives m g εm εg Δ).2 o = 0`. -/
lemma density_zero_support {X : Type*} [MeasurableSpace X]
    (m : X → ℝ) (g : Bool → X → ℝ) (hbase : IsAteNuisancePair m g)
    (c : ℝ) (hc : 0 < c ∧ c < 1 / 2) (hm : ∀ x, c ≤ m x ∧ m x ≤ 1 - c)
    (hg : ∀ x, c ≤ g true x ∧ g true x ≤ 1 - c)
    (εm εg : ℝ≥0) (Δ : X → ℝ)
    (hv : IsAteNuisancePair (alternatives m g εm εg Δ).1 (alternatives m g εm εg Δ).2)
    (o : (X × Bool) × Bool) :
    ateBinaryDensity m g o = 0 →
      ateBinaryDensity (alternatives m g εm εg Δ).1 (alternatives m g εm εg Δ).2 o = 0 := by
  intro hp
  by_contra hq
  have hd := density_divergence_bound m g hbase c hc hm hg εm εg Δ hv o
  simp [extendedChiSquareIntegrand, hp, hq] at hd

/-- Assume [measurability and unit-interval ranges of the Bernoulli propensity and outcome means (`IsAteNuisancePair m g`)](hyp:hbase); [the nonnegative real parameter `εm`](hyp:εm,εg); [positivity of `r`](hyp:hr); [measurable, pairwise disjoint paired cells covering the covariate space (`Definitions.IsPairedPartition B`)](hyp:hB); [the balanced selected ATE partition (`Assumptions.AteSelectedPartition (↑PX) m r B`)](hyp:hpartition). Then [The actual target decreases by one product of nuisance radii under the two balanced partition weights](goal).

In notation: `Definitions.AteAlternativeTarget PX (AteOneArmComponents.alternatives m g εm εg (Definitions.AtePairedBump r hr B hB signs)).2 = Definitions.AteAlternativeTarget PX g - ↑εm * ↑εg`. -/
lemma separation_actual {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (m : X → ℝ) (g : Bool → X → ℝ)
    (hbase : IsAteNuisancePair m g) (εm εg : ℝ≥0) (r : ℕ) (hr : 0 < r)
    (B : Fin (2 ^ (r - 1)) × Bool → Set X) (hB : Definitions.IsPairedPartition B)
    (hpartition : Assumptions.AteSelectedPartition (PX : Measure X) m r B)
    (signs : Fin (2 ^ (r - 1)) → Bool) :
    Definitions.AteAlternativeTarget PX
      (alternatives m g εm εg (Definitions.AtePairedBump r hr B hB signs)).2 =
      Definitions.AteAlternativeTarget PX g - (εm : ℝ) * (εg : ℝ) := by
  have hk : 0 < 2 ^ (r - 1) := by positivity
  let Δ := Definitions.AtePairedBump r hr B hB signs
  have hsquare (x : X) : Δ x ^ 2 = 1 :=
    PairedBumpComponents.bump_square_one hk B hB signs x
  have hw1 := hpartition.2.2.2 (fun _ : X => (1 : ℝ)) (by simp)
  have hw2 := hpartition.2.2.2 (fun x => 2 * m x - 1) (by simp)
  have hcent1 := PairedBumpComponents.weighted_bump_integrable_centered (PX : Measure X)
    hk B hB signs (fun _ => (1 : ℝ)) hw1.1
    (fun i => (hw1.2 (i, true)).trans (hw1.2 (i, false)).symm)
  have hcent2 := PairedBumpComponents.weighted_bump_integrable_centered (PX : Measure X)
    hk B hB signs (fun x => 2 * m x - 1) hw2.1
    (fun i => (hw2.2 (i, true)).trans (hw2.2 (i, false)).symm)
  change Integrable (fun x => Δ x * 1) (PX : Measure X) ∧
    (∫ x, Δ x * 1 ∂(PX : Measure X)) = 0 at hcent1
  change Integrable (fun x => Δ x * (2 * m x - 1)) (PX : Measure X) ∧
    (∫ x, Δ x * (2 * m x - 1) ∂(PX : Measure X)) = 0 at hcent2
  have hIΔ : Integrable Δ (PX : Measure X) := by simpa only [mul_one] using hcent1.1
  have hZΔ : (∫ x, Δ x ∂(PX : Measure X)) = 0 := by simpa only [mul_one] using hcent1.2
  have hmEq : (fun x => Δ x * m x) = (fun x => (Δ x * (2 * m x - 1) + Δ x) / 2) := by
    funext x; ring
  have hIm : Integrable (fun x => Δ x * m x) (PX : Measure X) := by
    rw [hmEq]
    exact (hcent2.1.add hIΔ).div_const 2
  have hZm : (∫ x, Δ x * m x ∂(PX : Measure X)) = 0 := by
    rw [hmEq, integral_div, integral_add hcent2.1 hIΔ, hcent2.2, hZΔ]
    norm_num
  have hi : Integrable (fun x => g true x - g false x) (PX : Measure X) := by
    apply (integrable_const (1 : ℝ)).mono'
      ((hbase.2.1 true).sub (hbase.2.1 false)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      change |g true x - g false x| ≤ 1
      exact abs_le.mpr ⟨by linarith [(hbase.2.2.2 true x).1, (hbase.2.2.2 false x).2],
        by linarith [(hbase.2.2.2 true x).2, (hbase.2.2.2 false x).1]⟩
  have heq : (fun x => (alternatives m g εm εg Δ).2 true x -
      (alternatives m g εm εg Δ).2 false x) =
      (fun x => (g true x - g false x) + (εg : ℝ) * (Δ x * m x) - (εm : ℝ) * (εg : ℝ)) := by
    funext x
    simp only [alternatives, Bool.false_eq_true, ↓reduceIte]
    have hh : (εm : ℝ) * (εg : ℝ) * Δ x ^ 2 = (εm : ℝ) * (εg : ℝ) := by rw [hsquare x, mul_one]
    nlinarith [hh]
  unfold Definitions.AteAlternativeTarget
  change (∫ x, (alternatives m g εm εg Δ).2 true x -
    (alternatives m g εm εg Δ).2 false x ∂(PX : Measure X)) = _
  rw [heq]
  have hiadd : Integrable (fun x => (g true x - g false x) + (εg : ℝ) * (Δ x * m x)) (PX : Measure X) := hi.add (hIm.const_mul _)
  rw [integral_sub hiadd (integrable_const _), integral_add hi (hIm.const_mul _), integral_const_mul, hZm]
  simp

/-- With [measurable propensity and arm regressions taking values between zero and one, without an added overlap margin for `m g`](hyp:hbase); [strict positivity of `c` and the strict bound `c < 1 / 2`](hyp:hc); [for every `(x : X)`, the bound `c ≤ m x` and the bound `m x ≤ 1 - c`](hyp:hm); [for every `(x : X)`, the bound `c ≤ g true x` and the bound `g true x ≤ 1 - c`](hyp:hg); [the nonnegative parameter `εm, εg`](hyp:εm,εg); [measurable propensity and arm regressions taking values between zero and one, without an added overlap margin for `(AteOneArmComponents.alternatives m g εm εg Δ).1 (AteOneArmComponents.alternatives m g εm εg Δ).2`](hyp:hv), [The actual one-arm cell divergence is bounded by its covariate mass times the original coarse budget](goal). -/
lemma divergence_cell_budget {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (m : X → ℝ) (g : Bool → X → ℝ)
    (hbase : IsAteNuisancePair m g) (c : ℝ) (hc : 0 < c ∧ c < 1 / 2)
    (hm : ∀ x, c ≤ m x ∧ m x ≤ 1 - c)
    (hg : ∀ x, c ≤ g true x ∧ g true x ≤ 1 - c)
    (εm εg : ℝ≥0) (Δ : X → ℝ)
    (hv : IsAteNuisancePair (alternatives m g εm εg Δ).1 (alternatives m g εm εg Δ).2)
    (B : Set X) :
    (∫⁻ o in {o : (X × Bool) × Bool | o.1.1 ∈ B},
      extendedChiSquareIntegrand (ateBinaryDensity m g o)
        (ateBinaryDensity (alternatives m g εm εg Δ).1 (alternatives m g εm εg Δ).2 o)
        ∂((PX : Measure X).prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) ≤
      (PX : Measure X) B * ENNReal.ofReal (4 * c⁻¹ ^ 2) := by
  calc
    _ ≤ ∫⁻ _o in {o : (X × Bool) × Bool | o.1.1 ∈ B}, ENNReal.ofReal (c⁻¹ ^ 2)
        ∂((PX : Measure X).prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool) :=
      lintegral_mono (density_divergence_bound m g hbase c hc hm hg εm εg Δ hv)
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, AteHellingerFoundations.binary_reference_cell_measure,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num only [ENNReal.ofReal_ofNat]
      ring

open AteHellingerFoundations

/-- Assume [positivity of `n`](hyp:hn); [positivity of `r`](hyp:hr); [the nonnegative real parameter `εm`](hyp:εm,εg); [measurability and unit-interval ranges of the Bernoulli propensity and outcome means (`IsAteNuisancePair mhat ghat`)](hyp:hbase); [the numerical bounds `0 < c ∧ c < 1 / 2`](hyp:hc); [the quantified bounds `∀ (x : X), c ≤ mhat x ∧ mhat x ≤ 1 - c`](hyp:hmrange); [the quantified bounds `∀ (x : X), c ≤ ghat true x ∧ ghat true x ≤ 1 - c`](hyp:hgtrue); [both nuisance radii being at most the overlap constant (`Assumptions.Pin7 εm εg c`)](hyp:hs); [measurable, pairwise disjoint paired cells covering the covariate space (`Definitions.IsPairedPartition B`)](hyp:hB); [the balanced selected ATE partition (`Assumptions.AteSelectedPartition (↑PX) mhat r B`)](hyp:hpartition); [the ATE partition size needed for the Hellinger bound (`Assumptions.AteHellingerPartitionSize (2 ^ r) n c δ`)](hyp:hsize). Then [The full-sample one-arm mixture satisfies the source Hellinger bound, allowing genuine baseline zeros](goal).

In notation: `have μ := ((↑PX).prod Measure.count).prod Measure.count; have p := fun sample => ∏ i, ateBinaryDensity mhat ghat (sample i); have q := fun sample => ∫ (signs : Fin (2 ^ (r - 1)) → Bool), ∏ i, ateBinaryDensity (AteOneArmComponents.alternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB signs)).1 (AteOneArmComponents.alternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB signs)).2 (sample i) ∂Definitions.AteMixingMeasure r hr; Causalean.Stat.hellingerSqDensity (Measure.pi fun x => μ) p q ≤ δ`. -/
lemma hellinger_bound {X : Type*} [MeasurableSpace X] (n r : ℕ) (hn : 0 < n) (hr : 0 < r)
    (PX : ProbabilityMeasure (X))
    (mhat : X → ℝ) (ghat : Bool → X → ℝ)
    (c δ : ℝ) (εm εg : ℝ≥0)
    (hbase : IsAteNuisancePair mhat ghat) (hc : 0 < c ∧ c < 1 / 2)
    (hmrange : ∀ x, c ≤ mhat x ∧ mhat x ≤ 1 - c)
    (hgtrue : ∀ x, c ≤ ghat true x ∧ ghat true x ≤ 1 - c)
    (hs : Assumptions.Pin7 εm εg c)
    (B : Fin (2 ^ (r - 1)) × Bool → Set (X))
    (hB : Definitions.IsPairedPartition B)
    (hpartition : Assumptions.AteSelectedPartition (PX : Measure _) mhat r B)
    (hsize : Assumptions.AteHellingerPartitionSize (2 ^ r) n c δ) :
    let μ := (((PX : Measure _).prod (Measure.count : Measure Bool)).prod
      (Measure.count : Measure Bool))
    let p := fun sample : Fin n → ((X × Bool) × Bool) =>
      ∏ i, ateBinaryDensity mhat ghat (sample i)
    let q := fun sample : Fin n → ((X × Bool) × Bool) =>
      ∫ signs, (∏ i, ateBinaryDensity
        (alternatives mhat ghat εm εg
          (Definitions.AtePairedBump r hr B hB signs)).1
        (alternatives mhat ghat εm εg
          (Definitions.AtePairedBump r hr B hB signs)).2 (sample i))
        ∂Definitions.AteMixingMeasure r hr
    Causalean.Stat.hellingerSqDensity (Measure.pi (fun _ : Fin n => μ)) p q ≤ δ := by
  classical
  have _ := hn
  let k := 2 ^ (r - 1)
  have hk : 0 < k := by positivity
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let Ω := (X × Bool) × Bool
  let μ : Measure Ω := ((PX : Measure (X)).prod (Measure.count : Measure Bool)).prod
    (Measure.count : Measure Bool)
  let p₁ : Ω → ℝ := ateBinaryDensity mhat ghat
  let alt := fun a : Fin k → Bool => alternatives mhat ghat εm εg
    (Definitions.AtePairedBump r hr B hB a)
  let q₁ : (Fin k → Bool) → Ω → ℝ := fun a => ateBinaryDensity (alt a).1 (alt a).2
  have hvalid (a : Fin k → Bool) : IsAteNuisancePair (alt a).1 (alt a).2 :=
    (alternatives_feasible PX mhat ghat hbase c hmrange hgtrue εm εg hs r hr B hB a).1
  let P : ProbabilityMeasure Ω := ateBinaryLaw PX mhat ghat hbase
  let Q : (Fin k → Bool) → ProbabilityMeasure Ω := fun a => ateBinaryLaw PX (alt a).1 (alt a).2 (hvalid a)
  let π : Fin k → ProbabilityMeasure Bool := fun _ => ⟨(PMF.uniformOfFintype Bool).toMeasure, by infer_instance⟩
  let ρ : ProbabilityMeasure (Fin k → Bool) := ⟨Definitions.AteMixingMeasure r hr, by
    unfold Definitions.AteMixingMeasure
    infer_instance⟩
  have hρ : (ρ : Measure (Fin k → Bool)) = Measure.pi (fun j => (π j : Measure Bool)) := by
    exact (uniform_bool_product k).symm
  have hp : DensityRepresentative μ P p₁ := binary_law_density PX mhat ghat hbase
  have hq (a : Fin k → Bool) : DensityRepresentative μ (Q a) (q₁ a) :=
    binary_law_density PX (alt a).1 (alt a).2 (hvalid a)
  have hjoint : Measurable (Function.uncurry q₁) :=
    alternatives_joint_measurable mhat ghat εm εg r hr B hB hvalid
  let μN : Measure (Fin n → Ω) := Measure.pi (fun _ : Fin n => μ)
  let PN : ProbabilityMeasure (Fin n → Ω) := ⟨Measure.pi (fun _ : Fin n => (P : Measure Ω)), by infer_instance⟩
  let QN := fun a : Fin k → Bool => Measure.pi (fun _ : Fin n => (Q a : Measure Ω))
  have hQN : Measurable QN := measurable_of_countable _
  have hprob : IsProbabilityMeasure ((ρ : Measure (Fin k → Bool)).bind QN) :=
    isProbabilityMeasure_bind hQN.aemeasurable (Filter.Eventually.of_forall fun a => by
      dsimp only [QN]
      infer_instance)
  let QM : ProbabilityMeasure (Fin n → Ω) := ⟨(ρ : Measure (Fin k → Bool)).bind QN, hprob⟩
  let pN : (Fin n → Ω) → ℝ := fun x => ∏ i, p₁ (x i)
  let qN : (Fin n → Ω) → ℝ := fun x => ∫ a, ∏ i, q₁ a (x i) ∂(ρ : Measure (Fin k → Bool))
  have hpN : DensityRepresentative μN PN pN := iid_density μ P p₁ hp n
  have hmix := finite_prior_iid_mixture_density ρ μ Q q₁ hq hjoint n
  have hqN : DensityRepresentative μN QM qN := ⟨hmix.1, hmix.2.1, hmix.2.2.symm⟩
  have hzero (x : Fin n → Ω) : pN x = 0 → qN x = 0 := by
    intro hx
    change (∫ a, ∏ i, q₁ a (x i) ∂(ρ : Measure (Fin k → Bool))) = 0
    apply integral_eq_zero_of_ae
    exact Filter.Eventually.of_forall fun a => AteParametricComponents.iid_zero_support p₁ (q₁ a)
      (density_zero_support mhat ghat hbase c hc hmrange hgtrue εm εg
        (Definitions.AtePairedBump r hr B hB a) (hvalid a)) n x hx
  have hHdens := AteParametricComponents.hellinger_eq_reference_density μN PN QM pN qN hpN hqN
    (Filter.Eventually.of_forall hzero)
  change Causalean.Stat.hellingerSqDensity μN pN qN ≤ δ
  by_cases hδ : 2 ≤ δ
  · rw [← hHdens]
    exact (Causalean.Stat.Minimax.hellingerSqMeasure_bounds (PN : Measure (Fin n → Ω)) (QM : Measure (Fin n → Ω))).2.trans hδ
  · have hδsmall : δ < 2 := lt_of_not_ge hδ
    have hpow : 2 * k = 2 ^ r := by
      dsimp only [k]
      rw [Nat.mul_comm, ← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt hr)]
    have hbig := small_tolerance_partition_gt_two (2 ^ r) n c δ hc.2 hδsmall hsize
    have hkbig : 1 < k := by
      have hh : 2 < 2 * k := by exact_mod_cast (by simpa only [hpow] using hbig : (2 : ℝ) < (2 * k : ℕ))
      omega
    let U : Fin k → Set (X) := fun j => B (j, false) ∪ B (j, true)
    let C : Fin k → Set Ω := fun j => {o | o.1.1 ∈ U j}
    have hUmeas (j : Fin k) : MeasurableSet (U j) := (hB.1 (j, false)).union (hB.1 (j, true))
    have hC := grouped_partition B hB
    have hpart : Assumptions.HypercubePartition (S := 1) (fun _ => C) := fun _ => hC
    have hmass (j : Fin k) : (P : Measure Ω).real (C j) = (k : ℝ)⁻¹ := by
      rw [measureReal_def, binary_law_cell_measure PX mhat ghat hbase (U j) (hUmeas j)]
      change (PX : Measure (X)).real (U j) = (k : ℝ)⁻¹
      exact paired_cell_real_mass PX k hk B hB
        (selected_partition_cell_mass PX mhat r B hpartition) j
    have hcell : Assumptions.HypercubeCellProbabilities (S := 1) (fun _ => P) (fun a _ => Q a) (fun _ => C) := by
      intro s j
      refine ⟨?_, ?_, ?_⟩
      · rw [hmass]
        exact inv_pos.mpr (Nat.cast_pos.mpr hk)
      · rw [hmass]
        exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hkbig)
      · intro a
        exact (binary_law_cell_measure PX (alt a).1 (alt a).2 (hvalid a) (U j) (hUmeas j)).trans
          (binary_law_cell_measure PX mhat ghat hbase (U j) (hUmeas j)).symm
    have hlocal : Assumptions.HypercubeCoordinateLocality (S := 1) (fun a _ => q₁ a) (fun _ => C) := by
      intro s j a b hab o ho
      exact alternatives_local mhat ghat εm εg r hr B hB a b j hab o ho
    have hcenter : Assumptions.HypercubeCentering (S := 1) (fun _ => μ) (fun _ => p₁) (fun a _ => q₁ a) π := by
      intro s
      refine Filter.Eventually.of_forall fun o => ?_
      change p₁ o = ∫ a, q₁ a o ∂Measure.pi (fun j => (π j : Measure Bool))
      rw [← hρ]
      exact mixture_centered mhat ghat εm εg r hr B hB o
    have hj : Assumptions.Bk6 (S := 1) (fun a _ => q₁ a) := fun _ => hjoint
    let sizes := Definitions.HypercubeSizeParameters (S := 1) (fun _ => μ) (fun _ => P)
      (fun a _ => Q a) (fun _ => p₁) (fun a _ => q₁ a) (fun _ => C) (fun _ => n)
      (Nat.zero_lt_succ 0) hk
    have hbnd : sizes.1 ≤ ENNReal.ofReal (4 * c⁻¹ ^ 2) := by
      change (⨆ _s : Fin 1, ⨆ j : Fin k, ⨆ a : Fin k → Bool,
        ENNReal.ofReal ((P : Measure Ω).real (C j))⁻¹ *
          (∫⁻ o in C j, extendedChiSquareIntegrand (p₁ o) (q₁ a o) ∂μ)) ≤ _
      refine iSup_le fun _s => iSup_le fun j => iSup_le fun a => ?_
      have hbcell := divergence_cell_budget PX mhat ghat hbase c hc hmrange hgtrue εm εg
        (Definitions.AtePairedBump r hr B hB a) (hvalid a) (U j)
      have hmassof : ENNReal.ofReal ((P : Measure Ω).real (C j)) = (PX : Measure (X)) (U j) := by
        rw [measureReal_def, binary_law_cell_measure PX mhat ghat hbase (U j) (hUmeas j)]
        exact ENNReal.ofReal_toReal (measure_ne_top _ _)
      rw [← hmassof] at hbcell
      have hz : ENNReal.ofReal ((P : Measure Ω).real (C j)) ≠ 0 := by
        rw [hmass]
        exact ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr (Nat.cast_pos.mpr hk)))
      rw [ENNReal.ofReal_inv_of_pos (by rw [hmass]; positivity)]
      calc
        _ ≤ (ENNReal.ofReal ((P : Measure Ω).real (C j)))⁻¹ *
            (ENNReal.ofReal ((P : Measure Ω).real (C j)) * ENNReal.ofReal (4 * c⁻¹ ^ 2)) :=
          mul_le_mul_of_nonneg_left hbcell (show 0 ≤ (ENNReal.ofReal ((P : Measure Ω).real (C j)))⁻¹ from bot_le)
        _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hz ENNReal.ofReal_ne_top, one_mul]
    have hbfinite : sizes.1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbnd
    have hbReal : sizes.1.toReal ≤ 4 * c⁻¹ ^ 2 := by
      simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * c⁻¹ ^ 2)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hbnd
    have hpmax : sizes.2.1 = (k : ℝ)⁻¹ := by
      change (⨆ _s : Fin 1, ⨆ j : Fin k, (P : Measure Ω).real (C j)) = _
      simp only [hmass, ciSup_const]
    have hH := single_sample_finite_bound μ P Q π p₁ q₁ C n hk hp hq hpart hcell hlocal hcenter hj hbfinite
    rw [← hρ] at hH
    change Causalean.Stat.Minimax.hellingerSqMeasure (PN : Measure (Fin n → Ω)) (QM : Measure (Fin n → Ω)) ≤
      (n : ℝ) ^ 2 * sizes.2.1 * sizes.1.toReal ^ 2 / 2 at hH
    rw [hHdens, hpmax] at hH
    have hsq : sizes.1.toReal ^ 2 ≤ (4 * c⁻¹ ^ 2) ^ 2 :=
      (sq_le_sq₀ ENNReal.toReal_nonneg (by positivity)).mpr hbReal
    have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (n : ℝ) ^ 2 * (k : ℝ)⁻¹ by positivity)
    have hcoarse : (n : ℝ) ^ 2 * (k : ℝ)⁻¹ * sizes.1.toReal ^ 2 / 2 ≤
        (n : ℝ) ^ 2 * (k : ℝ)⁻¹ * (4 * c⁻¹ ^ 2) ^ 2 / 2 := by linarith
    exact hH.trans (hcoarse.trans (paired_coarse_bound_le_delta k n hk c δ hc.2
      (by simpa only [hpow] using hsize)))

/-- With [`K` is positive](hyp:hK); [`n` is positive](hyp:hn); [`(PX : Measure (AteCube K))` equals `ateCubeReference K`](hyp:hU); [measurability of the propensity and both arm regressions and their pointwise values between zero and one, without a candidate overlap margin](hyp:hbase); [`c` is positive and `c` is strictly less than `1 / 2`](hyp:hc); [for every `x`, `c` is at most `mhat x` and `mhat x` is at most `1 - c`](hyp:hmrange); [for every `x`, `c` is at most `ghat true x` and `ghat true x` is at most `1 - c`](hyp:hgtrue); [the confidence level lying strictly between one half and one for `ξ`](hyp:hξ); [the nonnegative radiuss `εm εg`](hyp:εm,εg); [both nonnegative nuisance-error radii at most c](hyp:hs); [the class C containing every measurable probability-range nuisance pair within the specified two L2 estimation errors and with its control regression exactly equal to the fitted control regression](hyp:hC), [At the given positive sample count and confidence level, the ATE minimax absolute-error quantile risk over C is at least one half the product of the two nuisance-error radii](goal).

Actual one-arm alternatives prove the product contribution in every class containing these valid fixed-control pairs. -/
lemma product_lower_bound_of_class (K n : ℕ) (hK : 0 < K) (hn : 0 < n)
    (PX : ProbabilityMeasure (AteCube K)) (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ)
    (c ξ : ℝ) (hbase : IsAteNuisancePair mhat ghat) (hc : 0 < c ∧ c < 1 / 2)
    (hmrange : ∀ x, c ≤ mhat x ∧ mhat x ≤ 1 - c)
    (hgtrue : ∀ x, c ≤ ghat true x ∧ ghat true x ≤ 1 - c)
    (hξ : Assumptions.AteOnlyQuantile ξ) (εm εg : ℝ≥0)
    (hs : Assumptions.Pin7 εm εg c)
    (C : Set {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) // IsAteNuisancePair mg.1 mg.2})
    (hC : ∀ (mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ)) (hv : IsAteNuisancePair mg.1 mg.2),
      Assumptions.AteNuisanceEstimationError PX mg.1 mhat mg.2 ghat εm εg →
      (∀ x, mg.2 false x = ghat false x) →
      (⟨mg, hv⟩ : {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) // IsAteNuisancePair mg.1 mg.2}) ∈ C) :
    ENNReal.ofReal ((εm : ℝ) * (εg : ℝ) / 2) ≤
      Definitions.AteMinimaxRisk K n hn PX hU ξ
        ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ C := by
  classical
  let δ : ℝ := (2 * ξ - 1) ^ 2 / 4
  have hgap : 0 < 2 * ξ - 1 := by linarith [hξ.1]
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδ2 : δ < 2 := by dsimp only [δ]; nlinarith [hξ.1, hξ.2]
  have hslack : 1 - ξ < (1 - Real.sqrt (δ * (1 - δ / 4))) / 2 :=
    testing_quantile_slack_strict ξ hξ
  obtain ⟨r, hr, hsize⟩ := AteCubeComponents.partition_size_exists n hn c δ hc.1 hδ0
  obtain ⟨B, hB, hpart⟩ := AteCubeComponents.selected_partition_exists K hK PX hU mhat hbase.1
    hbase.2.2.1 r hr
  let A := Fin (2 ^ (r - 1)) → Bool
  let : MeasurableSpace (Option A) := ⊤
  let Ω := (AteCube K × Bool) × Bool
  let baseline : {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) // IsAteNuisancePair mg.1 mg.2} :=
    ⟨(mhat, ghat), hbase⟩
  have hbaseC : baseline ∈ C := by
    apply hC (mhat, ghat) hbase
    · constructor
      · intro d
        simp [l2Error]
      · simp [l2Error]
    · intro x; rfl
  let alt := fun a : A => alternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB a)
  have hvalid (a : A) := alternatives_feasible PX mhat ghat hbase c hmrange hgtrue
    εm εg hs r hr B hB a
  let altC : A → C := fun a => ⟨⟨alt a, (hvalid a).1⟩, hC (alt a) (hvalid a).1 (hvalid a).2 (fun _ => rfl)⟩
  let family : Option A → C := fun i => match i with
    | none => ⟨baseline, hbaseC⟩
    | some a => altC a
  let P : Kernel (Option A) (Fin n → Ω) :=
    ⟨fun i => Measure.pi (fun _ : Fin n => (ateBinaryLaw PX (family i).val.val.1
      (family i).val.val.2 (family i).val.property : Measure Ω)), measurable_of_countable _⟩
  have hP (i : Option A) : IsProbabilityMeasure (P i) := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin n =>
      (ateBinaryLaw PX (family i).val.val.1 (family i).val.val.2 (family i).val.property : Measure Ω)))
    infer_instance
  have hSome : Measurable (Option.some : A → Option A) := measurable_of_countable _
  let ρ : ProbabilityMeasure A := ⟨Definitions.AteMixingMeasure r hr, by
    unfold Definitions.AteMixingMeasure
    infer_instance⟩
  let prior : ProbabilityMeasure (Option A) := ρ.map hSome.aemeasurable
  let θ₀ : ℝ := Definitions.AteAlternativeTarget PX ghat
  let threshold : ℝ := (εm : ℝ) * (εg : ℝ) / 2
  have hsep (a : A) : Definitions.AteAlternativeTarget PX (alt a).2 = θ₀ - 2 * threshold := by
    have hh := separation_actual PX mhat ghat hbase εm εg r hr B hB hpart a
    change Definitions.AteAlternativeTarget PX (alt a).2 = θ₀ - (εm : ℝ) * (εg : ℝ) at hh
    rw [hh]
    dsimp only [threshold]
    ring
  have hG : MeasurableSet {i : Option A | -θ₀ + 2 * threshold ≤
      -Definitions.AteAlternativeTarget PX (family i).val.val.2} := (Set.toFinite _).measurableSet
  have hmass : (prior : Measure (Option A)) {i | -θ₀ + 2 * threshold ≤
      -Definitions.AteAlternativeTarget PX (family i).val.val.2} = 1 := by
    rw [ProbabilityMeasure.map_apply' ρ hSome.aemeasurable hG]
    have hset : Option.some ⁻¹' {i : Option A | -θ₀ + 2 * threshold ≤
        -Definitions.AteAlternativeTarget PX (family i).val.val.2} = Set.univ := by
      apply Set.eq_univ_of_forall
      intro a
      change -θ₀ + 2 * threshold ≤ -Definitions.AteAlternativeTarget PX (alt a).2
      rw [hsep]
      linarith
    rw [hset, measure_univ]
  let μ : Measure Ω := ((PX : Measure (AteCube K)).prod (Measure.count : Measure Bool)).prod
    (Measure.count : Measure Bool)
  let P₀ : ProbabilityMeasure Ω := ateBinaryLaw PX mhat ghat hbase
  let Q : A → ProbabilityMeasure Ω := fun a => ateBinaryLaw PX (alt a).1 (alt a).2 (hvalid a).1
  let p₁ : Ω → ℝ := ateBinaryDensity mhat ghat
  let q₁ : A → Ω → ℝ := fun a => ateBinaryDensity (alt a).1 (alt a).2
  have hp : DensityRepresentative μ P₀ p₁ := binary_law_density PX mhat ghat hbase
  have hq (a : A) : DensityRepresentative μ (Q a) (q₁ a) :=
    binary_law_density PX (alt a).1 (alt a).2 (hvalid a).1
  have hjoint : Measurable (Function.uncurry q₁) :=
    alternatives_joint_measurable mhat ghat εm εg r hr B hB (fun a => (hvalid a).1)
  let μN : Measure (Fin n → Ω) := Measure.pi (fun _ : Fin n => μ)
  let PN : ProbabilityMeasure (Fin n → Ω) := ⟨Measure.pi (fun _ : Fin n => (P₀ : Measure Ω)), by infer_instance⟩
  let QN := fun a : A => Measure.pi (fun _ : Fin n => (Q a : Measure Ω))
  have hQN : Measurable QN := measurable_of_countable _
  let QM : ProbabilityMeasure (Fin n → Ω) := ⟨(ρ : Measure A).bind QN,
    isProbabilityMeasure_bind hQN.aemeasurable (Filter.Eventually.of_forall fun a => by
      dsimp only [QN]
      infer_instance)⟩
  let pN : (Fin n → Ω) → ℝ := fun x => ∏ i, p₁ (x i)
  let qN : (Fin n → Ω) → ℝ := fun x => ∫ a, ∏ i, q₁ a (x i) ∂(ρ : Measure A)
  have hpN : DensityRepresentative μN PN pN := iid_density μ P₀ p₁ hp n
  have hmix := finite_prior_iid_mixture_density ρ μ Q q₁ hq hjoint n
  have hqN : DensityRepresentative μN QM qN := ⟨hmix.1, hmix.2.1, hmix.2.2.symm⟩
  have hzero (x : Fin n → Ω) : pN x = 0 → qN x = 0 := by
    intro hx
    apply integral_eq_zero_of_ae
    exact Filter.Eventually.of_forall fun a => AteParametricComponents.iid_zero_support p₁ (q₁ a)
      (density_zero_support mhat ghat hbase c hc hmrange hgtrue εm εg
        (Definitions.AtePairedBump r hr B hB a) (hvalid a).1) n x hx
  have hHdens := AteParametricComponents.hellinger_eq_reference_density μN PN QM pN qN hpN hqN
    (Filter.Eventually.of_forall hzero)
  have hbind : (prior : Measure (Option A)).bind P = (QM : Measure (Fin n → Ω)) := by
    change Measure.join (Measure.map P (Measure.map Option.some (ρ : Measure A))) = _
    rw [Measure.map_map P.measurable hSome]
    rfl
  have hH : Causalean.Stat.Minimax.hellingerSqMeasure (P none) ((prior : Measure (Option A)).bind P) ≤ δ := by
    rw [hbind]
    change Causalean.Stat.Minimax.hellingerSqMeasure (PN : Measure (Fin n → Ω))
      (QM : Measure (Fin n → Ω)) ≤ δ
    rw [hHdens]
    exact hellinger_bound n r hn hr PX mhat ghat c δ εm εg hbase hc hmrange hgtrue hs B hB hpart hsize
  apply AteTestingComponents.minimax_ge_of_point_null_kernel K n hn PX hU ξ threshold
    (-θ₀) δ ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ C family P hP (fun _ => rfl)
    (prior : Measure (Option A)) none
  · exact le_rfl
  · exact hG
  · exact hmass
  · exact hH
  · exact hδ2
  · exact hslack

/-- Assume [positivity `0 < K`](hyp:hK), and [the identity `(PX : Measure (AteCube K)) = ateCubeReference K`](hyp:hUniform), and [measurability of the propensity and both arm means and their pointwise values in the closed unit interval (`IsAteNuisancePair mhat ghat`)](hyp:hbase), and [positivity `0 < c ∧ c < 1 / 2`](hyp:hc), and [the quantified bounds and implications `∀ x, c ≤ mhat x ∧ mhat x ≤ 1 - c`](hyp:hmrange), and [the quantified bounds and implications `∀ x, c ≤ ghat true x ∧ ghat true x ≤ 1 - c`](hyp:hgtrue), and [the confidence level strictly between one half and one (`Assumptions.AteOnlyQuantile ξ`)](hyp:hξ), and [the indexed family of sets `classes` with type `ℝ≥0 → ℝ≥0 → Set {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) // IsAteNuisancePair mg.1 mg.2}`](hyp:classes), and [for every pair of nonnegative error radii, every valid nuisance pair satisfying the two stated nuisance-error constraints and agreeing pointwise with the fitted control response belongs to the corresponding candidate class](hyp:hC). Then [There is one positive constant such that, for every pair of vanishing nuisance-radius sequences, the ATE minimax quantile risk is eventually at least that constant times `εm n * εg n + min (εg n) (1 / sqrt n)` in the supplied fixed-control candidate class at every sufficiently large positive sample count.](goal).

The conclusion in notation is `∃ C, 0 < C ∧ ∀ (εm εg : ℕ → NNReal), Assumptions.AteRadiiVanish εm εg → ∃ n₀, ∀ n ≥ n₀, ∀ (hn : 0 < n), ENNReal.ofReal (C * (↑(εm n) * ↑(εg n) + min (↑(εg n)) (1 / √↑n))) ≤ Definitions.AteMinimaxRisk K n hn PX hUniform ξ ⋯ (classes (εm n) (εg n))`. -/
lemma lower_bound_of_control_fixed_class (K : ℕ) (hK : 0 < K)
    (PX : ProbabilityMeasure (AteCube K))
    (hUniform : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ)
    (c ξ : ℝ) (hbase : IsAteNuisancePair mhat ghat) (hc : 0 < c ∧ c < 1 / 2)
    (hmrange : ∀ x, c ≤ mhat x ∧ mhat x ≤ 1 - c)
    (hgtrue : ∀ x, c ≤ ghat true x ∧ ghat true x ≤ 1 - c)
    (hξ : Assumptions.AteOnlyQuantile ξ)
    (classes : ℝ≥0 → ℝ≥0 → Set {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) // IsAteNuisancePair mg.1 mg.2})
    (hC : ∀ (εm εg : ℝ≥0) (mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ))
      (hv : IsAteNuisancePair mg.1 mg.2),
      Assumptions.AteNuisanceEstimationError PX mg.1 mhat mg.2 ghat εm εg →
      (∀ x, mg.2 false x = ghat false x) →
      (⟨mg, hv⟩ : {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) // IsAteNuisancePair mg.1 mg.2}) ∈ classes εm εg) :
    ∃ C : ℝ, 0 < C ∧ ∀ εm εg : ℕ → ℝ≥0,
      Assumptions.AteRadiiVanish εm εg →
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ hn : 0 < n,
        ENNReal.ofReal (C * ((εm n : ℝ) * (εg n : ℝ) +
          min (εg n : ℝ) (1 / Real.sqrt n))) ≤
        Definitions.AteMinimaxRisk K n hn PX hUniform ξ
          ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩
          (classes (εm n) (εg n)) := by
  have hc0 : 0 < c := hc.1
  have hcHalf : c < 1 / 2 := hc.2
  let δ : ℝ := (2 * ξ - 1) ^ 2 / 4
  have hgap : 0 < 2 * ξ - 1 := by linarith [hξ.1]
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδ2 : δ < 2 := by dsimp only [δ]; nlinarith [hξ.1, hξ.2]
  let κ := c * Real.sqrt δ / 4
  have hκ := AteParametricComponents.confidence_amplitude 1 (by decide) c δ hc0 hcHalf hδ0 hδ2
    (0 : ℝ≥0) (by norm_num)
  have hκ0 : 0 < κ := hκ.1
  have hκ1 : κ ≤ 1 := hκ.2.1
  refine ⟨κ / 8, by positivity, ?_⟩
  intro εm εg hvanish
  have hmev : ∀ᶠ n : ℕ in atTop, (εm n : ℝ) ≤ c / 2 :=
    ((tendsto_order.1 hvanish.1).2 (c / 2) (by positivity)).mono fun n hn => hn.le
  have hgev : ∀ᶠ n : ℕ in atTop, (εg n : ℝ) ≤ c / 2 :=
    ((tendsto_order.1 hvanish.2).2 (c / 2) (by positivity)).mono fun n hn => hn.le
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hmev.and hgev)
  refine ⟨n₀, ?_⟩
  intro n hn₀n hn
  have hsmall := hn₀ n hn₀n
  have hs : Assumptions.Pin7 (εm n) (εg n) c := ⟨by linarith [hsmall.1], by linarith [hsmall.2]⟩
  have hεg : (εg n : ℝ) ≤ 1 := by linarith [hsmall.2]
  let R := Definitions.AteMinimaxRisk K n hn PX hUniform ξ
    ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ (classes (εm n) (εg n))
  let A : ℝ := (εm n : ℝ) * (εg n : ℝ)
  let B : ℝ := min (εg n : ℝ) (1 / Real.sqrt n)
  have hA : ENNReal.ofReal (A / 2) ≤ R :=
    product_lower_bound_of_class K n hK hn PX hUniform mhat ghat c ξ hbase hc hmrange hgtrue hξ
      (εm n) (εg n) hs (classes (εm n) (εg n)) (hC (εm n) (εg n))
  have hBraw := AteLowerComponents.parametric_lower_bound_of_class K n hn PX hUniform mhat ghat hbase c ξ
    hc0 hcHalf (fun x => (hmrange x).1) hgtrue hξ (εg n) hεg (classes (εm n) (εg n))
    (by
      apply hC (εm n) (εg n) (mhat, ghat) hbase
      · constructor
        · intro d; simp [l2Error]
        · simp [l2Error]
      · intro x; rfl)
    (by
      intro a ha0 hac haε
      have hv := AteParametricComponents.shift_valid mhat ghat hbase c a ha0 hac (fun x => (hgtrue x).1)
      exact ⟨hv, hC (εm n) (εg n) (mhat, AteParametricComponents.treated_shift ghat a) hv
        (AteParametricComponents.shift_accuracy PX mhat ghat (εm n) (εg n) a ha0 haε) (fun x => AteParametricComponents.treated_shift_control ghat a x)⟩)
  have hcoef : κ / 2 = c * Real.sqrt ((2 * ξ - 1) ^ 2 / 4) / 8 := by
    dsimp only [κ, δ]
    ring
  have hB : ENNReal.ofReal (κ / 2 * B) ≤ R := by
    rw [hcoef]
    exact hBraw
  have hAnonneg : 0 ≤ A := mul_nonneg (εm n).2 (εg n).2
  have hBnonneg : 0 ≤ B := le_min (εg n).2 (by positivity)
  calc
    ENNReal.ofReal (κ / 8 * (A + B)) ≤ ENNReal.ofReal (κ / 4 * (A / 2 + B)) := by
      apply ENNReal.ofReal_le_ofReal
      nlinarith [mul_nonneg hκ0.le hBnonneg]
    _ ≤ R := AteLowerComponents.combine_rate_components R (A / 2) B κ
      (by positivity) hBnonneg hκ0.le hκ1 hA hB

end Papers.GeneralFunctional.AteOneArmComponents
