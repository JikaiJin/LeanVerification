module

public import Papers.GeneralFunctional.T3
public import Papers.GeneralFunctional.AteOneArmComponents

/-!
# Supplementary ATE lower-bound obligations

Source: `sections/main/main_result.tex:149–153`, known-baseline remark.
The first claim requires an overlap margin only for the fitted propensity
and treated response. The second restricts the actual candidate class to
a known zero control response; estimators still observe the entire sample.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace Papers.GeneralFunctional

-- keep: Currently unused saved-checkpoint/API compatibility endpoint ate_one_arm_lower_bound in ATESupplementary; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [positivity of `K`](hyp:hK); [the equality `↑PX = ateCubeReference K`](hyp:hUniform); [measurability (`Measurable mhat`)](hyp:hmhat); [the quantified measurability requirements `∀ (d : Bool), Measurable (ghat d)`](hyp:hghat); [the quantified bounds `∀ (x : AteCube K), 0 ≤ ghat false x ∧ ghat false x ≤ 1`](hyp:hcontrol); [the numerical bounds `0 < c ∧ c < 1 / 2`](hyp:hc); [the quantified bounds `∀ (x : AteCube K), c ≤ mhat x ∧ mhat x ≤ 1 - c`](hyp:hm); [the quantified bounds `∀ (x : AteCube K), c ≤ ghat true x ∧ ghat true x ≤ 1 - c`](hyp:hg); [the ATE confidence level range (`Assumptions.AteOnlyQuantile ξ`)](hyp:hξ). Then [A positive constant chosen before the two vanishing nuisance-radius sequences gives an eventual ATE minimax lower bound proportional to their product plus the smaller of the arm-regression radius and the inverse square root of sample size](goal).

The same lower rate needs no overlap margin on the control response. -/
lemma ate_one_arm_lower_bound (K : ℕ) (hK : 0 < K)
    (PX : ProbabilityMeasure (AteCube K))
    (hUniform : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ)
    (hmhat : Measurable mhat) (hghat : ∀ d, Measurable (ghat d))
    (hcontrol : ∀ x, 0 ≤ ghat false x ∧ ghat false x ≤ 1)
    (c ξ : ℝ) (hc : 0 < c ∧ c < 1 / 2)
    (hm : ∀ x, c ≤ mhat x ∧ mhat x ≤ 1 - c)
    (hg : ∀ x, c ≤ ghat true x ∧ ghat true x ≤ 1 - c)
    (hξ : Assumptions.AteOnlyQuantile ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ εm εg : ℕ → ℝ≥0,
      Assumptions.AteRadiiVanish εm εg →
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ hn : 0 < n,
        ENNReal.ofReal (C * ((εm n : ℝ) * (εg n : ℝ) +
          min (εg n : ℝ) (1 / Real.sqrt n))) ≤
        Definitions.AteMinimaxRisk K n hn PX hUniform ξ
          ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩
          (ateUncertaintyClass PX mhat ghat (εm n) (εg n)) := by
  have hbase := AteOneArmComponents.baseline_valid mhat ghat hmhat hghat c hc.1 hm hg hcontrol
  exact AteOneArmComponents.lower_bound_of_control_fixed_class K hK PX hUniform mhat ghat c ξ
    hbase hc hm hg hξ (fun εm εg => ateUncertaintyClass PX mhat ghat εm εg)
    (fun _ _ _ _ herror _ => herror)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint ate_known_zero_control_lower_bound in ATESupplementary; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- With [strict positivity of `K`](hyp:hK); [the equality `↑PX = ateCubeReference K`](hyp:hUniform); [measurability of `mhat`](hyp:hmhat); [measurability of `ghat₁`](hyp:hghat₁); [strict positivity of `c` and the strict bound `c < 1 / 2`](hyp:hc); [for every `(x : AteCube K)`, the bound `c ≤ mhat x` and the bound `mhat x ≤ 1 - c`](hyp:hm); [for every `(x : AteCube K)`, the bound `c ≤ ghat₁ x` and the bound `ghat₁ x ≤ 1 - c`](hyp:hg); [the confidence level lying strictly between one half and one for `ξ`](hyp:hξ), [There is one positive constant such that every pair of vanishing nuisance-radius sequences eventually has ATE minimax quantile risk at least that constant times `εm n * εg n + min (εg n) (1 / sqrt n)` for every sufficiently large positive sample count, over the fitted class whose control response is identically zero.](goal). -/
lemma ate_known_zero_control_lower_bound (K : ℕ) (hK : 0 < K)
    (PX : ProbabilityMeasure (AteCube K))
    (hUniform : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat ghat₁ : AteCube K → ℝ)
    (hmhat : Measurable mhat) (hghat₁ : Measurable ghat₁)
    (c ξ : ℝ) (hc : 0 < c ∧ c < 1 / 2)
    (hm : ∀ x, c ≤ mhat x ∧ mhat x ≤ 1 - c)
    (hg : ∀ x, c ≤ ghat₁ x ∧ ghat₁ x ≤ 1 - c)
    (hξ : Assumptions.AteOnlyQuantile ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ εm εg : ℕ → ℝ≥0,
      Assumptions.AteRadiiVanish εm εg →
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ hn : 0 < n,
        ENNReal.ofReal (C * ((εm n : ℝ) * (εg n : ℝ) +
          min (εg n : ℝ) (1 / Real.sqrt n))) ≤
        Definitions.AteMinimaxRisk K n hn PX hUniform ξ
          ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩
          {mg | mg ∈ ateUncertaintyClass PX mhat
            (fun d x => if d then ghat₁ x else 0) (εm n) (εg n) ∧
            ∀ x, mg.val.2 false x = 0} := by
  let ghat : Bool → AteCube K → ℝ := fun d x => if d then ghat₁ x else 0
  have hgmeas : ∀ d, Measurable (ghat d) := by
    intro d
    cases d
    · exact measurable_const
    · exact hghat₁
  have hcontrol : ∀ x, 0 ≤ ghat false x ∧ ghat false x ≤ 1 := by
    intro x; simp [ghat]
  have hbase := AteOneArmComponents.baseline_valid mhat ghat hmhat hgmeas c hc.1 hm hg hcontrol
  apply AteOneArmComponents.lower_bound_of_control_fixed_class K hK PX hUniform mhat ghat c ξ
    hbase hc hm hg hξ
    (fun εm εg => {mg | mg ∈ ateUncertaintyClass PX mhat ghat εm εg ∧ ∀ x, mg.val.2 false x = 0})
  intro εm εg mg hv herror hfixed
  exact ⟨herror, fun x => (hfixed x).trans (by rfl)⟩

end Papers.GeneralFunctional
