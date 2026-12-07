module

public import Papers.GeneralFunctional.Helpers.ATEReadings
public import Papers.GeneralFunctional.AteLowerComponents

/-!
# Single-sample ATE lower bound

The uncertainty class contains every admissible Bernoulli nuisance pair
with the stated errors under the known uniform covariate law. The rate
retains its truncated parametric term and permits zero radii. Constants
are chosen before the vanishing tolerance sequences.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace Papers.GeneralFunctional

-- keep: Currently unused saved-checkpoint/API compatibility endpoint AteOnly in T3; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [positivity `0 < K`](hyp:hK), and [the identity `(PX : Measure (AteCube K)) = ateCubeReference K`](hyp:hUniform), and [measurability of `mhat`](hyp:hmhat), and [the measurability requirements `∀ d, Measurable (ghat d)`](hyp:hghat), and [existence of one overlap margin strictly between zero and one half bounding the fitted propensity and both fitted arm means away from zero and one (`Assumptions.EstimatorBounded mhat ghat`)](hyp:hbounded), and [the confidence level strictly between one half and one (`Assumptions.AteOnlyQuantile ξ`)](hyp:hξ). Then [There is one positive constant C such that every pair of vanishing ATE error-radius sequences has an eventual positive-sample threshold beyond which the ATE minimax quantile risk over the fitted uncertainty class is at least C times εm·εg+min(εg,1/√n)](goal).

The conclusion in notation is `∃ C, 0 < C ∧ ∀ (εm εg : ℕ → NNReal), Assumptions.AteRadiiVanish εm εg → ∃ n₀, ∀ n ≥ n₀, ∀ (hn : 0 < n), ENNReal.ofReal (C * (↑(εm n) * ↑(εg n) + min (↑(εg n)) (1 / √↑n))) ≤ Definitions.AteMinimaxRisk K n hn PX hUniform ξ ⋯ (ateUncertaintyClass PX mhat ghat (εm n) (εg n))`. -/
theorem AteOnly (K : ℕ) (hK : 0 < K)
    (PX : ProbabilityMeasure (AteCube K))
    (hUniform : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ)
    (hmhat : Measurable mhat) (hghat : ∀ d, Measurable (ghat d)) (ξ : ℝ)
    (hbounded : Assumptions.EstimatorBounded mhat ghat)
    (hξ : Assumptions.AteOnlyQuantile ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ εm εg : ℕ → ℝ≥0,
      Assumptions.AteRadiiVanish εm εg →
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ hn : 0 < n,
        ENNReal.ofReal (C * ((εm n : ℝ) * (εg n : ℝ) +
          min (εg n : ℝ) (1 / Real.sqrt n))) ≤
        Definitions.AteMinimaxRisk K n hn PX hUniform ξ
          ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩
          (ateUncertaintyClass PX mhat ghat (εm n) (εg n)) := by
  obtain ⟨c, hmargin⟩ := hbounded
  have hc0 : 0 < c := hmargin.1
  have hc : c < 1 / 2 := hmargin.2.1
  let δ : ℝ := (2 * ξ - 1) ^ 2 / 4
  have hgap : 0 < 2 * ξ - 1 := by linarith [hξ.1]
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδ2 : δ < 2 := by dsimp only [δ]; nlinarith [hξ.1, hξ.2]
  let κ := c * Real.sqrt δ / 4
  have hκ := AteParametricComponents.confidence_amplitude 1 (by decide) c δ hc0 hc hδ0 hδ2
    (0 : ℝ≥0) (by norm_num)
  have hκ0 : 0 < κ := hκ.1
  have hκ1 : κ ≤ 1 := hκ.2.1
  refine ⟨κ / 4, by positivity, ?_⟩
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
    ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ (ateUncertaintyClass PX mhat ghat (εm n) (εg n))
  let A : ℝ := (εm n : ℝ) * (εg n : ℝ)
  let B : ℝ := min (εg n : ℝ) (1 / Real.sqrt n)
  have hA : ENNReal.ofReal A ≤ R :=
    AteLowerComponents.product_lower_bound K n hK hn PX hUniform mhat ghat hmhat hghat c ξ hmargin hξ
      (εm n) (εg n) hs
  have hBraw := AteLowerComponents.parametric_lower_bound K n hn PX hUniform mhat ghat hmhat hghat c ξ
    hmargin hξ (εm n) (εg n) hεg
  have hcoef : κ / 2 = c * Real.sqrt ((2 * ξ - 1) ^ 2 / 4) / 8 := by
    dsimp only [κ, δ]
    ring
  have hB : ENNReal.ofReal (κ / 2 * B) ≤ R := by
    rw [hcoef]
    exact hBraw
  exact AteLowerComponents.combine_rate_components R A B κ
    (mul_nonneg (εm n).2 (εg n).2) (le_min (εg n).2 (by positivity)) hκ0.le hκ1 hA hB


end Papers.GeneralFunctional
