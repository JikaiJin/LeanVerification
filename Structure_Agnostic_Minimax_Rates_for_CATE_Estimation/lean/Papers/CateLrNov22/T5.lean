module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Kernel
public import Papers.CateLrNov22.Helpers.Testing
public import Papers.CateLrNov22.Prior.Helpers.ConfidenceTwoPoint

/-! Current paper statements over the preserved Prior development. -/

public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open StatLean.NonparametricStatistics
open scoped ENNReal BigOperators Topology
noncomputable section

-- PRIOR: Papers.CateLrNov22.Prior.confidence_two_point
-- @node: prop:rkhs-confidence-lb
/-- Suppose [the covariate dimension is positive](hyp:hd), [the RKHS radius is positive](hyp:hR), [the overlap margin is positive](hyp:hc) [and below one quarter](hyp:hc1), and [the RKHS is separable with a continuous nonzero kernel](hyp:hk). Then [positive constants exist such that, for every r at least two, positive sample size, failure probability in $(0,1/16]$, sufficiently small nonnegative regression radius, and nonnegative propensity radius, the constant-reference local minimax risk is at least a constant times the smaller of the regression radius and the square root of log of the reciprocal failure probability divided by sample size](goal). -/
theorem Results.rkhsConfidenceLb {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ] (hd : 1 ≤ d) (R c : ℝ) (hR : 0 < R) (hc : 0 < c) (hc1 : c < 1/4) (hk : Assumptions.rkhsSetup H) :
    ∃ a eps0 : ℝ, 0 < a ∧ 0 < eps0 ∧ ∀ r : ℝ≥0∞, 2 ≤ r → ∀ n : ℕ, 1 ≤ n →
      ∀ gamma eg em : ℝ, 0 < gamma → gamma ≤ 1/16 → 0 ≤ eg → eg ≤ eps0 → 0 ≤ em →
        ENNReal.ofReal (a*min eg (Real.sqrt (Real.log (1/gamma)/n))) ≤
          localMinimaxRisk n gamma r c eg em (Prior.constantPair (Cube d))
            (Prior.ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR) := by
  classical
  let data := paddedMercer H hk
  have hfirst : 0 < data.1.1 0 := by
    by_contra h
    have hz (j : ℕ) : data.1.2 j = 0 := by
      apply (data.2.2.2.1 j).mp
      exact le_antisymm ((data.2.2.1 (Nat.zero_le j)).trans (le_of_not_gt h))
        (data.2.1 j)
    have hall (f : H) : f = 0 := by
      have hs := data.2.2.2.2.2.2.1 f
      simp only [hz, smul_zero] at hs
      exact hs.unique hasSum_zero
    obtain ⟨x, y, hxy⟩ := hk.2.2
    apply hxy
    change (kernelFun H y : H) x = 0
    rw [hall (kernelFun H y), RKHS.coe_zero]
    rfl
  let h0 : H := data.1.2 0
  have hm := kernel_measurable_memLp H (kernelBound H) (priorKernelSetup H hk) h0 2
  have hmem : MemLp (fun x => h0 x) 2 (cubeMeasure d) :=
    ⟨hm.1.aestronglyMeasurable, hm.2⟩
  have hunit : kernelNorm (cubeMeasure d) 2 h0 = 1 := by
    have hn := data.2.2.2.2.1.norm_eq_one (⟨0, hfirst⟩ : {j // 0 < data.1.1 j})
    rw [kernelL2, dif_pos hmem, Lp.norm_toLp] at hn
    exact hn
  have hdir : assumption_confidence_two_point_direction (cubeMeasure d) 2 h0 :=
    ⟨le_rfl, hunit,
      (kernel_measurable_memLp H (kernelBound H) (priorKernelSetup H hk) h0 ⊤).2⟩
  let B := kernelNorm (cubeMeasure d) ⊤ h0
  have hB : 0 < B :=
    (confidence_direction_bounds 2 (kernelBound H) (priorKernelSetup H hk) h0 hdir).1
  have hH : 0 < ‖h0‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have hn := hunit
    simp [hz, kernelNorm, populationNorm, RKHS.coe_zero] at hn
  let a := 1/2 * min (1/B) (1/Real.sqrt 8)
  let eps0 := min (c/2) (R*B/‖h0‖)
  refine ⟨a, eps0, mul_pos (by norm_num) (lt_min (by positivity) (by positivity)),
    lt_min (by positivity) (by positivity), ?_⟩
  intro r hr n hn gamma eg em hg hg1 heg heps hem
  have hdirr : assumption_confidence_two_point_direction (cubeMeasure d) r h0 :=
    ⟨hr, hdir.2⟩
  have hlower := confidence_two_point hd r R c (kernelBound H) hR hc hc1
    (priorKernelSetup H hk) h0 hdirr n hn gamma eg em hg hg1 hem heg heps
  apply le_trans (ENNReal.ofReal_le_ofReal ?_) hlower
  have hsqrt : Real.sqrt (Real.log (1/gamma)/(8*n)) =
      Real.sqrt (Real.log (1/gamma)/n) / Real.sqrt 8 := by
    have hlog : 0 ≤ Real.log (1/gamma) :=
      Real.log_nonneg ((le_div_iff₀ hg).mpr (by linarith))
    rw [← Real.sqrt_div (div_nonneg hlog (Nat.cast_nonneg n))]
    congr 1
    ring
  rw [hsqrt]
  dsimp only [a]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 1/2)
  apply le_min
  · calc
      min (1/B) (1/Real.sqrt 8) * min eg (Real.sqrt (Real.log (1/gamma)/n))
          ≤ (1/B) * eg := mul_le_mul (min_le_left _ _) (min_le_left _ _)
            (le_min heg (Real.sqrt_nonneg _)) (by positivity)
      _ = eg/B := by ring
  · calc
      min (1/B) (1/Real.sqrt 8) * min eg (Real.sqrt (Real.log (1/gamma)/n))
          ≤ (1/Real.sqrt 8) * Real.sqrt (Real.log (1/gamma)/n) :=
            mul_le_mul (min_le_right _ _) (min_le_right _ _)
              (le_min heg (Real.sqrt_nonneg _)) (by positivity)
      _ = Real.sqrt (Real.log (1/gamma)/n)/Real.sqrt 8 := by ring

end
end Papers.CateLrNov22
