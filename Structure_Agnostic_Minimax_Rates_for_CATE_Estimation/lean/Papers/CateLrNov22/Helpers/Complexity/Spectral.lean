module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Concentration.Definitions
public import Papers.CateLrNov22.Helpers.Kernel
public import Papers.CateLrNov22.Prior.Helpers.ProcessDefinitions
public import Papers.CateLrNov22.Prior.Helpers.CrossFitFixedLoss

/-! Current paper statements over the preserved Prior development. -/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open StatLean.NonparametricStatistics
open scoped ENNReal BigOperators Topology
noncomputable section

-- @node: projectedNativeCenterExists
/-- Under [the RKHS kernel setup assumptions](hyp:hk), with [positive ball radius](hyp:hR), [the population L2 projection of any square-integrable target onto the image of the RKHS ball is represented by an element of that ball](goal). -/
lemma projectedNativeCenterExists {d : ℕ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
    (hk : Assumptions.rkhsSetup H) (R : ℝ) (hR : 0 < R) (theta0 : L2 (cubeMeasure d)) :
    ∃ center : Prior.rkhs_ball H R,
      Prior.kernelL2 (cubeMeasure d) center.element.1 =
        Prior.ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR theta0 := by
  let target := Prior.ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR
  have hmem : target theta0 ∈ target.1 :=
    Causalean.Mathlib.Analysis.convexProj_mem target.1 target.2.1
      target.2.2.1 target.2.2.2 theta0
  obtain ⟨f, hf, heq⟩ := hmem
  exact ⟨⟨⟨f, by simpa only [Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq] using hf⟩⟩, heq⟩

/-- For [an RKHS on the cube](hyp:H) [satisfying the kernel setup assumptions](hyp:hk), [a ball radius](hyp:R) [that is positive](hyp:hR), and [a population L2 target](hyp:theta0), the [projected center](goal) is a chosen element of the RKHS ball representing the target's population L2 projection onto the image of that ball. -/
def projectedNativeCenter {d : ℕ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
    (hk : Assumptions.rkhsSetup H) (R : ℝ) (hR : 0 < R) (theta0 : L2 (cubeMeasure d)) :=
  Classical.choose (projectedNativeCenterExists H hk R hR theta0)

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

/-- Under [the RKHS kernel setup assumptions](hyp:hk) and [a positive ball radius](hyp:hR), [every difference between a function in the RKHS ball and a fixed center in that ball is square-integrable under the cube measure](goal). -/
lemma shiftedBall_memLp (R : ℝ) (hk : Assumptions.rkhsSetup H) (hR : 0 < R)
    (center : Prior.rkhs_ball H R) :
    ∀ f ∈ {f : Cube d → ℝ | ∃ theta : H, ‖theta‖ ≤ R ∧
      f = fun x => theta x-center.element.1 x}, MemLp f 2 (cubeMeasure d) := by
  have hc := Prior.master_shifted_ball_class (kernelBound H) R (priorKernelSetup H hk) hR center
  intro f hf
  exact MemLp.of_bound (hc.2.2.1 f hf).aestronglyMeasurable (2*kernelBound H*R)
    (hc.2.2.2.2.mono (fun x hx => by simpa only [Real.norm_eq_abs] using hx f hf))

-- PRIOR: Papers.CateLrNov22.Prior.crit_spectral
-- @node: lem:crit-spectral
/-- Under [the RKHS kernel setup assumptions](hyp:hk), with [positive ball radius](hyp:hR), [positive localization radius](hyp:hrho), and [positive sample size](hyp:hN), [the expected absolute Rademacher average of the ball localized around a projected population L2 target is at most the square root of twice the sum of the smaller of the squared localization radius and four times the squared ball radius times each Mercer eigenvalue, divided by sample size](goal). -/
lemma Results.critSpectral (R : ℝ) (hk : Assumptions.rkhsSetup H)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer (cubeMeasure d) data})
     (hR : 0 < R)
     (theta0 : L2 (cubeMeasure d))
    (rho : ℝ) (hrho : 0 < rho) (N : ℕ) (hN : 1 ≤ N) :
    let data := mercer_system (cubeMeasure d) eigen
    rademacherAverage (cubeMeasure d) N
      (ballRademacherLocalization (cubeMeasure d) R (projectedNativeCenter H hk R hR theta0) rho hrho)
      (fun f hf => shiftedBall_memLp R hk hR _ f hf.1)
      (fun f hf => (Prior.master_shifted_ball_class (kernelBound H) R
        (priorKernelSetup H hk) hR _).2.2.1 f hf.1) ≤
    ENNReal.ofReal (Real.sqrt 2 * Real.sqrt ((∑' j, min (rho^2) (4*R^2*data.1 j))/(N : ℝ))) := by
  let center := projectedNativeCenter H hk R hR theta0
  let V : Set (Cube d → ℝ) :=
    {f | ∃ theta : H, ‖theta‖ ≤ R ∧ f = fun x => theta x-center.element.1 x}
  have hfinite := Prior.rademacherAverage_finite (cubeMeasure d) V (2*kernelBound H*R)
    (Prior.master_shifted_ball_class (kernelBound H) R (priorKernelSetup H hk) hR center) N hN
  have hmono : rademacherAverage (cubeMeasure d) N
      (ballRademacherLocalization (cubeMeasure d) R center rho hrho)
        (fun f hf => shiftedBall_memLp R hk hR center f hf.1)
        (fun f hf => (Prior.master_shifted_ball_class (kernelBound H) R
          (priorKernelSetup H hk) hR center).2.2.1 f hf.1) ≤
      rademacherAverage (cubeMeasure d) N V (shiftedBall_memLp R hk hR center)
        (Prior.master_shifted_ball_class (kernelBound H) R (priorKernelSetup H hk) hR center).2.2.1 := by
    apply lintegral_mono
    intro s
    apply Finset.sum_le_sum
    intro eps _
    apply ENNReal.div_le_div_right
    apply iSup_le
    intro f
    exact le_iSup_of_le (⟨f.1, f.2.1⟩ : V) le_rfl
  have hne : rademacherAverage (cubeMeasure d) N
      (ballRademacherLocalization (cubeMeasure d) R center rho hrho)
        (fun f hf => shiftedBall_memLp R hk hR center f hf.1)
        (fun f hf => (Prior.master_shifted_ball_class (kernelBound H) R
          (priorKernelSetup H hk) hR center).2.2.1 f hf.1) ≠ ⊤ :=
    ne_top_of_le_ne_top hfinite.ne hmono
  have hbound := Prior.crit_spectral (kernelBound H) R (priorKernelSetup H hk)
    eigen hR eigen.2.2.2.2.2.2.1 center rho hrho N hN
  exact (ENNReal.ofReal_toReal hne).symm.trans_le (ENNReal.ofReal_le_ofReal hbound)

end
end Papers.CateLrNov22
