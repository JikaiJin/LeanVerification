module
public import Papers.CateLrNov22.Prior.Helpers.RKHSProcessReduction

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory TopologicalSpace
open scoped ENNReal BigOperators
variable {X H : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
/-- If [the joint probability law has covariate marginal equal to the population law](hyp:hmarginal), [the RKHS is separable and its scalar kernel is continuous with a nonnegative, finite diagonal bound equal to the supremum of its square-root diagonal values](hyp:hkernel), [the noise coordinate is measurable and almost surely bounded in absolute value by a nonnegative constant](hyp:hnoise), and [the Hilbert-ball radius is positive](hyp:hR) and [the localization radius is positive](hyp:hrho), then [the differences from any fixed center in the Hilbert ball, localized by their population L² norm, admit one countable subclass preserving the centered, Rademacher, and ghost suprema, including both signs, at every sample size; the original centered, Rademacher, ghost, and leave-one-out suprema are measurable](goal). -/
lemma measurability (PX : Measure X) [IsProbabilityMeasure PX] (P : Measure (X × ℝ))
    [IsProbabilityMeasure P] (hmarginal : P.map Prod.fst = PX) (kappa R A rho : ℝ)
    (hkernel : assumption_measurability_kernel (X := X) (H := H) kappa)
    (hnoise : assumption_measurability_noise P Prod.snd A) (hR : 0 < R) (hrho : 0 < rho)
    (center : rkhs_ball H R) :
    let V := ballRademacherLocalization PX R center rho hrho
    assumption_pin_36 P PX V rho := by
  classical
  let : SeparableSpace H := hkernel.1.some
  let : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  let T := {theta : H // ‖theta‖ ≤ R ∧
    normBound PX 2 (fun x => theta x - center.element.1 x) rho}
  let F (t : T) (x : X) : ℝ := t.1 x - center.element.1 x
  have hV : ballRademacherLocalization PX R center rho hrho = Set.range F := by
    ext f
    constructor
    · rintro ⟨⟨theta, ht, rfl⟩, hb⟩
      exact ⟨⟨theta, ht, hb⟩, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨⟨t.1, t.2.1, rfl⟩, t.2.2⟩
  have hFm (t : T) : Measurable (F t) := by
    have hm (f : H) : Measurable (fun x => f x) :=
      (StatLean.NonparametricStatistics.continuous_coe_of_continuous_scalarKernel
        hkernel.2.1 f).measurable
    exact (hm t.1).sub (hm center.element.1)
  have hFc (x : X) : Continuous (fun t : T => F t x) := by
    exact ((RKHS.continuous_eval x).comp continuous_subtype_val).sub continuous_const
  have hkn (x : X) : ‖StatLean.NonparametricStatistics.kernelFun H x‖ ≤ kappa := by
    have heq : ‖StatLean.NonparametricStatistics.kernelFun H x‖ =
        Real.sqrt (StatLean.NonparametricStatistics.scalarKernel H x x) := by
      rw [StatLean.NonparametricStatistics.scalarKernel_eq_inner,
        real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [heq]
    exact hkernel.2.2.2.1 x
  have heval (f : H) (x : X) : |f x| ≤ kappa * ‖f‖ := by
    exact (StatLean.NonparametricStatistics.norm_apply_le f x).trans
      (mul_le_mul_of_nonneg_right (hkn x) (norm_nonneg f))
  let B := 2 * kappa * R
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (by norm_num) hkernel.2.2.1) hR.le
  have hFb (t : T) (x : X) : |F t x| ≤ B := by
    have hcenter : ‖center.element.1‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using center.element.2
    calc
      |F t x| ≤ |t.1 x| + |center.element.1 x| := abs_sub _ _
      _ ≤ kappa * ‖t.1‖ + kappa * ‖center.element.1‖ :=
        add_le_add (heval t.1 x) (heval center.element.1 x)
      _ ≤ kappa * R + kappa * R := add_le_add
        (mul_le_mul_of_nonneg_left t.2.1 hkernel.2.2.1)
        (mul_le_mul_of_nonneg_left hcenter hkernel.2.2.1)
      _ = B := by dsimp [B]; ring
  dsimp only
  rw [hV]
  apply pin36_range_of_continuous P PX rho F (fun t => t.2.2) hFm hFc
  intro j
  let G (t : T) (z : X × ℝ) : ℝ :=
    if j = 0 then F t z.1 else if j = 1 then (F t z.1)^2 else z.2 * F t z.1
  have hGm (t : T) : Measurable (G t) := by
    dsimp [G]
    split_ifs <;> fun_prop
  have hGc (z : X × ℝ) : Continuous (fun t => G t z) := by
    dsimp [G]
    split_ifs <;> fun_prop
  have hdom (t : T) : ∀ᵐ z ∂P, |G t z| ≤ B + B^2 + A*B := by
    filter_upwards [hnoise.2.2] with z hz
    have hf := hFb t z.1
    have hs : |(F t z.1)^2| ≤ B^2 := by
      simpa only [pow_two, abs_mul] using mul_le_mul hf hf (abs_nonneg _) hB
    have hn : |z.2 * F t z.1| ≤ A*B := by
      rw [abs_mul]
      exact mul_le_mul hz hf (abs_nonneg _) hnoise.2.1
    dsimp [G]
    split_ifs
    · exact hf.trans (by nlinarith [sq_nonneg B, mul_nonneg hnoise.2.1 hB])
    · exact hs.trans (by nlinarith [mul_nonneg hnoise.2.1 hB])
    · exact hn.trans (by nlinarith [sq_nonneg B])
  exact MeasureTheory.continuous_of_dominated
    (fun t => (hGm t).aestronglyMeasurable) hdom (integrable_const _)
    (Filter.Eventually.of_forall hGc)
end Papers.CateLrNov22.Prior
