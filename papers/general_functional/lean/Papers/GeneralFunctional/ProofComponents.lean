module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Components of the revised general functional estimation manuscript

These declarations check particular identities and implications used by the
paper. They do not assert that the minimax theorems have been formalized.
Source references identify the intended use; measure construction, nuisance
identification, Hellinger bounds, and all example-level lower bounds still
require separate faithful Lean statements and proofs.
-/

public section
namespace Papers.GeneralFunctional

open MeasureTheory

/-- Under [the sign identity s squared equals one](hyp:hs), [the displayed ATE cell-eleven density expression is affine in the sign with the stated coefficient](goal). This is scalar algebra for all remaining real parameters. Paper anchor: Lemma `lemma:mixture-dist-equal`, cell (d,y)=(1,1). -/
theorem ate_cell11_affine (m g em eg s : ℝ) (hs : s ^ 2 = 1) :
    (m + em * s) * (g + eg * s * (m - em * s)) =
      m * g + s * (em * g + eg * m ^ 2 - eg * em ^ 2) := by
  linear_combination -eg * em ^ 2 * s * hs

/-- Under [the sign identity s squared equals one](hyp:hs), [the perturbed treatment-arm contrast equals the old contrast plus the displayed sign term minus twice em times eg](goal). Paper anchor: Lemma `lemma:ate-separation`. -/
theorem ate_contrast (m g0 g1 em eg s : ℝ) (hs : s ^ 2 = 1) :
    (g1 + eg * s * (m - em * s)) -
        (g0 + eg * s * (1 - m + em * s)) =
      (g1 - g0) + eg * (s * (2 * m - 1)) - 2 * em * eg := by
  linear_combination -2 * em * eg * hs

/-- Under the probability reference, assume [the old outcome contrast is integrable](hyp:hold), [the signed balancing term is integrable](hyp:hbal), [its integral is zero](hyp:hzero), and [the sign has square one almost everywhere](hyp:hs). Then [the perturbed contrast integral equals the old contrast integral minus twice em times eg](goal). Construction of such a balancing sign is separate. Paper anchor: Lemma `lemma:ate-separation`. -/
theorem ate_separation_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (m g0 g1 sign : X → ℝ) (em eg : ℝ)
    (hold : Integrable (fun x => g1 x - g0 x) μ)
    (hbal : Integrable (fun x => sign x * (2 * m x - 1)) μ)
    (hzero : (∫ x, sign x * (2 * m x - 1) ∂μ) = 0)
    (hs : ∀ᵐ x ∂μ, sign x ^ 2 = 1) :
    (∫ x, (g1 x + eg * sign x * (m x - em * sign x)) -
      (g0 x + eg * sign x * (1 - m x + em * sign x)) ∂μ) =
      (∫ x, g1 x - g0 x ∂μ) - 2 * em * eg := by
  calc
    _ = ∫ x, ((g1 x - g0 x) + eg * (sign x * (2 * m x - 1))) -
        2 * em * eg ∂μ := by
      apply integral_congr_ae
      filter_upwards [hs] with x hx
      exact ate_contrast (m x) (g0 x) (g1 x) em eg (sign x) hx
    _ = _ := by
      have hsum : Integrable
          (fun x => (g1 x - g0 x) + eg * (sign x * (2 * m x - 1))) μ :=
        hold.add (hbal.const_mul eg)
      rw [integral_sub (f := fun x => (g1 x - g0 x) + eg * (sign x * (2 * m x - 1)))
          (g := fun _ => 2 * em * eg) hsum (integrable_const (2 * em * eg)),
        integral_add hold (hbal.const_mul eg), integral_const_mul, hzero]
      simp

/-- If [the first real quantity is nonnegative](hyp:hg) and [it is no larger than the second quantity](hyp:hga), [its square is no larger than their product](goal). Paper anchor: Theorem `thm:main`. -/
theorem square_le_product (g a : ℝ) (hg : 0 ≤ g) (hga : g ≤ a) :
    g ^ 2 ≤ g * a := by
  nlinarith

/-- If [the first real quantity is nonnegative](hyp:hg) and [the second quantity is no larger than the first](hyp:hag), [their product is no larger than the first quantity squared](goal). This is the scalar comparison for the reversed radius order in the non-affine lower-bound argument. -/
theorem product_le_square (g a : ℝ) (hg : 0 ≤ g) (hag : a ≤ g) :
    g * a ≤ g ^ 2 := by
  nlinarith

/-- [The four displayed scalar PLM density increments sum to zero](goal) for every real parameter choice. The density formulas are labeled `eq:plm-pert-p11`--`p00`. This identity alone asserts no positivity or probability-law realization. -/
theorem plm_mass_increment_zero (u v q g theta s sign : ℝ) :
    (u*q-v*g+theta*u*(1-2*g))*s*sign +
    (u*(1-q)+v*g-theta*u*(1-2*g))*s*sign -
    (u*q+v*(1-g)+theta*u*(1-2*g))*s*sign +
    (u*(q-1)+v*(1-g)+theta*u*(1-2*g))*s*sign = 0 := by
  ring

/-- [The two displayed PLM treatment-marginal increments sum to u times s times sign](goal) for every real parameter choice. It is an algebraic identity for the cell-increment formulas. -/
theorem plm_treatment_increment (u v q g theta s sign : ℝ) :
    (u*q-v*g+theta*u*(1-2*g))*s*sign +
    (u*(1-q)+v*g-theta*u*(1-2*g))*s*sign = u*s*sign := by
  ring

/-- [The displayed PLM outcome-marginal increment equals minus v times s times sign](goal) for every real parameter choice. It is an algebraic identity for the cell-increment formulas. -/
theorem plm_outcome_increment (u v q g theta s sign : ℝ) :
    (u*q-v*g+theta*u*(1-2*g))*s*sign -
    (u*q+v*(1-g)+theta*u*(1-2*g))*s*sign = -v*s*sign := by
  ring

/-- Assuming [one minus u squared is nonzero](hyp:hu), [the adjusted PLM slope times the adjusted variance factor minus the original product equals u times v times S](goal). The identity has no positivity requirement on S; it records the separation algebra used after the balance calculation. -/
theorem plm_separation (theta u v S : ℝ) (hu : 1 - u ^ 2 ≠ 0) :
    ((theta + u*v) / (1-u^2)) * ((1-u^2)*S) - theta*S = u*v*S := by
  field_simp
  ring

end Papers.GeneralFunctional

#print axioms Papers.GeneralFunctional.ate_cell11_affine
#print axioms Papers.GeneralFunctional.ate_contrast
#print axioms Papers.GeneralFunctional.ate_separation_integral
#print axioms Papers.GeneralFunctional.square_le_product
#print axioms Papers.GeneralFunctional.product_le_square
#print axioms Papers.GeneralFunctional.plm_mass_increment_zero
#print axioms Papers.GeneralFunctional.plm_treatment_increment
#print axioms Papers.GeneralFunctional.plm_outcome_increment
#print axioms Papers.GeneralFunctional.plm_separation
