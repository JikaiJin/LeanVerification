module
public import Papers.CateLrNov22.Helpers.Linear

/-! Isotropy of the supplied population-whitened features. -/

public section

namespace Papers.CateLrNov22
open MeasureTheory
open scoped BigOperators
noncomputable section

-- @node: linearClass_whitened_isotropy
/-- If [the feature coordinates are square-integrable and their population
second-moment matrix is positive definite](hyp:hlinear), then [population
whitening gives coordinate cross-moments equal to one for matching coordinates
and zero for distinct coordinates](goal). -/
lemma linearClass_whitened_isotropy {X : Type*} [MeasurableSpace X]
    (PX : Measure X) {k : ℕ} (eta : X → Euclid k)
    (hlinear : linearClass PX eta) : Prior.assumption_eta_tails_isotropy PX eta := by
  classical
  let S := Prior.featureCovariance PX eta
  let B := Prior.inverseSqrt S
  have hS : S.PosDef := hlinear.moments.2
  have hB : B.PosDef ∧ B * S * B = 1 := by
    dsimp only [B, Prior.inverseSqrt]
    rw [dif_pos hS]
    exact Classical.choose_spec (Prior.inverseSqrt_exists S hS)
  have hsym : B.transpose = B :=
    (Matrix.isHermitian_iff_isSymm.mp hB.1.isHermitian).eq
  have hi (a b : Fin k) : Integrable (fun x => eta x a * eta x b) PX :=
    (hlinear.moments.1 a).integrable_mul (hlinear.moments.1 b)
  intro i j
  change (∫ x, (∑ a, B i a * eta x a) * (∑ b, B j b * eta x b) ∂PX) = _
  have hterm (a b : Fin k) : Integrable
      (fun x => B i a * B j b * (eta x a * eta x b)) PX :=
    (hi a b).const_mul _
  calc
    _ = ∫ x, ∑ a, ∑ b, B i a * B j b * (eta x a * eta x b) ∂PX := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        ring
    _ = ∑ a, ∑ b, B i a * B j b * S a b := by
      rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hterm a b))]
      apply Finset.sum_congr rfl
      intro a _
      rw [integral_finsetSum _ (fun b _ => hterm a b)]
      simp only [integral_const_mul, S, Prior.featureCovariance]
    _ = (B * S * B.transpose) i j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = if i = j then 1 else 0 := by rw [hsym, hB.2]; rfl

end
end Papers.CateLrNov22
