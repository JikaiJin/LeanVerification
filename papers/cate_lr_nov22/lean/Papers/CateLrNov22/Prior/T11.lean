module
public import Papers.CateLrNov22.Prior.T1

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
/-- In [positive dimension](hyp:hd), for [a population norm exponent](hyp:r), assume
[a positive RKHS radius](hyp:hR), [positive overlap](hyp:hc)
[below one quarter](hyp:hc1), [positive confidence error](hyp:hg)
[below one half](hyp:hg1), [the separable continuous-kernel RKHS setup with bounded
kernel diagonal](hyp:hk), and [an exponent at least four with either polynomial
capacity, interpolation, and tiled packets or the Gaussian assumptions, using the
corresponding sampling scale](hyp:hcase). For [a reference family containing the
constant pair](hyp:C) [whose propensities and outcome regressions lie between twice
c and one minus twice c](hyp:hfamily) [whose pairs are measurable](hyp:hmeas),
[the global projected-CATE minimax risk is bounded above and below by positive
constant multiples of the smaller of the regression radius and the sampling scale
plus the product of the nuisance radii, for sufficiently large samples and small
nonnegative nuisance radii](goal). -/
theorem l4_rates (hd : 1 ≤ d) (r : ℝ≥0∞) (R c gamma kappa : ℝ)
    (hR : 0 < R) (hc : 0 < c) (hc1 : c < 1/4) (hg : 0 < gamma) (hg1 : gamma < 1/2)
    (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data}) (p cLambda CLambda CInfinity sigma : ℝ) (sc : Scales)
    (hcase : assumption_pin_9 (mercer_system (cubeMeasure d) eigen) r R p cLambda CLambda CInfinity sigma sc)
    (C : {C : Set (Candidate (Cube d)) // constantPair (Cube d) ∈ C})
    (hfamily : reference_family c C) (hmeas : ∀ ref ∈ C.1, measurablePair ref) :
    ∃ a b eps0 : ℝ, 0 < a ∧ 0 < b ∧ 0 < eps0 ∧ ∃ n0 : ℕ,
    ∀ n : ℕ, n0 ≤ n → 1 ≤ n → ∀ eg em : ℝ, 0 ≤ eg → eg ≤ eps0 → 0 ≤ em → em ≤ eps0 →
      let risk := sa_global_risk n gamma r c eg em C.1 (ballProjection H kappa R hk hR)
      ENNReal.ofReal (a*min eg (sc.1 n+eg*em)) ≤ risk ∧ risk ≤ ENNReal.ofReal (b*min eg (sc.1 n+eg*em)) := by
  have hr : (2 : ℝ≥0∞) ≤ r := (by norm_num : (2 : ℝ≥0∞) ≤ 4).trans hcase.1
  have hcanonical : assumption_pin_2 (mercer_system (cubeMeasure d) eigen)
      r R p cLambda CLambda CInfinity sigma (sc.1, fun eg em => eg*em) := by
    rcases hcase.2 with ⟨hcap, hinfty, htiled, hs⟩ | ⟨hgauss, hs⟩
    · exact Or.inl ⟨⟨hcap, hinfty, Or.inl htiled⟩, hs,
        fun eg em _ _ => (polynomialNuisance_of_four_le r hcase.1 eg em R p).symm⟩
    · exact Or.inr ⟨hgauss, hs,
        fun eg em _ _ => (gaussianNuisance_of_four_le r hcase.1 eg em R d).symm⟩
  obtain ⟨a, b, eps0, ha, hb, heps, n0, hbound⟩ :=
    lr_minimax hd r hr R c gamma 1 kappa hR hc hc1 hg hg1 zero_lt_one
      hk eigen p cLambda CLambda CInfinity sigma C hfamily hmeas
      (sc.1, fun eg em => eg*em) hcanonical
  refine ⟨a, b, eps0, ha, hb, heps, n0, ?_⟩
  intro n hn hn1 eg em heg hegE hem hemE
  have h := hbound n hn hn1 eg em heg hegE hem hemE
  exact ⟨h.1, h.2.1⟩

end
end Papers.CateLrNov22.Prior
