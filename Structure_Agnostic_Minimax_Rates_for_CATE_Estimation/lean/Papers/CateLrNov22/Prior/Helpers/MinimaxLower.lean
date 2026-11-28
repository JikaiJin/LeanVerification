module
public import Papers.CateLrNov22.Prior.T5
public import Papers.CateLrNov22.Prior.Helpers.GlobalRiskTransfer

/-! The fixed-reference to global-risk transfer and the minimax lower assembly.
The two risk definitions use precisely the same projected loss. The nuisance radii may both vanish.
-/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal
noncomputable section

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

/-- Suppose [the covariate dimension is at least one](hyp:hd), [the nuisance norm
exponent r](hyp:r) [is at least two](hyp:hr), [R is positive](hyp:hR),
[c is positive](hyp:hc), [c is less than one quarter](hyp:hc1),
[gamma is positive](hyp:hg), [gamma is less than one half](hyp:hg1), and
[the RKHS setup holds with kernel bound kappa](hyp:hk). Under [the polynomial or
Gaussian kernel case with its specified sampling and nuisance scales](hyp:hcase),
for [any reference class C containing the constant pair](hyp:C), [there are positive
constants a and eps0 and a sample-size threshold such that, for all larger positive
sample sizes and both nuisance radii between zero and eps0, the global minimax
quantile risk is at least a times the minimum of the outcome radius and the sum
of the sampling and nuisance scales](goal). -/
lemma rkhs_global_minimax_lower (hd : 1 ≤ d) (r : ℝ≥0∞) (hr : 2 ≤ r)
    (R c gamma kappa : ℝ) (hR : 0 < R) (hc : 0 < c) (hc1 : c < 1 / 4)
    (hg : 0 < gamma) (hg1 : gamma < 1 / 2) (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
    (p cLambda CLambda CInfinity sigma : ℝ) (sc : Scales)
    (hcase : assumption_pin_2 (mercer_system (cubeMeasure d) eigen)
      r R p cLambda CLambda CInfinity sigma sc)
    (C : {C : Set (Candidate (Cube d)) // constantPair (Cube d) ∈ C}) :
    ∃ a eps0 : ℝ, 0 < a ∧ 0 < eps0 ∧ ∃ n0 : ℕ,
    ∀ n : ℕ, n0 ≤ n → 1 ≤ n → ∀ eg em : ℝ,
      0 ≤ eg → eg ≤ eps0 → 0 ≤ em → em ≤ eps0 →
      ENNReal.ofReal (a * min eg (sc.1 n + sc.2 eg em)) ≤
        sa_global_risk n gamma r c eg em C.1 (ballProjection H kappa R hk hR) := by
  obtain ⟨a, eps0, ha, heps, n0, hbound⟩ := lr_rkhs_matching_lower hd r hr
    R c gamma 1 kappa hR hc hc1 hg hg1 zero_lt_one hk eigen
    p cLambda CLambda CInfinity sigma sc hcase
  refine ⟨a, eps0, ha, heps, n0, ?_⟩
  intro n hn hn1 eg em heg hegE hem hemE
  have hlocal := (hbound n hn hn1 gamma hg le_rfl eg em heg hegE hem hemE).1
  have hS : 0 ≤ sc.1 n := (samplingScale_pos _ r R p cLambda CLambda CInfinity
    sigma hR sc hcase n hn1).le
  have hN : 0 ≤ sc.2 eg em := by
    rcases hcase with ⟨hp, hs⟩ | ⟨hgau, hs⟩ <;> rw [hs.2 eg em heg hem]
    · exact sourcePolynomialNuisance_nonneg r eg em hr heg hem R p hR hp.1.1 hp.1.2.1
    · exact sourceGaussianNuisance_nonneg r eg em hr heg hem R hR d
  have hrate : min eg (sc.1 n + sc.2 eg em) ≤
      min eg (sc.1 n + Real.sqrt (Real.log (1/gamma)/n)) + sc.2 eg em := by
    calc
      _ ≤ min eg (sc.1 n) + min eg (sc.2 eg em) :=
        matching_lower_min_add eg (sc.1 n) (sc.2 eg em) heg hS hN
      _ ≤ min eg (sc.1 n + Real.sqrt (Real.log (1/gamma)/n)) + sc.2 eg em :=
        add_le_add (min_le_min_left eg (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
          (min_le_right _ _)
  exact ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hrate ha.le)).trans hlocal).trans
    (local_minimax_le_sa_global gamma r c eg em C.1 (constantPair (Cube d)) C.2
      (ballProjection H kappa R hk hR))

end
end Papers.CateLrNov22.Prior
