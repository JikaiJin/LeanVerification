module
public import Papers.CateLrNov22.Prior.T7
public import Papers.CateLrNov22.Prior.Helpers.BinaryRealization
public import Papers.CateLrNov22.Prior.Helpers.BLPLearners
public import Papers.CateLrNov22.Prior.Helpers.GlobalRiskTransfer
public import Papers.CateLrNov22.Prior.Helpers.BLPMinimaxUpper

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

/-- For [a population norm exponent](hyp:r) [at least two](hyp:hr),
[positive overlap](hyp:hc) [below one quarter](hyp:hc1), and
[positive confidence error](hyp:hg) [below one half](hyp:hg1), [there are positive
comparison constants and a positive radius threshold such that, for measurable
features in positive dimension satisfying positive definite covariance, whitened
isotropy, directional subgaussian bounds and their exponential-integral formula,
and the conditional signed-feature bound at infinite exponent, and for measurable reference
families with overlap c containing the constant pair, the global BLP minimax risk
is comparable to the smaller of the regression radius and the sum of the square
root of feature dimension over sample size and the BLP product functional at half
radii and caps c/4 and c/8; this holds for small nonnegative radii and sample sizes
above a constant times feature dimension, and switching between the reference and
any admissible reference BLP estimator attains the upper bound](goal). -/
theorem lr_blp_minimax (r : ℝ≥0∞) (hr : 2 ≤ r) (c gamma K2 Kbar : ℝ)
    (hc : 0 < c) (hc1 : c < 1/4) (hg : 0 < gamma) (hg1 : gamma < 1/2) :
    ∃ a b eps0 Cgamma : ℝ, 0 < a ∧ 0 < b ∧ 0 < eps0 ∧ 0 < Cgamma ∧
    ∀ (d k : ℕ) (hd : 1 ≤ d) (eta : Cube d → Euclid k) (heta : Measurable eta),
      assumption_lr_blp_feature_covariance (cubeMeasure d) eta →
      assumption_eta_tails_isotropy (cubeMeasure d) eta →
      assumption_eta_tails_subgaussian (cubeMeasure d) eta K2 →
      assumption_lr_blp_minimax_infty (cubeMeasure d) eta r Kbar →
      assumption_pin_16 (cubeMeasure d) eta →
    ∀ C : {C : Set (Candidate (Cube d)) // constantPair (Cube d) ∈ C},
      reference_family c C → (∀ ref ∈ C.1, measurablePair ref) →
    ∀ n : ℕ, 1 ≤ n → Cgamma*k ≤ n → ∀ eg em : ℝ,
      0 ≤ eg → eg ≤ eps0 → 0 ≤ em → em ≤ eps0 →
      let product := blp_product (cubeMeasure d) eta r (em/2) (eg/2) (c/4) (c/8)
      let scale := min (ENNReal.ofReal eg) (ENNReal.ofReal (Real.sqrt (k/(n : ℝ)))+product)
      let proj := featureProjection (cubeMeasure d) eta
      ENNReal.ofReal a*scale ≤ blp_global_risk eta C.1 n gamma r c eg em ∧
      blp_global_risk eta C.1 n gamma r c eg em ≤ ENNReal.ofReal b*scale ∧
      (∀ (T : Candidate (Cube d) → Sample (Cube d) n → Euclid k)
        (hT : referenceBLPAdmissible eta c n T),
        procedureRisk n gamma r c eg em C.1 proj
          (switchProcedure n eg (Real.sqrt (k/(n : ℝ))+product.toReal) proj (referenceBLP eta c n T hT)) ≤
            ENNReal.ofReal b*scale) := by
  -- This assembly still depends on the admitted sampling branch of lr_blp in T7.
  have hLower : ∃ a eps0 Cgamma : ℝ, 0 < a ∧ 0 < eps0 ∧ 0 < Cgamma ∧
      ∀ (d k : ℕ) (hd : 1 ≤ d) (eta : Cube d → Euclid k), Measurable eta →
        assumption_lr_blp_feature_covariance (cubeMeasure d) eta →
        assumption_eta_tails_isotropy (cubeMeasure d) eta →
        assumption_eta_tails_subgaussian (cubeMeasure d) eta K2 →
        assumption_lr_blp_minimax_infty (cubeMeasure d) eta r Kbar →
      ∀ C : {C : Set (Candidate (Cube d)) // constantPair (Cube d) ∈ C},
      ∀ n : ℕ, 1 ≤ n → Cgamma*k ≤ n → ∀ eg em : ℝ,
        0 ≤ eg → eg ≤ eps0 → 0 ≤ em →
        ENNReal.ofReal a * min (ENNReal.ofReal eg)
          (ENNReal.ofReal (Real.sqrt (k/(n : ℝ))) +
            blp_product (cubeMeasure d) eta r (em/2) (eg/2) (c/4) (c/8)) ≤
          blp_global_risk eta C.1 n gamma r c eg em := by
    have hprop := lr_blp 1 le_rfl K2 c 1
    obtain ⟨cs, eps0, n0, hcs, heps, hn0, hsample⟩ :=
      hprop.2.2.2 r hr c gamma Kbar hc hc1 hg hg1
    let a := min (1/8 : ℝ) (cs/2)
    have ha : 0 < a := lt_min (by norm_num) (half_pos hcs)
    refine ⟨a, eps0, n0, ha, heps, hn0, ?_⟩
    intro d k hd eta heta hcov hiso htail hinfty C n hn hnlarge eg em heg hegE hem
    by_cases heg0 : eg = 0
    · simp [heg0]
    have hmom : assumption_lr_blp_second_moments (cubeMeasure d) eta :=
      ⟨feature_memLp_of_posDef _ eta heta hcov, rfl⟩
    let R := blp_global_risk eta C.1 n gamma r c eg em
    let E := ENNReal.ofReal eg
    let S := ENNReal.ofReal (Real.sqrt (k/(n : ℝ)))
    let P := blp_product (cubeMeasure d) eta r (em/2) (eg/2) (c/4) (c/8)
    have htransfer := local_minimax_le_sa_global (n := n) gamma r c eg em C.1
      (constantPair (Cube d)) C.2 (featureProjection (cubeMeasure d) eta)
    have hP : (1/4 : ℝ≥0∞)*P ≤ R :=
      (hprop.2.1 d k hd eta heta hcov hmom r hr c gamma eg em
        hc hc1 hg hg1 heg hem n hn).trans htransfer
    have hS : ENNReal.ofReal cs * min E S ≤ R := by
      have h := (hsample d k hd eta heta hcov ⟨rfl, hiso, htail, hinfty.2⟩
        n hn hnlarge eg em (lt_of_le_of_ne heg (Ne.symm heg0)) hegE hem).trans htransfer
      simpa only [R, E, S, blp_global_risk, ENNReal.ofReal_mul hcs.le, ENNReal.ofReal_min] using h
    have hmin : min E (S+P) ≤ min E S + P := by
      rcases le_total E S with h | h
      · rw [min_eq_left h]
        exact (min_le_left _ _).trans (le_add_of_nonneg_right (bot_le : (0 : ℝ≥0∞) ≤ P))
      · rw [min_eq_right h]
        exact min_le_right _ _
    have haS : ENNReal.ofReal a ≤ (1/2 : ℝ≥0∞)*ENNReal.ofReal cs := by
      have h := ENNReal.ofReal_le_ofReal (min_le_right (1/8 : ℝ) (cs/2))
      simpa only [a, div_eq_mul_inv, ENNReal.ofReal_mul hcs.le,
        ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
        ENNReal.ofReal_ofNat, mul_comm, one_mul] using h
    have haP : ENNReal.ofReal a ≤ (1/2 : ℝ≥0∞)*(1/4 : ℝ≥0∞) := by
      calc
        _ ≤ ENNReal.ofReal (1/8 : ℝ) := ENNReal.ofReal_le_ofReal (min_le_left _ _)
        _ = _ := by
          norm_num [ENNReal.ofReal_div_of_pos, div_eq_mul_inv, ← ENNReal.mul_inv]
    calc
      ENNReal.ofReal a * min E (S+P) ≤ ENNReal.ofReal a * (min E S + P) :=
        mul_le_mul' le_rfl hmin
      _ = ENNReal.ofReal a * min E S + ENNReal.ofReal a * P := mul_add _ _ _
      _ ≤ (1/2 : ℝ≥0∞)*(ENNReal.ofReal cs*min E S) +
          (1/2 : ℝ≥0∞)*((1/4 : ℝ≥0∞)*P) := by
        simpa only [mul_assoc] using add_le_add
          (mul_le_mul' haS (le_refl (min E S))) (mul_le_mul' haP (le_refl P))
      _ = (1/2 : ℝ≥0∞)*(ENNReal.ofReal cs*min E S + (1/4 : ℝ≥0∞)*P) :=
        (mul_add _ _ _).symm
      _ ≤ (1/2 : ℝ≥0∞)*(R+R) := mul_le_mul' le_rfl (add_le_add hS hP)
      _ = R := by
        rw [← two_mul, ← mul_assoc]
        norm_num only [one_div]
        rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  obtain ⟨a, epsA, CA, ha, hepsA, hCA, hLower⟩ := hLower
  -- The upper assembly uses the source BLP observation bound through its actual binary law.
  have hUpper : ∃ b epsB CB : ℝ, 0 < b ∧ 0 < epsB ∧ 0 < CB ∧
      ∀ (d k : ℕ) (hd : 1 ≤ d) (eta : Cube d → Euclid k) (heta : Measurable eta),
        assumption_lr_blp_feature_covariance (cubeMeasure d) eta →
        assumption_eta_tails_isotropy (cubeMeasure d) eta →
        assumption_eta_tails_subgaussian (cubeMeasure d) eta K2 →
        assumption_lr_blp_minimax_infty (cubeMeasure d) eta r Kbar →
        assumption_pin_16 (cubeMeasure d) eta →
      ∀ C : {C : Set (Candidate (Cube d)) // constantPair (Cube d) ∈ C},
        reference_family c C → (∀ ref ∈ C.1, measurablePair ref) →
      ∀ n : ℕ, 1 ≤ n → CB*k ≤ n → ∀ eg em : ℝ,
        0 ≤ eg → eg ≤ epsB → 0 ≤ em → em ≤ epsB →
        let product := blp_product (cubeMeasure d) eta r (em/2) (eg/2) (c/4) (c/8)
        let scale := min (ENNReal.ofReal eg)
          (ENNReal.ofReal (Real.sqrt (k/(n : ℝ)))+product)
        let proj := featureProjection (cubeMeasure d) eta
        blp_global_risk eta C.1 n gamma r c eg em ≤ ENNReal.ofReal b*scale ∧
        (∀ (T : Candidate (Cube d) → Sample (Cube d) n → Euclid k)
          (hT : referenceBLPAdmissible eta c n T),
          procedureRisk n gamma r c eg em C.1 proj
            (switchProcedure n eg (Real.sqrt (k/(n : ℝ))+product.toReal) proj
              (referenceBLP eta c n T hT)) ≤ ENNReal.ofReal b*scale) := by
    obtain ⟨b, CB, hb, hCB, hupper⟩ := blp_global_minimax_upper r hr c gamma K2
      hc hc1 hg hg1
    refine ⟨b, 1, CB, hb, zero_lt_one, hCB, ?_⟩
    intro d k hd eta heta hcov hiso htail hinfty hpin C hfamily hmeas n hn hnlarge
      eg em heg hegE hem hemE
    exact hupper d k hd eta heta hcov hiso htail hpin C hfamily hmeas n hn hnlarge
      eg em heg hem
  obtain ⟨b, epsB, CB, hb, hepsB, hCB, hUpper⟩ := hUpper
  refine ⟨a, b, min epsA epsB, max CA CB, ha, hb, lt_min hepsA hepsB,
    lt_max_of_lt_left hCA, ?_⟩
  intro d k hd eta heta hcov hiso htail hinfty hpin C hfamily hmeas n hn hnlarge
    eg em heg hegE hem hemE
  have hCAk : CA*k ≤ n :=
    (mul_le_mul_of_nonneg_right (le_max_left CA CB) (Nat.cast_nonneg k)).trans hnlarge
  have hCBk : CB*k ≤ n :=
    (mul_le_mul_of_nonneg_right (le_max_right CA CB) (Nat.cast_nonneg k)).trans hnlarge
  exact ⟨hLower d k hd eta heta hcov hiso htail hinfty C n hn hCAk eg em
      heg (hegE.trans (min_le_left _ _)) hem,
    hUpper d k hd eta heta hcov hiso htail hinfty hpin C hfamily hmeas n hn hCBk
      eg em heg (hegE.trans (min_le_right _ _)) hem (hemE.trans (min_le_right _ _))⟩

end
end Papers.CateLrNov22.Prior
