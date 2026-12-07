module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.BinaryModel
public import Papers.CateLrNov22.Helpers.Linear
public import Papers.CateLrNov22.Helpers.LinearMinimax
public import Papers.CateLrNov22.Helpers.Testing
public import Papers.CateLrNov22.Prior.Helpers.BLPLearners

/-! Current paper statements over the preserved Prior development. -/

public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open scoped ENNReal BigOperators Topology
noncomputable section

-- PRIOR: Papers.CateLrNov22.Prior.lr_blp_minimax
-- @node: thm:lr-blp-minimax
/-- For [a population norm exponent](hyp:r), suppose [the exponent is at least two](hyp:hr), [the overlap margin is positive](hyp:hc) [and below one quarter](hyp:hc1), [the failure probability is positive](hyp:hg) [and below one half](hyp:hg1), and [the comparison factor is positive](hyp:hc0). Then [positive comparison constants, a nuisance-radius cutoff, and a sample-size multiplier exist uniformly over feature dimensions: for measurable features with positive-definite second moments, the sub-Gaussian and essential-supremum feature bounds, and the specified finite moment constants, the global BLP minimax risk over every measurable admissible reference family is comparable to the sum of the smaller of the regression radius and the square root of feature dimension over sample size and the interior BLP product modulus, for sufficiently small nonnegative radii and sample size at least the multiplier times feature dimension; the switching procedure attains the upper bound, and the reference BLP procedure alone does so when the regression radius is at least the comparison factor times the sampling term](goal). -/
theorem Results.lrBlpMinimax (r : ℝ≥0∞) (hr : 2 ≤ r) (c gamma c0 K2 Kbar : ℝ)
    (hc : 0 < c) (hc1 : c < 1/4) (hg : 0 < gamma) (hg1 : gamma < 1/2) (hc0 : 0 < c0) : -- @realizes \gamma(confidence failure parameter strictly between zero and one half) ; @realizes c_0(fixed positive comparison factor for the DR-alone guarantee)
    ∃ a b eps0 Cgamma : ℝ, 0 < a ∧ 0 < b ∧ 0 < eps0 ∧ 0 < Cgamma ∧ -- @realizes C_\gamma(positive sample-size multiplier uniform in feature dimension)
    ∀ (d k : ℕ) (hd : 1 ≤ d) (eta : Cube d → Euclid k), Measurable eta →
      ∀ hlinear : linearClass (cubeMeasure d) eta, Assumptions.etaTails (cubeMeasure d) eta K2 →
      Assumptions.blpInfinityFeature (cubeMeasure d) eta r Kbar →
    ∀ K4 Kr : ℝ≥0∞, Assumptions.bkOwner2 (cubeMeasure d) eta r hlinear hr K4 Kr →
    ∀ C : {C : Set (Prior.Candidate (Cube d)) // Prior.constantPair (Cube d) ∈ C},
      referenceFamily c C → (∀ ref ∈ C.1, Prior.measurablePair ref) →
    ∀ n : ℕ, 1 ≤ n → Cgamma*k ≤ n → ∀ eg em : ℝ,
      0 ≤ eg → eg ≤ eps0 → 0 ≤ em → em ≤ eps0 →
      let product := blpProductInterior (cubeMeasure d) eta r eg em c hlinear
      let scale := min (ENNReal.ofReal eg) (ENNReal.ofReal (Real.sqrt (k/(n : ℝ)))+product)
      let proj := Prior.featureProjection (cubeMeasure d) eta
      ENNReal.ofReal a*scale ≤ blpGlobalRisk eta C.1 n gamma r c eg em ∧
      blpGlobalRisk eta C.1 n gamma r c eg em ≤ ENNReal.ofReal b*scale ∧
      ∀ (T : Prior.Candidate (Cube d) → Sample (Cube d) n → Euclid k)
        (hT : Prior.referenceBLPAdmissible eta c n T),
        Prior.procedureRisk n gamma r c eg em C.1 proj
          (Prior.switchProcedure n eg (Real.sqrt (k/(n : ℝ))+product.toReal) proj
            (Prior.referenceBLP eta c n T hT)) ≤ ENNReal.ofReal b*scale ∧
        (c0*Real.sqrt (k/(n : ℝ)) ≤ eg →
          Prior.procedureRisk n gamma r c eg em C.1 proj (Prior.referenceBLP eta c n T hT) ≤
            ENNReal.ofReal b*scale) := by
  classical
  obtain ⟨a, b, eps0, Cgamma, ha, hb, heps, hC, hprior⟩ :=
    Prior.lr_blp_minimax r hr c gamma K2 Kbar hc hc1 hg hg1
  obtain ⟨A, hA, hDR⟩ := Prior.blp_reference_risk r hr K2 c gamma hc hc1 hg (by linarith)
  let ell := Real.log (8/gamma)
  have hell : 0 ≤ ell := Real.log_nonneg ((le_div_iff₀ hg).2 (by linarith))
  let q := Real.sqrt (1+ell)
  let F := max 2 (4/c) * max (4/c) (16/c^2)
  let B := A * max q F
  let D := 1 + 1/c0
  have hD : 0 < D := by dsimp [D]; positivity
  have hB : 0 < B := mul_pos hA (lt_of_lt_of_le
    (Real.sqrt_pos.2 (by linarith : 0 < 1+ell)) (le_max_left _ _))
  refine ⟨a, max b (B*D), eps0, max Cgamma (A*(1+ell)), ha,
    lt_max_of_lt_left hb, heps, lt_max_of_lt_left hC, ?_⟩
  intro d k hd eta heta hlinear htail hinfty K4 Kr hconstants C hfamily hmeas
    n hn hnlarge eg em heg hegE hem hemE
  have hiso := linearClass_whitened_isotropy (cubeMeasure d) eta hlinear
  have horlicz := linearClass_orlicz_formula (cubeMeasure d) eta heta
  have hfamily' : Prior.reference_family c C := ⟨hfamily.margins⟩
  have hnprior : Cgamma*k ≤ n :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg k)).trans hnlarge
  have h := hprior d k hd eta heta hlinear.moments.2 hiso htail hinfty horlicz
    C hfamily' hmeas n hn hnprior eg em heg hegE hem hemE
  dsimp only at h ⊢
  refine ⟨h.1, h.2.1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl), ?_⟩
  intro T hT
  refine ⟨(h.2.2 T hT).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl), ?_⟩
  intro hsignal
  by_cases hk0 : k = 0
  · subst k
    exact (Prior.blp_procedureRisk_zero_dim eta heta hlinear.moments.2 gamma hg.le
      r c eg em C.1 _).trans bot_le
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsize : A*(k+Real.log (8/gamma)) ≤ n := by
    have hlarge : A*(1+ell)*k ≤ n :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg k)).trans hnlarge
    have hmul := mul_nonneg hell (sub_nonneg.mpr hk)
    dsimp [ell] at *
    nlinarith
  let S := Real.sqrt (k/(n : ℝ))
  let P := blpProductInterior (cubeMeasure d) eta r eg em c hlinear
  have hPfin : P ≠ ⊤ := (Prior.blp_product_finite (cubeMeasure d) eta heta
    hlinear.moments.1 r (eg/2) (em/2) (c/4) (c/8)).ne
  have hP : P ≤ ENNReal.ofReal eg :=
    blpProductInterior_le_radius (cubeMeasure d) eta heta hlinear r hr c eg em hc hc1 heg
  have hPReal : P.toReal ≤ eg := by
    simpa only [ENNReal.toReal_ofReal heg] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hP
  have hconf : Real.sqrt ((k+Real.log (8/gamma))/(n : ℝ)) ≤ q*S := by
    dsimp [q, S]
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 1+ell)]
    apply Real.sqrt_le_sqrt
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hell (sub_nonneg.mpr hk)]) hn0.le
  have hraw := hDR d k hd eta heta hlinear.moments.2 hiso htail horlicz
    C hfamily' hmeas n hn hsize eg em T hT
  have hsum : Prior.procedureRisk n gamma r c eg em C.1
      (Prior.featureProjection (cubeMeasure d) eta) (Prior.referenceBLP eta c n T hT) ≤
      ENNReal.ofReal B * (ENNReal.ofReal S+P) := by
    apply hraw.trans
    have hrescale := Prior.blp_product_upper_rescale (cubeMeasure d) eta r c eg em hc heg hem
    change _ ≤ ENNReal.ofReal F * P at hrescale
    calc
      _ ≤ ENNReal.ofReal A * (ENNReal.ofReal (q*S) + ENNReal.ofReal F*P) :=
        mul_le_mul' le_rfl (add_le_add (ENNReal.ofReal_le_ofReal hconf) hrescale)
      _ ≤ ENNReal.ofReal A * (ENNReal.ofReal (max q F)*ENNReal.ofReal S +
          ENNReal.ofReal (max q F)*P) := by
        rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        exact mul_le_mul' le_rfl (add_le_add
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl))
      _ = _ := by
        rw [← mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hA.le]
  have hreal : S+P.toReal ≤ D*eg := by
    have hs : S ≤ eg/c0 := (le_div_iff₀ hc0).2 (by change S*c0 ≤ eg; simpa only [S, mul_comm] using hsignal)
    dsimp [D]
    calc
      S+P.toReal ≤ eg/c0+eg := add_le_add hs hPReal
      _ = (1+1/c0)*eg := by ring
  have hscale : ENNReal.ofReal S+P ≤ ENNReal.ofReal D *
      min (ENNReal.ofReal eg) (ENNReal.ofReal S+P) := by
    rw [mul_min]
    apply le_min
    · rw [← ENNReal.ofReal_mul hD.le, ← ENNReal.ofReal_toReal hPfin,
        ← ENNReal.ofReal_add (Real.sqrt_nonneg _) ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal hreal
    · exact le_mul_of_one_le_left (bot_le : (0 : ℝ≥0∞) ≤ _) (by
        apply ENNReal.one_le_ofReal.2
        dsimp [D]
        exact le_add_of_nonneg_right (by positivity))
  apply hsum.trans
  calc
    _ ≤ ENNReal.ofReal B * (ENNReal.ofReal D *
        min (ENNReal.ofReal eg) (ENNReal.ofReal S+P)) := mul_le_mul' le_rfl hscale
    _ = ENNReal.ofReal (B*D) * min (ENNReal.ofReal eg) (ENNReal.ofReal S+P) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hB.le]
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl

end
end Papers.CateLrNov22
