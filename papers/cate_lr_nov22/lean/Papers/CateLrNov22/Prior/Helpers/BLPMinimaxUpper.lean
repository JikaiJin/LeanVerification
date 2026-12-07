module
public import Papers.CateLrNov22.Prior.Helpers.BLPUpperObservation

/-! Minimax switching and confidence absorption for the actual BLP learner. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

/-- If [the zero-dimensional features are measurable](hyp:heta) and [their covariance is positive definite](hyp:hcov),
then [the feature projection of every square-integrable function is zero](goal). -/
lemma featureProjection_zero_dim {d : ℕ} (eta : Cube d → Euclid 0) (heta : Measurable eta)
    (hcov : assumption_lr_blp_feature_covariance (cubeMeasure d) eta)
    (f : L2 (cubeMeasure d)) : featureProjection (cubeMeasure d) eta f = 0 := by
  simpa only [Finset.univ_eq_empty, Finset.sum_empty] using
    blp_projection_identity (cubeMeasure d) eta heta hcov f

/-- For [nuisance norm exponent r](hyp:r), if [the zero-dimensional features are measurable](hyp:heta), [their covariance is positive definite](hyp:hcov),
and [the confidence error γ is nonnegative](hyp:hg), then [every reference procedure has projected risk at most zero](goal). -/
lemma blp_procedureRisk_zero_dim {d n : ℕ} (eta : Cube d → Euclid 0) (heta : Measurable eta)
    (hcov : assumption_lr_blp_feature_covariance (cubeMeasure d) eta)
    (gamma : ℝ) (hg : 0 ≤ gamma) (r : ℝ≥0∞) (c eg em : ℝ)
    (C : Set (Candidate (Cube d))) (T : ReferenceProcedure d n) :
    procedureRisk n gamma r c eg em C (featureProjection (cubeMeasure d) eta) T ≤ 0 := by
  refine iSup_le fun ref => iSup_le fun href => iSup_le fun z => ?_
  let : IsProbabilityMeasure (observationLaw (cubeMeasure d) z.pair.1) :=
    observationLaw_probability _ _ z.pair.2.2.2.2.2.2.1
  let : IsProbabilityMeasure (sampleLaw (observationLaw (cubeMeasure d) z.pair.1) n) := by
    unfold sampleLaw
    infer_instance
  have hevent : {s : Sample (Cube d) n |
      ‖featureProjection (cubeMeasure d) eta (T.1 ref s) -
        featureProjection (cubeMeasure d) eta (candidateTarget z.pair.1)‖ ≤ 0} = Set.univ := by
    simp only [featureProjection_zero_dim eta heta hcov, sub_self, norm_zero, le_refl,
      Set.setOf_true]
  have hprob : ENNReal.ofReal (1-gamma) ≤
      sampleLaw (observationLaw (cubeMeasure d) z.pair.1) n {s |
      ‖featureProjection (cubeMeasure d) eta (T.1 ref s) -
        featureProjection (cubeMeasure d) eta (candidateTarget z.pair.1)‖ ≤ 0} := by
    rw [hevent, measure_univ]
    exact ENNReal.ofReal_le_one.mpr (by linarith)
  simpa using nonnegativeQuantile_le_of_probability _ _ _ _ hprob

/-- For [exponent r](hyp:r) [at least two](hyp:hr), [positive c](hyp:hc) [less than one quarter](hyp:hc1),
and [positive confidence error γ](hyp:hg) [less than one half](hyp:hg1),
[there exist positive constants b and CB such that, in every positive covariate dimension, measurable features satisfying
positive-definite feature covariance, whitened isotropy, sub-Gaussian bound K2 and the characterization of directional sub-Gaussian norms
as the infimum of positive scales with squared-exponential moment at most two, and a measurable reference family containing
the constant pair, have the following guarantee for nonnegative nuisance radii and sample size n at least one and CBk:
both the global minimax risk and the risk of every admissible BLP procedure switched to the reference at the specified threshold
are at most b times the smaller of eg and the sum of √(k/n) and the BLP product modulus with radii em/2 and eg/2 and caps c/4 and c/8](goal). -/
lemma blp_global_minimax_upper (r : ℝ≥0∞) (hr : 2 ≤ r) (c gamma K2 : ℝ)
    (hc : 0 < c) (hc1 : c < 1/4) (hg : 0 < gamma) (hg1 : gamma < 1/2) :
    ∃ b CB : ℝ, 0 < b ∧ 0 < CB ∧
    ∀ (d k : ℕ) (hd : 1 ≤ d) (eta : Cube d → Euclid k) (heta : Measurable eta),
      assumption_lr_blp_feature_covariance (cubeMeasure d) eta →
      assumption_eta_tails_isotropy (cubeMeasure d) eta →
      assumption_eta_tails_subgaussian (cubeMeasure d) eta K2 →
      assumption_pin_16 (cubeMeasure d) eta →
    ∀ C : {C : Set (Candidate (Cube d)) // constantPair (Cube d) ∈ C},
      reference_family c C → (∀ ref ∈ C.1, measurablePair ref) →
    ∀ n : ℕ, 1 ≤ n → CB*k ≤ n → ∀ eg em : ℝ, 0 ≤ eg → 0 ≤ em →
      let product := blp_product (cubeMeasure d) eta r (em/2) (eg/2) (c/4) (c/8)
      let scale := min (ENNReal.ofReal eg)
        (ENNReal.ofReal (Real.sqrt (k/(n : ℝ)))+product)
      blp_global_risk eta C.1 n gamma r c eg em ≤ ENNReal.ofReal b*scale ∧
      ∀ (T : Candidate (Cube d) → Sample (Cube d) n → Euclid k)
        (hT : referenceBLPAdmissible eta c n T),
        procedureRisk n gamma r c eg em C.1 (featureProjection (cubeMeasure d) eta)
          (switchProcedure n eg (Real.sqrt (k/(n : ℝ))+product.toReal)
            (featureProjection (cubeMeasure d) eta) (referenceBLP eta c n T hT)) ≤
          ENNReal.ofReal b*scale := by
  classical
  obtain ⟨A,hA,hDR⟩ := blp_reference_risk r hr K2 c gamma hc hc1 hg (by linarith)
  let ell := Real.log (8/gamma)
  have hell : 0 ≤ ell := Real.log_nonneg ((le_div_iff₀ hg).mpr (by linarith))
  let q := Real.sqrt (1+ell)
  let F := max 2 (4/c) * max (4/c) (16/c^2)
  let b := max 2 (A*max q F)
  let CB := A*(1+ell)
  have hb2 : 2 ≤ b := le_max_left _ _
  have hb : 0 < b := lt_of_lt_of_le (by norm_num) hb2
  have hCB : 0 < CB := mul_pos hA (by positivity)
  have hbq : A*q ≤ b := (mul_le_mul_of_nonneg_left (le_max_left q F) hA.le).trans
    (le_max_right _ _)
  have hbF : A*F ≤ b := (mul_le_mul_of_nonneg_left (le_max_right q F) hA.le).trans
    (le_max_right _ _)
  refine ⟨b,CB,hb,hCB,?_⟩
  intro d k hd eta heta hcov hiso htail hpin C hfamily hmeas n hn hnlarge eg em heg hem
  dsimp only
  let P := blp_product (cubeMeasure d) eta r (em/2) (eg/2) (c/4) (c/8)
  let S := Real.sqrt (k/(n : ℝ))
  have hPfin : P ≠ ⊤ := (blp_product_finite (cubeMeasure d) eta heta
    (feature_memLp_of_posDef _ eta heta hcov) r (eg/2) (em/2) (c/4) (c/8)).ne
  have hscale : ENNReal.ofReal (S+P.toReal) = ENNReal.ofReal S + P := by
    rw [ENNReal.ofReal_add (Real.sqrt_nonneg _) ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hPfin]
  have hboth (T : Candidate (Cube d) → Sample (Cube d) n → Euclid k)
      (hT : referenceBLPAdmissible eta c n T) :
      procedureRisk n gamma r c eg em C.1 (featureProjection (cubeMeasure d) eta)
        (switchProcedure n eg (S+P.toReal) (featureProjection (cubeMeasure d) eta)
          (referenceBLP eta c n T hT)) ≤
        ENNReal.ofReal b * min (ENNReal.ofReal eg) (ENNReal.ofReal S+P) := by
    by_cases hk0 : k = 0
    · subst k
      exact (blp_procedureRisk_zero_dim eta heta hcov gamma hg.le r c eg em C.1 _).trans bot_le
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
    have hsize : A*(k+Real.log (8/gamma)) ≤ n := by
      apply le_trans ?_ hnlarge
      dsimp [CB, ell]
      have hh := mul_nonneg hell (sub_nonneg.mpr hk)
      dsimp [ell] at hh
      nlinarith
    have hconf : Real.sqrt ((k+Real.log (8/gamma))/(n : ℝ)) ≤ q*S := by
      dsimp [q,S]
      rw [← Real.sqrt_mul (by positivity : 0 ≤ 1+ell)]
      apply Real.sqrt_le_sqrt
      have hh := mul_nonneg hell (sub_nonneg.mpr hk)
      dsimp [ell] at *
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith) hnpos.le
    have hraw := hDR d k hd eta heta hcov hiso htail hpin C hfamily hmeas
      n hn hsize eg em T hT
    have hrisk : procedureRisk n gamma r c eg em C.1 (featureProjection (cubeMeasure d) eta)
        (referenceBLP eta c n T hT) ≤ ENNReal.ofReal b*(ENNReal.ofReal S+P) := by
      apply hraw.trans
      calc
        _ ≤ ENNReal.ofReal A *
            (ENNReal.ofReal (q*S)+ENNReal.ofReal F*P) :=
          mul_le_mul' le_rfl (add_le_add (ENNReal.ofReal_le_ofReal hconf)
            (blp_product_upper_rescale (cubeMeasure d) eta r c eg em hc heg hem))
        _ = ENNReal.ofReal (A*q)*ENNReal.ofReal S + ENNReal.ofReal (A*F)*P := by
          rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_add,
            ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hA.le,
            ← ENNReal.ofReal_mul hA.le]
        _ ≤ ENNReal.ofReal b*ENNReal.ofReal S + ENNReal.ofReal b*P :=
          add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal hbq) le_rfl)
            (mul_le_mul' (ENNReal.ofReal_le_ofReal hbF) le_rfl)
        _ = _ := (mul_add _ _ _).symm
    by_cases ht : eg ≤ S+P.toReal
    · have hmin : ENNReal.ofReal eg ≤ ENNReal.ofReal S+P := by
        rw [← hscale]
        exact ENNReal.ofReal_le_ofReal ht
      rw [min_eq_left hmin]
      exact (switchProcedure_reference_risk n r hr c eg em gamma _ hg.le ht
        C hfamily hmeas _ _).trans (by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal hb2) le_rfl)
    · have hmin : ENNReal.ofReal S+P ≤ ENNReal.ofReal eg := by
        rw [← hscale]
        exact ENNReal.ofReal_le_ofReal (le_of_not_ge ht)
      rw [min_eq_right hmin]
      have heq : switchProcedure n eg (S+P.toReal) (featureProjection (cubeMeasure d) eta)
          (referenceBLP eta c n T hT) = referenceBLP eta c n T hT := by
        apply Subtype.ext
        funext ref s
        exact if_neg ht
      rw [heq]
      exact hrisk
  refine ⟨?_,hboth⟩
  let T := suppliedBLPCoefficients eta heta c n
  have hT : referenceBLPAdmissible eta c n T :=
    Classical.choose_spec (suppliedBLP_exists eta heta c n)
  exact iInf_le_of_le (switchProcedure n eg (S+P.toReal) (featureProjection (cubeMeasure d) eta)
    (referenceBLP eta c n T hT)) (hboth T hT)

end
end Papers.CateLrNov22.Prior
