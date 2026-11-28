module
public import Papers.CateLrNov22.Prior.T7
public import Papers.CateLrNov22.Prior.Helpers.BLPUpperTools
public import Papers.CateLrNov22.Prior.Helpers.SuppliedReferenceConditions
public import Papers.CateLrNov22.Prior.Helpers.ReferenceRisk

/-! Transfer of the BLP observation bound to the actual supplied-reference binary experiment. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

/-- If [the covariate measures mu and nu are equal](hyp:h), then [the BLP of the
CATE target determined by regression g and features eta is the same under either
measure](goal). -/
lemma blp_candidate_measure_congr {X : Type*} [MeasurableSpace X] {k : ℕ}
    (mu nu : Measure X) (h : mu = nu) (eta : X → Euclid k) (g : Bool → X → ℝ) :
    blp mu eta (candidateTargetGeneral mu g) = blp nu eta (candidateTargetGeneral nu g) := by
  subst nu
  rfl

/-- For [a nuisance norm order r](hyp:r) that [is at least two](hyp:hr),
[a positive overlap margin c](hyp:hc) [less than one quarter](hyp:hc1), and
[a positive failure probability gamma](hyp:hg) [less than one](hyp:hg1),
[there is a positive constant A such that every admissible measurable
least-squares selector has projected-CATE procedure risk at most A times the sum
of √((k + log(8/gamma))/n) and the population product modulus with order r,
radii em and 2eg/c, and supremum caps 1 and 2/c, uniformly over positive cube
dimensions, measurable features with positive definite covariance, isotropic
whitened features and sub-Gaussian bound K2 with the exponential-moment
characterization, and measurable reference families with overlap margin c containing
the constant one-half pair, whenever n is positive and at least A times
(k + log(8/gamma))](goal). -/
lemma blp_reference_risk (r : ℝ≥0∞) (hr : 2 ≤ r) (K2 c gamma : ℝ)
    (hc : 0 < c) (hc1 : c < 1/4) (hg : 0 < gamma) (hg1 : gamma < 1) :
    ∃ A : ℝ, 0 < A ∧
    ∀ (d k : ℕ) (hd : 1 ≤ d) (eta : Cube d → Euclid k) (heta : Measurable eta),
      assumption_lr_blp_feature_covariance (cubeMeasure d) eta →
      assumption_eta_tails_isotropy (cubeMeasure d) eta →
      assumption_eta_tails_subgaussian (cubeMeasure d) eta K2 →
      assumption_pin_16 (cubeMeasure d) eta →
    ∀ C : {C : Set (Candidate (Cube d)) // constantPair (Cube d) ∈ C},
      reference_family c C → (∀ ref ∈ C.1, measurablePair ref) →
    ∀ n : ℕ, 1 ≤ n → A*(k+Real.log (8/gamma)) ≤ n → ∀ eg em : ℝ,
    ∀ (T : Candidate (Cube d) → Sample (Cube d) n → Euclid k)
      (hT : referenceBLPAdmissible eta c n T),
      procedureRisk n gamma r c eg em C.1 (featureProjection (cubeMeasure d) eta)
        (referenceBLP eta c n T hT) ≤
      ENNReal.ofReal A * (ENNReal.ofReal (Real.sqrt ((k+Real.log (8/gamma))/(n : ℝ))) +
        blp_product (cubeMeasure d) eta r em (2*eg/c) 1 (2/c)) := by
  obtain ⟨A,hA,hupper⟩ := (lr_blp 1 le_rfl K2 c 1).1
  refine ⟨A,hA,?_⟩
  intro d k hd eta heta hcov hiso htail hpin C hfamily hmeas n hn hnlarge eg em T hT
  apply iSup_le
  intro ref
  apply iSup_le
  intro href
  apply iSup_le
  intro z
  obtain ⟨P,hstd,S,hlaw,hdesign,hreg,hprop,hcons,hind,hover,hy⟩ :=
    binary_causal_realization hd r c eg em hc hc1 ref z
  have hcond := suppliedReference_conditions hn r hr c eg em gamma hc hc1 hg hg1
    ref (hmeas ref href) (hfamily.margins ref href) z P S hdesign hreg hprop hcons hind hover hy
  let fold := suppliedReferenceFold n
  let input : NuisanceInput (X := Cube d) fold := .inl (ref.2, ref.1)
  have hscore (s : Sample (Cube d) n) (i : Fin n) :
      foldPseudoOutcomes fold (nuisanceRegression fold input) (nuisancePropensity fold input)
        c 0 1 s i = clippedReferenceScore c ref (s i) := by
    simp only [foldPseudoOutcomes, Fin.sum_univ_one, fold, suppliedReferenceFold,
      Finset.mem_univ, if_true]
    rfl
  let choice : {v : Sample (Cube d) n → Euclid k // Measurable v ∧ ∀ s beta,
      leastSquaresLoss eta (foldPseudoOutcomes fold (nuisanceRegression fold input)
        (nuisancePropensity fold input) c 0 1) s (v s) ≤
      leastSquaresLoss eta (foldPseudoOutcomes fold (nuisanceRegression fold input)
        (nuisancePropensity fold input) c 0 1) s beta} :=
    ⟨T ref, hT.1 ref, fun s beta => by
      simpa only [leastSquaresLoss, hscore] using hT.2 ref (hmeas ref href) s beta⟩
  have hcovS : assumption_lr_blp_feature_covariance (designLaw S) eta := hdesign ▸ hcov
  have hisoS : assumption_eta_tails_isotropy (designLaw S) eta := hdesign ▸ hiso
  have htailS : assumption_eta_tails_subgaussian (designLaw S) eta K2 := hdesign ▸ htail
  have hpinS : assumption_pin_16 (designLaw S) eta := hdesign ▸ hpin
  have hb := hupper P (Cube d) S k eta 0 1 r heta hr hcovS hisoS htailS hpinS
    n fold input choice eg em gamma 0 Set.univ hcond (by exact zero_lt_one) (by simpa using hnlarge)
  have htarget : candidateTargetGeneral (cubeMeasure d) (outcomeRegression S) =
      candidateTarget z.pair.1 :=
    candidateTargetGeneral_congr_ae (cubeMeasure d) _ _ ((hreg true).sub (hreg false))
  have hprob : ENNReal.ofReal (1-gamma) ≤
      sampleLaw (observationLaw (cubeMeasure d) z.pair.1) n {s |
        ENNReal.ofReal ‖featureProjection (cubeMeasure d) eta ((referenceBLP eta c n T hT).1 ref s) -
          featureProjection (cubeMeasure d) eta (candidateTarget z.pair.1)‖ ≤
          ENNReal.ofReal A * (ENNReal.ofReal (Real.sqrt ((k+Real.log (8/gamma))/(n : ℝ))) +
            blp_product (cubeMeasure d) eta r em (2*eg/c) 1 (2/c))} := by
    rw [blp_candidate_measure_congr _ _ hdesign eta (outcomeRegression S)] at hb
    simp_rw [hdesign] at hb
    simpa only [sub_zero, hlaw, Nat.cast_one, mul_one, htarget, choice,
      referenceBLP, feature_projection_loss (cubeMeasure d) eta heta hcov] using hb
  have hfin := blp_product_finite (cubeMeasure d) eta heta
    (feature_memLp_of_posDef _ eta heta hcov) r (2*eg/c) em 1 (2/c)
  let B := ENNReal.ofReal A * (ENNReal.ofReal (Real.sqrt ((k+Real.log (8/gamma))/(n : ℝ))) +
    blp_product (cubeMeasure d) eta r em (2*eg/c) 1 (2/c))
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hfin.ne⟩)
  have hbprob : ENNReal.ofReal (1-gamma) ≤
      sampleLaw (observationLaw (cubeMeasure d) z.pair.1) n {s |
        ‖featureProjection (cubeMeasure d) eta ((referenceBLP eta c n T hT).1 ref s) -
          featureProjection (cubeMeasure d) eta (candidateTarget z.pair.1)‖ ≤ B.toReal} := by
    apply hprob.trans
    apply measure_mono
    intro s hs
    exact (ENNReal.ofReal_le_iff_le_toReal hB).mp hs
  exact (nonnegativeQuantile_le_of_probability _ _ _ _ hbprob).trans
    (by rw [ENNReal.ofReal_toReal hB])

end
end Papers.CateLrNov22.Prior
