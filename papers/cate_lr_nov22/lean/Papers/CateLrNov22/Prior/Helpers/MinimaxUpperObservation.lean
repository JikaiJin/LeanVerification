module
public import Papers.CateLrNov22.Prior.T2
public import Papers.CateLrNov22.Prior.Helpers.SuppliedReferenceConditions
public import Papers.CateLrNov22.Prior.Helpers.ReferenceRisk
public import Papers.CateLrNov22.Prior.Helpers.BinaryRealization
public import Papers.CateLrNov22.Prior.Helpers.ProductMixture
public import Papers.CateLrNov22.Prior.Helpers.MatchingLowerSupport

/-! Supplied-reference inputs for the actual one-fold DR learner and binary experiment. -/

@[expose] public section

set_option linter.style.whitespace false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

/-- Suppose [the covariate dimension is at least one](hyp:hd), [the nuisance norm
exponent r](hyp:r) [is at least two](hyp:hr), [R is positive](hyp:hR),
[c is positive](hyp:hc), [c is less than one quarter](hyp:hc1), and
[the RKHS setup holds with kernel bound kappa](hyp:hk). If [the doubly robust learner
satisfies the uniform upper guarantee with the given scales](hyp:hguarantee), then
[there are a positive constant C and a sample-size threshold such that every admissible
supplied-reference minimizer, every measurable bounded reference pair, every local
alternative and every confidence error delta strictly between zero and one satisfy
the projected-error bound C times the sum of the sampling scale, the square root of
log(8/delta)/n and the nuisance scale, with probability at least one minus delta](goal). -/
lemma suppliedReference_upper (hd : 1 ≤ d) (r : ℝ≥0∞) (hr : 2 ≤ r)
    (R c kappa : ℝ) (hR : 0 < R) (hc : 0 < c) (hc1 : c < 1/4)
    (hk : assumption_rkhs_setup H kappa) (sc : Scales)
    (hguarantee : upperGuarantee r R kappa c 1 hR 1 hk sc) :
    ∃ C : ℝ, 0 < C ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → 1 ≤ n →
    ∀ (T : Candidate (Cube d) → Sample (Cube d) n → H)
      (hT : assumption_pin_owner_1 R c n T),
    ∀ (ref : Candidate (Cube d)), measurablePair ref →
      assumption_estimator_bounded (cubeMeasure d) c ref →
    ∀ eg em delta : ℝ, 0 < delta → delta < 1 →
    ∀ z : local_set_2 r c eg em ref,
      ENNReal.ofReal (1-delta) ≤
      sampleLaw (observationLaw (cubeMeasure d) z.pair.1) n {s |
        ‖ballProjection H kappa R hk hR ((referenceDR R c n T hT kappa hk).1 ref s) -
          ballProjection H kappa R hk hR (candidateTarget z.pair.1)‖ ≤
        C*(sc.1 n+Real.sqrt (Real.log (8/delta)/n)+sc.2 eg em)} := by
  obtain ⟨C,hC,n0,hupper⟩ := hguarantee
  refine ⟨C,hC,n0,?_⟩
  intro n hn hn1 T hT ref href hmarg eg em delta hdelt hdelt1 z
  obtain ⟨P,hstd,S,hlaw,hdesign,hreg,hprop,hcons,hind,hover,hy⟩ :=
    binary_causal_realization hd r c eg em hc hc1 ref z
  let choice : rkhsDrChoice (H := H) R (suppliedReferenceFold n)
      (nuisanceRegression _ (.inl (ref.2,ref.1)))
      (nuisancePropensity _ (.inl (ref.2,ref.1))) c 0 1 :=
    ⟨T ref, hT.1 ref, fun s => ⟨(hT.2 ref href s).1, fun theta htheta => by
      rw [suppliedReference_crossFitLoss, suppliedReference_crossFitLoss]
      exact (hT.2 ref href s).2 theta htheta⟩⟩
  have hcond := suppliedReference_conditions hn1 r hr c eg em delta hc hc1 hdelt hdelt1
    ref href hmarg z P S hdesign hreg hprop hcons hind hover hy
  have hb := hupper 0 1 P S hdesign n hn hn1 (suppliedReferenceFold n)
    (suppliedReferenceFold_balanced n hn1) (.inl (ref.2,ref.1)) choice eg em delta 0 Set.univ hcond
  have htarget : candidateTarget (propensity S,outcomeRegression S) = candidateTarget z.pair.1 :=
    candidateTargetGeneral_congr_ae (cubeMeasure d) _ _ ((hreg true).sub (hreg false))
  have hfix (s) : ballProjection H kappa R hk hR
      ((referenceDR R c n T hT kappa hk).1 ref s) = kernelL2 (cubeMeasure d) (T ref s) :=
    Causalean.Mathlib.Analysis.convexProj_eq_self _ _ _ _ _
      ⟨T ref s, (hT.2 ref href s).1, rfl⟩
  simpa only [sub_zero, Nat.cast_one, mul_one, hlaw, htarget, hfix] using hb

/-- For [a nuisance norm exponent r](hyp:r) [at least two](hyp:hr), if
[the scales agree with either the polynomial or Gaussian scales on nonnegative
nuisance radii](hyp:hsc), [the outcome radius is nonnegative](hyp:heg) and
[at most one](hyp:heg1), and [the propensity radius is nonnegative](hyp:hem) and
[at most one](hyp:hem1), then [the nuisance scale is at most the outcome radius](goal). -/
lemma minimax_nuisance_le_radius (r : ℝ≥0∞) (hr : 2 ≤ r) (R p : ℝ)
    (sc : Scales) (hsc : scaleAgreement sc (polynomialScales r R p) ∨ scaleAgreement sc (gaussianScales r R d))
    (eg em : ℝ) (heg : 0 ≤ eg) (heg1 : eg ≤ 1) (hem : 0 ≤ em) (hem1 : em ≤ 1) :
    sc.2 eg em ≤ eg := by
  have hpow : (max eg em)^(truncatedExponent r/2-1) ≤ 1 :=
    Real.rpow_le_one (le_max_of_le_left heg) (max_le heg1 hem1)
      (by linarith [(truncatedExponent_bounds r hr).1])
  have hcap : min eg em*(max eg em)^(truncatedExponent r/2-1) ≤ eg :=
    (mul_le_of_le_one_right (le_min heg hem) hpow).trans (min_le_left _ _)
  rcases hsc with hs | hs <;> rw [hs.2 eg em heg hem]
  · change (if eg*em = 0 then 0 else min _ _) ≤ eg
    split_ifs
    · exact heg
    · exact (min_le_left _ _).trans hcap
  · change (if eg*em = 0 then 0 else min _ _) ≤ eg
    split_ifs
    · exact heg
    · exact (min_le_left _ _).trans hcap

/-- Suppose [the covariate dimension is at least one](hyp:hd), [the nuisance norm
exponent r](hyp:r) [is at least two](hyp:hr), [R is positive](hyp:hR),
[c is positive](hyp:hc), [c is less than one quarter](hyp:hc1),
[gamma is positive](hyp:hg), [gamma is less than one](hyp:hg1), and
[the RKHS setup holds with kernel bound kappa](hyp:hk). Under [the polynomial or
Gaussian kernel case with its specified scales](hyp:hcase), for [a reference class C
containing the constant pair](hyp:C) whose [members satisfy the reference-family
conditions at margin c](hyp:hfamily) and [are all measurable](hyp:hmeas),
[there are a positive constant D and a sample-size threshold such that, for every
larger positive sample size, all nonnegative nuisance radii and every admissible
supplied-reference doubly robust minimizer, its uniform quantile risk is at most
D times the sum of the sampling and nuisance scales](goal). -/
lemma rkhs_referenceDR_risk (hd : 1 ≤ d) (r : ℝ≥0∞) (hr : 2 ≤ r)
    (R c gamma kappa : ℝ) (hR : 0 < R) (hc : 0 < c) (hc1 : c < 1/4)
    (hg : 0 < gamma) (hg1 : gamma < 1)
    (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
    (p cLambda CLambda CInfinity sigma : ℝ) (sc : Scales)
    (hcase : assumption_pin_2 (mercer_system (cubeMeasure d) eigen)
      r R p cLambda CLambda CInfinity sigma sc)
    (C : {C : Set (Candidate (Cube d)) // constantPair (Cube d) ∈ C})
    (hfamily : reference_family c C) (hmeas : ∀ ref ∈ C.1, measurablePair ref) :
    ∃ D : ℝ, 0 < D ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → 1 ≤ n →
    ∀ eg em : ℝ, 0 ≤ eg → 0 ≤ em →
    ∀ (T : Candidate (Cube d) → Sample (Cube d) n → H)
      (hT : assumption_pin_owner_1 R c n T),
      procedureRisk n gamma r c eg em C.1 (ballProjection H kappa R hk hR)
        (referenceDR R c n T hT kappa hk) ≤ ENNReal.ofReal (D*(sc.1 n+sc.2 eg em)) := by
  have hcase1 : assumption_pin_1 (mercer_system (cubeMeasure d) eigen)
      r R p CLambda CInfinity sigma sc := by
    rcases hcase with ⟨hp,hs⟩ | hgau
    · exact Or.inl ⟨hp.1, hp.2.1, hs⟩
    · exact Or.inr hgau
  obtain ⟨A,hA,n0,hupper⟩ := suppliedReference_upper hd r hr R c kappa hR hc hc1 hk sc
    (lr_rkhs_upper hd r hr R kappa c 1 hR 1 (by norm_num) hk eigen
      p CLambda CInfinity sigma sc hcase1)
  obtain ⟨b,hb,hfloor⟩ := matching_lower_sampling_floor_on_domain r R p cLambda CLambda CInfinity sigma
    hR (mercer_system (cubeMeasure d) eigen) sc hcase
  let q := Real.sqrt (Real.log (8/gamma))/b
  have hq : 0 ≤ q := div_nonneg (Real.sqrt_nonneg _) hb.le
  refine ⟨A*(1+q), mul_pos hA (by positivity), n0, ?_⟩
  intro n hn hn1 eg em heg hem T hT
  have hN : 0 ≤ sc.2 eg em := by
    rcases hcase with ⟨hp,hs⟩ | ⟨_,hs⟩ <;> rw [hs.2 eg em heg hem]
    · exact sourcePolynomialNuisance_nonneg r eg em hr heg hem R p hR hp.1.1 hp.1.2.1
    · exact sourceGaussianNuisance_nonneg r eg em hr heg hem R hR d
  have hconf : Real.sqrt (Real.log (8/gamma)/(n : ℝ)) ≤ q*sc.1 n := by
    rw [Real.sqrt_div (Real.log_nonneg ((le_div_iff₀ hg).mpr (by linarith)))]
    calc
      _ = q*(b/Real.sqrt (n : ℝ)) := by dsimp [q]; field_simp [hb.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (hfloor n hn1) hq
  have hbound : A*(sc.1 n+Real.sqrt (Real.log (8/gamma)/(n : ℝ))+sc.2 eg em) ≤
      A*(1+q)*(sc.1 n+sc.2 eg em) := by
    have hh := mul_nonneg hq hN
    calc
      _ ≤ A*((1+q)*(sc.1 n+sc.2 eg em)) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [hconf,hh]) hA.le
      _ = _ := by ring
  apply iSup_le
  intro ref
  apply iSup_le
  intro href
  apply iSup_le
  intro z
  exact (nonnegativeQuantile_le_of_probability _ _ _ _
    (hupper n hn hn1 T hT ref (hmeas ref href) (hfamily.margins ref href)
      eg em gamma hg hg1 z)).trans (ENNReal.ofReal_le_ofReal hbound)

/-- Suppose [the covariate dimension is at least one](hyp:hd), [the nuisance norm
exponent r](hyp:r) [is at least two](hyp:hr), [R is positive](hyp:hR),
[c is positive](hyp:hc), [c is less than one quarter](hyp:hc1),
[gamma is positive](hyp:hg), [gamma is less than one half](hyp:hg1),
[c0 is positive](hyp:hc0), and [the RKHS setup holds with kernel bound kappa](hyp:hk).
Under [the polynomial or Gaussian kernel case with its specified scales](hyp:hcase),
for [a reference class C containing the constant pair](hyp:C) whose [members satisfy
the reference-family conditions at margin c](hyp:hfamily) and [are all measurable](hyp:hmeas),
[there are positive constants b and epsB and a sample-size threshold such that, for
larger positive sample sizes and nuisance radii between zero and epsB, both the global
minimax quantile risk and the risk of every admissible switched doubly robust procedure
are at most b times the minimum of the outcome radius and the sum of the sampling and
nuisance scales; the unswitched procedure obeys the same bound whenever the outcome
radius is at least c0 times the sampling scale](goal). -/
lemma rkhs_global_minimax_upper (hd : 1 ≤ d) (r : ℝ≥0∞) (hr : 2 ≤ r)
    (R c gamma c0 kappa : ℝ) (hR : 0 < R) (hc : 0 < c) (hc1 : c < 1/4)
    (hg : 0 < gamma) (hg1 : gamma < 1/2) (hc0 : 0 < c0)
    (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
    (p cLambda CLambda CInfinity sigma : ℝ) (sc : Scales)
    (hcase : assumption_pin_2 (mercer_system (cubeMeasure d) eigen)
      r R p cLambda CLambda CInfinity sigma sc)
    (C : {C : Set (Candidate (Cube d)) // constantPair (Cube d) ∈ C})
    (hfamily : reference_family c C) (hmeas : ∀ ref ∈ C.1, measurablePair ref) :
    ∃ b epsB : ℝ, 0 < b ∧ 0 < epsB ∧ ∃ nB : ℕ,
      ∀ n : ℕ, nB ≤ n → 1 ≤ n → ∀ eg em : ℝ,
        0 ≤ eg → eg ≤ epsB → 0 ≤ em → em ≤ epsB →
        let proj := ballProjection H kappa R hk hR
        let scale := min eg (sc.1 n + sc.2 eg em)
        sa_global_risk n gamma r c eg em C.1 proj ≤ ENNReal.ofReal (b * scale) ∧
        (∀ (T : Candidate (Cube d) → Sample (Cube d) n → H)
          (hT : assumption_pin_owner_1 R c n T),
          procedureRisk n gamma r c eg em C.1 proj
            (switchProcedure n eg (sc.1 n + sc.2 eg em) proj
              (referenceDR R c n T hT kappa hk)) ≤ ENNReal.ofReal (b * scale) ∧
          (c0 * sc.1 n ≤ eg → procedureRisk n gamma r c eg em C.1 proj
            (referenceDR R c n T hT kappa hk) ≤ ENNReal.ofReal (b * scale))) := by
  classical
  obtain ⟨D,hD,n0,hDR⟩ := rkhs_referenceDR_risk hd r hr R c gamma kappa hR hc hc1
    hg (by linarith) hk eigen p cLambda CLambda CInfinity sigma sc hcase C hfamily hmeas
  let F := 1+1/c0
  have hF : 1 ≤ F := by
    dsimp [F]
    exact le_add_of_nonneg_right (div_nonneg zero_le_one hc0.le)
  let b := max 2 (D*F)
  have hb2 : 2 ≤ b := le_max_left _ _
  have hbDF : D*F ≤ b := le_max_right _ _
  have hbD : D ≤ b := (le_mul_of_one_le_right hD.le hF).trans hbDF
  refine ⟨b,1, by linarith, zero_lt_one,n0,?_⟩
  intro n hn hn1 eg em heg heg1 hem hem1
  dsimp only
  have hs : 0 ≤ sc.1 n := (samplingScale_pos _ r R p cLambda CLambda CInfinity
    sigma hR sc hcase n hn1).le
  have hN : 0 ≤ sc.2 eg em := by
    rcases hcase with ⟨hp,hs⟩ | ⟨_,hs⟩ <;> rw [hs.2 eg em heg hem]
    · exact sourcePolynomialNuisance_nonneg r eg em hr heg hem R p hR hp.1.1 hp.1.2.1
    · exact sourceGaussianNuisance_nonneg r eg em hr heg hem R hR d
  have hsc : scaleAgreement sc (polynomialScales r R p) ∨ scaleAgreement sc (gaussianScales r R d) :=
    hcase.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
  have hNle := minimax_nuisance_le_radius r hr R p sc hsc eg em heg heg1 hem hem1
  have hboth (T : Candidate (Cube d) → Sample (Cube d) n → H)
      (hT : assumption_pin_owner_1 R c n T) :
      procedureRisk n gamma r c eg em C.1 (ballProjection H kappa R hk hR)
        (switchProcedure n eg (sc.1 n+sc.2 eg em) (ballProjection H kappa R hk hR)
          (referenceDR R c n T hT kappa hk)) ≤
        ENNReal.ofReal (b*min eg (sc.1 n+sc.2 eg em)) ∧
      (c0*sc.1 n ≤ eg → procedureRisk n gamma r c eg em C.1 (ballProjection H kappa R hk hR)
        (referenceDR R c n T hT kappa hk) ≤ ENNReal.ofReal (b*min eg (sc.1 n+sc.2 eg em))) := by
    constructor
    · by_cases ht : eg ≤ sc.1 n+sc.2 eg em
      · rw [min_eq_left ht]
        exact (switchProcedure_reference_risk n r hr c eg em gamma _ hg.le ht
          C hfamily hmeas _ _).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hb2 heg))
      · rw [min_eq_right (le_of_not_ge ht)]
        have heq : switchProcedure n eg (sc.1 n+sc.2 eg em) (ballProjection H kappa R hk hR)
            (referenceDR R c n T hT kappa hk) = referenceDR R c n T hT kappa hk := by
          apply Subtype.ext
          funext ref s
          exact if_neg ht
        rw [heq]
        exact (hDR n hn hn1 eg em heg hem T hT).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hbD (add_nonneg hs hN)))
    · intro hthreshold
      have hsum : sc.1 n+sc.2 eg em ≤ F*eg := by
        have hS : sc.1 n ≤ eg/c0 := (le_div_iff₀ hc0).mpr (by nlinarith only [hthreshold])
        calc
          _ ≤ eg/c0+eg := add_le_add hS hNle
          _ = F*eg := by dsimp [F]; ring
      have hscale : sc.1 n+sc.2 eg em ≤ F*min eg (sc.1 n+sc.2 eg em) := by
        by_cases ht : eg ≤ sc.1 n+sc.2 eg em
        · rwa [min_eq_left ht]
        · rw [min_eq_right (le_of_not_ge ht)]
          exact le_mul_of_one_le_left (add_nonneg hs hN) hF
      exact (hDR n hn hn1 eg em heg hem T hT).trans (ENNReal.ofReal_le_ofReal (calc
        _ ≤ D*(F*min eg (sc.1 n+sc.2 eg em)) := mul_le_mul_of_nonneg_left hscale hD.le
        _ = (D*F)*min eg (sc.1 n+sc.2 eg em) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hbDF (le_min heg (add_nonneg hs hN))))
  refine ⟨?_,hboth⟩
  let T := suppliedDRFunction kappa R c hk hR hc hc1 n
  have hT : assumption_pin_owner_1 R c n T :=
    Classical.choose_spec (suppliedDR_exists kappa R c hk hR hc hc1 n)
  exact iInf_le_of_le (switchProcedure n eg (sc.1 n+sc.2 eg em)
    (ballProjection H kappa R hk hR) (referenceDR R c n T hT kappa hk)) (hboth T hT).1

end
end Papers.CateLrNov22.Prior
