module
public import Papers.CateLrNov22.Prior.Helpers.BLPTanhDivergence

/-! Hypercube and scale assembly for the actual BLP sampling lower bound. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal InnerProductSpace
noncomputable section

/-- For [the nuisance exponent r](hyp:r) and a Boolean hypercube of models in the local
neighborhood of the constant reference model, if [b is positive and projected targets
are separated by at least b times the square root of Hamming distance](hyp:hsep), and
[the hypercube has positive dimension, gamma is strictly between zero and one half, and
neighboring sample laws have total variation distance at most (1 − 2gamma)/4](hyp:hneighbor),
then [the local minimax quantile risk for the given projection is at least
(b/2)√((1 − 2gamma)k/8)](goal). -/
lemma blp_hypercube_minimax {d n k : ℕ} (r : ℝ≥0∞) (c eg em gamma b : ℝ)
    (proj : MetricProjection (cubeMeasure d))
    (family : (Fin k → Bool) → local_set_2 r c eg em (constantPair (Cube d)))
    (hsep : assumption_hypercube_prob_separation
      (fun w => proj (candidateTarget (family w).pair.1)) b)
    (hneighbor : assumption_hypercube_prob_neighbors
      (fun w => sampleLaw (observationLaw (cubeMeasure d) (family w).pair.1) n) gamma) :
    ENNReal.ofReal (b/2*Real.sqrt (((1-2*gamma)/8)*k)) ≤
      local_minimax_risk n gamma r c eg em (constantPair (Cube d)) proj := by
  classical
  let Q := fun w => sampleLaw (observationLaw (cubeMeasure d) (family w).pair.1) n
  let target := fun w => proj (candidateTarget (family w).pair.1)
  letI (w : Fin k → Bool) : IsProbabilityMeasure (observationLaw (cubeMeasure d) (family w).pair.1) :=
    observationLaw_probability _ _ (family w).pair.2.2.2.2.2.2.1
  letI (w : Fin k → Bool) : IsProbabilityMeasure (Q w) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n =>
      observationLaw (cubeMeasure d) (family w).pair.1)))
  have hcube := hypercube_prob Q target b gamma hsep hneighbor
    (fun w w' => ⟨inferInstance, inferInstance⟩)
  unfold local_minimax_risk
  apply le_iInf
  intro T
  have hproj : Continuous (fun f : L2 (cubeMeasure d) => proj f) :=
    (Causalean.Mathlib.Analysis.convexProj_lipschitz proj.1 proj.2.1 proj.2.2.1 proj.2.2.2).continuous
  have hT : Measurable (fun s => proj (T.1 s)) := by
    first | fun_prop | exact hproj.measurable.comp T.2
  have htail := hcube.2 (fun s => proj (T.1 s)) hT
  have hstrict : ENNReal.ofReal gamma < ⨆ w, Q w {s |
      b/2*Real.sqrt (((1-2*gamma)/8)*k) ≤ dist (proj (T.1 s)) (target w)} :=
    (ENNReal.ofReal_lt_ofReal_iff (lt_trans hneighbor.2.1 hcube.1)).2 hcube.1 |>.trans_le htail
  obtain ⟨w, hw⟩ := lt_iSup_iff.mp hstrict
  have hreal : gamma < (Q w).real {s |
      b/2*Real.sqrt (((1-2*gamma)/8)*k) ≤ dist (proj (T.1 s)) (target w)} :=
    (ENNReal.ofReal_lt_iff_lt_toReal hneighbor.2.1.le (measure_ne_top _ _)).mp hw
  have hq := nonnegativeQuantile_lower_of_strict_tail (Q w)
    (fun s => ‖proj (T.1 s)-target w‖) (by fun_prop) gamma
    (b/2*Real.sqrt (((1-2*gamma)/8)*k)) (by linarith [hneighbor.2.2.1]) (by
      simpa only [dist_eq_norm] using hreal)
  exact hq.trans (le_iSup (fun z : local_set_2 r c eg em (constantPair (Cube d)) =>
    nonnegativeQuantile (sampleLaw (observationLaw (cubeMeasure d) z.pair.1) n) (1-gamma)
      (fun s => ‖proj (T.1 s)-proj (candidateTarget z.pair.1)‖)) (family w))

/-- If [G is positive](hyp:hG), [t is nonnegative](hyp:ht), and [q is nonnegative](hyp:hq),
then [min{1, 1/G} times min{t, q} is at most min{t/G, q}](goal). -/
lemma blp_min_scale_lower (G t q : ℝ) (hG : 0 < G) (ht : 0 ≤ t) (hq : 0 ≤ q) :
    min 1 (1/G) * min t q ≤ min (t/G) q := by
  have hscale : 0 ≤ min 1 (1/G) := le_min zero_le_one (by positivity)
  apply le_min
  · calc
      _ ≤ (1/G)*t := mul_le_mul (min_le_right _ _) (min_le_left _ _) (le_min ht hq) (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ 1*q := mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min ht hq) zero_le_one
      _ = q := one_mul _


/-- For [a nuisance exponent r, possibly infinite](hyp:r), [at least two](hyp:hr),
[c strictly between zero and one quarter](hyp:hc,hc1), and [gamma strictly between zero and
one half](hyp:hg,hg1), [there exist positive constants cGamma, eps0, and n0 such that the
local minimax BLP risk is at least cGamma times min{eg, √(k/n)} whenever the covariate
dimension is positive, the features are measurable with positive definite second-moment
matrix, their whitened second moments are the identity, their directional sub-Gaussian
norms are bounded by K2 with K2 at least one, and, at infinite r, all signed sums of whitened
features are bounded in essential supremum by Kbar√k; the bound holds for n at least one
and at least n0 times k, regression radius eg strictly positive and at most eps0, and any
nonnegative propensity radius em](goal). -/
lemma blp_sampling_lower (K2 : ℝ) (r : ℝ≥0∞) (hr : 2 ≤ r) (c gamma Kbar : ℝ)
    (hc : 0 < c) (hc1 : c < 1/4) (hg : 0 < gamma) (hg1 : gamma < 1/2) :
    ∃ cGamma eps0 n0 : ℝ, 0 < cGamma ∧ 0 < eps0 ∧ 0 < n0 ∧
    ∀ (d k : ℕ), 1 ≤ d → ∀ eta : Cube d → Euclid k, Measurable eta →
      assumption_lr_blp_feature_covariance (cubeMeasure d) eta →
      assumption_pin_3 (cubeMeasure d) eta r K2 Kbar →
    ∀ n : ℕ, 1 ≤ n → n0*k ≤ n → ∀ eg em : ℝ,
      0 < eg → eg ≤ eps0 → 0 ≤ em →
      ENNReal.ofReal (cGamma*min eg (Real.sqrt (k/(n : ℝ)))) ≤
        local_minimax_risk n gamma r c eg em (constantPair (Cube d))
          (featureProjection (cubeMeasure d) eta) := by
  obtain ⟨b0, hb0, hsep⟩ := blp_tanh_vertex_target_separation_uniform K2
  let rho : ℝ := 1/8
  have hrho : 0 < rho := by norm_num [rho]
  have hcap : rho ≤ 1/2-c := by dsimp [rho]; linarith
  let B0 := if r = ⊤ then Kbar else Real.sqrt 3*K2*Real.sqrt r.toReal
  let B := max 1 B0
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hB0 : B0 ≤ B := le_max_right _ _
  let G := rho*B
  have hG : 0 < G := mul_pos hrho hB
  let CKL := rho^2/(c*(1-c))
  have hc' : 0 < 1-c := by linarith
  have hC : 0 < CKL := by dsimp [CKL]; positivity
  obtain ⟨eps, heps, heps1, hepsKL⟩ := packing_pinsker_scale gamma CKL 1 hg1 hC zero_lt_one
  simp only [mul_one] at hepsKL
  let ag := (1-2*gamma)/8
  have hag : 0 < ag := by dsimp [ag]; linarith
  let base := rho/2*Real.sqrt ag*eps
  have hbase : 0 < base := by dsimp [base]; positivity
  let cGamma := base * min 1 (1/G)
  have hcGamma : 0 < cGamma := mul_pos hbase (lt_min zero_lt_one (div_pos one_pos hG))
  refine ⟨cGamma, G*b0, 1, hcGamma, mul_pos hG hb0, zero_lt_one, ?_⟩
  intro d k hd eta heta hcov hscope n hn hnk eg em heg hegb hem
  by_cases hk : k = 0
  · subst k
    simp only [Nat.cast_zero, zero_div, Real.sqrt_zero, min_eq_right heg.le,
      mul_zero, ENNReal.ofReal_zero]
    exact bot_le
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
  have hkr : (0 : ℝ) < k := by exact_mod_cast (Nat.pos_of_ne_zero hk)
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let a := eps*min (1/Real.sqrt n) (eg/(G*Real.sqrt k))
  obtain ⟨ha, han, hat, hscale⟩ := packing_amplitude_bounds n k G eg eps hnr hkr hG heg heps heps1
  change 0 < a at ha
  change a^2*(n : ℝ) ≤ eps^2 at han
  change a*(G*Real.sqrt k) ≤ eg at hat
  change a*Real.sqrt k = eps*min (eg/G) (Real.sqrt (k/(n : ℝ))) at hscale
  have hab : a*Real.sqrt k ≤ b0 := by
    have hh : G*(a*Real.sqrt k) ≤ G*b0 := by nlinarith [hat, hegb]
    exact (mul_le_mul_iff_right₀ hG).mp hh
  have hbudget : rho*(a*B0*Real.sqrt k) ≤ eg := by
    calc
      _ = (rho*(a*Real.sqrt k))*B0 := by ring
      _ ≤ (rho*(a*Real.sqrt k))*B :=
        mul_le_mul_of_nonneg_left hB0 (by positivity)
      _ = a*(G*Real.sqrt k) := by dsimp [G]; ring
      _ ≤ eg := hat
  let family := blp_tanh_vertex_model eta heta r hr K2 Kbar hscope
    c eg em rho a hc hc1 heg.le hem hrho.le hcap ha.le hbudget
  have hseparation : assumption_hypercube_prob_separation
      (fun w => featureProjection (cubeMeasure d) eta (candidateTarget (family w).pair.1)) (rho*a) := by
    refine ⟨mul_pos hrho ha, ?_⟩
    intro w w'
    simpa only [dist_eq_norm, candidateTarget, family, blp_tanh_vertex_model, blp_tanh_model] using
      hsep d k eta heta hcov hscope.2.1 hscope.2.2.1 rho a hrho ha.le hab w w'
  have hinformation : (n : ℝ)*rho^2*a^2/(c*(1-c)) ≤ ((1-2*gamma)/4)^2 := by
    calc
      _ = CKL*(a^2*(n : ℝ)) := by dsimp [CKL]; ring
      _ ≤ CKL*eps^2 := mul_le_mul_of_nonneg_left han hC.le
      _ ≤ 2*CKL*eps^2 := by nlinarith [mul_nonneg hC.le (sq_nonneg eps)]
      _ ≤ _ := hepsKL
  have hneighbors : assumption_hypercube_prob_neighbors
      (fun w => sampleLaw (observationLaw (cubeMeasure d) (family w).pair.1) n) gamma := by
    refine ⟨hk1, hg, hg1, ?_⟩
    intro w w' hham
    exact blp_tanh_neighbor_tv (cubeMeasure d) eta heta hscope.2.1 c rho a gamma hc hc1
      hrho.le hcap ha.le hg1 w w' hham n hinformation
  have hrisk := blp_hypercube_minimax r c eg em gamma (rho*a)
    (featureProjection (cubeMeasure d) eta) family hseparation hneighbors
  apply le_trans (ENNReal.ofReal_le_ofReal ?_) hrisk
  have hthreshold : rho*a/2*Real.sqrt (ag*k) =
      base*min (eg/G) (Real.sqrt (k/(n : ℝ))) := by
    rw [Real.sqrt_mul hag.le]
    calc
      _ = rho/2*Real.sqrt ag*(a*Real.sqrt k) := by ring
      _ = _ := by rw [hscale]; dsimp [base]; ring
  change cGamma*min eg (Real.sqrt (k/(n : ℝ))) ≤ rho*a/2*Real.sqrt (ag*k)
  rw [hthreshold]
  exact (by
    dsimp only [cGamma]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (blp_min_scale_lower G eg _ hG heg.le (Real.sqrt_nonneg _)) hbase.le)

end
end Papers.CateLrNov22.Prior
