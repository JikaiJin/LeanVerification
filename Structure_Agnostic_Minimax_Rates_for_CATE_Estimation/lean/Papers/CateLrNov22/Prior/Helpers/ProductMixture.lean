module
public import Papers.CateLrNov22.Prior.Helpers.ConfidenceTwoPoint
public import Papers.CateLrNov22.Prior.Helpers.MixtureCollision
public import Papers.CateLrNov22.Prior.Helpers.PerturbationBounds

/-! Finite-mixture testing for the product perturbation lower bound. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
noncomputable section

/-- For [an Lr exponent](hyp:r), if [the confidence level is nonnegative](hyp:hg)
[and below one](hyp:hg1), [all alternatives have the same projected target](hyp:hcommon),
[the null projected target is separated from that target by at least twice the proposed radius](hyp:hsep),
and [the total variation distance between the null sample law and the alternative mixture is
strictly below one minus twice the confidence level](hyp:htv), then
[the local minimax risk is at least the nonnegative part of the proposed radius](goal). -/
lemma local_minimax_mixture_quantile {d : ℕ} {I : Type} [Fintype I]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    (pi : Measure I) [IsProbabilityMeasure pi]
    (n : ℕ) (gamma : ℝ) (r : ℝ≥0∞) (c eg em a : ℝ)
    (ref : Candidate (Cube d)) (proj : MetricProjection (cubeMeasure d))
    (z0 : local_set_2 r c eg em ref) (z : I → local_set_2 r c eg em ref)
    (target : L2 (cubeMeasure d)) (hg : 0 ≤ gamma) (hg1 : gamma < 1)
    (hcommon : ∀ i, proj (candidateTarget (z i).pair.1) = target)
    (hsep : 2*a ≤ dist (proj (candidateTarget z0.pair.1)) target)
    (htv : total_variation
      (sampleLaw (observationLaw (cubeMeasure d) z0.pair.1) n)
      (pi.bind (fun i => sampleLaw (observationLaw (cubeMeasure d) (z i).pair.1) n)) <
        1-2*gamma) :
    ENNReal.ofReal a ≤ local_minimax_risk n gamma r c eg em ref proj := by
  let P0 := sampleLaw (observationLaw (cubeMeasure d) z0.pair.1) n
  let P := fun i => sampleLaw (observationLaw (cubeMeasure d) (z i).pair.1) n
  letI := observationLaw_probability (cubeMeasure d) z0.pair.1 z0.pair.2.2.2.2.2.2.1
  letI (i : I) := observationLaw_probability (cubeMeasure d) (z i).pair.1
    (z i).pair.2.2.2.2.2.2.1
  haveI : IsProbabilityMeasure P0 := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : Fin n => observationLaw (cubeMeasure d) z0.pair.1))
  haveI (i : I) : IsProbabilityMeasure (P i) := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : Fin n => observationLaw (cubeMeasure d) (z i).pair.1))
  haveI : IsProbabilityMeasure (pi.bind P) :=
    isProbabilityMeasure_bind (measurable_of_finite P).aemeasurable
      (Filter.Eventually.of_forall fun _ => inferInstance)
  apply le_iInf
  intro T
  have hT := T.2
  have hmeas : Measurable (fun s => proj (T.1 s)) := by fun_prop
  have htest := Causalean.Stat.half_one_sub_tvDist_le_max_error
    (P₀ := P0) (P₁ := pi.bind P) hmeas hsep
  have hstrict : gamma < max
      (P0.real {s | a ≤ dist (proj (T.1 s)) (proj (candidateTarget z0.pair.1))})
      ((pi.bind P).real {s | a ≤ dist (proj (T.1 s)) target}) := by
    change Causalean.Stat.tvDist P0 (pi.bind P) < 1-2*gamma at htv
    linarith
  rcases lt_max_iff.mp hstrict with h0 | h1
  · apply le_iSup_of_le z0
    apply nonnegativeQuantile_lower_of_strict_tail _ _ (by fun_prop) _ _ hg1
    simpa only [dist_eq_norm] using h0
  · have hex : ∃ i, gamma < (P i).real {s | a ≤ dist (proj (T.1 s)) target} := by
      by_contra h
      have hall : ∀ i, (P i).real {s | a ≤ dist (proj (T.1 s)) target} ≤ gamma := by
        simpa only [not_exists, not_lt] using h
      have hb : (pi.bind P) {s | a ≤ dist (proj (T.1 s)) target} ≤ ENNReal.ofReal gamma := by
        rw [Measure.bind_apply (Causalean.Stat.measurableSet_error hmeas target a) (measurable_of_finite P).aemeasurable]
        calc
          _ ≤ ∫⁻ _ : I, ENNReal.ofReal gamma ∂pi := by
            apply lintegral_mono
            intro i
            have hi := ENNReal.ofReal_le_ofReal (hall i)
            rwa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hi
          _ = _ := by simp
      have hb' := ENNReal.toReal_le_of_le_ofReal hg hb
      exact (not_le_of_gt h1) hb'
    obtain ⟨i, hi⟩ := hex
    apply le_iSup_of_le (z i)
    apply nonnegativeQuantile_lower_of_strict_tail _ _ (by fun_prop) _ _ hg1
    simpa only [hcommon i, dist_eq_norm] using hi

/-- If [two treated-minus-control regression contrasts agree almost everywhere under
the population measure](hyp:heq), then [their L2 targets are equal, including when
the contrasts are not square integrable and both targets are defined as zero](goal). -/
lemma candidateTargetGeneral_congr_ae {X : Type*} [MeasurableSpace X]
    (PX : Measure X) (g h : Bool → X → ℝ)
    (heq : (fun x => g true x-g false x) =ᵐ[PX] (fun x => h true x-h false x)) :
    candidateTargetGeneral PX g = candidateTargetGeneral PX h := by
  unfold candidateTargetGeneral
  split_ifs with hg hh hh
  · exact hg.toLp_congr hh heq
  · exact False.elim (hh ((memLp_congr_ae heq).mp hg))
  · exact False.elim (hg ((memLp_congr_ae heq).mpr hh))
  · rfl

/-- For [an Lr exponent](hyp:r), if [the propensity and outcome perturbations satisfy
the measurability, exponent, norm, and cap constraints](hyp:h), then
[negating the outcome perturbation preserves all those constraints](goal). -/
lemma lower_constraints_neg_right {d : ℕ} (r : ℝ≥0∞) (c eg em : ℝ)
    (u v : Cube d → ℝ) (h : assumption_lr_lower_constraints r c eg em u v) :
    assumption_lr_lower_constraints r c eg em u (fun x => -v x) := by
  rcases h with ⟨hr, hu, hv, hur, hui, hvr, hvi⟩
  refine ⟨hr, hu, by fun_prop, hur, hui, ?_, ?_⟩
  · change eLpNorm (-v) r (cubeMeasure d) ≤ _
    rw [eLpNorm_neg]
    exact hvr
  · change eLpNorm (-v) ⊤ (cubeMeasure d) ≤ _
    rw [eLpNorm_neg]
    exact hvi

/-- For [an Lr exponent](hyp:r), assume [the overlap constant is positive](hyp:hc),
[the two perturbations satisfy the lower-bound norm and cap constraints](hyp:h),
[the covariate dimension is positive](hyp:hd), [there is at least one partition cell](hyp:hN),
and [the cells form an equal-mass measurable partition](hyp:hpartition). Then
[the alternative constructed with the negated outcome perturbation has exactly the L2 target
of the contrast twice the product of the original perturbations](goal). -/
lemma product_alternative_target {d : ℕ} (r : ℝ≥0∞) (c eg em : ℝ)
    (hc : 0 < c) (u v : Cube d → ℝ)
    (h : assumption_lr_lower_constraints r c eg em u v)
    (N : ℕ) (hd : 1 ≤ d) (hN : 1 ≤ N) (cellOf : Cube d → Fin N)
    (hpartition : equalMassPartition N cellOf) (lam : Fin N → Bool) :
    candidateTarget (cate_main_construction c u (fun x => -v x) N hd hN cellOf hpartition lam) =
      candidateTarget (fun _ => 1/2, fun a x => if a then 2*u x*v x else 0) := by
  apply candidateTargetGeneral_congr_ae
  have hcu := capped_ae (cubeMeasure d) (c/4) (by positivity) u h.2.2.2.2.1
  have hcv := capped_ae (cubeMeasure d) (c/8) (by positivity) (fun x => -v x)
    (lower_constraints_neg_right r c eg em u v h).2.2.2.2.2.2
  filter_upwards [hcu, hcv] with x hx hy
  rw [common_cate, hx, hy]
  simp only [Bool.false_eq_true, ite_false, ite_true, sub_zero]
  ring

/-- If [the overlap constant is positive](hyp:hc) [and below one quarter](hyp:hc1),
[the covariate dimension is positive](hyp:hd), [there is at least one cell](hyp:hN),
and [the cells form an equal-mass measurable partition](hyp:hpartition), then
[the constructed alternative's binary observation kernel equals its Bernoulli mass formula
for every sign assignment, covariate, treatment, and outcome](goal). -/
lemma product_alternative_kernel {d : ℕ} (c : ℝ) (hc : 0 < c) (hc1 : c < 1/4)
    (u v : Cube d → ℝ) (N : ℕ) (hd : 1 ≤ d) (hN : 1 ≤ N)
    (cellOf : Cube d → Fin N) (hpartition : equalMassPartition N cellOf) :
    assumption_pin_11 c u v N hd hN cellOf hpartition := by
  intro lam x a y
  have hrange := cate_main_construction_range c hc hc1 u v N hd hN cellOf hpartition lam x
  have hclip (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : clipProbability t = t := by
    simp only [clipProbability, max_eq_left ht.1, min_eq_left ht.2]
  have hm := hclip _ hrange.1
  have hg := hclip _ (hrange.2 a)
  change binaryMeasure _ x {(a,y)} = _
  have hsingle (z : Candidate (Cube d)) :
      binaryMeasure z x {(a,y)} = ENNReal.ofReal (binaryMass z x a y) := by
    cases a <;> cases y <;>
      simp [binaryMeasure, Fintype.sum_bool, Measure.smul_apply,
        Measure.dirac_apply' _ (measurableSet_singleton _)]
  rw [hsingle]
  simp only [binaryMass, hm, hg]

/-- In [positive covariate dimension](hyp:hd), for [an Lr exponent](hyp:r),
assume [a positive overlap constant](hyp:hc) [below one quarter](hyp:hc1),
[a positive confidence level](hyp:hg) [below one half](hyp:hg1),
[nonnegative regression and propensity error radii](hyp:heg,hem),
[a projection that fixes zero](hyp:hzero), and [two measurable perturbations satisfying
the lower-bound norm and cap constraints](hyp:h). Then [one quarter of the projected
product-target norm is a lower bound on the local minimax risk around the constant reference pair](goal). -/
lemma product_pair_lower_quantile {d : ℕ} (hd : 1 ≤ d) (r : ℝ≥0∞)
    (c gamma eg em : ℝ) (hc : 0 < c) (hc1 : c < 1/4)
    (hg : 0 < gamma) (hg1 : gamma < 1/2) (heg : 0 ≤ eg) (hem : 0 ≤ em)
    (n : ℕ) (proj : MetricProjection (cubeMeasure d)) (hzero : proj 0 = 0)
    (u v : Cube d → ℝ) (h : assumption_lr_lower_constraints r c eg em u v) :
    ENNReal.ofReal (‖proj (candidateTarget (fun _ => 1/2,
      fun a x => if a then 2*u x*v x else 0))‖/4) ≤
        local_minimax_risk n gamma r c eg em (constantPair (Cube d)) proj := by
  classical
  obtain ⟨N, hNlarge⟩ := exists_nat_gt
    (max 1 ((n : ℝ)*(n-1)/(2*(1-2*gamma))))
  have hNr : 0 < (N : ℝ) := lt_trans zero_lt_one ((le_max_left _ _).trans_lt hNlarge)
  have hN : 1 ≤ N := Nat.succ_le_iff.mpr (by exact_mod_cast hNr)
  have hcollision : (n : ℝ)*(n-1)/(2*N) < 1-2*gamma := by
    have hbound := (le_max_right _ _).trans_lt hNlarge
    have hslack : 0 < 2*(1-2*gamma) := by linarith
    have hmul := (div_lt_iff₀ hslack).mp hbound
    apply (div_lt_iff₀ (by positivity : 0 < 2*(N : ℝ))).mpr
    nlinarith
  let cellOf := cellIndex d N hd hN
  have hpartition : equalMassPartition N cellOf := firstCoordinate_equalMass N hd hN
  have hneg := lower_constraints_neg_right r c eg em u v h
  have hlocal := nuisance_radius_1 hd r c eg em hc hc1 heg hem
    u (fun x => -v x) hneg N hN cellOf hpartition
  choose z hz using hlocal
  have hrefmeas : measurablePair (constantPair (Cube d)) := by
    constructor
    · fun_prop
    · intro a; fun_prop
  let ref : local_set_2 r c eg em (constantPair (Cube d)) :=
    ⟨⟨constantPair (Cube d), by
      refine ⟨(lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 2) h.1), hc, hc1,
        heg, hem, hrefmeas, ?_, ?_, ?_, ?_⟩
      · intro a; simp [normBound, constantPair]
      · simp [normBound, constantPair]
      · exact Filter.Eventually.of_forall fun _ => by dsimp [constantPair]; constructor <;> linarith
      · intro a
        exact Filter.Eventually.of_forall fun _ => by dsimp [constantPair]; constructor <;> linarith⟩⟩
  let P := fun lam : Fin N → Bool => sampleLaw (observationLaw (cubeMeasure d) (z lam).pair.1) n
  let Q := (SharedSignCollision.signPrior N).bind P
  letI (lam : Fin N → Bool) := observationLaw_probability (cubeMeasure d)
    (z lam).pair.1 (z lam).pair.2.2.2.2.2.2.1
  letI := observationLaw_probability (cubeMeasure d) (constantPair (Cube d)) hrefmeas
  haveI (lam : Fin N → Bool) : IsProbabilityMeasure (P lam) := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : Fin n => observationLaw (cubeMeasure d) (z lam).pair.1))
  haveI : IsProbabilityMeasure Q :=
    isProbabilityMeasure_bind (measurable_of_finite P).aemeasurable
      (Filter.Eventually.of_forall fun _ => inferInstance)
  have hQ : Q = ((2 : ℝ≥0∞)^N)⁻¹ • ∑ lam : Fin N → Bool,
      sampleLaw (observationLaw (cubeMeasure d)
        (cate_main_construction c u (fun x => -v x) N hd hN cellOf hpartition lam)) n := by
    dsimp only [Q]
    rw [SharedSignCollision.signPrior_bind]
    simp only [P, hz]
  have hTVprob : assumption_pin_21
      (sampleLaw (observationLaw (cubeMeasure d) (constantPair (Cube d))) n)
      (((2 : ℝ≥0∞)^N)⁻¹ • ∑ lam : Fin N → Bool,
        sampleLaw (observationLaw (cubeMeasure d)
          (cate_main_construction c u (fun x => -v x) N hd hN cellOf hpartition lam)) n) := by
    rw [← hQ]
    exact ⟨inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin n =>
      observationLaw (cubeMeasure d) (constantPair (Cube d)))), inferInstance⟩
  have hTV := ate_case1_hellinger_bound hd r c eg em hc hc1 u (fun x => -v x)
    hneg N hN cellOf hpartition
    (product_alternative_kernel c hc hc1 u (fun x => -v x) N hd hN cellOf hpartition) n hTVprob
  rw [← hQ] at hTV
  let target := candidateTarget (fun _ : Cube d => 1/2,
    fun a x => if a then 2*u x*v x else 0)
  apply local_minimax_mixture_quantile (SharedSignCollision.signPrior N)
    n gamma r c eg em (‖proj target‖/4) (constantPair (Cube d)) proj ref z (proj target)
    hg.le (by linarith)
  · intro lam
    rw [hz]
    exact congrArg (fun f => proj f)
      (product_alternative_target r c eg em hc u v h N hd hN cellOf hpartition lam)
  · change 2*(‖proj target‖/4) ≤ dist (proj (candidateTarget (constantPair (Cube d)))) (proj target)
    rw [confidence_reference_target, hzero, dist_zero_left]
    linarith [norm_nonneg (proj target)]
  · exact hTV.trans_lt hcollision

/-- In [positive covariate dimension](hyp:hd), for [an Lr exponent](hyp:r),
assume [a positive overlap constant](hyp:hc) [below one quarter](hyp:hc1),
[a positive confidence level](hyp:hg) [below one half](hyp:hg1),
[nonnegative regression and propensity error radii](hyp:heg,hem), and
[a metric projection that fixes zero](hyp:hzero). Then [one quarter of the supremum
of feasible projected product-target norms is no greater than the local minimax risk
around the constant reference pair](goal). -/
lemma generic_product_lower_bound_of_zero {d : ℕ} (hd : 1 ≤ d) (r : ℝ≥0∞)
    (c gamma eg em : ℝ) (hc : 0 < c) (hc1 : c < 1/4)
    (hg : 0 < gamma) (hg1 : gamma < 1/2) (heg : 0 ≤ eg) (hem : 0 ≤ em)
    (n : ℕ) (proj : MetricProjection (cubeMeasure d)) (hzero : proj 0 = 0) :
    generic_product_lower r c eg em proj ≤
      local_minimax_risk n gamma r c eg em (constantPair (Cube d)) proj := by
  unfold generic_product_lower
  simp_rw [ENNReal.mul_iSup]
  refine iSup_le fun u => iSup_le fun v => iSup_le fun h => ?_
  have hp := product_pair_lower_quantile hd r c gamma eg em hc hc1 hg hg1 heg hem n proj hzero u v h
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)] at hp
  norm_num only [ENNReal.ofReal_ofNat] at hp
  simpa only [div_eq_mul_inv, one_mul, mul_comm] using hp

end
end Papers.CateLrNov22.Prior
