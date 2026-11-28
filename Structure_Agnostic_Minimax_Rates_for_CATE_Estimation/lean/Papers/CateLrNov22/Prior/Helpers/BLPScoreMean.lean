module
public import Papers.CateLrNov22.Prior.Helpers.BLPObservationScore
public import Papers.CateLrNov22.Prior.Helpers.BLPBiasFactors

/-! Exact population means of the actual whitened DR scores.

The conditional-expectation pull-out is applied to integrable products, so
unbounded features require neither a bounded envelope nor a Borel sample space.
-/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators InnerProductSpace
noncomputable section

/-- If [G is a sub-sigma-algebra of the ambient measurable space](hyp:hG), [Y is
integrable](hyp:hY), [the vector weight W is strongly measurable with respect to G](hyp:hW),
and [Y times W is integrable](hyp:hYW), then [the conditional mean of Y given G times W
is integrable and has the same population integral as Y times W](goal). -/
lemma blp_integral_conditional_smul {Ω : Type*} (G : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hG : G ≤ mΩ) {k : ℕ} (Y : Ω → ℝ) (W : Ω → Euclid k)
    (hY : Integrable Y μ) (hW : StronglyMeasurable[G] W)
    (hYW : Integrable (fun w => Y w • W w) μ) :
    Integrable (fun w => μ[Y | G] w • W w) μ ∧
    (∫ w, Y w • W w ∂μ) = ∫ w, μ[Y | G] w • W w ∂μ := by
  letI : IsFiniteMeasure (μ.trim hG) := isFiniteMeasure_trim hG
  have hp := condExp_smul_of_aestronglyMeasurable_right hY hYW
    hW.aestronglyMeasurable
  refine ⟨integrable_condExp.congr hp, ?_⟩
  exact (integral_condExp hG).symm.trans (integral_congr_ae hp)

/-- Suppose [the features are measurable](hyp:heta), [their second-moment matrix is positive
definite](hyp:hcov), [overlap holds with constant co](hyp:ho), and [outcomes lie between
Ymin and Ymax with interval length MY](hyp:hy). If [the fixed regression and propensity
estimates are measurable and clipped to the outcome and overlap intervals](hyp:hfixed) and
[the conditional pseudo-outcome bias satisfies both mixed-bias identities](hyp:hmean), then
[the pseudo-outcome residual from the population CATE BLP times the whitened features and
the mixed-bias function times those features are both integrable, and their population
integrals are equal; the mixed-bias function is the propensity error times the sum of the
treated regression error divided by the estimated propensity and the control regression
error divided by one minus that propensity](goal). -/
lemma blp_fixed_score_mean {P : Causalean.PO.POSystem} {X : Type*}
    [MeasurableSpace X] (S : ObservationSystem (P := P) (X := X))
    {k : ℕ} (eta : X → Euclid k) (heta : Measurable eta)
    (hcov : assumption_lr_blp_feature_covariance (designLaw S) eta)
    (co Ymin Ymax MY : ℝ) (ho : overlapAt S co)
    (hy : intervalOutcome S Ymin Ymax MY)
    (g : Bool → X → ℝ) (m : X → ℝ)
    (hfixed : assumption_mixed_bias_fixed g m co Ymin Ymax)
    (hmean : assumption_pin_25 S g m) :
    let W := whitenedFeature (designLaw S) eta
    let v := (blp (designLaw S) eta
      (candidateTargetGeneral (designLaw S) (outcomeRegression S))).1
    let b := fun x => (m x-propensity S x)*
      ((g true x-outcomeRegression S true x)/m x+
        (g false x-outcomeRegression S false x)/(1-m x))
    Integrable (fun z : Observation X =>
      (dr_pseudo_outcome z g (inducedWeight m)-inner ℝ v (eta z.1)) • W z.1) S.P_Z ∧
    Integrable (fun x => b x • W x) (designLaw S) ∧
    (∫ z : Observation X,
      (dr_pseudo_outcome z g (inducedWeight m)-inner ℝ v (eta z.1)) • W z.1 ∂S.P_Z) =
      ∫ x, b x • W x ∂designLaw S := by
  letI : IsProbabilityMeasure (designLaw S) := Measure.isProbabilityMeasure_map
    S.toPOBackdoorSystem.measurable_factualX.aemeasurable
  let W := whitenedFeature (designLaw S) eta
  let v := (blp (designLaw S) eta
    (candidateTargetGeneral (designLaw S) (outcomeRegression S))).1
  let b := fun x => (m x-propensity S x)*
    ((g true x-outcomeRegression S true x)/m x+
      (g false x-outcomeRegression S false x)/(1-m x))
  let Y := fun z : Observation X => dr_pseudo_outcome z g (inducedWeight m)
  have hW : Measurable W := by unfold W whitenedFeature; fun_prop
  have hg (a) : Measurable (g a) := hfixed.1 a
  have hm : Measurable m := hfixed.2.1
  have hq (a) : Measurable (outcomeRegression S a) := S.2.1 a
  have hp : Measurable (propensity S) := S.2.2.1
  have hb : Measurable b := by dsimp [b]; fun_prop
  have hcate : Measurable (cate S) := by unfold cate; fun_prop
  have hg0 : Measurable (fun dx : Bool × X => g dx.1 dx.2) :=
    measurable_from_prod_countable_right hg
  have hg' : Measurable (fun z : Observation X => g z.2.1 z.1) :=
    hg0.comp (measurable_snd.fst.prodMk measurable_fst)
  have hw' : Measurable (fun z : Observation X => inducedWeight m z.2.1 z.1) := by
    have ht : Measurable (fun dx : Bool × X => inducedWeight m dx.1 dx.2) := by
      apply measurable_from_prod_countable_right
      intro a
      cases a <;> simp only [inducedWeight, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
    exact ht.comp (measurable_snd.fst.prodMk measurable_fst)
  have hY : Measurable Y := by dsimp [Y, dr_pseudo_outcome]; fun_prop
  have hX : Measurable (observedX S) := by fun_prop [observedX]
  have hZ : Measurable (observation S) := by fun_prop [observation, ObservationSystem.factualZ]
  have hWX : StronglyMeasurable[S.toPOBackdoorSystem.sigmaX]
      (fun w => W (observedX S w)) := by
    first | fun_prop | exact (hW.comp (comap_measurable _)).stronglyMeasurable
  have hWi : Integrable W (designLaw S) := by
    apply integrable_piLp_iff.mpr
    intro j
    have hj : MemLp (fun x => W x j) 2 (designLaw S) := by
      change MemLp (fun x => ∑ i,
        inverseSqrt (featureCovariance (designLaw S) eta) j i * eta x i) 2 (designLaw S)
      exact memLp_finsetSum _ (fun i _ =>
        (feature_coordinate_memLp (designLaw S) eta heta hcov i).const_mul _)
    exact hj.integrable (by norm_num)
  have hWiX := hWi.comp_measurable hX
  have hYb : ∀ᵐ w ∂P.μ, ‖Y (observation S w)‖ ≤ MY*(1+1/co) := by
    filter_upwards [hy.2.2] with w hw
    rw [hy.2.1]
    exact dr_pseudo_outcome_interval_bound g m co Ymin Ymax ho.1
      hfixed.2.2.1 hfixed.2.2.2 (observation S w) hw
  have hYi : Integrable (fun w => Y (observation S w)) P.μ :=
    Integrable.of_bound (hY.comp hZ).aestronglyMeasurable _ hYb
  have hYWi : Integrable (fun w => Y (observation S w) • W (observedX S w)) P.μ :=
    hWiX.bdd_smul _ (hY.comp hZ).aestronglyMeasurable hYb
  have hcWi : Integrable (fun x => cate S x • W x) (designLaw S) :=
    hWi.bdd_smul _ hcate.aestronglyMeasurable
      (blp_observation_cate_bound S co Ymin Ymax MY ho hy)
  have hres := blp_observation_projection_residual S eta heta hcov co Ymin Ymax MY ho hy
  have hvWi : Integrable (fun x => inner ℝ v (eta x) • W x) (designLaw S) := by
    have he : (fun x => cate S x • W x) -
        (fun x => (cate S x-inner ℝ v (eta x)) • W x) =
        (fun x => inner ℝ v (eta x) • W x) := by
      funext x
      dsimp only [Pi.sub_apply]
      rw [← sub_smul]
      congr 1
      ring
    exact he ▸ hcWi.sub hres.1
  have hproj : Integrable (fun w => inner ℝ v (eta (observedX S w)) •
      W (observedX S w)) P.μ := hvWi.comp_measurable hX
  have hcond := blp_integral_conditional_smul S.toPOBackdoorSystem.sigmaX P.μ
    S.toPOBackdoorSystem.sigmaX_le _ _ hYi hWX hYWi
  have heq : (fun w => P.μ[fun w => Y (observation S w) |
        S.toPOBackdoorSystem.sigmaX] w • W (observedX S w)) =ᵐ[P.μ]
      fun w => (cate S (observedX S w)+b (observedX S w)) • W (observedX S w) := by
    filter_upwards [hmean.2] with w hw
    change P.μ[fun w => Y (observation S w) | S.toPOBackdoorSystem.sigmaX] w -
      cate S (observedX S w) = b (observedX S w) at hw
    rw [show P.μ[fun w => Y (observation S w) | S.toPOBackdoorSystem.sigmaX] w =
      cate S (observedX S w)+b (observedX S w) by linarith]
  have hsum : Integrable (fun x => (cate S x+b x) • W x) (designLaw S) :=
    (integrable_map_measure (by fun_prop) hX.aemeasurable).mpr (hcond.1.congr heq)
  have hbWi : Integrable (fun x => b x • W x) (designLaw S) := by
    have he : (fun x => (cate S x+b x) • W x) -
        (fun x => cate S x • W x) = (fun x => b x • W x) := by
      funext x
      simp only [Pi.sub_apply, ← sub_smul, add_sub_cancel_left]
    exact he ▸ hsum.sub hcWi
  have hscore : Measurable (fun z : Observation X =>
      (Y z-inner ℝ v (eta z.1)) • W z.1) := by fun_prop
  have hscorei : Integrable (fun z : Observation X =>
      (Y z-inner ℝ v (eta z.1)) • W z.1) S.P_Z := by
    apply (integrable_map_measure hscore.aestronglyMeasurable hZ.aemeasurable).mpr
    change Integrable (fun w => (Y (observation S w)-inner ℝ v
      (eta (observedX S w))) • W (observedX S w)) P.μ
    simp_rw [sub_smul]
    exact hYWi.sub hproj
  refine ⟨hscorei, hbWi, ?_⟩
  change (∫ z : Observation X, (Y z-inner ℝ v (eta z.1)) • W z.1 ∂S.P_Z) = _
  change (∫ z : Observation X, (Y z-inner ℝ v (eta z.1)) • W z.1
    ∂P.μ.map (observation S)) = ∫ x, b x • W x ∂designLaw S
  rw [integral_map (μ := P.μ) hZ.aemeasurable hscore.aestronglyMeasurable]
  change (∫ w, (Y (observation S w)-inner ℝ v (eta (observedX S w))) •
    W (observedX S w) ∂P.μ) = _
  simp_rw [sub_smul]
  rw [integral_sub hYWi hproj, hcond.2, integral_congr_ae heq]
  have hsumint := integral_map hX.aemeasurable hsum.aestronglyMeasurable
  have hprojint := integral_map hX.aemeasurable hvWi.aestronglyMeasurable
  rw [← hsumint, ← hprojint]
  change (∫ x, (cate S x+b x) • W x ∂designLaw S) -
    (∫ x, inner ℝ v (eta x) • W x ∂designLaw S) = _
  rw [← integral_sub hsum hvWi]
  calc
    _ = (∫ x, (cate S x-inner ℝ v (eta x)) • W x + b x • W x ∂designLaw S) := by
      congr 1
      funext x
      simp only [← sub_smul, ← add_smul]
      congr 1
      ring
    _ = _ := by rw [integral_add hres.1 hbWi, hres.2, zero_add]

/-- If [the features are measurable](hyp:heta) and [their second-moment matrix is positive
definite](hyp:hcov), then, for [the nuisance exponent r, possibly infinite](hyp:r),
under [the observation upper-bound conditions, including balanced folds, measurable nuisance
procedures, consistency, unconfoundedness, overlap, bounded outcomes, and the Lr nuisance
error guarantees on E](hyp:hcond), [for every sample in E and every fold, the clipped
pseudo-outcome score relative to the population CATE BLP is integrable and its population
mean has norm at most the BLP product functional with propensity radius em, regression
radius 2eg/co, and respective uniform caps one and 2MY/co](goal). -/
lemma blp_fold_score_mean_bound {P : Causalean.PO.POSystem} {X : Type*}
    [MeasurableSpace X] (S : ObservationSystem (P := P) (X := X))
    {k n L : ℕ} (eta : X → Euclid k) (heta : Measurable eta)
    (hcov : assumption_lr_blp_feature_covariance (designLaw S) eta)
    (r : ℝ≥0∞) (fold : Fin L → Finset (Fin n))
    (input : NuisanceInput (X := X) fold)
    (co Ymin Ymax MY eg em delta deltaNuis : ℝ) (E : Set (Sample X n))
    (hcond : upperObservationConditions S r fold input co Ymin Ymax MY eg em delta deltaNuis E) :
    ∀ sample ∈ E, ∀ j : Fin L,
      let W := fun z : Observation X => whitenedFeature (designLaw S) eta z.1
      let β := Matrix.toEuclideanLin (inverseSqrt (featureCovariance (designLaw S) eta))⁻¹
        (blp (designLaw S) eta
          (candidateTargetGeneral (designLaw S) (outcomeRegression S))).1
      let Y := fun z => dr_pseudo_outcome z
        (clippedRegression fold (nuisanceRegression fold input) Ymin Ymax sample j)
        (inducedWeight (clippedPropensity fold (nuisancePropensity fold input) co sample j))
      Integrable (blp_score W Y β) S.P_Z ∧
      ENNReal.ofReal ‖∫ z, blp_score W Y β z ∂S.P_Z‖ ≤
        blp_product (designLaw S) eta r em (2*eg/co) 1 (2*MY/co) := by
  have hfold := blp_fold_bias_bound S eta r fold input co Ymin Ymax MY eg em
    delta deltaNuis E hcond
  rcases hcond with ⟨hr, hbal, hreg, hprop, hc, hi, ho, hr1, hnuis, hradii,
    hinput, hy, hpin, hd, hd1⟩
  intro sample hsample j
  let g := clippedRegression fold (nuisanceRegression fold input) Ymin Ymax sample j
  let m := clippedPropensity fold (nuisancePropensity fold input) co sample j
  have hgm (a : Bool) : Measurable (g a) := by
    change Measurable (fun x => min (max
      (nuisanceRegression fold input j ((fun i => sample i.1), (a,x))) Ymin) Ymax)
    fun_prop
  have hmm : Measurable m := by
    change Measurable (fun x => min (max
      (nuisancePropensity fold input j ((fun i => sample i.1), x)) co) (1-co))
    fun_prop
  have hmb (x : X) : co ≤ m x ∧ m x ≤ 1-co :=
    ⟨le_min (le_max_right _ _) (by linarith [ho.2.1]), min_le_right _ _⟩
  have hgb (a : Bool) (x : X) : Ymin ≤ g a x ∧ g a x ≤ Ymax :=
    ⟨le_min (le_max_right _ _) hy.1, min_le_right _ _⟩
  obtain ⟨hmean, hbound⟩ := hfold sample hsample j
  have hm := blp_fixed_score_mean S eta heta hcov co Ymin Ymax MY ho hy g m
    ⟨hgm, hmm, hmb, hgb⟩ hmean
  have heq := funext (blp_observed_score_eq (designLaw S) eta hcov
    (fun z => dr_pseudo_outcome z g (inducedWeight m))
    (blp (designLaw S) eta
      (candidateTargetGeneral (designLaw S) (outcomeRegression S))).1)
  dsimp only
  rw [heq]
  exact ⟨hm.1, hm.2.2 ▸ hbound⟩

end
end Papers.CateLrNov22.Prior
