module
public import Papers.GeneralFunctional.AteCubeComponents
public import Papers.GeneralFunctional.AteTestingComponents
public import Papers.GeneralFunctional.AteParametricComponents
public import Papers.GeneralFunctional.Helpers.ATEHellinger
public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace Papers.GeneralFunctional.AteLowerComponents
open AteHellingerFoundations AteParametricComponents

/-- Assume [positivity `0 < K`](hyp:hK), and [positivity `0 < n`](hyp:hn), and [the identity `(PX : Measure (AteCube K)) = ateCubeReference K`](hyp:hU), and [measurability of `mhat`](hyp:hm), and [the measurability requirements `∀ d, Measurable (ghat d)`](hyp:hg), and [one margin strictly between zero and one half bounding both fitted probabilities and both arm means away from zero and one (`Assumptions.EstimatorMargin mhat ghat c`)](hyp:hb), and [the confidence level strictly between one half and one (`Assumptions.AteOnlyQuantile ξ`)](hyp:hξ), and [the scalar inputs `εm, εg`](hyp:εm,εg), and [both error radii at most the chosen overlap margin (`Assumptions.Pin7 εm εg c`)](hyp:hs). Then [The full candidate class has the product-error lower bound under the source small-radius conditions](goal).

The conclusion in notation is `ENNReal.ofReal (↑εm * ↑εg) ≤ Definitions.AteMinimaxRisk K n hn PX hU ξ ⋯ (ateUncertaintyClass PX mhat ghat εm εg)`. -/
lemma product_lower_bound (K n : ℕ) (hK : 0 < K) (hn : 0 < n)
    (PX : ProbabilityMeasure (AteCube K)) (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ)
    (hm : Measurable mhat) (hg : ∀ d, Measurable (ghat d))
    (c ξ : ℝ) (hb : Assumptions.EstimatorMargin mhat ghat c)
    (hξ : Assumptions.AteOnlyQuantile ξ) (εm εg : ℝ≥0)
    (hs : Assumptions.Pin7 εm εg c) :
    ENNReal.ofReal ((εm : ℝ) * (εg : ℝ)) ≤
      Definitions.AteMinimaxRisk K n hn PX hU ξ
        ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ (ateUncertaintyClass PX mhat ghat εm εg) := by
  classical
  let δ : ℝ := (2 * ξ - 1) ^ 2 / 4
  have hgap : 0 < 2 * ξ - 1 := by linarith [hξ.1]
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδ2 : δ < 2 := by dsimp only [δ]; nlinarith [hξ.1, hξ.2]
  have hslack : 1 - ξ < (1 - Real.sqrt (δ * (1 - δ / 4))) / 2 :=
    testing_quantile_slack_strict ξ hξ
  obtain ⟨r, hr, hsize⟩ := AteCubeComponents.partition_size_exists n hn c δ hb.1 hδ0
  have hbase := nuisance_pair_of_margin mhat ghat hm hg c hb
  obtain ⟨B, hB, hpart⟩ := AteCubeComponents.selected_partition_exists K hK PX hU mhat hm
    hbase.2.2.1 r hr
  let A := Fin (2 ^ (r - 1)) → Bool
  let : MeasurableSpace (Option A) := ⊤
  let Ω := (AteCube K × Bool) × Bool
  let C := ateUncertaintyClass PX mhat ghat εm εg
  let baseline : {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) // IsAteNuisancePair mg.1 mg.2} :=
    ⟨(mhat, ghat), hbase⟩
  have hbaseC : baseline ∈ C := by
    constructor
    · intro d
      simp [baseline, l2Error]
    · simp [baseline, l2Error]
  let alt := fun a : A => Definitions.AteAlternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB a)
  have hvalid (a : A) := AteFeasibilityComponents.ate_alternatives_feasible PX mhat ghat hm hg c hb
    εm εg hs r hr B hB a
  let altC : A → C := fun a => ⟨⟨alt a, (hvalid a).1⟩, (hvalid a).2⟩
  let family : Option A → C := fun i => match i with
    | none => ⟨baseline, hbaseC⟩
    | some a => altC a
  let P : Kernel (Option A) (Fin n → Ω) :=
    ⟨fun i => Measure.pi (fun _ : Fin n => (ateBinaryLaw PX (family i).val.val.1
      (family i).val.val.2 (family i).val.property : Measure Ω)), measurable_of_countable _⟩
  have hP (i : Option A) : IsProbabilityMeasure (P i) := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin n =>
      (ateBinaryLaw PX (family i).val.val.1 (family i).val.val.2 (family i).val.property : Measure Ω)))
    infer_instance
  have hSome : Measurable (Option.some : A → Option A) := measurable_of_countable _
  let ρ : ProbabilityMeasure A := ⟨Definitions.AteMixingMeasure r hr, by
    unfold Definitions.AteMixingMeasure
    infer_instance⟩
  let prior : ProbabilityMeasure (Option A) := ρ.map hSome.aemeasurable
  let θ₀ : ℝ := Definitions.AteAlternativeTarget PX ghat
  let threshold : ℝ := (εm : ℝ) * (εg : ℝ)
  have hsep (a : A) : Definitions.AteAlternativeTarget PX (alt a).2 = θ₀ - 2 * threshold := by
    simpa only [alt, θ₀, threshold, mul_assoc] using
      AteSeparationComponents.ate_separation_actual PX mhat ghat hg c hb εm εg r hr B hB hpart a
  have hG : MeasurableSet {i : Option A | -θ₀ + 2 * threshold ≤
      -Definitions.AteAlternativeTarget PX (family i).val.val.2} := (Set.toFinite _).measurableSet
  have hmass : (prior : Measure (Option A)) {i | -θ₀ + 2 * threshold ≤
      -Definitions.AteAlternativeTarget PX (family i).val.val.2} = 1 := by
    rw [ProbabilityMeasure.map_apply' ρ hSome.aemeasurable hG]
    have hset : Option.some ⁻¹' {i : Option A | -θ₀ + 2 * threshold ≤
        -Definitions.AteAlternativeTarget PX (family i).val.val.2} = Set.univ := by
      apply Set.eq_univ_of_forall
      intro a
      change -θ₀ + 2 * threshold ≤ -Definitions.AteAlternativeTarget PX (alt a).2
      rw [hsep]
      linarith
    rw [hset, measure_univ]
  let μ : Measure Ω := ((PX : Measure (AteCube K)).prod (Measure.count : Measure Bool)).prod
    (Measure.count : Measure Bool)
  let P₀ : ProbabilityMeasure Ω := ateBinaryLaw PX mhat ghat hbase
  let Q : A → ProbabilityMeasure Ω := fun a => ateBinaryLaw PX (alt a).1 (alt a).2 (hvalid a).1
  let p₁ : Ω → ℝ := ateBinaryDensity mhat ghat
  let q₁ : A → Ω → ℝ := fun a => ateBinaryDensity (alt a).1 (alt a).2
  have hp : DensityRepresentative μ P₀ p₁ := binary_law_density PX mhat ghat hbase
  have hq (a : A) : DensityRepresentative μ (Q a) (q₁ a) :=
    binary_law_density PX (alt a).1 (alt a).2 (hvalid a).1
  have hjoint : Measurable (Function.uncurry q₁) :=
    alternatives_joint_measurable mhat ghat εm εg r hr B hB (fun a => (hvalid a).1)
  let μN : Measure (Fin n → Ω) := Measure.pi (fun _ : Fin n => μ)
  let PN : ProbabilityMeasure (Fin n → Ω) := ⟨Measure.pi (fun _ : Fin n => (P₀ : Measure Ω)), by infer_instance⟩
  let QN := fun a : A => Measure.pi (fun _ : Fin n => (Q a : Measure Ω))
  have hQN : Measurable QN := measurable_of_countable _
  let QM : ProbabilityMeasure (Fin n → Ω) := ⟨(ρ : Measure A).bind QN,
    isProbabilityMeasure_bind hQN.aemeasurable (Filter.Eventually.of_forall fun a => by
      dsimp only [QN]
      infer_instance)⟩
  let pN : (Fin n → Ω) → ℝ := fun x => ∏ i, p₁ (x i)
  let qN : (Fin n → Ω) → ℝ := fun x => ∫ a, ∏ i, q₁ a (x i) ∂(ρ : Measure A)
  have hpN : DensityRepresentative μN PN pN := iid_density μ P₀ p₁ hp n
  have hmix := finite_prior_iid_mixture_density ρ μ Q q₁ hq hjoint n
  have hqN : DensityRepresentative μN QM qN := ⟨hmix.1, hmix.2.1, hmix.2.2.symm⟩
  have hpos (x : Fin n → Ω) : 0 < pN x :=
    Finset.prod_pos fun i _ => (binary_density_positive mhat ghat c hb (x i)).2
  have hHdens := hellinger_eq_positive_reference_density μN PN QM pN qN hpN hqN hpos
  have hbind : (prior : Measure (Option A)).bind P = (QM : Measure (Fin n → Ω)) := by
    change Measure.join (Measure.map P (Measure.map Option.some (ρ : Measure A))) = _
    rw [Measure.map_map P.measurable hSome]
    rfl
  have hH : Causalean.Stat.Minimax.hellingerSqMeasure (P none) ((prior : Measure (Option A)).bind P) ≤ δ := by
    rw [hbind]
    change Causalean.Stat.Minimax.hellingerSqMeasure (PN : Measure (Fin n → Ω))
      (QM : Measure (Fin n → Ω)) ≤ δ
    rw [hHdens]
    exact HellingerBoundAte K n r hn hr PX hU mhat ghat hm hg c δ εm εg hb hs B hB hpart hsize
  apply AteTestingComponents.minimax_ge_of_point_null_kernel K n hn PX hU ξ threshold
    (-θ₀) δ ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ C family P hP (fun _ => rfl)
    (prior : Measure (Option A)) none
  · exact le_rfl
  · exact hG
  · exact hmass
  · exact hH
  · exact hδ2
  · exact hslack
/-- Assume [positivity of `n`](hyp:hn); [the equality `↑PX = ateCubeReference K`](hyp:hU); [measurability and unit-interval ranges of the Bernoulli propensity and outcome means (`IsAteNuisancePair mhat ghat`)](hyp:hbase); [positivity of `c`](hyp:hc0); [the numerical bounds `c < 1 / 2`](hyp:hc); [the quantified bounds `∀ (x : AteCube K), c ≤ mhat x`](hyp:hm); [the quantified bounds `∀ (x : AteCube K), c ≤ ghat true x ∧ ghat true x ≤ 1 - c`](hyp:hg); [the ATE confidence level range (`Assumptions.AteOnlyQuantile ξ`)](hyp:hξ); [the nonnegative real parameter `εg`](hyp:εg); [the numerical bounds `↑εg ≤ 1`](hyp:hε); [membership `⟨(mhat, ghat), hbase⟩ ∈ C`](hyp:hbaseC); [measurability and unit-interval probability ranges of every sign-indexed alternative nuisance pair (`∀ (a : ℝ), 0 ≤ a → a ≤ c → a ≤ ↑εg → ∃ (hv : IsAteNuisancePair mhat (AteParametricComponents.treated_shift ghat a)), ⟨(mhat, AteParametricComponents.treated_shift ghat a), hv⟩ ∈ C`)](hyp:hshiftC). Then [Actual two-point shifts give the truncated parametric contribution in every class containing those shifts](goal). -/
lemma parametric_lower_bound_of_class (K n : ℕ) (hn : 0 < n)
    (PX : ProbabilityMeasure (AteCube K)) (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ) (hbase : IsAteNuisancePair mhat ghat)
    (c ξ : ℝ) (hc0 : 0 < c) (hc : c < 1 / 2)
    (hm : ∀ x, c ≤ mhat x) (hg : ∀ x, c ≤ ghat true x ∧ ghat true x ≤ 1 - c)
    (hξ : Assumptions.AteOnlyQuantile ξ) (εg : ℝ≥0) (hε : (εg : ℝ) ≤ 1)
    (C : Set {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) // IsAteNuisancePair mg.1 mg.2})
    (hbaseC : (⟨(mhat, ghat), hbase⟩ : {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) // IsAteNuisancePair mg.1 mg.2}) ∈ C)
    (hshiftC : ∀ a : ℝ, 0 ≤ a → a ≤ c → a ≤ (εg : ℝ) →
      ∃ hv : IsAteNuisancePair mhat (treated_shift ghat a),
        (⟨(mhat, treated_shift ghat a), hv⟩ : {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) // IsAteNuisancePair mg.1 mg.2}) ∈ C) :
    ENNReal.ofReal ((c * Real.sqrt ((2 * ξ - 1) ^ 2 / 4) / 8) *
      min (εg : ℝ) (1 / Real.sqrt n)) ≤ Definitions.AteMinimaxRisk K n hn PX hU ξ
        ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ C := by
  classical
  let δ : ℝ := (2 * ξ - 1) ^ 2 / 4
  have hgap : 0 < 2 * ξ - 1 := by linarith [hξ.1]
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδ2 : δ < 2 := by dsimp only [δ]; nlinarith [hξ.1, hξ.2]
  let κ := c * Real.sqrt δ / 4
  let t := min (εg : ℝ) (1 / Real.sqrt n)
  let a := κ * t
  obtain ⟨hκ0, hκ1, ha0, haε, hac, haH⟩ := confidence_amplitude n hn c δ hc0 hc hδ0 hδ2 εg hε
  obtain ⟨hv, hAltC⟩ := hshiftC a ha0 hac haε
  let family : Bool → C := fun b => if b then ⟨⟨(mhat, treated_shift ghat a), hv⟩, hAltC⟩
    else ⟨⟨(mhat, ghat), hbase⟩, hbaseC⟩
  let Ω := (AteCube K × Bool) × Bool
  let P : Kernel Bool (Fin n → Ω) := ⟨fun i => Measure.pi (fun _ : Fin n =>
    (ateBinaryLaw PX (family i).val.val.1 (family i).val.val.2 (family i).val.property : Measure Ω)),
    measurable_of_countable _⟩
  have hP (i : Bool) : IsProbabilityMeasure (P i) := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin n =>
      (ateBinaryLaw PX (family i).val.val.1 (family i).val.val.2 (family i).val.property : Measure Ω)))
    infer_instance
  let θ₀ := Definitions.AteAlternativeTarget PX ghat
  have hsep : Definitions.AteAlternativeTarget PX (treated_shift ghat a) = θ₀ - a :=
    shift_target PX mhat ghat hbase a
  have hG : MeasurableSet {i : Bool | -θ₀ + 2 * (a / 2) ≤
      -Definitions.AteAlternativeTarget PX (family i).val.val.2} := (Set.toFinite _).measurableSet
  have htrue : true ∈ {i : Bool | -θ₀ + 2 * (a / 2) ≤
      -Definitions.AteAlternativeTarget PX (family i).val.val.2} := by
    change -θ₀ + 2 * (a / 2) ≤ -Definitions.AteAlternativeTarget PX (treated_shift ghat a)
    rw [hsep]
    linarith
  have hmass : (Measure.dirac true) {i : Bool | -θ₀ + 2 * (a / 2) ≤
      -Definitions.AteAlternativeTarget PX (family i).val.val.2} = 1 := by
    rw [Measure.dirac_apply' _ hG]
    exact Set.indicator_of_mem htrue _
  have hH : Causalean.Stat.Minimax.hellingerSqMeasure (P false) ((Measure.dirac true).bind P) ≤ δ := by
    rw [Measure.dirac_bind P.measurable]
    change Causalean.Stat.Minimax.hellingerSqMeasure
      (Measure.pi (fun _ : Fin n => (ateBinaryLaw PX mhat ghat hbase : Measure Ω)))
      (Measure.pi (fun _ : Fin n => (ateBinaryLaw PX mhat (treated_shift ghat a) hv : Measure Ω))) ≤ δ
    exact (shift_iid_hellinger_bound PX mhat ghat hbase c a hc0 ha0 hac hm hg n).trans haH
  have hslack : 1 - ξ < (1 - Real.sqrt (δ * (1 - δ / 4))) / 2 :=
    testing_quantile_slack_strict ξ hξ
  have hRisk : ENNReal.ofReal (a / 2) ≤ Definitions.AteMinimaxRisk K n hn PX hU ξ
      ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ C := by
    apply AteTestingComponents.minimax_ge_of_point_null_kernel K n hn PX hU ξ (a / 2)
      (-θ₀) δ ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ C family P hP (fun _ => rfl)
      (Measure.dirac true) false
    · exact le_rfl
    · exact hG
    · exact hmass
    · exact hH
    · exact hδ2
    · exact hslack
  have heq : (c * Real.sqrt ((2 * ξ - 1) ^ 2 / 4) / 8) * min (εg : ℝ) (1 / Real.sqrt n) = a / 2 := by
    dsimp only [a, κ, t, δ]
    ring
  rw [heq]
  exact hRisk

/-- Assume [`n` is positive](hyp:hn); [`(PX : Measure (AteCube K))` equals `ateCubeReference K`](hyp:hU); [`mhat` is measurable](hyp:hm); [for every `d`, `(ghat d)` is measurable](hyp:hg); [the margin lies strictly between zero and one half and bounds the fitted propensity and every fitted arm mean away from zero and one pointwise (`Assumptions.EstimatorMargin mhat ghat c`)](hyp:hb); [the quantile level lies strictly between one half and one (`Assumptions.AteOnlyQuantile ξ`)](hyp:hξ); [the nonnegative radiuss `εm εg`](hyp:εm,εg); [`(εg : ℝ)` is at most `1`](hyp:hε). Then [The full ATE candidate class has the confidence-scaled truncated parametric lower bound](goal). -/
lemma parametric_lower_bound (K n : ℕ) (hn : 0 < n)
    (PX : ProbabilityMeasure (AteCube K)) (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ)
    (hm : Measurable mhat) (hg : ∀ d, Measurable (ghat d))
    (c ξ : ℝ) (hb : Assumptions.EstimatorMargin mhat ghat c)
    (hξ : Assumptions.AteOnlyQuantile ξ) (εm εg : ℝ≥0) (hε : (εg : ℝ) ≤ 1) :
    ENNReal.ofReal ((c * Real.sqrt ((2 * ξ - 1) ^ 2 / 4) / 8) * min (εg : ℝ) (1 / Real.sqrt n)) ≤
      Definitions.AteMinimaxRisk K n hn PX hU ξ ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩
        (ateUncertaintyClass PX mhat ghat εm εg) := by
  have hbase := nuisance_pair_of_margin mhat ghat hm hg c hb
  apply parametric_lower_bound_of_class K n hn PX hU mhat ghat hbase c ξ hb.1 hb.2.1
    (fun x => (hb.2.2.1 x).1) (fun x => hb.2.2.2 true x) hξ εg hε
    (ateUncertaintyClass PX mhat ghat εm εg)
  · constructor
    · intro d
      simp [l2Error]
    · simp [l2Error]
  · intro a ha0 hac haε
    exact ⟨shift_valid mhat ghat hbase c a ha0 hac (fun x => (hb.2.2.2 true x).1),
      shift_accuracy PX mhat ghat εm εg a ha0 haε⟩

/-- With [the parameter `R` in `ENNReal`](hyp:R); [nonnegativity of `A`](hyp:hA0); [nonnegativity of `B`](hyp:hB0); [nonnegativity of `κ`](hyp:hκ0); [the bound `κ ≤ 1`](hyp:hκ1); [the bound `ENNReal.ofReal A ≤ R`](hyp:hA); [the bound `ENNReal.ofReal (κ / 2 * B) ≤ R`](hyp:hB), [Product and truncated parametric contributions combine with one shared coefficient](goal). -/
lemma combine_rate_components (R : ℝ≥0∞) (A B κ : ℝ)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hA : ENNReal.ofReal A ≤ R) (hB : ENNReal.ofReal (κ / 2 * B) ≤ R) :
    ENNReal.ofReal (κ / 4 * (A + B)) ≤ R := by
  by_cases htop : R = ∞
  · rw [htop]
    exact le_top
  · apply (ENNReal.ofReal_le_iff_le_toReal htop).mpr
    have ha := ENNReal.toReal_mono htop hA
    have hb := ENNReal.toReal_mono htop hB
    rw [ENNReal.toReal_ofReal hA0] at ha
    rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) hB0)] at hb
    have hκA := mul_le_mul_of_nonneg_right hκ1 hA0
    nlinarith


end Papers.GeneralFunctional.AteLowerComponents
