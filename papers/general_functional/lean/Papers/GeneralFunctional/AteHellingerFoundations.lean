module
public import Papers.GeneralFunctional.Helpers.ATEAlgebra
public import Papers.GeneralFunctional.Helpers.ATEReadings
public import Papers.GeneralFunctional.HypercubeHellingerComponents
public import Papers.GeneralFunctional.DensityTransportComponents
public import Papers.GeneralFunctional.DensityPresentationComponents
public import Papers.GeneralFunctional.SimultaneousBalanceComponents
public import Mathlib.MeasureTheory.Measure.Dirac
public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace Papers.GeneralFunctional.AteHellingerFoundations

/-- Assume [positivity of `a`](hyp:ha); [nonnegativity of `b`](hyp:hb). Then [A positive baseline density converts the likelihood square-root difference to the reference-density form](goal).

In notation: `a * (1 - √(b / a)) ^ 2 = (√a - √b) ^ 2`. -/
lemma positive_density_sqrt_identity (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    a * (1 - Real.sqrt (b / a)) ^ 2 = (Real.sqrt a - Real.sqrt b) ^ 2 := by
  rw [Real.sqrt_div hb]
  calc
    _ = (Real.sqrt a * (1 - Real.sqrt b / Real.sqrt a)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ha.le]
    _ = _ := by
      congr 1
      field_simp [ne_of_gt (Real.sqrt_pos.mpr ha)]

/-- Assume [`p` is a density representative of `P` relative to `μ`](hyp:hp); [`q` is a density representative of `Q` relative to `μ`](hyp:hq); [for every `x`, `p x` is positive](hyp:hpos). Then [Canonical measure Hellinger equals the density integral for a strictly positive baseline representative](goal). -/
lemma hellinger_eq_positive_reference_density {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (P Q : ProbabilityMeasure E) (p q : E → ℝ)
    (hp : DensityRepresentative μ P p) (hq : DensityRepresentative μ Q q)
    (hpos : ∀ x, 0 < p x) :
    Causalean.Stat.Minimax.hellingerSqMeasure (P : Measure E) (Q : Measure E) =
      Causalean.Stat.hellingerSqDensity μ p q := by
  have hrep := DensityLikelihoodComponents.density_ratio_represents_law μ P Q p q hp hq
    (Filter.Eventually.of_forall fun x hx => False.elim ((ne_of_gt (hpos x)) hx))
  rw [HellingerDensityBridge.hellinger_measure_eq_likelihood_density P Q
    (fun x => q x / p x) (hq.1.div hp.1)
    (fun x => div_nonneg (hq.2.1 x) (hp.2.1 x)) hrep]
  unfold Causalean.Stat.hellingerSqDensity
  simp only [Real.sqrt_one]
  rw [← hp.2.2, integral_withDensity_eq_integral_toReal_smul hp.1.ennreal_ofReal
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simpa only [smul_eq_mul, ENNReal.toReal_ofReal (hp.2.1 x)] using
      positive_density_sqrt_identity (p x) (q x) (hpos x) (hq.2.1 x)

/-- [Independent uniform Boolean coordinates give the same law as the uniform sign vector](goal). -/
lemma uniform_bool_product (m : ℕ) :
    Measure.pi (fun _ : Fin m => (PMF.uniformOfFintype Bool).toMeasure) =
      (PMF.uniformOfFintype (Fin m → Bool)).toMeasure := by
  classical
  apply Measure.ext_of_singleton
  intro signs
  simp [Measure.pi_singleton, ENNReal.inv_pow]

/-- Assume [the quantified bounds `∀ (x : X), 0 ≤ m x ∧ m x ≤ 1`](hyp:hm); [the quantified bounds `∀ (d : Bool) (x : X), 0 ≤ g d x ∧ g d x ≤ 1`](hyp:hg). Then [Every valid pair of Bernoulli probabilities gives a density between zero and one](goal).

In notation: `0 ≤ ateBinaryDensity m g o ∧ ateBinaryDensity m g o ≤ 1`. -/
lemma binary_density_range {X : Type*} (m : X → ℝ) (g : Bool → X → ℝ)
    (hm : ∀ x, 0 ≤ m x ∧ m x ≤ 1) (hg : ∀ d x, 0 ≤ g d x ∧ g d x ≤ 1)
    (o : (X × Bool) × Bool) : 0 ≤ ateBinaryDensity m g o ∧ ateBinaryDensity m g o ≤ 1 := by
  have ha : 0 ≤ (if o.1.2 then m o.1.1 else 1 - m o.1.1) ∧
      (if o.1.2 then m o.1.1 else 1 - m o.1.1) ≤ 1 := by
    cases h : o.1.2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      constructor <;> linarith [(hm o.1.1).1, (hm o.1.1).2]
  have hb : 0 ≤ (if o.2 then g o.1.2 o.1.1 else 1 - g o.1.2 o.1.1) ∧
      (if o.2 then g o.1.2 o.1.1 else 1 - g o.1.2 o.1.1) ≤ 1 := by
    cases h : o.2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      constructor <;> linarith [(hg o.1.2 o.1.1).1, (hg o.1.2 o.1.1).2]
  exact ⟨mul_nonneg ha.1 hb.1, by
    simpa only [ateBinaryDensity, one_mul] using
      mul_le_mul ha.2 hb.2 hb.1 (by norm_num : (0 : ℝ) ≤ 1)⟩

/-- Assume [the margin lies strictly between zero and one half and bounds the fitted propensity and every fitted arm mean away from zero and one pointwise (`Assumptions.EstimatorMargin m g c`)](hyp:hc). Then [The fitted common margin gives a positive squared-margin lower bound on each binary density value](goal). -/
lemma binary_density_positive {X : Type*} (m : X → ℝ) (g : Bool → X → ℝ)
    (c : ℝ) (hc : Assumptions.EstimatorMargin m g c) (o : (X × Bool) × Bool) :
    c ^ 2 ≤ ateBinaryDensity m g o ∧ 0 < ateBinaryDensity m g o := by
  have ha : c ≤ (if o.1.2 then m o.1.1 else 1 - m o.1.1) := by
    cases h : o.1.2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      linarith [(hc.2.2.1 o.1.1).1, (hc.2.2.1 o.1.1).2]
  have hb : c ≤ (if o.2 then g o.1.2 o.1.1 else 1 - g o.1.2 o.1.1) := by
    cases h : o.2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      linarith [(hc.2.2.2 o.1.2 o.1.1).1, (hc.2.2.2 o.1.2 o.1.1).2]
  have hh : c ^ 2 ≤ ateBinaryDensity m g o := by
    simpa only [pow_two, ateBinaryDensity] using
      mul_le_mul ha hb hc.1.le (hc.1.le.trans ha)
  exact ⟨hh, (sq_pos_of_pos hc.1).trans_le hh⟩

/-- With [measurability of `m`](hyp:hm); [for every `(d : Bool)`, measurability of `(g d)`](hyp:hg), [Measurable propensity and arm regressions give a measurable binary observation density](goal). -/
lemma binary_density_measurable {X : Type*} [MeasurableSpace X]
    (m : X → ℝ) (g : Bool → X → ℝ) (hm : Measurable m) (hg : ∀ d, Measurable (g d)) :
    Measurable (ateBinaryDensity m g) := by
  apply measurable_from_prod_countable_left
  intro y
  apply measurable_from_prod_countable_left
  intro d
  cases d <;> cases y <;> simp only [ateBinaryDensity, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

/-- [The bounded binary density is integrable under the finite observation reference](goal). -/
lemma binary_density_integrable {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (m : X → ℝ) (g : Bool → X → ℝ)
    (h : IsAteNuisancePair m g) :
    Integrable (ateBinaryDensity m g) (((PX : Measure X).prod (Measure.count : Measure Bool)).prod
      (Measure.count : Measure Bool)) := by
  apply (integrable_const (1 : ℝ)).mono'
    (binary_density_measurable m g h.1 h.2.1).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun o => by
    rw [Real.norm_eq_abs, abs_of_nonneg (binary_density_range m g h.2.2.1 h.2.2.2 o).1]
    exact (binary_density_range m g h.2.2.1 h.2.2.2 o).2

/-- [Summing over both binary observation coordinates gives unit mass at each covariate](goal). -/
lemma binary_density_sum {X : Type*} (m : X → ℝ) (g : Bool → X → ℝ) (x : X) :
    (∫ d : Bool, ∫ y : Bool, ateBinaryDensity m g ((x, d), y)
      ∂(Measure.count : Measure Bool) ∂(Measure.count : Measure Bool)) = 1 := by
  simp [integral_fintype .of_finite, ateBinaryDensity]
  ring


/-- [The density integral over a covariate cylinder equals its covariate probability](goal). -/
lemma binary_density_cell_integral {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (m : X → ℝ) (g : Bool → X → ℝ)
    (h : IsAteNuisancePair m g) (B : Set X) :
    (∫ o in {o : (X × Bool) × Bool | o.1.1 ∈ B}, ateBinaryDensity m g o
      ∂((PX : Measure X).prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) =
      (PX : Measure X).real B := by
  rw [SimultaneousBalanceComponents.double_cylinder_integral (PX : Measure X)
    (Measure.count : Measure Bool) (Measure.count : Measure Bool) _
      (binary_density_integrable PX m g h) B]
  simp only [binary_density_sum, integral_const, smul_eq_mul, mul_one,
    Measure.restrict_apply_univ, measureReal_def]


/-- Assume [measurability of `m`](hyp:hm), and [the measurability requirements `∀ d, Measurable (g d)`](hyp:hg), and [one margin strictly between zero and one half bounding both fitted probabilities and both arm means away from zero and one (`Assumptions.EstimatorMargin m g c`)](hyp:hc). Then [The fitted common margin implies valid Bernoulli probability ranges without changing either fit](goal).

The conclusion in notation is `IsAteNuisancePair m g`. -/
lemma nuisance_pair_of_margin {X : Type*} [MeasurableSpace X]
    (m : X → ℝ) (g : Bool → X → ℝ) (hm : Measurable m) (hg : ∀ d, Measurable (g d))
    (c : ℝ) (hc : Assumptions.EstimatorMargin m g c) : IsAteNuisancePair m g := by
  refine ⟨hm, hg, ?_, ?_⟩
  · intro x
    constructor <;> linarith [(hc.2.2.1 x).1, (hc.2.2.1 x).2, hc.1]
  · intro d x
    constructor <;> linarith [(hc.2.2.2 d x).1, (hc.2.2.2 d x).2, hc.1]

/-- [The constructed binary probability law has its literal observation-density representative](goal). -/
lemma binary_law_density {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (m : X → ℝ) (g : Bool → X → ℝ)
    (h : IsAteNuisancePair m g) :
    DensityRepresentative (((PX : Measure X).prod (Measure.count : Measure Bool)).prod
      (Measure.count : Measure Bool)) (ateBinaryLaw PX m g h) (ateBinaryDensity m g) := by
  exact ⟨binary_density_measurable m g h.1 h.2.1,
    fun o => (binary_density_range m g h.2.2.1 h.2.2.2 o).1, rfl⟩

/-- Assume [measurability of the set `B`](hyp:hB). Then [The actual binary law has the supplied covariate marginal on every measurable cylinder](goal).

The conclusion in notation is `↑(ateBinaryLaw PX m g h) {o | o.1.1 ∈ B} = ↑PX B`. -/
lemma binary_law_cell_measure {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (m : X → ℝ) (g : Bool → X → ℝ)
    (h : IsAteNuisancePair m g) (B : Set X) (hB : MeasurableSet B) :
    (ateBinaryLaw PX m g h : Measure ((X × Bool) × Bool)) {o | o.1.1 ∈ B} =
      (PX : Measure X) B := by
  have hmB : MeasurableSet {o : (X × Bool) × Bool | o.1.1 ∈ B} :=
    hB.preimage (measurable_fst.comp measurable_fst)
  change ((((PX : Measure X).prod (Measure.count : Measure Bool)).prod
    (Measure.count : Measure Bool)).withDensity (fun o => ENNReal.ofReal (ateBinaryDensity m g o))) _ = _
  rw [withDensity_apply _ hmB,
    ← ofReal_integral_eq_lintegral_ofReal (binary_density_integrable PX m g h).restrict
      (Filter.Eventually.of_forall fun o => (binary_density_range m g h.2.2.1 h.2.2.2 o).1),
    binary_density_cell_integral PX m g h B]
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

/-- Assume [the nonnegative radiuss `εm εg`](hyp:εm,εg); [`r` is positive](hyp:hr); [the cells form the specified complete disjoint measurable paired partition (`Definitions.IsPairedPartition B`)](hyp:hB). Then [The actual alternative densities average to the anchor under the product Boolean prior](goal). -/
lemma alternatives_centered {X : Type*} [MeasurableSpace X]
    (m : X → ℝ) (g : Bool → X → ℝ) (εm εg : ℝ≥0) (r : ℕ) (hr : 0 < r)
    (B : Fin (2 ^ (r - 1)) × Bool → Set X) (hB : Definitions.IsPairedPartition B)
    (o : (X × Bool) × Bool) :
    ateBinaryDensity m g o =
      ∫ signs, ateBinaryDensity
        (Definitions.AteAlternatives m g εm εg (Definitions.AtePairedBump r hr B hB signs)).1
        (Definitions.AteAlternatives m g εm εg (Definitions.AtePairedBump r hr B hB signs)).2 o
        ∂Measure.pi (fun _ : Fin (2 ^ (r - 1)) => (PMF.uniformOfFintype Bool).toMeasure) := by
  rw [uniform_bool_product]
  exact AteMixtureComponents.ate_mixture_density_equal m g εm εg r hr B hB o

/-- Assume [the nonnegative error-radius parameters `εm, εg`](hyp:εm,εg); [positivity of `r`](hyp:hr); [measurable, pairwise disjoint paired cells covering the covariate space (`Definitions.IsPairedPartition B`)](hyp:hB); [measurability and unit-interval probability ranges of every sign-indexed alternative nuisance pair (`∀ (signs : Fin (2 ^ (r - 1)) → Bool), IsAteNuisancePair (Definitions.AteAlternatives m g εm εg (Definitions.AtePairedBump r hr B hB signs)).1 (Definitions.AteAlternatives m g εm εg (Definitions.AtePairedBump r hr B hB signs)).2`)](hyp:hvalid). Then [Finite sign indexing and measurable valid nuisance pairs give joint measurability of the alternative density](goal).

In notation: `Measurable fun ax => ateBinaryDensity (Definitions.AteAlternatives m g εm εg (Definitions.AtePairedBump r hr B hB ax.1)).1 (Definitions.AteAlternatives m g εm εg (Definitions.AtePairedBump r hr B hB ax.1)).2 ax.2`. -/
lemma alternatives_joint_measurable {X : Type*} [MeasurableSpace X]
    (m : X → ℝ) (g : Bool → X → ℝ) (εm εg : ℝ≥0) (r : ℕ) (hr : 0 < r)
    (B : Fin (2 ^ (r - 1)) × Bool → Set X) (hB : Definitions.IsPairedPartition B)
    (hvalid : ∀ signs, IsAteNuisancePair
      (Definitions.AteAlternatives m g εm εg (Definitions.AtePairedBump r hr B hB signs)).1
      (Definitions.AteAlternatives m g εm εg (Definitions.AtePairedBump r hr B hB signs)).2) :
    Measurable (fun ax : (Fin (2 ^ (r - 1)) → Bool) × ((X × Bool) × Bool) =>
      ateBinaryDensity
        (Definitions.AteAlternatives m g εm εg (Definitions.AtePairedBump r hr B hB ax.1)).1
        (Definitions.AteAlternatives m g εm εg (Definitions.AtePairedBump r hr B hB ax.1)).2 ax.2) := by
  apply measurable_from_prod_countable_right
  intro signs
  exact binary_density_measurable _ _ (hvalid signs).1 (hvalid signs).2.1

/-- With [strict positivity of `r`](hyp:hr); [measurability, pairwise disjointness and full coverage of the paired cells for `B`](hyp:hB); [the equality `a j = b j`](hyp:hab); [membership of `x` in `B (j, false) ∪ B (j, true)`](hyp:hx), [Within a paired cell, the bump depends only on that pair’s sign](goal). -/
lemma bump_local_on_pair {X : Type*} [MeasurableSpace X]
    (r : ℕ) (hr : 0 < r) (B : Fin (2 ^ (r - 1)) × Bool → Set X)
    (hB : Definitions.IsPairedPartition B)
    (a b : Fin (2 ^ (r - 1)) → Bool) (j : Fin (2 ^ (r - 1))) (hab : a j = b j)
    (x : X) (hx : x ∈ B (j, false) ∪ B (j, true)) :
    Definitions.AtePairedBump r hr B hB a x = Definitions.AtePairedBump r hr B hB b x := by
  have hcount : 0 < 2 ^ (r - 1) := by positivity
  change Definitions.GeneralPairedBump _ hcount B hB a x =
    Definitions.GeneralPairedBump _ hcount B hB b x
  rcases hx with hx | hx
  · rw [PairedBumpComponents.bump_at_cell hcount B hB a j false x hx,
      PairedBumpComponents.bump_at_cell hcount B hB b j false x hx, hab]
  · rw [PairedBumpComponents.bump_at_cell hcount B hB a j true x hx,
      PairedBumpComponents.bump_at_cell hcount B hB b j true x hx, hab]

/-- Assume [the scalar inputs `εm, εg`](hyp:εm,εg), and [positivity `0 < r`](hyp:hr), and [the measurable paired-cell partition with its prescribed disjointness and coverage (`Definitions.IsPairedPartition B`)](hyp:hB), and [the identity `a j = b j`](hyp:hab), and [membership or inclusion `o.1.1 ∈ B (j, false) ∪ B (j, true)`](hyp:ho). Then [Within a paired cell, the actual alternative density depends only on that pair’s sign](goal).

The conclusion in notation is `ateBinaryDensity (Definitions.AteAlternatives m g εm εg (Definitions.AtePairedBump r hr B hB a)).1 (Definitions.AteAlternatives m g εm εg (Definitions.AtePairedBump r hr B hB a)).2 o = ateBinaryDensity (Definitions.AteAlternatives m g εm εg (Definitions.AtePairedBump r hr B hB b)).1 (Definitions.AteAlternatives m g εm εg (Definitions.AtePairedBump r hr B hB b)).2 o`. -/
lemma alternatives_local_on_pair {X : Type*} [MeasurableSpace X]
    (m : X → ℝ) (g : Bool → X → ℝ) (εm εg : ℝ≥0) (r : ℕ) (hr : 0 < r)
    (B : Fin (2 ^ (r - 1)) × Bool → Set X) (hB : Definitions.IsPairedPartition B)
    (a b : Fin (2 ^ (r - 1)) → Bool) (j : Fin (2 ^ (r - 1))) (hab : a j = b j)
    (o : (X × Bool) × Bool) (ho : o.1.1 ∈ B (j, false) ∪ B (j, true)) :
    ateBinaryDensity
      (Definitions.AteAlternatives m g εm εg (Definitions.AtePairedBump r hr B hB a)).1
      (Definitions.AteAlternatives m g εm εg (Definitions.AtePairedBump r hr B hB a)).2 o =
    ateBinaryDensity
      (Definitions.AteAlternatives m g εm εg (Definitions.AtePairedBump r hr B hB b)).1
      (Definitions.AteAlternatives m g εm εg (Definitions.AtePairedBump r hr B hB b)).2 o := by
  have hΔ := bump_local_on_pair r hr B hB a b j hab o.1.1 ho
  simp only [ateBinaryDensity, Definitions.AteAlternatives, hΔ]

/-- With [measurability, pairwise disjointness and full coverage of the paired cells for `B`](hyp:hB), [Grouping the two cells of each pair gives a complete disjoint measurable partition of observations](goal). -/
lemma grouped_partition {X : Type*} [MeasurableSpace X] {k : ℕ}
    (B : Fin k × Bool → Set X) (hB : Definitions.IsPairedPartition B) :
    (∀ j, MeasurableSet {o : (X × Bool) × Bool | o.1.1 ∈ B (j, false) ∪ B (j, true)}) ∧
    (∀ i j, i ≠ j → Disjoint {o : (X × Bool) × Bool | o.1.1 ∈ B (i, false) ∪ B (i, true)}
      {o : (X × Bool) × Bool | o.1.1 ∈ B (j, false) ∪ B (j, true)}) ∧
    (⋃ j, {o : (X × Bool) × Bool | o.1.1 ∈ B (j, false) ∪ B (j, true)}) = Set.univ := by
  refine ⟨fun j => ((hB.1 (j, false)).union (hB.1 (j, true))).preimage
    (measurable_fst.comp measurable_fst), ?_, ?_⟩
  · intro i j hij
    have hd (a b : Bool) : Disjoint (B (i, a)) (B (j, b)) :=
      hB.2.1 _ _ (fun h => hij (congrArg Prod.fst h))
    apply Set.disjoint_left.mpr
    intro o hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact Set.disjoint_left.mp (hd false false) hi hj
    · exact Set.disjoint_left.mp (hd false true) hi hj
    · exact Set.disjoint_left.mp (hd true false) hi hj
    · exact Set.disjoint_left.mp (hd true true) hi hj
  · apply Set.eq_univ_of_forall
    intro o
    have hx : o.1.1 ∈ ⋃ j, B j := by rw [hB.2.2]; trivial
    obtain ⟨⟨j, d⟩, hx⟩ := Set.mem_iUnion.mp hx
    apply Set.mem_iUnion.mpr
    refine ⟨j, ?_⟩
    cases d
    · exact Or.inl hx
    · exact Or.inr hx

/-- With [strict positivity of `k`](hyp:hk); [measurability, pairwise disjointness and full coverage of the paired cells for `B`](hyp:hB); [for every `(u : Fin k × Bool)`, the equality `(↑PX).real (B u) = (↑(2 * k))⁻¹`](hyp:hbal), [Two equally weighted paired cells have the reciprocal pair-count probability](goal). -/
lemma paired_cell_real_mass {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (k : ℕ) (hk : 0 < k)
    (B : Fin k × Bool → Set X) (hB : Definitions.IsPairedPartition B)
    (hbal : ∀ u, (PX : Measure X).real (B u) = ((2 * k : ℕ) : ℝ)⁻¹) (j : Fin k) :
    (PX : Measure X).real (B (j, false) ∪ B (j, true)) = (k : ℝ)⁻¹ := by
  rw [measureReal_union (hB.2.1 (j, false) (j, true) (by simp)) (hB.1 (j, true)),
    hbal, hbal]
  push_cast
  field_simp
  ring

/-- [The selected constant balancing weight fixes the probability of every individual cell](goal). -/
lemma selected_partition_cell_mass {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (m : X → ℝ) (r : ℕ)
    (B : Fin (2 ^ (r - 1)) × Bool → Set X)
    (h : Assumptions.AteSelectedPartition (PX : Measure X) m r B)
    (u : Fin (2 ^ (r - 1)) × Bool) :
    (PX : Measure X).real (B u) = ((2 * 2 ^ (r - 1) : ℕ) : ℝ)⁻¹ := by
  have hbal := h.2.2.2 (fun _ => (1 : ℝ)) (by simp)
  simpa [measureReal_def] using hbal.2 u

/-- Assume [`c` is strictly less than `1 / 2`](hyp:hc); [`δ` is strictly less than `2`](hyp:hδ); [the tolerance, overlap margin, and sample count are positive and the partition size is at least both the sample count and its specified exponential Hellinger budget (`Assumptions.AteHellingerPartitionSize M n c δ`)](hyp:hsize). Then [The partition size `M` is strictly larger than two](goal).

The original size condition forces more than two cells when the tolerance is below two. -/
lemma small_tolerance_partition_gt_two (M n : ℕ) (c δ : ℝ)
    (hc : c < 1 / 2) (hδ : δ < 2) (hsize : Assumptions.AteHellingerPartitionSize M n c δ) :
    2 < (M : ℝ) := by
  have hc0 : 0 < c := hsize.2.1
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast hsize.2.2.1
  have hc2 : c ^ 2 < 1 / 4 := by
    nlinarith [mul_pos (sub_pos.mpr hc) (show 0 < (1 / 2 : ℝ) + c by positivity)]
  have hc4 : c ^ 4 < 1 / 16 := by
    nlinarith [mul_pos (sub_pos.mpr hc2) (show 0 < (1 / 4 : ℝ) + c ^ 2 by positivity)]
  have hD0 : 0 < c ^ 4 * δ := mul_pos (pow_pos hc0 4) hsize.1
  have hD : c ^ 4 * δ < 1 / 8 := by
    nlinarith [mul_lt_mul_of_pos_right hc4 hsize.1,
      mul_lt_mul_of_pos_left hδ (show (0 : ℝ) < 1 / 16 by norm_num)]
  have hE : 1 ≤ Real.exp (2 * c⁻¹ ^ 2) := Real.one_le_exp_iff.mpr (by positivity)
  have hN : 1 ≤ (n : ℝ) ^ 2 := by nlinarith
  have hR := (div_le_iff₀ hD0).mp ((le_max_right _ _).trans hsize.2.2.2)
  have hEN : 1 ≤ Real.exp (2 * c⁻¹ ^ 2) * (n : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hE (sq_nonneg (n : ℝ))]
  by_contra hM
  have hM' : (M : ℝ) ≤ 2 := le_of_not_gt hM
  have hMD := mul_le_mul_of_nonneg_right hM' hD0.le
  nlinarith

/-- Assume [the function `Q` with type `(∀ j, Λ j) → ProbabilityMeasure X`](hyp:Q), and [the indexed family `π : ∀ j, ProbabilityMeasure (Λ j)`](hyp:π), and [the function `q` with type `(∀ j, Λ j) → X → ℝ`](hyp:q), and [positivity `0 < m`](hyp:hm), and [a nonnegative measurable density representing the probability law (`DensityRepresentative μ P p`)](hyp:hP), and [the family of probability density representations `∀ a, DensityRepresentative μ (Q a) (q a)`](hyp:hQ), and [measurable pairwise disjoint cells covering every sample space (`Assumptions.HypercubePartition (S := 1) (fun _ => B)`)](hyp:hpartition), and [each base cell probability strictly between zero and one, and every alternative having exactly the same cell mass (`Assumptions.HypercubeCellProbabilities (S := 1) (fun _ => P) (fun a _ => Q a) (fun _ => B)`)](hyp:hcell), and [the alternative density on each cell depending only on that cell coordinate of the parameter vector (`Assumptions.HypercubeCoordinateLocality (S := 1) (fun a _ => q a) (fun _ => B)`)](hyp:hlocal), and [the baseline density equaling the product-prior average alternative density almost everywhere under each population reference (`Assumptions.HypercubeCentering (S := 1) (fun _ => μ) (fun _ => p) (fun a _ => q a) π`)](hyp:hcenter), and [joint measurability of the alternative density in the complete parameter vector and observation for each population (`Assumptions.Bk6 (S := 1) (fun a _ => q a)`)](hyp:hjoint), and [nonvanishing or inequality `(Definitions.HypercubeSizeParameters (S := 1) (fun _ => μ) (fun _ => P) (fun a _ => Q a) (fun _ => p) (fun a _ => q a) (fun _ => B) (fun _ => n) (Nat.zero_lt_succ 0) hm).1 ≠ ∞`](hyp:hb). Then [For the ordinary IID experiment, including sample size zero, the squared Hellinger distance between the base sample law and prior-mixture sample law is at most n² times the source cell-mass cap times the squared real source divergence parameter divided by two](goal).

The checked finite-divergence moment bound transports to ordinary IID samples, including an empty sample.

The conclusion in notation is `Causalean.Stat.Minimax.hellingerSqMeasure (Measure.pi fun x => ↑P) ((Measure.pi fun j => ↑(π j)).bind fun a => Measure.pi fun x => ↑(Q a)) ≤ ↑n ^ 2 * (Definitions.HypercubeSizeParameters (fun x => μ) (fun x => P) (fun a x => Q a) (fun x => p) (fun a x => q a) (fun x => B) (fun x => n) ⋯ hm).2.1 * (Definitions.HypercubeSizeParameters (fun x => μ) (fun x => P) (fun a x => Q a) (fun x => p) (fun a x => q a) (fun x => B) (fun x => n) ⋯ hm).1.toReal ^ 2 / 2`. -/
lemma single_sample_finite_bound
    {m : ℕ} {Λ : Fin m → Type*} [∀ j, MeasurableSpace (Λ j)]
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (P : ProbabilityMeasure X) (Q : (∀ j, Λ j) → ProbabilityMeasure X)
    (π : ∀ j, ProbabilityMeasure (Λ j)) (p : X → ℝ) (q : (∀ j, Λ j) → X → ℝ)
    (B : Fin m → Set X) (n : ℕ) (hm : 0 < m)
    (hP : DensityRepresentative μ P p) (hQ : ∀ a, DensityRepresentative μ (Q a) (q a))
    (hpartition : Assumptions.HypercubePartition (S := 1) (fun _ => B))
    (hcell : Assumptions.HypercubeCellProbabilities (S := 1) (fun _ => P) (fun a _ => Q a) (fun _ => B))
    (hlocal : Assumptions.HypercubeCoordinateLocality (S := 1) (fun a _ => q a) (fun _ => B))
    (hcenter : Assumptions.HypercubeCentering (S := 1) (fun _ => μ) (fun _ => p) (fun a _ => q a) π)
    (hjoint : Assumptions.Bk6 (S := 1) (fun a _ => q a))
    (hb : (Definitions.HypercubeSizeParameters (S := 1) (fun _ => μ) (fun _ => P)
      (fun a _ => Q a) (fun _ => p) (fun a _ => q a) (fun _ => B) (fun _ => n)
      (Nat.zero_lt_succ 0) hm).1 ≠ ∞) :
    Causalean.Stat.Minimax.hellingerSqMeasure
      (Measure.pi (fun _ : Fin n => (P : Measure X)))
      ((Measure.pi (fun j => (π j : Measure (Λ j)))).bind
        (fun a => Measure.pi (fun _ : Fin n => (Q a : Measure X)))) ≤
      (n : ℝ) ^ 2 *
      (Definitions.HypercubeSizeParameters (S := 1) (fun _ => μ) (fun _ => P)
        (fun a _ => Q a) (fun _ => p) (fun a _ => q a) (fun _ => B) (fun _ => n)
        (Nat.zero_lt_succ 0) hm).2.1 *
      (Definitions.HypercubeSizeParameters (S := 1) (fun _ => μ) (fun _ => P)
        (fun a _ => Q a) (fun _ => p) (fun a _ => q a) (fun _ => B) (fun _ => n)
        (Nat.zero_lt_succ 0) hm).1.toReal ^ 2 / 2 := by
  let μs : Fin 1 → Measure X := fun _ => μ
  let Ps : Fin 1 → ProbabilityMeasure X := fun _ => P
  let Qs : (∀ j, Λ j) → Fin 1 → ProbabilityMeasure X := fun a _ => Q a
  let ps : Fin 1 → X → ℝ := fun _ => p
  let qs : (∀ j, Λ j) → Fin 1 → X → ℝ := fun a _ => q a
  let Bs : Fin 1 → Fin m → Set X := fun _ => B
  let ns : Fin 1 → ℕ := fun _ => n
  have hdata := HypercubeDivergenceComponents.likelihood_density
    μs Ps Qs ps qs Bs ns (Nat.zero_lt_succ 0) hm
    (fun _ => hP) (fun a _ => hQ a) hpartition hcell hb
  let ρ : ProbabilityMeasure (∀ j, Λ j) :=
    ⟨Measure.pi (fun j => (π j : Measure (Λ j))), by infer_instance⟩
  let Pn : ProbabilityMeasure (Fin n → X) :=
    ⟨Measure.pi (fun _ : Fin n => (P : Measure X)), by infer_instance⟩
  let P₀ : ProbabilityMeasure (Fin 1 → Fin n → X) :=
    ⟨Measure.pi (fun _ : Fin 1 => (Pn : Measure (Fin n → X))), by infer_instance⟩
  let r : (∀ j, Λ j) → (Fin n → X) → ℝ := fun a x => ∏ i, q a (x i) / p (x i)
  let M : (Fin n → X) → ℝ≥0∞ := fun x => ∫⁻ a, ENNReal.ofReal (r a x) ∂(ρ : Measure _)
  have hr : Measurable (Function.uncurry r) := by
    apply Finset.measurable_prod
    intro i _
    exact ((hjoint 0).div (hP.1.comp measurable_snd)).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hr0 (a : ∀ j, Λ j) (x : Fin n → X) : 0 ≤ r a x :=
    Finset.prod_nonneg fun i _ => div_nonneg ((hQ a).2.1 (x i)) (hP.2.1 (x i))
  have hmean (a : ∀ j, Λ j) : (∫ x, r a x ∂(Pn : Measure _)) = 1 := by
    change (∫ x : Fin n → X, ∏ i, q a (x i) / p (x i)
      ∂Measure.pi (fun _ : Fin n => (P : Measure X))) = 1
    rw [integral_fintype_prod_eq_prod (fun _ : Fin n => fun z : X => q a z / p z)]
    have hunit : (∫ z, q a z / p z ∂(P : Measure X)) = 1 := (hdata a 0).2.2.2.1
    simp only [hunit, Finset.prod_const_one]
  have hM : Measurable M := hr.ennreal_ofReal.lintegral_prod_left'
    (μ := (ρ : Measure _))
  have hmass := MixtureLikelihoodMomentComponents.mixture_density_mass_one
    ρ Pn r hr hr0 hmean
  have he : MeasurePreserving (fun x : Fin 1 → Fin n → X => x 0)
      (P₀ : Measure _) (Pn : Measure _) := measurePreserving_eval _ 0
  have hmass₀ : (∫⁻ x : Fin 1 → Fin n → X, M (x 0) ∂(P₀ : Measure _)) = 1 :=
    (he.lintegral_comp hM).trans hmass
  have hrep (a : ∀ j, Λ j) : Measure.pi (fun _ : Fin n => (Q a : Measure X)) =
      (Pn : Measure _).withDensity (fun x => ENNReal.ofReal (r a x)) :=
    ProductLikelihoodComponents.product_likelihood_density
      (fun _ : Fin n => P) (fun _ => Q a) (fun _ => fun z => q a z / p z)
      (fun _ => (hdata a 0).1) (fun _ => (hdata a 0).2.1)
      (fun _ => (hdata a 0).2.2.2.2)
  have hmixture : (ρ : Measure _).bind (fun a => Measure.pi (fun _ : Fin n => (Q a : Measure X))) =
      (Pn : Measure _).withDensity M := by
    have heq : (fun a => Measure.pi (fun _ : Fin n => (Q a : Measure X))) =
        (fun a => (Pn : Measure (Fin n → X)).withDensity
          (fun x => ENNReal.ofReal (r a x))) := funext hrep
    rw [heq]
    exact MixtureDensityComponents.mixture_withDensity_eq
      (ρ : Measure (∀ j, Λ j)) (Pn : Measure (Fin n → X))
      (fun a x => ENNReal.ofReal (r a x)) hr.ennreal_ofReal
  have hrep₀ := HypercubeDivergenceComponents.joint_mixture_density
    μs Ps Qs ps qs Bs ns (Nat.zero_lt_succ 0) hm π
    (fun _ => hP) (fun a _ => hQ a) hpartition hcell hjoint hb
  have hmixture₀ : (Definitions.HypercubeJointLaws Ps Qs π ns).2.2 =
      (P₀ : Measure _).withDensity (fun x => M (x 0)) := by
    simpa only [Definitions.HypercubeJointLaws, independentSamples, Ps, Qs, ns, qs, ps,
      ρ, P₀, Pn, M, r, ProbabilityMeasure.coe_mk, Fin.prod_univ_one] using hrep₀
  have htransport := DensityTransportComponents.hellinger_withDensity_transport
    P₀ Pn (fun x : Fin 1 → Fin n → X => x 0) he M hM hmass₀ hmass
  have hbound := HypercubeHellingerComponents.actual_hypercube_hellinger_finite
    μs Ps Qs π ps qs Bs ns (Nat.zero_lt_succ 0) hm (fun _ => hP) (fun a _ => hQ a)
    hpartition hcell hjoint hlocal hcenter hb
  rw [hmixture₀] at hbound
  change Causalean.Stat.Minimax.hellingerSqMeasure
    (P₀ : Measure _) ((P₀ : Measure (Fin 1 → Fin n → X)).withDensity
      (fun x : Fin 1 → Fin n → X => M (x 0))) ≤ _ at hbound
  rw [htransport, ← hmixture] at hbound
  simpa only [Definitions.HypercubeSizeParameters, Fin.sum_univ_one,
    μs, Ps, Qs, ps, qs, Bs, ns, Pn, ρ, ProbabilityMeasure.coe_mk] using hbound
/-- Assume [positivity of `c`](hyp:hc0); [the numerical bounds `c < 1 / 2`](hyp:hc). Then [The original common-margin range makes the source exponential constant large enough for the coarse budget](goal).

In notation: `16 ≤ Real.exp (2 * c⁻¹ ^ 2)`. -/
lemma source_exponential_ge_sixteen (c : ℝ) (hc0 : 0 < c) (hc : c < 1 / 2) :
    16 ≤ Real.exp (2 * c⁻¹ ^ 2) := by
  have hi : (2 : ℝ) < 1 / c := (lt_div_iff₀ hc0).mpr (by linarith)
  have hi' : (2 : ℝ) < c⁻¹ := by simpa only [one_div] using hi
  have hs : 4 < c⁻¹ ^ 2 := by nlinarith [sq_nonneg (c⁻¹ - 2)]
  have he : 5 < Real.exp (c⁻¹ ^ 2) := by linarith [Real.add_one_le_exp (c⁻¹ ^ 2)]
  calc
    16 ≤ Real.exp (c⁻¹ ^ 2) * Real.exp (c⁻¹ ^ 2) := by nlinarith
    _ = Real.exp (2 * c⁻¹ ^ 2) := by rw [← Real.exp_add]; congr 1; ring

/-- Assume [the quantitative bound `c < 1 / 2`](hyp:hc), and [positive error, overlap and sample-size parameters and the stated sample-size and exponential-quadratic lower bound on partition size (`Assumptions.AteHellingerPartitionSize M n c δ`)](hyp:hsize). Then [The original partition-size condition absorbs the coarse Hellinger coefficient without a stronger premise](goal).

The conclusion in notation is `16 * ↑n ^ 2 / (↑M * c ^ 4) ≤ δ`. -/
lemma source_partition_absorbs_coarse_bound (M n : ℕ) (c δ : ℝ) (hc : c < 1 / 2)
    (hsize : Assumptions.AteHellingerPartitionSize M n c δ) :
    16 * (n : ℝ) ^ 2 / ((M : ℝ) * c ^ 4) ≤ δ := by
  have hcn : 0 < c := hsize.2.1
  have hn : 0 < (n : ℝ) := by exact_mod_cast hsize.2.2.1
  have hMn : (n : ℝ) ≤ (M : ℝ) := (le_max_left _ _).trans hsize.2.2.2
  have hM : 0 < (M : ℝ) := hn.trans_le hMn
  have hD : 0 < c ^ 4 * δ := mul_pos (pow_pos hcn 4) hsize.1
  have hR := (div_le_iff₀ hD).mp ((le_max_right _ _).trans hsize.2.2.2)
  have he := mul_le_mul_of_nonneg_right (source_exponential_ge_sixteen c hcn hc) (sq_nonneg (n : ℝ))
  apply (div_le_iff₀ (mul_pos hM (pow_pos hcn 4))).mpr
  nlinarith

/-- Assume [`k` is positive](hyp:hk); [`c` is strictly less than `1 / 2`](hyp:hc); [the tolerance, overlap margin, and sample count are positive and the partition size is at least both the sample count and its specified exponential Hellinger budget (`Assumptions.AteHellingerPartitionSize (2 * k) n c δ`)](hyp:hsize). Then [The coarse paired-mixture divergence bound is at most the prescribed tolerance `δ`](goal).

The paired-cell coarse moment bound satisfies the original tolerance condition. -/
lemma paired_coarse_bound_le_delta (k n : ℕ) (hk : 0 < k) (c δ : ℝ) (hc : c < 1 / 2)
    (hsize : Assumptions.AteHellingerPartitionSize (2 * k) n c δ) :
    (n : ℝ) ^ 2 * (k : ℝ)⁻¹ * (4 * c⁻¹ ^ 2) ^ 2 / 2 ≤ δ := by
  calc
    _ = 16 * (n : ℝ) ^ 2 / (((2 * k : ℕ) : ℝ) * c ^ 4) := by
      push_cast
      field_simp [ne_of_gt (Nat.cast_pos.mpr hk : 0 < (k : ℝ)), ne_of_gt hsize.2.1]
      ring
    _ ≤ δ := source_partition_absorbs_coarse_bound (2 * k) n c δ hc hsize

/-- Assume [positivity of `c`](hyp:hc); [the numerical bounds `c ^ 2 ≤ p`](hyp:hplo); [the numerical bounds `p ≤ 1`](hyp:hphi); [the numerical bounds `0 ≤ q ∧ q ≤ 1`](hyp:hq). Then [A squared-margin baseline lower bound controls the extended divergence at every observation](goal).

In notation: `extendedChiSquareIntegrand p q ≤ ENNReal.ofReal (c⁻¹ ^ 2)`. -/
lemma extended_divergence_point_bound (p q c : ℝ) (hc : 0 < c)
    (hplo : c ^ 2 ≤ p) (hphi : p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) :
    extendedChiSquareIntegrand p q ≤ ENNReal.ofReal (c⁻¹ ^ 2) := by
  have hp : 0 < p := (sq_pos_of_pos hc).trans_le hplo
  have hdiff : (q - p) ^ 2 ≤ 1 := by
    have hleft : 0 ≤ 1 - (q - p) := by linarith
    have hright : 0 ≤ 1 + (q - p) := by linarith
    nlinarith [mul_nonneg hleft hright]
  have hcancel : c⁻¹ ^ 2 * c ^ 2 = 1 := by field_simp
  have hmul := mul_le_mul_of_nonneg_left hplo (sq_nonneg c⁻¹)
  rw [hcancel] at hmul
  have hdiv : (q - p) ^ 2 / p ≤ c⁻¹ ^ 2 :=
    (div_le_iff₀ hp).mpr (hdiff.trans hmul)
  simpa only [extendedChiSquareIntegrand, if_neg (ne_of_gt hp)] using
    ENNReal.ofReal_le_ofReal hdiv

/-- [The binary observation reference gives four times the covariate probability to each cylinder](goal). -/
lemma binary_reference_cell_measure {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (B : Set X) :
    (((PX : Measure X).prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      {o : (X × Bool) × Bool | o.1.1 ∈ B} = 4 * (PX : Measure X) B := by
  have heq : {o : (X × Bool) × Bool | o.1.1 ∈ B} =
      (B ×ˢ Set.univ) ×ˢ Set.univ := by ext o; simp
  rw [heq, Measure.prod_prod, Measure.prod_prod]
  have hcount : (Measure.count : Measure Bool) Set.univ = 2 := by
    rw [Measure.count_univ]
    norm_num
  simp only [hcount]
  ring

/-- Assume [`m` is measurable](hyp:hm); [for every `d`, `(g d)` is measurable](hyp:hg); [the margin lies strictly between zero and one half and bounds the fitted propensity and every fitted arm mean away from zero and one pointwise (`Assumptions.EstimatorMargin m g c`)](hyp:hc); [for every `o`, `q o` is nonnegative and `q o` is at most `1`](hyp:hq). Then [The actual observation reference and anchor margin give a uniform cell-divergence budget](goal). -/
lemma divergence_cell_budget {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (m : X → ℝ) (g : Bool → X → ℝ)
    (hm : Measurable m) (hg : ∀ d, Measurable (g d))
    (c : ℝ) (hc : Assumptions.EstimatorMargin m g c)
    (q : (X × Bool) × Bool → ℝ) (hq : ∀ o, 0 ≤ q o ∧ q o ≤ 1) (B : Set X) :
    (∫⁻ o in {o : (X × Bool) × Bool | o.1.1 ∈ B},
      extendedChiSquareIntegrand (ateBinaryDensity m g o) (q o)
        ∂((PX : Measure X).prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) ≤
      (PX : Measure X) B * ENNReal.ofReal (4 * c⁻¹ ^ 2) := by
  have hp := nuisance_pair_of_margin m g hm hg c hc
  have hbound (o : (X × Bool) × Bool) :
      extendedChiSquareIntegrand (ateBinaryDensity m g o) (q o) ≤ ENNReal.ofReal (c⁻¹ ^ 2) :=
    extended_divergence_point_bound _ _ c hc.1 (binary_density_positive m g c hc o).1
      (binary_density_range m g hp.2.2.1 hp.2.2.2 o).2 (hq o)
  calc
    _ ≤ ∫⁻ _o in {o : (X × Bool) × Bool | o.1.1 ∈ B}, ENNReal.ofReal (c⁻¹ ^ 2)
        ∂((PX : Measure X).prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool) :=
      lintegral_mono hbound
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, binary_reference_cell_measure,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num only [ENNReal.ofReal_ofNat]
      ring

/-- Assume [the indexed family `μ : ∀ i, Measure (E i)`](hyp:μ), and [the indexed family `P : ∀ i, ProbabilityMeasure (E i)`](hyp:P), and [the indexed family `p : ∀ i, E i → ℝ`](hyp:p), and [the family of probability density representations `∀ i, DensityRepresentative (μ i) (P i) (p i)`](hyp:hp). Then [Finite products of the actual probability laws have the product of their reference densities](goal).

The conclusion in notation is `(Measure.pi fun i => ↑(P i)) = (Measure.pi μ).withDensity fun x => ENNReal.ofReal (∏ i, p i (x i))`. -/
lemma product_density_law {I : Type*} [Fintype I] {E : I → Type*}
    [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i)) [∀ i, SigmaFinite (μ i)]
    (P : ∀ i, ProbabilityMeasure (E i)) (p : ∀ i, E i → ℝ)
    (hp : ∀ i, DensityRepresentative (μ i) (P i) (p i)) :
    Measure.pi (fun i => (P i : Measure (E i))) =
      (Measure.pi μ).withDensity (fun x => ENNReal.ofReal (∏ i, p i (x i))) := by
  classical
  have hi : ∀ i, Integrable (p i) (μ i) := fun i =>
    DensityPresentationComponents.represented_density_integrable (μ i) (P i) (p i)
      ⟨(hp i).1, Filter.Eventually.of_forall (hp i).2.1, (hp i).2.2⟩
  have hip : Integrable (fun x : ∀ i, E i => ∏ i, p i (x i)) (Measure.pi μ) :=
    Integrable.fintype_prod_dep hi
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hip.restrict
      (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => (hp i).2.1 (x i)),
    Measure.restrict_pi_pi, integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hp i).2.1)]
  apply Finset.prod_congr rfl
  intro i _
  rw [← (hp i).2.2, withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal (hi i).restrict
    (Filter.Eventually.of_forall (hp i).2.1)

/-- Assume [measurable nonnegative density representation of the probability law (`DensityRepresentative μ P p`)](hyp:hp). Then [The actual IID law has its ordinary product-density representative](goal). -/
lemma iid_density {E : Type*} [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ]
    (P : ProbabilityMeasure E) (p : E → ℝ) (hp : DensityRepresentative μ P p) (n : ℕ) :
    DensityRepresentative (Measure.pi (fun _ : Fin n => μ))
      (⟨Measure.pi (fun _ : Fin n => (P : Measure E)), by infer_instance⟩ : ProbabilityMeasure (Fin n → E))
      (fun x => ∏ i, p (x i)) := by
  refine ⟨Finset.measurable_prod _ (fun i _ => hp.1.comp (measurable_pi_apply i)),
    fun x => Finset.prod_nonneg (fun i _ => hp.2.1 (x i)), ?_⟩
  exact (product_density_law (fun _ : Fin n => μ) (fun _ => P) (fun _ => p) (fun _ => hp)).symm

/-- Assume [the family of probability density representations `∀ a, DensityRepresentative μ (Q a) (q a)`](hyp:hq), and [measurability of `(Function.uncurry q)`](hyp:hjoint). Then [Mixing after the full IID product gives the prior-averaged sample density on arbitrary measurable spaces](goal).

The conclusion in notation is `(Measurable fun x => ∫ (a : A), ∏ i, q a (x i) ∂↑ρ) ∧ (∀ (x : Fin n → E), 0 ≤ ∫ (a : A), ∏ i, q a (x i) ∂↑ρ) ∧ ((↑ρ).bind fun a => Measure.pi fun x => ↑(Q a)) = (Measure.pi fun x => μ).withDensity fun x => ENNReal.ofReal (∫ (a : A), ∏ i, q a (x i) ∂↑ρ)`. -/
lemma finite_prior_iid_mixture_density {A E : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace E]
    (ρ : ProbabilityMeasure A) (μ : Measure E) [SigmaFinite μ]
    (Q : A → ProbabilityMeasure E) (q : A → E → ℝ)
    (hq : ∀ a, DensityRepresentative μ (Q a) (q a))
    (hjoint : Measurable (Function.uncurry q)) (n : ℕ) :
    Measurable (fun x : Fin n → E => ∫ a, ∏ i, q a (x i) ∂(ρ : Measure A)) ∧
    (∀ x : Fin n → E, 0 ≤ ∫ a, ∏ i, q a (x i) ∂(ρ : Measure A)) ∧
    (ρ : Measure A).bind (fun a => Measure.pi (fun _ : Fin n => (Q a : Measure E))) =
      (Measure.pi (fun _ : Fin n => μ)).withDensity
        (fun x => ENNReal.ofReal (∫ a, ∏ i, q a (x i) ∂(ρ : Measure A))) := by
  classical
  have hprod : Measurable (fun ax : A × (Fin n → E) => ∏ i, q ax.1 (ax.2 i)) := by
    apply Finset.measurable_prod
    intro i _
    exact hjoint.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  refine ⟨(hprod.stronglyMeasurable.integral_prod_left' (μ := (ρ : Measure A))).measurable,
    fun x => integral_nonneg (fun a => Finset.prod_nonneg (fun i _ => (hq a).2.1 (x i))), ?_⟩
  have heq : (fun a => Measure.pi (fun _ : Fin n => (Q a : Measure E))) =
      (fun a => (Measure.pi (fun _ : Fin n => μ)).withDensity
        (fun x => ENNReal.ofReal (∏ i, q a (x i)))) := by
    funext a
    exact product_density_law (fun _ : Fin n => μ) (fun _ => Q a) (fun _ => q a) (fun _ => hq a)
  rw [heq, MixtureDensityComponents.mixture_withDensity_eq (ρ : Measure A) _ _ hprod.ennreal_ofReal]
  apply congrArg (Measure.withDensity (Measure.pi (fun _ : Fin n => μ)))
  funext x
  exact (ofReal_integral_eq_lintegral_ofReal (Integrable.of_finite)
    (Filter.Eventually.of_forall fun a => Finset.prod_nonneg fun i _ => (hq a).2.1 (x i))).symm

end Papers.GeneralFunctional.AteHellingerFoundations
