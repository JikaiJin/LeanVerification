module
public import Papers.GeneralFunctional.AteHellingerFoundations
public import Causalean.Stat.Minimax.HellingerAffinity
public section
open MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace Papers.GeneralFunctional.AteParametricComponents

/-- For [the function `g` with input and output type `Bool → X → ℝ`](hyp:g); [the real parameter `a`](hyp:a), [The treated arm regression is decreased by a and the control arm regression is retained pointwise](goal). -/
def treated_shift {X : Type*} (g : Bool → X → ℝ) (a : ℝ) : Bool → X → ℝ :=
  fun d x => if d then g true x - a else g false x

/-- [The treated-response shift leaves the control response pointwise unchanged](goal). -/
lemma treated_shift_control {X : Type*} (g : Bool → X → ℝ) (a : ℝ) (x : X) :
    treated_shift g a false x = g false x := by
  simp [treated_shift]

/-- Assume [measurability and unit-interval ranges of the Bernoulli propensity and outcome means (`IsAteNuisancePair m g`)](hyp:hbase); [nonnegativity of `a`](hyp:ha); [the numerical bounds `a ≤ c`](hyp:hac); [the quantified bounds `∀ (x : X), c ≤ g true x`](hyp:htrue). Then [A shift no larger than the treated margin preserves the actual Bernoulli probability ranges](goal).

In notation: `IsAteNuisancePair m (AteParametricComponents.treated_shift g a)`. -/
lemma shift_valid {X : Type*} [MeasurableSpace X] (m : X → ℝ) (g : Bool → X → ℝ)
    (hbase : IsAteNuisancePair m g) (c a : ℝ) (ha : 0 ≤ a) (hac : a ≤ c)
    (htrue : ∀ x, c ≤ g true x) : IsAteNuisancePair m (treated_shift g a) := by
  refine ⟨hbase.1, ?_, hbase.2.2.1, ?_⟩
  · intro d
    cases d
    · exact hbase.2.1 false
    · exact (hbase.2.1 true).sub measurable_const
  · intro d x
    cases d
    · exact hbase.2.2.2 false x
    · change 0 ≤ g true x - a ∧ g true x - a ≤ 1
      constructor <;> linarith [(hbase.2.2.2 true x).2, htrue x]

/-- Assume [the nonnegative radiuss `εm εg`](hyp:εm,εg); [`a` is nonnegative](hyp:ha); [`a` is at most `(εg : ℝ)`](hyp:haε). Then [The unchanged propensity and bounded treated shift satisfy the actual nuisance error constraints](goal). -/
lemma shift_accuracy {X : Type*} [MeasurableSpace X] (PX : ProbabilityMeasure X)
    (m : X → ℝ) (g : Bool → X → ℝ) (εm εg : ℝ≥0) (a : ℝ)
    (ha : 0 ≤ a) (haε : a ≤ (εg : ℝ)) :
    Assumptions.AteNuisanceEstimationError PX m m (treated_shift g a) g εm εg := by
  constructor
  · intro d
    apply AteFeasibilityComponents.l2_error_le_of_pointwise_bound
    intro x
    cases d
    · simp [treated_shift]
    · simpa [treated_shift, abs_of_nonneg ha] using haε
  · simp [l2Error]

/-- With [measurability of the propensity and both arm regressions and their pointwise values between zero and one, without a candidate overlap margin](hyp:hbase), [Decreasing only the treated regression by a decreases its actual ATE contrast under PX by exactly a](goal).

The actual ATE contrast decreases by the constant treated-response shift. -/
lemma shift_target {X : Type*} [MeasurableSpace X] (PX : ProbabilityMeasure X)
    (m : X → ℝ) (g : Bool → X → ℝ) (hbase : IsAteNuisancePair m g) (a : ℝ) :
    Definitions.AteAlternativeTarget PX (treated_shift g a) =
      Definitions.AteAlternativeTarget PX g - a := by
  have hi : Integrable (fun x => g true x - g false x) (PX : Measure X) := by
    apply (integrable_const (1 : ℝ)).mono'
      ((hbase.2.1 true).sub (hbase.2.1 false)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      change |g true x - g false x| ≤ 1
      exact abs_le.mpr ⟨by linarith [(hbase.2.2.2 true x).1, (hbase.2.2.2 false x).2],
        by linarith [(hbase.2.2.2 true x).2, (hbase.2.2.2 false x).1]⟩
  unfold Definitions.AteAlternativeTarget
  have heq : (fun x => treated_shift g a true x - treated_shift g a false x) =
      (fun x => (g true x - g false x) - a) := by funext x; simp [treated_shift]; ring
  rw [heq, integral_sub hi (integrable_const a)]
  simp

/-- Assume [`p` is positive](hyp:hp); [`q` is nonnegative](hyp:hq). Then [A positive baseline controls the square-root difference by the corresponding density divergence](goal). -/
lemma density_sqrt_difference_le_divergence (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q) :
    (Real.sqrt p - Real.sqrt q) ^ 2 ≤ (q - p) ^ 2 / p := by
  have hid : (q - p) ^ 2 = (Real.sqrt p - Real.sqrt q) ^ 2 *
      (Real.sqrt p + Real.sqrt q) ^ 2 := by
    calc
      _ = ((Real.sqrt q) ^ 2 - (Real.sqrt p) ^ 2) ^ 2 := by
        rw [Real.sq_sqrt hp.le, Real.sq_sqrt hq]
      _ = _ := by ring
  have hsum : p ≤ (Real.sqrt p + Real.sqrt q) ^ 2 := by
    nlinarith [Real.sq_sqrt hp.le, Real.sq_sqrt hq,
      mul_nonneg (Real.sqrt_nonneg p) (Real.sqrt_nonneg q)]
  apply (le_div_iff₀ hp).mpr
  rw [hid]
  exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)

/-- With [nonnegativity of `p`](hyp:hp); [nonnegativity of `q`](hyp:hq); [whenever the equality `p = 0`, the equality `q = 0`](hyp:hzero), [The reference identity remains valid at baseline zeros when the alternative also vanishes there](goal). -/
lemma reference_density_sqrt_identity (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hzero : p = 0 → q = 0) :
    p * (1 - Real.sqrt (q / p)) ^ 2 = (Real.sqrt p - Real.sqrt q) ^ 2 := by
  by_cases h : p = 0
  · simp [h, hzero h]
  · exact AteHellingerFoundations.positive_density_sqrt_identity p q (lt_of_le_of_ne hp (Ne.symm h)) hq

/-- Assume [measurable nonnegative density representation of the probability law (`DensityRepresentative μ P p`)](hyp:hp); [measurable nonnegative density representation of the probability law (`DensityRepresentative μ Q q`)](hyp:hq); [the almost-everywhere identities `∀ᵐ (x : E) ∂μ, p x = 0 → q x = 0`](hyp:hzero). Then [Supported density representatives give the canonical Hellinger integral without global baseline positivity](goal).

In notation: `Causalean.Stat.Minimax.hellingerSqMeasure ↑P ↑Q = Causalean.Stat.hellingerSqDensity μ p q`. -/
lemma hellinger_eq_reference_density {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (P Q : ProbabilityMeasure E) (p q : E → ℝ)
    (hp : DensityRepresentative μ P p) (hq : DensityRepresentative μ Q q)
    (hzero : ∀ᵐ x ∂μ, p x = 0 → q x = 0) :
    Causalean.Stat.Minimax.hellingerSqMeasure (P : Measure E) (Q : Measure E) =
      Causalean.Stat.hellingerSqDensity μ p q := by
  have hrep := DensityLikelihoodComponents.density_ratio_represents_law μ P Q p q hp hq hzero
  rw [HellingerDensityBridge.hellinger_measure_eq_likelihood_density P Q
    (fun x => q x / p x) (hq.1.div hp.1)
    (fun x => div_nonneg (hq.2.1 x) (hp.2.1 x)) hrep]
  unfold Causalean.Stat.hellingerSqDensity
  simp only [Real.sqrt_one]
  rw [← hp.2.2, integral_withDensity_eq_integral_toReal_smul hp.1.ennreal_ofReal
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hzero] with x hx
  simpa only [smul_eq_mul, ENNReal.toReal_ofReal (hp.2.1 x)] using
    reference_density_sqrt_identity (p x) (q x) (hp.2.1 x) (hq.2.1 x) hx

/-- Assume [`c` is positive](hyp:hc); [for every `x`, `c` is at most `m x`](hyp:hm); [for every `x`, `c` is at most `g true x` and `g true x` is at most `1 - c`](hyp:hg). Then [The treated anchor stratum has the squared-margin lower bound regardless of control-response zeros](goal). -/
lemma true_density_lower {X : Type*} (m : X → ℝ) (g : Bool → X → ℝ) (c : ℝ)
    (hc : 0 < c) (hm : ∀ x, c ≤ m x)
    (hg : ∀ x, c ≤ g true x ∧ g true x ≤ 1 - c) (x : X) (y : Bool) :
    c ^ 2 ≤ ateBinaryDensity m g ((x, true), y) := by
  have hy : c ≤ if y then g true x else 1 - g true x := by
    cases y <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith [(hg x).1, (hg x).2]
  simpa only [pow_two, ateBinaryDensity, ↓reduceIte] using
    mul_le_mul (hm x) hy hc.le (hc.le.trans (hm x))

/-- Assume [positivity `0 < c`](hyp:hc), and [nonnegativity `0 ≤ a`](hyp:ha), and [the quantitative bound `c ^ 2 ≤ p`](hyp:hp), and [nonnegativity `0 ≤ q`](hyp:hq), and [the quantitative bound `|q - p| ≤ a`](hyp:hdiff). Then [A bounded density shift and positive treated margin control the square-root discrepancy](goal).

The conclusion in notation is `(√p - √q) ^ 2 ≤ a ^ 2 * c⁻¹ ^ 2`. -/
lemma sqrt_shift_bound (p q c a : ℝ) (hc : 0 < c) (ha : 0 ≤ a)
    (hp : c ^ 2 ≤ p) (hq : 0 ≤ q) (hdiff : |q - p| ≤ a) :
    (Real.sqrt p - Real.sqrt q) ^ 2 ≤ a ^ 2 * c⁻¹ ^ 2 := by
  have hp0 : 0 < p := (sq_pos_of_pos hc).trans_le hp
  apply (density_sqrt_difference_le_divergence p q hp0 hq).trans
  have hs : (q - p) ^ 2 ≤ a ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (q - p)) ha).mpr hdiff
  have hcan : c⁻¹ ^ 2 * c ^ 2 = 1 := by field_simp
  have hm := mul_le_mul_of_nonneg_left hp (sq_nonneg c⁻¹)
  rw [hcan] at hm
  have hma := mul_le_mul_of_nonneg_left hm (sq_nonneg a)
  apply (div_le_iff₀ hp0).mpr
  nlinarith

/-- Assume [measurability and unit-interval ranges of the Bernoulli propensity and outcome means (`IsAteNuisancePair m g`)](hyp:hbase); [positivity of `c`](hyp:hc); [nonnegativity of `a`](hyp:ha); [the numerical bounds `a ≤ c`](hyp:hac); [the quantified bounds `∀ (x : X), c ≤ m x`](hyp:hm); [the quantified bounds `∀ (x : X), c ≤ g true x ∧ g true x ≤ 1 - c`](hyp:hg). Then [The actual treated shift has a uniform discrepancy bound while the control stratum remains unchanged](goal).

In notation: `(√(ateBinaryDensity m g o) - √(ateBinaryDensity m (AteParametricComponents.treated_shift g a) o)) ^ 2 ≤ a ^ 2 * c⁻¹ ^ 2`. -/
lemma shift_density_sqrt_bound {X : Type*} [MeasurableSpace X]
    (m : X → ℝ) (g : Bool → X → ℝ) (hbase : IsAteNuisancePair m g)
    (c a : ℝ) (hc : 0 < c) (ha : 0 ≤ a) (hac : a ≤ c)
    (hm : ∀ x, c ≤ m x) (hg : ∀ x, c ≤ g true x ∧ g true x ≤ 1 - c)
    (o : (X × Bool) × Bool) :
    (Real.sqrt (ateBinaryDensity m g o) - Real.sqrt (ateBinaryDensity m (treated_shift g a) o)) ^ 2 ≤
      a ^ 2 * c⁻¹ ^ 2 := by
  rcases o with ⟨⟨x, d⟩, y⟩
  cases d
  · simpa [ateBinaryDensity, treated_shift] using mul_nonneg (sq_nonneg a) (sq_nonneg c⁻¹)
  · have hvalid := shift_valid m g hbase c a ha hac (fun x => (hg x).1)
    apply sqrt_shift_bound _ _ c a hc ha (true_density_lower m g c hc hm hg x y)
      (AteHellingerFoundations.binary_density_range m (treated_shift g a) hvalid.2.2.1 hvalid.2.2.2 _).1
    have hma0 : 0 ≤ m x * a := mul_nonneg (hbase.2.2.1 x).1 ha
    have hma : m x * a ≤ a := by nlinarith [(hbase.2.2.1 x).2]
    cases y <;> simp only [ateBinaryDensity, treated_shift, Bool.false_eq_true, ↓reduceIte]
    · have heq : m x * (1 - (g true x - a)) - m x * (1 - g true x) = m x * a := by ring
      rw [heq, abs_of_nonneg hma0]
      exact hma
    · have heq : m x * (g true x - a) - m x * g true x = -(m x * a) := by ring
      rw [heq, abs_neg, abs_of_nonneg hma0]
      exact hma

/-- Assume [positivity `0 < c`](hyp:hc), and [the quantified bounds and implications `∀ x, c ≤ m x`](hyp:hm), and [the quantified bounds and implications `∀ x, c ≤ g true x ∧ g true x ≤ 1 - c`](hyp:hg). Then [The treated shift creates no mass on an anchor-null observation stratum](goal).

The conclusion in notation is `ateBinaryDensity m (AteParametricComponents.treated_shift g a) o = 0`. -/
lemma shift_density_zero_support {X : Type*} (m : X → ℝ) (g : Bool → X → ℝ)
    (c a : ℝ) (hc : 0 < c) (hm : ∀ x, c ≤ m x)
    (hg : ∀ x, c ≤ g true x ∧ g true x ≤ 1 - c) (o : (X × Bool) × Bool) :
    ateBinaryDensity m g o = 0 → ateBinaryDensity m (treated_shift g a) o = 0 := by
  rcases o with ⟨⟨x, d⟩, y⟩
  cases d
  · simp [ateBinaryDensity, treated_shift]
  · intro hzero
    exact False.elim ((ne_of_gt ((sq_pos_of_pos hc).trans_le (true_density_lower m g c hc hm hg x y))) hzero)

/-- Assume [the quantified identities and implications `∀ x, p x = 0 → q x = 0`](hyp:h). Then [Pointwise zero-support preservation passes to the actual finite IID product, including an empty product](goal).

The conclusion in notation is `∏ i, q (x i) = 0`. -/
lemma iid_zero_support {E : Type*} (p q : E → ℝ) (h : ∀ x, p x = 0 → q x = 0)
    (n : ℕ) (x : Fin n → E) : (∏ i, p (x i)) = 0 → (∏ i, q (x i)) = 0 := by
  classical
  intro hp
  obtain ⟨i, hi, hz⟩ := Finset.prod_eq_zero_iff.mp hp
  exact Finset.prod_eq_zero hi (h (x i) hz)

/-- [The literal binary probability density integrates to one under its observation reference](goal). -/
lemma binary_density_integral_one {X : Type*} [MeasurableSpace X] (PX : ProbabilityMeasure X)
    (m : X → ℝ) (g : Bool → X → ℝ) (h : IsAteNuisancePair m g) :
    (∫ o, ateBinaryDensity m g o ∂((PX : Measure X).prod (Measure.count : Measure Bool)).prod
      (Measure.count : Measure Bool)) = 1 := by
  simpa using AteHellingerFoundations.binary_density_cell_integral PX m g h Set.univ

/-- With [measurable propensity and arm regressions taking values between zero and one, without an added overlap margin for `m g`](hyp:hbase); [strict positivity of `c`](hyp:hc); [nonnegativity of `a`](hyp:ha); [the bound `a ≤ c`](hyp:hac); [for every `(x : X)`, the bound `c ≤ m x`](hyp:hm); [for every `(x : X)`, the bound `c ≤ g true x` and the bound `g true x ≤ 1 - c`](hyp:hg), [The actual full IID laws obey the shift Hellinger bound, allowing zero-density control strata](goal). -/
lemma shift_iid_hellinger_bound {X : Type*} [MeasurableSpace X] (PX : ProbabilityMeasure X)
    (m : X → ℝ) (g : Bool → X → ℝ) (hbase : IsAteNuisancePair m g)
    (c a : ℝ) (hc : 0 < c) (ha : 0 ≤ a) (hac : a ≤ c)
    (hm : ∀ x, c ≤ m x) (hg : ∀ x, c ≤ g true x ∧ g true x ≤ 1 - c) (n : ℕ) :
    Causalean.Stat.Minimax.hellingerSqMeasure
      (Measure.pi (fun _ : Fin n => (ateBinaryLaw PX m g hbase : Measure ((X × Bool) × Bool))))
      (Measure.pi (fun _ : Fin n => (ateBinaryLaw PX m (treated_shift g a)
        (shift_valid m g hbase c a ha hac (fun x => (hg x).1)) : Measure ((X × Bool) × Bool)))) ≤
      (n : ℝ) * (4 * a ^ 2 * c⁻¹ ^ 2) := by
  let μ : Measure ((X × Bool) × Bool) := ((PX : Measure X).prod (Measure.count : Measure Bool)).prod
    (Measure.count : Measure Bool)
  let p := ateBinaryDensity m g
  let q := ateBinaryDensity m (treated_shift g a)
  have hv := shift_valid m g hbase c a ha hac (fun x => (hg x).1)
  have hpI := AteHellingerFoundations.binary_density_integrable PX m g hbase
  have hqI := AteHellingerFoundations.binary_density_integrable PX m (treated_shift g a) hv
  have hp0 := fun o => (AteHellingerFoundations.binary_density_range m g hbase.2.2.1 hbase.2.2.2 o).1
  have hq0 := fun o => (AteHellingerFoundations.binary_density_range m (treated_shift g a) hv.2.2.1 hv.2.2.2 o).1
  have hiH := (Causalean.Stat.Minimax.integrable_sqrt_sum_sub_sq μ p q hpI hqI hp0 hq0).2
  have hsingle : Causalean.Stat.hellingerSqDensity μ p q ≤ 4 * a ^ 2 * c⁻¹ ^ 2 := by
    calc
      _ ≤ ∫ _o, a ^ 2 * c⁻¹ ^ 2 ∂μ := integral_mono_ae hiH (integrable_const _)
        (Filter.Eventually.of_forall fun o => shift_density_sqrt_bound m g hbase c a hc ha hac hm hg o)
      _ = _ := by
        have hμ : μ Set.univ = 4 := by
          simpa using AteHellingerFoundations.binary_reference_cell_measure PX Set.univ
        rw [integral_const]
        simp only [smul_eq_mul, measureReal_def, hμ]
        norm_num
        ring
  let P : ProbabilityMeasure (Fin n → ((X × Bool) × Bool)) :=
    ⟨Measure.pi (fun _ : Fin n => (ateBinaryLaw PX m g hbase : Measure _)), by infer_instance⟩
  let Q : ProbabilityMeasure (Fin n → ((X × Bool) × Bool)) :=
    ⟨Measure.pi (fun _ : Fin n => (ateBinaryLaw PX m (treated_shift g a) hv : Measure _)), by infer_instance⟩
  have hpRep := AteHellingerFoundations.iid_density μ (ateBinaryLaw PX m g hbase) p
    (AteHellingerFoundations.binary_law_density PX m g hbase) n
  have hqRep := AteHellingerFoundations.iid_density μ (ateBinaryLaw PX m (treated_shift g a) hv) q
    (AteHellingerFoundations.binary_law_density PX m (treated_shift g a) hv) n
  have href := hellinger_eq_reference_density (Measure.pi (fun _ : Fin n => μ)) P Q
    (fun x => ∏ i, p (x i)) (fun x => ∏ i, q (x i)) hpRep hqRep
    (Filter.Eventually.of_forall fun x => iid_zero_support p q (shift_density_zero_support m g c a hc hm hg) n x)
  change Causalean.Stat.Minimax.hellingerSqMeasure
    (P : Measure (Fin n → ((X × Bool) × Bool)))
    (Q : Measure (Fin n → ((X × Bool) × Bool))) ≤ _
  rw [href]
  have ht := Causalean.Stat.hellingerSqDensity_pi_le_sum (fun _ : Fin n => μ)
    (fun _ => p) (fun _ => q) (fun _ => hpI) (fun _ => hqI) (fun _ => hp0) (fun _ => hq0)
    (fun _ => binary_density_integral_one PX m g hbase)
    (fun _ => binary_density_integral_one PX m (treated_shift g a) hv)
  apply ht.trans
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left hsingle (Nat.cast_nonneg n)
/-- With [strict positivity of `n`](hyp:hn); [strict positivity of `c`](hyp:hc0); [the strict bound `c < 1 / 2`](hyp:hc); [strict positivity of `δ`](hyp:hδ0); [the strict bound `δ < 2`](hyp:hδ); [the nonnegative parameter `ε`](hyp:ε); [the bound `↑ε ≤ 1`](hyp:hε), [The confidence-scaled minimum amplitude respects the radius, probability range, and full-sample Hellinger budget](goal). -/
lemma confidence_amplitude (n : ℕ) (hn : 0 < n) (c δ : ℝ)
    (hc0 : 0 < c) (hc : c < 1 / 2) (hδ0 : 0 < δ) (hδ : δ < 2)
    (ε : ℝ≥0) (hε : (ε : ℝ) ≤ 1) :
    let κ := c * Real.sqrt δ / 4
    let t := min (ε : ℝ) (1 / Real.sqrt n)
    let a := κ * t
    0 < κ ∧ κ ≤ 1 ∧ 0 ≤ a ∧ a ≤ (ε : ℝ) ∧ a ≤ c ∧
      (n : ℝ) * (4 * a ^ 2 * c⁻¹ ^ 2) ≤ δ := by
  dsimp only
  let κ := c * Real.sqrt δ / 4
  let t := min (ε : ℝ) (1 / Real.sqrt n)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hsδ2 : Real.sqrt δ < 2 := by
    nlinarith [Real.sq_sqrt hδ0.le, Real.sqrt_nonneg δ]
  have hκ0 : 0 < κ := by dsimp only [κ]; positivity
  have hκc : κ ≤ c / 2 := by
    dsimp only [κ]
    nlinarith [mul_le_mul_of_nonneg_left hsδ2.le hc0.le]
  have hκ1 : κ ≤ 1 := by linarith
  have ht0 : 0 ≤ t := le_min ε.2 (by positivity)
  have htε : t ≤ (ε : ℝ) := min_le_left _ _
  have ht1 : t ≤ 1 := htε.trans hε
  have ha0 : 0 ≤ κ * t := mul_nonneg hκ0.le ht0
  have haε : κ * t ≤ (ε : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right hκ1 ht0]
  have hac : κ * t ≤ c := by
    nlinarith [mul_le_mul_of_nonneg_left ht1 hκ0.le]
  refine ⟨hκ0, hκ1, ha0, haε, hac, ?_⟩
  have htsq : t ^ 2 ≤ (1 / Real.sqrt n) ^ 2 :=
    (sq_le_sq₀ ht0 (by positivity)).mpr (min_le_right _ _)
  have hroot : (n : ℝ) * (1 / Real.sqrt n) ^ 2 = 1 := by
    rw [div_pow, one_pow, Real.sq_sqrt hnR.le]
    field_simp
  have hnt : (n : ℝ) * t ^ 2 ≤ 1 := by
    calc
      _ ≤ (n : ℝ) * (1 / Real.sqrt n) ^ 2 := mul_le_mul_of_nonneg_left htsq hnR.le
      _ = 1 := hroot
  have hcoef : 4 * κ ^ 2 * c⁻¹ ^ 2 = δ / 4 := by
    dsimp only [κ]
    field_simp
    rw [Real.sq_sqrt hδ0.le]
  calc
    _ = (4 * κ ^ 2 * c⁻¹ ^ 2) * ((n : ℝ) * t ^ 2) := by ring
    _ = (δ / 4) * ((n : ℝ) * t ^ 2) := by rw [hcoef]
    _ ≤ δ / 4 := by nlinarith [mul_le_mul_of_nonneg_left hnt (show 0 ≤ δ / 4 by positivity)]
    _ ≤ δ := by linarith

end Papers.GeneralFunctional.AteParametricComponents
