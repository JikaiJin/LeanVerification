module
public import Papers.GeneralFunctional.BumpPathComponents
public import Papers.GeneralFunctional.PairedBumpComponents
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
@[expose] public section
open MeasureTheory
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.Case1FeasibilityComponents
variable {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (hG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
  (hK : IsDirectionNorm (μ₁.prod μ₂) normK)
include hG hK in
/-- [Scaling a raw direction by c multiplies the sum of its training and target signed-measure gauges by the nonnegative extended-real value of |c|](goal).

The conclusion in notation is `normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (scaleRaw c d).1) + normK ((μ₁.prod μ₂).withDensityᵥ (scaleRaw c d).2) = ENNReal.ofReal |c| * (normG (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) + normK ((μ₁.prod μ₂).withDensityᵥ d.2))`. -/
lemma direction_norm_sum_scale (c : ℝ) (d : RawDirection (Z₁ × Z₂) W) :
    normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (scaleRaw c d).1)+
      normK ((μ₁.prod μ₂).withDensityᵥ (scaleRaw c d).2) =
    ENNReal.ofReal |c| *(normG (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)+
      normK ((μ₁.prod μ₂).withDensityᵥ d.2)) := by
  have hg : ((μ₁.prod μ₂).prod μW).withDensityᵥ (scaleRaw c d).1 = c • ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1 := by
    simpa only [scaleRaw,smul_eq_mul] using withDensityᵥ_smul' (μ := (μ₁.prod μ₂).prod μW) d.1 c
  have hk : (μ₁.prod μ₂).withDensityᵥ (scaleRaw c d).2 = c • (μ₁.prod μ₂).withDensityᵥ d.2 := by
    simpa only [scaleRaw,smul_eq_mul] using withDensityᵥ_smul' (μ := μ₁.prod μ₂) d.2 c
  rw [hg,hk,hG.2.2.2.1,hK.2.2.2.1,mul_add]
include hG hK in
/-- [The exact identity `rawDirectionNorm μ₁ μ₂ μW normG normK (scaleRaw c d) = |c| * rawDirectionNorm μ₁ μ₂ μW normG normK d` holds](goal). -/
lemma raw_norm_scale (c : ℝ) (d : RawDirection (Z₁ × Z₂) W) :
    rawDirectionNorm μ₁ μ₂ μW normG normK (scaleRaw c d) = |c| *rawDirectionNorm μ₁ μ₂ μW normG normK d := by
  unfold rawDirectionNorm
  rw [direction_norm_sum_scale μ₁ μ₂ μW normG normK hG hK]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg c)]
include hG hK in
/-- Assume [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d`)](hyp:hd). Then [Scalar multiplication preserves finiteness of the raw direction](goal).

In notation: `FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK (scaleRaw c d)`. -/
lemma finite_scale (c : ℝ) (d : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d) :
    FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK (scaleRaw c d) := by
  refine ⟨measurable_const.mul hd.1,hd.2.1.const_mul c,measurable_const.mul hd.2.2.1,hd.2.2.2.1.const_mul c,?_⟩
  rw [direction_norm_sum_scale μ₁ μ₂ μW normG normK hG hK]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hd.2.2.2.2
/-- [The bound `0 < (max 1 (rawDirectionNorm μ₁ μ₂ μW normG normK d))⁻¹ ∧ (max 1 (rawDirectionNorm μ₁ μ₂ μW normG normK d))⁻¹ ≤ 1` holds](goal). -/
lemma normalization_factor (d : RawDirection (Z₁ × Z₂) W) :
    0 < (max 1 (rawDirectionNorm μ₁ μ₂ μW normG normK d))⁻¹ ∧
      (max 1 (rawDirectionNorm μ₁ μ₂ μW normG normK d))⁻¹ ≤ 1 := by
  have hm : 1 ≤ max 1 (rawDirectionNorm μ₁ μ₂ μW normG normK d) := le_max_left _ _
  have hp : 0 < max 1 (rawDirectionNorm μ₁ μ₂ μW normG normK d) := lt_of_lt_of_le (by norm_num) hm
  exact ⟨inv_pos.mpr hp,(inv_le_one₀ hp).mpr hm⟩
include hG hK in
/-- Assume [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d`)](hyp:hd). Then [The normalized raw direction has finite direction norms](goal).

In notation: `FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK (normalizedRawDirection μ₁ μ₂ μW normG normK d)`. -/
lemma normalized_finite (d : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d) :
    FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK
      (normalizedRawDirection μ₁ μ₂ μW normG normK d) :=
  finite_scale μ₁ μ₂ μW normG normK hG hK _ d hd
include hG hK in
/-- [Normalizing a raw direction bounds its raw direction norm by one](goal).

The conclusion in notation is `rawDirectionNorm μ₁ μ₂ μW normG normK (normalizedRawDirection μ₁ μ₂ μW normG normK d) ≤ 1`. -/
lemma normalized_raw_norm_le_one (d : RawDirection (Z₁ × Z₂) W) :
    rawDirectionNorm μ₁ μ₂ μW normG normK (normalizedRawDirection μ₁ μ₂ μW normG normK d) ≤ 1 := by
  dsimp only [normalizedRawDirection]
  rw [raw_norm_scale μ₁ μ₂ μW normG normK hG hK]
  rw [abs_of_pos (normalization_factor μ₁ μ₂ μW normG normK d).1]
  have hp : 0 < max 1 (rawDirectionNorm μ₁ μ₂ μW normG normK d) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  rw [← div_eq_inv_mul]
  exact (div_le_one hp).mpr (le_max_right _ _)
/-- Assume [`d` has measurable integrable component densities and finite total signed-direction size for `((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK`](hyp:hd); [`rawDirectionNorm μ₁ μ₂ μW normG normK d` is at most `1`](hyp:hn). Then [The sum of the two component signed-direction sizes is at most one](goal). -/
lemma direction_sum_le_one (d : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (hn : rawDirectionNorm μ₁ μ₂ μW normG normK d ≤ 1) :
    normG (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)+normK ((μ₁.prod μ₂).withDensityᵥ d.2) ≤ 1 := by
  apply (ENNReal.toReal_le_toReal hd.2.2.2.2.ne ENNReal.one_ne_top).mp
  simpa only [rawDirectionNorm,ENNReal.toReal_one] using hn
include hG hK in
/-- With [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d`](hyp:hd), [The bound `normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (normalizedRawDirection μ₁ μ₂ μW normG normK d).1) + normK ((μ₁.prod μ₂).withDensityᵥ (normalizedRawDirection μ₁ μ₂ μW normG normK d).2) ≤ 1` holds](goal). -/
lemma normalized_sum_le_one (d : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d) :
    normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (normalizedRawDirection μ₁ μ₂ μW normG normK d).1)+
      normK ((μ₁.prod μ₂).withDensityᵥ (normalizedRawDirection μ₁ μ₂ μW normG normK d).2) ≤ 1 :=
  direction_sum_le_one μ₁ μ₂ μW normG normK _
    (normalized_finite μ₁ μ₂ μW normG normK hG hK d hd)
    (normalized_raw_norm_le_one μ₁ μ₂ μW normG normK hG hK d)
include hG hK in
/-- Assume [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d₀`)](hyp:h₀); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d₁`)](hyp:h₁). Then [Both oriented directions have finite norms and raw direction norm at most one](goal).

In notation: `have dd := orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁; FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK dd.1 ∧ FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK dd.2 ∧ rawDirectionNorm μ₁ μ₂ μW normG normK dd.1 ≤ 1 ∧ rawDirectionNorm μ₁ μ₂ μW normG normK dd.2 ≤ 1`. -/
lemma oriented_finite_and_norm
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W)
    (h₀ : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d₀)
    (h₁ : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d₁) :
    let dd := orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁
    FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK dd.1 ∧
    FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK dd.2 ∧
    rawDirectionNorm μ₁ μ₂ μW normG normK dd.1 ≤ 1 ∧
    rawDirectionNorm μ₁ μ₂ μW normG normK dd.2 ≤ 1 := by
  dsimp only [orientedCase1Directions]
  refine ⟨normalized_finite μ₁ μ₂ μW normG normK hG hK d₀ h₀,
    finite_scale μ₁ μ₂ μW normG normK hG hK _ _ (normalized_finite μ₁ μ₂ μW normG normK hG hK d₁ h₁),
    normalized_raw_norm_le_one μ₁ μ₂ μW normG normK hG hK d₀,?_⟩
  rw [raw_norm_scale μ₁ μ₂ μW normG normK hG hK]
  have hsign : |Real.sign (targetSecondRaw μ₁ μ₂ μW P Q χ
      (normalizedRawDirection μ₁ μ₂ μW normG normK d₀)
      (normalizedRawDirection μ₁ μ₂ μW normG normK d₁))| ≤ 1 := by
    rcases Real.sign_apply_eq (targetSecondRaw μ₁ μ₂ μW P Q χ
      (normalizedRawDirection μ₁ μ₂ μW normG normK d₀)
      (normalizedRawDirection μ₁ μ₂ μW normG normK d₁)) with h|h|h <;> rw [h] <;> norm_num
  have hn := normalized_raw_norm_le_one μ₁ μ₂ μW normG normK hG hK d₁
  have hz : 0 ≤ rawDirectionNorm μ₁ μ₂ μW normG normK (normalizedRawDirection μ₁ μ₂ μW normG normK d₁) := ENNReal.toReal_nonneg
  nlinarith [mul_nonneg (sub_nonneg.mpr hsign) hz]
include hG hK in
/-- Assume [`d` has measurable integrable component densities and finite total signed-direction size for `((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK`](hyp:hd); [`rawDirectionNorm μ₁ μ₂ μW normG normK d` is at most `1`](hyp:hn). Then [Both raw direction densities have essential supremum at most one](goal). -/
lemma finite_direction_density_bounds (d : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (hn : rawDirectionNorm μ₁ μ₂ μW normG normK d ≤ 1) :
    eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧ eLpNorm d.2 ⊤ (μ₁.prod μ₂) ≤ 1 := by
  have hsum := direction_sum_le_one μ₁ μ₂ μW normG normK d hd hn
  exact ⟨(hG.2.2.2.2 d.1 hd.2.1).trans ((le_add_right le_rfl).trans hsum),
    (hK.2.2.2.2 d.2 hd.2.2.2.1).trans ((le_add_left le_rfl).trans hsum)⟩
include hG hK in
/-- Assume [multiplication of any integrable training direction density by a measurable covariate multiplier of absolute value at most `C` increases its signed-direction size by at most the factor `ENNReal.ofReal C`](hyp:hModG), and [multiplication of any integrable target direction density by a measurable covariate multiplier of absolute value at most `C` increases its signed-direction size by at most the factor `ENNReal.ofReal C`](hyp:hModK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d`)](hyp:hd), and [the quantitative bound `rawDirectionNorm μ₁ μ₂ μW normG normK d ≤ 1`](hyp:hn), and [measurability of `ψ`](hyp:hm), and [the quantified bounds and implications `∀ x, |ψ x| ≤ 1`](hyp:hb). Then [A unit-bounded measurable modulation preserves finiteness of a unit direction and bounds its raw norm and both density essential norms by one](goal).

The conclusion in notation is `FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK (modulateRaw ψ d) ∧ rawDirectionNorm μ₁ μ₂ μW normG normK (modulateRaw ψ d) ≤ 1 ∧ eLpNorm (modulateRaw ψ d).1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧ eLpNorm (modulateRaw ψ d).2 ⊤ (μ₁.prod μ₂) ≤ 1`. -/
lemma modulated_unit_direction
    (hModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) →
      ∀ g : (Z₁ × Z₂) × W → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) →
      normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1*g o)) ≤
        ENNReal.ofReal C*normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (hModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) →
      ∀ k : Z₁ × Z₂ → ℝ, Integrable k (μ₁.prod μ₂) →
      normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1*k z)) ≤
        ENNReal.ofReal C*normK ((μ₁.prod μ₂).withDensityᵥ k))
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (hn : rawDirectionNorm μ₁ μ₂ μW normG normK d ≤ 1)
    (ψ : Z₁ → ℝ) (hm : Measurable ψ) (hb : ∀ x, |ψ x| ≤ 1) :
    FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK (modulateRaw ψ d) ∧
    rawDirectionNorm μ₁ μ₂ μW normG normK (modulateRaw ψ d) ≤ 1 ∧
    eLpNorm (modulateRaw ψ d).1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧
    eLpNorm (modulateRaw ψ d).2 ⊤ (μ₁.prod μ₂) ≤ 1 := by
  have hg := hModG ψ 1 hm hb d.1 hd.2.1
  have hk := hModK ψ 1 hm hb d.2 hd.2.2.2.1
  simp only [ENNReal.ofReal_one,one_mul] at hg hk
  have hsum : normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1)+
      normK ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) ≤ 1 :=
    (add_le_add hg hk).trans (direction_sum_le_one μ₁ μ₂ μW normG normK d hd hn)
  have hfd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK (modulateRaw ψ d) := by
    refine ⟨(hm.comp (measurable_fst.comp measurable_fst)).mul hd.1,
      modulated_density_integrable μ₁ μ₂ μW d.1 hd.2.1 ψ hm 1 hb,
      (hm.comp measurable_fst).mul hd.2.2.1,
      bounded_modulation_integrable (μ₁.prod μ₂) d.2 (fun z => ψ z.1) hd.2.2.2.1 (hm.comp measurable_fst) 1 (fun z => hb z.1),
      hsum.trans_lt ENNReal.one_lt_top⟩
  have hnorm : rawDirectionNorm μ₁ μ₂ μW normG normK (modulateRaw ψ d) ≤ 1 := by
    simpa only [rawDirectionNorm,ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hsum
  exact ⟨hfd,hnorm,finite_direction_density_bounds μ₁ μ₂ μW normG normK hG hK _ hfd hnorm⟩

/-- Assume [the nonnegative radiuss `εγ εα`](hyp:εγ,εα); [`L₁` is positive](hyp:hL₁); [`L₂` is positive](hyp:hL₂); [`Lχ₂` is positive](hyp:hLχ₂); [`I` is positive](hyp:hI); [`a₀` is positive](hyp:ha₀). Then [The selected scales are nonnegative, the second is no larger than the first, the first is at most `a₀`, the scaled nuisance bounds fit their respective tolerances, and their sum is at most `2 * a₀`](goal). -/
lemma scale_bounds (εγ εα : ℝ≥0) (L₁ L₂ Lχ₂ I a₀ : ℝ)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hLχ₂ : 0 < Lχ₂) (hI : 0 < I) (ha₀ : 0 < a₀) :
    let ab := Definitions.Case1Scales εγ εα L₁ L₂ Lχ₂ I a₀
    0 ≤ ab.1 ∧ 0 ≤ ab.2 ∧ ab.2 ≤ ab.1 ∧ ab.1 ≤ a₀ ∧
      8*(L₁+L₂+1)*ab.1 ≤ (εα : ℝ) ∧ 8*(L₁+L₂+1)*ab.2 ≤ (εγ : ℝ) ∧ ab.1+ab.2 ≤ 2*a₀ := by
  let C := 8*(L₁+L₂+1)
  let η := min 1 (I/(8*(Lχ₂+1)))
  let a := min ((εα : ℝ)/C) a₀
  let b := min ((εγ : ℝ)/C) (η*a)
  change 0 ≤ a ∧ 0 ≤ b ∧ b ≤ a ∧ a ≤ a₀ ∧ C*a ≤ (εα : ℝ) ∧ C*b ≤ (εγ : ℝ) ∧ a+b ≤ 2*a₀
  have hC : 0 < C := by dsimp only [C]; positivity
  have hη : 0 < η := lt_min (by norm_num) (div_pos hI (by positivity))
  have hη1 : η ≤ 1 := min_le_left _ _
  have ha : 0 ≤ a := le_min (div_nonneg (NNReal.coe_nonneg _) hC.le) ha₀.le
  have hb : 0 ≤ b := le_min (div_nonneg (NNReal.coe_nonneg _) hC.le) (mul_nonneg hη.le ha)
  have hba : b ≤ a := (min_le_right _ _).trans (by nlinarith)
  have haa : a ≤ a₀ := min_le_right _ _
  have hCa : C*a ≤ (εα : ℝ) := by
    have h := (le_div_iff₀ hC).mp (show a ≤ (εα : ℝ)/C from min_le_left _ _)
    nlinarith
  have hCb : C*b ≤ (εγ : ℝ) := by
    have h := (le_div_iff₀ hC).mp (show b ≤ (εγ : ℝ)/C from min_le_left _ _)
    nlinarith
  exact ⟨ha,hb,hba,haa,hCa,hCb,by linarith⟩
/-- Assume [nonnegativity of `a`](hyp:ha); [nonnegativity of `b`](hyp:hb); [the numerical bounds `b ≤ a`](hyp:hba); [the numerical bounds `a ≤ 1`](hyp:ha1); [nonnegativity of `L₁`](hyp:hL₁); [nonnegativity of `L₂`](hyp:hL₂). Then [The two calibrated first-plus-quadratic nuisance error budgets are bounded respectively by eight times the common regularity-constant sum times the small and large scales](goal).

In notation: `2 * (L₁ * b + L₂ * b ^ 2) ≤ 8 * (L₁ + L₂ + 1) * b ∧ 2 * (L₁ * (a + b) + L₂ * (a + b) ^ 2) ≤ 8 * (L₁ + L₂ + 1) * a`. -/
lemma error_calibration (a b L₁ L₂ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hba : b ≤ a) (ha1 : a ≤ 1) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) :
    2*(L₁*b+L₂*b^2) ≤ 8*(L₁+L₂+1)*b ∧
    2*(L₁*(a+b)+L₂*(a+b)^2) ≤ 8*(L₁+L₂+1)*a := by
  have hb1 : b ≤ 1 := hba.trans ha1
  have hbs : b^2 ≤ b := by nlinarith
  have has : a^2 ≤ a := by nlinarith
  have hab : (a+b)^2 ≤ 4*a := by nlinarith [sq_nonneg (a-b)]
  constructor
  · nlinarith [mul_nonneg hL₂ (sub_nonneg.mpr hbs),mul_nonneg hL₁ hb]
  · nlinarith [mul_nonneg hL₂ (sub_nonneg.mpr hab),mul_nonneg hL₁ (sub_nonneg.mpr hba),mul_nonneg hL₁ ha]

/-- Assume [measurability of `g`](hyp:hg), and [measurability of `h`](hyp:hh), and [the quantitative bound `eLpNorm g ⊤ μ ≤ 1`](hyp:hgn), and [the quantitative bound `eLpNorm h ⊤ μ ≤ 1`](hyp:hhn). Then [The density distance between the two-parameter affine perturbation and the base density is at most the sum of the absolute coefficients](goal).

The conclusion in notation is `densityDistance μ (Definitions.twoParameterDensity p g h a b) p ≤ ENNReal.ofReal (|a| + |b|)`. -/
lemma two_parameter_distance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p g h : Ω → ℝ) (hg : Measurable g) (hh : Measurable h)
    (hgn : eLpNorm g ⊤ μ ≤ 1) (hhn : eLpNorm h ⊤ μ ≤ 1) (a b : ℝ) :
    densityDistance μ (Definitions.twoParameterDensity p g h a b) p ≤ ENNReal.ofReal (|a|+|b|) := by
  have heq : (fun x => Definitions.twoParameterDensity p g h a b x-p x) = a • g+b • h := by
    funext x
    simp only [Definitions.twoParameterDensity,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  unfold densityDistance
  rw [heq]
  apply (eLpNorm_add_le (hg.const_mul a).aestronglyMeasurable (hh.const_mul b).aestronglyMeasurable (by simp)).trans
  change eLpNorm (a • g) ⊤ μ + eLpNorm (b • h) ⊤ μ ≤ ENNReal.ofReal (|a|+|b|)
  rw [eLpNorm_const_smul,eLpNorm_const_smul,Real.enorm_eq_ofReal_abs,Real.enorm_eq_ofReal_abs]
  calc
    _ ≤ ENNReal.ofReal |a| *1+ENNReal.ofReal |b| *1 := by gcongr
    _ = _ := by rw [mul_one,mul_one,← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
/-- Assume [`C` is nonnegative](hyp:hC); [`eLpNorm f ⊤ μ` is at most `ENNReal.ofReal C`](hyp:hf). Then [An essential-supremum bound by `ENNReal.ofReal C` gives the almost-everywhere bound `|f| ≤ C`](goal). -/
lemma ae_abs_of_top_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : eLpNorm f ⊤ μ ≤ ENNReal.ofReal C) : ∀ᵐ x ∂μ, |f x| ≤ C := by
  have hh := enorm_ae_le_eLpNormEssSup f μ
  filter_upwards [hh] with x hx
  apply (ENNReal.ofReal_le_ofReal_iff hC).mp
  rw [← Real.enorm_eq_ofReal_abs]
  exact hx.trans hf
/-- Assume [`p` represents the density of `P` relative to `μ`](hyp:hp); [`q` represents the density of `Q` relative to `μ`](hyp:hq); [`b₀` is positive](hyp:hb); [for almost every `x ∂μ`, `b₀` is at most `p x`](hyp:hpLower); [`densityDistance μ q p` is at most `ENNReal.ofReal b₀`](hyp:herror). Then [The candidate measure `Q` is dominated by twice `P`](goal). -/
lemma measure_le_twice {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P Q : ProbabilityMeasure Ω) (p q : Ω → ℝ)
    (hp : RepresentsDensity μ P p) (hq : RepresentsDensity μ Q q)
    (b₀ : ℝ) (hb : 0 < b₀) (hpLower : ∀ᵐ x ∂μ, b₀ ≤ p x)
    (herror : densityDistance μ q p ≤ ENNReal.ofReal b₀) :
    (Q : Measure Ω) ≤ (2 : ℝ≥0∞) • (P : Measure Ω) := by
  have hdiff := ae_abs_of_top_bound μ (fun x => q x-p x) b₀ hb.le herror
  rw [← hq.2.2,← hp.2.2,← withDensity_smul 2 hp.1.ennreal_ofReal]
  apply withDensity_mono
  filter_upwards [hpLower,hdiff] with x hx he
  change ENNReal.ofReal (q x) ≤ 2*ENNReal.ofReal (p x)
  have hq2 : q x ≤ 2*p x := by linarith [le_abs_self (q x-p x)]
  calc
    _ ≤ ENNReal.ofReal (2*p x) := ENNReal.ofReal_le_ofReal hq2
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
/-- Assume [`(Q : Measure (Z × W))` is at most `(2 : ℝ≥0∞) • (P : Measure (Z × W))`](hyp:h). Then [The candidate training marginal is dominated by twice the base training marginal](goal). -/
lemma training_marginal_domination {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P Q : ProbabilityMeasure (Z × W)) (h : (Q : Measure (Z × W)) ≤ (2 : ℝ≥0∞) • (P : Measure (Z × W))) :
    (trainingMarginal Q : Measure Z) ≤ (2 : ℝ≥0∞) • (trainingMarginal P : Measure Z) := by
  change (Q : Measure (Z × W)).map Prod.fst ≤ (2 : ℝ≥0∞) • (P : Measure (Z × W)).map Prod.fst
  rw [← Measure.map_smul]
  exact Measure.map_mono h measurable_fst
/-- With [the bound `μ ≤ 2 • ν`](hyp:hμ); [the bound `eLpNorm f 2 ν ≤ ENNReal.ofReal C`](hyp:hf), [The bound `eLpNorm f 2 μ ≤ ENNReal.ofReal (2 * C)` holds](goal). -/
lemma l2_transfer_twice {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) (hμ : μ ≤ (2 : ℝ≥0∞) • ν) (f : Ω → ℝ) (C : ℝ)
    (hf : eLpNorm f 2 ν ≤ ENNReal.ofReal C) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (2*C) := by
  have hc : (2 : ℝ≥0∞)^((1/(2 : ℝ≥0∞)).toReal) ≤ 2 := by
    norm_num only [ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat]
    calc
      _ ≤ (2 : ℝ≥0∞)^(1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := by simp
  have hn := eLpNorm_le_of_measure_le_smul (f := f) (p := 2) hμ
  change eLpNorm f 2 μ ≤ (2 : ℝ≥0∞)^((1/(2 : ℝ≥0∞)).toReal)*eLpNorm f 2 ν at hn
  apply hn.trans
  calc
    _ ≤ (2 : ℝ≥0∞)*ENNReal.ofReal C := by gcongr
    _ = ENNReal.ofReal (2*C) := by rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
/-- Assume [`f₀` is almost everywhere strongly measurable under `(R : Measure Ω)`](hyp:hf₀); [`f₁` is almost everywhere strongly measurable under `(R : Measure Ω)`](hyp:hf₁); [`D` is almost everywhere strongly measurable under `(R : Measure Ω)`](hyp:hD); [`L` is nonnegative](hyp:hL); [`V` is nonnegative](hyp:hV); [`eLpNorm D ⊤ (R : Measure Ω)` is at most `ENNReal.ofReal L`](hyp:hDN); [`eLpNorm (fun x => f₁ x-f₀ x-t*D x) 2 (R : Measure Ω)` is at most `ENNReal.ofReal V`](hyp:hRem). Then [The L2 error under `R` is at most `ENNReal.ofReal (V + |t| * L)`](goal). -/
lemma one_step_error {Ω : Type*} [MeasurableSpace Ω]
    (R : ProbabilityMeasure Ω) (f₀ f₁ D : Ω → ℝ)
    (hf₀ : AEStronglyMeasurable f₀ (R : Measure Ω))
    (hf₁ : AEStronglyMeasurable f₁ (R : Measure Ω))
    (hD : AEStronglyMeasurable D (R : Measure Ω)) (t L V : ℝ)
    (hL : 0 ≤ L) (hV : 0 ≤ V)
    (hDN : eLpNorm D ⊤ (R : Measure Ω) ≤ ENNReal.ofReal L)
    (hRem : eLpNorm (fun x => f₁ x-f₀ x-t*D x) 2 (R : Measure Ω) ≤ ENNReal.ofReal V) :
    eLpNorm (fun x => f₁ x-f₀ x) 2 (R : Measure Ω) ≤ ENNReal.ofReal (V+|t| *L) := by
  have heq : (fun x => f₁ x-f₀ x) = (fun x => f₁ x-f₀ x-t*D x)+t • D := by
    funext x
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hD2 : eLpNorm D 2 (R : Measure Ω) ≤ ENNReal.ofReal L :=
    (eLpNorm_le_eLpNorm_of_exponent_le le_top hD).trans hDN
  rw [heq]
  apply (eLpNorm_add_le ((hf₁.sub hf₀).sub (hD.const_mul t)) (hD.const_mul t) (by norm_num)).trans
  change eLpNorm (fun x => f₁ x-f₀ x-t*D x) 2 (R : Measure Ω)+eLpNorm (t • D) 2 (R : Measure Ω) ≤ _
  rw [eLpNorm_const_smul,Real.enorm_eq_ofReal_abs]
  calc
    _ ≤ ENNReal.ofReal V+ENNReal.ofReal |t| *ENNReal.ofReal L := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul (abs_nonneg _),← ENNReal.ofReal_add hV (mul_nonneg (abs_nonneg _) hL)]

/-- With [measurability, pairwise disjointness and full coverage of the paired cells for `B`](hyp:hB); [measurability of `f`](hyp:hf), [The conclusion gives measurability, pairwise disjointness and full coverage of the paired cells for `fun i => f ⁻¹' B i`](goal). -/
lemma paired_partition_preimage {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {m : ℕ} (B : Fin m × Bool → Set X) (hB : Definitions.IsPairedPartition B)
    (f : Ω → X) (hf : Measurable f) : Definitions.IsPairedPartition (fun i => f ⁻¹' B i) := by
  refine ⟨fun i => (hB.1 i).preimage hf,?_,?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro o hoi hoj
    exact Set.disjoint_left.mp (hB.2.1 i j hij) hoi hoj
  · rw [← Set.preimage_iUnion,hB.2.2,Set.preimage_univ]
/-- Assume [`m` is positive](hyp:hm); [the cells form the specified complete disjoint measurable paired partition (`Definitions.IsPairedPartition B`)](hyp:hB); [`f` is measurable](hyp:hf); [`w` is integrable under `μ`](hyp:hw); [for every `i`, `(∫ o in f ⁻¹' B (i,true), w o ∂μ)` equals `∫ o in f ⁻¹' B (i,false), w o ∂μ`](hyp:hbalance). Then [The weighted pullback of the paired bump is integrable and has zero reference integral](goal). -/
lemma weighted_bump_pullback_centered {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure Ω) {m : ℕ} (hm : 0 < m) (B : Fin m × Bool → Set X)
    (hB : Definitions.IsPairedPartition B) (signs : Fin m → Bool)
    (f : Ω → X) (hf : Measurable f) (w : Ω → ℝ) (hw : Integrable w μ)
    (hbalance : ∀ i, (∫ o in f ⁻¹' B (i,true), w o ∂μ) = ∫ o in f ⁻¹' B (i,false), w o ∂μ) :
    Integrable (fun o => Definitions.GeneralPairedBump m hm B hB signs (f o)*w o) μ ∧
      (∫ o, Definitions.GeneralPairedBump m hm B hB signs (f o)*w o ∂μ) = 0 := by
  have hBP := paired_partition_preimage B hB f hf
  have heq : Definitions.GeneralPairedBump m hm (fun i => f ⁻¹' B i) hBP signs =
      (fun o => Definitions.GeneralPairedBump m hm B hB signs (f o)) := by
    funext o
    classical
    simp only [Definitions.GeneralPairedBump]
    apply Finset.sum_congr rfl
    intro i _hi
    by_cases ht : f o ∈ B (i,true) <;> by_cases hf : f o ∈ B (i,false) <;> simp [ht,hf]
  simpa only [heq] using PairedBumpComponents.weighted_bump_integrable_centered μ hm
    (fun i => f ⁻¹' B i) hBP signs w hw hbalance
/-- Assume [positivity of `m`](hyp:hm); [measurable, pairwise disjoint paired cells covering the covariate space (`Definitions.IsPairedPartition B`)](hyp:hB); [absolute integrability (`Integrable d.1 ((μ₁.prod μ₂).prod μW)`)](hyp:hdg); [absolute integrability (`Integrable d.2 (μ₁.prod μ₂)`)](hyp:hdk); [the pointwise identities or nonvanishing requirements `∀ (j : Fin m × Bool), ∫ (o : (Z₁ × Z₂) × W) in {o | o.1.1 ∈ B j}, d.1 o ∂(μ₁.prod μ₂).prod μW = (↑(2 * m))⁻¹ * ∫ (o : (Z₁ × Z₂) × W), d.1 o ∂(μ₁.prod μ₂).prod μW`](hyp:hbg); [the pointwise identities or nonvanishing requirements `∀ (j : Fin m × Bool), ∫ (z : Z₁ × Z₂) in {z | z.1 ∈ B j}, d.2 z ∂μ₁.prod μ₂ = (↑(2 * m))⁻¹ * ∫ (z : Z₁ × Z₂), d.2 z ∂μ₁.prod μ₂`](hyp:hbk). Then [The paired-partition bump modulation of the raw direction has zero training and target signed mass](goal).

In notation: `RawCentered μ₁ μ₂ μW (modulateRaw (Definitions.GeneralPairedBump m hm B hB signs) d)`. -/
lemma partition_direction_centered {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (d : RawDirection (Z₁ × Z₂) W) {m : ℕ} (hm : 0 < m)
    (B : Fin m × Bool → Set Z₁) (hB : Definitions.IsPairedPartition B) (signs : Fin m → Bool)
    (hdg : Integrable d.1 ((μ₁.prod μ₂).prod μW)) (hdk : Integrable d.2 (μ₁.prod μ₂))
    (hbg : ∀ j, (∫ o in {o | o.1.1 ∈ B j}, d.1 o ∂(μ₁.prod μ₂).prod μW) =
      ((2*m : ℕ) : ℝ)⁻¹*∫ o, d.1 o ∂(μ₁.prod μ₂).prod μW)
    (hbk : ∀ j, (∫ z in {z | z.1 ∈ B j}, d.2 z ∂μ₁.prod μ₂) =
      ((2*m : ℕ) : ℝ)⁻¹*∫ z, d.2 z ∂μ₁.prod μ₂) :
    RawCentered μ₁ μ₂ μW (modulateRaw (Definitions.GeneralPairedBump m hm B hB signs) d) := by
  have hg := weighted_bump_pullback_centered ((μ₁.prod μ₂).prod μW) hm B hB signs
    (fun o => o.1.1) (measurable_fst.comp measurable_fst) d.1 hdg
    (fun i => (hbg (i,true)).trans (hbg (i,false)).symm)
  have hk := weighted_bump_pullback_centered (μ₁.prod μ₂) hm B hB signs Prod.fst measurable_fst d.2 hdk
    (fun i => (hbk (i,true)).trans (hbk (i,false)).symm)
  constructor
  · exact (signed_density_zero_mass_iff _ _ hg.1).mpr hg.2
  · exact (signed_density_zero_mass_iff _ _ hk.1).mpr hk.2
/-- Assume [positivity `0 < m`](hyp:hm), and [the measurable paired-cell partition with its prescribed disjointness and coverage (`Definitions.IsPairedPartition B`)](hyp:hB), and [a positive paired partition balancing each base density, both direction densities, and both first target-slice derivatives, with their integrability (`Assumptions.Case1SelectedPartition μ₁ μ₂ μW p q Φ d₀ d₁ B`)](hyp:hp). Then [Both paired-bump modulations of the specified directions have zero raw mass](goal).

The conclusion in notation is `RawCentered μ₁ μ₂ μW (modulateRaw (Definitions.GeneralPairedBump m hm B hB signs) d₀) ∧ RawCentered μ₁ μ₂ μW (modulateRaw (Definitions.GeneralPairedBump m hm B hB signs) d₁)`. -/
lemma case1_partition_centered {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W) {m : ℕ} (hm : 0 < m)
    (B : Fin m × Bool → Set Z₁) (hB : Definitions.IsPairedPartition B)
    (hp : Assumptions.Case1SelectedPartition μ₁ μ₂ μW p q Φ d₀ d₁ B) (signs : Fin m → Bool) :
    RawCentered μ₁ μ₂ μW (modulateRaw (Definitions.GeneralPairedBump m hm B hB signs) d₀) ∧
    RawCentered μ₁ μ₂ μW (modulateRaw (Definitions.GeneralPairedBump m hm B hB signs) d₁) := by
  have hg₀ := hp.2.2.1 d₀.1 (by simp)
  have hg₁ := hp.2.2.1 d₁.1 (by simp)
  have hk₀ := hp.2.2.2.1 d₀.2 (by simp)
  have hk₁ := hp.2.2.2.1 d₁.2 (by simp)
  exact ⟨partition_direction_centered μ₁ μ₂ μW d₀ hm B hB signs hg₀.1 hk₀.1 hg₀.2 hk₀.2,
    partition_direction_centered μ₁ μ₂ μW d₁ hm B hB signs hg₁.1 hk₁.1 hg₁.2 hk₁.2⟩
/-- Assume [`(P : Measure Ω).toSignedMeasure` equals `(Q : Measure Ω).toSignedMeasure`](hyp:h). Then [Probability laws with equal signed-measure embeddings are equal](goal). -/
lemma probability_eq_of_signed {Ω : Type*} [MeasurableSpace Ω]
    (P Q : ProbabilityMeasure Ω)
    (h : (P : Measure Ω).toSignedMeasure = (Q : Measure Ω).toSignedMeasure) : P=Q := by
  have hm : (P : Measure Ω) = (Q : Measure Ω) := Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp h
  exact Subtype.ext hm
/-- [A signed path with zero signed direction is the original probability law](goal).

The conclusion in notation is `signedPathLaw P 0 t = P`. -/
lemma signedPathLaw_zero {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (t : ℝ) :
    signedPathLaw P 0 t = P := by
  apply probability_eq_of_signed
  simpa only [smul_zero,add_zero] using signedPathLaw_realizes P 0 t ⟨P,by simp⟩
/-- [The exact identity `targetSecondRaw μ₁ μ₂ μW P Q χ d 0 = 0` holds](goal). -/
lemma targetSecondRaw_zero_right {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) : targetSecondRaw μ₁ μ₂ μW P Q χ d 0 = 0 := by
  simp only [targetSecondRaw,Definitions.MixedSecondDerivativeNotation,signedTwoParameterLaw,
    Prod.fst_zero,Prod.snd_zero,withDensityᵥ_zero,signedPathLaw_zero]
  simp
/-- [Successive scalings of a raw direction equal scaling by the product of the scalars](goal).

The conclusion in notation is `scaleRaw a (scaleRaw b d) = scaleRaw (a * b) d`. -/
lemma scaleRaw_mul {Z₁ Z₂ W : Type*} (a b : ℝ) (d : RawDirection (Z₁ × Z₂) W) :
    scaleRaw a (scaleRaw b d) = scaleRaw (a*b) d := by
  apply Prod.ext <;> funext x <;> dsimp only [scaleRaw] <;> ring
/-- [Covariate modulation commutes with scaling of a raw direction](goal).

In notation: `modulateRaw ψ (scaleRaw c d) = scaleRaw c (modulateRaw ψ d)`. -/
lemma modulate_scale {Z₁ Z₂ W : Type*} (ψ : Z₁ → ℝ) (c : ℝ) (d : RawDirection (Z₁ × Z₂) W) :
    modulateRaw ψ (scaleRaw c d) = scaleRaw c (modulateRaw ψ d) := by
  apply Prod.ext <;> funext x <;> dsimp only [scaleRaw,modulateRaw] <;> ring
/-- [The signed measure with a scaled density is the scalar multiple of the original signed-density measure](goal).

In notation: `(μ.withDensityᵥ fun x => c * g x) = c • μ.withDensityᵥ g`. -/
lemma density_scale {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (g : Ω → ℝ) (c : ℝ) :
    μ.withDensityᵥ (fun x => c*g x) = c • μ.withDensityᵥ g := by
  simpa only [smul_eq_mul] using withDensityᵥ_smul' (μ := μ) g c
/-- Assume [nonvanishing `c ≠ 0`](hyp:hc). Then [Scaling by a nonzero scalar preserves and reflects centering of both raw density directions](goal).

In notation: `RawCentered μ₁ μ₂ μW (scaleRaw c d) ↔ RawCentered μ₁ μ₂ μW d`. -/
lemma centered_scale_iff {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (d : RawDirection (Z₁ × Z₂) W) (c : ℝ) (hc : c ≠ 0) :
    RawCentered μ₁ μ₂ μW (scaleRaw c d) ↔ RawCentered μ₁ μ₂ μW d := by
  simp only [RawCentered,scaleRaw,density_scale,smul_apply,smul_eq_mul,mul_eq_zero,hc,false_or]
/-- Assume [the quantitative bound `|c₀| ≤ 1`](hyp:hc₀), and [the quantitative bound `|c₁| ≤ 1`](hyp:hc₁), and [probability-law realizations of the exact two-parameter signed sums with admissible literal raw density presentations throughout the closed rectangle (`PresentedRectangle μ₁ μ₂ μW M model P Q p q d₀ d₁ r r`)](hyp:hrect). Then [Scaling each direction by the specified coefficient preserves the displayed presented rectangle](goal).

The conclusion in notation is `PresentedRectangle μ₁ μ₂ μW M model P Q p q (scaleRaw c₀ d₀) (scaleRaw c₁ d₁) r r`. -/
lemma presented_rectangle_scale {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W) (r c₀ c₁ : ℝ) (hc₀ : |c₀| ≤ 1) (hc₁ : |c₁| ≤ 1)
    (hrect : PresentedRectangle μ₁ μ₂ μW M model P Q p q d₀ d₁ r r) :
    PresentedRectangle μ₁ μ₂ μW M model P Q p q (scaleRaw c₀ d₀) (scaleRaw c₁ d₁) r r := by
  intro s t hs ht
  have hs' : |s*c₀| ≤ r := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hc₀ (abs_nonneg s)).trans (by simpa using hs)
  have ht' : |t*c₁| ≤ r := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hc₁ (abs_nonneg t)).trans (by simpa using ht)
  obtain ⟨R,S,hR,hS,hpres⟩ := hrect (s*c₀) (t*c₁) hs' ht'
  refine ⟨R,S,?_,?_,?_⟩
  · simpa only [scaleRaw,density_scale,smul_smul] using hR
  · simpa only [scaleRaw,density_scale,smul_smul] using hS
  · have hp : Definitions.twoParameterDensity p (scaleRaw c₀ d₀).1 (scaleRaw c₁ d₁).1 s t =
        Definitions.twoParameterDensity p d₀.1 d₁.1 (s*c₀) (t*c₁) := by
      funext o
      dsimp only [Definitions.twoParameterDensity,scaleRaw]
      ring
    have hq : Definitions.twoParameterDensity q (scaleRaw c₀ d₀).2 (scaleRaw c₁ d₁).2 s t =
        Definitions.twoParameterDensity q d₀.2 d₁.2 (s*c₀) (t*c₁) := by
      funext z
      dsimp only [Definitions.twoParameterDensity,scaleRaw]
      ring
    rw [hp,hq]
    exact hpres
/-- Assume [existence of probability endpoints realizing every raw affine density in the parameter rectangle (`PresentedRectangle μ₁ μ₂ μW M model P Q p q (modulateRaw ψ d₀) (modulateRaw ψ d₁) r r`)](hyp:hrect); [the numerical bounds `|s| ≤ r`](hyp:hs); [the numerical bounds `|t| ≤ r`](hyp:ht). Then [The actual paired alternative laws have the admissible two-parameter raw density presentation](goal).

In notation: `have PQ := rawAlternativeLaws μ₁ μ₂ μW P Q d₀ d₁ ψ s t; Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model PQ.1 PQ.2 (Definitions.twoParameterDensity p (modulateRaw ψ d₀).1 (modulateRaw ψ d₁).1 s t) (Definitions.twoParameterDensity q (modulateRaw ψ d₀).2 (modulateRaw ψ d₁).2 s t)`. -/
lemma rawAlternativeLaws_admissible {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W) (ψ : Z₁ → ℝ) (r : ℝ)
    (hrect : PresentedRectangle μ₁ μ₂ μW M model P Q p q (modulateRaw ψ d₀) (modulateRaw ψ d₁) r r)
    (s t : ℝ) (hs : |s| ≤ r) (ht : |t| ≤ r) :
    let PQ := rawAlternativeLaws μ₁ μ₂ μW P Q d₀ d₁ ψ s t
    Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model PQ.1 PQ.2
      (Definitions.twoParameterDensity p (modulateRaw ψ d₀).1 (modulateRaw ψ d₁).1 s t)
      (Definitions.twoParameterDensity q (modulateRaw ψ d₀).2 (modulateRaw ψ d₁).2 s t) := by
  let PQ := rawAlternativeLaws μ₁ μ₂ μW P Q d₀ d₁ ψ s t
  obtain ⟨R,S,hR,hS,hAd⟩ := hrect s t hs ht
  have hLawP := signedTwoParameterLaw_realizes P
    (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d₀).1)
    (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d₁).1) r
    (fun u v hu hv => by obtain ⟨R,S,hR,_hS,_hAd⟩ := hrect u v hu hv; exact ⟨R,hR⟩) s t hs ht
  have hLawQ := signedTwoParameterLaw_realizes Q
    ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d₀).2)
    ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d₁).2) r
    (fun u v hu hv => by obtain ⟨R,S,_hR,hS,_hAd⟩ := hrect u v hu hv; exact ⟨S,hS⟩) s t hs ht
  have hEqP : PQ.1 = R := probability_eq_of_signed _ _ (hLawP.trans hR.symm)
  have hEqQ : PQ.2 = S := probability_eq_of_signed _ _ (hLawQ.trans hS.symm)
  change Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model PQ.1 PQ.2 _ _
  rw [hEqP,hEqQ]
  exact hAd
/-- [The exact identity `scaleRaw 0 d = 0` holds](goal). -/
lemma scaleRaw_zero {Z₁ Z₂ W : Type*} (d : RawDirection (Z₁ × Z₂) W) : scaleRaw 0 d = 0 := by
  apply Prod.ext <;> funext x <;> simp [scaleRaw]
/-- Assume [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [the function `hrect` with type `RawCentered μ₁ μ₂ μW (modulateRaw ψ d₀) → RawCentered μ₁ μ₂ μW (modulateRaw ψ d₁) → PresentedRectangle μ₁ μ₂ μW M model P Q p q (modulateRaw ψ d₀) (modulateRaw ψ d₁) r r`](hyp:hrect), and [zero integral of both raw direction densities (`RawCentered μ₁ μ₂ μW (modulateRaw ψ (orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁).1) ∧ RawCentered μ₁ μ₂ μW (modulateRaw ψ (orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁).2)`)](hyp:hcenter), and [positivity `0 < targetSecondRaw μ₁ μ₂ μW P Q χ (orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁).1 (orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁).2`](hyp:hI). Then [The oriented and modulated direction pair has the displayed presented rectangle with equal radii](goal).

The conclusion in notation is `PresentedRectangle μ₁ μ₂ μW M model P Q p q (modulateRaw ψ (orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁).1) (modulateRaw ψ (orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁).2) r r`. -/
lemma oriented_modulated_rectangle {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W) (ψ : Z₁ → ℝ) (r : ℝ)
    (hrect : RawCentered μ₁ μ₂ μW (modulateRaw ψ d₀) → RawCentered μ₁ μ₂ μW (modulateRaw ψ d₁) →
      PresentedRectangle μ₁ μ₂ μW M model P Q p q (modulateRaw ψ d₀) (modulateRaw ψ d₁) r r)
    (hcenter : RawCentered μ₁ μ₂ μW (modulateRaw ψ (orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁).1) ∧
      RawCentered μ₁ μ₂ μW (modulateRaw ψ (orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁).2))
    (hI : 0 < targetSecondRaw μ₁ μ₂ μW P Q χ (orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁).1
      (orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁).2) :
    PresentedRectangle μ₁ μ₂ μW M model P Q p q
      (modulateRaw ψ (orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁).1)
      (modulateRaw ψ (orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁).2) r r := by
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁
  let n₀ := normalizedRawDirection μ₁ μ₂ μW normG normK d₀
  let n₁ := normalizedRawDirection μ₁ μ₂ μW normG normK d₁
  let c₀ := (max 1 (rawDirectionNorm μ₁ μ₂ μW normG normK d₀))⁻¹
  let k₁ := (max 1 (rawDirectionNorm μ₁ μ₂ μW normG normK d₁))⁻¹
  let J := targetSecondRaw μ₁ μ₂ μW P Q χ n₀ n₁
  let c₁ := Real.sign J*k₁
  have hc₀ := Case1FeasibilityComponents.normalization_factor μ₁ μ₂ μW normG normK d₀
  have hk₁ := Case1FeasibilityComponents.normalization_factor μ₁ μ₂ μW normG normK d₁
  change 0 < c₀ ∧ c₀ ≤ 1 at hc₀
  change 0 < k₁ ∧ k₁ ≤ 1 at hk₁
  have heq₀ : dd.1 = scaleRaw c₀ d₀ := rfl
  have heq₁ : dd.2 = scaleRaw c₁ d₁ := by
    change scaleRaw (Real.sign J) (scaleRaw k₁ d₁) = scaleRaw (Real.sign J*k₁) d₁
    exact scaleRaw_mul _ _ _
  have hc₁ : c₁ ≠ 0 := by
    intro hz
    have hd1 : dd.2 = 0 := by rw [heq₁,hz,scaleRaw_zero]
    change 0 < targetSecondRaw μ₁ μ₂ μW P Q χ dd.1 dd.2 at hI
    rw [hd1,targetSecondRaw_zero_right] at hI
    exact (lt_irrefl (0 : ℝ)) hI
  have hsign : |Real.sign J| ≤ 1 := by
    rcases Real.sign_apply_eq J with h|h|h <;> rw [h] <;> norm_num
  have hc₁b : |c₁| ≤ 1 := by
    dsimp only [c₁]
    rw [abs_mul,abs_of_pos hk₁.1]
    nlinarith [mul_nonneg (sub_nonneg.mpr hsign) hk₁.1.le]
  have hcent₀ := hcenter.1
  have hcent₁ := hcenter.2
  change RawCentered μ₁ μ₂ μW (modulateRaw ψ dd.1) at hcent₀
  change RawCentered μ₁ μ₂ μW (modulateRaw ψ dd.2) at hcent₁
  rw [heq₀,modulate_scale] at hcent₀
  rw [heq₁,modulate_scale] at hcent₁
  have horig₀ := (centered_scale_iff μ₁ μ₂ μW _ c₀ hc₀.1.ne').mp hcent₀
  have horig₁ := (centered_scale_iff μ₁ μ₂ μW _ c₁ hc₁).mp hcent₁
  change PresentedRectangle μ₁ μ₂ μW M model P Q p q (modulateRaw ψ dd.1) (modulateRaw ψ dd.2) r r
  rw [heq₀,heq₁,modulate_scale,modulate_scale]
  exact presented_rectangle_scale μ₁ μ₂ μW M model P Q p q _ _ r c₀ c₁
    (by simpa only [abs_of_pos hc₀.1] using hc₀.2) hc₁b (hrect horig₀ horig₁)
/-- With [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`Lχ₃` is positive](hyp:hLχ₃); [`a₀` is positive](hyp:ha₀); [the fixed cap a₀ at most the sign-oriented normalized mixed curvature divided by 16*(Lχ₃+1)](hyp:hbalance); [every measurable multiplier bounded by one with both modulated directions centered producing the stated common presented two-direction rectangle](hyp:hrect); [`m` is positive](hyp:hm); [the cells form the specified complete disjoint measurable paired partition (`Definitions.IsPairedPartition B`)](hyp:hB); [integrability of p and both normalized training direction densities, q and both normalized target direction densities, and both first slice derivatives, with each paired cell carrying each total integral divided by twice the number of pairs](hyp:hpart), [The normalized sign-oriented mixed curvature is positive, and every supplied paired sign vector gives an actual presented rectangle of radius r for both modulated normalized directions](goal). -/
lemma case1_selected_rectangle {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W) (r Lχ₃ a₀ : ℝ)
    (hLχ₃ : 0 < Lχ₃) (ha₀ : 0 < a₀)
    (hbalance : a₀ ≤ targetSecondRaw μ₁ μ₂ μW P Q χ
      (orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁).1
      (orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁).2/(16*(Lχ₃+1)))
    (hrect : ∀ ψ : Z₁ → ℝ, Measurable ψ → (∀ x, |ψ x| ≤ 1) →
      RawCentered μ₁ μ₂ μW (modulateRaw ψ d₀) → RawCentered μ₁ μ₂ μW (modulateRaw ψ d₁) →
      PresentedRectangle μ₁ μ₂ μW M model P Q p q (modulateRaw ψ d₀) (modulateRaw ψ d₁) r r)
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
    {m : ℕ} (hm : 0 < m) (B : Fin m × Bool → Set Z₁) (hB : Definitions.IsPairedPartition B)
    (hpart : Assumptions.Case1SelectedPartition μ₁ μ₂ μW p q Φ
      (orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁).1
      (orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁).2 B)
    (signs : Fin m → Bool) :
    let dd := orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁
    let ψ := Definitions.GeneralPairedBump m hm B hB signs
    0 < targetSecondRaw μ₁ μ₂ μW P Q χ dd.1 dd.2 ∧
      PresentedRectangle μ₁ μ₂ μW M model P Q p q (modulateRaw ψ dd.1) (modulateRaw ψ dd.2) r r := by
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁
  let ψ := Definitions.GeneralPairedBump m hm B hB signs
  have hden : 0 < 16*(Lχ₃+1) := by positivity
  have hI : 0 < targetSecondRaw μ₁ μ₂ μW P Q χ dd.1 dd.2 := by
    have h := (lt_div_iff₀ hden).mp (lt_of_lt_of_le ha₀ hbalance)
    simpa only [zero_mul] using h
  have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable hm B hB signs
  have hbψ (x : Z₁) : |ψ x| ≤ 1 := by
    have hh := PairedBumpComponents.bump_square_one hm B hB signs x
    change ψ x^2=1 at hh
    nlinarith [sq_abs (ψ x),abs_nonneg (ψ x)]
  have hcenter := Case1FeasibilityComponents.case1_partition_centered μ₁ μ₂ μW p q Φ dd.1 dd.2 hm B hB hpart signs
  exact ⟨hI,oriented_modulated_rectangle μ₁ μ₂ μW M model P Q p q normG normK χ d₀ d₁ ψ r
    (hrect ψ hmψ hbψ) hcenter hI⟩
/-- Assume [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [positivity `0 < Lχ₃`](hyp:hLχ₃), and [positivity `0 < a₀`](hyp:ha₀), and [the quantitative bound `a₀ ≤ targetSecondRaw μ₁ μ₂ μW P Q χ (orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁).1 (orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁).2/(16*(Lχ₃+1))`](hyp:hbalance), and [every measurable first-coordinate modulation bounded in absolute value by one that centers both designated directions gives a presented rectangle of the two modulated directions with both parameter caps equal to r](hyp:hrect), and [positivity `0 < m`](hyp:hm), and [the measurable paired-cell partition with its prescribed disjointness and coverage (`Definitions.IsPairedPartition B`)](hyp:hB), and [a positive paired partition balancing each base density, both direction densities, and both first target-slice derivatives, with their integrability (`Assumptions.Case1SelectedPartition μ₁ μ₂ μW p q Φ (orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁).1 (orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁).2 B`)](hyp:hpart), and [positivity `0 < L₁`](hyp:hL₁), and [positivity `0 < L₂`](hyp:hL₂), and [positivity `0 < Lχ₂`](hyp:hLχ₂), and [the scalar inputs `εγ, εα`](hyp:εγ,εα), and [the quantitative bound `a₀ ≤ r/4`](hyp:hcap). Then [The oriented paired-bump alternatives at the specified case-one scales have admissible literal raw density presentations in the original model](goal).

The conclusion in notation is `have dd := orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁; have I := targetSecondRaw μ₁ μ₂ μW P Q χ dd.1 dd.2; have ψ := Definitions.GeneralPairedBump m hm B hB signs; have ab := Definitions.Case1Scales εγ εα L₁ L₂ Lχ₂ I a₀; have PQ := rawAlternativeLaws μ₁ μ₂ μW P Q dd.1 dd.2 ψ ab.1 ab.2; Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model PQ.1 PQ.2 (Definitions.Case1Alternatives p q dd.1 dd.2 ψ ab.1 ab.2).1 (Definitions.Case1Alternatives p q dd.1 dd.2 ψ ab.1 ab.2).2`. -/
lemma case1_scaled_laws_admissible {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W) (r Lχ₃ a₀ : ℝ)
    (hLχ₃ : 0 < Lχ₃) (ha₀ : 0 < a₀)
    (hbalance : a₀ ≤ targetSecondRaw μ₁ μ₂ μW P Q χ
      (orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁).1
      (orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁).2/(16*(Lχ₃+1)))
    (hrect : ∀ ψ : Z₁ → ℝ, Measurable ψ → (∀ x, |ψ x| ≤ 1) →
      RawCentered μ₁ μ₂ μW (modulateRaw ψ d₀) → RawCentered μ₁ μ₂ μW (modulateRaw ψ d₁) →
      PresentedRectangle μ₁ μ₂ μW M model P Q p q (modulateRaw ψ d₀) (modulateRaw ψ d₁) r r)
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
    {m : ℕ} (hm : 0 < m) (B : Fin m × Bool → Set Z₁) (hB : Definitions.IsPairedPartition B)
    (hpart : Assumptions.Case1SelectedPartition μ₁ μ₂ μW p q Φ
      (orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁).1
      (orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁).2 B)
    (signs : Fin m → Bool) (L₁ L₂ Lχ₂ : ℝ)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hLχ₂ : 0 < Lχ₂)
    (εγ εα : ℝ≥0) (hcap : a₀ ≤ r/4) :
    let dd := orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁
    let I := targetSecondRaw μ₁ μ₂ μW P Q χ dd.1 dd.2
    let ψ := Definitions.GeneralPairedBump m hm B hB signs
    let ab := Definitions.Case1Scales εγ εα L₁ L₂ Lχ₂ I a₀
    let PQ := rawAlternativeLaws μ₁ μ₂ μW P Q dd.1 dd.2 ψ ab.1 ab.2
    Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model PQ.1 PQ.2
      (Definitions.Case1Alternatives p q dd.1 dd.2 ψ ab.1 ab.2).1
      (Definitions.Case1Alternatives p q dd.1 dd.2 ψ ab.1 ab.2).2 := by
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁
  let I := targetSecondRaw μ₁ μ₂ μW P Q χ dd.1 dd.2
  let ψ := Definitions.GeneralPairedBump m hm B hB signs
  let ab := Definitions.Case1Scales εγ εα L₁ L₂ Lχ₂ I a₀
  have hR := case1_selected_rectangle μ₁ μ₂ μW M model P Q p q normG normK χ d₀ d₁ r Lχ₃ a₀
    hLχ₃ ha₀ hbalance hrect Φ hm B hB hpart signs
  have hsc := Case1FeasibilityComponents.scale_bounds εγ εα L₁ L₂ Lχ₂ I a₀ hL₁ hL₂ hLχ₂ hR.1 ha₀
  have hcapr : a₀ ≤ r := by linarith
  have hs : |ab.1| ≤ r := by rw [abs_of_nonneg hsc.1]; exact hsc.2.2.2.1.trans hcapr
  have ht : |ab.2| ≤ r := by rw [abs_of_nonneg hsc.2.1]; exact hsc.2.2.1.trans (hsc.2.2.2.1.trans hcapr)
  exact rawAlternativeLaws_admissible μ₁ μ₂ μW M model P Q p q dd.1 dd.2 ψ r hR.2 ab.1 ab.2 hs ht

include hG hK in
/-- Assume [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d`)](hyp:hd), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e`)](hyp:he). Then [The sum of the two direction gauges is subadditive under addition of raw directions](goal).

The conclusion in notation is `normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (d + e).1) + normK ((μ₁.prod μ₂).withDensityᵥ (d + e).2) ≤ normG (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) + normK ((μ₁.prod μ₂).withDensityᵥ d.2) + (normG (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) + normK ((μ₁.prod μ₂).withDensityᵥ e.2))`. -/
lemma direction_norm_sum_add (d e : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (he : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e) :
    normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (d+e).1)+normK ((μ₁.prod μ₂).withDensityᵥ (d+e).2) ≤
    (normG (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)+normK ((μ₁.prod μ₂).withDensityᵥ d.2))+
    (normG (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1)+normK ((μ₁.prod μ₂).withDensityᵥ e.2)) := by
  have hg : ((μ₁.prod μ₂).prod μW).withDensityᵥ (d+e).1 =
      ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1+((μ₁.prod μ₂).prod μW).withDensityᵥ e.1 := withDensityᵥ_add hd.2.1 he.2.1
  have hk : (μ₁.prod μ₂).withDensityᵥ (d+e).2 =
      (μ₁.prod μ₂).withDensityᵥ d.2+(μ₁.prod μ₂).withDensityᵥ e.2 := withDensityᵥ_add hd.2.2.2.1 he.2.2.2.1
  rw [hg,hk]
  exact (add_le_add (hG.2.2.1 _ _) (hK.2.2.1 _ _)).trans_eq (by ac_rfl)
include hG hK in
/-- With [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d`](hyp:hd); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e`](hyp:he), [The conclusion gives measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK (d + e)`](goal). -/
lemma finite_add (d e : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (he : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e) :
    FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK (d+e) := by
  refine ⟨hd.1.add he.1,hd.2.1.add he.2.1,hd.2.2.1.add he.2.2.1,hd.2.2.2.1.add he.2.2.2.1,?_⟩
  exact (direction_norm_sum_add μ₁ μ₂ μW normG normK hG hK d e hd he).trans_lt
    ((ENNReal.add_lt_top.mpr ⟨hd.2.2.2.2,he.2.2.2.2⟩))
include hG hK in
/-- Assume [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d`)](hyp:hd), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e`)](hyp:he). Then [The raw direction norm is subadditive](goal).

The conclusion in notation is `rawDirectionNorm μ₁ μ₂ μW normG normK (d + e) ≤ rawDirectionNorm μ₁ μ₂ μW normG normK d + rawDirectionNorm μ₁ μ₂ μW normG normK e`. -/
lemma raw_norm_add_le (d e : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (he : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e) :
    rawDirectionNorm μ₁ μ₂ μW normG normK (d+e) ≤
      rawDirectionNorm μ₁ μ₂ μW normG normK d+rawDirectionNorm μ₁ μ₂ μW normG normK e := by
  have hn := ENNReal.toReal_mono ((ENNReal.add_lt_top.mpr ⟨hd.2.2.2.2,he.2.2.2.2⟩)).ne
    (direction_norm_sum_add μ₁ μ₂ μW normG normK hG hK d e hd he)
  rw [ENNReal.toReal_add hd.2.2.2.2.ne he.2.2.2.2.ne] at hn
  exact hn
-- keep: Currently unused saved-checkpoint/API compatibility endpoint combined_finite_bound in Case1FeasibilityComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
include hG hK in
/-- Assume [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d`)](hyp:hd), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e`)](hyp:he), and [the quantitative bound `rawDirectionNorm μ₁ μ₂ μW normG normK d ≤ 1`](hyp:hnd), and [the quantitative bound `rawDirectionNorm μ₁ μ₂ μW normG normK e ≤ 1`](hyp:hne), and [nonnegativity `0 ≤ a`](hyp:ha), and [nonnegativity `0 ≤ b`](hyp:hb). Then [A nonnegative linear combination of two finite unit directions is finite and has raw direction norm at most the sum of its coefficients](goal).

The conclusion in notation is `FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK (scaleRaw a d + scaleRaw b e) ∧ rawDirectionNorm μ₁ μ₂ μW normG normK (scaleRaw a d + scaleRaw b e) ≤ a + b`. -/
lemma combined_finite_bound (d e : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (he : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e)
    (hnd : rawDirectionNorm μ₁ μ₂ μW normG normK d ≤ 1)
    (hne : rawDirectionNorm μ₁ μ₂ μW normG normK e ≤ 1)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK (scaleRaw a d+scaleRaw b e) ∧
    rawDirectionNorm μ₁ μ₂ μW normG normK (scaleRaw a d+scaleRaw b e) ≤ a+b := by
  have hda := finite_scale μ₁ μ₂ μW normG normK hG hK a d hd
  have heb := finite_scale μ₁ μ₂ μW normG normK hG hK b e he
  refine ⟨finite_add μ₁ μ₂ μW normG normK hG hK _ _ hda heb,?_⟩
  apply (raw_norm_add_le μ₁ μ₂ μW normG normK hG hK _ _ hda heb).trans
  rw [raw_norm_scale μ₁ μ₂ μW normG normK hG hK,raw_norm_scale μ₁ μ₂ μW normG normK hG hK,
    abs_of_nonneg ha,abs_of_nonneg hb]
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hnd),mul_nonneg hb (sub_nonneg.mpr hne)]
-- keep: Currently unused saved-checkpoint/API compatibility endpoint affine_linear_combination in Case1FeasibilityComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [An affine perturbation by a linear combination equals the corresponding two-parameter density perturbation](goal).

In notation: `Definitions.affineDensity p (fun x => a * g x + b * h x) t = Definitions.twoParameterDensity p g h (t * a) (t * b)`. -/
lemma affine_linear_combination {Ω : Type*} (p g h : Ω → ℝ) (a b t : ℝ) :
    Definitions.affineDensity p (fun x => a*g x+b*h x) t =
      Definitions.twoParameterDensity p g h (t*a) (t*b) := by
  funext x
  dsimp only [Definitions.affineDensity,Definitions.twoParameterDensity]
  ring
/-- With [absolute integrability of `g` under `μ`](hyp:hg); [absolute integrability of `h` under `μ`](hyp:hh), [The exact identity `(t • μ.withDensityᵥ fun x => a * g x + b * h x) = (t * a) • μ.withDensityᵥ g + (t * b) • μ.withDensityᵥ h` holds](goal). -/
lemma combined_signed_identity {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (g h : Ω → ℝ) (hg : Integrable g μ) (hh : Integrable h μ) (a b t : ℝ) :
    t • μ.withDensityᵥ (fun x => a*g x+b*h x) =
      (t*a) • μ.withDensityᵥ g+(t*b) • μ.withDensityᵥ h := by
  change t • μ.withDensityᵥ ((fun x => a*g x)+(fun x => b*h x)) = _
  rw [withDensityᵥ_add (hg.const_mul a) (hh.const_mul b),density_scale,density_scale,smul_add,smul_smul,smul_smul]
/-- Assume [`d` has measurable integrable component densities and finite total signed-direction size for `((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK`](hyp:hd); [`e` has measurable integrable component densities and finite total signed-direction size for `((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK`](hyp:he); [`eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW)` is at most `1` and `eLpNorm d.2 ⊤ (μ₁.prod μ₂)` is at most `1`](hyp:hnd); [`eLpNorm e.1 ⊤ ((μ₁.prod μ₂).prod μW)` is at most `1` and `eLpNorm e.2 ⊤ (μ₁.prod μ₂)` is at most `1`](hyp:hne); [each allowed pair of times has probability laws realizing the signed affine sums with admissible literal densities (`PresentedRectangle μ₁ μ₂ μW M model P Q p q d e ct ct`)](hyp:hrect); [`|s|` is at most `ct`](hyp:hs); [`|t|` is at most `ct`](hyp:ht); [`|s|+|t|` is at most `r`](hyp:hbudget). Then [There are probability laws realizing both signed two-direction shifts whose literal two-parameter densities form a regular base](goal). -/
lemma rectangle_regular_base
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d e : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (he : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e)
    (hnd : eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧ eLpNorm d.2 ⊤ (μ₁.prod μ₂) ≤ 1)
    (hne : eLpNorm e.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧ eLpNorm e.2 ⊤ (μ₁.prod μ₂) ≤ 1)
    (r ct : ℝ) (hrect : PresentedRectangle μ₁ μ₂ μW M model P Q p q d e ct ct)
    (s t : ℝ) (hs : |s| ≤ ct) (ht : |t| ≤ ct) (hbudget : |s|+|t| ≤ r) :
    ∃ R : ProbabilityMeasure ((Z₁ × Z₂) × W), ∃ S : ProbabilityMeasure (Z₁ × Z₂),
      (R : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure+
        s • (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)+t • (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) ∧
      (S : Measure _).toSignedMeasure = (Q : Measure _).toSignedMeasure+
        s • ((μ₁.prod μ₂).withDensityᵥ d.2)+t • ((μ₁.prod μ₂).withDensityᵥ e.2) ∧
      RegularBase μ₁ μ₂ μW M model p q r R S
        (Definitions.twoParameterDensity p d.1 e.1 s t) (Definitions.twoParameterDensity q d.2 e.2 s t) := by
  obtain ⟨R,S,hR,hS,hAd⟩ := hrect s t hs ht
  exact ⟨R,S,hR,hS,hAd,
    (two_parameter_distance _ p d.1 e.1 hd.1 he.1 hnd.1 hne.1 s t).trans (ENNReal.ofReal_le_ofReal hbudget),
    (two_parameter_distance _ q d.2 e.2 hd.2.2.1 he.2.2.1 hnd.2 hne.2 s t).trans (ENNReal.ofReal_le_ofReal hbudget)⟩
/-- Assume [`d` has measurable integrable component densities and finite total signed-direction size for `((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK`](hyp:hd); [`e` has measurable integrable component densities and finite total signed-direction size for `((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK`](hyp:he); [`eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW)` is at most `1` and `eLpNorm d.2 ⊤ (μ₁.prod μ₂)` is at most `1`](hyp:hnd); [`eLpNorm e.1 ⊤ ((μ₁.prod μ₂).prod μW)` is at most `1` and `eLpNorm e.2 ⊤ (μ₁.prod μ₂)` is at most `1`](hyp:hne); [`a` is nonnegative](hyp:ha); [`a` is at most `a₀`](hyp:haa); [`4*a₀` is at most `r`](hyp:hr); [`4*a₀` is at most `ct`](hyp:hct); [each allowed pair of times has probability laws realizing the signed affine sums with admissible literal densities (`PresentedRectangle μ₁ μ₂ μW M model P Q p q d e ct ct`)](hyp:hrect); [`(R : Measure _).toSignedMeasure` equals `(P : Measure _).toSignedMeasure+a • (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)`](hyp:hR); [`(S : Measure _).toSignedMeasure` equals `(Q : Measure _).toSignedMeasure+a • ((μ₁.prod μ₂).withDensityᵥ d.2)`](hyp:hS). Then [The coordinate path through the shifted base is a regular segment with cap `2 * a₀`](goal). -/
lemma coordinate_regular_segment
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d e : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (he : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e)
    (hnd : eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧ eLpNorm d.2 ⊤ (μ₁.prod μ₂) ≤ 1)
    (hne : eLpNorm e.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧ eLpNorm e.2 ⊤ (μ₁.prod μ₂) ≤ 1)
    (r ct a₀ a : ℝ) (ha : 0 ≤ a) (haa : a ≤ a₀) (hr : 4*a₀ ≤ r) (hct : 4*a₀ ≤ ct)
    (hrect : PresentedRectangle μ₁ μ₂ μW M model P Q p q d e ct ct)
    (R : ProbabilityMeasure ((Z₁ × Z₂) × W)) (S : ProbabilityMeasure (Z₁ × Z₂))
    (hR : (R : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure+a • (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1))
    (hS : (S : Measure _).toSignedMeasure = (Q : Measure _).toSignedMeasure+a • ((μ₁.prod μ₂).withDensityᵥ d.2)) :
    RegularSegment μ₁ μ₂ μW M model p q r R S
      (Definitions.affineDensity p d.1 a) (Definitions.affineDensity q d.2 a) e (2*a₀) := by
  intro t ht
  have hs : |a| ≤ ct := by rw [abs_of_nonneg ha]; linarith
  have htct : |t| ≤ ct := by linarith
  have hbudget : |a|+|t| ≤ r := by rw [abs_of_nonneg ha]; linarith
  obtain ⟨R',S',hR',hS',hBase⟩ := rectangle_regular_base μ₁ μ₂ μW normG normK M model P Q p q d e hd he hnd hne r ct hrect a t hs htct hbudget
  refine ⟨R',S',?_,?_,?_⟩
  · simpa only [hR] using hR'
  · simpa only [hS] using hS'
  · have hpEq : Definitions.affineDensity (Definitions.affineDensity p d.1 a) e.1 t =
        Definitions.twoParameterDensity p d.1 e.1 a t := by funext x; rfl
    have hqEq : Definitions.affineDensity (Definitions.affineDensity q d.2 a) e.2 t =
        Definitions.twoParameterDensity q d.2 e.2 a t := by funext x; rfl
    rw [hpEq,hqEq]
    exact hBase
/-- Assume [nonnegativity of `a`](hyp:ha); [admissibility of the one-direction regularity segment (`RegularSegment μ₁ μ₂ μW M model phat qhat r P Q p q d a`)](hyp:hseg). Then [The center of an admissible regular segment is a regular base](goal).

In notation: `RegularBase μ₁ μ₂ μW M model phat qhat r P Q p q`. -/
lemma regular_base_of_segment
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (phat p : (Z₁ × Z₂) × W → ℝ) (qhat q : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (r a : ℝ) (ha : 0 ≤ a)
    (hseg : RegularSegment μ₁ μ₂ μW M model phat qhat r P Q p q d a) :
    RegularBase μ₁ μ₂ μW M model phat qhat r P Q p q := by
  obtain ⟨R,S,hR,hS,hBase⟩ := hseg 0 (by simpa using ha)
  have hRP : R=P := probability_eq_of_signed _ _ (by simpa only [zero_smul,add_zero] using hR)
  have hSQ : S=Q := probability_eq_of_signed _ _ (by simpa only [zero_smul,add_zero] using hS)
  rw [hRP,hSQ] at hBase
  have hpEq : Definitions.affineDensity p d.1 0 = p := by funext x; simp [Definitions.affineDensity]
  have hqEq : Definitions.affineDensity q d.2 0 = q := by funext x; simp [Definitions.affineDensity]
  rw [hpEq,hqEq] at hBase
  exact hBase
/-- With [actual probability-law pairs realizing the signed affine sums and admissible literal two-direction density presentations throughout the specified closed rectangle for `μ₁ μ₂ μW M model P Q p q d e r r`](hyp:hrect), [The conclusion gives actual probability-law pairs realizing the signed affine sums and admissible literal two-direction density presentations throughout the specified closed rectangle for `μ₁ μ₂ μW M model P Q p q e d r r`](goal). -/
lemma presented_rectangle_swap
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d e : RawDirection (Z₁ × Z₂) W) (r : ℝ)
    (hrect : PresentedRectangle μ₁ μ₂ μW M model P Q p q d e r r) :
    PresentedRectangle μ₁ μ₂ μW M model P Q p q e d r r := by
  intro s t hs ht
  obtain ⟨R,S,hR,hS,hAd⟩ := hrect t s ht hs
  refine ⟨R,S,?_,?_,?_⟩
  · simpa only [add_comm,add_left_comm,add_assoc] using hR
  · simpa only [add_comm,add_left_comm,add_assoc] using hS
  · have hp : Definitions.twoParameterDensity p e.1 d.1 s t = Definitions.twoParameterDensity p d.1 e.1 t s := by
      funext x; dsimp only [Definitions.twoParameterDensity]; ring
    have hq : Definitions.twoParameterDensity q e.2 d.2 s t = Definitions.twoParameterDensity q d.2 e.2 t s := by
      funext x; dsimp only [Definitions.twoParameterDensity]; ring
    rw [hp,hq]
    exact hAd
/-- Assume [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d`)](hyp:hd); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e`)](hyp:he); [the numerical bounds `eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧ eLpNorm d.2 ⊤ (μ₁.prod μ₂) ≤ 1`](hyp:hnd); [the numerical bounds `eLpNorm e.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧ eLpNorm e.2 ⊤ (μ₁.prod μ₂) ≤ 1`](hyp:hne); [the numerical bounds `rawDirectionNorm μ₁ μ₂ μW normG normK d ≤ 1`](hyp:hnormd); [the numerical bounds `rawDirectionNorm μ₁ μ₂ μW normG normK e ≤ 1`](hyp:hnorme); [positivity of `a₀`](hyp:ha₀); [nonnegativity of `a`](hyp:ha); [nonnegativity of `b`](hyp:hb); [the numerical bounds `a ≤ a₀`](hyp:haa); [the numerical bounds `b ≤ a₀`](hyp:hba); [the numerical bounds `4 * a₀ ≤ r`](hyp:hr); [the numerical bounds `4 * a₀ ≤ ct`](hyp:hct); [existence of probability endpoints realizing every raw affine density in the parameter rectangle (`PresentedRectangle μ₁ μ₂ μW M model P Q p q d e ct ct`)](hyp:hrect). Then [The anchor is a regular base, actual affine probability endpoints exist, and the first path and the second path rebased at its endpoint satisfy the required feasible-path domains](goal).

In notation: `RegularBase μ₁ μ₂ μW M model p q r P Q p q ∧ ∃ R S, (↑R).toSignedMeasure = (↑P).toSignedMeasure + a • ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1 ∧ (↑S).toSignedMeasure = (↑Q).toSignedMeasure + a • (μ₁.prod μ₂).withDensityᵥ d.2 ∧ RegularBase μ₁ μ₂ μW M model p q r R S (Definitions.affineDensity p d.1 a) (Definitions.affineDensity q d.2 a) ∧ Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M model p q normG normK r ct P Q p q d (2 * a₀) a ∧ Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M model p q normG normK r ct R S (Definitions.affineDensity p d.1 a) (Definitions.affineDensity q d.2 a) e (2 * a₀) b`. -/
lemma two_coordinate_domains
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d e : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (he : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e)
    (hnd : eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧ eLpNorm d.2 ⊤ (μ₁.prod μ₂) ≤ 1)
    (hne : eLpNorm e.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧ eLpNorm e.2 ⊤ (μ₁.prod μ₂) ≤ 1)
    (hnormd : rawDirectionNorm μ₁ μ₂ μW normG normK d ≤ 1)
    (hnorme : rawDirectionNorm μ₁ μ₂ μW normG normK e ≤ 1)
    (r ct a₀ a b : ℝ) (ha₀ : 0 < a₀) (ha : 0 ≤ a) (hb : 0 ≤ b) (haa : a ≤ a₀) (hba : b ≤ a₀)
    (hr : 4*a₀ ≤ r) (hct : 4*a₀ ≤ ct)
    (hrect : PresentedRectangle μ₁ μ₂ μW M model P Q p q d e ct ct) :
    RegularBase μ₁ μ₂ μW M model p q r P Q p q ∧
    ∃ R : ProbabilityMeasure ((Z₁ × Z₂) × W), ∃ S : ProbabilityMeasure (Z₁ × Z₂),
      (R : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure+a • (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) ∧
      (S : Measure _).toSignedMeasure = (Q : Measure _).toSignedMeasure+a • ((μ₁.prod μ₂).withDensityᵥ d.2) ∧
      RegularBase μ₁ μ₂ μW M model p q r R S (Definitions.affineDensity p d.1 a) (Definitions.affineDensity q d.2 a) ∧
      Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M model p q normG normK r ct P Q p q d (2*a₀) a ∧
      Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M model p q normG normK r ct R S
        (Definitions.affineDensity p d.1 a) (Definitions.affineDensity q d.2 a) e (2*a₀) b := by
  have hlen : 0 < 2*a₀ := by positivity
  have hSwap := presented_rectangle_swap μ₁ μ₂ μW M model P Q p q d e ct hrect
  have hSeg₀ := coordinate_regular_segment μ₁ μ₂ μW normG normK M model P Q p q e d he hd hne hnd r ct a₀ 0
    (by norm_num) ha₀.le hr hct hSwap P Q (by simp) (by simp)
  have hp0 : Definitions.affineDensity p e.1 0 = p := by funext x; simp [Definitions.affineDensity]
  have hq0 : Definitions.affineDensity q e.2 0 = q := by funext x; simp [Definitions.affineDensity]
  rw [hp0,hq0] at hSeg₀
  have hBase₀ := regular_base_of_segment μ₁ μ₂ μW M model P Q p p q q d r (2*a₀) hlen.le hSeg₀
  have hs : |a| ≤ ct := by rw [abs_of_nonneg ha]; linarith
  have ht0 : |(0 : ℝ)| ≤ ct := by rw [abs_zero]; linarith
  obtain ⟨R,S,hR,hS,_hAd⟩ := hrect a 0 hs ht0
  simp only [zero_smul,add_zero] at hR hS
  have hSeg₁ := coordinate_regular_segment μ₁ μ₂ μW normG normK M model P Q p q d e hd he hnd hne r ct a₀ a ha haa hr hct hrect R S hR hS
  have hBase₁ := regular_base_of_segment μ₁ μ₂ μW M model R S p (Definitions.affineDensity p d.1 a)
    q (Definitions.affineDensity q d.2 a) e r (2*a₀) hlen.le hSeg₁
  have hDom₀ : Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M model p q normG normK r ct P Q p q d (2*a₀) a := by
    refine ⟨⟨hd,2*a₀,hlen,hSeg₀⟩,hSeg₀,?_,?_⟩
    · rw [abs_of_nonneg ha]; linarith
    · rw [abs_of_nonneg ha]
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hnormd)]
  have hDom₁ : Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M model p q normG normK r ct R S
      (Definitions.affineDensity p d.1 a) (Definitions.affineDensity q d.2 a) e (2*a₀) b := by
    refine ⟨⟨he,2*a₀,hlen,hSeg₁⟩,hSeg₁,?_,?_⟩
    · rw [abs_of_nonneg hb]; linarith
    · rw [abs_of_nonneg hb]
      nlinarith [mul_nonneg hb (sub_nonneg.mpr hnorme)]
  exact ⟨hBase₀,R,S,hR,hS,hBase₁,hDom₀,hDom₁⟩

/-- Assume [membership or inclusion `(P,Q) ∈ feasibleModel μ₁ μ₂ μW M p q coupling`](hyp:hmem). Then [A member of the feasible model has an admissible selected raw presentation](goal).

The conclusion in notation is `Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q (p P) (q Q)`. -/
lemma feasibleModel_selected_admissible
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) [SigmaFinite μ₁] [SigmaFinite μ₂]
    (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (hmem : (P,Q) ∈ feasibleModel μ₁ μ₂ μW M p q coupling) :
    Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q (p P) (q Q) := by
  have hMember := hmem
  obtain ⟨hp,hq,hPair,_hCoupling⟩ := hmem
  have hqI := DensityPresentationComponents.represented_density_integrable (μ₁.prod μ₂) Q (q Q) hq
  refine ⟨hMember,hp,hq,?_⟩
  filter_upwards [hPair.training.2,hqI.prod_right_ae] with z hz hqz
  exact ⟨hz.2,hz.1,hqz⟩
/-- With [selected versions of the global and fibre L2 nuisance classes at every admissible raw presentation and measurability at statistical density choices for `μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) γClass αClass Γγ Γα valueγ valueα p q`](hyp:hOwner); [membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q pRaw qRaw`](hyp:hRaw), [Both statistically selected nuisances are measurable; both nuisances computed from the admissible raw presentation are almost-everywhere strongly measurable under the product reference and agree almost everywhere with their statistically selected versions](goal). -/
lemma actual_nuisance_versions
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) [SigmaFinite μ₁] [SigmaFinite μ₂]
    (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hOwner : Assumptions.BkOwner1 μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling)
      γClass αClass Γγ Γα valueγ valueα p q)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (pRaw : (Z₁ × Z₂) × W → ℝ) (qRaw : Z₁ × Z₂ → ℝ)
    (hRaw : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q pRaw qRaw) :
    Measurable (Definitions.selectedGamma valueγ (p P)) ∧
    Measurable (Definitions.selectedAlpha valueα (p P) (q Q)) ∧
    AEStronglyMeasurable (Definitions.selectedGamma valueγ pRaw) (μ₁.prod μ₂) ∧
    AEStronglyMeasurable (Definitions.selectedAlpha valueα pRaw qRaw) (μ₁.prod μ₂) ∧
    Definitions.selectedGamma valueγ pRaw =ᵐ[μ₁.prod μ₂] Definitions.selectedGamma valueγ (p P) ∧
    Definitions.selectedAlpha valueα pRaw qRaw =ᵐ[μ₁.prod μ₂] Definitions.selectedAlpha valueα (p P) (q Q) := by
  have hSel := feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling P Q hRaw.1
  obtain ⟨hgR,haR,_⟩ := hOwner P Q pRaw qRaw hRaw
  obtain ⟨hgS,haS,_⟩ := hOwner P Q (p P) (q Q) hSel
  have hMeas := hOwner.selected_measurable P Q hSel
  exact ⟨hMeas.1,hMeas.2,hgR.1,haR.1,
    selectedVersions_ae_eq (γClass P) _ _ hgR hgS,
    selectedVersions_ae_eq (αClass P Q) _ _ haR haS⟩
/-- Assume [selected global and fibre L2 versions for every admissible raw presentation, and measurability at the statistical density choices (`Assumptions.BkOwner1 μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) γClass αClass Γγ Γα valueγ valueα p q`)](hyp:hOwner), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q pRaw qRaw`)](hyp:hRaw), and [measurability of `γhat`](hyp:hγhat), and [measurability of `αhat`](hyp:hαhat), and [the scalar inputs `εγ, εα`](hyp:εγ,εα), and [absolute continuity `(trainingMarginal P : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂`](hyp:hAC), and [the quantitative bound `eLpNorm (fun z => γhat z-Definitions.selectedGamma valueγ pRaw z) 2 (trainingMarginal P : Measure (Z₁ × Z₂)) ≤ (εγ : ℝ≥0∞)`](hyp:hγ), and [the quantitative bound `eLpNorm (fun z => αhat z-Definitions.selectedAlpha valueα pRaw qRaw z) 2 (trainingMarginal P : Measure (Z₁ × Z₂)) ≤ (εα : ℝ≥0∞)`](hyp:hα). Then [The specified raw nuisance error bounds place the candidate law pair in the fitted uncertainty class](goal).

The conclusion in notation is `(P, Q) ∈ fittedUncertaintyClass (feasibleModel μ₁ μ₂ μW M p q coupling) (fun R => Definitions.selectedGamma valueγ (p R)) (fun R S => Definitions.selectedAlpha valueα (p R) (q S)) γhat αhat εγ εα`. -/
lemma fitted_membership_of_raw_errors
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) [SigmaFinite μ₁] [SigmaFinite μ₂]
    (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hOwner : Assumptions.BkOwner1 μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling)
      γClass αClass Γγ Γα valueγ valueα p q)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (pRaw : (Z₁ × Z₂) × W → ℝ) (qRaw : Z₁ × Z₂ → ℝ)
    (hRaw : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q pRaw qRaw)
    (γhat αhat : Z₁ × Z₂ → ℝ) (hγhat : Measurable γhat) (hαhat : Measurable αhat)
    (εγ εα : ℝ≥0) (hAC : (trainingMarginal P : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂)
    (hγ : eLpNorm (fun z => γhat z-Definitions.selectedGamma valueγ pRaw z) 2
      (trainingMarginal P : Measure (Z₁ × Z₂)) ≤ (εγ : ℝ≥0∞))
    (hα : eLpNorm (fun z => αhat z-Definitions.selectedAlpha valueα pRaw qRaw z) 2
      (trainingMarginal P : Measure (Z₁ × Z₂)) ≤ (εα : ℝ≥0∞)) :
    (P,Q) ∈ fittedUncertaintyClass (feasibleModel μ₁ μ₂ μW M p q coupling)
      (fun R => Definitions.selectedGamma valueγ (p R))
      (fun R S => Definitions.selectedAlpha valueα (p R) (q S)) γhat αhat εγ εα := by
  have hv := actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα hOwner P Q pRaw qRaw hRaw
  refine ⟨hRaw.1,hγhat,hαhat,hv.1,hv.2.1,?_,?_⟩
  · change eLpNorm (fun z => γhat z-Definitions.selectedGamma valueγ (p P) z) 2
      (trainingMarginal P : Measure (Z₁ × Z₂)) ≤ (εγ : ℝ≥0∞)
    have heq : (fun z => γhat z-Definitions.selectedGamma valueγ (p P) z) =ᵐ[(trainingMarginal P : Measure (Z₁ × Z₂))]
        (fun z => γhat z-Definitions.selectedGamma valueγ pRaw z) := by
      filter_upwards [hv.2.2.2.2.1.filter_mono hAC.ae_le] with z hz
      rw [hz]
    rw [eLpNorm_congr_ae heq]
    exact hγ
  · change eLpNorm (fun z => αhat z-Definitions.selectedAlpha valueα (p P) (q Q) z) 2
      (trainingMarginal P : Measure (Z₁ × Z₂)) ≤ (εα : ℝ≥0∞)
    have heq : (fun z => αhat z-Definitions.selectedAlpha valueα (p P) (q Q) z) =ᵐ[(trainingMarginal P : Measure (Z₁ × Z₂))]
        (fun z => αhat z-Definitions.selectedAlpha valueα pRaw qRaw z) := by
      filter_upwards [hv.2.2.2.2.2.filter_mono hAC.ae_le] with z hz
      rw [hz]
    rw [eLpNorm_congr_ae heq]
    exact hα

/-- Assume [`g₀` is almost everywhere strongly measurable under `(R : Measure Ω)`](hyp:hg₀); [`g₁` is almost everywhere strongly measurable under `(R : Measure Ω)`](hyp:hg₁); [`a₀` is almost everywhere strongly measurable under `(R : Measure Ω)`](hyp:ha₀); [`a₁` is almost everywhere strongly measurable under `(R : Measure Ω)`](hyp:ha₁); [`Dg` is almost everywhere strongly measurable under `(R : Measure Ω)`](hyp:hDg); [`Da` is almost everywhere strongly measurable under `(R : Measure Ω)`](hyp:hDa); [`L₁` is nonnegative](hyp:hL₁); [`L₂` is nonnegative](hyp:hL₂); [`n` is nonnegative and `n` is at most `1`](hyp:hn); [`eLpNorm Dg ⊤ (R : Measure Ω)+eLpNorm Da ⊤ (R : Measure Ω)` is at most `ENNReal.ofReal (L₁*n)`](hyp:hD); [`eLpNorm (fun x => g₁ x-g₀ x-t*Dg x) 2 (R : Measure Ω)+ eLpNorm (fun x => a₁ x-a₀ x-t*Da x) 2 (R : Measure Ω)` is at most `ENNReal.ofReal (L₂*t^2*n^2)`](hyp:hRem). Then [Both nuisance L2 errors under `R` are at most `ENNReal.ofReal (L₁ * |t| + L₂ * t ^ 2)`](goal). -/
lemma paired_unit_step_error {Ω : Type*} [MeasurableSpace Ω]
    (R : ProbabilityMeasure Ω) (g₀ g₁ a₀ a₁ Dg Da : Ω → ℝ)
    (hg₀ : AEStronglyMeasurable g₀ (R : Measure Ω)) (hg₁ : AEStronglyMeasurable g₁ (R : Measure Ω))
    (ha₀ : AEStronglyMeasurable a₀ (R : Measure Ω)) (ha₁ : AEStronglyMeasurable a₁ (R : Measure Ω))
    (hDg : AEStronglyMeasurable Dg (R : Measure Ω)) (hDa : AEStronglyMeasurable Da (R : Measure Ω))
    (t L₁ L₂ n : ℝ) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hn : 0 ≤ n ∧ n ≤ 1)
    (hD : eLpNorm Dg ⊤ (R : Measure Ω)+eLpNorm Da ⊤ (R : Measure Ω) ≤ ENNReal.ofReal (L₁*n))
    (hRem : eLpNorm (fun x => g₁ x-g₀ x-t*Dg x) 2 (R : Measure Ω)+
      eLpNorm (fun x => a₁ x-a₀ x-t*Da x) 2 (R : Measure Ω) ≤ ENNReal.ofReal (L₂*t^2*n^2)) :
    eLpNorm (fun x => g₁ x-g₀ x) 2 (R : Measure Ω) ≤ ENNReal.ofReal (L₁*|t|+L₂*t^2) ∧
    eLpNorm (fun x => a₁ x-a₀ x) 2 (R : Measure Ω) ≤ ENNReal.ofReal (L₁*|t|+L₂*t^2) := by
  have hN : L₁*n ≤ L₁ := by nlinarith
  have hn2 : n^2 ≤ 1 := by nlinarith [sq_nonneg n]
  have hV : L₂*t^2*n^2 ≤ L₂*t^2 := by
    nlinarith [mul_nonneg (mul_nonneg hL₂ (sq_nonneg t)) (sub_nonneg.mpr hn2)]
  have hDG : eLpNorm Dg ⊤ (R : Measure Ω) ≤ ENNReal.ofReal L₁ :=
    (le_add_right le_rfl).trans (hD.trans (ENNReal.ofReal_le_ofReal hN))
  have hDA : eLpNorm Da ⊤ (R : Measure Ω) ≤ ENNReal.ofReal L₁ :=
    (le_add_left le_rfl).trans (hD.trans (ENNReal.ofReal_le_ofReal hN))
  have hRG : eLpNorm (fun x => g₁ x-g₀ x-t*Dg x) 2 (R : Measure Ω) ≤ ENNReal.ofReal (L₂*t^2) :=
    (le_add_right le_rfl).trans (hRem.trans (ENNReal.ofReal_le_ofReal hV))
  have hRA : eLpNorm (fun x => a₁ x-a₀ x-t*Da x) 2 (R : Measure Ω) ≤ ENNReal.ofReal (L₂*t^2) :=
    (le_add_left le_rfl).trans (hRem.trans (ENNReal.ofReal_le_ofReal hV))
  constructor
  · simpa only [add_comm,mul_comm] using one_step_error R g₀ g₁ Dg hg₀ hg₁ hDg t L₁ (L₂*t^2) hL₁ (mul_nonneg hL₂ (sq_nonneg t)) hDG hRG
  · simpa only [add_comm,mul_comm] using one_step_error R a₀ a₁ Da ha₀ ha₁ hDa t L₁ (L₂*t^2) hL₁ (mul_nonneg hL₂ (sq_nonneg t)) hDA hRA
/-- With [almost-everywhere strong measurability of `f₀` under `μ`](hyp:h₀); [almost-everywhere strong measurability of `f₁` under `μ`](hyp:h₁); [almost-everywhere strong measurability of `f₂` under `μ`](hyp:h₂); [nonnegativity of `A`](hyp:hA); [nonnegativity of `B`](hyp:hB); [the bound `eLpNorm (fun x => f₁ x - f₀ x) 2 μ ≤ ENNReal.ofReal A`](hyp:h01); [the bound `eLpNorm (fun x => f₂ x - f₁ x) 2 μ ≤ ENNReal.ofReal B`](hyp:h12), [The bound `eLpNorm (fun x => f₂ x - f₀ x) 2 μ ≤ ENNReal.ofReal (A + B)` holds](goal). -/
lemma two_step_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f₀ f₁ f₂ : Ω → ℝ)
    (h₀ : AEStronglyMeasurable f₀ μ) (h₁ : AEStronglyMeasurable f₁ μ) (h₂ : AEStronglyMeasurable f₂ μ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h01 : eLpNorm (fun x => f₁ x-f₀ x) 2 μ ≤ ENNReal.ofReal A)
    (h12 : eLpNorm (fun x => f₂ x-f₁ x) 2 μ ≤ ENNReal.ofReal B) :
    eLpNorm (fun x => f₂ x-f₀ x) 2 μ ≤ ENNReal.ofReal (A+B) := by
  have heq : (fun x => f₂ x-f₀ x) = (fun x => f₂ x-f₁ x)+(fun x => f₁ x-f₀ x) := by
    funext x; simp only [Pi.add_apply]; ring
  rw [heq]
  apply (eLpNorm_add_le (h₂.sub h₁) (h₁.sub h₀) (by norm_num)).trans
  exact (add_le_add h12 h01).trans_eq (by rw [← ENNReal.ofReal_add hB hA,add_comm])

omit [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W] in
/-- Assume [the numerical bounds `|c| ≤ 1`](hyp:hc); [the quantified bounds `∀ (x : Z₁), |ψ x| ≤ 1`](hyp:hψ); [the numerical bounds `|a| ≤ ct`](hyp:ha); [the quantified bounds `∀ (t : ℝ), |t| ≤ ct → ∀ (z : Z₁ × Z₂), rawGamma valueγ (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z = rawGamma valueγ p q z`](hyp:hInv). Then [The scaled and modulated density path preserves the regression nuisance at the indicated point](goal).

In notation: `rawGamma valueγ (Definitions.affineDensity p (modulateRaw ψ (scaleRaw c d)).1 a) (Definitions.affineDensity q (modulateRaw ψ (scaleRaw c d)).2 a) z = rawGamma valueγ p q z`. -/
lemma scaled_bump_gamma_invariant
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (ψ : Z₁ → ℝ) (c a ct : ℝ)
    (hc : |c| ≤ 1) (hψ : ∀ x, |ψ x| ≤ 1) (ha : |a| ≤ ct)
    (hInv : ∀ t : ℝ, |t| ≤ ct → ∀ z,
      rawGamma valueγ (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z = rawGamma valueγ p q z) :
    ∀ z, rawGamma valueγ
      (Definitions.affineDensity p (modulateRaw ψ (scaleRaw c d)).1 a)
      (Definitions.affineDensity q (modulateRaw ψ (scaleRaw c d)).2 a) z = rawGamma valueγ p q z := by
  intro z
  have ht : |a*ψ z.1*c| ≤ ct := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ |a| *1*1 := by gcongr; exact hψ z.1
      _ ≤ ct := by simpa only [mul_one] using ha
  have hp : rawGamma valueγ (Definitions.affineDensity p (modulateRaw ψ (scaleRaw c d)).1 a)
      (Definitions.affineDensity q (modulateRaw ψ (scaleRaw c d)).2 a) z =
      rawGamma valueγ (Definitions.affineDensity p d.1 (a*ψ z.1*c))
        (Definitions.affineDensity q d.2 (a*ψ z.1*c)) z := by
    apply congrArg (fun f : Z₂ × W → ℝ => valueγ z.1 f z.2)
    funext zw
    dsimp only [Definitions.affineDensity,modulateRaw,scaleRaw]
    ring
  exact hp.trans (hInv _ ht z)
/-- Assume [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [for every `x`, `|ψ x|` is at most `1`](hyp:hψ); [`|a|` is at most `ct`](hyp:ha); [for every `t : ℝ`, `|t|` is at most `ct` implies for every `z`, `rawGamma valueγ (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z` equals `rawGamma valueγ p q z`](hyp:hInv). Then [The raw regression remains pointwise unchanged along the affine path of the normalized paired-bump direction](goal). -/
lemma normalized_bump_gamma_invariant
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (ψ : Z₁ → ℝ) (a ct : ℝ)
    (hψ : ∀ x, |ψ x| ≤ 1) (ha : |a| ≤ ct)
    (hInv : ∀ t : ℝ, |t| ≤ ct → ∀ z,
      rawGamma valueγ (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z = rawGamma valueγ p q z) :
    ∀ z, rawGamma valueγ
      (Definitions.affineDensity p (modulateRaw ψ (normalizedRawDirection μ₁ μ₂ μW normG normK d)).1 a)
      (Definitions.affineDensity q (modulateRaw ψ (normalizedRawDirection μ₁ μ₂ μW normG normK d)).2 a) z = rawGamma valueγ p q z := by
  have hc := Case1FeasibilityComponents.normalization_factor μ₁ μ₂ μW normG normK d
  exact scaled_bump_gamma_invariant p q valueγ d ψ _ a ct (by simpa only [abs_of_pos hc.1] using hc.2) hψ ha hInv

end Papers.GeneralFunctional.Case1FeasibilityComponents
