module
public import Papers.GeneralFunctional.Case1FeasibilityComponents
@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.CertifiedNormalizationComponents

/-- For [training-coordinate references](hyp:μ₁,μ₂) and an [outcome reference](hyp:μW), take [training and target direction-size functions](hyp:normG,normK) with [their respective norm laws](hyp:hG,hK), and a [raw direction](hyp:d) with [finite measurable integrable components](hyp:hd). Fix [the neighborhood, density, regularity, modulation and two-step radii](hyp:r,b₀,ct,rmod,rtwo) with [their positive values](hyp:hr,hb₀,hct,hmod,htwo), and [variation coefficients](hyp:L₁,L₂) with [nonnegative values](hyp:hL₁,hL₂). [The certified tuple](goal) retains the original normalized direction, common cap and scale constant. It proves finite size and joint norm at most one, a positive cap below all six prescribed bounds, and the exact positive constant 8*(L₁+L₂+1). Norm homogeneity is used through existing normalization proofs. Path feasibility, invariance and curvature use the existing path assumptions and proofs. -/
noncomputable def CertifiedNormalizedDirectionsAndScales {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (r b₀ ct rmod rtwo L₁ L₂ : ℝ)
    (hr : 0 < r) (hb₀ : 0 < b₀) (hct : 0 < ct)
    (hmod : 0 < rmod) (htwo : 0 < rtwo)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) :
    {out : RawDirection (Z₁ × Z₂) W × ℝ × ℝ //
      FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK out.1 ∧
      rawDirectionNorm μ₁ μ₂ μW normG normK out.1 ≤ 1 ∧
      normG (((μ₁.prod μ₂).prod μW).withDensityᵥ out.1.1) +
        normK ((μ₁.prod μ₂).withDensityᵥ out.1.2) ≤ 1 ∧
      0 < out.2.1 ∧ out.2.1 ≤ 1 ∧ out.2.1 ≤ r / 4 ∧
      out.2.1 ≤ b₀ / 4 ∧ out.2.1 ≤ ct / 4 ∧
      out.2.1 ≤ rmod ∧ out.2.1 ≤ rtwo ∧
      out.2.2 = 8 * (L₁ + L₂ + 1) ∧ 0 < out.2.2} := by
  refine ⟨Definitions.NormalizedDirectionsAndScales μ₁ μ₂ μW normG normK d hd r b₀ ct rmod rtwo L₁ L₂, ?_⟩
  change FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK
      (normalizedRawDirection μ₁ μ₂ μW normG normK d) ∧ _
  refine ⟨Case1FeasibilityComponents.normalized_finite μ₁ μ₂ μW normG normK hG hK d hd,
    Case1FeasibilityComponents.normalized_raw_norm_le_one μ₁ μ₂ μW normG normK hG hK d,
    Case1FeasibilityComponents.normalized_sum_le_one μ₁ μ₂ μW normG normK hG hK d hd, ?_⟩
  dsimp only [Definitions.NormalizedDirectionsAndScales]
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_, ?_, rfl, by positivity⟩
  all_goals simp only [min_le_iff]; first | exact Or.inl (le_refl _) | aesop

/-- For [coordinate and outcome references](hyp:μ₁,μ₂,μW), [direction-size functions](hyp:normG,normK) with [their norm laws](hyp:hG,hK), and a [finite raw direction](hyp:d,hd), fix [the five radii](hyp:r,b₀,ct,rmod,rtwo), [their positivity certificates](hyp:hr,hb₀,hct,hmod,htwo), and [two variation coefficients](hyp:L₁,L₂) with [nonnegative values](hyp:hL₁,hL₂). [The underlying certified value equals the entire original normalization tuple](goal). Equality preserves the direction, common cap and scale constant together; the old constructor remains available. -/
lemma certified_value_eq_legacy {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (r b₀ ct rmod rtwo L₁ L₂ : ℝ)
    (hr : 0 < r) (hb₀ : 0 < b₀) (hct : 0 < ct)
    (hmod : 0 < rmod) (htwo : 0 < rtwo)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) :
    (CertifiedNormalizedDirectionsAndScales μ₁ μ₂ μW normG normK hG hK d hd r b₀ ct rmod rtwo L₁ L₂ hr hb₀ hct hmod htwo hL₁ hL₂).val =
      Definitions.NormalizedDirectionsAndScales μ₁ μ₂ μW normG normK d hd r b₀ ct rmod rtwo L₁ L₂ := rfl

end Papers.GeneralFunctional.CertifiedNormalizationComponents
#print axioms Papers.GeneralFunctional.CertifiedNormalizationComponents.CertifiedNormalizedDirectionsAndScales
#print axioms Papers.GeneralFunctional.CertifiedNormalizationComponents.certified_value_eq_legacy



section LateF4NormalizationChoice
open MeasureTheory
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.LateF4ChoiceRepair

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- For [the product reference measures](hyp:μ₁,μ₂,μW), [actual training and target size functions](hyp:normG,normK), [the source radius and regularity parameters](hyp:r,b₀,ct,rmod,rtwo,L₁,L₂), and [a selected direction, cap and scale-constant tuple](hyp:out), [the listed numerical normalization conditions hold without prescribing a unique scaling algorithm or a unique cap](goal). -/
def NormalizationBounds
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (r b₀ ct rmod rtwo L₁ L₂ : ℝ)
    (out : RawDirection (Z₁ × Z₂) W × ℝ × ℝ) : Prop :=
  FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK out.1 ∧
  rawDirectionNorm μ₁ μ₂ μW normG normK out.1 ≤ 1 ∧
  normG (((μ₁.prod μ₂).prod μW).withDensityᵥ out.1.1) +
    normK ((μ₁.prod μ₂).withDensityᵥ out.1.2) ≤ 1 ∧
  0 < out.2.1 ∧ out.2.1 ≤ 1 ∧ out.2.1 ≤ r/4 ∧
  out.2.1 ≤ b₀/4 ∧ out.2.1 ≤ ct/4 ∧ out.2.1 ≤ rmod ∧ out.2.1 ≤ rtwo ∧
  out.2.2 = 8*(L₁+L₂+1) ∧ 0 < out.2.2

/-- For [the product reference measures](hyp:μ₁,μ₂,μW), [the training and target size functions](hyp:normG,normK), [the original raw direction](hyp:d), and [the source radii and variation parameters](hyp:r,b₀,ct,rmod,rtwo,L₁,L₂), [source normalization data comprise an actual output tuple that is a positive rescaling and satisfies the listed source bounds](goal). The positive factor need not be at most one and the cap need not equal the maximum permitted bound; the exact Ceta formula is retained. Existence is proved separately from the actual norm laws and positive source radii. -/
def SourceNormalizationChoice
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (d : RawDirection (Z₁ × Z₂) W)
    (r b₀ ct rmod rtwo L₁ L₂ : ℝ) : Type _ :=
  {out : RawDirection (Z₁ × Z₂) W × ℝ × ℝ //
    ∃ c : ℝ, 0 < c ∧ out.1 = scaleRaw c d ∧
      NormalizationBounds μ₁ μ₂ μW normG normK r b₀ ct rmod rtwo L₁ L₂ out}

/-- For [the product references](hyp:μ₁,μ₂,μW), [training and target size functions](hyp:normG,normK), [the original raw direction](hyp:d), and [source radius and variation parameters](hyp:r,b₀,ct,rmod,rtwo,L₁,L₂), use [the actual training and target norm laws](hyp:hG,hK), [the original measurable integrable finite-size direction](hyp:hd), [positive source radii](hyp:hr,hb₀,hct,hmod,htwo), and [nonnegative variation constants](hyp:hL₁,hL₂). [The existing certified max/min normalization supplies concrete data in the source choice specification](goal), retaining every original output value without forcing that convention on all admissible choices. -/
noncomputable def canonicalNormalizationChoice
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (r b₀ ct rmod rtwo L₁ L₂ : ℝ)
    (hr : 0 < r) (hb₀ : 0 < b₀) (hct : 0 < ct)
    (hmod : 0 < rmod) (htwo : 0 < rtwo)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) :
    SourceNormalizationChoice μ₁ μ₂ μW normG normK d r b₀ ct rmod rtwo L₁ L₂ := by
  let certified := CertifiedNormalizationComponents.CertifiedNormalizedDirectionsAndScales
    μ₁ μ₂ μW normG normK hG hK d hd r b₀ ct rmod rtwo L₁ L₂
      hr hb₀ hct hmod htwo hL₁ hL₂
  refine ⟨certified.val,(max 1 (rawDirectionNorm μ₁ μ₂ μW normG normK d))⁻¹,
    (Case1FeasibilityComponents.normalization_factor μ₁ μ₂ μW normG normK d).1,?_,?_⟩
  · rfl
  · exact certified.property

-- keep: Currently unused compatibility/support certificate. Retain the exact equality of the canonical normalization witness tuple with the legacy normalization construction; this is the recorded migration-compatibility certificate, not a claim of current use.
/-- For [the training and target size functions](hyp:normG,normK), under [the actual norm laws](hyp:hG,hK), [finite original direction data](hyp:hd), [positive source radii](hyp:hr,hb₀,hct,hmod,htwo), and [nonnegative variation constants](hyp:hL₁,hL₂), [the canonical source-choice witness has exactly the original complete normalization tuple](goal), so no downstream rate proof or numerical convention is rewritten. -/
lemma canonicalNormalizationChoice_value_eq_legacy
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (r b₀ ct rmod rtwo L₁ L₂ : ℝ)
    (hr : 0 < r) (hb₀ : 0 < b₀) (hct : 0 < ct)
    (hmod : 0 < rmod) (htwo : 0 < rtwo)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) :
    (canonicalNormalizationChoice μ₁ μ₂ μW normG normK hG hK d hd r b₀ ct rmod rtwo L₁ L₂
      hr hb₀ hct hmod htwo hL₁ hL₂).val =
      Definitions.NormalizedDirectionsAndScales μ₁ μ₂ μW normG normK d hd
        r b₀ ct rmod rtwo L₁ L₂ := rfl

end Papers.GeneralFunctional.LateF4ChoiceRepair
end LateF4NormalizationChoice
