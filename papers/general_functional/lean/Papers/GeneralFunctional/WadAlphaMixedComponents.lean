module
public import Papers.GeneralFunctional.WadAlphaFirstComponents
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.WadAlphaMixedComponents
open WadCoefficientComponents WadAlphaFirstComponents

/-- For [the function `ω` with input and output type `ℝ → ℝ`](hyp:ω); [the function `p` with input and output type `(X × ℝ) × Bool → ℝ`](hyp:p); [the function `q` with input and output type `X × ℝ → ℝ`](hyp:q); [the pair of raw direction densities `d, e`](hyp:d,e); [the parameter `z` in `X × ℝ`](hyp:z), [Names the exact mixed rational coefficient with both numerator cross terms retained](goal). -/
noncomputable def alphaSecondValue {X : Type*} (ω : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ) (d e : RawDirection (X × ℝ) Bool) (z : X × ℝ) : ℝ :=
  (2*alphaNumerator ω p z*denominatorMap d z*denominatorMap e z-
    alphaNumerator ω d.1 z*denominatorMap (p,q) z*denominatorMap e z-
    alphaNumerator ω e.1 z*denominatorMap (p,q) z*denominatorMap d z)/(denominatorMap (p,q) z)^3

/-- With [absolute integrability of `p` under `(continuousReference μX)`](hyp:hp); [absolute integrability of `d.1` under `(continuousReference μX)`](hyp:hd); [absolute integrability of `e.1` under `(continuousReference μX)`](hyp:he); [measurability of `(WadCoefficientComponents.alphaNumerator ω p)`](hyp:hn); [measurability of `(WadCoefficientComponents.denominatorMap (p, q))`](hyp:hm); [measurability of `(WadCoefficientComponents.alphaNumerator ω d.1)`](hyp:had); [measurability of `(WadCoefficientComponents.denominatorMap d)`](hyp:hbd); [measurability of `(WadCoefficientComponents.alphaNumerator ω e.1)`](hyp:hae); [measurability of `(WadCoefficientComponents.denominatorMap e)`](hyp:hbe); [strict positivity of `b0`](hyp:hb0); [strict positivity of `R`](hyp:hR); [for almost every `z` under `μX.prod intervalReference`, the bound `b0 ≤ WadCoefficientComponents.denominatorMap (p, q) z` and the bound `|WadCoefficientComponents.alphaNumerator ω p z| ≤ R` and the bound `|WadCoefficientComponents.denominatorMap (p, q) z| ≤ R` and the bound `|WadCoefficientComponents.alphaNumerator ω d.1 z| ≤ R` and the bound `|WadCoefficientComponents.denominatorMap d z| ≤ R` and the bound `|WadCoefficientComponents.alphaNumerator ω e.1 z| ≤ R` and the bound `|WadCoefficientComponents.denominatorMap e z| ≤ R`](hyp:hCoeff), [Positive bounded coefficients give the actual auxiliary local mixed rectangle and genuine derivative of its first-derivative class](goal). -/
lemma alpha_mixed_regular {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (ω : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ) (d e : RawDirection (X × ℝ) Bool)
    (hp : Integrable p (continuousReference μX)) (hd : Integrable d.1 (continuousReference μX))
    (he : Integrable e.1 (continuousReference μX))
    (hn : Measurable (alphaNumerator ω p)) (hm : Measurable (denominatorMap (p,q)))
    (had : Measurable (alphaNumerator ω d.1)) (hbd : Measurable (denominatorMap d))
    (hae : Measurable (alphaNumerator ω e.1)) (hbe : Measurable (denominatorMap e))
    (b0 R : ℝ) (hb0 : 0 < b0) (hR : 0 < R)
    (hCoeff : ∀ᵐ z ∂μX.prod intervalReference,b0 ≤ denominatorMap (p,q) z ∧
      |alphaNumerator ω p z| ≤ R ∧ |denominatorMap (p,q) z| ≤ R ∧
      |alphaNumerator ω d.1 z| ≤ R ∧ |denominatorMap d z| ≤ R ∧
      |alphaNumerator ω e.1 z| ≤ R ∧ |denominatorMap e z| ≤ R) :
    (∃ a b : ℝ,0 < a ∧ 0 < b ∧ ∀ s t : ℝ,|s| < a → |t| < b →
      MemLp (rawAlpha (wadAlphaSlice ω) (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t)) 2 (μX.prod intervalReference) ∧
      HasDerivAt (fun v => presentationL2 (μX.prod intervalReference)
        (rawAlpha (wadAlphaSlice ω) (Definitions.twoParameterDensity p d.1 e.1 s v)
          (Definitions.twoParameterDensity q d.2 e.2 s v)))
        (deriv (fun v => presentationL2 (μX.prod intervalReference)
          (rawAlpha (wadAlphaSlice ω) (Definitions.twoParameterDensity p d.1 e.1 s v)
            (Definitions.twoParameterDensity q d.2 e.2 s v))) t) t) ∧
    HasDerivAt (fun s => nuisanceFirst (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω))
      (Definitions.affineDensity p d.1 s) (Definitions.affineDensity q d.2 s) e)
      (presentationL2 (μX.prod intervalReference) (alphaSecondValue ω p q d e)) 0 := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  have hCurve := alpha_two_parameter_L2_curve μX ω p q d e hp hd he
  obtain ⟨a,b,ha,hb,hRect⟩ := AteApplicationComponents.affine_ratio_rectangle_regular (μX.prod intervalReference)
    _ _ _ _ _ _ hn hm had hbd hae hbe b0 R hb0 hR hCoeff
  refine ⟨⟨a,b,ha,hb,?_⟩,?_⟩
  · intro s t hs ht
    constructor
    · exact (hRect s t hs ht).1.ae_eq
        (Filter.EventuallyEq.symm ((alpha_two_parameter_ratio_ae μX ω p q d e hp hd he).mono fun z hz => hz s t))
    · have hFn := congrFun hCurve s
      simpa only [hFn] using (hRect s t hs ht).2
  · have hOuter : (fun s => nuisanceFirst (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω))
        (Definitions.affineDensity p d.1 s) (Definitions.affineDensity q d.2 s) e)=
        (fun s => deriv (fun t => presentationL2 (μX.prod intervalReference)
          (fun z => (alphaNumerator ω p z+s*alphaNumerator ω d.1 z+t*alphaNumerator ω e.1 z)/
            (denominatorMap (p,q) z+s*denominatorMap d z+t*denominatorMap e z))) 0) := by
      funext s
      change deriv (fun t => presentationL2 (μX.prod intervalReference)
        (rawAlpha (wadAlphaSlice ω) (Definitions.twoParameterDensity p d.1 e.1 s t)
          (Definitions.twoParameterDensity q d.2 e.2 s t))) 0=_
      congr 1
      exact congrFun hCurve s
    rw [hOuter]
    exact AteApplicationComponents.hasDerivAt_L2_mixed_affine_ratio (μX.prod intervalReference)
      _ _ _ _ _ _ hn hm had hbd hae hbe b0 R hb0 hR hCoeff

/-- Assume [`l` is positive](hyp:hl); [`ω` is a C1 unit-interval density vanishing at both endpoints](hyp:hω); [`p` is measurable](hyp:hp); [for almost every `x ∂μX`, `(fun dy : ℝ × Bool => p ((x,dy.1),dy.2))` belongs to `wadSliceClass l u Cd`](hyp:hSlice); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(continuousReference μX)`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod intervalReference)`](hyp:hK); [`d` has measurable integrable component densities and finite total signed-direction size for `(continuousReference μX) (μX.prod intervalReference) normG normK`](hyp:hd); [`e` has measurable integrable component densities and finite total signed-direction size for `(continuousReference μX) (μX.prod intervalReference) normG normK`](hyp:he). Then [Every original smooth raw base and pair of finite directions supplies all six bounded measurable mixed-ratio coefficients](goal). -/
lemma alpha_pair_coefficients {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ) (hp : Measurable p)
    (hSlice : ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d e : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d)
    (he : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e) :
    ∃ R : ℝ,0 < R ∧ Measurable (alphaNumerator ω p) ∧ Measurable (denominatorMap (p,q)) ∧
      Measurable (alphaNumerator ω d.1) ∧ Measurable (denominatorMap d) ∧
      Measurable (alphaNumerator ω e.1) ∧ Measurable (denominatorMap e) ∧
      ∀ᵐ z ∂μX.prod intervalReference,l ≤ denominatorMap (p,q) z ∧
        |alphaNumerator ω p z| ≤ R ∧ |denominatorMap (p,q) z| ≤ R ∧
        |alphaNumerator ω d.1 z| ≤ R ∧ |denominatorMap d z| ≤ R ∧
        |alphaNumerator ω e.1 z| ≤ R ∧ |denominatorMap e z| ≤ R := by
  obtain ⟨R0,hR0,hn,hm,hBase⟩ := alpha_base_coefficients μX p q hp l u Cd hl ω hω hSlice
  obtain ⟨Rd,hRd,had,hbd,hD⟩ := alpha_direction_coefficients μX ω hω normG normK hG hK d hd
  obtain ⟨Re,hRe,hae,hbe,hE⟩ := alpha_direction_coefficients μX ω hω normG normK hG hK e he
  refine ⟨R0+Rd+Re,by positivity,hn,hm,had,hbd,hae,hbe,?_⟩
  filter_upwards [hBase,hD,hE] with z hz hdz hez
  exact ⟨hz.1,hz.2.1.trans (by linarith),hz.2.2.trans (by linarith),
    hdz.1.trans (by linarith),hdz.2.trans (by linarith),hez.1.trans (by linarith),hez.2.trans (by linarith)⟩

/-- Assume [positivity of `l`](hyp:hl); [continuous differentiability of the weight on the unit interval, unit-interval density normalization, and zero endpoint values (`WadWeight ω`)](hyp:hω); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX intervalReference Measure.count (wadSliceClass l u Cd) model P Q p q`)](hyp:hAd); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × ℝ) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × ℝ) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d`)](hyp:hd); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e`)](hyp:he). Then [All original admitted bases and finite direction pairs satisfy the actual auxiliary mixed-rectangle and outer derivative clauses without extra coefficient hypotheses](goal). -/
lemma alpha_mixed_at_admissible {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model P Q p q)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d e : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d)
    (he : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e) :
    (∃ a b : ℝ,0 < a ∧ 0 < b ∧ ∀ s t : ℝ,|s| < a → |t| < b →
      MemLp (rawAlpha (wadAlphaSlice ω) (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t)) 2 (μX.prod intervalReference) ∧
      HasDerivAt (fun v => presentationL2 (μX.prod intervalReference)
        (rawAlpha (wadAlphaSlice ω) (Definitions.twoParameterDensity p d.1 e.1 s v)
          (Definitions.twoParameterDensity q d.2 e.2 s v)))
        (deriv (fun v => presentationL2 (μX.prod intervalReference)
          (rawAlpha (wadAlphaSlice ω) (Definitions.twoParameterDensity p d.1 e.1 s v)
            (Definitions.twoParameterDensity q d.2 e.2 s v))) t) t) ∧
    HasDerivAt (fun s => nuisanceFirst (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω))
      (Definitions.affineDensity p d.1 s) (Definitions.affineDensity q d.2 s) e)
      (presentationL2 (μX.prod intervalReference) (alphaSecondValue ω p q d e)) 0 := by
  obtain ⟨R,hR,hn,hm,had,hbd,hae,hbe,hCoeff⟩ := alpha_pair_coefficients μX l u Cd hl ω hω p q hAd.2.1.1
    (hAd.2.2.2.mono fun _ hx => hx.1) normG normK hG hK d e hd he
  exact alpha_mixed_regular μX ω p q d e
    (DensityPresentationComponents.represented_density_integrable (continuousReference μX) P p hAd.2.1)
    hd.2.1 he.2.1 hn hm had hbd hae hbe l R hl hR hCoeff

/-- Assume [positivity of `l`](hyp:hl); [continuous differentiability of the weight on the unit interval, unit-interval density normalization, and zero endpoint values (`WadWeight ω`)](hyp:hω); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX intervalReference Measure.count (wadSliceClass l u Cd) model P Q p q`)](hyp:hAd); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × ℝ) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × ℝ) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d`)](hyp:hd); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e`)](hyp:he). Then [The genuine original mixed derivative class equals the full rational coefficient for every original admitted base and finite direction pair](goal).

In notation: `nuisanceSecond (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω)) p q d e = presentationL2 (μX.prod intervalReference) (WadAlphaMixedComponents.alphaSecondValue ω p q d e)`. -/
lemma alpha_second_class {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model P Q p q)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d e : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d)
    (he : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e) :
    nuisanceSecond (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω)) p q d e=
      presentationL2 (μX.prod intervalReference) (alphaSecondValue ω p q d e) :=
  (alpha_mixed_at_admissible μX l u Cd hl ω hω model P Q p q hAd normG normK hG hK d e hd he).2.deriv

/-- Assume [`l` is positive](hyp:hl); [`ω` is a C1 unit-interval density vanishing at both endpoints](hyp:hω); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model P Q p q`)](hyp:hAd); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(continuousReference μX)`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod intervalReference)`](hyp:hK); [`d` has measurable integrable component densities and finite total signed-direction size for `(continuousReference μX) (μX.prod intervalReference) normG normK`](hyp:hd). Then [The actual first rational coefficient is reference L2 at every original admitted base and finite direction](goal). -/
lemma alpha_first_value_memLp {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model P Q p q)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d) :
    MemLp (alphaFirstValue ω p q d) 2 (μX.prod intervalReference) := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  obtain ⟨R,hR,hn,hm,had,hbd,_hae,_hbe,hc⟩ := alpha_pair_coefficients μX l u Cd hl ω hω p q hAd.2.1.1
    (hAd.2.2.2.mono fun _ hx => hx.1) normG normK hG hK d d hd hd
  apply AteApplicationComponents.ratio_memLp (μX.prod intervalReference) _ _
    ((had.mul hm).sub (hn.mul hbd)) (hm.pow_const 2) (l^2) (2*R^2) (by positivity)
  · filter_upwards [hc] with z hz
    exact pow_le_pow_left₀ hl.le hz.1 2
  · filter_upwards [hc] with z hz
    exact AteApplicationComponents.ratio_coefficient_bound _ _ _ _ R hR.le
      hz.2.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2.1

/-- Assume [positivity `0 < l`](hyp:hl), and [C1 regularity on the closed unit interval, unit-interval density normalization, and zero values at both endpoints (`WadWeight ω`)](hyp:hω), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model P Q p q`)](hyp:hAd), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d`)](hyp:hd), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e`)](hyp:he). Then [The full actual mixed rational coefficient is reference L2 at every original admitted base and finite direction pair](goal).

The conclusion in notation is `MemLp (WadAlphaMixedComponents.alphaSecondValue ω p q d e) 2 (μX.prod intervalReference)`. -/
lemma alpha_second_value_memLp {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model P Q p q)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d e : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d)
    (he : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e) :
    MemLp (alphaSecondValue ω p q d e) 2 (μX.prod intervalReference) := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  obtain ⟨R,hR,hn,hm,had,hbd,hae,hbe,hc⟩ := alpha_pair_coefficients μX l u Cd hl ω hω p q hAd.2.1.1
    (hAd.2.2.2.mono fun _ hx => hx.1) normG normK hG hK d e hd he
  apply AteApplicationComponents.ratio_memLp (μX.prod intervalReference) _ _
    (((((hn.const_mul 2).mul hbd).mul hbe).sub ((had.mul hm).mul hbe)).sub ((hae.mul hm).mul hbd))
    (hm.pow_const 3) (l^3) (4*R^3) (by positivity)
  · filter_upwards [hc] with z hz
    exact pow_le_pow_left₀ hl.le hz.1 3
  · filter_upwards [hc] with z hz
    exact AteGammaRegularityComponents.mixed_ratio_coefficient_bound _ _ _ _ _ _ R hR.le
      hz.2.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2.1 hz.2.2.2.2.2.1 hz.2.2.2.2.2.2

-- keep: Currently unused saved-checkpoint/API compatibility endpoint alpha_mixed_at_regular_base in WadAlphaMixedComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [positivity `0 < l`](hyp:hl), and [C1 regularity on the closed unit interval, unit-interval density normalization, and zero values at both endpoints (`WadWeight ω`)](hyp:hω), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK), and [admissibility and both essential density distances lying within the anchor cap (`RegularBase μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model phat qhat r P Q p q`)](hyp:hBase). Then [The exact original mixed-rectangle and mixed-derivative clause holds at every regular base on its unchanged feasible direction and rectangle domains](goal).

The conclusion in notation is `(∃ a b, 0 < a ∧ 0 < b ∧ ∀ (s t : ℝ), |s| < a → |t| < b → MemLp (rawAlpha (wadAlphaSlice ω) (Definitions.twoParameterDensity p d.1 e.1 s t) (Definitions.twoParameterDensity q d.2 e.2 s t)) 2 (μX.prod intervalReference) ∧ HasDerivAt (fun v => presentationL2 (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω) (Definitions.twoParameterDensity p d.1 e.1 s v) (Definitions.twoParameterDensity q d.2 e.2 s v))) (deriv (fun v => presentationL2 (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω) (Definitions.twoParameterDensity p d.1 e.1 s v) (Definitions.twoParameterDensity q d.2 e.2 s v))) t) t) ∧ HasDerivAt (fun s => nuisanceFirst (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω)) (Definitions.affineDensity p d.1 s) (Definitions.affineDensity q d.2 s) e) (nuisanceSecond (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω)) p q d e) 0`. -/
lemma alpha_mixed_at_regular_base {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd r : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (phat : (X × ℝ) × Bool → ℝ) (qhat : X × ℝ → ℝ)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hBase : RegularBase μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model phat qhat r P Q p q) :
    ∀ d,LocalDirection μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model phat qhat normG normK r P Q p q d →
    ∀ e,LocalDirection μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model phat qhat normG normK r P Q p q e →
    RegularRectangle μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model phat qhat r P Q p q d e →
    (∃ a b : ℝ,0 < a ∧ 0 < b ∧ ∀ s t : ℝ,|s| < a → |t| < b →
      MemLp (rawAlpha (wadAlphaSlice ω) (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t)) 2 (μX.prod intervalReference) ∧
      HasDerivAt (fun v => presentationL2 (μX.prod intervalReference)
        (rawAlpha (wadAlphaSlice ω) (Definitions.twoParameterDensity p d.1 e.1 s v)
          (Definitions.twoParameterDensity q d.2 e.2 s v)))
        (deriv (fun v => presentationL2 (μX.prod intervalReference)
          (rawAlpha (wadAlphaSlice ω) (Definitions.twoParameterDensity p d.1 e.1 s v)
            (Definitions.twoParameterDensity q d.2 e.2 s v))) t) t) ∧
    HasDerivAt (fun s => nuisanceFirst (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω))
      (Definitions.affineDensity p d.1 s) (Definitions.affineDensity q d.2 s) e)
      (nuisanceSecond (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω)) p q d e) 0 := by
  intro d hd e he _hRel
  have hr := alpha_mixed_at_admissible μX l u Cd hl ω hω model P Q p q hBase.1 normG normK hG hK d e hd.1 he.1
  refine ⟨hr.1,?_⟩
  rw [alpha_second_class μX l u Cd hl ω hω model P Q p q hBase.1 normG normK hG hK d e hd.1 he.1]
  exact hr.2
end Papers.GeneralFunctional.WadAlphaMixedComponents
