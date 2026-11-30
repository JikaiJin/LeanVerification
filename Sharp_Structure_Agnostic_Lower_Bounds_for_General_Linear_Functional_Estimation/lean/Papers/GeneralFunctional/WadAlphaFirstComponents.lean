module
public import Papers.GeneralFunctional.WadCoefficientComponents
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.WadAlphaFirstComponents
open WadCoefficientComponents

/-- For [the function `ω` with input and output type `ℝ → ℝ`](hyp:ω); [the function `p` with input and output type `(X × ℝ) × Bool → ℝ`](hyp:p); [the function `q` with input and output type `X × ℝ → ℝ`](hyp:q); [the pair of raw direction densities `d`](hyp:d); [the parameter `z` in `X × ℝ`](hyp:z), [Names the exact first rational coefficient of the original WAD auxiliary path](goal). -/
noncomputable def alphaFirstValue {X : Type*} (ω : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ) (d : RawDirection (X × ℝ) Bool) (z : X × ℝ) : ℝ :=
  (alphaNumerator ω d.1 z*denominatorMap (p,q) z-alphaNumerator ω p z*denominatorMap d z)/(denominatorMap (p,q) z)^2

/-- Assume [the almost-everywhere bounds `∀ᵐ v ∂intervalReference,|f v| ≤ C`](hyp:hf). Then [An essential bound on the original interval reference bounds the genuine unit-interval integral](goal).

The conclusion in notation is `|∫ (v : ℝ) in 0..1, f v| ≤ C`. -/
lemma interval_abs_bound (f : ℝ → ℝ) (C : ℝ)
    (hf : ∀ᵐ v ∂intervalReference,|f v| ≤ C) : |∫ v in (0 : ℝ)..1,f v| ≤ C := by
  have hv : ∀ᵐ v ∂volume,v ∈ Set.Icc (0 : ℝ) 1 → |f v| ≤ C :=
    (ae_restrict_iff' measurableSet_Icc).mp hf
  have hn : ∀ᵐ v ∂volume,v ∈ Set.uIoc (0 : ℝ) 1 → ‖f v‖ ≤ C := by
    filter_upwards [hv] with v hv
    intro hd
    have hd' : v ∈ Set.Ioc (0 : ℝ) 1 := by simpa using hd
    simpa only [Real.norm_eq_abs] using hv ⟨hd'.1.le,hd'.2⟩
  have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae hn
  simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one] using h

/-- Assume [`p` is measurable](hyp:hp); [`l` is positive](hyp:hl); [`ω` is a C1 unit-interval density vanishing at both endpoints](hyp:hω); [for almost every `x ∂μX`, `(fun dy : ℝ × Bool => p ((x,dy.1),dy.2))` belongs to `wadSliceClass l u Cd`](hyp:hSlice). Then [Every original smooth raw base supplies positive bounded measurable coefficients for the actual WAD auxiliary ratio](goal). -/
lemma alpha_base_coefficients {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : Measurable p) (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (hSlice : ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) :
    ∃ R : ℝ,0 < R ∧ Measurable (alphaNumerator ω p) ∧ Measurable (denominatorMap (p,q)) ∧
      ∀ᵐ z ∂μX.prod intervalReference,l ≤ denominatorMap (p,q) z ∧
        |alphaNumerator ω p z| ≤ R ∧ |denominatorMap (p,q) z| ≤ R := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  obtain ⟨Rg,hRg,_hng,hmg,hBase⟩ := gamma_base_coefficients μX p q hp l u Cd hl hSlice
  obtain ⟨B,hB,hWeight⟩ := WadTargetComponents.weight_derivative_bound ω hω
  let R := Rg+B*(4*|u|)+1
  have hR : 0 < R := by dsimp only [R];positivity
  refine ⟨R,hR,alpha_numerator_measurable ω hω p hp,hmg,?_⟩
  have hx := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae hSlice
  filter_upwards [hBase,hx] with z hz hx
  have hi := WadSliceComponents.slice_marginal_integral_bounds _ l u Cd hx
  have hIpos : 0 < ∫ v in (0 : ℝ)..1,p ((z.1,v),false)+p ((z.1,v),true) := hl.trans_le hi.1
  refine ⟨hz.1,?_,?_⟩
  · change |-derivWithin ω (Set.Icc 0 1) z.2*(∫ v in (0 : ℝ)..1,p ((z.1,v),false)+p ((z.1,v),true))| ≤ R
    rw [abs_mul,abs_neg,abs_of_pos hIpos]
    calc
      _ ≤ B*(4*|u|) := mul_le_mul (hWeight z.2) (hi.2.trans (by linarith [le_abs_self u])) hIpos.le hB.le
      _ ≤ R := by dsimp only [R];linarith
  · exact hz.2.2.trans (by
      dsimp only [R]
      have hb : 0 ≤ B*(4*|u|) := by positivity
      linarith)

/-- Assume [continuous differentiability of the weight on the unit interval, unit-interval density normalization, and zero endpoint values (`WadWeight ω`)](hyp:hω); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × ℝ) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × ℝ) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d`)](hyp:hd). Then [Original finite-direction norm traits bound both actual integral-numerator and marginal-denominator direction coefficients](goal).

In notation: `∃ R, 0 < R ∧ Measurable (WadCoefficientComponents.alphaNumerator ω d.1) ∧ Measurable (WadCoefficientComponents.denominatorMap d) ∧ ∀ᵐ (z : X × ℝ) ∂μX.prod intervalReference, |WadCoefficientComponents.alphaNumerator ω d.1 z| ≤ R ∧ |WadCoefficientComponents.denominatorMap d z| ≤ R`. -/
lemma alpha_direction_coefficients {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (ω : ℝ → ℝ) (hω : WadWeight ω)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d) :
    ∃ R : ℝ,0 < R ∧ Measurable (alphaNumerator ω d.1) ∧ Measurable (denominatorMap d) ∧
      ∀ᵐ z ∂μX.prod intervalReference,|alphaNumerator ω d.1 z| ≤ R ∧ |denominatorMap d z| ≤ R := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  obtain ⟨Rg,hRg,_hng,hmg,hDen⟩ := gamma_direction_coefficients μX normG normK hG hK d hd
  obtain ⟨B,hB,hWeight⟩ := WadTargetComponents.weight_derivative_bound ω hω
  let N := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hNorm := TargetDifferentialComponents.finite_direction_density_le_norm μX intervalReference
    (Measure.count : Measure Bool) normG normK hG hK d hd
  have hg := Case1FeasibilityComponents.ae_abs_of_top_bound (continuousReference μX) d.1 N hN hNorm.1
  have hCells := (Measure.ae_ae_of_ae_prod hg).mono fun _ h => Measure.ae_count_iff.mp h
  have hSum : ∀ᵐ z ∂μX.prod intervalReference,|d.1 (z,false)+d.1 (z,true)| ≤ 2*N :=
    hCells.mono fun z hz => (abs_add_le _ _).trans (by linarith [hz false,hz true])
  have hFibres := Measure.ae_ae_of_ae_prod hSum
  let R := Rg+B*(2*N)+1
  have hR : 0 < R := by dsimp only [R];positivity
  refine ⟨R,hR,alpha_numerator_measurable ω hω d.1 hd.1,hmg,?_⟩
  have hx := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae hFibres
  filter_upwards [hDen,hx] with z hz hx
  have hi := interval_abs_bound (fun v => d.1 ((z.1,v),false)+d.1 ((z.1,v),true)) (2*N) hx
  constructor
  · change |-derivWithin ω (Set.Icc 0 1) z.2*(∫ v in (0 : ℝ)..1,d.1 ((z.1,v),false)+d.1 ((z.1,v),true))| ≤ R
    rw [abs_mul,abs_neg]
    calc
      _ ≤ B*(2*N) := mul_le_mul (hWeight z.2) hi (abs_nonneg _) hB.le
      _ ≤ R := by dsimp only [R];linarith
  · exact hz.2.trans (by
      dsimp only [R]
      have hb : 0 ≤ B*(2*N) := by positivity
      linarith)

/-- Assume [positivity `0 < l`](hyp:hl), and [C1 regularity on the closed unit interval, unit-interval density normalization, and zero values at both endpoints (`WadWeight ω`)](hyp:hω), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model P Q p q`)](hyp:hAd), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d`)](hyp:hd). Then [Every original admitted smooth base and finite raw direction has a genuine auxiliary local L2 path and first derivative without additional coefficient hypotheses](goal).

The conclusion in notation is `(∃ a, 0 < a ∧ ∀ (t : ℝ), |t| < a → MemLp (rawAlpha (wadAlphaSlice ω) (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)) 2 (μX.prod intervalReference)) ∧ HasDerivAt (fun t => presentationL2 (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω) (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t))) (presentationL2 (μX.prod intervalReference) (WadAlphaFirstComponents.alphaFirstValue ω p q d)) 0`. -/
lemma alpha_first_at_admissible {X : Type*} [MeasurableSpace X]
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
    (∃ a : ℝ,0 < a ∧ ∀ t : ℝ,|t| < a → MemLp
      (rawAlpha (wadAlphaSlice ω) (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)) 2 (μX.prod intervalReference)) ∧
    HasDerivAt (fun t => presentationL2 (μX.prod intervalReference)
      (rawAlpha (wadAlphaSlice ω) (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)))
      (presentationL2 (μX.prod intervalReference) (alphaFirstValue ω p q d)) 0 := by
  obtain ⟨R0,hR0,hn,hm,hBase⟩ := alpha_base_coefficients μX p q hAd.2.1.1 l u Cd hl ω hω
    (hAd.2.2.2.mono fun _ hx => hx.1)
  obtain ⟨Rd,hRd,ha,hb,hDir⟩ := alpha_direction_coefficients μX ω hω normG normK hG hK d hd
  have hCoeff : ∀ᵐ z ∂μX.prod intervalReference,l ≤ denominatorMap (p,q) z ∧
      |alphaNumerator ω p z| ≤ R0+Rd ∧ |denominatorMap (p,q) z| ≤ R0+Rd ∧
      |alphaNumerator ω d.1 z| ≤ R0+Rd ∧ |denominatorMap d z| ≤ R0+Rd := by
    filter_upwards [hBase,hDir] with z hz hdz
    exact ⟨hz.1,hz.2.1.trans (by linarith),hz.2.2.trans (by linarith),
      hdz.1.trans (by linarith),hdz.2.trans (by linarith)⟩
  exact alpha_first_regular μX ω p q d
    (DensityPresentationComponents.represented_density_integrable (continuousReference μX) P p hAd.2.1)
    hd.2.1 hn hm ha hb l (R0+Rd) hl (add_pos hR0 hRd) hCoeff

/-- Assume [`l` is positive](hyp:hl); [`ω` is a C1 unit-interval density vanishing at both endpoints](hyp:hω); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model P Q p q`)](hyp:hAd); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(continuousReference μX)`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod intervalReference)`](hyp:hK); [`d` has measurable integrable component densities and finite total signed-direction size for `(continuousReference μX) (μX.prod intervalReference) normG normK`](hyp:hd). Then [The actual source first-derivative class equals the proved rational coefficient on every original admitted base and finite direction](goal). -/
lemma alpha_first_class {X : Type*} [MeasurableSpace X]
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
    nuisanceFirst (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω)) p q d=
      presentationL2 (μX.prod intervalReference) (alphaFirstValue ω p q d) :=
  (alpha_first_at_admissible μX l u Cd hl ω hω model P Q p q hAd normG normK hG hK d hd).2.deriv

-- keep: Currently unused saved-checkpoint/API compatibility endpoint alpha_first_at_regular_base in WadAlphaFirstComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- With [strict positivity of `l`](hyp:hl); [a C1 probability-density weight on the unit interval that vanishes at both endpoints for `ω`](hyp:hω); [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(continuousReference μX) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod intervalReference) normK`](hyp:hK); [admissibility and both anchor-density distances bounded by the neighborhood radius for `μX intervalReference Measure.count (wadSliceClass l u Cd) model phat qhat r P Q p q`](hyp:hBase), [The complete first-derivative clause holds at every original regular base on the unchanged feasible direction domain](goal). -/
lemma alpha_first_at_regular_base {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd r : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (phat : (X × ℝ) × Bool → ℝ) (qhat : X × ℝ → ℝ)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hBase : RegularBase μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model phat qhat r P Q p q) :
    ∀ d,LocalDirection μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model phat qhat normG normK r P Q p q d →
      (∃ a : ℝ,0 < a ∧ ∀ t : ℝ,|t| < a → MemLp
        (rawAlpha (wadAlphaSlice ω) (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)) 2 (μX.prod intervalReference)) ∧
      HasDerivAt (fun t => presentationL2 (μX.prod intervalReference)
        (rawAlpha (wadAlphaSlice ω) (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)))
        (nuisanceFirst (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω)) p q d) 0 := by
  intro d hd
  have hr := alpha_first_at_admissible μX l u Cd hl ω hω model P Q p q hBase.1 normG normK hG hK d hd.1
  refine ⟨hr.1,?_⟩
  rw [alpha_first_class μX l u Cd hl ω hω model P Q p q hBase.1 normG normK hG hK d hd.1]
  exact hr.2

/-- Assume [absolute integrability (`Integrable p (continuousReference μX)`)](hyp:hp); [absolute integrability (`Integrable g (continuousReference μX)`)](hyp:hg). Then [The actual integral numerator is additive almost everywhere for jointly integrable raw inputs,without a pointwise all-function linearity claim](goal).

In notation: `WadCoefficientComponents.alphaNumerator ω (p + g) =ᵐ[μX.prod intervalReference] fun z => WadCoefficientComponents.alphaNumerator ω p z + WadCoefficientComponents.alphaNumerator ω g z`. -/
lemma alpha_numerator_add_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (ω : ℝ → ℝ) (p g : (X × ℝ) × Bool → ℝ)
    (hp : Integrable p (continuousReference μX)) (hg : Integrable g (continuousReference μX)) :
    alphaNumerator ω (p+g)=ᵐ[μX.prod intervalReference] (fun z => alphaNumerator ω p z+alphaNumerator ω g z) := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  have hx := alpha_numerator_affine_ae μX ω p g hp hg
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae hx] with z hz
  have heq : Definitions.affineDensity p g (1 : ℝ)=p+g := by
    funext o
    change p o+1*g o=p o+g o
    ring
  simpa only [heq,one_mul,Prod.mk.eta] using hz z.2 1

/-- [The original integral numerator respects real scaling even for unrestricted raw sections](goal). -/
lemma alpha_numerator_smul {X : Type*} (ω : ℝ → ℝ) (p : (X × ℝ) × Bool → ℝ) (a : ℝ) :
    alphaNumerator ω (a • p)=a • alphaNumerator ω p := by
  funext z
  change -derivWithin ω (Set.Icc 0 1) z.2*(∫ v in (0 : ℝ)..1,a*p ((z.1,v),false)+a*p ((z.1,v),true))=
    a*(-derivWithin ω (Set.Icc 0 1) z.2*(∫ v in (0 : ℝ)..1,p ((z.1,v),false)+p ((z.1,v),true)))
  have hEq : (fun v => a*p ((z.1,v),false)+a*p ((z.1,v),true))=
      (fun v => a*(p ((z.1,v),false)+p ((z.1,v),true))) := by funext v;ring
  rw [hEq,intervalIntegral.integral_const_mul]
  ring
end Papers.GeneralFunctional.WadAlphaFirstComponents
