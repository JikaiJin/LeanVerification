module
public import Papers.GeneralFunctional.WadPhysicalSliceComponents
public import Papers.GeneralFunctional.LinearRatioRegularityComponents
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.WadCoefficientComponents

/-- [the real linear map taking a raw training-and-target direction pair to its training-density component at the true binary outcome](goal) is a genuine pointwise linear map on the original raw density pair. -/
noncomputable def gammaNumerator {X : Type*} : RawDirection (X × ℝ) Bool →ₗ[ℝ] (X × ℝ → ℝ) where
  toFun d := fun z => d.1 (z,true)
  map_add' := by intro d e;rfl
  map_smul' := by intro a d;rfl

/-- [The same binary marginal denominator](goal) is a genuine pointwise linear map on all raw density pairs. -/
noncomputable def denominatorMap {X : Type*} : RawDirection (X × ℝ) Bool →ₗ[ℝ] (X × ℝ → ℝ) where
  toFun d := fun z => d.1 (z,false)+d.1 (z,true)
  map_add' := by
    intro d e
    funext z
    change (d.1 (z,false)+e.1 (z,false))+(d.1 (z,true)+e.1 (z,true)) =
      (d.1 (z,false)+d.1 (z,true))+(e.1 (z,false)+e.1 (z,true))
    ring
  map_smul' := by
    intro a d
    funext z
    change a*d.1 (z,false)+a*d.1 (z,true)=a*(d.1 (z,false)+d.1 (z,true))
    ring

/-- Assume [the function `ω` of type `ℝ → ℝ`](hyp:ω); [the function `p` of type `(X × ℝ) × Bool → ℝ`](hyp:p); [the evaluation point `z`](hyp:z). Then [The original integral numerator is named as a raw function,without claiming unrestricted pointwise linearity](goal). -/
noncomputable def alphaNumerator {X : Type*} (ω : ℝ → ℝ) (p : (X × ℝ) × Bool → ℝ) (z : X × ℝ) : ℝ :=
  -derivWithin ω (Set.Icc 0 1) z.2*(∫ v in (0 : ℝ)..1,p ((z.1,v),false)+p ((z.1,v),true))

/-- [The genuine linear ratio agrees with the unchanged original regression nuisance on both raw inputs](goal). -/
lemma gamma_ratio_formula {X : Type*} :
    LinearRatioRegularityComponents.ratioValue (gammaNumerator (X := X)) denominatorMap=rawGamma continuousGammaSlice := by
  funext p q z
  rfl

/-- [The named integral numerator gives exactly the original raw WAD auxiliary nuisance](goal). -/
lemma alpha_ratio_formula {X : Type*} (ω : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ) (z : X × ℝ) :
    rawAlpha (wadAlphaSlice ω) p q z=alphaNumerator ω p z/denominatorMap (p,q) z := rfl

/-- [The original unit-interval integral equals the reference-measure integral for every real-valued raw section](goal). -/
lemma interval_integral_reference (f : ℝ → ℝ) :
    (∫ v in (0 : ℝ)..1,f v)=∫ v,f v ∂intervalReference := by
  rw [intervalIntegral.integral_of_le (by norm_num),← integral_Icc_eq_integral_Ioc]
  rfl

/-- Assume [absolute integrability (`Integrable p (continuousReference μX)`)](hyp:hp). Then [Jointly integrable binary raw densities have integrable summed dose marginals on the actual reference product](goal).

In notation: `Integrable (fun z => p (z, false) + p (z, true)) (μX.prod intervalReference)`. -/
lemma marginal_integrable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × Bool → ℝ)
    (hp : Integrable p (continuousReference μX)) :
    Integrable (fun z : X × ℝ => p (z,false)+p (z,true)) (μX.prod intervalReference) := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  simpa only [integral_count,Fintype.sum_bool,add_comm] using hp.integral_prod_left

/-- Assume [`p` is integrable under `(continuousReference μX)`](hyp:hp); [`g` is integrable under `(continuousReference μX)`](hyp:hg). Then [The actual integral numerator is affine on one full-measure covariate set simultaneously for every scalar and evaluation dose](goal). -/
lemma alpha_numerator_affine_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (ω : ℝ → ℝ)
    (p g : (X × ℝ) × Bool → ℝ)
    (hp : Integrable p (continuousReference μX)) (hg : Integrable g (continuousReference μX)) :
    ∀ᵐ x ∂μX,∀ d t : ℝ,
      alphaNumerator ω (Definitions.affineDensity p g t) (x,d)=
        alphaNumerator ω p (x,d)+t*alphaNumerator ω g (x,d) := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  filter_upwards [(marginal_integrable μX p hp).prod_right_ae,(marginal_integrable μX g hg).prod_right_ae] with x hpx hgx
  intro d t
  have hEq : (fun v => Definitions.affineDensity p g t ((x,v),false)+Definitions.affineDensity p g t ((x,v),true))=
      (fun v => (p ((x,v),false)+p ((x,v),true))+t*(g ((x,v),false)+g ((x,v),true))) := by
    funext v
    dsimp only [Definitions.affineDensity]
    ring
  simp only [alphaNumerator,interval_integral_reference]
  rw [hEq,integral_add hpx (hgx.const_mul t),integral_const_mul]
  ring

/-- Assume [integrability expressed by `Integrable p (continuousReference μX)`](hyp:hp), and [integrability expressed by `Integrable g (continuousReference μX)`](hyp:hg), and [integrability expressed by `Integrable h (continuousReference μX)`](hyp:hh). Then [The original integral numerator has its exact two-parameter form almost everywhere for all parameters and evaluation doses](goal).

The conclusion in notation is `∀ᵐ (x : X) ∂μX, ∀ (d s t : ℝ), WadCoefficientComponents.alphaNumerator ω (Definitions.twoParameterDensity p g h s t) (x, d) = WadCoefficientComponents.alphaNumerator ω p (x, d) + s * WadCoefficientComponents.alphaNumerator ω g (x, d) + t * WadCoefficientComponents.alphaNumerator ω h (x, d)`. -/
lemma alpha_numerator_two_parameter_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (ω : ℝ → ℝ)
    (p g h : (X × ℝ) × Bool → ℝ)
    (hp : Integrable p (continuousReference μX)) (hg : Integrable g (continuousReference μX))
    (hh : Integrable h (continuousReference μX)) :
    ∀ᵐ x ∂μX,∀ d s t : ℝ,
      alphaNumerator ω (Definitions.twoParameterDensity p g h s t) (x,d)=
        alphaNumerator ω p (x,d)+s*alphaNumerator ω g (x,d)+t*alphaNumerator ω h (x,d) := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  filter_upwards [(marginal_integrable μX p hp).prod_right_ae,(marginal_integrable μX g hg).prod_right_ae,
    (marginal_integrable μX h hh).prod_right_ae] with x hpx hgx hhx
  intro d s t
  have hEq : (fun v => Definitions.twoParameterDensity p g h s t ((x,v),false)+Definitions.twoParameterDensity p g h s t ((x,v),true))=
      (fun v => (p ((x,v),false)+p ((x,v),true))+s*(g ((x,v),false)+g ((x,v),true))+t*(h ((x,v),false)+h ((x,v),true))) := by
    funext v
    dsimp only [Definitions.twoParameterDensity]
    ring
  simp only [alphaNumerator,interval_integral_reference]
  have hps : Integrable (fun v => (p ((x,v),false)+p ((x,v),true))+s*(g ((x,v),false)+g ((x,v),true))) intervalReference := hpx.add (hgx.const_mul s)
  rw [hEq,integral_add hps (hhx.const_mul t),
    integral_add hpx (hgx.const_mul s),integral_const_mul,integral_const_mul]
  ring

/-- Assume [integrability expressed by `Integrable p (continuousReference μX)`](hyp:hp), and [integrability expressed by `Integrable d.1 (continuousReference μX)`](hyp:hd). Then [The actual WAD auxiliary along every integrable affine raw path is the exact rational coefficient curve almost everywhere](goal).

The conclusion in notation is `∀ᵐ (z : X × ℝ) ∂μX.prod intervalReference, ∀ (t : ℝ), rawAlpha (wadAlphaSlice ω) (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z = (WadCoefficientComponents.alphaNumerator ω p z + t * WadCoefficientComponents.alphaNumerator ω d.1 z) / (WadCoefficientComponents.denominatorMap (p, q) z + t * WadCoefficientComponents.denominatorMap d z)`. -/
lemma alpha_affine_ratio_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (ω : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ) (d : RawDirection (X × ℝ) Bool)
    (hp : Integrable p (continuousReference μX)) (hd : Integrable d.1 (continuousReference μX)) :
    ∀ᵐ z ∂μX.prod intervalReference,∀ t : ℝ,
      rawAlpha (wadAlphaSlice ω) (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z=
        (alphaNumerator ω p z+t*alphaNumerator ω d.1 z)/(denominatorMap (p,q) z+t*denominatorMap d z) := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  have hx := alpha_numerator_affine_ae μX ω p d.1 hp hd
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae hx] with z hz
  intro t
  rw [alpha_ratio_formula,hz z.2 t]
  congr 1
  change (p (z,false)+t*d.1 (z,false))+(p (z,true)+t*d.1 (z,true))=
    (p (z,false)+p (z,true))+t*(d.1 (z,false)+d.1 (z,true))
  ring

/-- Assume [`p` is integrable under `(continuousReference μX)`](hyp:hp); [`d.1` is integrable under `(continuousReference μX)`](hyp:hd); [`e.1` is integrable under `(continuousReference μX)`](hyp:he). Then [The actual WAD auxiliary on every integrable two-parameter raw path has its exact rational form almost everywhere](goal). -/
lemma alpha_two_parameter_ratio_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (ω : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ) (d e : RawDirection (X × ℝ) Bool)
    (hp : Integrable p (continuousReference μX)) (hd : Integrable d.1 (continuousReference μX))
    (he : Integrable e.1 (continuousReference μX)) :
    ∀ᵐ z ∂μX.prod intervalReference,∀ s t : ℝ,
      rawAlpha (wadAlphaSlice ω) (Definitions.twoParameterDensity p d.1 e.1 s t) (Definitions.twoParameterDensity q d.2 e.2 s t) z=
        (alphaNumerator ω p z+s*alphaNumerator ω d.1 z+t*alphaNumerator ω e.1 z)/
          (denominatorMap (p,q) z+s*denominatorMap d z+t*denominatorMap e z) := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  have hx := alpha_numerator_two_parameter_ae μX ω p d.1 e.1 hp hd he
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae hx] with z hz
  intro s t
  rw [alpha_ratio_formula,hz z.2 s t]
  congr 1
  change (p (z,false)+s*d.1 (z,false)+t*e.1 (z,false))+(p (z,true)+s*d.1 (z,true)+t*e.1 (z,true))=
    (p (z,false)+p (z,true))+s*(d.1 (z,false)+d.1 (z,true))+t*(e.1 (z,false)+e.1 (z,true))
  ring

/-- With [measurability of `p`](hyp:hp); [strict positivity of `l`](hyp:hl); [for almost every `x` under `μX`, membership of `(fun dy => p ((x, dy.1), dy.2))` in `wadSliceClass l u Cd`](hyp:hSlice), [The original measurable smooth raw base gives positive bounded coefficients for the actual regression ratio](goal). -/
lemma gamma_base_coefficients {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : Measurable p) (l u Cd : ℝ) (hl : 0 < l)
    (hSlice : ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) :
    ∃ R : ℝ,0 < R ∧ Measurable (gammaNumerator (p,q)) ∧ Measurable (denominatorMap (p,q)) ∧
      ∀ᵐ z ∂μX.prod intervalReference,l ≤ denominatorMap (p,q) z ∧
        |gammaNumerator (p,q) z| ≤ R ∧ |denominatorMap (p,q) z| ≤ R := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  let R := 1+4*|u|
  refine ⟨R,by dsimp [R];positivity,hp.comp (measurable_id.prodMk measurable_const),
    (hp.comp (measurable_id.prodMk measurable_const)).add (hp.comp (measurable_id.prodMk measurable_const)),?_⟩
  have hx := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae hSlice
  have hd := (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).ae
    (ae_restrict_mem measurableSet_Icc : ∀ᵐ d ∂intervalReference,d ∈ Set.Icc (0 : ℝ) 1)
  filter_upwards [hx,hd] with z hz hdin
  have hm := WadSliceComponents.slice_marginal_bounds _ l u Cd hz z.2 hdin
  have ht := hz.2 z.2 hdin true
  have hM : 0 ≤ p (z,false)+p (z,true) := hl.le.trans hm.1
  refine ⟨hm.1,?_,?_⟩
  · change |p (z,true)| ≤ R
    rw [abs_of_nonneg (by linarith [ht.1])]
    dsimp only [R]
    linarith [ht.2.1,le_abs_self u,abs_nonneg u]
  · change |p (z,false)+p (z,true)| ≤ R
    rw [abs_of_nonneg hM]
    dsimp only [R]
    linarith [hm.2,le_abs_self u]

/-- Assume [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(continuousReference μX)`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod intervalReference)`](hyp:hK); [`d` has measurable integrable component densities and finite total signed-direction size for `(continuousReference μX) (μX.prod intervalReference) normG normK`](hyp:hd). Then [The original finite raw-direction traits provide all actual regression ratio direction bounds without a new size restriction](goal). -/
lemma gamma_direction_coefficients {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d) :
    ∃ R : ℝ,0 < R ∧ Measurable (gammaNumerator d) ∧ Measurable (denominatorMap d) ∧
      ∀ᵐ z ∂μX.prod intervalReference,|gammaNumerator d z| ≤ R ∧ |denominatorMap d z| ≤ R := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  let N := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hNorm := TargetDifferentialComponents.finite_direction_density_le_norm μX intervalReference
    (Measure.count : Measure Bool) normG normK hG hK d hd
  have hg := Case1FeasibilityComponents.ae_abs_of_top_bound (continuousReference μX) d.1 N hN hNorm.1
  have hz := (Measure.ae_ae_of_ae_prod hg).mono fun _ h => Measure.ae_count_iff.mp h
  refine ⟨1+2*N,by positivity,hd.1.comp (measurable_id.prodMk measurable_const),
    (hd.1.comp (measurable_id.prodMk measurable_const)).add (hd.1.comp (measurable_id.prodMk measurable_const)),?_⟩
  filter_upwards [hz] with z hz
  constructor
  · exact (hz true).trans (by linarith)
  · change |d.1 (z,false)+d.1 (z,true)| ≤ 1+2*N
    exact (abs_add_le _ _).trans (by linarith [hz false,hz true])

/-- Assume [measurability (`Measurable p`)](hyp:hp); [positivity of `l`](hyp:hl); [almost-everywhere fibre membership `∀ᵐ (x : X) ∂μX, (fun dy => p ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd`](hyp:hSlice); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × ℝ) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × ℝ) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK); [the quantified membership requirements `∀ d ∈ S, FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d`](hyp:hS). Then [The actual original WAD regression satisfies the complete raw C2 predicate on every original finite direction set and rectangle relation](goal).

In notation: `RawC2At (μX.prod intervalReference) (rawGamma continuousGammaSlice) p q S rel`. -/
lemma gamma_RawC2At {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : Measurable p) (l u Cd : ℝ) (hl : 0 < l)
    (hSlice : ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (S : Set (RawDirection (X × ℝ) Bool))
    (hS : ∀ d ∈ S,FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d)
    (rel : RawDirection (X × ℝ) Bool → RawDirection (X × ℝ) Bool → Prop) :
    RawC2At (μX.prod intervalReference) (rawGamma continuousGammaSlice) p q S rel := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  obtain ⟨R,hR,hn,hm,hBase⟩ := gamma_base_coefficients μX p q hp l u Cd hl hSlice
  have h := LinearRatioRegularityComponents.raw_ratio_C2 (μX.prod intervalReference)
    gammaNumerator denominatorMap p q l R hl hR hn hm hBase S
    (fun d hd => gamma_direction_coefficients μX normG normK hG hK d (hS d hd)) rel
  rw [gamma_ratio_formula] at h
  exact h

/-- Assume [positivity `0 < l`](hyp:hl), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK), and [admissibility and both essential density distances lying within the anchor cap (`RegularBase μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model phat qhat r P Q p q`)](hyp:hBase). Then [Every original WAD regular base satisfies the complete regression raw C2 predicate on its unchanged feasible direction and rectangle domains](goal).

The conclusion in notation is `RawC2At (μX.prod intervalReference) (rawGamma continuousGammaSlice) p q {d | LocalDirection μX intervalReference Measure.count (wadSliceClass l u Cd) model phat qhat normG normK r P Q p q d} (RegularRectangle μX intervalReference Measure.count (wadSliceClass l u Cd) model phat qhat r P Q p q)`. -/
lemma gamma_at_regular_base {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd r : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (phat : (X × ℝ) × Bool → ℝ) (qhat : X × ℝ → ℝ)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hBase : RegularBase μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model phat qhat r P Q p q) :
    RawC2At (μX.prod intervalReference) (rawGamma continuousGammaSlice) p q
      {d | LocalDirection μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model phat qhat normG normK r P Q p q d}
      (RegularRectangle μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model phat qhat r P Q p q) := by
  exact gamma_RawC2At μX p q hBase.1.2.1.1 l u Cd hl
    (hBase.1.2.2.2.mono fun _ hx => hx.1) normG normK hG hK _ (fun _ hd => hd.1) _

/-- Assume [continuous differentiability of the weight on the unit interval, unit-interval density normalization, and zero endpoint values (`WadWeight ω`)](hyp:hω); [measurability (`Measurable p`)](hyp:hp). Then [The actual integral numerator is jointly measurable under the original interval-only weight regularity and joint raw-density measurability](goal).

In notation: `Measurable (WadCoefficientComponents.alphaNumerator ω p)`. -/
lemma alpha_numerator_measurable {X : Type*} [MeasurableSpace X]
    (ω : ℝ → ℝ) (hω : WadWeight ω) (p : (X × ℝ) × Bool → ℝ) (hp : Measurable p) :
    Measurable (alphaNumerator ω p) := by
  have hm : Measurable (fun z : X × ℝ => p (z,false)+p (z,true)) :=
    (hp.comp (measurable_id.prodMk measurable_const)).add (hp.comp (measurable_id.prodMk measurable_const))
  have hInt := WeakIntervalComponents.measurable_interval_integral
    (fun z : X × ℝ => p (z,false)+p (z,true)) hm
    (fun _ => 0) (fun _ => 1) measurable_const measurable_const (fun _ => by norm_num)
  exact ((WadTargetComponents.weight_derivative_measurable ω hω).comp measurable_snd).neg.mul (hInt.comp measurable_fst)

/-- Assume [absolute integrability (`Integrable p (continuousReference μX)`)](hyp:hp); [absolute integrability (`Integrable d.1 (continuousReference μX)`)](hyp:hd). Then [The actual auxiliary affine path and its rational coefficient path define exactly the same L2 curve for every scalar](goal).

In notation: `(fun t => presentationL2 (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω) (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t))) = fun t => presentationL2 (μX.prod intervalReference) fun z => (WadCoefficientComponents.alphaNumerator ω p z + t * WadCoefficientComponents.alphaNumerator ω d.1 z) / (WadCoefficientComponents.denominatorMap (p, q) z + t * WadCoefficientComponents.denominatorMap d z)`. -/
lemma alpha_affine_L2_curve {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (ω : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ) (d : RawDirection (X × ℝ) Bool)
    (hp : Integrable p (continuousReference μX)) (hd : Integrable d.1 (continuousReference μX)) :
    (fun t => presentationL2 (μX.prod intervalReference)
      (rawAlpha (wadAlphaSlice ω) (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)))=
    (fun t => presentationL2 (μX.prod intervalReference)
      (fun z => (alphaNumerator ω p z+t*alphaNumerator ω d.1 z)/(denominatorMap (p,q) z+t*denominatorMap d z))) := by
  funext t
  apply AteApplicationComponents.presentationL2_congr_ae
  exact (alpha_affine_ratio_ae μX ω p q d hp hd).mono fun z hz => hz t

/-- With [absolute integrability of `p` under `(continuousReference μX)`](hyp:hp); [absolute integrability of `d.1` under `(continuousReference μX)`](hyp:hd); [absolute integrability of `e.1` under `(continuousReference μX)`](hyp:he), [The actual auxiliary two-parameter path agrees with its rational coefficient path as L2 classes for every pair of parameters](goal). -/
lemma alpha_two_parameter_L2_curve {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (ω : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ) (d e : RawDirection (X × ℝ) Bool)
    (hp : Integrable p (continuousReference μX)) (hd : Integrable d.1 (continuousReference μX))
    (he : Integrable e.1 (continuousReference μX)) :
    (fun s t => presentationL2 (μX.prod intervalReference)
      (rawAlpha (wadAlphaSlice ω) (Definitions.twoParameterDensity p d.1 e.1 s t) (Definitions.twoParameterDensity q d.2 e.2 s t)))=
    (fun s t => presentationL2 (μX.prod intervalReference)
      (fun z => (alphaNumerator ω p z+s*alphaNumerator ω d.1 z+t*alphaNumerator ω e.1 z)/
        (denominatorMap (p,q) z+s*denominatorMap d z+t*denominatorMap e z))) := by
  funext s t
  apply AteApplicationComponents.presentationL2_congr_ae
  exact (alpha_two_parameter_ratio_ae μX ω p q d e hp hd he).mono fun z hz => hz s t

/-- With [absolute integrability of `p` under `(continuousReference μX)`](hyp:hp); [absolute integrability of `d.1` under `(continuousReference μX)`](hyp:hd); [measurability of `(WadCoefficientComponents.alphaNumerator ω p)`](hyp:hn); [measurability of `(WadCoefficientComponents.denominatorMap (p, q))`](hyp:hm); [measurability of `(WadCoefficientComponents.alphaNumerator ω d.1)`](hyp:ha); [measurability of `(WadCoefficientComponents.denominatorMap d)`](hyp:hb); [strict positivity of `b0`](hyp:hb0); [strict positivity of `R`](hyp:hR); [for almost every `z` under `μX.prod intervalReference`, the bound `b0 ≤ WadCoefficientComponents.denominatorMap (p, q) z` and the bound `|WadCoefficientComponents.alphaNumerator ω p z| ≤ R` and the bound `|WadCoefficientComponents.denominatorMap (p, q) z| ≤ R` and the bound `|WadCoefficientComponents.alphaNumerator ω d.1 z| ≤ R` and the bound `|WadCoefficientComponents.denominatorMap d z| ≤ R`](hyp:hCoeff), [Primitive positive bounded coefficients give a genuine local L2 path and actual first derivative for the original WAD auxiliary](goal). -/
lemma alpha_first_regular {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (ω : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ) (d : RawDirection (X × ℝ) Bool)
    (hp : Integrable p (continuousReference μX)) (hd : Integrable d.1 (continuousReference μX))
    (hn : Measurable (alphaNumerator ω p)) (hm : Measurable (denominatorMap (p,q)))
    (ha : Measurable (alphaNumerator ω d.1)) (hb : Measurable (denominatorMap d))
    (b0 R : ℝ) (hb0 : 0 < b0) (hR : 0 < R)
    (hCoeff : ∀ᵐ z ∂μX.prod intervalReference,b0 ≤ denominatorMap (p,q) z ∧
      |alphaNumerator ω p z| ≤ R ∧ |denominatorMap (p,q) z| ≤ R ∧
      |alphaNumerator ω d.1 z| ≤ R ∧ |denominatorMap d z| ≤ R) :
    (∃ a : ℝ,0 < a ∧ ∀ t : ℝ,|t| < a → MemLp
      (rawAlpha (wadAlphaSlice ω) (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)) 2 (μX.prod intervalReference)) ∧
    HasDerivAt (fun t => presentationL2 (μX.prod intervalReference)
      (rawAlpha (wadAlphaSlice ω) (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)))
      (presentationL2 (μX.prod intervalReference)
        (fun z => (alphaNumerator ω d.1 z*denominatorMap (p,q) z-alphaNumerator ω p z*denominatorMap d z)/(denominatorMap (p,q) z)^2)) 0 := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  constructor
  · obtain ⟨a,ha,hMem⟩ := AteApplicationComponents.affine_ratio_local_memLp (μX.prod intervalReference)
      _ _ _ _ hn hm ha hb b0 R hb0 hR hCoeff
    refine ⟨a,ha,?_⟩
    intro t ht
    exact (hMem t ht).ae_eq (Filter.EventuallyEq.symm ((alpha_affine_ratio_ae μX ω p q d hp hd).mono fun z hz => hz t))
  · rw [alpha_affine_L2_curve μX ω p q d hp hd]
    exact AteApplicationComponents.hasDerivAt_L2_affine_ratio (μX.prod intervalReference)
      _ _ _ _ hn hm ha hb b0 R hb0 hR hCoeff
end Papers.GeneralFunctional.WadCoefficientComponents
