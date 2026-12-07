module
public import Papers.GeneralFunctional.WadUniformNuisanceComponents
public import Papers.GeneralFunctional.AttTargetRegularityComponents
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.WadTargetCoefficientComponents
open WadCoefficientComponents WadAlphaFirstComponents

/-- For [the function `q` with type `X × ℝ → ℝ`](hyp:q), and [the object of type `X` `x`](hyp:x), [Integrate the raw target-density section over the unit-interval dose reference at the fixed covariate.](goal).

Names the physical target-density mass of the original continuous-dose section. -/
noncomputable def targetMass {X : Type*} (q : X × ℝ → ℝ) (x : X) : ℝ :=
  ∫ v,q (x,v) ∂intervalReference

/-- Assume [the function `ω` of type `ℝ → ℝ`](hyp:ω); [the function `p` of type `(X × ℝ) × Bool → ℝ`](hyp:p); [the function `q` of type `X × ℝ → ℝ`](hyp:q); [the raw direction densities `d e`](hyp:d,e); [the real parameters `s t`](hyp:s,t); [the evaluation point `z`](hyp:z). Then [Writes the original physical target slice as the joint dose integrand with its physical target mass retained](goal). -/
noncomputable def jointTargetIntegrand {X : Type*} (ω : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ) (d e : RawDirection (X × ℝ) Bool)
    (s t : ℝ) (z : X × ℝ) : ℝ :=
  ((-derivWithin ω (Set.Icc 0 1) z.2*targetMass q z.1)+
    s*(-derivWithin ω (Set.Icc 0 1) z.2*targetMass d.2 z.1)+
    t*(-derivWithin ω (Set.Icc 0 1) z.2*targetMass e.2 z.1))*
    ((gammaNumerator (p,q) z+s*gammaNumerator d z+t*gammaNumerator e z)/
      (denominatorMap (p,q) z+s*denominatorMap d z+t*denominatorMap e z))

/-- With [measurability of `q`](hyp:hq), [The physical target mass is measurable from the original joint target density](goal). -/
lemma target_mass_measurable {X : Type*} [MeasurableSpace X]
    (q : X × ℝ → ℝ) (hq : Measurable q) : Measurable (targetMass q) := by
  have h := WeakIntervalComponents.measurable_interval_integral q hq
    (fun _ => 0) (fun _ => 1) measurable_const measurable_const (fun _ => by norm_num)
  have heq : (fun x => ∫ v in (0 : ℝ)..1,q (x,v))=targetMass q := by
    funext x
    exact interval_integral_reference _
  rwa [heq] at h

/-- Assume [`p` represents the density of `P` relative to `(continuousReference μX)`](hyp:hp); [`q` represents the density of `Q` relative to `(μX.prod intervalReference)`](hyp:hq); [`Q` equals `trainingMarginal P`](hyp:hQ). Then [Every raw target density in an original coupled presentation agrees almost everywhere with the actual binary training marginal](goal). -/
lemma target_density_eq_marginal {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p)
    (hq : RepresentsDensity (μX.prod intervalReference) Q q) (hQ : Q=trainingMarginal P) :
    q=ᵐ[μX.prod intervalReference] (fun z => p (z,false)+p (z,true)) := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod intervalReference) (Measure.count : Measure Bool) P p hp
  have hSum : RepresentsDensity (μX.prod intervalReference) Q (fun z => p (z,false)+p (z,true)) := by
    rw [hQ]
    have hEq : marginalDensity (Measure.count : Measure Bool) p=(fun z => p (z,false)+p (z,true)) := by
      funext z
      exact WadTargetComponents.binary_marginal_formula p z
    rw [← hEq]
    exact hMarg
  exact (ApplicationDensityComponents.density_rn_toReal_ae _ Q q hq).symm.trans
    (ApplicationDensityComponents.density_rn_toReal_ae _ Q _ hSum)

/-- With [membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μX intervalReference Measure.count (wadSliceClass l u Cd) model P Q p q`](hyp:hAd); [the equality `Q = trainingMarginal P`](hyp:hQ), [Original smooth coupled presentations bound the physical raw target density without fixing the candidate covariate marginal](goal). -/
lemma target_density_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model P Q p q)
    (hQ : Q=trainingMarginal P) :
    ∀ᵐ z ∂μX.prod intervalReference,l ≤ q z ∧ q z ≤ 4*u := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  have heq := target_density_eq_marginal μX P Q p q hAd.2.1 hAd.2.2.1 hQ
  have hx := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae
    (hAd.2.2.2.mono fun _ hx => hx.1)
  have hd := (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).ae
    (ae_restrict_mem measurableSet_Icc : ∀ᵐ v ∂intervalReference,v ∈ Set.Icc (0 : ℝ) 1)
  filter_upwards [heq,hx,hd] with z hz hx hd
  rw [hz]
  exact WadSliceComponents.slice_marginal_bounds _ l u Cd hx z.2 hd

/-- Assume [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model P Q p q`)](hyp:hAd), and [the identity `Q=trainingMarginal P`](hyp:hQ). Then [The original physical target mass retains the same lower and upper bounds on almost every covariate fibre](goal).

The conclusion in notation is `∀ᵐ (x : X) ∂μX, l ≤ WadTargetCoefficientComponents.targetMass q x ∧ WadTargetCoefficientComponents.targetMass q x ≤ 4 * u`. -/
lemma target_mass_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model P Q p q)
    (hQ : Q=trainingMarginal P) :
    ∀ᵐ x ∂μX,l ≤ targetMass q x ∧ targetMass q x ≤ 4*u := by
  let : IsProbabilityMeasure intervalReference := ⟨by simp [intervalReference,Real.volume_Icc]⟩
  have hi := DensityPresentationComponents.represented_density_integrable (μX.prod intervalReference) Q q hAd.2.2.1
  have hb := Measure.ae_ae_of_ae_prod (target_density_bounds μX l u Cd model P Q p q hAd hQ)
  filter_upwards [hi.prod_right_ae,hb] with x hix hbx
  have hlo := integral_mono_ae (integrable_const l) hix (hbx.mono fun _ h => h.1)
  have hhi := integral_mono_ae hix (integrable_const (4*u)) (hbx.mono fun _ h => h.2)
  exact ⟨by simpa [targetMass] using hlo,
    by simpa [targetMass] using hhi⟩

/-- With [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(continuousReference μX) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod intervalReference) normK`](hyp:hK); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `(continuousReference μX) (μX.prod intervalReference) normG normK d`](hyp:hd), [The absolute target-density section mass is bounded by the raw direction norm for `μX`-almost every covariate.](goal). -/
lemma direction_target_mass_bound {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d) :
    ∀ᵐ x ∂μX,|targetMass d.2 x| ≤ rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  let N := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hNorm := TargetDifferentialComponents.finite_direction_density_le_norm μX intervalReference (Measure.count : Measure Bool)
    normG normK hG hK d hd
  have hk := Case1FeasibilityComponents.ae_abs_of_top_bound (μX.prod intervalReference) d.2 N hN hNorm.2
  filter_upwards [Measure.ae_ae_of_ae_prod hk] with x hx
  change |∫ v,d.2 (x,v) ∂intervalReference| ≤ N
  rw [← interval_integral_reference]
  exact interval_abs_bound _ N hx

/-- Assume [absolute integrability (`Integrable q (μX.prod intervalReference)`)](hyp:hq); [absolute integrability (`Integrable k (μX.prod intervalReference)`)](hyp:hk). Then [The physical target mass has its exact affine form on one full-measure covariate set for every scalar parameter](goal).

In notation: `∀ᵐ (x : X) ∂μX, ∀ (t : ℝ), WadTargetCoefficientComponents.targetMass (Definitions.affineDensity q k t) x = WadTargetCoefficientComponents.targetMass q x + t * WadTargetCoefficientComponents.targetMass k x`. -/
lemma target_mass_affine_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (q k : X × ℝ → ℝ)
    (hq : Integrable q (μX.prod intervalReference)) (hk : Integrable k (μX.prod intervalReference)) :
    ∀ᵐ x ∂μX,∀ t : ℝ,targetMass (Definitions.affineDensity q k t) x=targetMass q x+t*targetMass k x := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  filter_upwards [hq.prod_right_ae,hk.prod_right_ae] with x hqx hkx
  intro t
  change (∫ v,q (x,v)+t*k (x,v) ∂intervalReference)=(∫ v,q (x,v) ∂intervalReference)+t*(∫ v,k (x,v) ∂intervalReference)
  rw [integral_add hqx (hkx.const_mul t),integral_const_mul]

/-- Assume [`q` is integrable under `(μX.prod intervalReference)`](hyp:hq); [`k` is integrable under `(μX.prod intervalReference)`](hyp:hk); [`h` is integrable under `(μX.prod intervalReference)`](hyp:hh). Then [The physical target mass has its exact two-parameter form on one full-measure covariate set for all parameters](goal). -/
lemma target_mass_two_parameter_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (q k h : X × ℝ → ℝ)
    (hq : Integrable q (μX.prod intervalReference)) (hk : Integrable k (μX.prod intervalReference))
    (hh : Integrable h (μX.prod intervalReference)) :
    ∀ᵐ x ∂μX,∀ s t : ℝ,targetMass (Definitions.twoParameterDensity q k h s t) x=
      targetMass q x+s*targetMass k x+t*targetMass h x := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  filter_upwards [hq.prod_right_ae,hk.prod_right_ae,hh.prod_right_ae] with x hqx hkx hhx
  intro s t
  change (∫ v,q (x,v)+s*k (x,v)+t*h (x,v) ∂intervalReference)=_
  have hqks : Integrable (fun v => q (x,v)+s*k (x,v)) intervalReference := hqx.add (hkx.const_mul s)
  rw [integral_add hqks (hhx.const_mul t),integral_add hqx (hkx.const_mul s),integral_const_mul,integral_const_mul]
  rfl

/-- Assume [integrability expressed by `Integrable q (μX.prod intervalReference)`](hyp:hq), and [integrability expressed by `Integrable d.2 (μX.prod intervalReference)`](hyp:hd), and [integrability expressed by `Integrable e.2 (μX.prod intervalReference)`](hyp:he). Then [The original physical target slice has the exact integrated-mass times rational-regression form on one covariate set for all parameters](goal).

The conclusion in notation is `∀ᵐ (x : X) ∂μX, ∀ (s t : ℝ), WadPhysicalSliceComponents.wadTargetSlice ω x (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t) (Definitions.twoParameterDensity q d.2 e.2 s t) x).1 (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t) (Definitions.twoParameterDensity q d.2 e.2 s t) x).2 = (WadTargetCoefficientComponents.targetMass q x + s * WadTargetCoefficientComponents.targetMass d.2 x + t * WadTargetCoefficientComponents.targetMass e.2 x) * ∫ (v : ℝ) in 0..1, -derivWithin ω (Set.Icc 0 1) v * ((WadCoefficientComponents.gammaNumerator (p, q) (x, v) + s * WadCoefficientComponents.gammaNumerator d (x, v) + t * WadCoefficientComponents.gammaNumerator e (x, v)) / (WadCoefficientComponents.denominatorMap (p, q) (x, v) + s * WadCoefficientComponents.denominatorMap d (x, v) + t * WadCoefficientComponents.denominatorMap e (x, v)))`. -/
lemma target_slice_two_parameter_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (ω : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ) (d e : RawDirection (X × ℝ) Bool)
    (hq : Integrable q (μX.prod intervalReference)) (hd : Integrable d.2 (μX.prod intervalReference))
    (he : Integrable e.2 (μX.prod intervalReference)) :
    ∀ᵐ x ∂μX,∀ s t : ℝ,
      WadPhysicalSliceComponents.wadTargetSlice ω x
        (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
          (Definitions.twoParameterDensity q d.2 e.2 s t) x).1
        (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
          (Definitions.twoParameterDensity q d.2 e.2 s t) x).2=
      (targetMass q x+s*targetMass d.2 x+t*targetMass e.2 x)*
        (∫ v in (0 : ℝ)..1,-derivWithin ω (Set.Icc 0 1) v*
          ((gammaNumerator (p,q) (x,v)+s*gammaNumerator d (x,v)+t*gammaNumerator e (x,v))/
            (denominatorMap (p,q) (x,v)+s*denominatorMap d (x,v)+t*denominatorMap e (x,v)))) := by
  filter_upwards [target_mass_two_parameter_ae μX q d.2 e.2 hq hd he] with x hx
  intro s t
  change targetMass (Definitions.twoParameterDensity q d.2 e.2 s t) x*
    (∫ v in (0 : ℝ)..1,-derivWithin ω (Set.Icc 0 1) v*
      continuousGammaSlice x (fun dy : ℝ × Bool => Definitions.twoParameterDensity p d.1 e.1 s t ((x,dy.1),dy.2)) v)=_
  rw [hx s t]
  congr 1
  apply intervalIntegral.integral_congr
  intro v _hv
  have hγ := congrFun (LinearRatioRegularityComponents.two_parameter_curve (gammaNumerator (X := X)) denominatorMap p q d e s t) (x,v)
  exact congrArg (fun a : ℝ => -derivWithin ω (Set.Icc 0 1) v*a) hγ

/-- Assume [absolute integrability (`Integrable q (μX.prod intervalReference)`)](hyp:hq); [absolute integrability (`Integrable d.2 (μX.prod intervalReference)`)](hyp:hd); [absolute integrability (`Integrable e.2 (μX.prod intervalReference)`)](hyp:he). Then [The actual original slice target equals the joint dose-integral representation almost everywhere simultaneously for all parameters](goal).

In notation: `∀ᵐ (x : X) ∂μX, ∀ (s t : ℝ), WadPhysicalSliceComponents.wadTargetSlice ω x (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t) (Definitions.twoParameterDensity q d.2 e.2 s t) x).1 (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t) (Definitions.twoParameterDensity q d.2 e.2 s t) x).2 = ∫ (v : ℝ), WadTargetCoefficientComponents.jointTargetIntegrand ω p q d e s t (x, v) ∂intervalReference`. -/
lemma target_slice_joint_integral_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (ω : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ) (d e : RawDirection (X × ℝ) Bool)
    (hq : Integrable q (μX.prod intervalReference)) (hd : Integrable d.2 (μX.prod intervalReference))
    (he : Integrable e.2 (μX.prod intervalReference)) :
    ∀ᵐ x ∂μX,∀ s t : ℝ,
      WadPhysicalSliceComponents.wadTargetSlice ω x
        (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
          (Definitions.twoParameterDensity q d.2 e.2 s t) x).1
        (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
          (Definitions.twoParameterDensity q d.2 e.2 s t) x).2=
      ∫ v,jointTargetIntegrand ω p q d e s t (x,v) ∂intervalReference := by
  filter_upwards [target_slice_two_parameter_ae μX ω p q d e hq hd he] with x hx
  intro s t
  rw [hx s t,interval_integral_reference,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun v => by dsimp only [jointTargetIntegrand];ring

/-- Assume [positivity `0 < l`](hyp:hl), and [C1 regularity on the closed unit interval, unit-interval density normalization, and zero values at both endpoints (`WadWeight ω`)](hyp:hω), and [nonnegativity `0 ≤ B`](hyp:hB), and [the quantified bounds and implications `∀ v,|derivWithin ω (Set.Icc 0 1) v| ≤ B`](hyp:hWeight), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model P Q p q`)](hyp:hAd), and [the identity `Q=trainingMarginal P`](hyp:hQ), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d`)](hyp:hd), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e`)](hyp:he). Then [There is one positive uniform bound for the measurable base and two-direction regression numerators, denominators and weighted target-mass coefficients; almost everywhere the base denominator is at least l and the absolute values of all nine coefficients are bounded by that constant](goal).

Original coupled bases and finite directions give measurable uniformly bounded coefficients for the actual physical weighted dose integrand.

The conclusion in notation is `∃ R, 0 < R ∧ Measurable (WadCoefficientComponents.gammaNumerator (p, q)) ∧ Measurable (WadCoefficientComponents.denominatorMap (p, q)) ∧ (Measurable fun z => -derivWithin ω (Set.Icc 0 1) z.2 * WadTargetCoefficientComponents.targetMass q z.1) ∧ Measurable (WadCoefficientComponents.gammaNumerator d) ∧ Measurable (WadCoefficientComponents.denominatorMap d) ∧ Measurable (WadCoefficientComponents.gammaNumerator e) ∧ Measurable (WadCoefficientComponents.denominatorMap e) ∧ (Measurable fun z => -derivWithin ω (Set.Icc 0 1) z.2 * WadTargetCoefficientComponents.targetMass d.2 z.1) ∧ (Measurable fun z => -derivWithin ω (Set.Icc 0 1) z.2 * WadTargetCoefficientComponents.targetMass e.2 z.1) ∧ ∀ᵐ (z : X × ℝ) ∂μX.prod intervalReference, l ≤ WadCoefficientComponents.denominatorMap (p, q) z ∧ |WadCoefficientComponents.gammaNumerator (p, q) z| ≤ R ∧ |WadCoefficientComponents.denominatorMap (p, q) z| ≤ R ∧ |-derivWithin ω (Set.Icc 0 1) z.2 * WadTargetCoefficientComponents.targetMass q z.1| ≤ R ∧ |WadCoefficientComponents.gammaNumerator d z| ≤ R ∧ |WadCoefficientComponents.denominatorMap d z| ≤ R ∧ |WadCoefficientComponents.gammaNumerator e z| ≤ R ∧ |WadCoefficientComponents.denominatorMap e z| ≤ R ∧ |-derivWithin ω (Set.Icc 0 1) z.2 * WadTargetCoefficientComponents.targetMass d.2 z.1| ≤ R ∧ |-derivWithin ω (Set.Icc 0 1) z.2 * WadTargetCoefficientComponents.targetMass e.2 z.1| ≤ R`. -/
lemma weighted_coefficients {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (B : ℝ) (hB : 0 ≤ B) (hWeight : ∀ v,|derivWithin ω (Set.Icc 0 1) v| ≤ B)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model P Q p q)
    (hQ : Q=trainingMarginal P)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d e : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d)
    (he : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e) :
    ∃ R : ℝ,0 < R ∧ Measurable (gammaNumerator (p,q)) ∧ Measurable (denominatorMap (p,q)) ∧
      Measurable (fun z : X × ℝ => -derivWithin ω (Set.Icc 0 1) z.2*targetMass q z.1) ∧
      Measurable (gammaNumerator d) ∧ Measurable (denominatorMap d) ∧
      Measurable (gammaNumerator e) ∧ Measurable (denominatorMap e) ∧
      Measurable (fun z : X × ℝ => -derivWithin ω (Set.Icc 0 1) z.2*targetMass d.2 z.1) ∧
      Measurable (fun z : X × ℝ => -derivWithin ω (Set.Icc 0 1) z.2*targetMass e.2 z.1) ∧
      ∀ᵐ z ∂μX.prod intervalReference,l ≤ denominatorMap (p,q) z ∧
        |gammaNumerator (p,q) z| ≤ R ∧ |denominatorMap (p,q) z| ≤ R ∧
        |-derivWithin ω (Set.Icc 0 1) z.2*targetMass q z.1| ≤ R ∧
        |gammaNumerator d z| ≤ R ∧ |denominatorMap d z| ≤ R ∧
        |gammaNumerator e z| ≤ R ∧ |denominatorMap e z| ≤ R ∧
        |-derivWithin ω (Set.Icc 0 1) z.2*targetMass d.2 z.1| ≤ R ∧
        |-derivWithin ω (Set.Icc 0 1) z.2*targetMass e.2 z.1| ≤ R := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  let C := 1+4*|u| * (1+B)
  let Nd := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
  let Ne := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK e
  let D := 2*(1+B)*Nd
  let E := 2*(1+B)*Ne
  let W := B*(4*|u|)
  let Kd := B*Nd
  let Ke := B*Ne
  let R := 1+C+D+E+W+Kd+Ke
  have hNd : 0 ≤ Nd := ENNReal.toReal_nonneg
  have hNe : 0 ≤ Ne := ENNReal.toReal_nonneg
  have hC : 0 ≤ C := by dsimp only [C];positivity
  have hD : 0 ≤ D := by dsimp only [D];positivity
  have hE : 0 ≤ E := by dsimp only [E];positivity
  have hW : 0 ≤ W := by dsimp only [W];positivity
  have hKd : 0 ≤ Kd := by dsimp only [Kd];positivity
  have hKe : 0 ≤ Ke := by dsimp only [Ke];positivity
  have hR : 0 < R := by dsimp only [R];positivity
  have hRC : C ≤ R := by dsimp only [R];linarith only [hC,hD,hE,hW,hKd,hKe]
  have hRD : D ≤ R := by dsimp only [R];linarith only [hC,hD,hE,hW,hKd,hKe]
  have hRE : E ≤ R := by dsimp only [R];linarith only [hC,hD,hE,hW,hKd,hKe]
  have hRW : W ≤ R := by dsimp only [R];linarith only [hC,hD,hE,hW,hKd,hKe]
  have hRKd : Kd ≤ R := by dsimp only [R];linarith only [hC,hD,hE,hW,hKd,hKe]
  have hRKe : Ke ≤ R := by dsimp only [R];linarith only [hC,hD,hE,hW,hKd,hKe]
  have hdf : Measurable (fun z : X × ℝ => -derivWithin ω (Set.Icc 0 1) z.2) :=
    ((WadTargetComponents.weight_derivative_measurable ω hω).comp measurable_snd).neg
  refine ⟨R,hR,hAd.2.1.1.comp (measurable_id.prodMk measurable_const),
    (hAd.2.1.1.comp (measurable_id.prodMk measurable_const)).add (hAd.2.1.1.comp (measurable_id.prodMk measurable_const)),
    hdf.mul ((target_mass_measurable q hAd.2.2.1.1).comp measurable_fst),
    hd.1.comp (measurable_id.prodMk measurable_const),
    (hd.1.comp (measurable_id.prodMk measurable_const)).add (hd.1.comp (measurable_id.prodMk measurable_const)),
    he.1.comp (measurable_id.prodMk measurable_const),
    (he.1.comp (measurable_id.prodMk measurable_const)).add (he.1.comp (measurable_id.prodMk measurable_const)),
    hdf.mul ((target_mass_measurable d.2 hd.2.2.1).comp measurable_fst),
    hdf.mul ((target_mass_measurable e.2 he.2.2.1).comp measurable_fst),?_⟩
  have hcd := WadUniformDerivativeComponents.separate_coefficients μX l u Cd hl ω B hB hWeight model P Q p q hAd normG normK hG hK d hd
  have hce := WadUniformDerivativeComponents.separate_coefficients μX l u Cd hl ω B hB hWeight model P Q p q hAd normG normK hG hK e he
  have hqMass := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae
    (target_mass_bounds μX l u Cd model P Q p q hAd hQ)
  have hdMass := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae
    (direction_target_mass_bound μX normG normK hG hK d hd)
  have heMass := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae
    (direction_target_mass_bound μX normG normK hG hK e he)
  filter_upwards [hcd,hce,hqMass,hdMass,heMass] with z hz hez hqz hdz hezMass
  refine ⟨hz.1,hz.2.1.trans hRC,hz.2.2.2.1.trans hRC,?_,hz.2.2.2.2.1.trans hRD,
    hz.2.2.2.2.2.2.trans hRD,hez.2.2.2.2.1.trans hRE,hez.2.2.2.2.2.2.trans hRE,?_,?_⟩
  · rw [abs_mul,abs_neg,abs_of_nonneg (hl.le.trans hqz.1)]
    exact (mul_le_mul (hWeight z.2) (hqz.2.trans (by linarith [le_abs_self u])) (hl.le.trans hqz.1) hB).trans hRW
  · rw [abs_mul,abs_neg]
    exact (mul_le_mul (hWeight z.2) hdz (abs_nonneg _) hB).trans hRKd
  · rw [abs_mul,abs_neg]
    exact (mul_le_mul (hWeight z.2) hezMass (abs_nonneg _) hB).trans hRKe

/-- Assume [positivity of `l`](hyp:hl); [continuous differentiability of the weight on the unit interval, unit-interval density normalization, and zero endpoint values (`WadWeight ω`)](hyp:hω); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX intervalReference Measure.count (wadSliceClass l u Cd) model P Q p q`)](hyp:hAd); [the equality `Q = trainingMarginal P`](hyp:hQ); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × ℝ) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × ℝ) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d`)](hyp:hd); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e`)](hyp:he). Then [The actual physical joint dose integrand has one common differentiated rectangle with parameter-independent integrable envelopes](goal). -/
lemma joint_integrand_rectangle_data {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model P Q p q)
    (hQ : Q=trainingMarginal P)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d e : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d)
    (he : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e) :
    ∃ δ : ℝ,0 < δ ∧ ∃ B0 B1 B2 : X × ℝ → ℝ,
      Integrable B0 (μX.prod intervalReference) ∧ Integrable B1 (μX.prod intervalReference) ∧ Integrable B2 (μX.prod intervalReference) ∧
      (∀ s t : ℝ,|s| ≤ δ → |t| ≤ δ →
        AEStronglyMeasurable (jointTargetIntegrand ω p q d e s t) (μX.prod intervalReference) ∧
        AEStronglyMeasurable (fun z => deriv (fun v => jointTargetIntegrand ω p q d e s v z) t) (μX.prod intervalReference) ∧
        AEStronglyMeasurable (fun z => deriv (fun u => deriv (fun v => jointTargetIntegrand ω p q d e u v z) t) s) (μX.prod intervalReference)) ∧
      (∀ᵐ z ∂μX.prod intervalReference,∀ s t : ℝ,|s| ≤ δ → |t| ≤ δ →
        HasDerivAt (fun v => jointTargetIntegrand ω p q d e s v z) (deriv (fun v => jointTargetIntegrand ω p q d e s v z) t) t ∧
        HasDerivAt (fun u => deriv (fun v => jointTargetIntegrand ω p q d e u v z) t)
          (deriv (fun u => deriv (fun v => jointTargetIntegrand ω p q d e u v z) t) s) s ∧
        |jointTargetIntegrand ω p q d e s t z| ≤ B0 z ∧
        |deriv (fun v => jointTargetIntegrand ω p q d e s v z) t| ≤ B1 z ∧
        |deriv (fun u => deriv (fun v => jointTargetIntegrand ω p q d e u v z) t) s| ≤ B2 z) := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  obtain ⟨B,hB,hWeight⟩ := WadTargetComponents.weight_derivative_bound ω hω
  obtain ⟨R,hR,hn,hm,hw,had,hbd,hae,hbe,hkd,hke,hCoeff⟩ :=
    weighted_coefficients μX l u Cd hl ω hω B hB.le hWeight model P Q p q hAd hQ normG normK hG hK d e hd he
  exact AttTargetRegularityComponents.weighted_ratio_rectangle_data (μX.prod intervalReference)
    _ _ _ _ _ _ _ _ _ hn hm hw had hbd hae hbe hkd hke R l hR hl hCoeff
end Papers.GeneralFunctional.WadTargetCoefficientComponents
