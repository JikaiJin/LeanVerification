module
public import Papers.GeneralFunctional.WadTargetRegularityComponents
public import Papers.GeneralFunctional.DsTargetHessianComponents
public import Papers.GeneralFunctional.AttTargetHessianComponents
@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.WadHessianIntegralComponents
open WadCoefficientComponents WadTargetCoefficientComponents WadTargetRegularityComponents

/-- Assume [the function `ω` of type `ℝ → ℝ`](hyp:ω); [the function `p` of type `(X × ℝ) × Bool → ℝ`](hyp:p); [the function `q` of type `X × ℝ → ℝ`](hyp:q); [the raw direction densities `d e`](hyp:d,e); [the evaluation point `z`](hyp:z). Then [Names the full physical WAD mixed integrand with both changing-target mass cross terms retained](goal). -/
noncomputable def wadTargetMixedIntegrand {X : Type*} (ω : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ) (d e : RawDirection (X × ℝ) Bool) (z : X × ℝ) : ℝ :=
  let n := gammaNumerator (p,q) z
  let m := denominatorMap (p,q) z
  let ad := gammaNumerator d z
  let bd := denominatorMap d z
  let ae := gammaNumerator e z
  let be := denominatorMap e z
  let w := -derivWithin ω (Set.Icc 0 1) z.2*targetMass q z.1
  let kd := -derivWithin ω (Set.Icc 0 1) z.2*targetMass d.2 z.1
  let ke := -derivWithin ω (Set.Icc 0 1) z.2*targetMass e.2 z.1
  kd*((ae*m-n*be)/m^2)+ke*((ad*m-n*bd)/m^2)+
    w*((2*n*bd*be-ad*m*be-ae*m*bd)/m^3)

/-- Assume [`denominatorMap (p,q) z` differs from `0`](hyp:hm). Then [The actual joint mixed partial at the origin equals the full physical mixed integrand wherever the original dose marginal is nonzero](goal). -/
lemma joint_target_second_formula {X : Type*} (ω : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ) (d e : RawDirection (X × ℝ) Bool)
    (z : X × ℝ) (hm : denominatorMap (p,q) z ≠ 0) :
    deriv (fun s => deriv (fun t => jointTargetIntegrand ω p q d e s t z) 0) 0=wadTargetMixedIntegrand ω p q d e z := by
  have h := AteTargetRegularityComponents.weighted_affine_ratio_mixed_partial
    (gammaNumerator (p,q) z) (denominatorMap (p,q) z) (gammaNumerator d z) (denominatorMap d z)
    (gammaNumerator e z) (denominatorMap e z)
    (-derivWithin ω (Set.Icc 0 1) z.2*targetMass q z.1)
    (-derivWithin ω (Set.Icc 0 1) z.2*targetMass d.2 z.1)
    (-derivWithin ω (Set.Icc 0 1) z.2*targetMass e.2 z.1) 0 0 (by simpa using hm)
  simpa only [jointTargetIntegrand,wadTargetMixedIntegrand,zero_mul,add_zero] using h.deriv

/-- Assume [positivity of `l`](hyp:hl); [continuous differentiability of the weight on the unit interval, unit-interval density normalization, and zero endpoint values (`WadWeight ω`)](hyp:hω); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX intervalReference Measure.count (wadSliceClass l u Cd) model P Q p q`)](hyp:hAd); [the equality `Q = trainingMarginal P`](hyp:hQ); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × ℝ) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × ℝ) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d`)](hyp:hd); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e`)](hyp:he). Then [Both the actual joint mixed derivative and the physical mixed integrand are integrable and agree almost everywhere before Fubini](goal).

In notation: `Integrable (fun z => deriv (fun s => deriv (fun t => WadTargetCoefficientComponents.jointTargetIntegrand ω p q d e s t z) 0) 0) (μX.prod intervalReference) ∧ Integrable (WadHessianIntegralComponents.wadTargetMixedIntegrand ω p q d e) (μX.prod intervalReference) ∧ (fun z => deriv (fun s => deriv (fun t => WadTargetCoefficientComponents.jointTargetIntegrand ω p q d e s t z) 0) 0) =ᵐ[μX.prod intervalReference] WadHessianIntegralComponents.wadTargetMixedIntegrand ω p q d e`. -/
lemma mixed_integrand_integrable {X : Type*} [MeasurableSpace X]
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
    Integrable (fun z => deriv (fun s => deriv (fun t => jointTargetIntegrand ω p q d e s t z) 0) 0) (μX.prod intervalReference) ∧
    Integrable (wadTargetMixedIntegrand ω p q d e) (μX.prod intervalReference) ∧
    (fun z => deriv (fun s => deriv (fun t => jointTargetIntegrand ω p q d e s t z) 0) 0)=ᵐ[μX.prod intervalReference]
      wadTargetMixedIntegrand ω p q d e := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  obtain ⟨δ,hδ,B0,B1,B2,_hB0,_hB1,hB2,hMeas,hAE⟩ := joint_integrand_rectangle_data μX l u Cd hl ω hω model P Q p q hAd hQ normG normK hG hK d e hd he
  have h0 : |(0 : ℝ)| ≤ δ := by simpa using hδ.le
  have hI : Integrable (fun z => deriv (fun s => deriv (fun t => jointTargetIntegrand ω p q d e s t z) 0) 0) (μX.prod intervalReference) :=
    hB2.mono' (hMeas 0 0 h0 h0).2.2 (hAE.mono fun z hz => by
      simpa only [Real.norm_eq_abs] using (hz 0 0 h0 h0).2.2.2.2)
  obtain ⟨B,hB,hWeight⟩ := WadTargetComponents.weight_derivative_bound ω hω
  obtain ⟨_R,_hR,_hn,_hm,_hw,_had,_hbd,_hae,_hbe,_hkd,_hke,hCoeff⟩ :=
    weighted_coefficients μX l u Cd hl ω hω B hB.le hWeight model P Q p q hAd hQ normG normK hG hK d e hd he
  have hEq : (fun z => deriv (fun s => deriv (fun t => jointTargetIntegrand ω p q d e s t z) 0) 0)=ᵐ[μX.prod intervalReference]
      wadTargetMixedIntegrand ω p q d e := hCoeff.mono fun z hz =>
    joint_target_second_formula ω p q d e z (ne_of_gt (hl.trans_le hz.1))
  exact ⟨hI,hI.congr hEq,hEq⟩

/-- Assume [positivity `0 < l`](hyp:hl), and [C1 regularity on the closed unit interval, unit-interval density normalization, and zero values at both endpoints (`WadWeight ω`)](hyp:hω), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model P Q p q`)](hyp:hAd), and [the identity `Q=trainingMarginal P`](hyp:hQ), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d`)](hyp:hd), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e`)](hyp:he). Then [The genuine original scalar slice mixed derivative equals the dose integral of the physical mixed integrand almost everywhere](goal).

The conclusion in notation is `sliceTargetSecond (WadPhysicalSliceComponents.wadTargetSlice ω) p q d e =ᵐ[μX] fun x => ∫ (v : ℝ), WadHessianIntegralComponents.wadTargetMixedIntegrand ω p q d e (x, v) ∂intervalReference`. -/
lemma slice_target_second_integral {X : Type*} [MeasurableSpace X]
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
    sliceTargetSecond (WadPhysicalSliceComponents.wadTargetSlice ω) p q d e=ᵐ[μX]
      (fun x => ∫ v,wadTargetMixedIntegrand ω p q d e (x,v) ∂intervalReference) := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  obtain ⟨δ0,hδ0,B0,B1,B2,hB0,hB1,hB2,_hJM,hJA⟩ := joint_integrand_rectangle_data μX l u Cd hl ω hω model P Q p q hAd hQ normG normK hG hK d e hd he
  obtain ⟨δ1,hδ1,hFM⟩ := wad_fibre_measurable_data μX l u Cd hl ω hω model P Q p q hAd hQ normG normK hG hK d e hd he
  have hPhi := target_slice_joint_integral_ae μX ω p q d e
    (DensityPresentationComponents.represented_density_integrable (μX.prod intervalReference) Q q hAd.2.2.1) hd.2.2.2.1 he.2.2.2.1
  have hMixed := mixed_integrand_integrable μX l u Cd hl ω hω model P Q p q hAd hQ normG normK hG hK d e hd he
  let a := min δ0 δ1
  have ha : 0 < a := lt_min hδ0 hδ1
  filter_upwards [hB0.prod_right_ae,hB1.prod_right_ae,hB2.prod_right_ae,Measure.ae_ae_of_ae_prod hJA,
    hFM,hPhi,Measure.ae_ae_of_ae_prod hMixed.2.2] with x hB0x hB1x hB2x hAx hMx hPhix hEqx
  have hMeas : ∀ s t : ℝ,|s| ≤ a → |t| ≤ a →
      AEStronglyMeasurable (fun v => jointTargetIntegrand ω p q d e s t (x,v)) intervalReference ∧
      AEStronglyMeasurable (fun v => deriv (fun b => jointTargetIntegrand ω p q d e s b (x,v)) t) intervalReference ∧
      AEStronglyMeasurable (fun v => deriv (fun c => deriv (fun b => jointTargetIntegrand ω p q d e c b (x,v)) t) s) intervalReference := by
    intro s t hs ht
    exact hMx s t (hs.trans (min_le_right _ _)) (ht.trans (min_le_right _ _))
  have hAE := hAx.mono fun v hv => fun (s t : ℝ) (hs : |s| ≤ a) (ht : |t| ≤ a) => hv s t (hs.trans (min_le_left _ _)) (ht.trans (min_le_left _ _))
  obtain ⟨_hI0,_hI1,_hI2,_hD,hDD,_hN0,_hN1,_hN2⟩ := rectangle_integral_data intervalReference
    (fun s t v => jointTargetIntegrand ω p q d e s t (x,v)) (fun v => B0 (x,v)) (fun v => B1 (x,v)) (fun v => B2 (x,v)) a a
    hB0x hB1x hB2x hMeas hAE 0 0 (by simpa using ha) (by simpa using ha)
  have hOuterEq : (fun s => deriv (fun t => WadPhysicalSliceComponents.wadTargetSlice ω x
      (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t) x).1
      (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t) x).2) 0)=ᶠ[𝓝 (0 : ℝ)]
      (fun s => deriv (fun t => ∫ v,jointTargetIntegrand ω p q d e s t (x,v) ∂intervalReference) 0) :=
    Eventually.of_forall (fun s => congrArg (fun g : ℝ → ℝ => deriv g 0) (funext fun t => hPhix s t))
  have hActual := hDD.congr_of_eventuallyEq hOuterEq
  exact hActual.deriv.trans (integral_congr_ae hEqx)

/-- With [strict positivity of `l`](hyp:hl); [a C1 probability-density weight on the unit interval that vanishes at both endpoints for `ω`](hyp:hω); [for every `PQ ∈ model`, the equality `PQ.2 = trainingMarginal PQ.1`](hyp:hNoShift); [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(continuousReference μX) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod intervalReference) normK`](hyp:hK); [absolute integrability of the raw slice integrand and equality of its integral with the actual target at every admissible presentation for `μX intervalReference Measure.count (wadSliceClass l u Cd) model (wadLinearMap ω) γ (WadPhysicalSliceComponents.wadTargetSlice ω)`](hyp:hRep); [admissibility and both anchor-density distances bounded by the neighborhood radius for `μX intervalReference Measure.count (wadSliceClass l u Cd) model phat qhat r P Q p q`](hyp:hBase); [finite direction size and a positive feasible segment at the specified base for `μX intervalReference Measure.count (wadSliceClass l u Cd) model phat qhat normG normK r P Q p q d`](hyp:hd); [finite direction size and a positive feasible segment at the specified base for `μX intervalReference Measure.count (wadSliceClass l u Cd) model phat qhat normG normK r P Q p q e`](hyp:he); [a positive presented rectangle whose two density distances remain within the anchor neighborhood for `μX intervalReference Measure.count (wadSliceClass l u Cd) model phat qhat r P Q p q d e`](hyp:hRect), [The genuine statistical integral-target Hessian equals a joint reference integral after absolute integrability and fibre differentiation are proved](goal). -/
lemma target_second_integral {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (hNoShift : ∀ PQ ∈ model,PQ.2=trainingMarginal PQ.1)
    (phat : (X × ℝ) × Bool → ℝ) (qhat : X × ℝ → ℝ)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK) (r : ℝ)
    (γ : ProbabilityMeasure ((X × ℝ) × Bool) → X × ℝ → ℝ)
    (hRep : Assumptions.TargetSliceIntegral μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model (wadLinearMap ω) γ (WadPhysicalSliceComponents.wadTargetSlice ω))
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hBase : RegularBase μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model phat qhat r P Q p q)
    (d e : RawDirection (X × ℝ) Bool)
    (hd : LocalDirection μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model phat qhat normG normK r P Q p q d)
    (he : LocalDirection μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model phat qhat normG normK r P Q p q e)
    (hRect : RegularRectangle μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model phat qhat r P Q p q d e) :
    Integrable (wadTargetMixedIntegrand ω p q d e) (μX.prod intervalReference) ∧
    targetSecondRaw μX intervalReference (Measure.count : Measure Bool) P Q
      (Definitions.CsTargetFunctional (wadLinearMap ω) γ) d e=
      ∫ z,wadTargetMixedIntegrand ω p q d e z ∂μX.prod intervalReference := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  have hQ := hNoShift (P,Q) hBase.1.1
  have hI := (mixed_integrand_integrable μX l u Cd hl ω hω model P Q p q hBase.1 hQ normG normK hG hK d e hd.1 he.1).2.1
  have hSlice := slice_target_second_integral μX l u Cd hl ω hω model P Q p q hBase.1 hQ normG normK hG hK d e hd.1 he.1
  have hDom := slice_differentiation_under_integral μX l u Cd hl ω hω model phat qhat normG normK hG hK r hNoShift
  have hSecond := Case1GapComponents.target_second_as_slice_integral μX intervalReference (Measure.count : Measure Bool)
    (wadSliceClass l u Cd) model phat qhat normG normK r (wadLinearMap ω) γ (WadPhysicalSliceComponents.wadTargetSlice ω)
    hRep hDom P Q p q d e hBase hd he hRect
  exact ⟨hI,hSecond.trans ((integral_congr_ae hSlice).trans (integral_prod _ hI).symm)⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint concrete_actual_target_second_integral in WadHessianIntegralComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hp), and [positive lower and upper anchor-density bounds holding almost everywhere under the continuous-dose binary-outcome reference (`Assumptions.WadAnchorDensityBounds μX phat l u`)](hyp:hb), and [positive dose-derivative budget, C1 dose sections, and the stated within-derivative cap at every covariate and outcome (`Assumptions.WadAnchorDensityDerivative phat Cd`)](hyp:hdAnchor), and [C1 regularity on the closed unit interval, unit-interval density normalization, and zero values at both endpoints (`WadWeight ω`)](hyp:hω), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK). Then [At every regular base and admitted ordered local-direction pair in the smooth coupled WAD model, the full physical mixed target integrand is integrable and its reference integral equals the actual fixed weak WAD target Hessian](goal).

The actual original fixed weak WAD target Hessian equals the full physical joint mixed integral on the unchanged smooth coupled model.

The conclusion in notation is `have pSelected := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat; have qSelected := applicationDensity (μX.prod intervalReference) fun x => True; have laws := applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat rModel (l / 2) (2 * u); have smooth := {P | P ∈ laws ∧ ∀ᵐ (x : X) ∂μX, (fun dy => pSelected P ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd}; have model := noShiftLocalModel smooth; have χActual := fun P _Q => Definitions.WadTarget μX P ω; ∀ (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ)) (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ), RegularBase μX intervalReference Measure.count (wadSliceClass l u Cd) model (pSelected Phat) (qSelected (trainingMarginal Phat)) rReg P Q p q → ∀ (d e : RawDirection (X × ℝ) Bool), LocalDirection μX intervalReference Measure.count (wadSliceClass l u Cd) model (pSelected Phat) (qSelected (trainingMarginal Phat)) normG normK rReg P Q p q d → LocalDirection μX intervalReference Measure.count (wadSliceClass l u Cd) model (pSelected Phat) (qSelected (trainingMarginal Phat)) normG normK rReg P Q p q e → RegularRectangle μX intervalReference Measure.count (wadSliceClass l u Cd) model (pSelected Phat) (qSelected (trainingMarginal Phat)) rReg P Q p q d e → Integrable (WadHessianIntegralComponents.wadTargetMixedIntegrand ω p q d e) (μX.prod intervalReference) ∧ targetSecondRaw μX intervalReference Measure.count P Q χActual d e = ∫ (z : X × ℝ), WadHessianIntegralComponents.wadTargetMixedIntegrand ω p q d e z ∂μX.prod intervalReference`. -/
lemma concrete_actual_target_second_integral {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd rModel rReg : ℝ)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hdAnchor : Assumptions.WadAnchorDensityDerivative phat Cd)
    (ω : ℝ → ℝ) (hω : WadWeight ω)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK) :
    let pSelected := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let qSelected := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let laws := applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat rModel (l/2) (2*u)
    let smooth := {P ∈ laws | ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => pSelected P ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd}
    let model := noShiftLocalModel smooth
    let χActual := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
    ∀ P Q p q,RegularBase μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model
      (pSelected Phat) (qSelected (trainingMarginal Phat)) rReg P Q p q →
    ∀ d e,LocalDirection μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model
      (pSelected Phat) (qSelected (trainingMarginal Phat)) normG normK rReg P Q p q d →
      LocalDirection μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model
        (pSelected Phat) (qSelected (trainingMarginal Phat)) normG normK rReg P Q p q e →
      RegularRectangle μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model
        (pSelected Phat) (qSelected (trainingMarginal Phat)) rReg P Q p q d e →
      Integrable (wadTargetMixedIntegrand ω p q d e) (μX.prod intervalReference) ∧
      targetSecondRaw μX intervalReference (Measure.count : Measure Bool) P Q χActual d e=
        ∫ z,wadTargetMixedIntegrand ω p q d e z ∂μX.prod intervalReference := by
  dsimp only
  let pSelected := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
  let qSelected := applicationDensity (μX.prod intervalReference) (fun _ => True)
  let laws := applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat rModel (l/2) (2*u)
  let model := noShiftLocalModel {P ∈ laws | ∀ᵐ x ∂μX,
    (fun dy : ℝ × Bool => pSelected P ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd}
  let γ := fun P => Definitions.selectedGamma continuousGammaSlice (pSelected P)
  let χActual := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
  have hNoShift : ∀ PQ ∈ model,PQ.2=trainingMarginal PQ.1 := by intro PQ hPQ;exact hPQ.2
  have hRep := WadPhysicalSliceComponents.concrete_target_slice_representation μX Phat phat hp l u Cd rModel hb hdAnchor ω hω
  have hEq : ∀ PQ ∈ model,χActual PQ.1 PQ.2=Definitions.CsTargetFunctional (wadLinearMap ω) γ PQ.1 PQ.2 :=
    WadTargetComponents.concrete_actual_target_agreement μX Phat phat hp l u Cd rModel hb hdAnchor ω hω
  intro P Q p q hBase d e hd he hRect
  have hIntegral := target_second_integral μX l u Cd hb.1 ω hω model hNoShift
    (pSelected Phat) (qSelected (trainingMarginal Phat)) normG normK hG hK rReg γ hRep P Q p q hBase d e hd he hRect
  have hActual := DsTargetHessianComponents.target_second_congr_on_rectangle μX intervalReference (Measure.count : Measure Bool)
    (wadSliceClass l u Cd) model (pSelected Phat) (qSelected (trainingMarginal Phat)) rReg χActual
    (Definitions.CsTargetFunctional (wadLinearMap ω) γ) hEq P Q p q d e hRect
  exact ⟨hIntegral.1,hActual.trans hIntegral.2⟩
end Papers.GeneralFunctional.WadHessianIntegralComponents
