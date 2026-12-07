module
public import Papers.GeneralFunctional.DsRieszComponents
public import Papers.GeneralFunctional.AttRawDirectionComponents
public import Papers.GeneralFunctional.Helpers.NoShiftCoupling
@[expose] public section
open MeasureTheory Filter
namespace Papers.GeneralFunctional.DsRawDirectionComponents

universe v

/-- For [the function `p` with input and output type `Z × Bool → ℝ`](hyp:p); [the function `a` with input and output type `Z → ℝ`](hyp:a), [Defines proportional binary joint perturbations with their matching physical covariate marginal companion](goal). -/
def proportionalDirection {Z : Type*} (p : Z × Bool → ℝ) (a : Z → ℝ) : RawDirection Z Bool :=
  (fun o => a o.1*p o,fun z => a z*(p (z,false)+p (z,true)))

/-- Assume [the function `p` of type `Z × Bool → ℝ`](hyp:p); [the function `a` of type `Z → ℝ`](hyp:a). Then [Defines opposite binary-cell mean perturbations with an identically zero physical target companion](goal). -/
def meanDirection {Z : Type*} (p : Z × Bool → ℝ) (a : Z → ℝ) : RawDirection Z Bool :=
  (fun o => (if o.2 then (1 : ℝ) else -1)*a o.1*(p (o.1,false)+p (o.1,true)),0)

/-- [The raw proportional joint curve is the original density multiplied by its exact common scale at every point](goal). -/
lemma proportional_joint_curve {Z : Type*} (p : Z × Bool → ℝ) (a : Z → ℝ) (t : ℝ) (o : Z × Bool) :
    Definitions.affineDensity p (proportionalDirection p a).1 t o=(1+t*a o.1)*p o := by
  change p o+t*(a o.1*p o)=(1+t*a o.1)*p o
  ring

/-- [Both binary cells have the same exact marginal scale along the proportional raw direction](goal). -/
lemma proportional_marginal_curve {Z : Type*} (p : Z × Bool → ℝ) (a : Z → ℝ) (t : ℝ) (z : Z) :
    DsNuisanceRegularityComponents.binaryMarginalMap (Definitions.affineDensity p (proportionalDirection p a).1 t) z =
      (1+t*a z)*DsNuisanceRegularityComponents.binaryMarginalMap p z := by
  change Definitions.affineDensity p (proportionalDirection p a).1 t (z,false)+
    Definitions.affineDensity p (proportionalDirection p a).1 t (z,true)=(1+t*a z)*(p (z,false)+p (z,true))
  rw [proportional_joint_curve,proportional_joint_curve]
  ring

/-- [The mean direction preserves the raw binary marginal at every point and every real time](goal). -/
lemma mean_marginal_curve {Z : Type*} (p : Z × Bool → ℝ) (a : Z → ℝ) (t : ℝ) (z : Z) :
    DsNuisanceRegularityComponents.binaryMarginalMap (Definitions.affineDensity p (meanDirection p a).1 t) z =
      DsNuisanceRegularityComponents.binaryMarginalMap p z := by
  change (p (z,false)+t*((-1)*a z*(p (z,false)+p (z,true))))+
    (p (z,true)+t*((1 : ℝ)*a z*(p (z,false)+p (z,true))))=p (z,false)+p (z,true)
  ring

/-- Assume [nonvanishing `1 + t * a z ≠ 0`](hyp:hScale). Then [Regression is invariant under nonzero proportional scaling even when the original raw marginal is zero](goal).

In notation: `binaryMean (Definitions.affineDensity p (DsRawDirectionComponents.proportionalDirection p a).1 t) z = binaryMean p z`. -/
lemma binary_mean_proportional_invariant {Z : Type*} (p : Z × Bool → ℝ) (a : Z → ℝ) (t : ℝ) (z : Z)
    (hScale : 1+t*a z ≠ 0) :
    binaryMean (Definitions.affineDensity p (proportionalDirection p a).1 t) z=binaryMean p z := by
  change Definitions.affineDensity p (proportionalDirection p a).1 t (z,true)/
      DsNuisanceRegularityComponents.binaryMarginalMap (Definitions.affineDensity p (proportionalDirection p a).1 t) z =
      p (z,true)/DsNuisanceRegularityComponents.binaryMarginalMap p z
  rw [proportional_joint_curve,proportional_marginal_curve]
  by_cases hm : DsNuisanceRegularityComponents.binaryMarginalMap p z=0
  · rw [hm,mul_zero,div_zero,div_zero]
  · field_simp [hm,hScale]

/-- Assume [`DsNuisanceRegularityComponents.binaryMarginalMap p z` differs from `0`](hyp:hm). Then [At a genuine nonzero raw marginal,the original regression changes by the exact prescribed mean displacement](goal). -/
lemma binary_mean_mean_curve {Z : Type*} (p : Z × Bool → ℝ) (a : Z → ℝ) (t : ℝ) (z : Z)
    (hm : DsNuisanceRegularityComponents.binaryMarginalMap p z ≠ 0) :
    binaryMean (Definitions.affineDensity p (meanDirection p a).1 t) z=binaryMean p z+t*a z := by
  change Definitions.affineDensity p (meanDirection p a).1 t (z,true)/
      DsNuisanceRegularityComponents.binaryMarginalMap (Definitions.affineDensity p (meanDirection p a).1 t) z =
      p (z,true)/DsNuisanceRegularityComponents.binaryMarginalMap p z+t*a z
  rw [mean_marginal_curve]
  change (p (z,true)+t*((1 : ℝ)*a z*DsNuisanceRegularityComponents.binaryMarginalMap p z))/
    DsNuisanceRegularityComponents.binaryMarginalMap p z=p (z,true)/DsNuisanceRegularityComponents.binaryMarginalMap p z+t*a z
  simp only [one_mul]
  field_simp [hm]

/-- With [for every `(z : X × PUnit.{v + 1})`, nonvanishing of `1 + t * a z`](hyp:hScale), [The original DS raw regression is pointwise invariant under nonzero common scaling without a global positive-marginal premise](goal). -/
lemma ds_gamma_proportional_invariant {X : Type*}
    (p : (X × PUnit.{v+1}) × Bool → ℝ) (q a : X × PUnit.{v+1} → ℝ) (t : ℝ)
    (hScale : ∀ z,1+t*a z ≠ 0) :
    rawGamma dsGammaSlice (Definitions.affineDensity p (proportionalDirection p a).1 t)
      (Definitions.affineDensity q (proportionalDirection p a).2 t)=rawGamma dsGammaSlice p q := by
  change Definitions.selectedGamma dsGammaSlice (Definitions.affineDensity p (proportionalDirection p a).1 t)=Definitions.selectedGamma dsGammaSlice p
  rw [DsRieszComponents.selected_gamma_formula,DsRieszComponents.selected_gamma_formula]
  funext z
  exact binary_mean_proportional_invariant p a t z (hScale z)

/-- [The original DS raw auxiliary is pointwise invariant along mean directions,including arbitrary raw null versions](goal). -/
lemma ds_alpha_mean_invariant {X : Type*} (f₁ f₂ : X → ℝ)
    (p : (X × PUnit.{v+1}) × Bool → ℝ) (q a : X × PUnit.{v+1} → ℝ) (t : ℝ) :
    rawAlpha (dsAlphaSlice f₁ f₂) (Definitions.affineDensity p (meanDirection p a).1 t)
      (Definitions.affineDensity q (meanDirection p a).2 t)=rawAlpha (dsAlphaSlice f₁ f₂) p q := by
  simp_rw [DsNuisanceRegularityComponents.alpha_constant_identity]
  funext z
  rw [mean_marginal_curve]


/-- Assume [`p` is measurable](hyp:hp); [`a` is measurable](hyp:ha). Then [Both joint and physical target components of both original raw directions are measurable from the primitive density and multiplier](goal). -/
lemma directions_measurable {Z : Type*} [MeasurableSpace Z]
    (p : Z × Bool → ℝ) (a : Z → ℝ) (hp : Measurable p) (ha : Measurable a) :
    Measurable (proportionalDirection p a).1 ∧ Measurable (proportionalDirection p a).2 ∧
    Measurable (meanDirection p a).1 ∧ Measurable (meanDirection p a).2 := by
  have hm := DsNuisanceRegularityComponents.marginal_map_measurable p hp
  have hs : Measurable (fun y : Bool => if y then (1 : ℝ) else -1) := measurable_of_countable _
  exact ⟨(ha.comp measurable_fst).mul hp,ha.mul hm,
    ((hs.comp measurable_snd).mul (ha.comp measurable_fst)).mul (hm.comp measurable_fst),measurable_const⟩

/-- Assume [nonnegativity `0 ≤ U`](hyp:hU), and [nonnegativity `0 ≤ A`](hyp:hA), and [the almost-everywhere bounds `∀ᵐ o ∂μ.prod (Measure.count : Measure Bool),|p o| ≤ U`](hyp:hp), and [the almost-everywhere bounds `∀ᵐ z ∂μ,|a z| ≤ A`](hyp:ha). Then [Reference-AE density and multiplier bounds give homogeneous bounds for all four raw components without a global positivity or boundedness upgrade](goal).

The conclusion in notation is `(∀ᵐ (o : Z × Bool) ∂μ.prod Measure.count, |(DsRawDirectionComponents.proportionalDirection p a).1 o| ≤ 2 * A * U) ∧ (∀ᵐ (z : Z) ∂μ, |(DsRawDirectionComponents.proportionalDirection p a).2 z| ≤ 2 * A * U) ∧ (∀ᵐ (o : Z × Bool) ∂μ.prod Measure.count, |(DsRawDirectionComponents.meanDirection p a).1 o| ≤ 2 * A * U) ∧ ∀ᵐ (z : Z) ∂μ, |(DsRawDirectionComponents.meanDirection p a).2 z| ≤ 2 * A * U`. -/
lemma directions_ae_bounded {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (p : Z × Bool → ℝ) (a : Z → ℝ)
    (U A : ℝ) (hU : 0 ≤ U) (hA : 0 ≤ A)
    (hp : ∀ᵐ o ∂μ.prod (Measure.count : Measure Bool),|p o| ≤ U)
    (ha : ∀ᵐ z ∂μ,|a z| ≤ A) :
    (∀ᵐ o ∂μ.prod (Measure.count : Measure Bool),|(proportionalDirection p a).1 o| ≤ 2*A*U) ∧
    (∀ᵐ z ∂μ,|(proportionalDirection p a).2 z| ≤ 2*A*U) ∧
    (∀ᵐ o ∂μ.prod (Measure.count : Measure Bool),|(meanDirection p a).1 o| ≤ 2*A*U) ∧
    (∀ᵐ z ∂μ,|(meanDirection p a).2 z| ≤ 2*A*U) := by
  have hCells := (Measure.ae_ae_of_ae_prod hp).mono fun _ h => Measure.ae_count_iff.mp h
  have hCov : ∀ᵐ z ∂μ,(∀ y : Bool,|(proportionalDirection p a).1 (z,y)| ≤ 2*A*U) ∧
      |(proportionalDirection p a).2 z| ≤ 2*A*U ∧ (∀ y : Bool,|(meanDirection p a).1 (z,y)| ≤ 2*A*U) := by
    filter_upwards [hCells,ha] with z hz haz
    have hSum : |p (z,false)+p (z,true)| ≤ 2*U := (abs_add_le _ _).trans (by linarith [hz false,hz true])
    have hProd : |a z*(p (z,false)+p (z,true))| ≤ 2*A*U := by
      rw [abs_mul]
      exact (mul_le_mul haz hSum (abs_nonneg _) hA).trans_eq (by ring)
    refine ⟨?_,hProd,?_⟩
    · intro y
      change |a z*p (z,y)| ≤ 2*A*U
      rw [abs_mul]
      exact (mul_le_mul haz (hz y) (abs_nonneg _) hA).trans (by nlinarith [mul_nonneg hA hU])
    · intro y
      have hSign : |(if y then (1 : ℝ) else -1)|=1 := by cases y <;> norm_num
      change |(if y then (1 : ℝ) else -1)*a z*(p (z,false)+p (z,true))| ≤ 2*A*U
      simpa only [abs_mul,hSign,one_mul] using hProd
  have hPull := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := (Measure.count : Measure Bool))).ae hCov
  refine ⟨hPull.mono (fun o ho => ho.1 o.2),hCov.mono (fun _ h => h.2.1),hPull.mono (fun o ho => ho.2.2 o.2),?_⟩
  exact ae_of_all _ fun _ => by change |(0 : ℝ)| ≤ 2*A*U;simp only [abs_zero];positivity

/-- With [measurability of `p`](hyp:hpM); [measurability of `a`](hyp:haM); [nonnegativity of `U`](hyp:hU); [nonnegativity of `A`](hyp:hA); [for almost every `o` under `μ.prod Measure.count`, the bound `|p o| ≤ U`](hyp:hpB); [for almost every `z` under `μ`, the bound `|a z| ≤ A`](hyp:haB), [Both original raw directions have genuinely finite reference density gauges under the source AE bounds](goal). -/
lemma directions_finite_gauge {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (p : Z × Bool → ℝ) (a : Z → ℝ)
    (hpM : Measurable p) (haM : Measurable a) (U A : ℝ) (hU : 0 ≤ U) (hA : 0 ≤ A)
    (hpB : ∀ᵐ o ∂μ.prod (Measure.count : Measure Bool),|p o| ≤ U)
    (haB : ∀ᵐ z ∂μ,|a z| ≤ A) :
    FiniteRawDirection (μ.prod (Measure.count : Measure Bool)) μ
      (ReferenceDirectionNormComponents.referenceDensityGauge (μ.prod (Measure.count : Measure Bool)))
      (ReferenceDirectionNormComponents.referenceDensityGauge μ) (proportionalDirection p a) ∧
    FiniteRawDirection (μ.prod (Measure.count : Measure Bool)) μ
      (ReferenceDirectionNormComponents.referenceDensityGauge (μ.prod (Measure.count : Measure Bool)))
      (ReferenceDirectionNormComponents.referenceDensityGauge μ) (meanDirection p a) := by
  obtain ⟨hpm,hpk,hmm,hmk⟩ := directions_measurable p a hpM haM
  obtain ⟨hpb,hpkb,hmb,hmkb⟩ := directions_ae_bounded μ p a U A hU hA hpB haB
  exact ⟨AteRawDirectionComponents.bounded_direction_finite_gauge _ _ _ hpm hpk (2*A*U) hpb hpkb,
    AteRawDirectionComponents.bounded_direction_finite_gauge _ _ _ hmm hmk (2*A*U) hmb hmkb⟩

/-- [Integrating either raw joint profile over its binary outcome gives exactly its physical target companion at every covariate](goal). -/
lemma direction_marginal_densities {Z : Type*} (p : Z × Bool → ℝ) (a : Z → ℝ) :
    (∀ z, (∫ y : Bool,(proportionalDirection p a).1 (z,y) ∂Measure.count)=(proportionalDirection p a).2 z) ∧
    (∀ z, (∫ y : Bool,(meanDirection p a).1 (z,y) ∂Measure.count)=(meanDirection p a).2 z) := by
  constructor
  · intro z
    simp [integral_count,Fintype.univ_bool,proportionalDirection]
    ring
  · intro z
    simp [integral_count,Fintype.univ_bool,meanDirection]

/-- Assume [absolute integrability (`Integrable (DsRawDirectionComponents.proportionalDirection p a).1 (μ.prod Measure.count)`)](hyp:hpI); [absolute integrability (`Integrable (DsRawDirectionComponents.meanDirection p a).1 (μ.prod Measure.count)`)](hyp:hmI). Then [Each actual signed joint density measure maps to its matching signed target density measure under the covariate projection](goal).

In notation: `((μ.prod Measure.count).withDensityᵥ (DsRawDirectionComponents.proportionalDirection p a).1).map Prod.fst = μ.withDensityᵥ (DsRawDirectionComponents.proportionalDirection p a).2 ∧ ((μ.prod Measure.count).withDensityᵥ (DsRawDirectionComponents.meanDirection p a).1).map Prod.fst = μ.withDensityᵥ (DsRawDirectionComponents.meanDirection p a).2`. -/
lemma directions_signed_marginal {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (p : Z × Bool → ℝ) (a : Z → ℝ)
    (hpI : Integrable (proportionalDirection p a).1 (μ.prod (Measure.count : Measure Bool)))
    (hmI : Integrable (meanDirection p a).1 (μ.prod (Measure.count : Measure Bool))) :
    ((μ.prod (Measure.count : Measure Bool)).withDensityᵥ (proportionalDirection p a).1).map Prod.fst=μ.withDensityᵥ (proportionalDirection p a).2 ∧
    ((μ.prod (Measure.count : Measure Bool)).withDensityᵥ (meanDirection p a).1).map Prod.fst=μ.withDensityᵥ (meanDirection p a).2 := by
  obtain ⟨hProp,hMean⟩ := direction_marginal_densities p a
  constructor
  · rw [NoShiftComponents.density_marginal μ (Measure.count : Measure Bool) _ hpI]
    congr 1
    funext z
    exact hProp z
  · rw [NoShiftComponents.density_marginal μ (Measure.count : Measure Bool) _ hmI]
    congr 1
    funext z
    exact hMean z

/-- Assume [`(proportionalDirection p a).1` is integrable under `(μ.prod (Measure.count : Measure Bool))`](hyp:hI). Then [The proportional joint signed mass equals the covariate marginal weighted integral after joint integrability is established](goal). -/
lemma proportional_total_integral {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (p : Z × Bool → ℝ) (a : Z → ℝ)
    (hI : Integrable (proportionalDirection p a).1 (μ.prod (Measure.count : Measure Bool))) :
    (∫ o,(proportionalDirection p a).1 o ∂μ.prod (Measure.count : Measure Bool))=
      ∫ z,a z*(p (z,false)+p (z,true)) ∂μ := by
  rw [integral_prod _ hI]
  exact integral_congr_ae (ae_of_all _ (direction_marginal_densities p a).1)

/-- Assume [absolute integrability (`Integrable (DsRawDirectionComponents.meanDirection p a).1 (μ.prod Measure.count)`)](hyp:hI). Then [Every integrable mean-direction joint profile has zero total mass by binary-cell cancellation](goal).

In notation: `∫ (o : Z × Bool), (DsRawDirectionComponents.meanDirection p a).1 o ∂μ.prod Measure.count = 0`. -/
lemma mean_total_integral {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (p : Z × Bool → ℝ) (a : Z → ℝ)
    (hI : Integrable (meanDirection p a).1 (μ.prod (Measure.count : Measure Bool))) :
    (∫ o,(meanDirection p a).1 o ∂μ.prod (Measure.count : Measure Bool))=0 := by
  rw [integral_prod _ hI]
  have h : (fun z => ∫ y : Bool,(meanDirection p a).1 (z,y) ∂Measure.count)=0 := funext (direction_marginal_densities p a).2
  rw [h]
  change (∫ _z : Z,(0 : ℝ) ∂μ)=0
  simp only [integral_zero]

/-- Assume [integrability expressed by `Integrable (proportionalDirection p a).1 (μ.prod (Measure.count : Measure Bool))`](hyp:hpI), and [integrability expressed by `Integrable (meanDirection p a).1 (μ.prod (Measure.count : Measure Bool))`](hyp:hmI), and [integrability expressed by `Integrable (proportionalDirection p a).2 μ`](hyp:hkI), and [the identity `(∫ z,a z*(p (z,false)+p (z,true)) ∂μ)=0`](hyp:hCenter). Then [A balanced proportional multiplier centers both actual signed components,and integrable mean profiles have zero signed mass in both components](goal).

The conclusion in notation is `((μ.prod Measure.count).withDensityᵥ (DsRawDirectionComponents.proportionalDirection p a).1) Set.univ = 0 ∧ (μ.withDensityᵥ (DsRawDirectionComponents.proportionalDirection p a).2) Set.univ = 0 ∧ ((μ.prod Measure.count).withDensityᵥ (DsRawDirectionComponents.meanDirection p a).1) Set.univ = 0 ∧ (μ.withDensityᵥ (DsRawDirectionComponents.meanDirection p a).2) Set.univ = 0`. -/
lemma directions_signed_totals {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (p : Z × Bool → ℝ) (a : Z → ℝ)
    (hpI : Integrable (proportionalDirection p a).1 (μ.prod (Measure.count : Measure Bool)))
    (hmI : Integrable (meanDirection p a).1 (μ.prod (Measure.count : Measure Bool)))
    (hkI : Integrable (proportionalDirection p a).2 μ)
    (hCenter : (∫ z,a z*(p (z,false)+p (z,true)) ∂μ)=0) :
    (μ.prod (Measure.count : Measure Bool)).withDensityᵥ (proportionalDirection p a).1 Set.univ=0 ∧
    μ.withDensityᵥ (proportionalDirection p a).2 Set.univ=0 ∧
    (μ.prod (Measure.count : Measure Bool)).withDensityᵥ (meanDirection p a).1 Set.univ=0 ∧
    μ.withDensityᵥ (meanDirection p a).2 Set.univ=0 := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [withDensityᵥ_apply hpI MeasurableSet.univ,Measure.restrict_univ,proportional_total_integral μ p a hpI,hCenter]
  · rw [withDensityᵥ_apply hkI MeasurableSet.univ,Measure.restrict_univ]
    exact hCenter
  · rw [withDensityᵥ_apply hmI MeasurableSet.univ,Measure.restrict_univ,mean_total_integral μ p a hmI]
  · change (μ.withDensityᵥ (0 : Z → ℝ)) Set.univ=0
    rw [withDensityᵥ_zero]
    rfl

/-- Assume [the density representation `RepresentsDensity (μX.prod (Measure.count : Measure Bool)) P p`](hyp:hp), and [the covariate reference admitting the specified nondegeneracy structure with parameter ten (`Assumptions.DsSlicingNondegeneracy μX`)](hyp:hNondeg). Then [The original DS nondegeneracy and actual represented anchor provide one measurable globally unit sign balancing the actual anchor covariate mass](goal).

The conclusion in notation is `∃ φ, Measurable φ ∧ (∀ (x : X), |φ x| = 1) ∧ (∀ (x : X), φ x ^ 2 = 1) ∧ ∫ (x : X), φ x * (p (x, false) + p (x, true)) ∂μX = 0`. -/
lemma original_anchor_balanced_sign {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × Bool)) (p : X × Bool → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) P p)
    (hNondeg : Assumptions.DsSlicingNondegeneracy μX) :
    ∃ φ : X → ℝ,Measurable φ ∧ (∀ x,|φ x|=1) ∧ (∀ x,(φ x)^2=1) ∧
      (∫ x,φ x*(p (x,false)+p (x,true)) ∂μX)=0 := by
  have hMarg := GeneralUpperBiasComponents.marginal_represents μX (Measure.count : Measure Bool) P p hp
  rw [DsRieszComponents.marginal_density_formula] at hMarg
  have hI := DensityPresentationComponents.represented_density_integrable μX (trainingMarginal P) _ hMarg
  obtain ⟨φ,hφ,hAbs,hSquare,hBalance⟩ := AttRawDirectionComponents.balanced_sign μX (Classical.choice hNondeg)
    (fun _ : Bool => DsNuisanceRegularityComponents.binaryMarginalMap p) (fun _ => hI)
  exact ⟨φ,hφ,hAbs,hSquare,hBalance false⟩

end Papers.GeneralFunctional.DsRawDirectionComponents
