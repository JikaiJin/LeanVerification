module
public import Papers.GeneralFunctional.Helpers.PLMModel
public import Papers.GeneralFunctional.AteApplicationComponents
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace Papers.GeneralFunctional.PlmLawComponents

/-- Assume [the function `p` of type `(X × Bool) × Bool → ℝ`](hyp:p); [the evaluation point `x`](hyp:x). Then [Names the outcome mean obtained from the same raw joint density and its actual covariate mass](goal). -/
noncomputable def rawOutcomeMean {X : Type*} (p : (X × Bool) × Bool → ℝ) (x : X) : ℝ :=
  (p ((x,false),true)+p ((x,true),true))/binaryCovariateMass p x

/-- [The two successive actual training marginals equal the original joint law pushed forward to X](goal). -/
lemma double_marginal {X : Type*} [MeasurableSpace X]
    (P : ProbabilityMeasure ((X × Bool) × Bool)) :
    trainingMarginal (trainingMarginal P)=P.map (measurable_fst.comp measurable_fst).aemeasurable := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [trainingMarginal,ProbabilityMeasure.toMeasure_map,Measure.map_map measurable_fst measurable_fst]

/-- [The twice-integrated raw density is exactly the four-cell covariate mass](goal). -/
lemma covariate_mass_formula {X : Type*} (p : (X × Bool) × Bool → ℝ) (x : X) :
    marginalDensity (Measure.count : Measure Bool) (marginalDensity (Measure.count : Measure Bool) p) x=
      binaryCovariateMass p x := by
  simp [marginalDensity,integral_count,Fintype.univ_bool,binaryCovariateMass,binaryTreatmentMass]
  ring

/-- Assume [`p` represents the density of `P` relative to `(binaryReference (PX : Measure X))`](hyp:hp); [`P.map (measurable_fst.comp measurable_fst).aemeasurable` equals `PX`](hyp:hX). Then [A represented law with actual X marginal PX has raw covariate mass one almost everywhere with respect to PX](goal). -/
lemma covariate_mass_one {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (P : ProbabilityMeasure ((X × Bool) × Bool)) (p : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference (PX : Measure X)) P p)
    (hX : P.map (measurable_fst.comp measurable_fst).aemeasurable=PX) :
    ∀ᵐ x ∂(PX : Measure X),binaryCovariateMass p x=1 := by
  have hMarg := GeneralUpperBiasComponents.marginal_represents ((PX : Measure X).prod (Measure.count : Measure Bool))
    (Measure.count : Measure Bool) P p hp
  have hCov := GeneralUpperBiasComponents.marginal_represents (PX : Measure X) (Measure.count : Measure Bool)
    (trainingMarginal P) (marginalDensity (Measure.count : Measure Bool) p) hMarg
  rw [double_marginal,hX] at hCov
  have hOne : RepresentsDensity (PX : Measure X) PX (fun _ => (1 : ℝ)) := by
    refine ⟨measurable_const,ae_of_all _ (fun _ => zero_le_one),?_⟩
    simp
  have hEq := (ApplicationDensityComponents.density_rn_toReal_ae (PX : Measure X) PX _ hCov).symm.trans
    (ApplicationDensityComponents.density_rn_toReal_ae (PX : Measure X) PX _ hOne)
  filter_upwards [hEq] with x hx
  rw [covariate_mass_formula] at hx
  exact hx

/-- Assume [measurability of `p`](hyp:hp). Then [The raw treatment and outcome means are measurable for every measurable joint density](goal).

The conclusion in notation is `Measurable (binaryPropensity p) ∧ Measurable (PlmLawComponents.rawOutcomeMean p)`. -/
lemma raw_means_measurable {X : Type*} [MeasurableSpace X]
    (p : (X × Bool) × Bool → ℝ) (hp : Measurable p) :
    Measurable (binaryPropensity p) ∧ Measurable (rawOutcomeMean p) := by
  have h (d y : Bool) : Measurable (fun x : X => p ((x,d),y)) :=
    hp.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  constructor
  · exact (h true false |>.add (h true true)).div
      (((h false false).add (h false true)).add ((h true false).add (h true true)))
  · exact ((h false true).add (h true true)).div
      (((h false false).add (h false true)).add ((h true false).add (h true true)))

/-- Assume [almost-everywhere equality `p =ᵐ[binaryReference μX] p'`](hyp:heq). Then [Reference-almost-equal raw joint densities give almost-equal treatment and outcome means on one outer covariate set](goal).

In notation: `binaryPropensity p =ᵐ[μX] binaryPropensity p' ∧ PlmLawComponents.rawOutcomeMean p =ᵐ[μX] PlmLawComponents.rawOutcomeMean p'`. -/
lemma raw_means_congr_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (p p' : (X × Bool) × Bool → ℝ) (heq : p =ᵐ[binaryReference μX] p') :
    binaryPropensity p =ᵐ[μX] binaryPropensity p' ∧ rawOutcomeMean p =ᵐ[μX] rawOutcomeMean p' := by
  have hz := (Measure.ae_ae_of_ae_prod heq).mono fun _ h => Measure.ae_count_iff.mp h
  have hx := (Measure.ae_ae_of_ae_prod hz).mono fun _ h => Measure.ae_count_iff.mp h
  constructor
  · filter_upwards [hx] with x h
    simp only [binaryPropensity,binaryTreatmentMass,binaryCovariateMass]
    rw [h false false,h false true,h true false,h true true]
  · filter_upwards [hx] with x h
    simp only [rawOutcomeMean,binaryTreatmentMass,binaryCovariateMass]
    rw [h false false,h false true,h true false,h true true]

/-- Assume [the density representation `RepresentsDensity (binaryReference (PX : Measure (AteCube K))) P p`](hyp:hp). Then [Both original selected PLM nuisances agree almost everywhere with the raw formulas, retaining every density-selector branch](goal).

The conclusion in notation is `plmG PX P =ᵐ[↑PX] binaryPropensity p ∧ plmQ PX P =ᵐ[↑PX] PlmLawComponents.rawOutcomeMean p`. -/
lemma actual_plm_means {K : ℕ}
    (PX : ProbabilityMeasure (AteCube K)) (P : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (p : (AteCube K × Bool) × Bool → ℝ) (hp : RepresentsDensity (binaryReference (PX : Measure (AteCube K))) P p) :
    plmG PX P =ᵐ[(PX : Measure (AteCube K))] binaryPropensity p ∧ plmQ PX P =ᵐ[(PX : Measure (AteCube K))] rawOutcomeMean p := by
  exact raw_means_congr_ae (PX : Measure (AteCube K)) (plmDensity PX P) p
    (ApplicationDensityComponents.application_density_ae (((PX : Measure (AteCube K)).prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (fun _ => True) P p hp)


/-- With [the equality `binaryCovariateMass p x = 1`](hyp:hMass); [for every `(d y : Bool)`, nonnegativity of `p ((x, d), y)`](hyp:hNonneg), [Nonnegative normalized four-cell densities put both raw means in the unit interval](goal). -/
lemma raw_means_range {X : Type*} (p : (X × Bool) × Bool → ℝ) (x : X)
    (hMass : binaryCovariateMass p x=1) (hNonneg : ∀ d y,0 ≤ p ((x,d),y)) :
    (0 ≤ binaryPropensity p x ∧ binaryPropensity p x ≤ 1) ∧
      (0 ≤ rawOutcomeMean p x ∧ rawOutcomeMean p x ≤ 1) := by
  have hSum : p ((x,false),false)+p ((x,false),true)+(p ((x,true),false)+p ((x,true),true))=1 := hMass
  simp only [binaryPropensity,rawOutcomeMean,binaryTreatmentMass,hMass,div_one]
  constructor <;>constructor <;>linarith [hNonneg false false,hNonneg false true,hNonneg true false,hNonneg true true]

/-- Assume [`p` represents the density of `P` relative to `(binaryReference (PX : Measure X))`](hyp:hp); [`P.map (measurable_fst.comp measurable_fst).aemeasurable` equals `PX`](hyp:hX). Then [The raw means of every represented law with fixed actual covariate marginal lie in the unit interval almost everywhere](goal). -/
lemma raw_means_range_ae {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (P : ProbabilityMeasure ((X × Bool) × Bool)) (p : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference (PX : Measure X)) P p)
    (hX : P.map (measurable_fst.comp measurable_fst).aemeasurable=PX) :
    ∀ᵐ x ∂(PX : Measure X),(0 ≤ binaryPropensity p x ∧ binaryPropensity p x ≤ 1) ∧
      (0 ≤ rawOutcomeMean p x ∧ rawOutcomeMean p x ≤ 1) := by
  have hNonneg := (Measure.ae_ae_of_ae_prod hp.2.1).mono fun _ h => Measure.ae_count_iff.mp h
  have hCells := (Measure.ae_ae_of_ae_prod hNonneg).mono fun _ h => Measure.ae_count_iff.mp h
  filter_upwards [covariate_mass_one PX P p hp hX,hCells] with x hx hN
  exact raw_means_range p x hx hN

/-- With [nonnegativity of `d` and the bound `d ≤ 1`](hyp:hd); [nonnegativity of `y` and the bound `y ≤ 1`](hyp:hy); [nonnegativity of `g` and the bound `g ≤ 1`](hyp:hg); [nonnegativity of `q` and the bound `q ≤ 1`](hyp:hq), [Bounds the product of both residuals when observations and means lie in the unit interval](goal). -/
lemma residual_product_bound (d y g q : ℝ) (hd : 0 ≤ d ∧ d ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hg : 0 ≤ g ∧ g ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) : |(d-g)*(y-q)| ≤ 1 := by
  have hD : |d-g| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hY : |y-q| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [abs_mul]
  exact (mul_le_mul hD hY (abs_nonneg _) zero_le_one).trans_eq (by norm_num)

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (binaryReference ↑PX) P p`)](hyp:hp); [the equality `P.map ⋯ = PX`](hyp:hX). Then [The actual joint-law integral of the raw residual product is absolutely integrable without a pointwise density bound](goal).

In notation: `Integrable (fun o => ((if o.1.2 = true then 1 else 0) - binaryPropensity p o.1.1) * ((if o.2 = true then 1 else 0) - PlmLawComponents.rawOutcomeMean p o.1.1)) ↑P`. -/
lemma raw_residual_integrable {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (P : ProbabilityMeasure ((X × Bool) × Bool)) (p : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference (PX : Measure X)) P p)
    (hX : P.map (measurable_fst.comp measurable_fst).aemeasurable=PX) :
    Integrable (fun o : (X × Bool) × Bool => ((if o.1.2 then (1 : ℝ) else 0)-binaryPropensity p o.1.1)*
      ((if o.2 then (1 : ℝ) else 0)-rawOutcomeMean p o.1.1)) (P : Measure _) := by
  have hMeans := raw_means_measurable p hp.1
  have hBool : Measurable (fun b : Bool => if b then (1 : ℝ) else 0) := measurable_of_countable _
  have hF : Measurable (fun o : (X × Bool) × Bool => ((if o.1.2 then (1 : ℝ) else 0)-binaryPropensity p o.1.1)*
      ((if o.2 then (1 : ℝ) else 0)-rawOutcomeMean p o.1.1)) :=
    ((hBool.comp (measurable_snd.comp measurable_fst)).sub (hMeans.1.comp (measurable_fst.comp measurable_fst))).mul
      ((hBool.comp measurable_snd).sub (hMeans.2.comp (measurable_fst.comp measurable_fst)))
  have hPull : ∀ᵐ o ∂(P : Measure ((X × Bool) × Bool)),(0 ≤ binaryPropensity p o.1.1 ∧ binaryPropensity p o.1.1 ≤ 1) ∧
      (0 ≤ rawOutcomeMean p o.1.1 ∧ rawOutcomeMean p o.1.1 ≤ 1) := by
    apply ae_of_ae_map (μ := (P : Measure ((X × Bool) × Bool))) (f := fun o : (X × Bool) × Bool => o.1.1)
      (p := fun x : X => (0 ≤ binaryPropensity p x ∧ binaryPropensity p x ≤ 1) ∧ (0 ≤ rawOutcomeMean p x ∧ rawOutcomeMean p x ≤ 1)) (measurable_fst.comp measurable_fst).aemeasurable
    change ∀ᵐ x ∂(P.map (measurable_fst.comp measurable_fst).aemeasurable : Measure X),_
    rw [hX]
    exact raw_means_range_ae PX P p hp hX
  apply Integrable.of_bound hF.aestronglyMeasurable 1
  filter_upwards [hPull] with o ho
  change |((if o.1.2 then (1 : ℝ) else 0)-binaryPropensity p o.1.1)*
      ((if o.2 then (1 : ℝ) else 0)-rawOutcomeMean p o.1.1)| ≤ 1
  apply residual_product_bound _ _ _ _ _ _ ho.1 ho.2
  · cases o.1.2 <;>norm_num
  · cases o.2 <;>norm_num

/-- [Computes the exact four-cell residual-covariance sum, including the zero covariate-mass branch](goal). -/
lemma raw_residual_cell_sum {X : Type*} (p : (X × Bool) × Bool → ℝ) (x : X) :
    (∑ d : Bool,∑ y : Bool,((if d then (1 : ℝ) else 0)-binaryPropensity p x)*
      ((if y then (1 : ℝ) else 0)-rawOutcomeMean p x)*p ((x,d),y))=
      p ((x,true),true)-binaryPropensity p x*rawOutcomeMean p x*binaryCovariateMass p x := by
  by_cases hm : binaryCovariateMass p x=0
  · simp [binaryPropensity,rawOutcomeMean,hm,Fintype.univ_bool]
  · simp only [Fintype.sum_bool]
    norm_num
    dsimp only [binaryPropensity,rawOutcomeMean,binaryTreatmentMass]
    field_simp [hm]
    dsimp only [binaryCovariateMass,binaryTreatmentMass]
    ring


/-- With [`p` representing the density of `P` relative to `(binaryReference ↑PX)`](hyp:hp); [the equality `P.map ⋯ = PX`](hyp:hX), [Proves integrability of the original ECC residual product and identifies the actual target with the raw covariance slice integral](goal). -/
lemma actual_target_raw_integral {K : ℕ}
    (PX : ProbabilityMeasure (AteCube K)) (P : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (p : (AteCube K × Bool) × Bool → ℝ) (hp : RepresentsDensity (binaryReference (PX : Measure (AteCube K))) P p)
    (hX : P.map (measurable_fst.comp measurable_fst).aemeasurable=PX) :
    Integrable (fun o => ((if o.1.2 then (1 : ℝ) else 0)-plmG PX P o.1.1)*
      ((if o.2 then (1 : ℝ) else 0)-plmQ PX P o.1.1)) (P : Measure ((AteCube K × Bool) × Bool)) ∧
    Integrable (fun x => p ((x,true),true)-binaryPropensity p x*rawOutcomeMean p x) (PX : Measure (AteCube K)) ∧
    Definitions.PlmEccTarget PX P=∫ x,p ((x,true),true)-binaryPropensity p x*rawOutcomeMean p x ∂(PX : Measure (AteCube K)) := by
  let F : (AteCube K × Bool) × Bool → ℝ := fun o =>
    ((if o.1.2 then (1 : ℝ) else 0)-binaryPropensity p o.1.1)*((if o.2 then (1 : ℝ) else 0)-rawOutcomeMean p o.1.1)
  have hI := raw_residual_integrable PX P p hp hX
  have hW := (GeneralUpperBiasComponents.represented_integrable_iff _ P p F hp).mp hI
  have hMeans := actual_plm_means PX P p hp
  have hMeansPull : ∀ᵐ o ∂(P : Measure ((AteCube K × Bool) × Bool)),
      plmG PX P o.1.1=binaryPropensity p o.1.1 ∧ plmQ PX P o.1.1=rawOutcomeMean p o.1.1 := by
    apply ae_of_ae_map (μ := (P : Measure ((AteCube K × Bool) × Bool)))
      (f := fun o : (AteCube K × Bool) × Bool => o.1.1)
      (p := fun x : AteCube K => plmG PX P x=binaryPropensity p x ∧ plmQ PX P x=rawOutcomeMean p x) (measurable_fst.comp measurable_fst).aemeasurable
    change ∀ᵐ x ∂(P.map (measurable_fst.comp measurable_fst).aemeasurable : Measure (AteCube K)),_
    rw [hX]
    exact hMeans.1.and hMeans.2
  have hEq : (fun o => ((if o.1.2 then (1 : ℝ) else 0)-plmG PX P o.1.1)*
      ((if o.2 then (1 : ℝ) else 0)-plmQ PX P o.1.1)) =ᵐ[(P : Measure ((AteCube K × Bool) × Bool))] F := by
    filter_upwards [hMeansPull] with o ho
    dsimp only [F]
    rw [ho.1,ho.2]
  have hFormula (x : AteCube K) : (∫ d : Bool,∫ y : Bool,F ((x,d),y)*p ((x,d),y) ∂Measure.count ∂Measure.count)=
      p ((x,true),true)-binaryPropensity p x*rawOutcomeMean p x*binaryCovariateMass p x := by
    simpa only [integral_count,F] using raw_residual_cell_sum p x
  have hOuterEq : (fun x => ∫ d : Bool,∫ y : Bool,F ((x,d),y)*p ((x,d),y) ∂Measure.count ∂Measure.count) =ᵐ[(PX : Measure (AteCube K))]
      (fun x => p ((x,true),true)-binaryPropensity p x*rawOutcomeMean p x) := by
    filter_upwards [covariate_mass_one PX P p hp hX] with x hx
    rw [hFormula,hx,mul_one]
  refine ⟨hI.congr hEq.symm,hW.integral_prod_left.integral_prod_left.congr hOuterEq,?_⟩
  change (∫ o,((if o.1.2 then (1 : ℝ) else 0)-plmG PX P o.1.1)*
    ((if o.2 then (1 : ℝ) else 0)-plmQ PX P o.1.1) ∂(P : Measure ((AteCube K × Bool) × Bool)))=_
  rw [integral_congr_ae hEq,GeneralUpperBiasComponents.represented_integral _ P p F hp]
  change (∫ o,F o*p o ∂(((PX : Measure (AteCube K)).prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)))=_
  rw [integral_prod _ hW,integral_prod _ hW.integral_prod_left]
  exact integral_congr_ae hOuterEq

/-- Assume [the density representation `RepresentsDensity (binaryReference (PX : Measure X)) P p`](hyp:hp), and [the almost-everywhere bounds `∀ᵐ o ∂binaryReference (PX : Measure X),0 < p o`](hyp:hPositive), and [integrability expressed by `Integrable (fun o : (X × Bool) × Bool => (if o.2 then (1 : ℝ) else 0)-θ*(if o.1.2 then (1 : ℝ) else 0)-f o.1.1) (P : Measure _)`](hyp:hInt), and [almost-everywhere equality `(P : Measure ((X × Bool) × Bool))[fun o => (if o.2 then (1 : ℝ) else 0)-θ*(if o.1.2 then (1 : ℝ) else 0)-f o.1.1 | MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace (X × Bool))] =ᵐ[(P : Measure _)] 0`](hyp:hZero). Then [The original actual conditional-residual equation implies the raw conditional response means with one scalar slope, using only almost-everywhere positive joint density](goal).

The conclusion in notation is `∀ᵐ (x : X) ∂↑PX, ∀ (d : Bool), binaryArmMean p d x = (θ * if d = true then 1 else 0) + f x`. -/
lemma conditional_residual_regression {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (P : ProbabilityMeasure ((X × Bool) × Bool)) (p : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference (PX : Measure X)) P p)
    (hPositive : ∀ᵐ o ∂binaryReference (PX : Measure X),0 < p o)
    (θ : ℝ) (f : X → ℝ)
    (hInt : Integrable (fun o : (X × Bool) × Bool => (if o.2 then (1 : ℝ) else 0)-θ*(if o.1.2 then (1 : ℝ) else 0)-f o.1.1) (P : Measure _))
    (hZero : (P : Measure ((X × Bool) × Bool))[fun o => (if o.2 then (1 : ℝ) else 0)-θ*(if o.1.2 then (1 : ℝ) else 0)-f o.1.1 |
      MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace (X × Bool))] =ᵐ[(P : Measure _)] 0) :
    ∀ᵐ x ∂(PX : Measure X),∀ d,binaryArmMean p d x=θ*(if d then (1 : ℝ) else 0)+f x := by
  let F : (X × Bool) × Bool → ℝ := fun o => (if o.2 then (1 : ℝ) else 0)-θ*(if o.1.2 then (1 : ℝ) else 0)-f o.1.1
  have hCE := GeneralUpperBiasComponents.density_condExp_ratio ((PX : Measure X).prod (Measure.count : Measure Bool))
    (Measure.count : Measure Bool) P p F hp hInt
  have hP := hCE.symm.trans hZero
  have hAC : binaryReference (PX : Measure X) ≪ (P : Measure ((X × Bool) × Bool)) := by
    rw [← hp.2.2]
    exact withDensity_absolutelyContinuous' hp.1.ennreal_ofReal.aemeasurable
      (hPositive.mono fun o ho => ne_of_gt (ENNReal.ofReal_pos.mpr ho))
  have hRef := hP.filter_mono hAC.ae_le
  have hRefZ := (Measure.ae_ae_of_ae_prod hRef).mono fun _ h => Measure.ae_count_iff.mp h
  have hRefX := (Measure.ae_ae_of_ae_prod hRefZ).mono fun _ h => Measure.ae_count_iff.mp h
  have hPosZ := (Measure.ae_ae_of_ae_prod hPositive).mono fun _ h => Measure.ae_count_iff.mp h
  have hPosX := (Measure.ae_ae_of_ae_prod hPosZ).mono fun _ h => Measure.ae_count_iff.mp h
  filter_upwards [hRefX,hPosX] with x hx hpos
  intro d
  have hz := hx d false
  simp only [integral_count,Fintype.sum_bool,marginalDensity] at hz
  change (((1-θ*(if d then (1 : ℝ) else 0)-f x)*p ((x,d),true)+
    (0-θ*(if d then (1 : ℝ) else 0)-f x)*p ((x,d),false))/(p ((x,d),true)+p ((x,d),false)))=0 at hz
  have hm := add_pos (hpos d true) (hpos d false)
  have hNumerator := (div_eq_zero_iff).mp hz
  have hN := hNumerator.resolve_right hm.ne'
  change p ((x,d),true)/(p ((x,d),false)+p ((x,d),true))=θ*(if d then (1 : ℝ) else 0)+f x
  apply (div_eq_iff (add_pos (hpos d false) (hpos d true)).ne').mpr
  linear_combination hN


/-- Assume [the identity `binaryCovariateMass p x=1`](hyp:hMass), and [the quantified bounds and implications `∀ d y,0 < p ((x,d),y)`](hyp:hPositive), and [the quantified identities and implications `∀ d,binaryArmMean p d x=θ*(if d then (1 : ℝ) else 0)+f`](hyp:hReg). Then [The raw scalar-slope conditional means imply the original outcome-mean relation and treated cell factorization at normalized positive cells](goal).

The conclusion in notation is `PlmLawComponents.rawOutcomeMean p x = f + θ * binaryPropensity p x ∧ p ((x, true), true) = binaryPropensity p x * (PlmLawComponents.rawOutcomeMean p x + θ * (1 - binaryPropensity p x))`. -/
lemma regression_implies_factorization {X : Type*} (p : (X × Bool) × Bool → ℝ) (x : X)
    (hMass : binaryCovariateMass p x=1) (hPositive : ∀ d y,0 < p ((x,d),y))
    (θ f : ℝ) (hReg : ∀ d,binaryArmMean p d x=θ*(if d then (1 : ℝ) else 0)+f) :
    rawOutcomeMean p x=f+θ*binaryPropensity p x ∧
      p ((x,true),true)=binaryPropensity p x*(rawOutcomeMean p x+θ*(1-binaryPropensity p x)) := by
  let mF := p ((x,false),false)+p ((x,false),true)
  let mT := p ((x,true),false)+p ((x,true),true)
  have hF : p ((x,false),true)=f*mF := by
    have h := hReg false
    simpa only [binaryArmMean,binaryTreatmentMass,Bool.false_eq_true,↓reduceIte,mul_zero,zero_add] using
      (div_eq_iff (add_pos (hPositive false false) (hPositive false true)).ne').mp h
  have hT : p ((x,true),true)=(θ+f)*mT := by
    have h := hReg true
    simpa only [binaryArmMean,binaryTreatmentMass,↓reduceIte,mul_one] using
      (div_eq_iff (add_pos (hPositive true false) (hPositive true true)).ne').mp h
  have hSum : mF+mT=1 := hMass
  have hG : binaryPropensity p x=mT := by simp only [binaryPropensity,hMass,div_one];rfl
  have hQ : rawOutcomeMean p x=f+θ*binaryPropensity p x := by
    rw [rawOutcomeMean,hMass,div_one,hG]
    linear_combination hF+hT+f*hSum
  refine ⟨hQ,?_⟩
  rw [hT,hQ,hG]
  ring

/-- Assume [the equality `binaryCovariateMass p x = 1`](hyp:hMass); [the quantified bounds `∀ (d y : Bool), 0 < p ((x, d), y)`](hyp:hPositive); [the equality `p ((x, true), true) = binaryPropensity p x * (PlmLawComponents.rawOutcomeMean p x + θ * (1 - binaryPropensity p x))`](hyp:hFactor). Then [The treated cell factorization at normalized positive cells implies both raw conditional response means with the same scalar slope](goal).

In notation: `binaryArmMean p d x = (θ * if d = true then 1 else 0) + (PlmLawComponents.rawOutcomeMean p x - θ * binaryPropensity p x)`. -/
lemma factorization_implies_regression {X : Type*} (p : (X × Bool) × Bool → ℝ) (x : X)
    (hMass : binaryCovariateMass p x=1) (hPositive : ∀ d y,0 < p ((x,d),y)) (θ : ℝ)
    (hFactor : p ((x,true),true)=binaryPropensity p x*(rawOutcomeMean p x+θ*(1-binaryPropensity p x))) :
    ∀ d,binaryArmMean p d x=θ*(if d then (1 : ℝ) else 0)+(rawOutcomeMean p x-θ*binaryPropensity p x) := by
  let g := binaryPropensity p x
  let q := rawOutcomeMean p x
  let mF := p ((x,false),false)+p ((x,false),true)
  let mT := p ((x,true),false)+p ((x,true),true)
  have hG : g=mT := by dsimp only [g];simp only [binaryPropensity,hMass,div_one];rfl
  have hQ : q=p ((x,false),true)+p ((x,true),true) := by simp only [q,rawOutcomeMean,hMass,div_one]
  have hSum : mF+mT=1 := hMass
  have hF : p ((x,false),true)=(q-θ*g)*mF := by
    calc
      _=q-p ((x,true),true) := by linarith [hQ]
      _=(q-θ*g)*(1-g) := by rw [hFactor];ring
      _=(q-θ*g)*mF := by rw [hG];congr 1;linarith [hSum]
  have hT : p ((x,true),true)=(θ+(q-θ*g))*mT := by
    rw [hFactor,← hG]
    ring
  intro d
  cases d
  · change p ((x,false),true)/mF=θ*0+(q-θ*g)
    rw [hF,mul_div_cancel_right₀ _ (add_pos (hPositive false false) (hPositive false true)).ne',mul_zero,zero_add]
  · change p ((x,true),true)/mT=θ*1+(q-θ*g)
    rw [hT,mul_div_cancel_right₀ _ (add_pos (hPositive true false) (hPositive true true)).ne',mul_one]

/-- With [`p` representing the density of `P` relative to `(binaryReference ↑PX)`](hyp:hp); [for almost every `o` under `binaryReference ↑PX`, strict positivity of `p o`](hyp:hPositive); [absolute integrability of `(fun o => ((if o.2 = true then 1 else 0) - θ * if o.1.2 = true then 1 else 0) - f o.1.1)` under `↑P`](hyp:hInt); [for almost every `x` under `↑PX`, for every `(d : Bool)`, the equality `binaryArmMean p d x = (θ * if d = true then 1 else 0) + f x`](hyp:hReg), [The raw conditional means imply zero actual conditional residual expectation given X and treatment](goal). -/
lemma conditional_residual_zero_of_regression {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (P : ProbabilityMeasure ((X × Bool) × Bool)) (p : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference (PX : Measure X)) P p)
    (hPositive : ∀ᵐ o ∂binaryReference (PX : Measure X),0 < p o) (θ : ℝ) (f : X → ℝ)
    (hInt : Integrable (fun o : (X × Bool) × Bool => (if o.2 then (1 : ℝ) else 0)-θ*(if o.1.2 then (1 : ℝ) else 0)-f o.1.1) (P : Measure _))
    (hReg : ∀ᵐ x ∂(PX : Measure X),∀ d,binaryArmMean p d x=θ*(if d then (1 : ℝ) else 0)+f x) :
    (P : Measure ((X × Bool) × Bool))[fun o => (if o.2 then (1 : ℝ) else 0)-θ*(if o.1.2 then (1 : ℝ) else 0)-f o.1.1 |
      MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace (X × Bool))] =ᵐ[(P : Measure _)] 0 := by
  let F : (X × Bool) × Bool → ℝ := fun o => (if o.2 then (1 : ℝ) else 0)-θ*(if o.1.2 then (1 : ℝ) else 0)-f o.1.1
  have hCE := GeneralUpperBiasComponents.density_condExp_ratio ((PX : Measure X).prod (Measure.count : Measure Bool))
    (Measure.count : Measure Bool) P p F hp hInt
  have hPosZ := (Measure.ae_ae_of_ae_prod hPositive).mono fun _ h => Measure.ae_count_iff.mp h
  have hPosX := (Measure.ae_ae_of_ae_prod hPosZ).mono fun _ h => Measure.ae_count_iff.mp h
  have hRatioX : ∀ᵐ x ∂(PX : Measure X),∀ d,
      (∫ y : Bool,F ((x,d),y)*p ((x,d),y) ∂Measure.count)/marginalDensity (Measure.count : Measure Bool) p (x,d)=0 := by
    filter_upwards [hReg,hPosX] with x hx hpos
    intro d
    have hR := (div_eq_iff (add_pos (hpos d false) (hpos d true)).ne').mp (hx d)
    have hN : (1-θ*(if d then (1 : ℝ) else 0)-f x)*p ((x,d),true)+
        (0-θ*(if d then (1 : ℝ) else 0)-f x)*p ((x,d),false)=0 := by
      linear_combination hR
    simpa only [integral_count,Fintype.sum_bool,F,marginalDensity,Bool.false_eq_true,↓reduceIte] using
      (show ((1-θ*(if d then (1 : ℝ) else 0)-f x)*p ((x,d),true)+
        (0-θ*(if d then (1 : ℝ) else 0)-f x)*p ((x,d),false))/(p ((x,d),true)+p ((x,d),false))=0 by rw [hN,zero_div])
  have hLift := (Measure.quasiMeasurePreserving_fst (μ := (PX : Measure X).prod (Measure.count : Measure Bool)) (ν := (Measure.count : Measure Bool))).ae
    ((Measure.quasiMeasurePreserving_fst (μ := (PX : Measure X)) (ν := (Measure.count : Measure Bool))).ae hRatioX)
  have hRef : (fun o : (X × Bool) × Bool => (∫ y : Bool,F (o.1,y)*p (o.1,y) ∂Measure.count)/marginalDensity (Measure.count : Measure Bool) p o.1) =ᵐ[binaryReference (PX : Measure X)] 0 := by
    filter_upwards [hLift] with o ho
    exact ho o.1.2
  have hAC : (P : Measure ((X × Bool) × Bool)) ≪ binaryReference (PX : Measure X) := by
    rw [← hp.2.2]
    exact withDensity_absolutelyContinuous _ _
  exact hCE.trans (hRef.filter_mono hAC.ae_le)


/-- Assume [the equality `P.map ⋯ = PX`](hyp:hX); [measurability (`Measurable f`)](hyp:hf); [the almost-everywhere bounds `∀ᵐ (x : X) ∂↑PX, |f x| ≤ B`](hyp:hBound). Then [An almost-everywhere bounded measurable baseline gives an integrable actual scalar-slope residual, with no pointwise baseline restriction](goal).

In notation: `Integrable (fun o => ((if o.2 = true then 1 else 0) - θ * if o.1.2 = true then 1 else 0) - f o.1.1) ↑P`. -/
lemma bounded_baseline_residual_integrable {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (P : ProbabilityMeasure ((X × Bool) × Bool))
    (hX : P.map (measurable_fst.comp measurable_fst).aemeasurable=PX)
    (θ : ℝ) (f : X → ℝ) (hf : Measurable f) (B : ℝ) (hBound : ∀ᵐ x ∂(PX : Measure X),|f x| ≤ B) :
    Integrable (fun o : (X × Bool) × Bool => (if o.2 then (1 : ℝ) else 0)-θ*(if o.1.2 then (1 : ℝ) else 0)-f o.1.1) (P : Measure _) := by
  have hBool : Measurable (fun b : Bool => if b then (1 : ℝ) else 0) := measurable_of_countable _
  have hMeas : Measurable (fun o : (X × Bool) × Bool => (if o.2 then (1 : ℝ) else 0)-θ*(if o.1.2 then (1 : ℝ) else 0)-f o.1.1) :=
    ((hBool.comp measurable_snd).sub ((hBool.comp (measurable_snd.comp measurable_fst)).const_mul θ)).sub
      (hf.comp (measurable_fst.comp measurable_fst))
  have hPull : ∀ᵐ o ∂(P : Measure ((X × Bool) × Bool)),|f o.1.1| ≤ B := by
    apply ae_of_ae_map (μ := (P : Measure ((X × Bool) × Bool))) (f := fun o : (X × Bool) × Bool => o.1.1)
      (p := fun x : X => |f x| ≤ B) (measurable_fst.comp measurable_fst).aemeasurable
    change ∀ᵐ x ∂(P.map (measurable_fst.comp measurable_fst).aemeasurable : Measure X),_
    rw [hX]
    exact hBound
  have hAbs (b : Bool) : |if b then (1 : ℝ) else 0| ≤ 1 := by cases b <;>norm_num
  apply Integrable.of_bound hMeas.aestronglyMeasurable (1+|θ|+B)
  filter_upwards [hPull] with o ho
  change |(if o.2 then (1 : ℝ) else 0)-θ*(if o.1.2 then (1 : ℝ) else 0)-f o.1.1| ≤ _
  have hTD : |θ*(if o.1.2 then (1 : ℝ) else 0)| ≤ |θ| := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hAbs o.1.2) (abs_nonneg θ)
  calc
    _ ≤ |(if o.2 then (1 : ℝ) else 0)-θ*(if o.1.2 then (1 : ℝ) else 0)|+|f o.1.1| := abs_sub _ _
    _ ≤ (|(if o.2 then (1 : ℝ) else 0)|+|θ*(if o.1.2 then (1 : ℝ) else 0)|)+|f o.1.1| :=
      add_le_add (abs_sub _ _) le_rfl
    _ ≤ 1+|θ|+B := by linarith [hAbs o.2]

/-- Assume [the density representation `RepresentsDensity (binaryReference (PX : Measure (AteCube K))) P p`](hyp:hp), and [the identity `P.map (measurable_fst.comp measurable_fst).aemeasurable=PX`](hyp:hX), and [the almost-everywhere bounds `∀ᵐ o ∂binaryReference (PX : Measure (AteCube K)),0 < p o`](hyp:hPositive), and [the almost-everywhere identities `∀ᵐ x ∂(PX : Measure (AteCube K)),p ((x,true),true)=binaryPropensity p x*(rawOutcomeMean p x+θ*(1-binaryPropensity p x))`](hyp:hFactor). Then [A represented fixed-marginal law with the scalar cell factorization satisfies the complete original PLM law condition, including genuine integrability and conditional expectation](goal).

The conclusion in notation is `PlmLawCondition PX P`. -/
lemma law_condition_of_factorization {K : ℕ}
    (PX : ProbabilityMeasure (AteCube K)) (P : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (p : (AteCube K × Bool) × Bool → ℝ) (hp : RepresentsDensity (binaryReference (PX : Measure (AteCube K))) P p)
    (hX : P.map (measurable_fst.comp measurable_fst).aemeasurable=PX)
    (hPositive : ∀ᵐ o ∂binaryReference (PX : Measure (AteCube K)),0 < p o) (θ : ℝ)
    (hFactor : ∀ᵐ x ∂(PX : Measure (AteCube K)),p ((x,true),true)=binaryPropensity p x*(rawOutcomeMean p x+θ*(1-binaryPropensity p x))) :
    PlmLawCondition PX P := by
  let f := fun x => rawOutcomeMean p x-θ*binaryPropensity p x
  have hMeans := raw_means_measurable p hp.1
  have hf : Measurable f := hMeans.2.sub (hMeans.1.const_mul θ)
  have hBound : ∀ᵐ x ∂(PX : Measure (AteCube K)),|f x| ≤ 1+|θ| := by
    filter_upwards [raw_means_range_ae PX P p hp hX] with x hx
    dsimp only [f]
    calc
      _ ≤ |rawOutcomeMean p x|+|θ*binaryPropensity p x| := abs_sub _ _
      _ = rawOutcomeMean p x+|θ| * binaryPropensity p x := by rw [abs_of_nonneg hx.2.1,abs_mul,abs_of_nonneg hx.1.1]
      _ ≤ 1+|θ| := by nlinarith [mul_le_mul_of_nonneg_left hx.1.2 (abs_nonneg θ)]
  have hInt := bounded_baseline_residual_integrable PX P hX θ f hf (1+|θ|) hBound
  have hPosZ := (Measure.ae_ae_of_ae_prod hPositive).mono fun _ h => Measure.ae_count_iff.mp h
  have hPosX := (Measure.ae_ae_of_ae_prod hPosZ).mono fun _ h => Measure.ae_count_iff.mp h
  have hReg : ∀ᵐ x ∂(PX : Measure (AteCube K)),∀ d,binaryArmMean p d x=θ*(if d then (1 : ℝ) else 0)+f x := by
    filter_upwards [covariate_mass_one PX P p hp hX,hPosX,hFactor] with x hm hpos hfactor
    exact factorization_implies_regression p x hm hpos θ hfactor
  exact ⟨hX,θ,f,hf,hInt,conditional_residual_zero_of_regression PX P p hp hPositive θ f hInt hReg⟩

/-- Assume [the density representation `RepresentsDensity (binaryReference (PX : Measure (AteCube K))) P p`](hyp:hp), and [the almost-everywhere bounds `∀ᵐ o ∂binaryReference (PX : Measure (AteCube K)),0 < p o`](hyp:hPositive), and [the prescribed covariate marginal and an integrable partially linear residual with constant slope and conditional mean zero (`PlmLawCondition PX P`)](hyp:hPLM). Then [There are one scalar slope θ and one measurable covariate baseline f giving the treated and control raw arm means almost everywhere, the raw outcome mean f+θπ with propensity π and the displayed treated-positive-cell factorization, and the actual PLM ECC target equals θ times the average conditional treatment variance](goal).

The original PLM law supplies one scalar slope and measurable baseline, raw cell factorization, and exact original ECC target equal to the slope times average treatment variance.

The conclusion in notation is `∃ θ f, Measurable f ∧ (∀ᵐ (x : AteCube K) ∂↑PX, ∀ (d : Bool), binaryArmMean p d x = (θ * if d = true then 1 else 0) + f x) ∧ (∀ᵐ (x : AteCube K) ∂↑PX, PlmLawComponents.rawOutcomeMean p x = f x + θ * binaryPropensity p x ∧ p ((x, true), true) = binaryPropensity p x * (PlmLawComponents.rawOutcomeMean p x + θ * (1 - binaryPropensity p x))) ∧ Definitions.PlmEccTarget PX P = θ * ∫ (x : AteCube K), binaryPropensity p x * (1 - binaryPropensity p x) ∂↑PX`. -/
lemma original_plm_factorization_and_target {K : ℕ}
    (PX : ProbabilityMeasure (AteCube K)) (P : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (p : (AteCube K × Bool) × Bool → ℝ) (hp : RepresentsDensity (binaryReference (PX : Measure (AteCube K))) P p)
    (hPositive : ∀ᵐ o ∂binaryReference (PX : Measure (AteCube K)),0 < p o)
    (hPLM : PlmLawCondition PX P) :
    ∃ θ : ℝ,∃ f : AteCube K → ℝ,Measurable f ∧
      (∀ᵐ x ∂(PX : Measure (AteCube K)),∀ d,binaryArmMean p d x=θ*(if d then (1 : ℝ) else 0)+f x) ∧
      (∀ᵐ x ∂(PX : Measure (AteCube K)),rawOutcomeMean p x=f x+θ*binaryPropensity p x ∧
        p ((x,true),true)=binaryPropensity p x*(rawOutcomeMean p x+θ*(1-binaryPropensity p x))) ∧
      Definitions.PlmEccTarget PX P=θ*(∫ x,binaryPropensity p x*(1-binaryPropensity p x) ∂(PX : Measure (AteCube K))) := by
  obtain ⟨θ,f,hf,hInt,hZero⟩ := hPLM.2
  have hReg := conditional_residual_regression PX P p hp hPositive θ f hInt hZero
  have hPosZ := (Measure.ae_ae_of_ae_prod hPositive).mono fun _ h => Measure.ae_count_iff.mp h
  have hPosX := (Measure.ae_ae_of_ae_prod hPosZ).mono fun _ h => Measure.ae_count_iff.mp h
  have hFacts : ∀ᵐ x ∂(PX : Measure (AteCube K)),rawOutcomeMean p x=f x+θ*binaryPropensity p x ∧
      p ((x,true),true)=binaryPropensity p x*(rawOutcomeMean p x+θ*(1-binaryPropensity p x)) := by
    filter_upwards [covariate_mass_one PX P p hp hPLM.1,hPosX,hReg] with x hm hpos hreg
    exact regression_implies_factorization p x hm hpos θ (f x) hreg
  refine ⟨θ,f,hf,hReg,hFacts,?_⟩
  rw [(actual_target_raw_integral PX P p hp hPLM.1).2.2]
  calc
    _ = ∫ x,θ*(binaryPropensity p x*(1-binaryPropensity p x)) ∂(PX : Measure (AteCube K)) := by
      apply integral_congr_ae
      filter_upwards [hFacts] with x hx
      rw [hx.2]
      ring
    _ = _ := integral_const_mul _ _

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (binaryReference ↑PX) P p`)](hyp:hp); [the equality `P.map ⋯ = PX`](hyp:hX). Then [The raw conditional treatment variance is integrable under the original fixed covariate law](goal).

In notation: `Integrable (fun x => binaryPropensity p x * (1 - binaryPropensity p x)) ↑PX`. -/
lemma variance_integrable {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (P : ProbabilityMeasure ((X × Bool) × Bool)) (p : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference (PX : Measure X)) P p)
    (hX : P.map (measurable_fst.comp measurable_fst).aemeasurable=PX) :
    Integrable (fun x => binaryPropensity p x*(1-binaryPropensity p x)) (PX : Measure X) := by
  have hg := (raw_means_measurable p hp.1).1
  apply Integrable.of_bound (hg.mul (measurable_const.sub hg)).aestronglyMeasurable 1
  filter_upwards [raw_means_range_ae PX P p hp hX] with x hx
  have hNonneg : 0 ≤ binaryPropensity p x*(1-binaryPropensity p x) := mul_nonneg hx.1.1 (by linarith [hx.1.2])
  change |binaryPropensity p x*(1-binaryPropensity p x)| ≤ 1
  rw [abs_of_nonneg hNonneg]
  nlinarith [sq_nonneg (binaryPropensity p x)]

/-- With [`p` represents the density of `P` relative to `(binaryReference (PX : Measure (AteCube K)))`](hyp:hp); [the actual covariate law equaling PX and existence of a law-specific scalar slope and measurable baseline whose binary-outcome residual is integrable and has conditional expectation zero given covariates and treatment](hyp:hPLM); [a positive c below one half with both the selected propensity and selected outcome mean between c and 1-c at every covariate](hyp:hOverlap), [The raw average treatment variance under PX is at least c*(1-c) and is strictly positive](goal).

The original selected-nuisance overlap assumption supplies a strictly positive quantitative lower bound on the raw average treatment variance. -/
lemma anchor_variance_positive {K : ℕ}
    (PX : ProbabilityMeasure (AteCube K)) (P : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (p : (AteCube K × Bool) × Bool → ℝ) (hp : RepresentsDensity (binaryReference (PX : Measure (AteCube K))) P p)
    (hPLM : PlmLawCondition PX P) (c : ℝ) (hOverlap : Assumptions.PlmAnchorOverlap PX P c) :
    c*(1-c) ≤ (∫ x,binaryPropensity p x*(1-binaryPropensity p x) ∂(PX : Measure (AteCube K))) ∧
      0 < (∫ x,binaryPropensity p x*(1-binaryPropensity p x) ∂(PX : Measure (AteCube K))) := by
  have hI := variance_integrable PX P p hp hPLM.1
  have hG := (actual_plm_means PX P p hp).1
  have hLower : ∀ᵐ x ∂(PX : Measure (AteCube K)),c*(1-c) ≤ binaryPropensity p x*(1-binaryPropensity p x) := by
    filter_upwards [hG] with x hx
    have hB := hOverlap.2.2 x
    rw [hx] at hB
    nlinarith [mul_nonneg (sub_nonneg.mpr hB.1) (sub_nonneg.mpr hB.2.1)]
  have hIntegral := integral_mono_ae (integrable_const (c*(1-c))) hI hLower
  have hBound : c*(1-c) ≤ (∫ x,binaryPropensity p x*(1-binaryPropensity p x) ∂(PX : Measure (AteCube K))) := by
    simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul] using hIntegral
  exact ⟨hBound,(mul_pos hOverlap.1 (by linarith [hOverlap.2.1])).trans_le hBound⟩


/-- Assume [for almost every `o ∂binaryReference (PX : Measure X)`, `p o` is positive](hyp:hPositive); [for almost every `x ∂(PX : Measure X)`, for every `d`, `binaryArmMean p d x` equals `θ*(if d then (1 : ℝ) else 0)+f x`](hyp:hReg). Then [A scalar slope in the positive binary model has absolute value strictly below one](goal). -/
lemma slope_bound_of_regression {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (p : (X × Bool) × Bool → ℝ)
    (hPositive : ∀ᵐ o ∂binaryReference (PX : Measure X),0 < p o) (θ : ℝ) (f : X → ℝ)
    (hReg : ∀ᵐ x ∂(PX : Measure X),∀ d,binaryArmMean p d x=θ*(if d then (1 : ℝ) else 0)+f x) :
    |θ| < 1 := by
  have hPosZ := (Measure.ae_ae_of_ae_prod hPositive).mono fun _ h => Measure.ae_count_iff.mp h
  have hPosX := (Measure.ae_ae_of_ae_prod hPosZ).mono fun _ h => Measure.ae_count_iff.mp h
  obtain ⟨x,hx,hpos⟩ := (hReg.and hPosX).exists
  have hRange (d : Bool) : 0 < binaryArmMean p d x ∧ binaryArmMean p d x < 1 := by
    change 0 < p ((x,d),true)/(p ((x,d),false)+p ((x,d),true)) ∧
      p ((x,d),true)/(p ((x,d),false)+p ((x,d),true)) < 1
    have hm := add_pos (hpos d false) (hpos d true)
    exact ⟨div_pos (hpos d true) hm,(div_lt_one hm).mpr (by linarith [hpos d false])⟩
  have hF := hx false
  have hT := hx true
  norm_num at hF hT
  exact abs_lt.mpr ⟨by linarith [(hRange false).1,(hRange false).2,(hRange true).1,(hRange true).2],
    by linarith [(hRange false).1,(hRange false).2,(hRange true).1,(hRange true).2]⟩

end Papers.GeneralFunctional.PlmLawComponents
