module
public import Papers.GeneralFunctional.WadAnchorComponents
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.WadTargetComponents
open WadAnchorComponents

/-- With [a C1 probability-density weight on the unit interval that vanishes at both endpoints for `ω`](hyp:hω), [The original weight derivative within the closed dose interval is globally measurable without assuming the weight is globally smooth](goal). -/
lemma weight_derivative_measurable (ω : ℝ → ℝ) (hω : WadWeight ω) :
    Measurable (derivWithin ω (Set.Icc (0 : ℝ) 1)) := by
  classical
  let df := derivWithin ω (Set.Icc (0 : ℝ) 1)
  have hCont : ContinuousOn df (Set.Icc (0 : ℝ) 1) :=
    ((contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mp hω.1).2
  have hMeas : Measurable ((Set.Icc (0 : ℝ) 1).piecewise df (fun _ => 0)) :=
    hCont.measurable_piecewise continuousOn_const measurableSet_Icc
  have hEq : (Set.Icc (0 : ℝ) 1).piecewise df (fun _ => 0)=df := by
    funext d
    by_cases hd : d ∈ Set.Icc (0 : ℝ) 1
    · simp [hd]
    · have hZero : df d=0 := derivWithin_zero_of_notMem_closure (by simpa only [isClosed_Icc.closure_eq] using hd)
      simp [hd,hZero]
  rwa [hEq] at hMeas

/-- Assume [C1 regularity on the closed unit interval, unit-interval density normalization, and zero values at both endpoints (`WadWeight ω`)](hyp:hω). Then [The original C1 interval weight has one positive uniform bound on its actual derivativeWithin,including its zero values outside the interval](goal).

The conclusion in notation is `∃ B, 0 < B ∧ ∀ (d : ℝ), |derivWithin ω (Set.Icc 0 1) d| ≤ B`. -/
lemma weight_derivative_bound (ω : ℝ → ℝ) (hω : WadWeight ω) :
    ∃ B : ℝ,0 < B ∧ ∀ d : ℝ,|derivWithin ω (Set.Icc 0 1) d| ≤ B := by
  have hCont : ContinuousOn (derivWithin ω (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1) :=
    ((contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mp hω.1).2
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont
  refine ⟨1+|B|,by positivity,?_⟩
  intro d
  by_cases hd : d ∈ Set.Icc (0 : ℝ) 1
  · have h := hB d hd
    rw [Real.norm_eq_abs] at h
    exact h.trans (by linarith [le_abs_self B])
  · rw [derivWithin_zero_of_notMem_closure (by simpa only [isClosed_Icc.closure_eq] using hd),abs_zero]
    positivity

/-- With [measurability of `p`](hyp:hp), [The original raw continuous-dose binary regression is jointly measurable for every measurable represented density](goal). -/
lemma regression_measurable {X : Type*} [MeasurableSpace X]
    (p : (X × ℝ) × Bool → ℝ) (hp : Measurable p) :
    Measurable (fun z : X × ℝ => continuousRegression p z.1 z.2) := by
  exact (hp.comp (measurable_id.prodMk measurable_const)).div
    ((hp.comp (measurable_id.prodMk measurable_const)).add (hp.comp (measurable_id.prodMk measurable_const)))

/-- Assume [`l` is positive](hyp:hl); [`(fun dy : ℝ × Bool => p ((x,dy.1),dy.2))` belongs to `wadSliceClass l u Cd`](hyp:hSlice); [`d` belongs to `Set.Icc (0 : ℝ) 1`](hyp:hd). Then [The original declared positive smooth slice gives the unit-interval regression range at every closed-interval dose](goal). -/
lemma regression_range {X : Type*} (p : (X × ℝ) × Bool → ℝ) (x : X) (l u Cd : ℝ) (hl : 0 < l)
    (hSlice : (fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (d : ℝ) (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ continuousRegression p x d ∧ continuousRegression p x d ≤ 1 := by
  have hf := (hSlice.2 d hd false).1
  have ht := (hSlice.2 d hd true).1
  have hM : 0 < p ((x,d),false)+p ((x,d),true) := by linarith
  exact ⟨div_nonneg (by linarith) hM.le,(div_le_one hM).mpr (by linarith)⟩

/-- Assume [`F` is measurable](hyp:hF); [`ω` is a C1 unit-interval density vanishing at both endpoints](hyp:hω). Then [The original WAD linear integral is measurable in the arbitrary covariate parameter from joint raw measurability](goal). -/
lemma linear_integral_measurable {X : Type*} [MeasurableSpace X]
    (F : X × ℝ → ℝ) (hF : Measurable F) (ω : ℝ → ℝ) (hω : WadWeight ω) :
    Measurable (fun x => ∫ d in (0 : ℝ)..1,-derivWithin ω (Set.Icc 0 1) d*F (x,d)) := by
  exact WeakIntervalComponents.measurable_interval_integral
    (fun z : X × ℝ => -derivWithin ω (Set.Icc 0 1) z.2*F z)
    (((weight_derivative_measurable ω hω).comp measurable_snd).neg.mul hF)
    (fun _ => 0) (fun _ => 1) measurable_const measurable_const (fun _ => by norm_num)

/-- With [nonnegativity of `B`](hyp:hB); [for every `(d : ℝ)`, the bound `|derivWithin ω (Icc 0 1) d| ≤ B`](hyp:hWeight); [for every `d ∈ Icc 0 1`, nonnegativity of `f d` and the bound `f d ≤ 1`](hyp:hf), [A bounded original weight derivative and unit-interval regression bound the actual WAD linear integral](goal). -/
lemma linear_integral_bound (f ω : ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hWeight : ∀ d,|derivWithin ω (Set.Icc 0 1) d| ≤ B)
    (hf : ∀ d ∈ Set.Icc (0 : ℝ) 1,0 ≤ f d ∧ f d ≤ 1) :
    |∫ d in (0 : ℝ)..1,-derivWithin ω (Set.Icc 0 1) d*f d| ≤ B := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun d => -derivWithin ω (Set.Icc 0 1) d*f d) (C := B) (by
      intro d hd
      have hdin : d ∈ Set.Ioc (0 : ℝ) 1 := by simpa only [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hd
      have hG := hf d ⟨hdin.1.le,hdin.2⟩
      rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg hG.1]
      exact (mul_le_mul (hWeight d) hG.2 hG.1 hB).trans_eq (by ring))
  simpa using h

/-- Assume [`p` represents the density of `P` relative to `(continuousReference μX)`](hyp:hp); [`l` is positive](hyp:hl); [for almost every `o ∂continuousReference μX`, `l/2` is at most `p o` and `p o` is at most `2*u`](hyp:hBounds); [the density has a jointly measurable weak dose derivative on almost every covariate fibre with reference-almost-everywhere absolute bound twice the dose budget (`WadWeakDomain μX Cd p`)](hyp:hWeak); [for almost every `x ∂μX`, `(fun dy : ℝ × Bool => p ((x,dy.1),dy.2))` belongs to `wadSliceClass l u Cd`](hyp:hSmooth); [`ω` is a C1 unit-interval density vanishing at both endpoints](hyp:hω); [`Q` equals `trainingMarginal P`](hyp:hQ). Then [Proves absolute integrability before identifying the original fixed-weak WAD target with its linear regression integral under the actual coupled candidate laws](goal). -/
lemma actual_target_raw_agreement {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (hp : RepresentsDensity (continuousReference μX) P p)
    (l u Cd : ℝ) (hl : 0 < l)
    (hBounds : ∀ᵐ o ∂continuousReference μX,l/2 ≤ p o ∧ p o ≤ 2*u)
    (hWeak : WadWeakDomain μX Cd p)
    (hSmooth : ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (hQ : Q=trainingMarginal P) :
    Integrable (fun o : (X × ℝ) × Bool => ∫ d in (0 : ℝ)..1,-derivWithin ω (Set.Icc 0 1) d*continuousRegression p o.1.1 d) (P : Measure _) ∧
    Integrable (fun o : (X × ℝ) × Bool => ∫ d in (0 : ℝ)..1,ω d*weakIntervalDerivative (continuousRegression p o.1.1) d) (P : Measure _) ∧
    Definitions.WadTarget μX P ω=∫ z,wadLinearMap ω z (Definitions.selectedGamma continuousGammaSlice p) ∂(Q : Measure _) := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  let I : X → ℝ := fun x => ∫ d in (0 : ℝ)..1,-derivWithin ω (Set.Icc 0 1) d*continuousRegression p x d
  let J : X → ℝ := fun x => ∫ d in (0 : ℝ)..1,ω d*weakIntervalDerivative (continuousRegression p x) d
  have hMeas : Measurable I := linear_integral_measurable (fun z : X × ℝ => continuousRegression p z.1 z.2) (regression_measurable p hp.1) ω hω
  obtain ⟨B,hB,hWeight⟩ := weight_derivative_bound ω hω
  have hBoundX : ∀ᵐ x ∂μX,|I x| ≤ B := hSmooth.mono fun x hx =>
    linear_integral_bound (continuousRegression p x) ω B hB.le hWeight (fun d hd => regression_range p x l u Cd hl hx d hd)
  have hEqX : J =ᵐ[μX] I := hSmooth.mono fun x hx => weighted_weak_integration_by_parts (regression_c1 p x l u Cd hl hx) hω
  have hAC : (P : Measure ((X × ℝ) × Bool)) ≪ continuousReference μX := by
    rw [← hp.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hProj := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).comp
    (Measure.quasiMeasurePreserving_fst (μ := μX.prod intervalReference) (ν := (Measure.count : Measure Bool)))
  have hBoundP : ∀ᵐ o ∂(P : Measure ((X × ℝ) × Bool)),|I o.1.1| ≤ B := (hProj.ae hBoundX).filter_mono hAC.ae_le
  have hEqP : (fun o : (X × ℝ) × Bool => J o.1.1) =ᵐ[(P : Measure ((X × ℝ) × Bool))] (fun o => I o.1.1) := hAC.ae_eq (hProj.ae_eq hEqX)
  have hInt : Integrable (fun o : (X × ℝ) × Bool => I o.1.1) (P : Measure _) :=
    Integrable.of_bound (hMeas.comp (measurable_fst.comp measurable_fst)).aestronglyMeasurable B
      (hBoundP.mono fun o ho => by simpa only [Real.norm_eq_abs] using ho)
  have hMap : (∫ z : X × ℝ,I z.1 ∂(Q : Measure _))=∫ o : (X × ℝ) × Bool,I o.1.1 ∂(P : Measure _) := by
    rw [hQ]
    change (∫ z : X × ℝ,I z.1 ∂Measure.map Prod.fst (P : Measure ((X × ℝ) × Bool)))=_
    exact integral_map measurable_fst.aemeasurable (hMeas.comp measurable_fst).aestronglyMeasurable
  refine ⟨hInt,hInt.congr hEqP.symm,?_⟩
  change Definitions.WadTarget μX P ω=(∫ z : X × ℝ,I z.1 ∂(Q : Measure _))
  rw [wadTarget_eq_raw μX P p ω (l/2) (2*u) Cd (half_pos hl) hp hBounds hWeak hω]
  exact (integral_congr_ae hEqP).trans hMap.symm

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) Phat phat`)](hyp:hp); [the WAD anchor density lower and upper bounds (`Assumptions.WadAnchorDensityBounds μX phat l u`)](hyp:hb); [the WAD anchor dose differentiability and derivative bound (`Assumptions.WadAnchorDensityDerivative phat Cd`)](hyp:hd); [continuous differentiability of the weight on the unit interval, unit-interval density normalization, and zero endpoint values (`WadWeight ω`)](hyp:hω). Then [The actual original WAD target agrees with the general Cs integral target on the entire original declared smooth coupled model](goal).

In notation: `have p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat; have laws := applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l / 2) (2 * u); have smooth := {P | P ∈ laws ∧ ∀ᵐ (x : X) ∂μX, (fun dy => p P ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd}; have model := noShiftLocalModel smooth; have γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P); ∀ PQ ∈ model, Definitions.WadTarget μX PQ.1 ω = Definitions.CsTargetFunctional (wadLinearMap ω) γ PQ.1 PQ.2`. -/
lemma concrete_actual_target_agreement {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd r : ℝ)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (ω : ℝ → ℝ) (hω : WadWeight ω) :
    let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let laws := applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l/2) (2*u)
    let smooth := {P ∈ laws | ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p P ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd}
    let model := noShiftLocalModel smooth
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    ∀ PQ ∈ model,Definitions.WadTarget μX PQ.1 ω=Definitions.CsTargetFunctional (wadLinearMap ω) γ PQ.1 PQ.2 := by
  dsimp only
  intro PQ hPQ
  have hAnchorWeak := anchor_weak_domain μX phat hp.1 Cd hd
  have hPres := selected_candidate μX Phat phat hp Cd hAnchorWeak r l u PQ.1 hPQ.1.1
  exact (actual_target_raw_agreement μX PQ.1 PQ.2 _ hPres.1 l u Cd hb.1 hPres.2.2.2 hPres.2.1 hPQ.1.2 ω hω hPQ.2).2.2


/-- [The actual finite-outcome marginal density is the sum of the same two raw outcome cells for arbitrary covariate space](goal). -/
lemma binary_marginal_formula {Z : Type*} (p : Z × Bool → ℝ) (z : Z) :
    marginalDensity (Measure.count : Measure Bool) p z=p (z,false)+p (z,true) := by
  simp only [marginalDensity,integral_count,Fintype.sum_bool]
  ring

/-- [Computes the actual conditional binary residual mean,including the zero-marginal branch,for arbitrary covariate space](goal). -/
lemma score_mean_cases {Z : Type*} (p : Z × Bool → ℝ) (z : Z) (a : ℝ) :
    conditionalScoreMean (Measure.count : Measure Bool) p binaryMeanScore z a=
      if p (z,false)+p (z,true)=0 then 0 else p (z,true)/(p (z,false)+p (z,true))-a := by
  by_cases hm : p (z,false)+p (z,true)=0
  · rw [if_pos hm]
    unfold conditionalScoreMean
    rw [binary_marginal_formula,hm,div_zero]
  · rw [if_neg hm]
    simp only [conditionalScoreMean,binary_marginal_formula,integral_count,Fintype.sum_bool,binaryMeanScore]
    norm_num
    field_simp [hm]
    ring

/-- [Computes the genuine first and nested second scalar conditional score derivatives,including zero raw marginals](goal). -/
lemma score_derivative_cases {Z : Type*} (p : Z × Bool → ℝ) (g : Z → ℝ) (z : Z) :
    conditionalScoreDerivative (Measure.count : Measure Bool) p binaryMeanScore g z=
      (if p (z,false)+p (z,true)=0 then 0 else -1) ∧
    conditionalScoreSecondDerivative (Measure.count : Measure Bool) p binaryMeanScore g z=0 := by
  by_cases hm : p (z,false)+p (z,true)=0
  · have hCurve : (fun t => conditionalScoreMean (Measure.count : Measure Bool) p binaryMeanScore z (g z+t))=(fun _ : ℝ => (0 : ℝ)) := by
      funext t
      rw [score_mean_cases,if_pos hm]
    constructor
    · simp only [conditionalScoreDerivative,hCurve,if_pos hm,deriv_const]
    · simp only [conditionalScoreSecondDerivative,hCurve,deriv_const]
  · have hCurve : (fun t => conditionalScoreMean (Measure.count : Measure Bool) p binaryMeanScore z (g z+t))=
        (fun t => p (z,true)/(p (z,false)+p (z,true))-(g z+t)) := by
      funext t
      rw [score_mean_cases,if_neg hm]
    have hD (a : ℝ) : HasDerivAt (fun t => p (z,true)/(p (z,false)+p (z,true))-(g z+t)) (-1) a := by
      let : NormedAlgebra ℝ ℝ := NormedAlgebra.id ℝ
      have hConst : HasDerivAt (fun _ : ℝ => p (z,true)/(p (z,false)+p (z,true))) (0 : ℝ) a := hasDerivAt_const a _
      have hShift : HasDerivAt (fun t : ℝ => g z+t) (0+1 : ℝ) a := (hasDerivAt_const a (g z)).add (hasDerivAt_id a)
      have hSub : HasDerivAt (fun t : ℝ => p (z,true)/(p (z,false)+p (z,true))-(g z+t)) (0-(0+1) : ℝ) a := hConst.sub hShift
      simpa only [zero_add,zero_sub] using hSub
    constructor
    · rw [conditionalScoreDerivative,hCurve,if_neg hm]
      exact (hD 0).deriv
    · rw [conditionalScoreSecondDerivative,hCurve]
      have hDFun : (fun a => deriv (fun t => p (z,true)/(p (z,false)+p (z,true))-(g z+t)) a)=(fun _ : ℝ => (-1 : ℝ)) :=
        funext fun a => (hD a).deriv
      rw [hDFun]
      exact (hasDerivAt_const (0 : ℝ) (-1 : ℝ)).deriv

/-- Assume [measurability (`Measurable p`)](hyp:hp). Then [The actual conditional residual derivative is measurable from the raw density without an unrelated supplied derivative](goal).

In notation: `Measurable (conditionalScoreDerivative Measure.count p binaryMeanScore g)`. -/
lemma score_derivative_measurable {Z : Type*} [MeasurableSpace Z] (p : Z × Bool → ℝ) (hp : Measurable p) (g : Z → ℝ) :
    Measurable (conditionalScoreDerivative (Measure.count : Measure Bool) p binaryMeanScore g) := by
  classical
  have hm : Measurable (fun z => p (z,false)+p (z,true)) :=
    (hp.comp (measurable_id.prodMk measurable_const)).add (hp.comp (measurable_id.prodMk measurable_const))
  have hSet : MeasurableSet {z | p (z,false)+p (z,true)=0} := measurableSet_eq_fun hm measurable_const
  have hEq : conditionalScoreDerivative (Measure.count : Measure Bool) p binaryMeanScore g=
      (fun z => if p (z,false)+p (z,true)=0 then (0 : ℝ) else -1) := funext fun z => (score_derivative_cases p g z).1
  rw [hEq]
  exact measurable_const.piecewise hSet measurable_const

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μZ.prod Measure.count) P p`)](hyp:hp). Then [The actual population first derivative is minus one and the second is zero under every represented finite-outcome candidate law](goal).

In notation: `∀ᵐ (z : Z) ∂↑(trainingMarginal P), conditionalScoreDerivative Measure.count p binaryMeanScore g z = -1 ∧ conditionalScoreSecondDerivative Measure.count p binaryMeanScore g z = 0`. -/
lemma population_score_derivatives {Z : Type*} [MeasurableSpace Z]
    (μZ : Measure Z) [SigmaFinite μZ] (P : ProbabilityMeasure (Z × Bool)) (p : Z × Bool → ℝ)
    (hp : RepresentsDensity (μZ.prod (Measure.count : Measure Bool)) P p) (g : Z → ℝ) :
    ∀ᵐ z ∂(trainingMarginal P : Measure Z),
      conditionalScoreDerivative (Measure.count : Measure Bool) p binaryMeanScore g z= -1 ∧
      conditionalScoreSecondDerivative (Measure.count : Measure Bool) p binaryMeanScore g z=0 := by
  filter_upwards [GeneralUpperBiasComponents.marginal_density_positive μZ (Measure.count : Measure Bool) P p hp] with z hz
  rw [binary_marginal_formula] at hz
  have h := score_derivative_cases p g z
  simpa only [if_neg hz.ne'] using h

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) P p`](hyp:hp), and [positivity `0 < l`](hyp:hl), and [the almost-everywhere bounds `∀ᵐ o ∂continuousReference μX,l/2 ≤ p o ∧ p o ≤ 2*u`](hyp:hBounds). Then [Proves the original actual conditional residual expectation given continuous dose and covariates is zero,after proving residual integrability](goal).

The conclusion in notation is `Definitions.ScoreMoment P (fun x z => continuousRegression p z.1 z.2) binaryMeanScore`. -/
lemma raw_score_moment {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (P : ProbabilityMeasure ((X × ℝ) × Bool))
    (p : (X × ℝ) × Bool → ℝ) (hp : RepresentsDensity (continuousReference μX) P p)
    (l u : ℝ) (hl : 0 < l) (hBounds : ∀ᵐ o ∂continuousReference μX,l/2 ≤ p o ∧ p o ≤ 2*u) :
    Definitions.ScoreMoment P (fun _ z => continuousRegression p z.1 z.2) binaryMeanScore := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  let g := fun z : X × ℝ => continuousRegression p z.1 z.2
  have hg : Measurable g := regression_measurable p hp.1
  have hCells := (Measure.ae_ae_of_ae_prod hBounds).mono fun z h => Measure.ae_count_iff.mp h
  have hRange : ∀ᵐ z ∂μX.prod intervalReference,0 ≤ g z ∧ g z ≤ 1 := by
    filter_upwards [hCells] with z hz
    have hM : 0 < p (z,false)+p (z,true) := by linarith [(hz false).1,(hz true).1]
    exact ⟨div_nonneg (by linarith [(hz true).1]) hM.le,(div_le_one hM).mpr (by linarith [(hz false).1])⟩
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod intervalReference) (Measure.count : Measure Bool) P p hp
  have hAC : (trainingMarginal P : Measure (X × ℝ)) ≪ μX.prod intervalReference := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hPull : ∀ᵐ o ∂(P : Measure ((X × ℝ) × Bool)),0 ≤ g o.1 ∧ g o.1 ≤ 1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hRange.filter_mono hAC.ae_le)
  have hBool : Measurable (fun y : Bool => if y then (1 : ℝ) else 0) := measurable_of_countable _
  have hMeas : Measurable (fun o : (X × ℝ) × Bool => binaryMeanScore o (g o.1)) :=
    (hBool.comp measurable_snd).sub (hg.comp measurable_fst)
  have hInt : Integrable (fun o : (X × ℝ) × Bool => binaryMeanScore o (g o.1)) (P : Measure _) := by
    apply Integrable.of_bound hMeas.aestronglyMeasurable 1
    filter_upwards [hPull] with o ho
    have hY : 0 ≤ (if o.2 then (1 : ℝ) else 0) ∧ (if o.2 then (1 : ℝ) else 0) ≤ 1 := by cases o.2 <;>norm_num
    change |(if o.2 then (1 : ℝ) else 0)-g o.1| ≤ 1
    exact abs_le.mpr ⟨by linarith [ho.1,ho.2,hY.1,hY.2],by linarith [ho.1,ho.2,hY.1,hY.2]⟩
  have hRoot : ∀ᵐ z ∂μX.prod intervalReference,conditionalScoreMean (Measure.count : Measure Bool) p binaryMeanScore z (g z)=0 := by
    filter_upwards [hCells] with z hz
    have hM : 0 < p (z,false)+p (z,true) := by linarith [(hz false).1,(hz true).1]
    rw [score_mean_cases,if_neg hM.ne']
    exact sub_self _
  have hCE := GeneralUpperBiasComponents.score_condExp (μX.prod intervalReference) (Measure.count : Measure Bool) P p binaryMeanScore g hp hInt
  exact hCE.trans (ae_of_ae_map measurable_fst.aemeasurable (hRoot.filter_mono hAC.ae_le))

-- keep: Currently unused saved-checkpoint/API compatibility endpoint concrete_score_moment in WadTargetComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hp), and [positive lower and upper anchor-density bounds holding almost everywhere under the continuous-dose binary-outcome reference (`Assumptions.WadAnchorDensityBounds μX phat l u`)](hyp:hb), and [positive dose-derivative budget, C1 dose sections, and the stated within-derivative cap at every covariate and outcome (`Assumptions.WadAnchorDensityDerivative phat Cd`)](hyp:hd). Then [Every original smooth coupled-model candidate satisfies the complete original ScoreMoment predicate for the actual selected regression](goal).

The conclusion in notation is `have p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat; have laws := applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l / 2) (2 * u); have smooth := {P | P ∈ laws ∧ ∀ᵐ (x : X) ∂μX, (fun dy => p P ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd}; have γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P); ∀ PQ ∈ noShiftLocalModel smooth, Definitions.ScoreMoment PQ.1 γ binaryMeanScore`. -/
lemma concrete_score_moment {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd r : ℝ)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd) :
    let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let laws := applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l/2) (2*u)
    let smooth := {P ∈ laws | ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p P ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd}
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    ∀ PQ ∈ noShiftLocalModel smooth,Definitions.ScoreMoment PQ.1 γ binaryMeanScore := by
  dsimp only
  intro PQ hPQ
  have hWeak := anchor_weak_domain μX phat hp.1 Cd hd
  have hPres := selected_candidate μX Phat phat hp Cd hWeak r l u PQ.1 hPQ.1.1
  exact raw_score_moment μX PQ.1 _ hPres.1 l u hb.1 hPres.2.2.2

end Papers.GeneralFunctional.WadTargetComponents
