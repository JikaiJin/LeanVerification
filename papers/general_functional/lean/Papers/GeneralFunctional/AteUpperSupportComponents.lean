module
public import Papers.GeneralFunctional.T2
public import Mathlib.MeasureTheory.Measure.Support
@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.AteUpperSupportComponents

/-- For [threshold and value](hyp:G,x), [the absolute range bound](hyp:hx) implies [clipping returns the same value](goal). -/
lemma clipped_eq_of_abs_le (G x : ℝ) (hx : |x| ≤ G) :
    min G (max (-G) x) = x := by
  rw [max_eq_right (abs_le.mp hx).1,min_eq_right (abs_le.mp hx).2]

/-- For [a margin](hyp:c), [a real value](hyp:x) and [the strict upper margin bound](hyp:hc), [clipping lies between the margin and one minus the margin](goal). -/
lemma clipped_overlap (c x : ℝ) (hc : c < 1/2) :
    c ≤ min (1-c) (max c x) ∧ min (1-c) (max c x) ≤ 1-c := by
  exact ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩

/-- For [a margin and value](hyp:c,x), [membership in the overlap interval](hyp:hx) implies [clipping leaves the value unchanged](goal). -/
lemma clipped_overlap_eq (c x : ℝ) (hx : c ≤ x ∧ x ≤ 1-c) :
    min (1-c) (max c x) = x := by
  rw [max_eq_right hx.1,min_eq_right hx.2]

/-- For [an observation type and measurable structure](hyp:Ω), [a measure](hyp:μ), [two fits and a target](hyp:f,g,t), [almost-everywhere agreement of the fits](hyp:h) implies [equal extended L2 errors](goal). -/
lemma l2Error_congr_fit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f g t : Ω → ℝ) (h : f =ᵐ[μ] g) :
    l2Error μ f t = l2Error μ g t := by
  apply eLpNorm_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

/-- For [a causal probability system](hyp:system) with [finite covariate dimension](hyp:K), take
[covariates](hyp:Xobs), [treatment](hyp:D), and [observed and potential outcomes](hyp:Y,Y₁,Y₀)
with [their measurability certificates](hyp:hX,hD,hY,h₁,h₀). Assume [causal identification](hyp:hc)
and [almost-sure response bound](hyp:hb) at [the threshold](hyp:G). For [an overlap margin](hyp:c)
and [a positive tail parameter](hyp:δ,hδ), [the complete original ATE upper probability bound](goal)
holds for measurable fixed fits whose range and overlap bounds hold almost everywhere along the actual observed covariate law.
One positive constant precedes every positive sample count and both fits; the actual original
estimator, causal mean-difference target, nuisance errors and product-plus-inverse-square-root
rate remain unchanged. No separate pre-clipping fit is supplied. This theorem concerns fixed
fits; random training-sample transport is a separate obligation. -/
theorem AteUpperBoundAE (system : Causalean.PO.POSystem) {K : ℕ}
    (Xobs : system.Ω → Fin K → ℝ) (D : system.Ω → Bool)
    (Y Y₁ Y₀ : system.Ω → ℝ)
    (hX : Measurable Xobs) (hD : Measurable D)
    (hY : Measurable Y) (h₁ : Measurable Y₁) (h₀ : Measurable Y₀)
    (G c δ : ℝ) (hδ : 0 < δ)
    (hc : Assumptions.AteStandingCausalIdentification system.μ Xobs D Y Y₁ Y₀)
    (hb : Assumptions.AteUpperResponseBounded system.μ Y G) :
    ∃ Cδ : ℝ, 0 < Cδ ∧ ∀ n : ℕ, ∀ hn : 0 < n,
      ∀ ghat : Bool → (Fin K → ℝ) → ℝ, ∀ mhat : (Fin K → ℝ) → ℝ,
      (∀ d, Measurable (ghat d)) → Measurable mhat →
      (∀ d, ∀ᵐ o ∂system.μ, |ghat d (Xobs o)| ≤ G) →
      (0 < c ∧ c < 1/2 ∧ ∀ᵐ o ∂system.μ, c ≤ mhat (Xobs o) ∧ mhat (Xobs o) ≤ 1-c) → ∀ εm εg : ℝ≥0,
      (∀ d, l2Error system.μ (fun o => ghat d (Xobs o))
        (sourceArmMean system.μ Xobs D Y d) ≤ εg) →
      l2Error system.μ (fun o => mhat (Xobs o)) (sourcePropensity system.μ Xobs D) ≤ εm →
      (Measure.pi (fun _ : Fin n => system.μ)).real
        {sample | |Definitions.AteDebiasEstimator n hn ghat mhat
          (fun i => ((Xobs (sample i), D (sample i)), Y (sample i))) -
          -- @realizes \theta^{\ate}(original causal mean difference in the error target)
          (∫ o, Y₁ o - Y₀ o ∂system.μ)| ≤
            Cδ * ((εm : ℝ) * (εg : ℝ) + (Real.sqrt n)⁻¹)} ≥ 1 - δ := by
  obtain ⟨C,hC,hRate⟩ := Papers.GeneralFunctional.AteUpperBound system Xobs D Y Y₁ Y₀
    hX hD hY h₁ h₀ G c δ hδ hc hb
  refine ⟨C,hC,?_⟩
  intro n hn ghat mhat hghat hmhat hclip hfit εm εg herrH herrM
  let g' := fun d x => min G (max (-G) (ghat d x))
  let m' := fun x => min (1-c) (max c (mhat x))
  have hgMeas (d : Bool) : Measurable (g' d) :=
    measurable_const.min (measurable_const.max (hghat d))
  have hmMeas : Measurable m' := measurable_const.min (measurable_const.max hmhat)
  have hgEq (d : Bool) : (fun o => g' d (Xobs o)) =ᵐ[system.μ] (fun o => ghat d (Xobs o)) := by
    filter_upwards [hclip d] with o ho
    exact clipped_eq_of_abs_le G _ ho
  have hmEq : (fun o => m' (Xobs o)) =ᵐ[system.μ] (fun o => mhat (Xobs o)) := by
    filter_upwards [hfit.2.2] with o ho
    exact clipped_overlap_eq c _ ho
  have hgError (d : Bool) : l2Error system.μ (fun o => g' d (Xobs o))
      (sourceArmMean system.μ Xobs D Y d) ≤ εg := by
    rw [l2Error_congr_fit system.μ _ _ _ (hgEq d)]
    exact herrH d
  have hmError : l2Error system.μ (fun o => m' (Xobs o))
      (sourcePropensity system.μ Xobs D) ≤ εm := by
    rw [l2Error_congr_fit system.μ _ _ _ hmEq]
    exact herrM
  have hProb := hRate n hn ghat g' m' hgMeas hmMeas (fun _ _ => rfl)
    ⟨hfit.1,hfit.2.1,fun x => clipped_overlap c (mhat x) hfit.2.1⟩ εm εg hgError hmError
  have hOne : ∀ᵐ o ∂system.μ,
      m' (Xobs o) = mhat (Xobs o) ∧ ∀ d, g' d (Xobs o) = ghat d (Xobs o) := by
    filter_upwards [hmEq,hgEq true,hgEq false] with o hm hg₁ hg₀
    refine ⟨hm,?_⟩
    intro d
    cases d
    · exact hg₀
    · exact hg₁
  have hSamples : ∀ᵐ sample ∂Measure.pi (fun _ : Fin n => system.μ),
      ∀ i, m' (Xobs (sample i)) = mhat (Xobs (sample i)) ∧
        ∀ d, g' d (Xobs (sample i)) = ghat d (Xobs (sample i)) := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval (fun _ : Fin n => system.μ) i).quasiMeasurePreserving.ae hOne
  have hEstimator : ∀ᵐ sample ∂Measure.pi (fun _ : Fin n => system.μ),
      Definitions.AteDebiasEstimator n hn g' m'
        (fun i => ((Xobs (sample i),D (sample i)),Y (sample i))) =
      Definitions.AteDebiasEstimator n hn ghat mhat
        (fun i => ((Xobs (sample i),D (sample i)),Y (sample i))) := by
    filter_upwards [hSamples] with sample hs
    unfold Definitions.AteDebiasEstimator
    apply congrArg (fun v : ℝ => (n : ℝ)⁻¹ * v)
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    rw [(hs i).1,(hs i).2 true,(hs i).2 false,(hs i).2 (D (sample i))]
  have hEvents : {sample | |Definitions.AteDebiasEstimator n hn g' m'
        (fun i => ((Xobs (sample i),D (sample i)),Y (sample i))) -
        (∫ o, Y₁ o-Y₀ o ∂system.μ)| ≤ C * ((εm : ℝ)*(εg : ℝ)+(Real.sqrt n)⁻¹)} =ᵐ[
        Measure.pi (fun _ : Fin n => system.μ)]
      {sample | |Definitions.AteDebiasEstimator n hn ghat mhat
        (fun i => ((Xobs (sample i),D (sample i)),Y (sample i))) -
        (∫ o, Y₁ o-Y₀ o ∂system.μ)| ≤ C * ((εm : ℝ)*(εg : ℝ)+(Real.sqrt n)⁻¹)} := by
    filter_upwards [hEstimator] with sample hs
    change (|Definitions.AteDebiasEstimator n hn g' m'
      (fun i => ((Xobs (sample i),D (sample i)),Y (sample i))) -
      (∫ o, Y₁ o-Y₀ o ∂system.μ)| ≤ C * ((εm : ℝ)*(εg : ℝ)+(Real.sqrt n)⁻¹)) =
      (|Definitions.AteDebiasEstimator n hn ghat mhat
      (fun i => ((Xobs (sample i),D (sample i)),Y (sample i))) -
      (∫ o, Y₁ o-Y₀ o ∂system.μ)| ≤ C * ((εm : ℝ)*(εg : ℝ)+(Real.sqrt n)⁻¹))
    rw [hs]
  rw [← measureReal_congr hEvents]
  exact hProb

/-- For [an observation type](hyp:Ω), [a finite dimension](hyp:K), [a measure](hyp:μ), and [a covariate map](hyp:X) with [measurability](hyp:hX), let [a property](hyp:B) hold [on the support of the mapped measure](hyp:hB); then [it holds almost surely along the covariate map](goal). -/
lemma support_bound_ae {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (μ : Measure Ω) (X : Ω → Fin K → ℝ) (hX : Measurable X)
    (B : (Fin K → ℝ) → Prop)
    (hB : ∀ x ∈ (μ.map X).support, B x) : ∀ᵐ o ∂μ, B (X o) := by
  apply ae_of_ae_map hX.aemeasurable
  have hSupp : ∀ᵐ x ∂μ.map X, x ∈ (μ.map X).support := Measure.support_mem_ae
  filter_upwards [hSupp] with x hx
  exact hB x hx

/-- For [a causal probability system](hyp:system) with [finite covariate dimension](hyp:K), take
[covariates](hyp:Xobs), [treatment](hyp:D), and [observed and potential outcomes](hyp:Y,Y₁,Y₀)
with [their measurability certificates](hyp:hX,hD,hY,h₁,h₀). Assume [causal identification](hyp:hc)
and [almost-sure response bound](hyp:hb) at [the threshold](hyp:G). For [an overlap margin](hyp:c)
and [a positive tail parameter](hyp:δ,hδ), [the complete original ATE upper probability bound](goal)
holds for measurable fixed fits whose range and overlap bounds hold on the topological support of the actual mapped covariate law.
One positive constant precedes every positive sample count and both fits; the actual original
estimator, causal mean-difference target, nuisance errors and product-plus-inverse-square-root
rate remain unchanged. No separate pre-clipping fit is supplied. This theorem concerns fixed
fits; random training-sample transport is a separate obligation. -/
theorem AteUpperBoundSupport (system : Causalean.PO.POSystem) {K : ℕ}
    (Xobs : system.Ω → Fin K → ℝ) (D : system.Ω → Bool)
    (Y Y₁ Y₀ : system.Ω → ℝ)
    (hX : Measurable Xobs) (hD : Measurable D)
    (hY : Measurable Y) (h₁ : Measurable Y₁) (h₀ : Measurable Y₀)
    (G c δ : ℝ) (hδ : 0 < δ)
    (hc : Assumptions.AteStandingCausalIdentification system.μ Xobs D Y Y₁ Y₀)
    (hb : Assumptions.AteUpperResponseBounded system.μ Y G) :
    ∃ Cδ : ℝ, 0 < Cδ ∧ ∀ n : ℕ, ∀ hn : 0 < n,
      ∀ ghat : Bool → (Fin K → ℝ) → ℝ, ∀ mhat : (Fin K → ℝ) → ℝ,
      (∀ d, Measurable (ghat d)) → Measurable mhat →
      (∀ d, ∀ x ∈ ((system.μ).map Xobs).support, |ghat d x| ≤ G) →
      (0 < c ∧ c < 1/2 ∧ ∀ x ∈ ((system.μ).map Xobs).support, c ≤ mhat x ∧ mhat x ≤ 1-c) → ∀ εm εg : ℝ≥0,
      (∀ d, l2Error system.μ (fun o => ghat d (Xobs o))
        (sourceArmMean system.μ Xobs D Y d) ≤ εg) →
      l2Error system.μ (fun o => mhat (Xobs o)) (sourcePropensity system.μ Xobs D) ≤ εm →
      (Measure.pi (fun _ : Fin n => system.μ)).real
        {sample | |Definitions.AteDebiasEstimator n hn ghat mhat
          (fun i => ((Xobs (sample i), D (sample i)), Y (sample i))) -
          -- @realizes \theta^{\ate}(original causal mean difference in the error target)
          (∫ o, Y₁ o - Y₀ o ∂system.μ)| ≤
            Cδ * ((εm : ℝ) * (εg : ℝ) + (Real.sqrt n)⁻¹)} ≥ 1 - δ := by
  obtain ⟨C,hC,hRate⟩ := AteUpperBoundAE system Xobs D Y Y₁ Y₀ hX hD hY h₁ h₀ G c δ hδ hc hb
  refine ⟨C,hC,?_⟩
  intro n hn ghat mhat hghat hmhat hclip hfit εm εg herrH herrM
  exact hRate n hn ghat mhat hghat hmhat
    (fun d => support_bound_ae system.μ Xobs hX _ (hclip d))
    ⟨hfit.1,hfit.2.1,support_bound_ae system.μ Xobs hX _ hfit.2.2⟩
    εm εg herrH herrM

/-- For [training and evaluation spaces](hyp:T,E), [probability measures](hyp:ν,μ),
and [a measurable joint event](hyp:A,hA), an [almost-sure section probability bound](hyp:hSections)
at [level q](hyp:q) implies [the same probability bound under the independent product law](goal). -/
lemma product_event_probability_lower {T E : Type*}
    [MeasurableSpace T] [MeasurableSpace E]
    (ν : Measure T) (μ : Measure E) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (A : Set (T × E)) (hA : MeasurableSet A) (q : ℝ)
    (hSections : ∀ᵐ t ∂ν, q ≤ μ.real {e | (t,e) ∈ A}) :
    q ≤ (ν.prod μ).real A := by
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
  rw [Measure.prod_apply hA]
  have hSec : ∀ᵐ t ∂ν, ENNReal.ofReal q ≤ μ (Prod.mk t ⁻¹' A) := by
    filter_upwards [hSections] with t ht
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr ht
  calc
    ENNReal.ofReal q = ∫⁻ _t, ENNReal.ofReal q ∂ν := by simp
    _ ≤ ∫⁻ t, μ (Prod.mk t ⁻¹' A) ∂ν := lintegral_mono_ae hSec

/-- For [an observation space](hyp:Ω), [dimension and training/evaluation sizes](hyp:K,m,n),
[a positive evaluation count](hyp:hn), and [observations](hyp:X,D,Y) with
[measurability](hyp:hX,hD,hY), [jointly measurable regression and propensity learners](hyp:g,f,hg,hf)
make [the original ATE estimator jointly measurable in the training and evaluation samples](goal). -/
lemma learned_estimator_measurable {Ω : Type*} [MeasurableSpace Ω] {K m n : ℕ}
    (hn : 0 < n) (X : Ω → Fin K → ℝ) (D : Ω → Bool) (Y : Ω → ℝ)
    (hX : Measurable X) (hD : Measurable D) (hY : Measurable Y)
    (g : Bool → ((Fin m → Ω) × (Fin K → ℝ)) → ℝ)
    (f : ((Fin m → Ω) × (Fin K → ℝ)) → ℝ)
    (hg : ∀ d, Measurable (g d)) (hf : Measurable f) :
    Measurable (fun v : (Fin m → Ω) × (Fin n → Ω) =>
      Definitions.AteDebiasEstimator n hn
        (fun d x => g d (v.1,x)) (fun x => f (v.1,x))
        (fun i => ((X (v.2 i),D (v.2 i)),Y (v.2 i)))) := by
  classical
  unfold Definitions.AteDebiasEstimator
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro i _
  have hEval : Measurable (fun v : (Fin m → Ω) × (Fin n → Ω) => v.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hInput := measurable_fst.prodMk (hX.comp hEval)
  have hM := hf.comp hInput
  have hG₁ := (hg true).comp hInput
  have hG₀ := (hg false).comp hInput
  have hDi := hD.comp hEval
  have hYi := hY.comp hEval
  have hSet : MeasurableSet {v : (Fin m → Ω) × (Fin n → Ω) | D (v.2 i) = true} :=
    measurableSet_eq_fun hDi measurable_const
  have hIndicator : Measurable (fun v : (Fin m → Ω) × (Fin n → Ω) =>
      if D (v.2 i) then (1 : ℝ) else 0) :=
    measurable_const.ite (measurableSet_eq_fun hDi measurable_const) measurable_const
  have hSelected : Measurable (fun v : (Fin m → Ω) × (Fin n → Ω) =>
      g (D (v.2 i)) (v.1,X (v.2 i))) := by
    have hIf : Measurable (fun v : (Fin m → Ω) × (Fin n → Ω) =>
        if D (v.2 i) = true then g true (v.1,X (v.2 i)) else g false (v.1,X (v.2 i))) :=
      hG₁.ite hSet hG₀
    convert hIf using 1
    funext v
    cases D (v.2 i) <;> simp
  exact (hG₁.sub hG₀).add
    (((hIndicator.sub hM).div (hM.mul (measurable_const.sub hM))).mul (hYi.sub hSelected))

/-- For [a causal probability system](hyp:system), [covariate dimension](hyp:K),
[covariates, treatment and observed/potential outcomes](hyp:Xobs,D,Y,Y₁,Y₀), and
[their measurability](hyp:hX,hD,hY,h₁,h₀), assume [causal identification](hyp:hc),
[bounded responses](hyp:hb) at [threshold G](hyp:G), and [a margin c](hyp:c).
For [every positive tail parameter](hyp:δ,hδ), [the complete ATE upper probability bound](goal)
holds under an explicit independent finite IID training/evaluation product law. One positive
constant precedes both sample sizes and every jointly measurable learner. Learners use only
observed training triples. Range, support overlap and both error certificates hold almost
surely over training; independence alone does not supply those accuracy certificates. -/
theorem AteUpperBoundIndependentTraining (system : Causalean.PO.POSystem) {K : ℕ}
    (Xobs : system.Ω → Fin K → ℝ) (D : system.Ω → Bool)
    (Y Y₁ Y₀ : system.Ω → ℝ)
    (hX : Measurable Xobs) (hD : Measurable D)
    (hY : Measurable Y) (h₁ : Measurable Y₁) (h₀ : Measurable Y₀)
    (G c δ : ℝ) (hδ : 0 < δ)
    (hc : Assumptions.AteStandingCausalIdentification system.μ Xobs D Y Y₁ Y₀)
    (hb : Assumptions.AteUpperResponseBounded system.μ Y G) :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, ∀ hn : 0 < n,
      let observed : (Fin m → system.Ω) → (Fin m → (((Fin K → ℝ) × Bool) × ℝ)) :=
        fun tr j => ((Xobs (tr j),D (tr j)),Y (tr j))
      ∀ g : Bool → ((Fin m → (((Fin K → ℝ) × Bool) × ℝ)) × (Fin K → ℝ)) → ℝ,
      ∀ f : ((Fin m → (((Fin K → ℝ) × Bool) × ℝ)) × (Fin K → ℝ)) → ℝ,
      (∀ d, Measurable (g d)) → Measurable f → ∀ εm εg : ℝ≥0,
      (∀ᵐ tr ∂Measure.pi (fun _ : Fin m => system.μ),
        (∀ d, ∀ x ∈ ((system.μ).map Xobs).support, |g d (observed tr,x)| ≤ G) ∧
        (0 < c ∧ c < 1/2 ∧ ∀ x ∈ ((system.μ).map Xobs).support,
          c ≤ f (observed tr,x) ∧ f (observed tr,x) ≤ 1-c) ∧
        (∀ d, l2Error system.μ (fun o => g d (observed tr,Xobs o))
          (sourceArmMean system.μ Xobs D Y d) ≤ εg) ∧
        l2Error system.μ (fun o => f (observed tr,Xobs o))
          (sourcePropensity system.μ Xobs D) ≤ εm) →
      ((Measure.pi (fun _ : Fin m => system.μ)).prod
        (Measure.pi (fun _ : Fin n => system.μ))).real
        {v | |Definitions.AteDebiasEstimator n hn
          (fun d x => g d (observed v.1,x)) (fun x => f (observed v.1,x))
          (fun i => ((Xobs (v.2 i),D (v.2 i)),Y (v.2 i))) -
          (∫ o, Y₁ o-Y₀ o ∂system.μ)| ≤
            C * ((εm : ℝ)*(εg : ℝ)+(Real.sqrt n)⁻¹)} ≥ 1-δ := by
  obtain ⟨C,hC,hRate⟩ := AteUpperBoundSupport system Xobs D Y Y₁ Y₀ hX hD hY h₁ h₀ G c δ hδ hc hb
  refine ⟨C,hC,?_⟩
  intro m n hn
  dsimp only
  intro g f hg hf εm εg hFits
  let observed : (Fin m → system.Ω) → (Fin m → (((Fin K → ℝ) × Bool) × ℝ)) :=
    fun tr j => ((Xobs (tr j),D (tr j)),Y (tr j))
  have hObs : Measurable observed := measurable_pi_lambda _ fun j =>
    ((hX.comp (measurable_pi_apply j)).prodMk (hD.comp (measurable_pi_apply j))).prodMk
      (hY.comp (measurable_pi_apply j))
  let gRaw := fun d (v : (Fin m → system.Ω) × (Fin K → ℝ)) => g d (observed v.1,v.2)
  let fRaw := fun (v : (Fin m → system.Ω) × (Fin K → ℝ)) => f (observed v.1,v.2)
  have hgRaw (d : Bool) : Measurable (gRaw d) :=
    (hg d).comp ((hObs.comp measurable_fst).prodMk measurable_snd)
  have hfRaw : Measurable fRaw :=
    hf.comp ((hObs.comp measurable_fst).prodMk measurable_snd)
  have hEst := learned_estimator_measurable hn Xobs D Y hX hD hY gRaw fRaw hgRaw hfRaw
  apply product_event_probability_lower
    (Measure.pi (fun _ : Fin m => system.μ)) (Measure.pi (fun _ : Fin n => system.μ))
    _ (measurableSet_le (by simpa only [Real.norm_eq_abs] using
      (hEst.sub_const (∫ o, Y₁ o-Y₀ o ∂system.μ)).norm) measurable_const) (1-δ)
  filter_upwards [hFits] with tr ht
  exact hRate n hn (fun d x => g d (observed tr,x)) (fun x => f (observed tr,x))
    (fun d => (hg d).comp (measurable_const.prodMk measurable_id))
    (hf.comp (measurable_const.prodMk measurable_id)) ht.1 ht.2.1 εm εg ht.2.2.1 ht.2.2.2

end Papers.GeneralFunctional.AteUpperSupportComponents
#print axioms Papers.GeneralFunctional.AteUpperSupportComponents.clipped_eq_of_abs_le
#print axioms Papers.GeneralFunctional.AteUpperSupportComponents.clipped_overlap
#print axioms Papers.GeneralFunctional.AteUpperSupportComponents.clipped_overlap_eq
#print axioms Papers.GeneralFunctional.AteUpperSupportComponents.l2Error_congr_fit

#print axioms Papers.GeneralFunctional.AteUpperSupportComponents.AteUpperBoundAE

#print axioms Papers.GeneralFunctional.AteUpperSupportComponents.support_bound_ae
#print axioms Papers.GeneralFunctional.AteUpperSupportComponents.AteUpperBoundSupport

#print axioms Papers.GeneralFunctional.AteUpperSupportComponents.product_event_probability_lower

#print axioms Papers.GeneralFunctional.AteUpperSupportComponents.learned_estimator_measurable

#print axioms Papers.GeneralFunctional.AteUpperSupportComponents.AteUpperBoundIndependentTraining
