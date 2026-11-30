module
public import Papers.GeneralFunctional.MainRateComponents
public import Papers.GeneralFunctional.AttApplicationComponents

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.AttRateTransportComponents

/-- Assume [measurability of `f`](hyp:hf), and [measurability of `g`](hyp:hg). Then [Pushing the experiment through a measurable map is exactly equivalent to composing each measurable estimator with that map at the error-quantile level](goal).

The conclusion in notation is `absoluteErrorQuantile (Measure.map f R) g θ ξ = absoluteErrorQuantile R (g ∘ f) θ ξ`. -/
lemma absolute_error_quantile_map {Ω Ψ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ]
    (R : Measure Ω) (f : Ω → Ψ) (hf : Measurable f) (g : Ψ → ℝ) (hg : Measurable g) (θ ξ : ℝ) :
    absoluteErrorQuantile (R.map f) g θ ξ=absoluteErrorQuantile R (g ∘ f) θ ξ := by
  unfold absoluteErrorQuantile
  congr 1
  funext t
  have hSet : MeasurableSet {y | |g y-θ| ≤ t} := measurableSet_le (hg.sub measurable_const).abs measurable_const
  change ((R.map f) {y | |g y-θ| ≤ t}).toReal=(R {x | |(g ∘ f) x-θ| ≤ t}).toReal
  rw [Measure.map_apply hf hSet]
  rfl

/-- [Reflecting an estimator and its target about the same fixed offset leaves the entire absolute-error quantile unchanged](goal). -/
lemma absolute_error_quantile_offset_reflection {Ω : Type*} [MeasurableSpace Ω]
    (R : Measure Ω) (g : Ω → ℝ) (θ a ξ : ℝ) :
    absoluteErrorQuantile R (fun x => a-g x) (a-θ) ξ=absoluteErrorQuantile R g θ ξ := by
  have hSet (t : ℝ) : {x | |a-g x-(a-θ)| ≤ t}={x | |g x-θ| ≤ t} := by
    ext x
    change |a-g x-(a-θ)| ≤ t ↔ |g x-θ| ≤ t
    rw [show a-g x-(a-θ)=-(g x-θ) by ring,abs_neg]
  unfold absoluteErrorQuantile
  simp_rw [hSet]

/-- Assume [positivity `0 < N`](hyp:hN), and [positivity `0 < ξ ∧ ξ < 1`](hyp:hξ). Then [The actual measurable-estimator minimax quantile risk is exactly invariant under a fixed offset and target negation,for every candidate class](goal).

The conclusion in notation is `Definitions.CsMinimaxRisk (fun P Q => a - χ P Q) N hN ξ hξ classOfLaws = Definitions.CsMinimaxRisk χ N hN ξ hξ classOfLaws`. -/
lemma cs_minimax_offset_reflection {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ) (a : ℝ)
    (N : ℕ) (hN : 0 < N) (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1)
    (classOfLaws : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z)) :
    Definitions.CsMinimaxRisk (fun P Q => a-χ P Q) N hN ξ hξ classOfLaws=
      Definitions.CsMinimaxRisk χ N hN ξ hξ classOfLaws := by
  unfold Definitions.CsMinimaxRisk Causalean.Stat.minimaxValueENNRealOfReal
    Causalean.Stat.minimaxValueENNReal Causalean.Stat.worstCaseRiskENNReal
  apply le_antisymm
  · refine le_iInf fun f => ?_
    refine iInf_le_of_le ⟨fun x => a-f.val x,measurable_const.sub f.property⟩ ?_
    refine iSup_le fun PQ => ?_
    apply le_iSup_of_le PQ
    dsimp only
    rw [absolute_error_quantile_offset_reflection]
  · refine le_iInf fun f => ?_
    refine iInf_le_of_le ⟨fun x => a-f.val x,measurable_const.sub f.property⟩ ?_
    refine iSup_le fun PQ => ?_
    apply le_iSup_of_le PQ
    dsimp only
    have h := absolute_error_quantile_offset_reflection (jointSampleLaw PQ.val.1 PQ.val.2 N) f.val
      (a-χ PQ.val.1 PQ.val.2) a ξ
    have hTarget : a-(a-χ PQ.val.1 PQ.val.2)=χ PQ.val.1 PQ.val.2 := by ring
    rw [hTarget] at h
    rw [h]

/-- Assume [`N` is positive](hyp:hN); [`ξ` is positive and `ξ` is strictly less than `1`](hyp:hξ); [for every `PQ ∈ classOfLaws`, `χ PQ.1 PQ.2` equals `ψ PQ.1 PQ.2`](hyp:hEq). Then [Agreement of target functionals on the actual candidate class preserves the full measurable-estimator minimax quantile risk](goal). -/
lemma cs_minimax_congr_on_class {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (χ ψ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (N : ℕ) (hN : 0 < N) (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1)
    (classOfLaws : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (hEq : ∀ PQ ∈ classOfLaws,χ PQ.1 PQ.2=ψ PQ.1 PQ.2) :
    Definitions.CsMinimaxRisk χ N hN ξ hξ classOfLaws=Definitions.CsMinimaxRisk ψ N hN ξ hξ classOfLaws := by
  unfold Definitions.CsMinimaxRisk Causalean.Stat.minimaxValueENNRealOfReal
    Causalean.Stat.minimaxValueENNReal Causalean.Stat.worstCaseRiskENNReal
  apply iInf_congr
  intro f
  apply iSup_congr
  intro PQ
  dsimp only
  rw [hEq PQ.val PQ.property]

/-- With [inclusion of `small` in `large`](hyp:hSub); [the nonnegative parameter `g, a`](hyp:g,a), [Inclusion of candidate models preserves the same fitted nuisance constraints at every pair of unsquared radii](goal). -/
lemma fitted_class_mono_model {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (small large : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z)) (hSub : small ⊆ large)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (γhat αhat : Z → ℝ) (g a : ℝ≥0) :
    fittedUncertaintyClass small γ α γhat αhat g a ⊆ fittedUncertaintyClass large γ α γhat αhat g a := by
  intro PQ hPQ
  exact ⟨hSub hPQ.1,hPQ.2⟩

universe v

/-- For [the function `f` with input and output type `Z × W → Z' × W'`](hyp:f); [the function `g` with input and output type `Z → Z'`](hyp:g); [the natural-number parameter `N`](hyp:N), [Applies separate observation and covariate maps to every coordinate of the two independent finite samples](goal). -/
def sampleMap {Z W Z' W' : Type*} (f : Z × W → Z' × W') (g : Z → Z') (N : ℕ) :
    JointSample Z W N → JointSample Z' W' N :=
  Prod.map (fun x i => f (x i)) (fun x i => g (x i))

/-- Assume [`f` is measurable](hyp:hf); [`g` is measurable](hyp:hg). Then [Coordinatewise maps of both finite samples are measurable on the entire data domain](goal). -/
lemma sample_map_measurable {Z W Z' W' : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace Z'] [MeasurableSpace W']
    (f : Z × W → Z' × W') (g : Z → Z') (hf : Measurable f) (hg : Measurable g) (N : ℕ) :
    Measurable (sampleMap f g N) := by
  exact (measurable_pi_lambda _ fun i => hf.comp (measurable_pi_apply i)).prodMap
    (measurable_pi_lambda _ fun i => hg.comp (measurable_pi_apply i))

/-- Assume [measurability (`Measurable f`)](hyp:hf); [measurability (`Measurable g`)](hyp:hg). Then [The entire independent two-sample law pushes forward exactly to the laws obtained by mapping each population,including at sample size zero](goal). -/
lemma joint_sample_law_map {Z W Z' W' : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace Z'] [MeasurableSpace W']
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (f : Z × W → Z' × W') (g : Z → Z') (hf : Measurable f) (hg : Measurable g) (N : ℕ) :
    (jointSampleLaw P Q N).map (sampleMap f g N)=
      jointSampleLaw (ProbabilityMeasure.map P hf.aemeasurable) (ProbabilityMeasure.map Q hg.aemeasurable) N := by
  unfold jointSampleLaw sampleMap
  have hfN : Measurable (fun x : Fin N → Z × W => fun i => f (x i)) :=
    measurable_pi_lambda _ fun i => hf.comp (measurable_pi_apply i)
  have hgN : Measurable (fun x : Fin N → Z => fun i => g (x i)) :=
    measurable_pi_lambda _ fun i => hg.comp (measurable_pi_apply i)
  rw [← Measure.map_prod_map (Measure.pi (fun _ : Fin N => (P : Measure (Z × W))))
    (Measure.pi (fun _ : Fin N => (Q : Measure Z))) hfN hgN]
  rw [Measure.pi_map_pi (fun _ => hf.aemeasurable),Measure.pi_map_pi (fun _ => hg.aemeasurable)]
  simp only [ProbabilityMeasure.toMeasure_map]

/-- [Dropping the singleton from both samples recovers exactly the original full independent experiment](goal). -/
lemma singleton_joint_sample_drop {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    (P : ProbabilityMeasure (X × W)) (Q : ProbabilityMeasure X) (N : ℕ) :
    (jointSampleLaw (liftAbsentLaw P : ProbabilityMeasure ((X × PUnit.{v+1}) × W))
      (liftAbsentTarget Q : ProbabilityMeasure (X × PUnit.{v+1})) N).map
        (sampleMap (fun o => (o.1.1,o.2)) Prod.fst N)=jointSampleLaw P Q N := by
  have hObs : Measurable (fun o : (X × PUnit.{v+1}) × W => (o.1.1,o.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hP : ProbabilityMeasure.map (liftAbsentLaw P : ProbabilityMeasure ((X × PUnit.{v+1}) × W)) hObs.aemeasurable=P :=
    AttLawComponents.drop_lift P
  have hQ : ProbabilityMeasure.map (liftAbsentTarget Q : ProbabilityMeasure (X × PUnit.{v+1})) measurable_fst.aemeasurable=Q :=
    AttLawComponents.target_marginal_roundtrip Q
  rw [joint_sample_law_map _ _ _ _ hObs measurable_fst N,hP,hQ]

/-- Assume [positivity of `N`](hyp:hN); [the numerical bounds `0 < ξ ∧ ξ < 1`](hyp:hξ); [measurability (`Measurable drop`)](hyp:hDrop); [the pointwise identities or nonvanishing requirements `∀ PQ ∈ lifted, ∃ RS ∈ original, Φ RS = PQ`](hyp:hCover); [the pointwise identities or nonvanishing requirements `∀ RS ∈ original, Measure.map drop (jointSampleLaw (Φ RS).1 (Φ RS).2 N) = jointSampleLaw RS.1 RS.2 N`](hyp:hExperiment); [the pointwise identities or nonvanishing requirements `∀ RS ∈ original, χ' (Φ RS).1 (Φ RS).2 = χ RS.1 RS.2`](hyp:hTarget). Then [An actual experiment map and candidate-class cover transfer the lifted minimax lower bound to the original experiment without restricting its measurable estimators](goal).

In notation: `Definitions.CsMinimaxRisk χ' N hN ξ hξ lifted ≤ Definitions.CsMinimaxRisk χ N hN ξ hξ original`. -/
lemma cs_minimax_le_of_experiment_map {Z W Z' W' : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace Z'] [MeasurableSpace W']
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (χ' : ProbabilityMeasure (Z' × W') → ProbabilityMeasure Z' → ℝ)
    (N : ℕ) (hN : 0 < N) (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1)
    (original : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (lifted : Set (ProbabilityMeasure (Z' × W') × ProbabilityMeasure Z'))
    (Φ : (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z) → (ProbabilityMeasure (Z' × W') × ProbabilityMeasure Z'))
    (drop : JointSample Z' W' N → JointSample Z W N) (hDrop : Measurable drop)
    (hCover : ∀ PQ ∈ lifted,∃ RS ∈ original,Φ RS=PQ)
    (hExperiment : ∀ RS ∈ original,(jointSampleLaw (Φ RS).1 (Φ RS).2 N).map drop=jointSampleLaw RS.1 RS.2 N)
    (hTarget : ∀ RS ∈ original,χ' (Φ RS).1 (Φ RS).2=χ RS.1 RS.2) :
    Definitions.CsMinimaxRisk χ' N hN ξ hξ lifted ≤ Definitions.CsMinimaxRisk χ N hN ξ hξ original := by
  unfold Definitions.CsMinimaxRisk Causalean.Stat.minimaxValueENNRealOfReal
    Causalean.Stat.minimaxValueENNReal Causalean.Stat.worstCaseRiskENNReal
  refine le_iInf fun f => ?_
  refine iInf_le_of_le ⟨f.val ∘ drop,f.property.comp hDrop⟩ ?_
  refine iSup_le fun PQ => ?_
  obtain ⟨RS,hRS,hEq⟩ := hCover PQ.val PQ.property
  apply le_iSup_of_le ⟨RS,hRS⟩
  dsimp only
  rw [← hEq,hTarget RS hRS]
  have h := absolute_error_quantile_map (jointSampleLaw (Φ RS).1 (Φ RS).2 N) drop hDrop f.val f.property (χ RS.1 RS.2) ξ
  rw [hExperiment RS hRS] at h
  rw [← h]

/-- Assume [measurability of `e`](hyp:he), and [measurability of `f`](hyp:hf), and [measurability of `g`](hyp:hg). Then [Measurable population maps preserve the exact extended unsquared L2 error,including infinite values](goal).

The conclusion in notation is `l2Error (Measure.map e μ) f g = l2Error μ (f ∘ e) (g ∘ e)`. -/
lemma l2_error_map {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) (e : E → F) (he : Measurable e) (f g : F → ℝ) (hf : Measurable f) (hg : Measurable g) :
    l2Error (μ.map e) f g=l2Error μ (f ∘ e) (g ∘ e) := by
  exact eLpNorm_map_measure (hf.sub hg).aestronglyMeasurable he.aemeasurable

/-- Assume [measurability of `f`](hyp:hf), and [measurability of `g`](hyp:hg). Then [Lifting a target probability by a singleton preserves the candidate-law unsquared L2 error of lifted functions exactly](goal).

The conclusion in notation is `(l2Error (↑(liftAbsentTarget Q)) (fun z => f z.1) fun z => g z.1) = l2Error (↑Q) f g`. -/
lemma singleton_l2_error {X : Type*} [MeasurableSpace X]
    (Q : ProbabilityMeasure X) (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g) :
    l2Error (liftAbsentTarget Q : Measure (X × PUnit.{v+1})) (fun z => f z.1) (fun z => g z.1)=l2Error (Q : Measure X) f g := by
  have hMap : (liftAbsentTarget Q : Measure (X × PUnit.{v+1})).map Prod.fst=(Q : Measure X) :=
    congrArg (fun R : ProbabilityMeasure X => (R : Measure X)) (AttLawComponents.target_marginal_roundtrip Q)
  have h := l2_error_map (liftAbsentTarget Q : Measure (X × PUnit.{v+1})) Prod.fst measurable_fst f g hf hg
  rw [hMap] at h
  exact h.symm

/-- Assume [`phat` is measurable](hyp:hp). Then [The original anchored density selector is measurable at every law when its literal anchor is measurable](goal). -/
lemma anchored_density_measurable {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (regular : (E → ℝ) → Prop) (P : ProbabilityMeasure E) (phat : E → ℝ)
    (hp : Measurable phat) (R : ProbabilityMeasure E) :
    Measurable (anchoredApplicationDensity μ regular P phat R) := by
  classical
  by_cases h : R=P
  · simpa [anchoredApplicationDensity,h] using hp
  · simpa [anchoredApplicationDensity,h] using ApplicationDensityComponents.application_density_measurable μ regular R

/-- Assume [`phat` is measurable](hyp:hp). Then [Both original flat ATT selected nuisance functions are measurable for every pair of laws](goal). -/
lemma flat_att_nuisances_measurable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : Measurable phat) (R : ProbabilityMeasure (X × (Bool × Bool))) (Q : ProbabilityMeasure X) :
    let p := anchoredApplicationDensity (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) P phat
    let q := applicationDensity μX (fun _ => True)
    Measurable (fun x => p R (x,(false,true))/(p R (x,(false,false))+p R (x,(false,true)))) ∧
      Measurable (fun x => q Q x/(p R (x,(false,false))+p R (x,(false,true)))) := by
  dsimp only
  have hm := anchored_density_measurable (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) P phat hp R
  have h0 := hm.comp (measurable_id.prodMk (measurable_const (a := (false,false))))
  have h1 := hm.comp (measurable_id.prodMk (measurable_const (a := (false,true))))
  exact ⟨h1.div (h0.add h1),(ApplicationDensityComponents.application_density_measurable μX (fun _ => True) Q).div (h0.add h1)⟩

/-- [The actual lifted selected regression is the exact pointwise lift of the original flat selected control regression](goal). -/
lemma selected_gamma_lift {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (R : ProbabilityMeasure (X × (Bool × Bool))) :
    let p := anchoredApplicationDensity (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) P phat
    Definitions.selectedGamma attGammaSlice
      (absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
        (liftAbsentLaw R : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)))) =
      (fun z => p R (z.1,(false,true))/(p R (z.1,(false,false))+p R (z.1,(false,true)))) := by
  dsimp only
  funext z
  rw [AttScoreComponents.selected_gamma_formula]
  simp only [absentPresentation,AttLawComponents.drop_lift]

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity μX Q qRaw`)](hyp:hqRaw). Then [The actual lifted selected auxiliary agrees reference almost everywhere with the original flat selected auxiliary,without imposing pointwise equality on target density versions](goal).

In notation: `have p := anchoredApplicationDensity (μX.prod Measure.count) (fun x => True) P phat; have q := applicationDensity μX fun x => True; Definitions.selectedAlpha attAlphaSlice (absentPresentation μX Measure.count (fun x => True) P phat (liftAbsentLaw R)) (applicationDensity (μX.prod Measure.count) (fun x => True) (liftAbsentTarget Q)) =ᵐ[μX.prod Measure.count] fun z => q Q z.1 / (p R (z.1, false, false) + p R (z.1, false, true))`. -/
lemma selected_alpha_lift_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [SigmaFinite μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (R : ProbabilityMeasure (X × (Bool × Bool))) (Q : ProbabilityMeasure X)
    (qRaw : X → ℝ) (hqRaw : RepresentsDensity μX Q qRaw) :
    let p := anchoredApplicationDensity (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) P phat
    let q := applicationDensity μX (fun _ => True)
    Definitions.selectedAlpha attAlphaSlice
      (absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
        (liftAbsentLaw R : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool))))
      (applicationDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) (fun _ => True) (liftAbsentTarget Q))
        =ᵐ[μX.prod (Measure.count : Measure PUnit.{v+1})]
      (fun z => q Q z.1/(p R (z.1,(false,false))+p R (z.1,(false,true)))) := by
  dsimp only
  have hq := ApplicationDensityComponents.application_density_represents μX (fun _ => True) Q qRaw hqRaw
  have hLift : applicationDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) (fun _ => True)
      (liftAbsentTarget Q) =ᵐ[μX.prod (Measure.count : Measure PUnit.{v+1})]
      (fun z => applicationDensity μX (fun _ => True) Q z.1) :=
    AttPresentationComponents.selected_target_lift_ae μX Q _ hq
  filter_upwards [hLift] with z hz
  rw [AttScoreComponents.selected_alpha_formula,hz]
  simp only [absentPresentation,AttLawComponents.drop_lift]

/-- With [measurability of `phat`](hyp:hp), [The actual lifted control-mean target equals the original flat integral at every pair of laws,including nonintegrable versions under the standard Bochner convention](goal). -/
lemma control_target_lift {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : Measurable phat) (R : ProbabilityMeasure (X × (Bool × Bool))) (Q : ProbabilityMeasure X) :
    let p := anchoredApplicationDensity (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) P phat
    Definitions.CsTargetFunctional (fun z h => h z)
      (fun S => Definitions.selectedGamma attGammaSlice
        (absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat S))
      (liftAbsentLaw R : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool))) (liftAbsentTarget Q) =
      ∫ x,p R (x,(false,true))/(p R (x,(false,false))+p R (x,(false,true))) ∂(Q : Measure X) := by
  dsimp only
  change (∫ z,Definitions.selectedGamma attGammaSlice
      (absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat (liftAbsentLaw R)) z
      ∂(liftAbsentTarget Q : Measure (X × PUnit.{v+1}))) = _
  rw [selected_gamma_lift]
  have hm := (flat_att_nuisances_measurable μX P phat hp R Q).1
  change (∫ z, _ ∂(Q : Measure X).map (fun x => (x,PUnit.unit))) = _
  exact integral_map (μ := (Q : Measure X)) (φ := fun x : X => (x,(PUnit.unit : PUnit.{v+1})))
    (measurable_id.prodMk measurable_const).aemeasurable (hm.comp measurable_fst).aestronglyMeasurable

/-- With [`ρ` representing the density of `R` relative to `(μX.prod Measure.count)`](hyp:hR); [almost-everywhere equality of `f` and `g` under `μX.prod Measure.count`](hyp:hEq), [Reference almost-everywhere equality transfers to the actual candidate training marginal after the exact observation lift,using only forward absolute continuity](goal). -/
lemma ae_under_lifted_training_marginal {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [SigmaFinite μX] (R : ProbabilityMeasure (X × (Bool × Bool)))
    (ρ : X × (Bool × Bool) → ℝ) (hR : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) R ρ)
    (f g : X × PUnit.{v+1} → ℝ) (hEq : f =ᵐ[μX.prod (Measure.count : Measure PUnit.{v+1})] g) :
    f =ᵐ[(trainingMarginal (liftAbsentLaw R : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool))) : Measure (X × PUnit.{v+1}))] g := by
  have hLift := AttPresentationComponents.joint_density_lift μX (Measure.count : Measure (Bool × Bool)) R ρ hR
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod (Measure.count : Measure PUnit.{v+1}))
    (Measure.count : Measure (Bool × Bool)) (liftAbsentLaw R) _ hLift
  have hAC : (trainingMarginal (liftAbsentLaw R : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool))) : Measure (X × PUnit.{v+1})) ≪
      μX.prod (Measure.count : Measure PUnit.{v+1}) := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  exact hEq.filter_mono hAC.ae_le

/-- With [measurability of `f`](hyp:hf); [measurability of `g`](hyp:hg); [almost-everywhere equality of `fL` and `fun z => f z.1` under `↑(liftAbsentTarget Q)`](hyp:hF); [almost-everywhere equality of `gL` and `fun z => g z.1` under `↑(liftAbsentTarget Q)`](hyp:hG), [Almost-everywhere lifted versions preserve the exact candidate-law L2 error without assuming pointwise equality of selected densities](goal). -/
lemma singleton_l2_error_of_ae {X : Type*} [MeasurableSpace X]
    (Q : ProbabilityMeasure X) (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g)
    (fL gL : X × PUnit.{v+1} → ℝ)
    (hF : fL =ᵐ[(liftAbsentTarget Q : Measure (X × PUnit.{v+1}))] (fun z => f z.1))
    (hG : gL =ᵐ[(liftAbsentTarget Q : Measure (X × PUnit.{v+1}))] (fun z => g z.1)) :
    l2Error (liftAbsentTarget Q : Measure (X × PUnit.{v+1})) fL gL=l2Error (Q : Measure X) f g := by
  exact (eLpNorm_congr_ae (hF.sub hG)).trans (singleton_l2_error Q f g hf hg)

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod Measure.count) P phat`)](hyp:hp); [positivity of `l`](hyp:hl); [membership `P ∈ applicationLawClass (μX.prod Measure.count) (fun x => True) phat r l u`](hyp:hP). Then [Every lifted fitted candidate drops to an original full-model fitted candidate at the same two unsquared radii,with the actual candidate marginal and original fits retained](goal). -/
lemma att_fitted_class_lift_cover {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat)
    (r l u : ℝ) (hl : 0 < l)
    (hP : P ∈ applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) phat r l u) :
    let laws := applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) phat r l u
    let pF := anchoredApplicationDensity (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) P phat
    let qF := applicationDensity μX (fun _ => True)
    let pL : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → (X × PUnit.{v+1}) × (Bool × Bool) → ℝ :=
      absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
    let qL := applicationDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) (fun _ => True)
    let gF := fun R x => pF R (x,(false,true))/(pF R (x,(false,false))+pF R (x,(false,true)))
    let aF := fun R Q x => qF Q x/(pF R (x,(false,false))+pF R (x,(false,true)))
    let gL := fun R => Definitions.selectedGamma attGammaSlice (pL R)
    let aL := fun R Q => Definitions.selectedAlpha attAlphaSlice (pL R) (qL Q)
    ∀ g a : ℝ≥0,∀ PQ ∈ fittedUncertaintyClass (absentModel laws attTargetLaw) gL aL
      (gL (liftAbsentLaw P)) (aL (liftAbsentLaw P) (liftAbsentTarget (attTargetLaw P))) g a,
      ∃ RS ∈ fittedUncertaintyClass (coupledApplicationClass laws attTargetLaw) gF aF
        (gF P) (aF P (attTargetLaw P)) g a,
        ((liftAbsentLaw RS.1 : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool))),
          (liftAbsentTarget RS.2 : ProbabilityMeasure (X × PUnit.{v+1})))=PQ := by
  dsimp only
  let laws := applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) phat r l u
  let pF := anchoredApplicationDensity (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) P phat
  let qF := applicationDensity μX (fun _ => True)
  let pL : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → (X × PUnit.{v+1}) × (Bool × Bool) → ℝ :=
    absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
  let qL := applicationDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) (fun _ => True)
  let gF := fun R x => pF R (x,(false,true))/(pF R (x,(false,false))+pF R (x,(false,true)))
  let aF := fun R Q x => qF Q x/(pF R (x,(false,false))+pF R (x,(false,true)))
  let gL := fun R => Definitions.selectedGamma attGammaSlice (pL R)
  let aL := fun R Q => Definitions.selectedAlpha attAlphaSlice (pL R) (qL Q)
  change ∀ g a : ℝ≥0,∀ PQ ∈ fittedUncertaintyClass (absentModel laws attTargetLaw) gL aL
      (gL (liftAbsentLaw P)) (aL (liftAbsentLaw P) (liftAbsentTarget (attTargetLaw P))) g a,
      ∃ RS ∈ fittedUncertaintyClass (coupledApplicationClass laws attTargetLaw) gF aF (gF P) (aF P (attTargetLaw P)) g a,
        (liftAbsentLaw RS.1,liftAbsentTarget RS.2)=PQ
  intro g a PQ hPQ
  rcases PQ with ⟨RL,QL⟩
  obtain ⟨hModel,_hFitG,_hFitA,_hCandG,_hCandA,hGerr,hAerr⟩ := hPQ
  obtain ⟨R,hR,hRL,hQL⟩ := hModel
  change RL=liftAbsentLaw R at hRL
  change QL=liftAbsentTarget (attTargetLaw R) at hQL
  subst RL
  subst QL
  have hRmem := hR
  obtain ⟨ρ,hρ,_hRegular,_hDistance,_hBox⟩ := hR
  have hQP := AttTargetDensityComponents.selected_target_represents μX P phat hp
    (AttLawComponents.candidate_treated_positive μX phat r l u hl P hP)
  have hQR := AttTargetDensityComponents.selected_target_represents μX R ρ hρ
    (AttLawComponents.candidate_treated_positive μX phat r l u hl R hRmem)
  have hMeasP := flat_att_nuisances_measurable μX P phat hp.1 P (attTargetLaw P)
  have hMeasR := flat_att_nuisances_measurable μX P phat hp.1 R (attTargetLaw R)
  have hGammaP : gL (liftAbsentLaw P)=(fun z => gF P z.1) := selected_gamma_lift μX P phat P
  have hGammaR : gL (liftAbsentLaw R)=(fun z => gF R z.1) := selected_gamma_lift μX P phat R
  have hGEq : l2Error (trainingMarginal (liftAbsentLaw R) : Measure (X × PUnit.{v+1})) (gL (liftAbsentLaw P)) (gL (liftAbsentLaw R))=
      l2Error (trainingMarginal R : Measure X) (gF P) (gF R) := by
    rw [hGammaP,hGammaR,AttLawComponents.marginal_lift]
    exact singleton_l2_error (trainingMarginal R) (gF P) (gF R) hMeasP.1 hMeasR.1
  have hAlphaP : aL (liftAbsentLaw P) (liftAbsentTarget (attTargetLaw P))
      =ᵐ[(trainingMarginal (liftAbsentLaw R) : Measure (X × PUnit.{v+1}))] (fun z => aF P (attTargetLaw P) z.1) :=
    ae_under_lifted_training_marginal μX R ρ hρ _ _ (selected_alpha_lift_ae μX P phat P (attTargetLaw P) _ hQP)
  have hAlphaR : aL (liftAbsentLaw R) (liftAbsentTarget (attTargetLaw R))
      =ᵐ[(trainingMarginal (liftAbsentLaw R) : Measure (X × PUnit.{v+1}))] (fun z => aF R (attTargetLaw R) z.1) :=
    ae_under_lifted_training_marginal μX R ρ hρ _ _ (selected_alpha_lift_ae μX P phat R (attTargetLaw R) _ hQR)
  have hAEq : l2Error (trainingMarginal (liftAbsentLaw R) : Measure (X × PUnit.{v+1}))
      (aL (liftAbsentLaw P) (liftAbsentTarget (attTargetLaw P))) (aL (liftAbsentLaw R) (liftAbsentTarget (attTargetLaw R)))=
      l2Error (trainingMarginal R : Measure X) (aF P (attTargetLaw P)) (aF R (attTargetLaw R)) := by
    rw [AttLawComponents.marginal_lift] at hAlphaP hAlphaR ⊢
    exact singleton_l2_error_of_ae (trainingMarginal R) _ _ hMeasP.2 hMeasR.2 _ _ hAlphaP hAlphaR
  rw [hGEq] at hGerr
  rw [hAEq] at hAerr
  exact ⟨(R,attTargetLaw R),⟨⟨hRmem,rfl⟩,hMeasP.1,hMeasP.2,hMeasR.1,hMeasR.2,hGerr,hAerr⟩,rfl⟩

/-- Assume [the density representation `RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat`](hyp:hp), and [the overlap constant strictly between zero and one half (`Assumptions.AttConstant c`)](hyp:hc), and [the raw anchor propensity and both arm means lying pointwise between c and1−c](hyp:hOverlap), and [strictly positive lower and upper constants bounding both the raw anchor covariate mass and the raw target density at every covariate](hyp:hBounds), and [a probability covariate reference admitting the specified nondegeneracy structure with parameter ten (`Assumptions.AttSlicingNondegeneracy μX`)](hyp:hNondeg), and [positivity `0 < r`](hyp:hr), and [the confidence level strictly between one half and one (`Assumptions.ExamplesQuantileLevel ξ`)](hyp:hξ), and [positivity `0 < cmin`](hyp:hFloor). Then [Original ATT assumptions imply the exact requested control-mean lower rate on the original flat full model and its original independent experiment](goal).

The conclusion in notation is `have p := anchoredApplicationDensity (μX.prod Measure.count) (fun x => True) P phat; have q := applicationDensity μX fun x => True; have laws := applicationLawClass (μX.prod Measure.count) (fun x => True) phat r (l * c ^ 2 / 2) (2 * u); have model := coupledApplicationClass laws attTargetLaw; have γ := fun R x => p R (x, false, true) / (p R (x, false, false) + p R (x, false, true)); have α := fun R Q x => q Q x / (p R (x, false, false) + p R (x, false, true)); have χ := fun R Q => ∫ (x : X), γ R x ∂↑Q; ConcreteLowerRate χ γ α model P (attTargetLaw P) ξ cmin ⋯ false`. -/
lemma concrete_att_flat_control_lower_rate {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat)
    (c l u r : ℝ) (hc : Assumptions.AttConstant c)
    (hOverlap : Assumptions.AttAnchorOverlap (fun o => phat (o.1.1,(o.1.2,o.2))) c)
    (hBounds : Assumptions.AttAnchorMarginalBounds (fun o => phat (o.1.1,(o.1.2,o.2)))
      (applicationDensity μX (fun _ => True) (attTargetLaw P)) l u)
    (hNondeg : Assumptions.AttSlicingNondegeneracy μX) (hr : 0 < r)
    (ξ cmin : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ) (hFloor : 0 < cmin) :
    let p := anchoredApplicationDensity (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) P phat
    let q := applicationDensity μX (fun _ => True)
    let laws := applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) phat r (l*c^2/2) (2*u)
    let model := coupledApplicationClass laws attTargetLaw
    let γ := fun R x => p R (x,(false,true))/(p R (x,(false,false))+p R (x,(false,true)))
    let α := fun R Q x => q Q x/(p R (x,(false,false))+p R (x,(false,true)))
    let χ := fun R (Q : ProbabilityMeasure X) => ∫ x,γ R x ∂(Q : Measure X)
    ConcreteLowerRate χ γ α model P (attTargetLaw P) ξ cmin ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false := by
  classical
  dsimp only
  let ell := l*c^2
  let laws := applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) phat r (ell/2) (2*u)
  let pF := anchoredApplicationDensity (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) P phat
  let qF := applicationDensity μX (fun _ => True)
  let pL : ProbabilityMeasure ((X × PUnit.{1}) × (Bool × Bool)) → (X × PUnit.{1}) × (Bool × Bool) → ℝ :=
    absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
  let qL := applicationDensity (μX.prod (Measure.count : Measure PUnit.{1})) (fun _ => True)
  let gF := fun R x => pF R (x,(false,true))/(pF R (x,(false,false))+pF R (x,(false,true)))
  let aF := fun R Q x => qF Q x/(pF R (x,(false,false))+pF R (x,(false,true)))
  let gL := fun R => Definitions.selectedGamma attGammaSlice (pL R)
  let aL := fun R Q => Definitions.selectedAlpha attAlphaSlice (pL R) (qL Q)
  let χF := fun R (Q : ProbabilityMeasure X) => ∫ x,gF R x ∂(Q : Measure X)
  let χL := Definitions.CsTargetFunctional (fun z h => h z) gL
  let mF := coupledApplicationClass laws attTargetLaw
  let mL : Set (ProbabilityMeasure ((X × PUnit.{1}) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit.{1})) :=
    absentModel laws attTargetLaw
  let hξPos : 0 < ξ ∧ ξ < 1 := ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩
  have hell : 0 < ell := mul_pos hBounds.1 (sq_pos_of_pos hc.1)
  have hFrame : ApplicationFramework μX (Measure.count : Measure PUnit.{1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o,ell/2 ≤ h o ∧ h o ≤ 2*u} mL (liftAbsentLaw P) (liftAbsentTarget (attTargetLaw P)) pL qL
      attGammaSlice attAlphaSlice (fun z h => h z)
      (fun o a => (if o.2.1 then 0 else 1)*((if o.2.2 then 1 else 0)-a)) χL false :=
    AttApplicationComponents.concrete_att_application_framework μX P phat hp c l u r hc hOverlap hBounds hNondeg hr 0
  obtain ⟨_nG,_nK,_domain,_Φ,_rReg,_ct,_L₁,_L₂,_Lχ₂,_Lχ₃,_d₀,_d₁,_e₀,_e₁,_dc,
    _hG,_hK,_hModG,_hModK,hAnchor,_hRest⟩ := hFrame
  have hPmem : P ∈ laws := by
    obtain ⟨R,hR,hPR,_hQR⟩ := hAnchor.1
    have hEq : P=R := AttLawComponents.lifted_law_injective hPR
    rwa [← hEq] at hR
  have hLiftRate : ConcreteLowerRate χL gL aL mL (liftAbsentLaw P) (liftAbsentTarget (attTargetLaw P)) ξ cmin hξPos false :=
    AttApplicationComponents.concrete_att_lifted_lower_rate μX P phat hp c l u r hc hOverlap hBounds hNondeg hr ξ cmin hξ hFloor
  obtain ⟨C,hC,hRate⟩ := hLiftRate
  refine ⟨C,hC,?_⟩
  intro εγ εα hRegime
  obtain ⟨N,hLarge⟩ := hRate εγ εα hRegime
  refine ⟨N,?_⟩
  intro n hn hN
  let fClass := fittedUncertaintyClass mF gF aF (gF P) (aF P (attTargetLaw P)) (εγ n) (εα n)
  let lClass := fittedUncertaintyClass mL gL aL (gL (liftAbsentLaw P))
    (aL (liftAbsentLaw P) (liftAbsentTarget (attTargetLaw P))) (εγ n) (εα n)
  let Φ : (ProbabilityMeasure (X × (Bool × Bool)) × ProbabilityMeasure X) →
      (ProbabilityMeasure ((X × PUnit.{1}) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit.{1})) :=
    fun RS => (liftAbsentLaw RS.1,liftAbsentTarget RS.2)
  let drop := sampleMap (fun o : (X × PUnit.{1}) × (Bool × Bool) => (o.1.1,o.2)) Prod.fst n
  have hDrop : Measurable drop := sample_map_measurable _ _
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd) measurable_fst n
  have hCover : ∀ PQ ∈ lClass,∃ RS ∈ fClass,Φ RS=PQ :=
    att_fitted_class_lift_cover μX P phat hp r (ell/2) (2*u) (half_pos hell) hPmem (εγ n) (εα n)
  have hExperiment : ∀ RS ∈ fClass,(jointSampleLaw (Φ RS).1 (Φ RS).2 n).map drop=jointSampleLaw RS.1 RS.2 n := by
    intro RS _hRS
    exact singleton_joint_sample_drop RS.1 RS.2 n
  have hTarget : ∀ RS ∈ fClass,χL (Φ RS).1 (Φ RS).2=χF RS.1 RS.2 := by
    intro RS _hRS
    exact control_target_lift μX P phat hp.1 RS.1 RS.2
  have hRisk : Definitions.CsMinimaxRisk χL n hN ξ hξPos lClass ≤ Definitions.CsMinimaxRisk χF n hN ξ hξPos fClass :=
    cs_minimax_le_of_experiment_map χF χL n hN ξ hξPos fClass lClass Φ drop hDrop hCover hExperiment hTarget
  have hB := hLarge n hn hN
  simp only [csRiskAt,dif_pos hN] at hB ⊢
  exact hB.trans hRisk

end Papers.GeneralFunctional.AttRateTransportComponents
