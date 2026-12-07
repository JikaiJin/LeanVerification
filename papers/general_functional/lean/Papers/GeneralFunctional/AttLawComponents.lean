module

public import Papers.GeneralFunctional.Helpers.ConcreteModels

public section
open MeasureTheory
namespace Papers.GeneralFunctional.AttLawComponents

/-- [Dropping the singleton coordinate after lifting returns the exact original probability law](goal). -/
lemma drop_lift {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    (P : ProbabilityMeasure (X × W)) : dropAbsentLaw (liftAbsentLaw P) = P := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [dropAbsentLaw,liftAbsentLaw,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)]
  simpa only [Function.comp_def,Prod.eta,Function.id_def] using
    (Measure.map_id (μ := (P : Measure (X × W))))

/-- [Lifting after dropping the singleton coordinate returns every original lifted-space probability law](goal). -/
lemma lift_drop {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    (P : ProbabilityMeasure ((X × PUnit) × W)) : liftAbsentLaw (dropAbsentLaw P) = P := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [dropAbsentLaw,liftAbsentLaw,ProbabilityMeasure.toMeasure_map,
    Measure.map_map ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)]
  have hf : (fun o : (X × PUnit) × W => ((o.1.1,PUnit.unit),o.2)) = id := by
    funext o
    have h : PUnit.unit = o.1.2 := Subsingleton.elim _ _
    simp only [h,Prod.eta,id_eq]
  change (P : Measure ((X × PUnit) × W)).map (fun o => ((o.1.1,PUnit.unit),o.2)) = _
  rw [hf]
  exact Measure.map_id

/-- [The actual covariate marginal commutes with adding the unused singleton coordinate](goal). -/
lemma marginal_lift {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    (P : ProbabilityMeasure (X × W)) :
    trainingMarginal (liftAbsentLaw P) = liftAbsentTarget (trainingMarginal P) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [trainingMarginal,liftAbsentLaw,liftAbsentTarget,ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_fst ((measurable_fst.prodMk measurable_const).prodMk measurable_snd),
    Measure.map_map (measurable_id.prodMk measurable_const) measurable_fst]
  rfl

-- keep: Currently unused saved-checkpoint/API compatibility endpoint lifted_target_injective in AttLawComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [The singleton target lift preserves distinctions between actual target probability laws](goal). -/
lemma lifted_target_injective {X : Type*} [MeasurableSpace X] :
    Function.Injective (liftAbsentTarget (X := X)) := by
  intro P Q h
  have hh := congrArg (fun R : ProbabilityMeasure (X × PUnit) => trainingMarginal R) h
  have he (R : ProbabilityMeasure X) : trainingMarginal (liftAbsentTarget R) = R := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [trainingMarginal,liftAbsentTarget,ProbabilityMeasure.toMeasure_map,
      Measure.map_map measurable_fst (measurable_id.prodMk measurable_const)]
    change (R : Measure X).map id = _
    exact Measure.map_id
  rw [he P,he Q] at hh
  exact hh

/-- [The singleton observation lift preserves distinctions between actual training probability laws](goal). -/
lemma lifted_law_injective {X W : Type*} [MeasurableSpace X] [MeasurableSpace W] :
    Function.Injective (liftAbsentLaw (X := X) (W := W)) := by
  intro P Q h
  have hh := congrArg (fun R : ProbabilityMeasure ((X × PUnit) × W) => dropAbsentLaw R) h
  rw [drop_lift P,drop_lift Q] at hh
  exact hh

/-- [The actual first marginal recovers the target law from its singleton lift](goal). -/
lemma target_marginal_roundtrip {X : Type*} [MeasurableSpace X]
    (Q : ProbabilityMeasure X) : trainingMarginal (liftAbsentTarget Q) = Q := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [trainingMarginal,liftAbsentTarget,ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_fst (measurable_id.prodMk measurable_const)]
  change (Q : Measure X).map id = _
  exact Measure.map_id

-- keep: Currently unused saved-checkpoint/API compatibility endpoint absent_membership_iff in AttLawComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [Characterizes the original full lifted model by its exact dropped observation law and prescribed lifted target](goal). -/
lemma absent_membership_iff {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    (laws : Set (ProbabilityMeasure (X × W)))
    (target : ProbabilityMeasure (X × W) → ProbabilityMeasure X)
    (P : ProbabilityMeasure ((X × PUnit) × W)) (Q : ProbabilityMeasure (X × PUnit)) :
    (P,Q) ∈ absentModel laws target ↔
      dropAbsentLaw P ∈ laws ∧ Q = liftAbsentTarget (target (dropAbsentLaw P)) := by
  constructor
  · rintro ⟨R,hR,hP,hQ⟩
    change P = liftAbsentLaw R at hP
    change Q = liftAbsentTarget (target R) at hQ
    rw [hP,drop_lift]
    exact ⟨hR,hQ⟩
  · rintro ⟨hP,hQ⟩
    exact ⟨dropAbsentLaw P,hP,(lift_drop P).symm,hQ⟩

/-- Assume [`(P : Measure ((X × Bool) × Bool)) {o | o.1.2 = true}` is positive](hyp:h); [`s` is measurable](hyp:hs). Then [Computes the original event-conditioned nested binary covariate law on each measurable set at positive treated mass](goal). -/
lemma coupled_apply {X : Type*} [MeasurableSpace X]
    (P : ProbabilityMeasure ((X × Bool) × Bool))
    (h : 0 < (P : Measure ((X × Bool) × Bool)) {o | o.1.2 = true})
    (s : Set X) (hs : MeasurableSet s) :
    (Definitions.AttCoupledModel P h : Measure X) s =
      ((P : Measure ((X × Bool) × Bool)) {o | o.1.2 = true})⁻¹ *
      (P : Measure ((X × Bool) × Bool)) ((fun o => o.1.1) ⁻¹' s ∩ {o | o.1.2 = true}) := by
  change (treatedMeasure P).map (fun o => o.1.1) s = _
  have hm : Measurable (fun o : (X × Bool) × Bool => o.1.1) := measurable_fst.comp measurable_fst
  rw [Measure.map_apply hm hs]
  rw [treatedMeasure,Measure.smul_apply,Measure.restrict_apply (hm hs)]
  rfl

/-- Assume [`(P : Measure (X × (Bool × Bool))) {o | o.2.1 = true}` is positive](hyp:h); [`s` is measurable](hyp:hs). Then [Computes the actual flat-observation ATT target law by the original treated restriction and normalization](goal). -/
lemma target_apply {X : Type*} [MeasurableSpace X]
    (P : ProbabilityMeasure (X × (Bool × Bool)))
    (h : 0 < (P : Measure (X × (Bool × Bool))) {o | o.2.1 = true})
    (s : Set X) (hs : MeasurableSet s) :
    (attTargetLaw P : Measure X) s =
      ((P : Measure (X × (Bool × Bool))) {o | o.2.1 = true})⁻¹ *
      (P : Measure (X × (Bool × Bool))) (Prod.fst ⁻¹' s ∩ {o | o.2.1 = true}) := by
  let f : X × (Bool × Bool) → (X × Bool) × Bool := fun o => ((o.1,o.2.1),o.2.2)
  have hf : Measurable f := (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd)
  let R := P.map hf.aemeasurable
  have he : MeasurableSet {o : (X × Bool) × Bool | o.1.2 = true} :=
    (measurable_snd.comp measurable_fst) (measurableSet_singleton true)
  have hmass : (R : Measure ((X × Bool) × Bool)) {o | o.1.2 = true} =
      (P : Measure (X × (Bool × Bool))) {o | o.2.1 = true} := by
    change (P : Measure (X × (Bool × Bool))).map f {o | o.1.2 = true} = _
    rw [Measure.map_apply hf he]
    rfl
  have hR : 0 < (R : Measure ((X × Bool) × Bool)) {o | o.1.2 = true} := by rw [hmass];exact h
  have ht : attTargetLaw P = Definitions.AttCoupledModel R hR := by
    unfold attTargetLaw
    exact dif_pos hR
  rw [ht,coupled_apply R hR s hs,hmass]
  change _ * (P : Measure (X × (Bool × Bool))).map f
    ((fun o => o.1.1) ⁻¹' s ∩ {o | o.1.2 = true}) = _
  have hset : MeasurableSet ((fun o : (X × Bool) × Bool => o.1.1) ⁻¹' s ∩ {o | o.1.2 = true}) :=
    ((measurable_fst.comp measurable_fst) hs).inter he
  rw [Measure.map_apply hf hset]
  rfl

/-- With [the equality `(↑P).restrict event = (↑Q).restrict event`](hyp:h), [Equal event restrictions give equal normalized conditional measures including the zero event-mass case](goal). -/
lemma conditioned_measure_eq_of_restrict_eq {Ω : Type*} [MeasurableSpace Ω]
    (P Q : ProbabilityMeasure Ω) (event : Set Ω)
    (h : (P : Measure Ω).restrict event = (Q : Measure Ω).restrict event) :
    ((P : Measure Ω) event)⁻¹ • (P : Measure Ω).restrict event =
      ((Q : Measure Ω) event)⁻¹ • (Q : Measure Ω).restrict event := by
  have hm := congrArg (fun μ : Measure Ω => μ Set.univ) h
  simp only [Measure.restrict_apply_univ] at hm
  rw [hm,h]

/-- Assume [positivity of `↑P {o | o.2.1 = true}`](hyp:hP); [the equality `(↑P).restrict {o | o.2.1 = true} = (↑Q).restrict {o | o.2.1 = true}`](hyp:h). Then [Preserving the actual treated observation restriction preserves the original ATT target law at positive treated mass](goal).

In notation: `attTargetLaw P = attTargetLaw Q`. -/
lemma target_eq_of_treated_restrict_eq {X : Type*} [MeasurableSpace X]
    (P Q : ProbabilityMeasure (X × (Bool × Bool)))
    (hP : 0 < (P : Measure (X × (Bool × Bool))) {o | o.2.1 = true})
    (h : (P : Measure (X × (Bool × Bool))).restrict {o | o.2.1 = true} =
      (Q : Measure (X × (Bool × Bool))).restrict {o | o.2.1 = true}) :
    attTargetLaw P = attTargetLaw Q := by
  have hm := congrArg (fun μ : Measure (X × (Bool × Bool)) => μ Set.univ) h
  simp only [Measure.restrict_apply_univ] at hm
  have hQ : 0 < (Q : Measure (X × (Bool × Bool))) {o | o.2.1 = true} := by
    rw [← hm]
    exact hP
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  rw [target_apply P hP s hs,target_apply Q hQ s hs,hm]
  have hsets := congrArg (fun μ : Measure (X × (Bool × Bool)) => μ (Prod.fst ⁻¹' s)) h
  rw [Measure.restrict_apply (measurable_fst hs),Measure.restrict_apply (measurable_fst hs)] at hsets
  rw [hsets]

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity μ P p`)](hyp:hp); [the almost-everywhere bounds `∀ᵐ (o : Ω) ∂μ, 0 < p o`](hyp:hpos); [positivity of `μ s`](hyp:hs). Then [An almost everywhere positive represented density preserves positive reference mass of every event](goal).

In notation: `0 < ↑P s`. -/
lemma represented_event_positive {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : ProbabilityMeasure Ω) (p : Ω → ℝ)
    (hp : RepresentsDensity μ P p) (hpos : ∀ᵐ o ∂μ, 0 < p o)
    (s : Set Ω) (hs : 0 < μ s) : 0 < (P : Measure Ω) s := by
  have hAC : μ ≪ (P : Measure Ω) := by
    rw [← hp.2.2]
    apply withDensity_absolutelyContinuous' hp.1.ennreal_ofReal.aemeasurable
    filter_upwards [hpos] with o ho
    exact ne_of_gt (ENNReal.ofReal_pos.mpr ho)
  apply pos_iff_ne_zero.mpr
  intro hz
  exact hs.ne' (hAC hz)

/-- [The treated event has positive mass under the original probability covariate and binary counting reference](goal). -/
lemma reference_treated_positive {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] :
    0 < (μX.prod (Measure.count : Measure (Bool × Bool))) {o | o.2.1 = true} := by
  have hSub : Set.univ ×ˢ ({(true,true)} : Set (Bool × Bool)) ⊆
      {o : X × (Bool × Bool) | o.2.1 = true} := by
    rintro o ⟨_,ho⟩
    rw [Set.mem_singleton_iff] at ho
    simp only [Set.mem_ofPred_eq,ho]
  have hRect : 0 < (μX.prod (Measure.count : Measure (Bool × Bool)))
      (Set.univ ×ˢ ({(true,true)} : Set (Bool × Bool))) := by
    rw [Measure.prod_prod]
    simp
  exact lt_of_lt_of_le hRect (measure_mono hSub)

/-- With [`p` representing the density of `P` relative to `(μX.prod Measure.count)`](hyp:hp); [for almost every `o` under `μX.prod Measure.count`, strict positivity of `p o`](hyp:hpos), [Strictly positive original joint density gives positive actual treated probability](goal). -/
lemma represented_treated_positive {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (p : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P p)
    (hpos : ∀ᵐ o ∂μX.prod (Measure.count : Measure (Bool × Bool)), 0 < p o) :
    0 < (P : Measure (X × (Bool × Bool))) {o | o.2.1 = true} :=
  represented_event_positive _ P p hp hpos _ (reference_treated_positive μX)

/-- Assume [the density representation `RepresentsDensity μ P p`](hyp:hp), and [the density representation `RepresentsDensity μ Q q`](hyp:hq), and [measurability of the set `event`](hyp:hevent), and [almost-everywhere equality `p =ᵐ[μ.restrict event] q`](hyp:heq). Then [Reference almost everywhere density agreement on an event identifies the actual restricted probability measures](goal).

The conclusion in notation is `(↑P).restrict event = (↑Q).restrict event`. -/
lemma represented_restrict_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P Q : ProbabilityMeasure Ω) (p q : Ω → ℝ)
    (hp : RepresentsDensity μ P p) (hq : RepresentsDensity μ Q q)
    (event : Set Ω) (hevent : MeasurableSet event)
    (heq : p =ᵐ[μ.restrict event] q) :
    (P : Measure Ω).restrict event = (Q : Measure Ω).restrict event := by
  rw [← hp.2.2,← hq.2.2,restrict_withDensity hevent,restrict_withDensity hevent]
  exact withDensity_congr_ae (heq.fun_comp ENNReal.ofReal)

/-- Assume [positivity `0 < l`](hyp:hl), and [the identity `P ∈ applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) phat r l u`](hyp:hP). Then [Every candidate in the original positive bounded local law class has positive treated probability](goal).

The conclusion in notation is `0 < ↑P {o | o.2.1 = true}`. -/
lemma candidate_treated_positive {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (phat : X × (Bool × Bool) → ℝ) (r l u : ℝ) (hl : 0 < l)
    (P : ProbabilityMeasure (X × (Bool × Bool)))
    (hP : P ∈ applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) phat r l u) :
    0 < (P : Measure (X × (Bool × Bool))) {o | o.2.1 = true} := by
  obtain ⟨p,hp,_hregular,_hdist,hbound⟩ := hP
  exact represented_treated_positive μX P p hp (hbound.mono fun _ ho => lt_of_lt_of_le hl ho.1)

end Papers.GeneralFunctional.AttLawComponents
