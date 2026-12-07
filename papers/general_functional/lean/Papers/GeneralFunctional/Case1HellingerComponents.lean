module
public import Papers.GeneralFunctional.T16
public import Papers.GeneralFunctional.Helpers.Risk
public import Papers.GeneralFunctional.Helpers.MeasureModel
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Papers.GeneralFunctional.Case1FeasibilityComponents
public import Papers.GeneralFunctional.UniformSymmetryComponents
public import Papers.GeneralFunctional.AteHellingerFoundations
public import Papers.GeneralFunctional.GeneralUpperBiasComponents
@[expose] public section
open MeasureTheory
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.Case1HellingerComponents
/-- With [a measurable injective embedding `f`](hyp:hf), [The exact identity `Causalean.Stat.Minimax.hellingerSqMeasure (Measure.map f P) (Measure.map f Q) = Causalean.Stat.Minimax.hellingerSqMeasure P Q` holds](goal). -/
lemma hellinger_map_embedding {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] (f : X → Y) (hf : MeasurableEmbedding f) :
    Causalean.Stat.Minimax.hellingerSqMeasure (P.map f) (Q.map f) =
      Causalean.Stat.Minimax.hellingerSqMeasure P Q := by
  have hsum : P.map f+Q.map f = (P+Q).map f := (Measure.map_add P Q hf.measurable).symm
  unfold Causalean.Stat.Minimax.hellingerSqMeasure Causalean.Stat.hellingerSqDensity
  rw [hsum,hf.integral_map]
  apply integral_congr_ae
  filter_upwards [hf.rnDeriv_map P (P+Q),hf.rnDeriv_map Q (P+Q)] with x hp hq
  rw [hp,hq]
/-- Assume [`K` is measurable](hyp:hK); [`f` is measurable](hyp:hf). Then [Pushing a measure mixture forward equals mixing the pushforwards of its component measures](goal). -/
lemma map_bind_kernel {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]
    (π : Measure Θ) (K : Θ → Measure X) (f : X → Y) (hK : Measurable K) (hf : Measurable f) :
    (π.bind K).map f = π.bind (fun θ => (K θ).map f) := by
  calc
    _ = (π.bind K).bind (fun x => Measure.dirac (f x)) := (Measure.bind_dirac_eq_map _ hf).symm
    _ = π.bind (fun θ => (K θ).bind (fun x => Measure.dirac (f x))) :=
      Measure.bind_bind hK.aemeasurable (Measure.measurable_dirac.comp hf).aemeasurable
    _ = _ := by congr 1; funext θ; exact Measure.bind_dirac_eq_map _ hf
/-- Assume [the indexed family `P : ∀ s, ProbabilityMeasure (Ω s)`](hyp:P). Then [The Fin 2 sample equivalence sends the two-population independent-samples measure to the product of the two ordinary IID sample measures](goal).

The conclusion in notation is `Measure.map (⇑(MeasurableEquiv.piFinTwo fun s => Fin N → Ω s)) (independentSamples (fun x => N) fun s => ↑(P s)) = (Measure.pi fun x => ↑(P 0)).prod (Measure.pi fun x => ↑(P 1))`. -/
lemma finTwo_sample_map {Ω : Fin 2 → Type*} [∀ s, MeasurableSpace (Ω s)]
    (P : ∀ s, ProbabilityMeasure (Ω s)) (N : ℕ) :
    (independentSamples (fun _ => N) (fun s => (P s : Measure (Ω s)))).map
      (MeasurableEquiv.piFinTwo (fun s => Fin N → Ω s)) =
    (Measure.pi (fun _ : Fin N => (P 0 : Measure (Ω 0)))).prod
      (Measure.pi (fun _ : Fin N => (P 1 : Measure (Ω 1)))) := by
  exact (measurePreserving_piFinTwo (fun s => Measure.pi (fun _ : Fin N => (P s : Measure (Ω s))))).map_eq
-- keep: Currently unused saved-checkpoint/API compatibility endpoint finTwo_shared_mixture_hellinger in Case1HellingerComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [a probability-law family indexed by the population](hyp:P); [the parameter-indexed family of population probability laws `Q`](hyp:Q); [`(fun θ => independentSamples (fun _ => N) (fun s => (Q θ s : Measure (Ω s))))` is measurable](hyp:hK). Then [For two populations, the shared-prior mixture squared Hellinger distance is unchanged by regrouping the indexed independent samples into the two population sample products](goal). -/
lemma finTwo_shared_mixture_hellinger {Θ : Type*} [MeasurableSpace Θ]
    {Ω : Fin 2 → Type*} [∀ s, MeasurableSpace (Ω s)]
    (P : ∀ s, ProbabilityMeasure (Ω s)) (Q : Θ → ∀ s, ProbabilityMeasure (Ω s))
    (π : ProbabilityMeasure Θ) (N : ℕ)
    (hK : Measurable (fun θ => independentSamples (fun _ => N) (fun s => (Q θ s : Measure (Ω s))))) :
    Causalean.Stat.Minimax.hellingerSqMeasure
      (independentSamples (fun _ => N) (fun s => (P s : Measure (Ω s))))
      ((π : Measure Θ).bind (fun θ => independentSamples (fun _ => N) (fun s => (Q θ s : Measure (Ω s))))) =
    Causalean.Stat.Minimax.hellingerSqMeasure
      ((Measure.pi (fun _ : Fin N => (P 0 : Measure (Ω 0)))).prod (Measure.pi (fun _ : Fin N => (P 1 : Measure (Ω 1)))))
      ((π : Measure Θ).bind (fun θ =>
        (Measure.pi (fun _ : Fin N => (Q θ 0 : Measure (Ω 0)))).prod (Measure.pi (fun _ : Fin N => (Q θ 1 : Measure (Ω 1)))))) := by
  let μ := independentSamples (fun _ => N) (fun s => (P s : Measure (Ω s)))
  let K := fun θ => independentSamples (fun _ => N) (fun s => (Q θ s : Measure (Ω s)))
  let e := MeasurableEquiv.piFinTwo (fun s => Fin N → Ω s)
  have : IsProbabilityMeasure μ := FullSampleGramComponents.independent_samples_isProbability P (fun _ => N)
  have : IsProbabilityMeasure ((π : Measure Θ).bind K) := isProbabilityMeasure_bind hK.aemeasurable
    (Filter.Eventually.of_forall fun θ => FullSampleGramComponents.independent_samples_isProbability (Q θ) (fun _ => N))
  have hBase := finTwo_sample_map P N
  have hMix : ((π : Measure Θ).bind K).map e = (π : Measure Θ).bind (fun θ =>
      (Measure.pi (fun _ : Fin N => (Q θ 0 : Measure (Ω 0)))).prod (Measure.pi (fun _ : Fin N => (Q θ 1 : Measure (Ω 1))))) := by
    apply (map_bind_kernel (π : Measure Θ) K e hK e.measurable).trans
    congr 1
    funext θ
    exact finTwo_sample_map (Q θ) N
  have h := (hellinger_map_embedding μ ((π : Measure Θ).bind K) e e.measurableEmbedding).symm
  rw [hMix] at h
  simpa only [μ,e,hBase] using h
-- keep: Currently unused saved-checkpoint/API compatibility endpoint probability_map_roundtrip in Case1HellingerComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [Mapping a probability law by a measurable equivalence and then its inverse recovers the original law](goal). -/
lemma probability_map_roundtrip {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : ProbabilityMeasure X) (e : X ≃ᵐ Y) :
    (P.map e.measurable.aemeasurable).map e.symm.measurable.aemeasurable = P := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map,Measure.map_map e.symm.measurable e.measurable]
  simpa only [Function.comp_def,e.symm_apply_apply,Function.id_def] using (Measure.map_id (μ := (P : Measure X)))
/-- [The coordinatewise measurable equivalence preserves the IID product probability law after mapping each observation](goal). -/
lemma iid_map_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : ProbabilityMeasure X) (e : X ≃ᵐ Y) (N : ℕ) :
    MeasurePreserving (MeasurableEquiv.piCongrRight (fun _ : Fin N => e))
      (Measure.pi (fun _ : Fin N => (P : Measure X)))
      (Measure.pi (fun _ : Fin N => (P.map e.measurable.aemeasurable : Measure Y))) := by
  have hp : MeasurePreserving e (P : Measure X) (P.map e.measurable.aemeasurable : Measure Y) := ⟨e.measurable,rfl⟩
  exact measurePreserving_pi (fun _ : Fin N => (P : Measure X))
    (fun _ : Fin N => (P.map e.measurable.aemeasurable : Measure Y)) (fun _ => hp)
-- keep: Currently unused saved-checkpoint/API compatibility endpoint two_sample_map_equiv in Case1HellingerComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [Applying the two measurable equivalences coordinatewise preserves the two independent sample laws](goal).

The conclusion in notation is `MeasurePreserving (⇑((MeasurableEquiv.piCongrRight fun x => e).prodCongr (MeasurableEquiv.piCongrRight fun x => f))) ((Measure.pi fun x => ↑P).prod (Measure.pi fun x => ↑Q)) ((Measure.pi fun x => ↑(P.map ⋯)).prod (Measure.pi fun x => ↑(Q.map ⋯)))`. -/
lemma two_sample_map_equiv {X Y U V : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace V]
    (P : ProbabilityMeasure X) (Q : ProbabilityMeasure Y) (e : X ≃ᵐ U) (f : Y ≃ᵐ V) (N : ℕ) :
    MeasurePreserving (MeasurableEquiv.prodCongr
      (MeasurableEquiv.piCongrRight (fun _ : Fin N => e)) (MeasurableEquiv.piCongrRight (fun _ : Fin N => f)))
      ((Measure.pi (fun _ : Fin N => (P : Measure X))).prod (Measure.pi (fun _ : Fin N => (Q : Measure Y))))
      ((Measure.pi (fun _ : Fin N => (P.map e.measurable.aemeasurable : Measure U))).prod
        (Measure.pi (fun _ : Fin N => (Q.map f.measurable.aemeasurable : Measure V)))) := by
  exact (iid_map_equiv P e N).prod (iid_map_equiv Q f N)
universe u v
/-- For [the underlying type `X`](hyp:X); [the underlying type `Y`](hyp:Y), [Common-universe population carriers for the original heterogeneous samples](goal). -/
def PopulationCarrier (X : Type u) (Y : Type v) : Fin 2 → Type (max u v) :=
  Fin.cases (ULift.{v} X) (fun _ => ULift.{u} Y)
/-- For [the population index](hyp:s), [use the measurable structure of the lifted first sample space in population zero and the lifted second sample space in population one](goal). -/
instance populationMeasurableSpace {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    (s : Fin 2) : MeasurableSpace (PopulationCarrier X Y s) := by
  refine Fin.cases ?_ (fun _ => ?_) s
  · change MeasurableSpace (ULift.{v} X)
    infer_instance
  · change MeasurableSpace (ULift.{u} Y)
    infer_instance
/-- For [the training law `P`](hyp:P), [the target law `Q`](hyp:Q), define [the two-population probability family obtained by lifting P into the first population carrier and Q into the second](goal). -/
noncomputable def populationLaws {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    (P : ProbabilityMeasure X) (Q : ProbabilityMeasure Y) : ∀ s, ProbabilityMeasure (PopulationCarrier X Y s) := by
  intro s
  refine Fin.cases ?_ (fun _ => ?_) s
  · change ProbabilityMeasure (ULift.{v} X)
    exact P.map measurable_up.aemeasurable
  · change ProbabilityMeasure (ULift.{u} Y)
    exact Q.map measurable_up.aemeasurable
/-- For [the first observation carrier `X`](hyp:X), [the second observation carrier `Y`](hyp:Y), [the sample count `N`](hyp:N), define [the measurable equivalence that separates the two population samples and removes the universe lifts coordinatewise](goal).

The two lifted sample coordinates are returned to their original carriers. -/
def sampleUnliftEquiv (X : Type u) (Y : Type v) [MeasurableSpace X] [MeasurableSpace Y] (N : ℕ) :
    (∀ s, Fin N → PopulationCarrier X Y s) ≃ᵐ ((Fin N → X) × (Fin N → Y)) :=
  (MeasurableEquiv.piFinTwo (fun s => Fin N → PopulationCarrier X Y s)).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.piCongrRight (fun _ : Fin N => (MeasurableEquiv.ulift : ULift.{v} X ≃ᵐ X)))
      (MeasurableEquiv.piCongrRight (fun _ : Fin N => (MeasurableEquiv.ulift : ULift.{u} Y ≃ᵐ Y))))
/-- [The population-sample unlift equivalence preserves the independent-samples law and the product of the two ordinary IID laws](goal).

The conclusion in notation is `MeasurePreserving (⇑(Case1HellingerComponents.sampleUnliftEquiv X Y N)) (independentSamples (fun x => N) fun s => ↑(Case1HellingerComponents.populationLaws P Q s)) ((Measure.pi fun x => ↑P).prod (Measure.pi fun x => ↑Q))`. -/
lemma population_sample_preserving {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    (P : ProbabilityMeasure X) (Q : ProbabilityMeasure Y) (N : ℕ) :
    MeasurePreserving (sampleUnliftEquiv X Y N)
      (independentSamples (fun _ => N) (fun s => (populationLaws P Q s : Measure (PopulationCarrier X Y s))))
      ((Measure.pi (fun _ : Fin N => (P : Measure X))).prod (Measure.pi (fun _ : Fin N => (Q : Measure Y)))) := by
  have hX : MeasurePreserving (ULift.down : ULift.{v} X → X)
      (populationLaws P Q 0 : Measure (PopulationCarrier X Y 0)) (P : Measure X) := by
    refine ⟨measurable_down,?_⟩
    change ((P : Measure X).map (ULift.up : X → ULift.{v} X)).map ULift.down = (P : Measure X)
    rw [Measure.map_map measurable_down measurable_up]
    simpa only [Function.comp_def,ULift.down_up,Function.id_def] using (Measure.map_id (μ := (P : Measure X)))
  have hY : MeasurePreserving (ULift.down : ULift.{u} Y → Y)
      (populationLaws P Q 1 : Measure (PopulationCarrier X Y 1)) (Q : Measure Y) := by
    refine ⟨measurable_down,?_⟩
    change ((Q : Measure Y).map (ULift.up : Y → ULift.{u} Y)).map ULift.down = (Q : Measure Y)
    rw [Measure.map_map measurable_down measurable_up]
    simpa only [Function.comp_def,ULift.down_up,Function.id_def] using (Measure.map_id (μ := (Q : Measure Y)))
  have hx := measurePreserving_pi (fun _ : Fin N => (populationLaws P Q 0 : Measure (PopulationCarrier X Y 0)))
    (fun _ : Fin N => (P : Measure X)) (fun _ => hX)
  have hy := measurePreserving_pi (fun _ : Fin N => (populationLaws P Q 1 : Measure (PopulationCarrier X Y 1)))
    (fun _ : Fin N => (Q : Measure Y)) (fun _ => hY)
  exact (hx.prod hy).comp (measurePreserving_piFinTwo (fun s => Measure.pi (fun _ : Fin N => (populationLaws P Q s : Measure (PopulationCarrier X Y s)))))
/-- [The two-population shared mixture has the same squared Hellinger distance when written as independent indexed samples or as the product of the two sample laws](goal). -/
lemma population_shared_mixture_hellinger {Θ : Type*} [MeasurableSpace Θ] [Countable Θ] [MeasurableSingletonClass Θ]
    {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    (P : ProbabilityMeasure X) (Q : ProbabilityMeasure Y) (A : Θ → ProbabilityMeasure X) (B : Θ → ProbabilityMeasure Y)
    (π : ProbabilityMeasure Θ) (N : ℕ) :
    Causalean.Stat.Minimax.hellingerSqMeasure
      (independentSamples (fun _ => N) (fun s => (populationLaws P Q s : Measure (PopulationCarrier X Y s))))
      ((π : Measure Θ).bind (fun θ => independentSamples (fun _ => N) (fun s => (populationLaws (A θ) (B θ) s : Measure (PopulationCarrier X Y s))))) =
    Causalean.Stat.Minimax.hellingerSqMeasure
      ((Measure.pi (fun _ : Fin N => (P : Measure X))).prod (Measure.pi (fun _ : Fin N => (Q : Measure Y))))
      ((π : Measure Θ).bind (fun θ => (Measure.pi (fun _ : Fin N => (A θ : Measure X))).prod (Measure.pi (fun _ : Fin N => (B θ : Measure Y))))) := by
  let μ := independentSamples (fun _ => N) (fun s => (populationLaws P Q s : Measure (PopulationCarrier X Y s)))
  let K := fun θ => independentSamples (fun _ => N) (fun s => (populationLaws (A θ) (B θ) s : Measure (PopulationCarrier X Y s)))
  let e := sampleUnliftEquiv X Y N
  have hK : Measurable K := measurable_of_countable _
  have : IsProbabilityMeasure μ := FullSampleGramComponents.independent_samples_isProbability (populationLaws P Q) (fun _ => N)
  have : IsProbabilityMeasure ((π : Measure Θ).bind K) := isProbabilityMeasure_bind hK.aemeasurable
    (Filter.Eventually.of_forall fun θ => FullSampleGramComponents.independent_samples_isProbability (populationLaws (A θ) (B θ)) (fun _ => N))
  have hBase := (population_sample_preserving P Q N).map_eq
  have hMix : ((π : Measure Θ).bind K).map e = (π : Measure Θ).bind (fun θ =>
      (Measure.pi (fun _ : Fin N => (A θ : Measure X))).prod (Measure.pi (fun _ : Fin N => (B θ : Measure Y)))) := by
    apply (map_bind_kernel (π : Measure Θ) K e hK e.measurable).trans
    congr 1
    funext θ
    exact (population_sample_preserving (A θ) (B θ) N).map_eq
  have h := (hellinger_map_embedding μ ((π : Measure Θ).bind K) e e.measurableEmbedding).symm
  rw [hMix] at h
  simpa only [μ,e,hBase] using h

/-- Assume [the density representation `RepresentsDensity μ P p`](hyp:hp). Then [Taking the nonnegative part of a density representative gives another density representative of the same law](goal).

The conclusion in notation is `DensityRepresentative μ P fun x => max 0 (p x)`. -/
lemma nonnegative_density_rep {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (P : ProbabilityMeasure X) (p : X → ℝ) (hp : RepresentsDensity μ P p) :
    DensityRepresentative μ P (fun x => max 0 (p x)) := by
  refine ⟨measurable_const.max hp.1,fun x => le_max_left _ _,?_⟩
  have heq : (fun x => ENNReal.ofReal (max 0 (p x))) = (fun x => ENNReal.ofReal (p x)) := by
    funext x
    by_cases hx : 0 ≤ p x
    · rw [max_eq_right hx]
    · rw [max_eq_left (le_of_not_ge hx),ENNReal.ofReal_zero]
      exact (ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hx)).symm
  rw [heq]
  exact hp.2.2
/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity μ P p`)](hyp:hp). Then [Taking the positive part of a nonnegative-almost-everywhere density preserves it almost everywhere](goal).

In notation: `(fun x => max 0 (p x)) =ᵐ[μ] p`. -/
lemma nonnegative_density_ae {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (P : ProbabilityMeasure X) (p : X → ℝ) (hp : RepresentsDensity μ P p) :
    (fun x => max 0 (p x)) =ᵐ[μ] p := hp.2.1.mono (fun _ hx => max_eq_right hx)
/-- With [strict positivity of `p`](hyp:hp); [the bound `|q - p| ≤ p`](hyp:hbound), [The bound `extendedChiSquareIntegrand p q ≤ ENNReal.ofReal p` holds](goal). -/
lemma chiSquare_le_baseline (p q : ℝ) (hp : 0 < p) (hbound : |q-p| ≤ p) :
    extendedChiSquareIntegrand p q ≤ ENNReal.ofReal p := by
  simp only [extendedChiSquareIntegrand,if_neg hp.ne']
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ hp).mpr
  nlinarith [sq_abs (q-p),abs_nonneg (q-p)]
/-- With [`p` representing the density of `P` relative to `μ`](hyp:hp); [for every `(θ : Θ)`, `(q θ)` representing the density of `(Q θ)` relative to `μ`](hyp:hq); [for almost every `x` under `μ`, the equality `p x = ∫ (θ : Θ), q θ x ∂π`](hyp:hcenter), [The conclusion gives for almost every `x` under `μ`, the equality `max 0 (p x) = ∫ (θ : Θ), max 0 (q θ x) ∂π`](goal). -/
lemma nonnegative_family_center {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [Countable Θ]
    (μ : Measure X) (P : ProbabilityMeasure X) (Q : Θ → ProbabilityMeasure X)
    (p : X → ℝ) (q : Θ → X → ℝ) (π : Measure Θ)
    (hp : RepresentsDensity μ P p) (hq : ∀ θ, RepresentsDensity μ (Q θ) (q θ))
    (hcenter : ∀ᵐ x ∂μ, p x = ∫ θ, q θ x ∂π) :
    ∀ᵐ x ∂μ, max 0 (p x) = ∫ θ, max 0 (q θ x) ∂π := by
  have hAll : ∀ᵐ x ∂μ, ∀ θ, max 0 (q θ x) = q θ x :=
    ae_all_iff.mpr (fun θ => nonnegative_density_ae μ (Q θ) (q θ) (hq θ))
  filter_upwards [nonnegative_density_ae μ P p hp,hAll,hcenter] with x hpx hqx hcx
  rw [hpx,hcx]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun θ => (hqx θ).symm)
-- keep: Currently unused saved-checkpoint/API compatibility endpoint nonnegative_locality in Case1HellingerComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [a vector of coordinate parameters implies a real-valued density family indexed by the population](hyp:q); [a family of cell sets indexed by population and coordinate](hyp:B). Then [Clipping the alternative densities below at zero preserves their coordinate locality on the specified cells](goal). -/
lemma nonnegative_locality {S m : ℕ} {Ω : Fin S → Type*} {Λ : Fin m → Type*}
    (q : (∀ j, Λ j) → ∀ s, Ω s → ℝ) (B : ∀ s, Fin m → Set (Ω s))
    (h : Assumptions.HypercubeCoordinateLocality q B) :
    Assumptions.HypercubeCoordinateLocality (fun a s x => max 0 (q a s x)) B := by
  intro s j a a' ha x hx
  exact congrArg (max 0) (h s j a a' ha x hx)
/-- Assume [measurable nonnegative density representation of the probability law (`DensityRepresentative μ P p`)](hyp:hp). Then [Pushing forward a density-represented probability law by a measurable equivalence gives its density composed with the inverse relative to the pushed-forward reference](goal). -/
lemma density_rep_map_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (P : ProbabilityMeasure X) (p : X → ℝ) (hp : DensityRepresentative μ P p)
    (e : X ≃ᵐ Y) :
    DensityRepresentative (μ.map e) (P.map e.measurable.aemeasurable) (fun y => p (e.symm y)) := by
  refine ⟨hp.1.comp e.symm.measurable,fun y => hp.2.1 _,?_⟩
  change (μ.map e).withDensity (fun y => ENNReal.ofReal (p (e.symm y))) = (P : Measure X).map e
  rw [← hp.2.2]
  apply Measure.ext
  intro s hs
  rw [withDensity_apply _ hs,Measure.map_apply e.measurable hs,
    withDensity_apply _ (hs.preimage e.measurable)]
  have hm : Measurable (fun y => ENNReal.ofReal (p (e.symm y))) := (hp.1.comp e.symm.measurable).ennreal_ofReal
  rw [setLIntegral_map hs hm e.measurable]
  simp only [e.symm_apply_apply]

/-- With [strict positivity of `x`](hyp:hx), [The bound `x ≤ ↑(2 ^ ⌈Real.logb 2 x⌉₊)` holds](goal). -/
lemma real_le_dyadic_ceiling (x : ℝ) (hx : 0 < x) : x ≤ ((2^⌈Real.logb 2 x⌉₊ : ℕ) : ℝ) := by
  have h := (Real.logb_le_iff_le_rpow (by norm_num : 1 < (2 : ℝ)) hx).mp (Nat.le_ceil (Real.logb 2 x))
  simpa only [Real.rpow_natCast,Nat.cast_pow,Nat.cast_ofNat] using h
/-- Assume [positivity `0 < N`](hyp:hN), and [the quantitative bound `1/2 < ξ ∧ ξ < 1`](hyp:hξ). Then [The selected testing partition size m is at least 2N and at least two, satisfies 2N/m≤1, and satisfies 2 exp(1)N²/m≤(2ξ−1)²/4](goal).

The conclusion in notation is `have m := (Definitions.TestingParameters N hN ξ hξ).2.1; 2 * N ≤ m ∧ 2 ≤ m ∧ 2 * ↑N / ↑m ≤ 1 ∧ 2 * Real.exp 1 * ↑N ^ 2 / ↑m ≤ (2 * ξ - 1) ^ 2 / 4`. -/
lemma testing_size_bounds (N : ℕ) (hN : 0 < N) (ξ : ℝ) (hξ : 1/2 < ξ ∧ ξ < 1) :
    let m := (Definitions.TestingParameters N hN ξ hξ).2.1
    2*N ≤ m ∧ 2 ≤ m ∧ 2*(N : ℝ)/(m : ℝ) ≤ 1 ∧
      2*Real.exp 1*(N : ℝ)^2/(m : ℝ) ≤ (2*ξ-1)^2/4 := by
  let δ := (2*ξ-1)^2/4
  let m := (Definitions.TestingParameters N hN ξ hξ).2.1
  have hδ : 0 < δ := (RateArithmeticComponents.testing_budget_range ξ hξ).1
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hmax : 0 < max (2*(N : ℝ)) (2*Real.exp 1*(N : ℝ)^2/δ) :=
    lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hpow := real_le_dyadic_ceiling _ hmax
  change max (2*(N : ℝ)) (2*Real.exp 1*(N : ℝ)^2/δ) ≤ (m : ℝ) at hpow
  have hfirst : 2*(N : ℝ) ≤ (m : ℝ) := (le_max_left _ _).trans hpow
  have hsecond : 2*Real.exp 1*(N : ℝ)^2/δ ≤ (m : ℝ) := (le_max_right _ _).trans hpow
  have hnat : 2*N ≤ m := by exact_mod_cast hfirst
  have htwoN : 2 ≤ 2*N := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hN)
  have htwo : 2 ≤ m := htwoN.trans hnat
  have hmr : 0 < (m : ℝ) := lt_of_lt_of_le (by positivity) hfirst
  refine ⟨hnat,htwo,(div_le_one hmr).mpr hfirst,?_⟩
  change 2*Real.exp 1*(N : ℝ)^2/(m : ℝ) ≤ δ
  apply (div_le_iff₀ hmr).mpr
  have h := (div_le_iff₀ hδ).mp hsecond
  simpa only [mul_comm] using h
variable {Z : Type*} [MeasurableSpace Z] {m : ℕ}
/-- Assume [the measurable paired-cell partition with its prescribed disjointness and coverage (`Definitions.IsPairedPartition B`)](hyp:hB), and [measurability of `f`](hyp:hf). Then [Preimages of the grouped paired partition cells are measurable, pairwise disjoint, and cover the whole source space](goal).

The conclusion in notation is `(∀ (i : Fin m), MeasurableSet (f ⁻¹' (B (i, false) ∪ B (i, true)))) ∧ (∀ (i j : Fin m), i ≠ j → Disjoint (f ⁻¹' (B (i, false) ∪ B (i, true))) (f ⁻¹' (B (j, false) ∪ B (j, true)))) ∧ ⋃ i, f ⁻¹' (B (i, false) ∪ B (i, true)) = Set.univ`. -/
lemma grouped_cells_preimage {Ω : Type*} [MeasurableSpace Ω]
    (B : Fin m × Bool → Set Z) (hB : Definitions.IsPairedPartition B) (f : Ω → Z) (hf : Measurable f) :
    (∀ i, MeasurableSet (f ⁻¹' (B (i,false) ∪ B (i,true)))) ∧
    (∀ i j, i ≠ j → Disjoint (f ⁻¹' (B (i,false) ∪ B (i,true))) (f ⁻¹' (B (j,false) ∪ B (j,true)))) ∧
    (⋃ i, f ⁻¹' (B (i,false) ∪ B (i,true))) = Set.univ := by
  refine ⟨fun i => ((hB.1 (i,false)).union (hB.1 (i,true))).preimage hf,?_,?_⟩
  · intro i j hij
    have hd (a b : Bool) : Disjoint (B (i,a)) (B (j,b)) := hB.2.1 _ _ (fun h => hij (congrArg Prod.fst h))
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact Set.disjoint_left.mp (hd false false) hx hy
    · exact Set.disjoint_left.mp (hd false true) hx hy
    · exact Set.disjoint_left.mp (hd true false) hx hy
    · exact Set.disjoint_left.mp (hd true true) hx hy
  · apply Set.eq_univ_of_forall
    intro x
    have hx : f x ∈ ⋃ i, B i := by rw [hB.2.2]; trivial
    obtain ⟨⟨i,b⟩,hi⟩ := Set.mem_iUnion.mp hx
    apply Set.mem_iUnion.mpr
    refine ⟨i,?_⟩
    cases b with
    | false => exact Or.inl hi
    | true => exact Or.inr hi
/-- Assume [positivity of `m`](hyp:hm); [measurable, pairwise disjoint paired cells covering the covariate space (`Definitions.IsPairedPartition B`)](hyp:hB). Then [Flipping every Boolean sign negates the paired partition bump](goal).

In notation: `Definitions.GeneralPairedBump m hm B hB (fun i => !signs i) x = -Definitions.GeneralPairedBump m hm B hB signs x`. -/
lemma bump_flip (hm : 0 < m) (B : Fin m × Bool → Set Z) (hB : Definitions.IsPairedPartition B)
    (signs : Fin m → Bool) (x : Z) :
    Definitions.GeneralPairedBump m hm B hB (fun i => !(signs i)) x = -Definitions.GeneralPairedBump m hm B hB signs x := by
  have hc (i : Fin m) : (if !(signs i) then (1 : ℝ) else -1) = -(if signs i then (1 : ℝ) else -1) := by cases signs i <;> norm_num
  unfold Definitions.GeneralPairedBump
  simp_rw [hc,neg_mul]
  rw [Finset.sum_neg_distrib]
/-- Assume [positivity `0 < m`](hyp:hm), and [the measurable paired-cell partition with its prescribed disjointness and coverage (`Definitions.IsPairedPartition B`)](hyp:hB), and [the identity `a i=b i`](hyp:hab), and [membership or inclusion `x ∈ B (i,false) ∪ B (i,true)`](hyp:hx). Then [Sign vectors agreeing on the relevant partition coordinate give the same paired bump at that point](goal).

The conclusion in notation is `Definitions.GeneralPairedBump m hm B hB a x = Definitions.GeneralPairedBump m hm B hB b x`. -/
lemma bump_local_on_pair (hm : 0 < m) (B : Fin m × Bool → Set Z) (hB : Definitions.IsPairedPartition B)
    (a b : Fin m → Bool) (i : Fin m) (hab : a i=b i) (x : Z) (hx : x ∈ B (i,false) ∪ B (i,true)) :
    Definitions.GeneralPairedBump m hm B hB a x = Definitions.GeneralPairedBump m hm B hB b x := by
  rcases hx with hx|hx
  · rw [PairedBumpComponents.bump_at_cell hm B hB a i false x hx,PairedBumpComponents.bump_at_cell hm B hB b i false x hx,hab]
  · rw [PairedBumpComponents.bump_at_cell hm B hB a i true x hx,PairedBumpComponents.bump_at_cell hm B hB b i true x hx,hab]
/-- Assume [`m` is positive](hyp:hm); [the cells form the specified complete disjoint measurable paired partition (`Definitions.IsPairedPartition B`)](hyp:hB); [`a i` equals `b i`](hyp:hab); [`f x` belongs to `B (i,false) ∪ B (i,true)`](hyp:hx). Then [Two sign vectors agreeing at the relevant paired cell produce equal perturbed densities at the specified point](goal). -/
lemma paired_density_locality {Ω : Type*}
    (hm : 0 < m) (B : Fin m × Bool → Set Z) (hB : Definitions.IsPairedPartition B)
    (f : Ω → Z) (p d : Ω → ℝ) (a b : Fin m → Bool) (i : Fin m) (hab : a i=b i)
    (x : Ω) (hx : f x ∈ B (i,false) ∪ B (i,true)) :
    p x+Definitions.GeneralPairedBump m hm B hB a (f x)*d x =
      p x+Definitions.GeneralPairedBump m hm B hB b (f x)*d x := by
  rw [bump_local_on_pair hm B hB a b i hab (f x) hx]
/-- Assume [positivity of `m`](hyp:hm); [measurable, pairwise disjoint paired cells covering the covariate space (`Definitions.IsPairedPartition B`)](hyp:hB). Then [Averaging the paired sign perturbation under the uniform Boolean prior recovers the baseline density at the indicated observation](goal).

In notation: `∫ (signs : Fin m → Bool), p x + Definitions.GeneralPairedBump m hm B hB signs (f x) * d x ∂(PMF.uniformOfFintype (Fin m → Bool)).toMeasure = p x`. -/
lemma paired_density_prior_mean {Ω : Type*}
    (hm : 0 < m) (B : Fin m × Bool → Set Z) (hB : Definitions.IsPairedPartition B)
    (f : Ω → Z) (p d : Ω → ℝ) (x : Ω) :
    (∫ signs, p x+Definitions.GeneralPairedBump m hm B hB signs (f x)*d x
      ∂(PMF.uniformOfFintype (Fin m → Bool)).toMeasure) = p x := by
  let e : (Fin m → Bool) ≃ (Fin m → Bool) :=
    {toFun := fun a i => !(a i),invFun := fun a i => !(a i),
     left_inv := by intro a; funext i; exact Bool.not_not _,
     right_inv := by intro a; funext i; exact Bool.not_not _}
  apply UniformSymmetryComponents.uniform_integral_of_central_symmetry e
  intro a
  change p x+Definitions.GeneralPairedBump m hm B hB a (f x)*d x+
    (p x+Definitions.GeneralPairedBump m hm B hB (fun i => !(a i)) (f x)*d x) = 2*p x
  rw [bump_flip]
  ring
/-- Assume [positivity `0 < m`](hyp:hm), and [the measurable paired-cell partition with its prescribed disjointness and coverage (`Definitions.IsPairedPartition B`)](hyp:hB). Then [Averaging the signed paired-bump density over the independent uniform sign prior recovers the base density](goal).

The conclusion in notation is `(∫ (signs : Fin m → Bool), p x + Definitions.GeneralPairedBump m hm B hB signs (f x) * d x ∂Measure.pi fun x => (PMF.uniformOfFintype Bool).toMeasure) = p x`. -/
lemma paired_density_product_prior_mean {Ω : Type*}
    (hm : 0 < m) (B : Fin m × Bool → Set Z) (hB : Definitions.IsPairedPartition B)
    (f : Ω → Z) (p d : Ω → ℝ) (x : Ω) :
    (∫ signs, p x+Definitions.GeneralPairedBump m hm B hB signs (f x)*d x
      ∂Measure.pi (fun _ : Fin m => (PMF.uniformOfFintype Bool).toMeasure)) = p x := by
  rw [AteHellingerFoundations.uniform_bool_product]
  exact paired_density_prior_mean hm B hB f p d x
/-- Assume [the quantified measurability requirements `∀ (θ : Θ), Measurable (q θ)`](hyp:hq). Then [A measurable density for each parameter in a finite parameter space is jointly measurable in parameter and observation](goal).

In notation: `Measurable fun ax => q ax.1 ax.2`. -/
lemma finite_parameter_joint_measurable {Θ Ω : Type*} [Fintype Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    [MeasurableSpace Ω] (q : Θ → Ω → ℝ) (hq : ∀ θ, Measurable (q θ)) :
    Measurable (fun ax : Θ × Ω => q ax.1 ax.2) := by
  classical
  have heq : (fun ax : Θ × Ω => q ax.1 ax.2) = fun ax => ∑ θ : Θ,
      (Prod.fst ⁻¹' ({θ} : Set Θ)).indicator (fun ax => q θ ax.2) ax := by
    funext ax
    rw [Finset.sum_eq_single ax.1]
    · simp
    · intro θ _hθ hne
      simp [Ne.symm hne]
    · simp
  rw [heq]
  exact Finset.measurable_sum _ (fun θ _ => ((hq θ).comp measurable_snd).indicator ((measurableSet_singleton θ).preimage measurable_fst))
/-- Assume [`p` represents the density of `P` relative to `μ`](hyp:hp); [`C` is measurable](hyp:hC). Then [The probability mass of the cell is the reference integral of its representing density over that cell](goal). -/
lemma represented_cell_mass {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : ProbabilityMeasure Ω) (p : Ω → ℝ) (hp : RepresentsDensity μ P p)
    (C : Set Ω) (hC : MeasurableSet C) : (P : Measure Ω).real C = ∫ x in C, p x ∂μ := by
  have h := GeneralUpperBiasComponents.represented_set_integral μ P p (fun _ => (1 : ℝ)) hp C hC
  simpa only [setIntegral_const,smul_eq_mul,mul_one,one_mul] using h
/-- Assume [`m` is positive](hyp:hm); [the cells form the specified complete disjoint measurable paired partition (`Definitions.IsPairedPartition B`)](hyp:hB); [`f` is measurable](hyp:hf); [`d` is integrable under `μ`](hyp:hd); [`(∫ x in f ⁻¹' B (i,true), d x ∂μ)` equals `∫ x in f ⁻¹' B (i,false), d x ∂μ`](hyp:hbalance). Then [The weighted paired-bump pullback is integrable and has zero integral over the union of the two specified paired cells](goal). -/
lemma weighted_pair_cell_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (hm : 0 < m) (B : Fin m × Bool → Set Z) (hB : Definitions.IsPairedPartition B)
    (f : Ω → Z) (hf : Measurable f) (d : Ω → ℝ) (hd : Integrable d μ)
    (signs : Fin m → Bool) (i : Fin m)
    (hbalance : (∫ x in f ⁻¹' B (i,true), d x ∂μ) = ∫ x in f ⁻¹' B (i,false), d x ∂μ) :
    Integrable (fun x => Definitions.GeneralPairedBump m hm B hB signs (f x)*d x) μ ∧
    (∫ x in f ⁻¹' (B (i,false) ∪ B (i,true)), Definitions.GeneralPairedBump m hm B hB signs (f x)*d x ∂μ) = 0 := by
  let ψ := Definitions.GeneralPairedBump m hm B hB signs
  let A := f ⁻¹' B (i,false)
  let T := f ⁻¹' B (i,true)
  let c : ℝ := if signs i then 1 else -1
  have hmψ : Measurable (fun x => ψ (f x)) := (PairedBumpComponents.bump_measurable hm B hB signs).comp hf
  have hbψ (x : Ω) : |ψ (f x)| ≤ 1 := by
    have hh := PairedBumpComponents.bump_square_one hm B hB signs (f x)
    change ψ (f x)^2=1 at hh
    nlinarith [sq_abs (ψ (f x)),abs_nonneg (ψ (f x))]
  have hInt := bounded_modulation_integrable μ d (fun x => ψ (f x)) hd hmψ 1 hbψ
  have hA : MeasurableSet A := (hB.1 (i,false)).preimage hf
  have hT : MeasurableSet T := (hB.1 (i,true)).preimage hf
  have hdis : Disjoint A T := by
    apply Set.disjoint_left.mpr
    intro x hx ht
    exact Set.disjoint_left.mp (hB.2.1 (i,false) (i,true) (by simp)) hx ht
  have hFalse : (∫ x in A, ψ (f x)*d x ∂μ) = (-c)*(∫ x in A, d x ∂μ) := by
    calc
      _ = ∫ x in A, (-c)*d x ∂μ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hA] with x hx
        have hh : ψ (f x) = -c := by
          simpa only [Bool.false_eq_true,if_false,mul_neg_one] using PairedBumpComponents.bump_at_cell hm B hB signs i false (f x) hx
        rw [hh]
      _ = _ := integral_const_mul _ _
  have hTrue : (∫ x in T, ψ (f x)*d x ∂μ) = c*(∫ x in T, d x ∂μ) := by
    calc
      _ = ∫ x in T, c*d x ∂μ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hT] with x hx
        have hh : ψ (f x) = c := by
          simpa only [if_true,mul_one] using PairedBumpComponents.bump_at_cell hm B hB signs i true (f x) hx
        rw [hh]
      _ = _ := integral_const_mul _ _
  refine ⟨hInt,?_⟩
  change (∫ x in A ∪ T, ψ (f x)*d x ∂μ) = 0
  rw [setIntegral_union hdis hT hInt.integrableOn hInt.integrableOn,hFalse,hTrue,hbalance]
  ring
/-- Assume [the density representation `RepresentsDensity μ P p`](hyp:hp), and [positivity `0 < m`](hyp:hm), and [the measurable paired-cell partition with its prescribed disjointness and coverage (`Definitions.IsPairedPartition B`)](hyp:hB), and [measurability of `f`](hyp:hf), and [the quantified identities and implications `∀ j, (∫ x in f ⁻¹' B j, p x ∂μ) = ((2*m : ℕ) : ℝ)⁻¹*(∫ x, p x ∂μ)`](hyp:hbalance). Then [The anchor probability of each grouped paired-cell preimage is 1/m](goal).

The conclusion in notation is `(↑P).real (f ⁻¹' (B (i, false) ∪ B (i, true))) = (↑m)⁻¹`. -/
lemma paired_anchor_mass {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : ProbabilityMeasure Ω) (p : Ω → ℝ) (hp : RepresentsDensity μ P p)
    (hm : 0 < m) (B : Fin m × Bool → Set Z) (hB : Definitions.IsPairedPartition B) (f : Ω → Z) (hf : Measurable f)
    (hbalance : ∀ j, (∫ x in f ⁻¹' B j, p x ∂μ) = ((2*m : ℕ) : ℝ)⁻¹*(∫ x, p x ∂μ))
    (i : Fin m) : (P : Measure Ω).real (f ⁻¹' (B (i,false) ∪ B (i,true))) = (m : ℝ)⁻¹ := by
  have hI := DensityPresentationComponents.represented_density_integrable μ P p hp
  have hmass := GeneralUpperBiasComponents.represented_density_mass μ P p hp
  have hC := (grouped_cells_preimage B hB f hf).1 i
  have hdis : Disjoint (f ⁻¹' B (i,false)) (f ⁻¹' B (i,true)) := by
    apply Set.disjoint_left.mpr
    intro x hx ht
    exact Set.disjoint_left.mp (hB.2.1 (i,false) (i,true) (by simp)) hx ht
  rw [represented_cell_mass μ P p hp _ hC,Set.preimage_union,
    setIntegral_union hdis ((hB.1 (i,true)).preimage hf) hI.integrableOn hI.integrableOn,
    hbalance (i,false),hbalance (i,true),hmass]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  push_cast
  field_simp
  ring
/-- With [`p` representing the density of `P` relative to `μ`](hyp:hp); [strict positivity of `m`](hyp:hm); [measurability, pairwise disjointness and full coverage of the paired cells for `B`](hyp:hB); [measurability of `f`](hyp:hf); [absolute integrability of `d` under `μ`](hyp:hd); [the equality `∫ (x : Ω) in f ⁻¹' B (i, true), d x ∂μ = ∫ (x : Ω) in f ⁻¹' B (i, false), d x ∂μ`](hyp:hbalance); [`fun x => p x + Definitions.GeneralPairedBump m hm B hB signs (f x) * d x` representing the density of `Q` relative to `μ`](hyp:hq), [The exact identity `↑Q (f ⁻¹' (B (i, false) ∪ B (i, true))) = ↑P (f ⁻¹' (B (i, false) ∪ B (i, true)))` holds](goal). -/
lemma paired_candidate_mass {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P Q : ProbabilityMeasure Ω) (p d : Ω → ℝ) (hp : RepresentsDensity μ P p)
    (hm : 0 < m) (B : Fin m × Bool → Set Z) (hB : Definitions.IsPairedPartition B) (f : Ω → Z) (hf : Measurable f)
    (hd : Integrable d μ) (signs : Fin m → Bool) (i : Fin m)
    (hbalance : (∫ x in f ⁻¹' B (i,true), d x ∂μ) = ∫ x in f ⁻¹' B (i,false), d x ∂μ)
    (hq : RepresentsDensity μ Q (fun x => p x+Definitions.GeneralPairedBump m hm B hB signs (f x)*d x)) :
    (Q : Measure Ω) (f ⁻¹' (B (i,false) ∪ B (i,true))) = (P : Measure Ω) (f ⁻¹' (B (i,false) ∪ B (i,true))) := by
  let C := f ⁻¹' (B (i,false) ∪ B (i,true))
  have hC : MeasurableSet C := (grouped_cells_preimage B hB f hf).1 i
  have hI := DensityPresentationComponents.represented_density_integrable μ P p hp
  obtain ⟨hId,hZero⟩ := weighted_pair_cell_zero μ hm B hB f hf d hd signs i hbalance
  have hAdd : (∫ x in C, p x+Definitions.GeneralPairedBump m hm B hB signs (f x)*d x ∂μ) =
      (∫ x in C, p x ∂μ)+(∫ x in C, Definitions.GeneralPairedBump m hm B hB signs (f x)*d x ∂μ) := by
    simpa only [Pi.add_apply] using integral_add hI.integrableOn hId.integrableOn
  have hReal : (Q : Measure Ω).real C = (P : Measure Ω).real C := by
    rw [represented_cell_mass μ Q _ hq C hC,represented_cell_mass μ P _ hp C hC,hAdd,hZero,add_zero]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hReal
/-- Assume [the density representation `RepresentsDensity μ P p`](hyp:hp). Then [A measurable equivalence transports a represented probability density by composition with its inverse](goal).

The conclusion in notation is `RepresentsDensity (Measure.map (⇑e) μ) (P.map ⋯) fun y => p (e.symm y)`. -/
lemma raw_density_map_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (P : ProbabilityMeasure X) (p : X → ℝ) (hp : RepresentsDensity μ P p) (e : X ≃ᵐ Y) :
    RepresentsDensity (μ.map e) (P.map e.measurable.aemeasurable) (fun y => p (e.symm y)) := by
  have hs := Case1HellingerComponents.density_rep_map_equiv μ P (fun x => max 0 (p x))
    (Case1HellingerComponents.nonnegative_density_rep μ P p hp) e
  have hpos : ∀ᵐ y ∂μ.map e, 0 ≤ p (e.symm y) := by
    apply e.measurableEmbedding.ae_map_iff.mpr
    simpa only [e.symm_apply_apply] using hp.2.1
  have heq : (fun y => max 0 (p (e.symm y))) =ᵐ[μ.map e] (fun y => p (e.symm y)) := by
    apply e.measurableEmbedding.ae_map_iff.mpr
    simpa only [Filter.EventuallyEq,e.symm_apply_apply] using Case1HellingerComponents.nonnegative_density_ae μ P p hp
  exact ⟨hp.1.comp e.symm.measurable,hpos,(withDensity_congr_ae (heq.fun_comp ENNReal.ofReal)).symm.trans hs.2.2⟩
/-- Assume [`g` is integrable under `μ`](hyp:hg); [`h` is integrable under `μ`](hyp:hh); [`(∫ x in T, g x ∂μ)` equals `∫ x in A, g x ∂μ`](hyp:hgBal); [`(∫ x in T, h x ∂μ)` equals `∫ x in A, h x ∂μ`](hyp:hhBal). Then [The integral of the linear combination over `T` equals its integral over the balancing cell `A`](goal). -/
lemma balanced_linear_combination {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A T : Set Ω) (g h : Ω → ℝ) (hg : Integrable g μ) (hh : Integrable h μ)
    (hgBal : (∫ x in T, g x ∂μ) = ∫ x in A, g x ∂μ)
    (hhBal : (∫ x in T, h x ∂μ) = ∫ x in A, h x ∂μ) (a b : ℝ) :
    (∫ x in T, a*g x+b*h x ∂μ) = ∫ x in A, a*g x+b*h x ∂μ := by
  have hT : (∫ x in T, a*g x+b*h x ∂μ) = a*(∫ x in T, g x ∂μ)+b*(∫ x in T, h x ∂μ) := by
    simpa only [Pi.add_apply,integral_const_mul] using integral_add (μ := μ.restrict T)
      (hg.const_mul a).integrableOn (hh.const_mul b).integrableOn
  have hA : (∫ x in A, a*g x+b*h x ∂μ) = a*(∫ x in A, g x ∂μ)+b*(∫ x in A, h x ∂μ) := by
    simpa only [Pi.add_apply,integral_const_mul] using integral_add (μ := μ.restrict A)
      (hg.const_mul a).integrableOn (hh.const_mul b).integrableOn
  rw [hT,hA,hgBal,hhBal]
/-- [The extended chi-square conventions satisfy both Pin19 and Pin25](goal).

The conclusion in notation is `Assumptions.Pin19 ∧ Assumptions.Pin25`. -/
lemma extended_chiSquare_conventions : Assumptions.Pin19 ∧ Assumptions.Pin25 := by
  have h : Assumptions.Pin19 := by
    intro p q _hp _hq
    refine ⟨?_,?_,?_⟩
    · rintro ⟨rfl,rfl⟩
      simp [extendedChiSquareIntegrand]
    · rintro ⟨rfl,hq⟩
      simp [extendedChiSquareIntegrand,hq.ne']
    · intro hp
      simp [extendedChiSquareIntegrand,hp.ne']
  exact ⟨h,h⟩
/-- Assume [`b₀` is positive](hyp:hb); [`b₀` is at most `p`](hyp:hp); [`|d|` is at most `b₀/2`](hyp:hd); [`|t|` is at most `1`](hyp:ht). Then [The clipped baseline is positive, and clipping the shifted value changes it by at most the clipped baseline](goal). -/
lemma clamped_shift_relative_bound (p d t b₀ : ℝ) (hb : 0 < b₀) (hp : b₀ ≤ p)
    (hd : |d| ≤ b₀/2) (ht : |t| ≤ 1) :
    0 < max 0 p ∧ |max 0 (p+t*d)-max 0 p| ≤ max 0 p := by
  have hp0 : 0 < p := hb.trans_le hp
  have hprod : |t*d| ≤ b₀/2 := by
    rw [abs_mul]
    calc
      _ ≤ 1*|d| := mul_le_mul_of_nonneg_right ht (abs_nonneg d)
      _ ≤ b₀/2 := by simpa only [one_mul] using hd
  have hq : 0 < p+t*d := by linarith [neg_abs_le (t*d)]
  rw [max_eq_right hp0.le,max_eq_right hq.le]
  exact ⟨hp0,(by simpa only [add_sub_cancel_left] using hprod.trans (by linarith : b₀/2 ≤ p))⟩
/-- With [strict positivity of `b₀`](hyp:hb); [for almost every `x` under `μ`, the bound `b₀ ≤ p x`](hyp:hp); [the bound `eLpNorm d ⊤ μ ≤ ENNReal.ofReal (b₀ / 2)`](hyp:hd); [for every `(θ : Θ) (x : X)`, the bound `|ψ θ x| ≤ 1`](hyp:hψ), [The conclusion gives for almost every `x` under `μ`, strict positivity of `max 0 (p x)` and for every `(θ : Θ)`, the bound `|max 0 (p x + ψ θ x * d x) - max 0 (p x)| ≤ max 0 (p x)`](goal). -/
lemma uniform_clamped_relative_bound {Θ X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p d : X → ℝ) (b₀ : ℝ) (hb : 0 < b₀)
    (hp : ∀ᵐ x ∂μ, b₀ ≤ p x) (hd : eLpNorm d ⊤ μ ≤ ENNReal.ofReal (b₀/2))
    (ψ : Θ → X → ℝ) (hψ : ∀ θ x, |ψ θ x| ≤ 1) :
    ∀ᵐ x ∂μ, 0 < max 0 (p x) ∧ ∀ θ, |max 0 (p x+ψ θ x*d x)-max 0 (p x)| ≤ max 0 (p x) := by
  have hdAE := Case1FeasibilityComponents.ae_abs_of_top_bound μ d (b₀/2) (by positivity) hd
  filter_upwards [hp,hdAE] with x hpx hdx
  refine ⟨lt_of_lt_of_le hb (hpx.trans (le_max_right _ _)),?_⟩
  intro θ
  exact (clamped_shift_relative_bound (p x) (d x) (ψ θ x) b₀ hb hpx hdx (hψ θ x)).2
/-- Assume [measurable nonnegative density representation of the probability law (`DensityRepresentative μ P p`)](hyp:hp); [measurability of the set (`MeasurableSet C`)](hyp:hC); [positivity of `(↑P).real C`](hyp:hmass); [the almost-everywhere bounds `∀ᵐ (x : X) ∂μ, 0 < p x`](hyp:hpos); [the almost-everywhere bounds `∀ᵐ (x : X) ∂μ, |q x - p x| ≤ p x`](hyp:hbound). Then [The cell-normalized extended chi-square divergence is at most one](goal).

In notation: `(ENNReal.ofReal ((↑P).real C))⁻¹ * ∫⁻ (x : X) in C, extendedChiSquareIntegrand (p x) (q x) ∂μ ≤ 1`. -/
lemma normalized_cell_chi_le_one {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (P : ProbabilityMeasure X) (p q : X → ℝ) (hp : DensityRepresentative μ P p)
    (C : Set X) (hC : MeasurableSet C) (hmass : 0 < (P : Measure X).real C)
    (hpos : ∀ᵐ x ∂μ, 0 < p x) (hbound : ∀ᵐ x ∂μ, |q x-p x| ≤ p x) :
    (ENNReal.ofReal ((P : Measure X).real C))⁻¹ * (∫⁻ x in C, extendedChiSquareIntegrand (p x) (q x) ∂μ) ≤ 1 := by
  have hchi : ∀ᵐ x ∂μ, extendedChiSquareIntegrand (p x) (q x) ≤ ENNReal.ofReal (p x) := by
    filter_upwards [hpos,hbound] with x hpx hqx
    exact Case1HellingerComponents.chiSquare_le_baseline _ _ hpx hqx
  have hI : (∫⁻ x in C, extendedChiSquareIntegrand (p x) (q x) ∂μ) ≤ (P : Measure X) C := by
    apply (lintegral_mono_ae (ae_restrict_of_ae hchi)).trans_eq
    rw [← withDensity_apply _ hC,hp.2.2]
  have hk : ENNReal.ofReal ((P : Measure X).real C) = (P : Measure X) C := ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hnz : (P : Measure X) C ≠ 0 := by
    intro hz
    change 0 < ((P : Measure X) C).toReal at hmass
    rw [hz,ENNReal.toReal_zero] at hmass
    exact (lt_irrefl (0 : ℝ)) hmass
  calc
    _ ≤ (ENNReal.ofReal ((P : Measure X).real C))⁻¹ * (P : Measure X) C := by gcongr
    _ = 1 := by rw [hk,ENNReal.inv_mul_cancel hnz (measure_ne_top _ _)]
/-- Assume [the density representation `RepresentsDensity μ P p`](hyp:hp), and [positivity `0 < m`](hyp:hm), and [the quantitative bound `2 ≤ m`](hyp:hm2), and [the measurable paired-cell partition with its prescribed disjointness and coverage (`Definitions.IsPairedPartition B`)](hyp:hB), and [measurability of `f`](hyp:hf), and [integrability expressed by `Integrable d μ`](hyp:hd), and [the quantified identities and implications `∀ j, (∫ x in f ⁻¹' B j, p x ∂μ) = ((2*m : ℕ) : ℝ)⁻¹*(∫ x, p x ∂μ)`](hyp:hpBalance), and [the quantified identities and implications `∀ i, (∫ x in f ⁻¹' B (i,true), d x ∂μ) = ∫ x in f ⁻¹' B (i,false), d x ∂μ`](hyp:hdBalance), and [the quantified identities and implications `∀ signs, RepresentsDensity μ (Q signs) (fun x => p x+Definitions.GeneralPairedBump m hm B hB signs (f x)*d x)`](hyp:hq), and [positivity `0 < b₀`](hyp:hb₀), and [the almost-everywhere bounds `∀ᵐ x ∂μ, b₀ ≤ p x`](hyp:hpLower), and [the quantitative bound `eLpNorm d ⊤ μ ≤ ENNReal.ofReal (b₀/2)`](hyp:hdNorm). Then [Taking nonnegative parts of the base and paired-bump densities gives valid density representatives; the grouped cells are a measurable disjoint cover, have base mass 1/m strictly between zero and one and identical alternative masses, and each alternative cell depends only on its own sign. The independent uniform-sign average equals the base density almost everywhere, the alternative density family is jointly measurable, and each normalized cell chi-square integral is at most one](goal).

The conclusion in notation is `have C := fun i => f ⁻¹' (B (i, false) ∪ B (i, true)); have ps := fun x => max 0 (p x); have qs := fun signs x => max 0 (p x + Definitions.GeneralPairedBump m hm B hB signs (f x) * d x); DensityRepresentative μ P ps ∧ (∀ (signs : Fin m → Bool), DensityRepresentative μ (Q signs) (qs signs)) ∧ ((∀ (i : Fin m), MeasurableSet (C i)) ∧ (∀ (i j : Fin m), i ≠ j → Disjoint (C i) (C j)) ∧ ⋃ i, C i = Set.univ) ∧ (∀ (i : Fin m), 0 < (↑P).real (C i) ∧ (↑P).real (C i) < 1 ∧ ∀ (signs : Fin m → Bool), ↑(Q signs) (C i) = ↑P (C i)) ∧ (∀ (i : Fin m) (a a' : Fin m → Bool), a i = a' i → ∀ x ∈ C i, qs a x = qs a' x) ∧ (∀ᵐ (x : Ω) ∂μ, ps x = ∫ (signs : Fin m → Bool), qs signs x ∂Measure.pi fun x => (PMF.uniformOfFintype Bool).toMeasure) ∧ (Measurable fun ax => qs ax.1 ax.2) ∧ (∀ (i : Fin m) (signs : Fin m → Bool), (ENNReal.ofReal ((↑P).real (C i)))⁻¹ * ∫⁻ (x : Ω) in C i, extendedChiSquareIntegrand (ps x) (qs signs x) ∂μ ≤ 1) ∧ ∀ (i : Fin m), (↑P).real (C i) = (↑m)⁻¹`. -/
lemma paired_population_payload {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : ProbabilityMeasure Ω) (Q : (Fin m → Bool) → ProbabilityMeasure Ω)
    (p d : Ω → ℝ) (hp : RepresentsDensity μ P p)
    (hm : 0 < m) (hm2 : 2 ≤ m) (B : Fin m × Bool → Set Z) (hB : Definitions.IsPairedPartition B)
    (f : Ω → Z) (hf : Measurable f) (hd : Integrable d μ)
    (hpBalance : ∀ j, (∫ x in f ⁻¹' B j, p x ∂μ) = ((2*m : ℕ) : ℝ)⁻¹*(∫ x, p x ∂μ))
    (hdBalance : ∀ i, (∫ x in f ⁻¹' B (i,true), d x ∂μ) = ∫ x in f ⁻¹' B (i,false), d x ∂μ)
    (hq : ∀ signs, RepresentsDensity μ (Q signs) (fun x => p x+Definitions.GeneralPairedBump m hm B hB signs (f x)*d x))
    (b₀ : ℝ) (hb₀ : 0 < b₀) (hpLower : ∀ᵐ x ∂μ, b₀ ≤ p x)
    (hdNorm : eLpNorm d ⊤ μ ≤ ENNReal.ofReal (b₀/2)) :
    let C := fun i => f ⁻¹' (B (i,false) ∪ B (i,true))
    let ps := fun x => max 0 (p x)
    let qs := fun signs x => max 0 (p x+Definitions.GeneralPairedBump m hm B hB signs (f x)*d x)
    DensityRepresentative μ P ps ∧ (∀ signs, DensityRepresentative μ (Q signs) (qs signs)) ∧
    ((∀ i, MeasurableSet (C i)) ∧ (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧ (⋃ i, C i)=Set.univ) ∧
    (∀ i, 0 < (P : Measure Ω).real (C i) ∧ (P : Measure Ω).real (C i) < 1 ∧ ∀ signs, (Q signs : Measure Ω) (C i)=(P : Measure Ω) (C i)) ∧
    (∀ i a a', a i=a' i → ∀ x ∈ C i, qs a x=qs a' x) ∧
    (∀ᵐ x ∂μ, ps x=∫ signs, qs signs x ∂Measure.pi (fun _ : Fin m => (PMF.uniformOfFintype Bool).toMeasure)) ∧
    Measurable (fun ax : (Fin m → Bool) × Ω => qs ax.1 ax.2) ∧
    (∀ i signs, (ENNReal.ofReal ((P : Measure Ω).real (C i)))⁻¹*(∫⁻ x in C i, extendedChiSquareIntegrand (ps x) (qs signs x) ∂μ) ≤ 1) ∧
    (∀ i, (P : Measure Ω).real (C i)=(m : ℝ)⁻¹) := by
  let C := fun i => f ⁻¹' (B (i,false) ∪ B (i,true))
  let ps := fun x => max 0 (p x)
  let qs := fun signs x => max 0 (p x+Definitions.GeneralPairedBump m hm B hB signs (f x)*d x)
  have hps := Case1HellingerComponents.nonnegative_density_rep μ P p hp
  have hqs := fun signs => Case1HellingerComponents.nonnegative_density_rep μ (Q signs) _ (hq signs)
  have hmass (i : Fin m) : (P : Measure Ω).real (C i)=(m : ℝ)⁻¹ := paired_anchor_mass μ P p hp hm B hB f hf hpBalance i
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
  have hpos (i : Fin m) : 0 < (P : Measure Ω).real (C i) := by rw [hmass]; exact inv_pos.mpr hmr
  have hcell (i : Fin m) : 0 < (P : Measure Ω).real (C i) ∧ (P : Measure Ω).real (C i) < 1 ∧
      ∀ signs, (Q signs : Measure Ω) (C i)=(P : Measure Ω) (C i) := by
    refine ⟨hpos i,?_,?_⟩
    · rw [hmass]
      exact (inv_lt_one₀ hmr).mpr (by linarith)
    · intro signs
      exact paired_candidate_mass μ P (Q signs) p d hp hm B hB f hf hd signs i (hdBalance i) (hq signs)
  have hloc : ∀ i a a', a i=a' i → ∀ x ∈ C i, qs a x=qs a' x := by
    intro i a a' ha x hx
    exact congrArg (max 0) (paired_density_locality hm B hB f p d a a' i ha x hx)
  have hmean : ∀ᵐ x ∂μ, ps x=∫ signs, qs signs x ∂Measure.pi (fun _ : Fin m => (PMF.uniformOfFintype Bool).toMeasure) := by
    apply Case1HellingerComponents.nonnegative_family_center μ P Q p _ _ hp hq
    exact Filter.Eventually.of_forall (fun x => (paired_density_product_prior_mean hm B hB f p d x).symm)
  have hmeas : Measurable (fun ax : (Fin m → Bool) × Ω => qs ax.1 ax.2) := finite_parameter_joint_measurable qs (fun signs => (hqs signs).1)
  have hbump (signs : Fin m → Bool) (x : Ω) : |Definitions.GeneralPairedBump m hm B hB signs (f x)| ≤ 1 := by
    have hh := PairedBumpComponents.bump_square_one hm B hB signs (f x)
    nlinarith [sq_abs (Definitions.GeneralPairedBump m hm B hB signs (f x)),abs_nonneg (Definitions.GeneralPairedBump m hm B hB signs (f x))]
  have hrel := uniform_clamped_relative_bound μ p d b₀ hb₀ hpLower hdNorm
    (fun signs x => Definitions.GeneralPairedBump m hm B hB signs (f x)) hbump
  have hchi (i : Fin m) (signs : Fin m → Bool) : (ENNReal.ofReal ((P : Measure Ω).real (C i)))⁻¹*
      (∫⁻ x in C i, extendedChiSquareIntegrand (ps x) (qs signs x) ∂μ) ≤ 1 :=
    normalized_cell_chi_le_one μ P ps (qs signs) hps (C i) ((grouped_cells_preimage B hB f hf).1 i) (hpos i)
      (hrel.mono fun _ hx => hx.1) (hrel.mono fun _ hx => hx.2 signs)
  exact ⟨hps,hqs,grouped_cells_preimage B hB f hf,hcell,hloc,hmean,hmeas,hchi,hmass⟩
/-- [The exact identity `∫ (y : Y), g (e.symm y) ∂Measure.map (⇑e) μ = ∫ (x : X), g x ∂μ` holds](goal). -/
lemma integral_comp_symm_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (g : X → ℝ) (e : X ≃ᵐ Y) : (∫ y, g (e.symm y) ∂μ.map e) = ∫ x, g x ∂μ := by
  rw [e.measurableEmbedding.integral_map]
  simp only [e.symm_apply_apply]
/-- [Integration over the inverse-equivalence preimage under the pushed-forward measure equals integration over the original set](goal).

The conclusion in notation is `∫ (y : Y) in ⇑e.symm ⁻¹' C, g (e.symm y) ∂Measure.map (⇑e) μ = ∫ (x : X) in C, g x ∂μ`. -/
lemma setIntegral_comp_symm_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (g : X → ℝ) (e : X ≃ᵐ Y) (C : Set X) :
    (∫ y in e.symm ⁻¹' C, g (e.symm y) ∂μ.map e) = ∫ x in C, g x ∂μ := by
  rw [e.measurableEmbedding.setIntegral_map]
  have hC : e ⁻¹' (e.symm ⁻¹' C) = C := by ext x; simp only [Set.mem_preimage,e.symm_apply_apply]
  rw [hC]
  simp only [e.symm_apply_apply]
/-- Assume [integrability expressed by `Integrable g μ`](hyp:hg). Then [Composing an integrable function with the inverse measurable equivalence is integrable under the pushed-forward measure](goal).

The conclusion in notation is `Integrable (fun y => g (e.symm y)) (Measure.map (⇑e) μ)`. -/
lemma integrable_comp_symm_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (g : X → ℝ) (e : X ≃ᵐ Y) (hg : Integrable g μ) : Integrable (fun y => g (e.symm y)) (μ.map e) := by
  apply e.measurableEmbedding.integrable_map_iff.mpr
  simpa only [Function.comp_def,e.symm_apply_apply] using hg
/-- [Pullback by the inverse measurable equivalence preserves the essential supremum under the pushed-forward measure](goal). -/
lemma top_norm_comp_symm_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (g : X → ℝ) (e : X ≃ᵐ Y) : eLpNorm (fun y => g (e.symm y)) ⊤ (μ.map e) = eLpNorm g ⊤ μ := by
  rw [e.measurableEmbedding.eLpNorm_map_measure]
  have heq : (fun y => g (e.symm y)) ∘ e = g := by funext x; simp only [Function.comp_apply,e.symm_apply_apply]
  rw [heq]

/-- Assume [the function `μ` with domain and codomain `(s : Fin 2) → Measure (Ω s)`](hyp:μ); [the indexed family of probability laws `P` of type `(s : Fin 2) → ProbabilityMeasure (Ω s)`](hyp:P); [the indexed family of probability laws `Q` of type `(Fin m → Bool) → (s : Fin 2) → ProbabilityMeasure (Ω s)`](hyp:Q); [the function `p` with domain and codomain `(s : Fin 2) → Ω s → ℝ`](hyp:p); [the function `q` with domain and codomain `(Fin m → Bool) → (s : Fin 2) → Ω s → ℝ`](hyp:q); [the function `B` with domain and codomain `(s : Fin 2) → Fin m → Set (Ω s)`](hyp:B); [positivity of `m`](hyp:hm); [the numerical bounds `2 * N ≤ m`](hyp:hsize); [law-by-law density representation (`∀ (s : Fin 2), DensityRepresentative (μ s) (P s) (p s)`)](hyp:hP); [law-by-law density representation (`∀ (a : Fin m → Bool) (s : Fin 2), DensityRepresentative (μ s) (Q a s) (q a s)`)](hyp:hQ); [a measurable disjoint cell partition for each population (`Assumptions.HypercubePartition B`)](hyp:hpartition); [parameter-independent baseline and alternative cell probabilities (`Assumptions.HypercubeCellProbabilities P Q B`)](hyp:hcell); [dependence of each cell density only on its corresponding parameter coordinate (`Assumptions.HypercubeCoordinateLocality q B`)](hyp:hlocal); [prior averaging of each alternative density to its baseline density (`Assumptions.HypercubeCentering μ p q fun x => ⟨(PMF.uniformOfFintype Bool).toMeasure, Case1HellingerComponents.two_population_bound._proof_1⟩`)](hyp:hcenter); [joint measurability of the parameter-indexed density separately for each population (`Assumptions.Bk6 q`)](hyp:hjoint); [the quantified bounds `∀ (s : Fin 2) (i : Fin m) (a : Fin m → Bool), (ENNReal.ofReal ((↑(P s)).real (B s i)))⁻¹ * ∫⁻ (x : Ω s) in B s i, extendedChiSquareIntegrand (p s x) (q a s x) ∂μ s ≤ 1`](hyp:hchi); [the pointwise identities or nonvanishing requirements `∀ (s : Fin 2) (i : Fin m), (↑(P s)).real (B s i) = (↑m)⁻¹`](hyp:hmass). Then [The squared Hellinger distance between the full two-population baseline and the uniform alternative mixture is at most twice exp(1) times sample size squared divided by the number of sign coordinates](goal).

In notation: `ENNReal.ofReal (Causalean.Stat.Minimax.hellingerSqMeasure (independentSamples (fun x => N) fun s => ↑(P s)) ((PMF.uniformOfFintype (Fin m → Bool)).toMeasure.bind fun a => independentSamples (fun x => N) fun s => ↑(Q a s))) ≤ ENNReal.ofReal (2 * Real.exp 1 * ↑N ^ 2 / ↑m)`. -/
lemma two_population_bound {m : ℕ} {Ω : Fin 2 → Type*} [∀ s, MeasurableSpace (Ω s)]
    (μ : ∀ s, Measure (Ω s)) [∀ s, SigmaFinite (μ s)]
    (P : ∀ s, ProbabilityMeasure (Ω s))
    (Q : (Fin m → Bool) → ∀ s, ProbabilityMeasure (Ω s))
    (p : ∀ s, Ω s → ℝ) (q : (Fin m → Bool) → ∀ s, Ω s → ℝ)
    (B : ∀ s, Fin m → Set (Ω s)) (N : ℕ) (hm : 0 < m) (hsize : 2*N ≤ m)
    (hP : ∀ s, DensityRepresentative (μ s) (P s) (p s))
    (hQ : ∀ a s, DensityRepresentative (μ s) (Q a s) (q a s))
    (hpartition : Assumptions.HypercubePartition B)
    (hcell : Assumptions.HypercubeCellProbabilities P Q B)
    (hlocal : Assumptions.HypercubeCoordinateLocality q B)
    (hcenter : Assumptions.HypercubeCentering μ p q (fun _ => ⟨(PMF.uniformOfFintype Bool).toMeasure, by infer_instance⟩))
    (hjoint : Assumptions.Bk6 q)
    (hchi : ∀ s i a, (ENNReal.ofReal ((P s : Measure (Ω s)).real (B s i)))⁻¹ *
      (∫⁻ x in B s i, extendedChiSquareIntegrand (p s x) (q a s x) ∂μ s) ≤ 1)
    (hmass : ∀ s i, (P s : Measure (Ω s)).real (B s i)=(m : ℝ)⁻¹) :
    ENNReal.ofReal (Causalean.Stat.Minimax.hellingerSqMeasure
      (independentSamples (fun _ => N) (fun s => (P s : Measure (Ω s))))
      ((PMF.uniformOfFintype (Fin m → Bool)).toMeasure.bind
        (fun a => independentSamples (fun _ => N) (fun s => (Q a s : Measure (Ω s)))))) ≤
      ENNReal.ofReal (2*Real.exp 1*(N : ℝ)^2/(m : ℝ)) := by
  classical
  let π : Fin m → ProbabilityMeasure Bool := fun _ => ⟨(PMF.uniformOfFintype Bool).toMeasure, by infer_instance⟩
  let params := Definitions.HypercubeSizeParameters μ P Q p q B (fun _ => N) (by decide : 0 < 2) hm
  have hb : params.1 ≤ 1 := by
    apply iSup_le; intro s
    apply iSup_le; intro i
    apply iSup_le; intro a
    simpa only [ENNReal.ofReal_inv_of_pos (hcell s i).1] using hchi s i a
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hpmax : params.2.1=(m : ℝ)⁻¹ := by
    change (⨆ s, ⨆ i, (P s : Measure (Ω s)).real (B s i)) = _
    simp only [hmass,ciSup_const]
  have htotal : params.2.2=2*N := by
    change (∑ _ : Fin 2, N)=2*N
    simp only [Fin.sum_univ_two]
    omega
  have hocc : Assumptions.HypercubeOccupancy params.2.2 params.2.1 params.1 1 := by
    refine ⟨by norm_num,?_⟩
    rw [htotal,hpmax,max_eq_left hb]
    simp only [mul_one,ENNReal.ofReal_one]
    have hcast : ((2*N : ℕ) : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by exact_mod_cast hsize
    calc
      _ ≤ (m : ℝ≥0∞)*(m : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos hmr,ENNReal.ofReal_natCast]
        gcongr
      _ = 1 := ENNReal.mul_inv_cancel (by exact_mod_cast (Nat.ne_of_gt hm)) (by simp)
  have hbound := SemiParamThm μ P Q π p q B (fun _ => N) 1 (by decide) hm hP hQ hpartition hcell hlocal hcenter hjoint
    Case1HellingerComponents.extended_chiSquare_conventions.1 Case1HellingerComponents.extended_chiSquare_conventions.2 hocc
  have hprior : Measure.pi (fun i => (π i : Measure Bool)) = (PMF.uniformOfFintype (Fin m → Bool)).toMeasure :=
    AteHellingerFoundations.uniform_bool_product m
  change ENNReal.ofReal (Causalean.Stat.Minimax.hellingerSqMeasure _ _) ≤ _ at hbound
  simp only [Definitions.HypercubeJointLaws,hprior] at hbound
  change ENNReal.ofReal (Causalean.Stat.Minimax.hellingerSqMeasure _ _) ≤
    ENNReal.ofReal (Real.exp 1/2)*(params.2.2 : ℝ≥0∞)^2*ENNReal.ofReal params.2.1*params.1^2 at hbound
  rw [htotal,hpmax] at hbound
  have hb2 : params.1^2 ≤ (1 : ℝ≥0∞) := by simpa using pow_le_pow_left₀ (by positivity : (0 : ℝ≥0∞) ≤ params.1) hb 2
  refine hbound.trans ?_
  calc
    _ ≤ ENNReal.ofReal (Real.exp 1/2)*((2*N : ℕ) : ℝ≥0∞)^2*ENNReal.ofReal ((m : ℝ)⁻¹)*1 := by gcongr
    _ = ENNReal.ofReal (2*Real.exp 1*(N : ℝ)^2/(m : ℝ)) := by
      rw [mul_one]
      rw [show ((2*N : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2*N : ℕ) : ℝ) by simp]
      rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
      congr 1
      push_cast
      ring
/-- Assume [a family of reference measures indexed by the population](hyp:μ); [a probability-law family indexed by the population](hyp:P); [the parameter-indexed family of population probability laws `Q`](hyp:Q); [a real-valued density family indexed by the population](hyp:p,d); [the population-specific measurable-space projection family `f`](hyp:f); [the cells form the specified complete disjoint measurable paired partition (`Definitions.IsPairedPartition B`)](hyp:hB); [`m` is positive](hyp:hm); [`2` is at most `m`](hyp:hm2); [`2*N` is at most `m`](hyp:hsize); [for every `s`, `(p s)` represents the density of `(P s)` relative to `(μ s)`](hyp:hp); [for every `s`, `(f s)` is measurable](hyp:hf); [for every `s`, `(d s)` is integrable under `(μ s)`](hyp:hd); [for every `s j`, `(∫ x in f s ⁻¹' B j, p s x ∂μ s)` equals `((2*m : ℕ) : ℝ)⁻¹*(∫ x, p s x ∂μ s)`](hyp:hpBalance); [for every `s i`, `(∫ x in f s ⁻¹' B (i,true), d s x ∂μ s)` equals `∫ x in f s ⁻¹' B (i,false), d s x ∂μ s`](hyp:hdBalance); [for every `a s`, `(fun x => p s x+Definitions.GeneralPairedBump m hm B hB a (f s x)*d s x)` represents the density of `(Q a s)` relative to `(μ s)`](hyp:hq); [`b₀` is positive](hyp:hb₀); [for every `s`, for almost every `x ∂μ s`, `b₀` is at most `p s x`](hyp:hpLower); [for every `s`, `eLpNorm (d s) ⊤ (μ s)` is at most `ENNReal.ofReal (b₀/2)`](hyp:hdNorm). Then [The squared Hellinger distance for the two-population paired mixture is bounded by `2 * exp 1 * N ^ 2 / m` after embedding in extended nonnegative reals](goal). -/
lemma paired_two_population_bound {m : ℕ} {Z : Type*} [MeasurableSpace Z]
    {Ω : Fin 2 → Type*} [∀ s, MeasurableSpace (Ω s)]
    (μ : ∀ s, Measure (Ω s)) [∀ s, SigmaFinite (μ s)]
    (P : ∀ s, ProbabilityMeasure (Ω s))
    (Q : (Fin m → Bool) → ∀ s, ProbabilityMeasure (Ω s))
    (p d : ∀ s, Ω s → ℝ) (f : ∀ s, Ω s → Z)
    (B : Fin m × Bool → Set Z) (hB : Definitions.IsPairedPartition B)
    (N : ℕ) (hm : 0 < m) (hm2 : 2 ≤ m) (hsize : 2*N ≤ m)
    (hp : ∀ s, RepresentsDensity (μ s) (P s) (p s))
    (hf : ∀ s, Measurable (f s)) (hd : ∀ s, Integrable (d s) (μ s))
    (hpBalance : ∀ s j, (∫ x in f s ⁻¹' B j, p s x ∂μ s) = ((2*m : ℕ) : ℝ)⁻¹*(∫ x, p s x ∂μ s))
    (hdBalance : ∀ s i, (∫ x in f s ⁻¹' B (i,true), d s x ∂μ s) = ∫ x in f s ⁻¹' B (i,false), d s x ∂μ s)
    (hq : ∀ a s, RepresentsDensity (μ s) (Q a s)
      (fun x => p s x+Definitions.GeneralPairedBump m hm B hB a (f s x)*d s x))
    (b₀ : ℝ) (hb₀ : 0 < b₀) (hpLower : ∀ s, ∀ᵐ x ∂μ s, b₀ ≤ p s x)
    (hdNorm : ∀ s, eLpNorm (d s) ⊤ (μ s) ≤ ENNReal.ofReal (b₀/2)) :
    ENNReal.ofReal (Causalean.Stat.Minimax.hellingerSqMeasure
      (independentSamples (fun _ => N) (fun s => (P s : Measure (Ω s))))
      ((PMF.uniformOfFintype (Fin m → Bool)).toMeasure.bind
        (fun a => independentSamples (fun _ => N) (fun s => (Q a s : Measure (Ω s)))))) ≤
      ENNReal.ofReal (2*Real.exp 1*(N : ℝ)^2/(m : ℝ)) := by
  let ps := fun s x => max 0 (p s x)
  let qs := fun a s x => max 0 (p s x+Definitions.GeneralPairedBump m hm B hB a (f s x)*d s x)
  let C := fun s i => f s ⁻¹' (B (i,false) ∪ B (i,true))
  have h (s : Fin 2) := Case1HellingerComponents.paired_population_payload (μ s) (P s) (fun a => Q a s)
    (p s) (d s) (hp s) hm hm2 B hB (f s) (hf s) (hd s) (hpBalance s) (hdBalance s) (fun a => hq a s)
    b₀ hb₀ (hpLower s) (hdNorm s)
  exact two_population_bound μ P Q ps qs C N hm hsize
    (fun s => (h s).1) (fun a s => (h s).2.1 a) (fun s => (h s).2.2.1)
    (fun s => (h s).2.2.2.1) (fun s => (h s).2.2.2.2.1)
    (fun s => (h s).2.2.2.2.2.1) (fun s => (h s).2.2.2.2.2.2.1)
    (fun s => (h s).2.2.2.2.2.2.2.1) (fun s => (h s).2.2.2.2.2.2.2.2)
set_option linter.style.haveILetI false in
/-- Assume [the cells form the specified complete disjoint measurable paired partition (`Definitions.IsPairedPartition B`)](hyp:hB); [`m` is positive](hyp:hm); [`2` is at most `m`](hyp:hm2); [`2*N` is at most `m`](hyp:hsize); [`p` represents the density of `P` relative to `μ`](hyp:hp); [`r` represents the density of `R` relative to `ν`](hyp:hr); [`f` is measurable](hyp:hf); [`g` is measurable](hyp:hg); [`d` is integrable under `μ`](hyp:hd); [`e` is integrable under `ν`](hyp:he); [for every `j`, `(∫ x in f ⁻¹' B j, p x ∂μ)` equals `((2*m : ℕ) : ℝ)⁻¹*(∫ x, p x ∂μ)`](hyp:hpBalance); [for every `j`, `(∫ x in g ⁻¹' B j, r x ∂ν)` equals `((2*m : ℕ) : ℝ)⁻¹*(∫ x, r x ∂ν)`](hyp:hrBalance); [for every `i`, `(∫ x in f ⁻¹' B (i,true), d x ∂μ)` equals `∫ x in f ⁻¹' B (i,false), d x ∂μ`](hyp:hdBalance); [for every `i`, `(∫ x in g ⁻¹' B (i,true), e x ∂ν)` equals `∫ x in g ⁻¹' B (i,false), e x ∂ν`](hyp:heBalance); [for every `a`, `(fun x => p x+Definitions.GeneralPairedBump m hm B hB a (f x)*d x)` represents the density of `(Q a)` relative to `μ`](hyp:hq); [for every `a`, `(fun x => r x+Definitions.GeneralPairedBump m hm B hB a (g x)*e x)` represents the density of `(T a)` relative to `ν`](hyp:ht); [`b₀` is positive](hyp:hb₀); [for almost every `x ∂μ`, `b₀` is at most `p x`](hyp:hpLower); [for almost every `x ∂ν`, `b₀` is at most `r x`](hyp:hrLower); [`eLpNorm d ⊤ μ` is at most `ENNReal.ofReal (b₀/2)`](hyp:hdNorm); [`eLpNorm e ⊤ ν` is at most `ENNReal.ofReal (b₀/2)`](hyp:heNorm). Then [The squared Hellinger distance from the two-population baseline to the shared-sign mixture is at most `2 * exp 1 * N ^ 2 / m` after embedding in extended nonnegative reals](goal). -/
lemma heterogeneous_paired_bound {m : ℕ} {Z : Type*} [MeasurableSpace Z]
    {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (P : ProbabilityMeasure X) (R : ProbabilityMeasure Y)
    (Q : (Fin m → Bool) → ProbabilityMeasure X) (T : (Fin m → Bool) → ProbabilityMeasure Y)
    (p d : X → ℝ) (r e : Y → ℝ) (f : X → Z) (g : Y → Z)
    (B : Fin m × Bool → Set Z) (hB : Definitions.IsPairedPartition B)
    (N : ℕ) (hm : 0 < m) (hm2 : 2 ≤ m) (hsize : 2*N ≤ m)
    (hp : RepresentsDensity μ P p) (hr : RepresentsDensity ν R r)
    (hf : Measurable f) (hg : Measurable g) (hd : Integrable d μ) (he : Integrable e ν)
    (hpBalance : ∀ j, (∫ x in f ⁻¹' B j, p x ∂μ) = ((2*m : ℕ) : ℝ)⁻¹*(∫ x, p x ∂μ))
    (hrBalance : ∀ j, (∫ x in g ⁻¹' B j, r x ∂ν) = ((2*m : ℕ) : ℝ)⁻¹*(∫ x, r x ∂ν))
    (hdBalance : ∀ i, (∫ x in f ⁻¹' B (i,true), d x ∂μ) = ∫ x in f ⁻¹' B (i,false), d x ∂μ)
    (heBalance : ∀ i, (∫ x in g ⁻¹' B (i,true), e x ∂ν) = ∫ x in g ⁻¹' B (i,false), e x ∂ν)
    (hq : ∀ a, RepresentsDensity μ (Q a) (fun x => p x+Definitions.GeneralPairedBump m hm B hB a (f x)*d x))
    (ht : ∀ a, RepresentsDensity ν (T a) (fun x => r x+Definitions.GeneralPairedBump m hm B hB a (g x)*e x))
    (b₀ : ℝ) (hb₀ : 0 < b₀) (hpLower : ∀ᵐ x ∂μ, b₀ ≤ p x) (hrLower : ∀ᵐ x ∂ν, b₀ ≤ r x)
    (hdNorm : eLpNorm d ⊤ μ ≤ ENNReal.ofReal (b₀/2))
    (heNorm : eLpNorm e ⊤ ν ≤ ENNReal.ofReal (b₀/2)) :
    ENNReal.ofReal (Causalean.Stat.Minimax.hellingerSqMeasure
      ((Measure.pi (fun _ : Fin N => (P : Measure X))).prod (Measure.pi (fun _ : Fin N => (R : Measure Y))))
      ((PMF.uniformOfFintype (Fin m → Bool)).toMeasure.bind (fun a =>
        (Measure.pi (fun _ : Fin N => (Q a : Measure X))).prod (Measure.pi (fun _ : Fin N => (T a : Measure Y)))))) ≤
      ENNReal.ofReal (2*Real.exp 1*(N : ℝ)^2/(m : ℝ)) := by
  classical
  let ex : X ≃ᵐ ULift.{v} X := MeasurableEquiv.ulift.symm
  let ey : Y ≃ᵐ ULift.{u} Y := MeasurableEquiv.ulift.symm
  let μs : ∀ s, Measure (Case1HellingerComponents.PopulationCarrier X Y s) :=
    Fin.cases (μ.map ex) (fun _ => ν.map ey)
  let ps : ∀ s, Case1HellingerComponents.PopulationCarrier X Y s → ℝ :=
    Fin.cases (fun x : ULift.{v} X => p x.down) (fun _ => fun y : ULift.{u} Y => r y.down)
  let ds : ∀ s, Case1HellingerComponents.PopulationCarrier X Y s → ℝ :=
    Fin.cases (fun x : ULift.{v} X => d x.down) (fun _ => fun y : ULift.{u} Y => e y.down)
  let fs : ∀ s, Case1HellingerComponents.PopulationCarrier X Y s → Z :=
    Fin.cases (fun x : ULift.{v} X => f x.down) (fun _ => fun y : ULift.{u} Y => g y.down)
  haveI hσx : SigmaFinite (μ.map ex) := ex.measurableEmbedding.sigmaFinite_map
  haveI hσy : SigmaFinite (ν.map ey) := ey.measurableEmbedding.sigmaFinite_map
  haveI hσs : ∀ s, SigmaFinite (μs s) := by intro s; exact Fin.cases hσx (fun _ => hσy) s
  have hps : ∀ s, RepresentsDensity (μs s) (Case1HellingerComponents.populationLaws P R s) (ps s) := by
    intro s; fin_cases s
    · exact Case1HellingerComponents.raw_density_map_equiv μ P p hp ex
    · exact Case1HellingerComponents.raw_density_map_equiv ν R r hr ey
  have hfs : ∀ s, Measurable (fs s) := by
    intro s; fin_cases s
    · exact hf.comp measurable_down
    · exact hg.comp measurable_down
  have hds : ∀ s, Integrable (ds s) (μs s) := by
    intro s; fin_cases s
    · exact Case1HellingerComponents.integrable_comp_symm_map μ d ex hd
    · exact Case1HellingerComponents.integrable_comp_symm_map ν e ey he
  have hpBs : ∀ s j, (∫ x in fs s ⁻¹' B j, ps s x ∂μs s) = ((2*m : ℕ) : ℝ)⁻¹*(∫ x, ps s x ∂μs s) := by
    intro s j; fin_cases s
    · change (∫ x in ex.symm ⁻¹' (f ⁻¹' B j), p (ex.symm x) ∂μ.map ex) = ((2*m : ℕ) : ℝ)⁻¹*(∫ x, p (ex.symm x) ∂μ.map ex)
      rw [Case1HellingerComponents.setIntegral_comp_symm_map,Case1HellingerComponents.integral_comp_symm_map]
      exact hpBalance j
    · change (∫ x in ey.symm ⁻¹' (g ⁻¹' B j), r (ey.symm x) ∂ν.map ey) = ((2*m : ℕ) : ℝ)⁻¹*(∫ x, r (ey.symm x) ∂ν.map ey)
      rw [Case1HellingerComponents.setIntegral_comp_symm_map,Case1HellingerComponents.integral_comp_symm_map]
      exact hrBalance j
  have hdBs : ∀ s i, (∫ x in fs s ⁻¹' B (i,true), ds s x ∂μs s) = ∫ x in fs s ⁻¹' B (i,false), ds s x ∂μs s := by
    intro s i; fin_cases s
    · change (∫ x in ex.symm ⁻¹' (f ⁻¹' B (i,true)), d (ex.symm x) ∂μ.map ex) = ∫ x in ex.symm ⁻¹' (f ⁻¹' B (i,false)), d (ex.symm x) ∂μ.map ex
      rw [Case1HellingerComponents.setIntegral_comp_symm_map,Case1HellingerComponents.setIntegral_comp_symm_map]
      exact hdBalance i
    · change (∫ x in ey.symm ⁻¹' (g ⁻¹' B (i,true)), e (ey.symm x) ∂ν.map ey) = ∫ x in ey.symm ⁻¹' (g ⁻¹' B (i,false)), e (ey.symm x) ∂ν.map ey
      rw [Case1HellingerComponents.setIntegral_comp_symm_map,Case1HellingerComponents.setIntegral_comp_symm_map]
      exact heBalance i
  have hqs : ∀ a s, RepresentsDensity (μs s) (Case1HellingerComponents.populationLaws (Q a) (T a) s)
      (fun x => ps s x+Definitions.GeneralPairedBump m hm B hB a (fs s x)*ds s x) := by
    intro a s; fin_cases s
    · exact Case1HellingerComponents.raw_density_map_equiv μ (Q a) _ (hq a) ex
    · exact Case1HellingerComponents.raw_density_map_equiv ν (T a) _ (ht a) ey
  have hls : ∀ s, ∀ᵐ x ∂μs s, b₀ ≤ ps s x := by
    intro s; fin_cases s
    · change ∀ᵐ x ∂μ.map ex, b₀ ≤ p (ex.symm x)
      exact ex.measurableEmbedding.ae_map_iff.mpr (by simpa only [ex.symm_apply_apply] using hpLower)
    · change ∀ᵐ x ∂ν.map ey, b₀ ≤ r (ey.symm x)
      exact ey.measurableEmbedding.ae_map_iff.mpr (by simpa only [ey.symm_apply_apply] using hrLower)
  have hns : ∀ s, eLpNorm (ds s) ⊤ (μs s) ≤ ENNReal.ofReal (b₀/2) := by
    intro s; fin_cases s
    · exact (Case1HellingerComponents.top_norm_comp_symm_map μ d ex).le.trans hdNorm
    · exact (Case1HellingerComponents.top_norm_comp_symm_map ν e ey).le.trans heNorm
  have hbound := paired_two_population_bound μs (Case1HellingerComponents.populationLaws P R)
    (fun a => Case1HellingerComponents.populationLaws (Q a) (T a)) ps ds fs B hB N hm hm2 hsize
    hps hfs hds hpBs hdBs hqs b₀ hb₀ hls hns
  have htransport := Case1HellingerComponents.population_shared_mixture_hellinger P R Q T
    ⟨(PMF.uniformOfFintype (Fin m → Bool)).toMeasure,by infer_instance⟩ N
  simp only [ProbabilityMeasure.coe_mk] at htransport
  rw [htransport] at hbound
  exact hbound

end Papers.GeneralFunctional.Case1HellingerComponents
