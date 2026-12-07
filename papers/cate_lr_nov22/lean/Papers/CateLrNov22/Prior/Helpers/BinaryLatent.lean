module
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.CateLrNov22.Prior.Helpers.Experiments
public import Causalean.Mathlib.Probability.Kernel.ProductCondDistrib
public import Causalean.Mathlib.Probability.Independence.Conditional.CondExp

/-! Independent conditional Bernoulli treatment and potential outcomes. -/

@[expose] public section

namespace Papers.CateLrNov22.Prior.BinaryLatent
open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
noncomputable section
variable {X : Type*} [MeasurableSpace X]

/-- The [numeric encoding](goal) of a [Boolean value](hyp:b) is one for true and zero for false. -/
def binaryCode (b : Bool) : ℝ := if b then 1 else 0

/-- The [latent sample space](goal) consists of a covariate in the [covariate space](hyp:X),
a Boolean treatment, and two Boolean potential outcomes, ordered treated then untreated. -/
abbrev Latent (X : Type*) := X × (Bool × (Bool × Bool))

/-- The [treatment indicator](goal) extracts the Boolean treatment from a [latent observation](hyp:z). -/
def treatment (z : Latent X) : Bool := z.2.1

/-- The [potential outcome](goal) for a [treatment status](hyp:a) in a
[latent observation](hyp:z) is the numeric encoding of the corresponding Boolean potential outcome. -/
def potential (a : Bool) (z : Latent X) : ℝ :=
  binaryCode (if a then z.2.2.1 else z.2.2.2)

/-- The [Boolean observed pair](goal) from a [treatment and two potential outcomes](hyp:z)
retains treatment and selects the treated potential outcome when treated, or the untreated one otherwise. -/
def factualBool (z : Bool × (Bool × Bool)) : Bool × Bool :=
  (z.1, if z.1 then z.2.1 else z.2.2)

/-- The [observed outcome](goal) of a [latent observation](hyp:z) is its treated potential
outcome when treated and its untreated potential outcome otherwise. -/
def factual (z : Latent X) : ℝ :=
  if treatment z then potential true z else potential false z

/-- The [treatment indicator is a measurable function of the latent observation](goal). -/
@[fun_prop] theorem measurable_treatment : Measurable (treatment (X := X)) := by
  unfold treatment
  fun_prop

/-- For either treatment status, the [potential outcome is a measurable function of the latent observation](goal). -/
@[fun_prop] theorem measurable_potential (a : Bool) : Measurable (potential (X := X) a) := by
  cases a <;> exact (measurable_of_finite binaryCode).comp (by fun_prop)

/-- The [observed outcome is a measurable function of the latent observation](goal). -/
@[fun_prop] theorem measurable_factual : Measurable (factual (X := X)) := by
  have h : factual (X := X) = binaryCode ∘ (fun z => (factualBool z.2).2) := by
    funext z
    cases h : z.2.1 <;> simp [factual, treatment, potential, factualBool, h]
  rw [h]
  exact (measurable_of_finite binaryCode).comp
    (measurable_snd.comp ((measurable_of_finite factualBool).comp measurable_snd))

omit [MeasurableSpace X] in
/-- For any treatment status and latent observation, the [potential outcome lies between zero and one, inclusive](goal). -/
theorem potential_bounds (a : Bool) (z : Latent X) :
    0 ≤ potential a z ∧ potential a z ≤ 1 := by
  unfold potential binaryCode
  split_ifs <;> norm_num

/-- Given a [covariate-dependent success probability](hyp:p) that [is measurable](hyp:hp),
the [Bernoulli conditional distribution](goal) assigns that probability to true and its complement to false. -/
def bernoulliKernel (p : X → unitInterval) (hp : Measurable p) : Kernel X Bool where
  toFun x := bernoulliMeasure true false (p x)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    classical
    simp_rw [bernoulliMeasure_apply _ hS]
    split_ifs <;> fun_prop

/-- For a [covariate-dependent success probability](hyp:p) that [is measurable](hyp:hp),
the [Bernoulli conditional distribution has total mass one at every covariate value](goal). -/
instance bernoulliKernel_isMarkov (p : X → unitInterval) (hp : Measurable p) :
    IsMarkovKernel (bernoulliKernel p hp) := by
  refine ⟨fun x => ?_⟩
  change IsProbabilityMeasure (bernoulliMeasure true false (p x))
  infer_instance

/-- Given a [propensity function](hyp:m) and [potential-outcome success probabilities for both treatment statuses](hyp:g),
with [measurable propensity](hyp:hm) and [measurable success probabilities for each status](hyp:hg),
the [conditional latent distribution](goal) draws treatment and both potential outcomes independently
as Bernoulli variables with those probabilities. -/
def latentKernel (m : X → unitInterval) (g : Bool → X → unitInterval)
    (hm : Measurable m) (hg : ∀ a, Measurable (g a)) : Kernel X (Bool × (Bool × Bool)) :=
  (bernoulliKernel m hm).prod
    ((bernoulliKernel (g true) (hg true)).prod (bernoulliKernel (g false) (hg false)))

/-- For a [propensity function](hyp:m) and [potential-outcome success probabilities](hyp:g),
with [measurable propensity](hyp:hm) and [measurable success probabilities for both statuses](hyp:hg),
the [conditional latent distribution has total mass one at every covariate value](goal). -/
instance latentKernel_isMarkov (m : X → unitInterval) (g : Bool → X → unitInterval)
    (hm : Measurable m) (hg : ∀ a, Measurable (g a)) :
    IsMarkovKernel (latentKernel m g hm hg) := by unfold latentKernel; infer_instance

/-- Given a [covariate measure](hyp:μ), a [propensity function](hyp:m), and
[potential-outcome success probabilities](hyp:g), with [measurable propensity](hyp:hm) and
[measurable success probabilities for each status](hyp:hg), the [joint latent law](goal)
combines the covariate measure with conditionally independent Bernoulli treatment and potential outcomes. -/
def latentLaw (μ : Measure X) (m : X → unitInterval) (g : Bool → X → unitInterval)
    (hm : Measurable m) (hg : ∀ a, Measurable (g a)) : Measure (Latent X) :=
  μ ⊗ₘ latentKernel m g hm hg

/-- For a [covariate probability measure](hyp:μ), a [propensity function](hyp:m), and
[potential-outcome success probabilities](hyp:g), with [measurable propensity](hyp:hm) and
[measurable success probabilities for each status](hyp:hg), the [joint latent law is a probability measure](goal). -/
instance latentLaw_isProbability (μ : Measure X) [IsProbabilityMeasure μ]
    (m : X → unitInterval) (g : Bool → X → unitInterval)
    (hm : Measurable m) (hg : ∀ a, Measurable (g a)) :
    IsProbabilityMeasure (latentLaw μ m g hm hg) := by unfold latentLaw; infer_instance

/-- If [the propensity is measurable](hyp:hm) and [both potential-outcome success probabilities are measurable](hyp:hg),
the [covariate marginal of the joint latent law equals the original covariate probability measure](goal). -/
theorem latentLaw_covariate (μ : Measure X) [IsProbabilityMeasure μ]
    (m : X → unitInterval) (g : Bool → X → unitInterval)
    (hm : Measurable m) (hg : ∀ a, Measurable (g a)) :
    (latentLaw μ m g hm hg).map Prod.fst = μ := Measure.fst_compProd _ _

/-- If [the propensity is measurable](hyp:hm) and [both potential-outcome success probabilities are measurable](hyp:hg),
the [conditional distribution of treatment given covariates is Bernoulli with the propensity as its success probability,
for almost every covariate value](goal). -/
theorem treatment_condDistrib (μ : Measure X) [IsProbabilityMeasure μ]
    (m : X → unitInterval) (g : Bool → X → unitInterval)
    (hm : Measurable m) (hg : ∀ a, Measurable (g a)) :
    condDistrib treatment Prod.fst (latentLaw μ m g hm hg) =ᵐ[μ] bernoulliKernel m hm :=
  Causalean.Mathlib.ProbabilityTheory.ProductCondDistrib.condDistrib_fst_of_compProd_prod _ _

/-- If [the propensity is measurable](hyp:hm) and [both potential-outcome success probabilities are measurable](hyp:hg),
the [conditional distribution of the Boolean treated and untreated potential outcomes given covariates
is the product of their Bernoulli distributions, for almost every covariate value](goal). -/
theorem potentialPair_condDistrib (μ : Measure X) [IsProbabilityMeasure μ]
    (m : X → unitInterval) (g : Bool → X → unitInterval)
    (hm : Measurable m) (hg : ∀ a, Measurable (g a)) :
    condDistrib (fun z : Latent X => z.2.2) Prod.fst (latentLaw μ m g hm hg) =ᵐ[μ]
      (bernoulliKernel (g true) (hg true)).prod (bernoulliKernel (g false) (hg false)) :=
  Causalean.Mathlib.ProbabilityTheory.ProductCondDistrib.condDistrib_snd_of_compProd_prod _ _

/-- If [the propensity is measurable](hyp:hm) and [both potential-outcome success probabilities are measurable](hyp:hg),
the [conditional distribution of the potential outcome for either treatment status given covariates
assigns its success probability to one and the complement to zero, for almost every covariate value](goal). -/
theorem potential_condDistrib (μ : Measure X) [IsProbabilityMeasure μ]
    (m : X → unitInterval) (g : Bool → X → unitInterval)
    (hm : Measurable m) (hg : ∀ a, Measurable (g a)) (a : Bool) :
    condDistrib (potential a) Prod.fst (latentLaw μ m g hm hg) =ᵐ[μ]
      fun x => bernoulliMeasure (1 : ℝ) 0 (g a x) := by
  let f : Bool × Bool → ℝ := fun p => binaryCode (if a then p.1 else p.2)
  have hf : Measurable f := measurable_of_finite _
  have hc := condDistrib_comp (mβ := inferInstance) (μ := latentLaw μ m g hm hg) Prod.fst
    (show AEMeasurable (fun z : Latent X => z.2.2) (latentLaw μ m g hm hg) from
      (by fun_prop)) hf
  rw [latentLaw_covariate] at hc
  filter_upwards [hc, potentialPair_condDistrib μ m g hm hg] with x hx hpair
  change condDistrib (f ∘ fun z : Latent X => z.2.2) Prod.fst
    (latentLaw μ m g hm hg) x = _
  rw [hx, Kernel.map_apply _ hf, hpair, Kernel.prod_apply]
  cases a
  · change ((bernoulliMeasure true false (g true x)).prod
      (bernoulliMeasure true false (g false x))).map (binaryCode ∘ Prod.snd) = _
    rw [← Measure.map_map (measurable_of_finite binaryCode) measurable_snd]
    simp [map_bernoulliMeasure, binaryCode]
  · change ((bernoulliMeasure true false (g true x)).prod
      (bernoulliMeasure true false (g false x))).map (binaryCode ∘ Prod.fst) = _
    rw [← Measure.map_map (measurable_of_finite binaryCode) measurable_fst]
    simp [map_bernoulliMeasure, binaryCode]

/-- If [the propensity is measurable](hyp:hm) and [both potential-outcome success probabilities are measurable](hyp:hg),
the [potential outcome for either treatment status is integrable under the joint latent law](goal). -/
theorem integrable_potential (μ : Measure X) [IsProbabilityMeasure μ]
    (m : X → unitInterval) (g : Bool → X → unitInterval)
    (hm : Measurable m) (hg : ∀ a, Measurable (g a)) (a : Bool) :
    Integrable (potential a) (latentLaw μ m g hm hg) := by
  apply (integrable_const (1 : ℝ)).mono' (measurable_potential a).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun z => by
    unfold potential binaryCode
    split_ifs <;> norm_num)

/-- If [the propensity is measurable](hyp:hm) and [both potential-outcome success probabilities are measurable](hyp:hg),
the [conditional mean of either potential outcome given covariates equals its specified success probability
almost surely under the joint latent law](goal). -/
theorem potential_condExp (μ : Measure X) [IsProbabilityMeasure μ]
    (m : X → unitInterval) (g : Bool → X → unitInterval)
    (hm : Measurable m) (hg : ∀ a, Measurable (g a)) (a : Bool) :
    (latentLaw μ m g hm hg)[potential a | (inferInstance : MeasurableSpace X).comap Prod.fst]
      =ᵐ[latentLaw μ m g hm hg] fun z => (g a z.1 : ℝ) := by
  have hd := potential_condDistrib μ m g hm hg a
  have hdmap : ∀ᵐ x ∂(latentLaw μ m g hm hg).map Prod.fst,
      condDistrib (potential a) Prod.fst (latentLaw μ m g hm hg) x =
        bernoulliMeasure (1 : ℝ) 0 (g a x) := by
    rw [latentLaw_covariate]
    exact hd
  have hd' := ae_of_ae_map measurable_fst.aemeasurable hdmap
  have he := condExp_ae_eq_integral_condDistrib' measurable_fst
    (integrable_potential μ m g hm hg a)
  filter_upwards [he, hd'] with z hz hd
  rw [hz, hd, integral_bernoulliMeasure]
  simp

/-- On a standard Borel covariate space, if [the propensity is measurable](hyp:hm) and
[both potential-outcome success probabilities are measurable](hyp:hg), then
[treatment is conditionally independent of the pair of Boolean potential outcomes given covariates
under the joint latent law](goal). -/
theorem treatment_pair_condIndep [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (m : X → unitInterval) (g : Bool → X → unitInterval)
    (hm : Measurable m) (hg : ∀ a, Measurable (g a)) :
    treatment ⟂ᵢ[Prod.fst, measurable_fst; latentLaw μ m g hm hg]
      (fun z : Latent X => z.2.2) := by
  apply (condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib
    measurable_treatment (by fun_prop) measurable_fst).2
  rw [latentLaw_covariate, ← Measure.compProd_eq_comp_prod]
  have hprod :
      (condDistrib treatment Prod.fst (latentLaw μ m g hm hg)).prod
        (condDistrib (fun z : Latent X => z.2.2) Prod.fst (latentLaw μ m g hm hg))
        =ᵐ[μ] latentKernel m g hm hg := by
    filter_upwards [treatment_condDistrib μ m g hm hg,
      potentialPair_condDistrib μ m g hm hg] with x hx hy
    simp only [Kernel.prod_apply, hx, hy, latentKernel]
  rw [Measure.compProd_congr hprod]
  exact Measure.map_id

/-- On a standard Borel covariate space, if [the propensity is measurable](hyp:hm) and
[both potential-outcome success probabilities are measurable](hyp:hg), then
[the pair of numeric potential outcomes is conditionally independent of treatment given covariates
under the joint latent law](goal). -/
theorem potential_pair_treatment_condIndep [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (m : X → unitInterval) (g : Bool → X → unitInterval)
    (hm : Measurable m) (hg : ∀ a, Measurable (g a)) :
    (fun z => (potential true z, potential false z))
      ⟂ᵢ[Prod.fst, measurable_fst; latentLaw μ m g hm hg] treatment := by
  exact ((treatment_pair_condIndep μ m g hm hg).comp measurable_id
    (measurable_of_finite (fun p : Bool × Bool => (binaryCode p.1, binaryCode p.2)))).symm


/-- A Boolean Bernoulli variable [has probability equal to its success probability at true
and one minus that probability at false](goal). -/
theorem bernoulli_cell (p : unitInterval) (b : Bool) :
    bernoulliMeasure true false p {b} = ENNReal.ofReal (if b then (p : ℝ) else 1 - p) := by
  cases b
  · rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton _) (by simp) (by simp),
      ← ENNReal.ofReal_coe_nnreal]
    simp
  · rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton _) (by simp) (by simp),
      ← ENNReal.ofReal_coe_nnreal]
    simp

/-- With independent Bernoulli treatment and potential outcomes, the [probability of any observed
treatment-outcome pair equals the probability of its treatment status times the probability of its
outcome under that status](goal). -/
theorem factualBool_cell (m p q : unitInterval) (a y : Bool) :
    ((bernoulliMeasure true false m).prod
      ((bernoulliMeasure true false p).prod (bernoulliMeasure true false q))).map factualBool
        {(a, y)} =
      ENNReal.ofReal (if a then (m : ℝ) else 1 - m) *
      ENNReal.ofReal (if y then (if a then (p : ℝ) else q)
        else 1 - (if a then (p : ℝ) else q)) := by
  rw [Measure.map_apply (measurable_of_finite factualBool) (measurableSet_singleton _)]
  cases a
  · have hpre : factualBool ⁻¹' {(false, y)} = {false} ×ˢ (Set.univ ×ˢ {y}) := by
      ext z
      rcases z with ⟨a, b, c⟩
      cases a <;> simp [factualBool]
    rw [hpre, Measure.prod_prod, Measure.prod_prod]
    simp only [measure_univ, one_mul, bernoulli_cell, if_false, Bool.false_eq_true]
  · have hpre : factualBool ⁻¹' {(true, y)} = {true} ×ˢ ({y} ×ˢ Set.univ) := by
      ext z
      rcases z with ⟨a, b, c⟩
      cases a <;> simp [factualBool]
    rw [hpre, Measure.prod_prod, Measure.prod_prod]
    simp only [measure_univ, mul_one, bernoulli_cell, if_true]

/-- The [mean of the numeric zero-one encoding of a Boolean Bernoulli variable equals its success probability](goal). -/
theorem bernoulli_code_mean (p : unitInterval) :
    ∫ b, binaryCode b ∂bernoulliMeasure true false p = (p : ℝ) := by
  rw [integral_bernoulliMeasure]
  simp [binaryCode]


/-- If [the propensity is measurable](hyp:hm) and [both potential-outcome success probabilities are measurable](hyp:hg),
the [conditional mean of the numeric treatment indicator given covariates equals the propensity
almost surely under the joint latent law](goal). -/
lemma treatment_condExp (μ : Measure X) [IsProbabilityMeasure μ]
    (m : X → unitInterval) (g : Bool → X → unitInterval)
    (hm : Measurable m) (hg : ∀ a, Measurable (g a)) :
    (latentLaw μ m g hm hg)[fun z => binaryCode (treatment z) |
      MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[latentLaw μ m g hm hg]
        fun z => (m z.1 : ℝ) := by
  have hd : ∀ᵐ x ∂(latentLaw μ m g hm hg).map Prod.fst,
      condDistrib treatment Prod.fst (latentLaw μ m g hm hg) x = bernoulliKernel m hm x := by
    rw [latentLaw_covariate]
    exact treatment_condDistrib μ m g hm hg
  have hi : Integrable (fun z => binaryCode (treatment z)) (latentLaw μ m g hm hg) := by
    apply Integrable.of_bound
      ((measurable_of_finite binaryCode).comp measurable_treatment).aestronglyMeasurable 1
    filter_upwards [] with z
    cases h : treatment z <;> simp [binaryCode, h]
  have he := condExp_ae_eq_integral_condDistrib (μ := latentLaw μ m g hm hg)
    measurable_fst measurable_treatment.aemeasurable
    (f := binaryCode) (measurable_of_finite binaryCode).stronglyMeasurable hi
  filter_upwards [he, ae_of_ae_map measurable_fst.aemeasurable hd] with z hz hdz
  rw [hz, hdz]
  exact bernoulli_code_mean _

/-- On a standard Borel covariate space, if [the propensity is measurable](hyp:hm) and
[both potential-outcome success probabilities are measurable](hyp:hg), then
[the conditional mean of either potential outcome given treatment and covariates equals its specified
success probability almost surely under the joint latent law](goal). -/
lemma potential_condExp_treatment [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (m : X → unitInterval) (g : Bool → X → unitInterval)
    (hm : Measurable m) (hg : ∀ a, Measurable (g a)) (a : Bool) :
    (latentLaw μ m g hm hg)[potential a |
      MeasurableSpace.comap (fun z => (treatment z,z.1))
        (inferInstance : MeasurableSpace (Bool × X))]
      =ᵐ[latentLaw μ m g hm hg] fun z => (g a z.1 : ℝ) := by
  have hci' : CondIndepFun
      (MeasurableSpace.comap (Prod.fst : Latent X → X) inferInstance)
      measurable_fst.comap_le (potential a) treatment (latentLaw μ m g hm hg) := by
    cases a
    · exact (potential_pair_treatment_condIndep μ m g hm hg).comp measurable_snd measurable_id
    · exact (potential_pair_treatment_condIndep μ m g hm hg).comp measurable_fst measurable_id
  have hh :=
    Causalean.Mathlib.Probability.Independence.Conditional.condExp_sup_comap_eq_of_condIndep
    measurable_fst.comap_le measurable_treatment (measurable_potential a) hci'
    measurable_id (integrable_potential μ m g hm hg a)
  change (latentLaw μ m g hm hg)[potential a |
    (inferInstance : MeasurableSpace Bool).prod (inferInstance : MeasurableSpace X) |>.comap
      (fun z : Latent X => (treatment z,z.1))] =ᵐ[latentLaw μ m g hm hg] _
  rw [MeasurableSpace.comap_prodMk, sup_comm]
  exact hh.trans (potential_condExp μ m g hm hg a)

/-- On a standard Borel covariate space, if [the propensity is measurable](hyp:hm) and
[both potential-outcome success probabilities are measurable](hyp:hg), then
[the conditional mean of the observed outcome given treatment and covariates equals the success
probability for the observed treatment status almost surely under the joint latent law](goal). -/
lemma factual_condExp [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (m : X → unitInterval) (g : Bool → X → unitInterval)
    (hm : Measurable m) (hg : ∀ a, Measurable (g a)) :
    (latentLaw μ m g hm hg)[factual |
      MeasurableSpace.comap (fun z => (treatment z,z.1))
        (inferInstance : MeasurableSpace (Bool × X))]
      =ᵐ[latentLaw μ m g hm hg] fun z => (g (treatment z) z.1 : ℝ) := by
  classical
  let A : Set (Latent X) := {z | treatment z = true}
  have hA : MeasurableSet[MeasurableSpace.comap
      (fun z : Latent X => (treatment z,z.1)) (inferInstance : MeasurableSpace (Bool × X))] A :=
    (measurable_fst.comp (comap_measurable _)) (measurableSet_singleton true)
  have hAambient : MeasurableSet A := measurable_treatment (measurableSet_singleton true)
  have heq : factual (X := X) = A.indicator (potential true) + Aᶜ.indicator (potential false) := by
    funext z
    cases h : treatment z <;> simp [factual, A, h]
  rw [heq]
  have hh := condExp_add
    ((integrable_potential μ m g hm hg true).indicator hAambient)
    ((integrable_potential μ m g hm hg false).indicator hAambient.compl)
    (MeasurableSpace.comap (fun z : Latent X => (treatment z,z.1)) inferInstance)
  filter_upwards [hh, condExp_indicator (integrable_potential μ m g hm hg true) hA,
    condExp_indicator (integrable_potential μ m g hm hg false) hA.compl,
    potential_condExp_treatment μ m g hm hg true,
    potential_condExp_treatment μ m g hm hg false] with z hz h1 h0 hp1 hp0
  rw [hz, Pi.add_apply, h1, h0]
  cases h : treatment z <;> simp [A, h, hp1, hp0]

end
end Papers.CateLrNov22.Prior.BinaryLatent
