module
public import Papers.CateLrNov22.Prior.Helpers.BinaryLatent
public import Papers.CateLrNov22.Prior.Helpers.CollisionObservation
public import Papers.CateLrNov22.Prior.Helpers.Observation

/-! Exact observable law and event factorization of the binary latent experiment. -/

public section

namespace Papers.CateLrNov22.Prior.BinaryLatent
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
variable {X : Type*} [MeasurableSpace X]

/-- If [the propensity is measurable](hyp:hm) and [both potential-outcome success probabilities are measurable](hyp:hg),
the [joint distribution of covariates, treatment, and the observed outcome under the latent construction
equals the observation law specified by those propensity and outcome-regression functions](goal). -/
lemma latent_observationLaw (μ : Measure X) [IsProbabilityMeasure μ]
    (m : X → unitInterval) (g : Bool → X → unitInterval)
    (hm : Measurable m) (hg : ∀ a, Measurable (g a)) :
    (latentLaw μ m g hm hg).map (fun z => (z.1,treatment z,factual z)) =
      observationLaw μ (fun x => (m x : ℝ), fun a x => (g a x : ℝ)) := by
  let pair : Candidate X := (fun x => (m x : ℝ), fun a x => (g a x : ℝ))
  have hpair : measurablePair pair :=
    ⟨by dsimp [pair]; fun_prop, fun a => by dsimp [pair]; fun_prop⟩
  have hclip (p : unitInterval) : clipProbability p = p := by
    simp only [clipProbability, max_eq_left p.property.1, min_eq_left p.property.2]
  have hkernel : (latentKernel m g hm hg).map factualBool = binaryKernel pair hpair := by
    ext x : 1
    rw [Kernel.map_apply _ (measurable_of_finite factualBool)]
    apply Measure.ext_of_singleton
    rintro ⟨a,y⟩
    rw [latentKernel, Kernel.prod_apply, Kernel.prod_apply]
    change (((bernoulliMeasure true false (m x)).prod
      ((bernoulliMeasure true false (g true x)).prod
        (bernoulliMeasure true false (g false x)))).map factualBool) {(a,y)} =
          binaryMeasure pair x {(a,y)}
    rw [factualBool_cell]
    simp only [binaryMeasure, Measure.finsetSum_apply, Measure.smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _), smul_eq_mul]
    cases a <;> cases y <;>
      simp [binaryMass, pair, bitMass, hclip,
        ← ENNReal.ofReal_mul (m x).property.1,
        ← ENNReal.ofReal_mul (sub_nonneg.mpr (m x).property.2)]
  have hencode : (fun z : Latent X => (z.1,treatment z,factual z)) =
      binaryObservationEncode ∘ Prod.map id factualBool := by
    funext z
    cases h : treatment z <;>
      simp [binaryObservationEncode, factualBool, factual, potential, binaryCode,
        treatment] at h ⊢ <;>
      simp_all
  rw [hencode, ← Measure.map_map binaryObservationEncode_measurable (by fun_prop)]
  change ((μ ⊗ₘ latentKernel m g hm hg).map (Prod.map id factualBool)).map _ = _
  rw [← Measure.compProd_map (measurable_of_finite factualBool), hkernel,
    ← observationLaw_eq_binary_map μ pair hpair]

/-- On a standard Borel covariate space, if [the propensity is measurable](hyp:hm) and
[both potential-outcome success probabilities are measurable](hyp:hg), then
[the conditional mean of the product of any measurable potential-outcome event indicator and
treatment event indicator, given covariates, equals the product of their conditional means
almost surely under the joint latent law](goal). -/
lemma latent_conditionalFactorization [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (m : X → unitInterval) (g : Bool → X → unitInterval)
    (hm : Measurable m) (hg : ∀ a, Measurable (g a)) :
    conditionalIndicatorFactorization (latentLaw μ m g hm hg) Prod.fst treatment
      (potential false) (potential true) := by
  classical
  intro A hA B hB
  have hci := (condIndepFun_iff_condExp_inter_preimage_eq_mul
    ((measurable_potential true).prodMk (measurable_potential false))
    measurable_treatment).1 (potential_pair_treatment_condIndep μ m g hm hg) A B hA hB
  have hi : ((fun z => (potential true z, potential false z)) ⁻¹' A ∩ treatment ⁻¹' B).indicator
      (fun _ : Latent X => (1 : ℝ)) =
      (fun z => A.indicator (fun _ => (1 : ℝ)) (potential true z, potential false z) *
        B.indicator (fun _ => (1 : ℝ)) (treatment z)) := by
    funext z
    simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_preimage]
    split_ifs <;> simp_all
  have hsEq : ((fun z => (potential true z, potential false z)) ⁻¹' A).indicator
      (fun _ : Latent X => (1 : ℝ)) =
      (fun z => A.indicator (fun _ => (1 : ℝ)) (potential true z, potential false z)) := by
    funext z
    simp [Set.indicator_apply]
  have htEq : (treatment ⁻¹' B).indicator (fun _ : Latent X => (1 : ℝ)) =
      (fun z => B.indicator (fun _ => (1 : ℝ)) (treatment z)) := by
    funext z
    simp [Set.indicator_apply]
  simpa only [hi, hsEq, htEq] using hci

end
end Papers.CateLrNov22.Prior.BinaryLatent
