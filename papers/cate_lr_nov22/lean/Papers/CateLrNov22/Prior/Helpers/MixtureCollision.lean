module
public import Papers.CateLrNov22.Prior.Helpers.TestingDefinitions
public import Papers.CateLrNov22.Prior.Helpers.CollisionObservation

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
/-- For [a nuisance norm exponent](hyp:r), suppose [the covariate dimension is at least one](hyp:hd), [c is positive](hyp:hc),
[c is less than one quarter](hyp:hc1), and [the perturbations u and v satisfy the
measurability, exponent, Lr and supremum bounds for the lower experiment](hyp:h).
If [there is at least one cell](hyp:hN), [the cell assignment is measurable with equal
population masses](hyp:hpartition), [the constructed conditional binary probabilities
equal the products of their Bernoulli masses](hyp:hkernel), and [the null sample law
and the uniform sign-mixture sample law are probability measures](hyp:hTV), then
[their total variation distance is at most n times n minus one divided by twice
the number of cells](goal). -/
lemma ate_case1_hellinger_bound {d : ℕ} (hd : 1 ≤ d) (r : ℝ≥0∞) (c eg em : ℝ)
    (hc : 0 < c) (hc1 : c < 1/4) (u v : Cube d → ℝ)
    (h : assumption_lr_lower_constraints r c eg em u v) (N : ℕ) (hN : 1 ≤ N) (cellOf : Cube d → Fin N)
    (hpartition : equalMassPartition N cellOf)
    (hkernel : assumption_pin_11 c u v N hd hN cellOf hpartition) (n : ℕ)
    (hTV : assumption_pin_21
      (sampleLaw (observationLaw (cubeMeasure d) (constantPair (Cube d))) n)
      (((2 : ℝ≥0∞)^N)⁻¹ •
        ∑ lam : Fin N → Bool, sampleLaw
          (observationLaw (cubeMeasure d) (cate_main_construction c u v N hd hN cellOf hpartition lam)) n)) :
    total_variation
      (sampleLaw (observationLaw (cubeMeasure d) (constantPair (Cube d))) n)
      (((2 : ℝ≥0∞)^N)⁻¹ • ∑ lam : Fin N → Bool, sampleLaw
        (observationLaw (cubeMeasure d) (cate_main_construction c u v N hd hN cellOf hpartition lam)) n) ≤
      (n : ℝ)*(n-1)/(2*N) := by
  classical
  let z := fun lam => cate_main_construction c u v N hd hN cellOf hpartition lam
  have hu : Measurable u := h.2.1
  have hv : Measurable v := h.2.2.1
  have hz (lam : Fin N → Bool) : measurablePair (z lam) := by
    have hs : Measurable (partitionSign cellOf lam) :=
      (measurable_of_finite (fun j => sign (lam j))).comp hpartition.1
    constructor
    · dsimp [z, cate_main_construction, perturbationPair]
      fun_prop
    · intro a
      dsimp [z, cate_main_construction, perturbationPair]
      fun_prop
  have hz0 : measurablePair (constantPair (Cube d)) := by
    constructor
    · fun_prop
    · intro a
      fun_prop
  let K := fun lam => binaryKernel (z lam) (hz lam)
  let L := (PMF.uniformOfFintype (Bool × Bool)).toMeasure
  letI (lam : Fin N → Bool) : IsMarkovKernel (K lam) := binaryKernel_markov _ _
  letI : IsProbabilityMeasure L := by dsimp [L]; infer_instance
  have hlocal : ∀ s t x, s (cellOf x) = t (cellOf x) → K s x = K t x := by
    intro s t x heq
    change binaryMeasure (z s) x = binaryMeasure (z t) x
    simp only [binaryMeasure, binaryMass, z, cate_main_construction, perturbationPair,
      partitionSign, heq]
  have havg : ∀ x, (SharedSignCollision.signPrior N).bind (fun s => K s x) = L := by
    intro x
    apply Measure.ext_of_singleton
    rintro ⟨a,y⟩
    rw [SharedSignCollision.signPrior_bind, Measure.smul_apply, Measure.finsetSum_apply]
    change ((2 : ℝ≥0∞)^N)⁻¹ *
      (∑ lam : Fin N → Bool, binaryMeasure (z lam) x {(a,y)}) = L {(a,y)}
    rw [mul_comm, ← div_eq_mul_inv]
    rw [lambda_avg_1 hd r c eg em hc hc1 u v h N hN cellOf hpartition hkernel x a y]
    dsimp [L]
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    norm_num [PMF.uniformOfFintype_apply]
  have hbound := SharedSignCollision.shared_sign_sample_bound cellOf K L hlocal havg
    (cubeMeasure d) hpartition.1 (by omega : 0 < N) hpartition.2 n
  letI : IsMarkovKernel (binaryKernel (constantPair (Cube d)) hz0) := binaryKernel_markov _ _
  have href : cubeMeasure d ⊗ₘ binaryKernel (constantPair (Cube d)) hz0 =
      (cubeMeasure d).prod L := by
    have heq : binaryKernel (constantPair (Cube d)) hz0 = Kernel.const (Cube d) L := by
      ext x A hA
      exact congrArg (fun μ => μ A) (binaryMeasure_constant x)
    rw [heq, Measure.compProd_const]
  letI (lam : Fin N → Bool) : IsProbabilityMeasure
      (sampleLaw (cubeMeasure d ⊗ₘ K lam) n) := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin n => cubeMeasure d ⊗ₘ K lam))
    infer_instance
  letI : IsProbabilityMeasure (sampleLaw ((cubeMeasure d).prod L) n) := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin n => (cubeMeasure d).prod L))
    infer_instance
  let Q := (SharedSignCollision.signPrior N).bind
    (fun lam => sampleLaw (cubeMeasure d ⊗ₘ K lam) n)
  letI : IsProbabilityMeasure Q :=
    isProbabilityMeasure_bind (measurable_of_finite _).aemeasurable
      (Filter.Eventually.of_forall fun _ => inferInstance)
  have henc : Measurable (fun s : Fin n → Cube d × (Bool × Bool) =>
      fun i => binaryObservationEncode (s i)) := by fun_prop
  have hmix : (((2 : ℝ≥0∞)^N)⁻¹ • ∑ lam : Fin N → Bool,
      sampleLaw (observationLaw (cubeMeasure d) (z lam)) n) =
      Q.map (fun s i => binaryObservationEncode (s i)) := by
    rw [← SharedSignCollision.signPrior_bind, signPrior_bind_map N _ _ henc]
    apply congrArg (Measure.bind (SharedSignCollision.signPrior N))
    funext lam
    exact sampleLaw_binary_map (cubeMeasure d) (z lam) (hz lam) n
  change Causalean.Stat.tvDist _ _ ≤ _
  rw [show (((2 : ℝ≥0∞)^N)⁻¹ • ∑ lam : Fin N → Bool,
    sampleLaw (observationLaw (cubeMeasure d)
      (cate_main_construction c u v N hd hN cellOf hpartition lam)) n) =
      Q.map (fun s i => binaryObservationEncode (s i)) from hmix]
  rw [sampleLaw_binary_map (cubeMeasure d) (constantPair (Cube d)) hz0 n, href]
  exact (tvDist_map_le _ Q _ henc).trans hbound
end Papers.CateLrNov22.Prior
