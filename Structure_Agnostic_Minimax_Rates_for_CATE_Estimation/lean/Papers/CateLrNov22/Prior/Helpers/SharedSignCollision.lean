module
public import Toolkit.Tricks.Statistics.Testing.SharedSignMixture
public import Papers.CateLrNov22.Prior.Helpers.CollisionProbability
public import Causalean.Stat.Concentration.ConditionalBernstein.Disintegration
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Distributions.Uniform

/-! Conditional cancellation for independent cell signs and its sample-law bound. -/

@[expose] public section

namespace Papers.CateLrNov22.Prior.SharedSignCollision
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
noncomputable section

/-- For [a number M of cells](hyp:M), [the sign prior](goal) assigns independent,
equally likely Boolean signs to the M cells. -/
def signPrior (M : ℕ) : Measure (Fin M → Bool) :=
  Measure.pi (fun _ : Fin M => (PMF.uniformOfFintype Bool).toMeasure)

/-- For [a number M of cells](hyp:M), [the prior assigning independent fair
Boolean signs to the cells is a probability measure](goal). -/
instance signPrior_probability (M : ℕ) : IsProbabilityMeasure (signPrior M) := by
  unfold signPrior
  infer_instance

/-- [Every specified assignment of Boolean signs to M cells has prior
probability one divided by two to the power M](goal). -/
lemma signPrior_singleton (M : ℕ) (s : Fin M → Bool) :
    signPrior M {s} = ((2 : ℝ≥0∞)^M)⁻¹ := by
  rw [signPrior, Measure.pi_singleton]
  have hb (b : Bool) :
      (PMF.uniformOfFintype Bool).toMeasure {b} = (2 : ℝ≥0∞)⁻¹ := by
    rw [PMF.toMeasure_apply_singleton _ b (measurableSet_singleton b)]
    norm_num [PMF.uniformOfFintype_apply]
  simp [hb, ENNReal.inv_pow]

/-- [Mixing any family of measures over the independent fair signs on M cells
equals the sum of the measures over all sign assignments divided by two to the
power M](goal). -/
lemma signPrior_bind {Z : Type*} [MeasurableSpace Z] (M : ℕ)
    (Q : (Fin M → Bool) → Measure Z) :
    (signPrior M).bind Q = ((2 : ℝ≥0∞)^M)⁻¹ • ∑ s, Q s := by
  classical
  ext A hA
  rw [Measure.bind_apply hA (measurable_of_finite _).aemeasurable,
    lintegral_fintype, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [signPrior_singleton, smul_eq_mul, Finset.mul_sum, mul_comm]

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {M : ℕ} (cell : X → Fin M)
variable (K : (Fin M → Bool) → Kernel X Y) [∀ s, IsMarkovKernel (K s)]
variable (L : Measure Y) [IsProbabilityMeasure L]
variable (hlocal : ∀ s t x, s (cell x) = t (cell x) → K s x = K t x)
variable (havg : ∀ x, (signPrior M).bind (fun s => K s x) = L)

include hlocal havg in
/-- Suppose the conditional outcome law at a covariate depends on the sign
assignment only through the sign of its cell, and averaging that
law over the sign prior gives L at every covariate. If [the sample
covariates occupy distinct cells](hyp:hinj), then [averaging their product
conditional outcome law over the shared signs gives the product of n copies
of L](goal). -/
lemma conditional_product_cancellation (n : ℕ) (xs : Fin n → X)
    (hinj : Function.Injective (fun i => cell (xs i))) :
    (signPrior M).bind (fun s => Measure.pi (fun i : Fin n => K s (xs i))) =
      Measure.pi (fun _ : Fin n => L) := by
  classical
  have hselected : iIndepFun (fun i : Fin n => fun s : Fin M → Bool =>
      s (cell (xs i))) (signPrior M) := by
    apply (show iIndepFun (fun j : Fin M => fun s : Fin M → Bool => s j)
      (signPrior M) from iIndepFun_pi (fun _ => measurable_id.aemeasurable)).precomp hinj
  symm
  apply Measure.pi_eq
  intro A hA
  have hrect : MeasurableSet (Set.univ.pi A) :=
    MeasurableSet.pi Set.finite_univ.countable (fun i _ => hA i)
  rw [Measure.bind_apply hrect (measurable_of_finite _).aemeasurable]
  simp_rw [Measure.pi_pi]
  have hind : iIndepFun (fun i : Fin n => fun s : Fin M → Bool =>
      K s (xs i) (A i)) (signPrior M) := by
    let f : Fin n → Bool → ℝ≥0∞ := fun i b => K (fun _ => b) (xs i) (A i)
    have heq : (fun i : Fin n => fun s : Fin M → Bool => K s (xs i) (A i)) =
        (fun i : Fin n => f i ∘ (fun s : Fin M → Bool => s (cell (xs i)))) := by
      funext i s
      exact congrArg (fun μ : Measure Y => μ (A i))
        (hlocal s (fun _ => s (cell (xs i))) (xs i) rfl)
    rw [heq]
    exact hselected.comp f (fun _ => measurable_of_finite _)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind
    (fun _ => measurable_of_finite _)]
  apply Finset.prod_congr rfl
  intro i _
  have heq := congrArg (fun μ : Measure Y => μ (A i)) (havg (xs i))
  rwa [Measure.bind_apply (hA i) (measurable_of_finite _).aemeasurable] at heq

/-- [The measure-valued function that assigns to each sample of covariates the
product of their conditional outcome laws, averaged over the shared sign prior,
is measurable](goal). -/
@[fun_prop] lemma conditionalMixture_measurable (n : ℕ) :
    Measurable (fun xs : Fin n → X => (signPrior M).bind
      (fun s => Measure.pi (fun i : Fin n => K s (xs i)))) := by
  classical
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp_rw [signPrior_bind, Measure.smul_apply, Measure.finsetSum_apply]
  apply Measurable.const_mul
  apply Finset.measurable_fun_sum
  intro s _
  simpa only [Causalean.Stat.finProductKernel_apply] using
    (Causalean.Stat.finProductKernel n (K s)).measurable_coe hA

/-- For [a family K of conditional outcome kernels indexed by cell-sign
assignments](hyp:K) and [a sample size n](hyp:n), [the conditional mixture
kernel](goal) assigns to each covariate sample [the product of its conditional
outcome laws averaged over the shared sign prior](step:1), with [measurable
dependence on that covariate sample](step:2). -/
def conditionalMixture (n : ℕ) : Kernel (Fin n → X) (Fin n → Y) :=
  ⟨fun xs => (signPrior M).bind (fun s => Measure.pi (fun i : Fin n => K s (xs i))),
    conditionalMixture_measurable K n⟩

/-- For [a family K of conditional outcome kernels indexed by cell-sign
assignments](hyp:K) and [a sample size n](hyp:n), [averaging the product outcome
kernel over the shared sign prior gives a Markov kernel](goal). -/
instance conditionalMixture_markov (n : ℕ) : IsMarkovKernel (conditionalMixture K n) := by
  constructor
  intro xs
  exact isProbabilityMeasure_bind (measurable_of_finite _).aemeasurable
    (Filter.Eventually.of_forall fun _ => inferInstance)

/-- [Drawing shared cell signs, then n independent covariate-outcome pairs with
covariate distribution μ and the corresponding conditional outcome kernel, and
separating the covariates from the outcomes gives the same joint law as drawing
n independent covariates from μ and then drawing outcomes from the conditional
mixture kernel](goal). -/
lemma sample_mixture_split (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) :
    ((signPrior M).bind (fun s => Measure.pi (fun _ : Fin n => μ ⊗ₘ K s))).map
      (fun z => (fun i => (z i).1, fun i => (z i).2)) =
    Measure.pi (fun _ : Fin n => μ) ⊗ₘ conditionalMixture K n := by
  classical
  let split : (Fin n → X × Y) → (Fin n → X) × (Fin n → Y) :=
    fun z => (fun i => (z i).1, fun i => (z i).2)
  have hsplit : Measurable split := by fun_prop
  let μn := Measure.pi (fun _ : Fin n => μ)
  let w : ℝ≥0∞ := ((2 : ℝ≥0∞)^M)⁻¹
  ext A hA
  rw [Measure.map_apply hsplit hA, Measure.bind_apply (hA.preimage hsplit)
    (measurable_of_finite _).aemeasurable, lintegral_fintype]
  simp only [signPrior_singleton]
  have heach (s : Fin M → Bool) :
      Measure.pi (fun _ : Fin n => μ ⊗ₘ K s) (split ⁻¹' A) =
      ∫⁻ xs, Causalean.Stat.finProductKernel n (K s) xs (Prod.mk xs ⁻¹' A) ∂μn := by
    have he := congrArg (fun ν => ν A)
      (Causalean.Stat.Concentration.ConditionalBernstein.iid_joint_map_split n μ (K s))
    rw [Measure.map_apply hsplit hA, Measure.compProd_apply hA] at he
    exact he
  change (∑ s : Fin M → Bool, _ * w) = _
  simp_rw [heach]
  rw [Measure.compProd_apply hA]
  have hm (s : Fin M → Bool) :
      Measurable (fun xs => Causalean.Stat.finProductKernel n (K s) xs
        (Prod.mk xs ⁻¹' A)) := Kernel.measurable_kernel_prodMk_left hA
  calc
    _ = ∑ s : Fin M → Bool, ∫⁻ xs,
        Causalean.Stat.finProductKernel n (K s) xs (Prod.mk xs ⁻¹' A) * w ∂μn := by
      apply Finset.sum_congr rfl
      intro s _
      exact (lintegral_mul_const w (hm s)).symm
    _ = ∫⁻ xs, ∑ s : Fin M → Bool,
        Causalean.Stat.finProductKernel n (K s) xs (Prod.mk xs ⁻¹' A) * w ∂μn :=
      (lintegral_finsetSum Finset.univ (fun s _ => (hm s).mul_const w)).symm
    _ = _ := by
      apply lintegral_congr
      intro xs
      change _ = (signPrior M).bind _ (Prod.mk xs ⁻¹' A)
      rw [Measure.bind_apply (hA.preimage measurable_prodMk_left)
        (measurable_of_finite _).aemeasurable, lintegral_fintype]
      simp only [signPrior_singleton, Causalean.Stat.finProductKernel_apply]
      rfl

/-- [Applying the same measurable bijection with measurable inverse to two
probability measures preserves their total variation distance](goal). -/
lemma tvDist_map_equiv {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (P Q : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (e : A ≃ᵐ B) :
    Causalean.Stat.tvDist (P.map e) (Q.map e) = Causalean.Stat.tvDist P Q := by
  let : IsProbabilityMeasure (P.map e) := Measure.isProbabilityMeasure_map e.measurable.aemeasurable
  let : IsProbabilityMeasure (Q.map e) := Measure.isProbabilityMeasure_map e.measurable.aemeasurable
  apply le_antisymm
  · unfold Causalean.Stat.tvDist
    apply ciSup_le
    intro S
    rw [map_measureReal_apply e.measurable S.2, map_measureReal_apply e.measurable S.2]
    exact Causalean.Stat.abs_measureReal_sub_le_tvDist (S.2.preimage e.measurable)
  · unfold Causalean.Stat.tvDist
    apply ciSup_le
    intro S
    have hT := S.2.preimage e.symm.measurable
    have h := Causalean.Stat.abs_measureReal_sub_le_tvDist
      (μ := P.map e) (ν := Q.map e) hT
    rw [map_measureReal_apply e.measurable hT, map_measureReal_apply e.measurable hT] at h
    have hp : e ⁻¹' (e.symm ⁻¹' S.1) = S.1 := by ext x; simp
    simpa only [hp, Causalean.Stat.tvDist] using h

include hlocal havg in
/-- Suppose each conditional outcome law depends on the sign assignment only
through the sign of the covariate's cell, its average over the sign
prior is L at every covariate, [the cell assignment is measurable](hyp:hcell),
[the number M of cells is positive](hyp:hM), and [every cell has covariate
probability one divided by M](hyp:hmass). Then [the total variation distance
between n independent pairs with independent covariate and outcome laws μ and L,
and the mixture of n independent pairs conditional on shared cell signs, is at
most n times (n minus one) divided by twice M](goal). -/
lemma shared_sign_sample_bound (μ : Measure X) [IsProbabilityMeasure μ]
    (hcell : Measurable cell) (hM : 0 < M)
    (hmass : ∀ j : Fin M, μ (cell ⁻¹' {j}) = (M : ℝ≥0∞)⁻¹) (n : ℕ) :
    Causalean.Stat.tvDist (Measure.pi (fun _ : Fin n => μ.prod L))
      ((signPrior M).bind (fun s => Measure.pi (fun _ : Fin n => μ ⊗ₘ K s))) ≤
      (n : ℝ)*((n : ℝ)-1)/(2*M) := by
  have h := Toolkit.Tricks.Statistics.Testing.tvDist_shared_sign_mixture_le_collision
    μ cell hcell K (Kernel.const X L) hlocal havg n
  simp only [Measure.compProd_const] at h
  have hsum : (∑ j : Fin M, (μ.real (cell ⁻¹' {j})) ^ 2) = (M : ℝ)⁻¹ := by
    simp only [measureReal_def, hmass, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hMreal : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
    field_simp
  rw [hsum] at h
  convert h using 1
  · rfl
  · ring

end
end Papers.CateLrNov22.Prior.SharedSignCollision
