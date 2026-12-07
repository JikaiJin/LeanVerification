module
public import Causalean.Stat.Minimax.TotalVariation
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Tactic.FieldSimp

/-! Birthday and conditional-law bounds used in the shared-sign collision proof.
Adapted from the previously checked native collision and kernel-TV proofs. -/

@[expose] public section

namespace Papers.CateLrNov22.Prior.CollisionProbability

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

/-- For [a sample size of n](hyp:n), [the set of coordinate pairs](goal) contains
exactly those pairs whose first index is smaller than their second index. -/
def orderedPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1 < p.2)

/-- Given [a family of cell-label functions, one for each sample coordinate](hyp:f),
[the collision event](goal) consists of outcomes at which two distinct coordinates
have the same label. -/
def collisionEvent {Ω : Type*} {n M : ℕ} (f : Fin n → Ω → Fin M) : Set Ω :=
  {ω | ¬ Function.Injective (fun i => f i ω)}

/-- [The number of pairs of distinct sample coordinates, counted once each, equals
the sample size choose two](goal). -/
theorem orderedPairs_card (n : ℕ) : (orderedPairs n).card = n.choose 2 := by
  simpa only [orderedPairs, Finset.card_univ, Fintype.card_fin] using
    (Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin n))))

/-- [The collision event equals the union, over coordinate pairs with increasing
indices, of the events that their labels agree](goal). -/
theorem collisionEvent_eq_union {Ω : Type*} {n M : ℕ} (f : Fin n → Ω → Fin M) :
    collisionEvent f = ⋃ p ∈ orderedPairs n, {ω | f p.1 ω = f p.2 ω} := by
  classical
  ext ω
  constructor
  · intro h
    obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp h
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact Set.mem_iUnion.mpr ⟨(i, j), Set.mem_iUnion.mpr
        ⟨by simp [orderedPairs, hij], heq⟩⟩
    · exact Set.mem_iUnion.mpr ⟨(j, i), Set.mem_iUnion.mpr
        ⟨by simp [orderedPairs, hji], heq.symm⟩⟩
  · intro h hinj
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp h
    obtain ⟨hp, heq⟩ := Set.mem_iUnion.mp hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    exact (ne_of_lt hlt) (hinj heq)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- If [each coordinate's cell-label function is measurable](hyp:hf), then
[the event that two distinct coordinates share a label is measurable](goal). -/
theorem measurableSet_collisionEvent {n M : ℕ} (f : Fin n → Ω → Fin M)
    (hf : ∀ i, Measurable (f i)) : MeasurableSet (collisionEvent f) := by
  rw [collisionEvent_eq_union]
  exact MeasurableSet.iUnion (fun p => MeasurableSet.iUnion
    (fun _ => measurableSet_eq_fun (hf p.1) (hf p.2)))

/-- If [the number M of cells is positive](hyp:hM), [the two label functions are
independent under the probability law](hyp:hindep), [the first assigns probability
1/M to every cell](hyp:hf), and [the second assigns probability 1/M to every
cell](hyp:hg), then
[the probability that their labels agree is at most 1/M](goal). -/
theorem pair_collision_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    {M : ℕ} (hM : 0 < M) (f g : Ω → Fin M) (hindep : IndepFun f g μ)
    (hf : ∀ j : Fin M, μ.real (f ⁻¹' {j}) = 1 / (M : ℝ))
    (hg : ∀ j : Fin M, μ.real (g ⁻¹' {j}) = 1 / (M : ℝ)) :
    μ.real {ω | f ω = g ω} ≤ 1 / (M : ℝ) := by
  classical
  have hcover : {ω | f ω = g ω} ⊆ ⋃ j : Fin M, f ⁻¹' {j} ∩ g ⁻¹' {j} := by
    intro ω hω
    exact Set.mem_iUnion.mpr ⟨f ω, by simpa only [Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_singleton_iff, true_and] using hω.symm⟩
  have heach (j : Fin M) :
      μ.real (f ⁻¹' {j} ∩ g ⁻¹' {j}) = (1 / (M : ℝ)) * (1 / (M : ℝ)) := by
    rw [measureReal_def, hindep.measure_inter_preimage_eq_mul _ _
      (measurableSet_singleton j) (measurableSet_singleton j), ENNReal.toReal_mul]
    change μ.real (f ⁻¹' {j}) * μ.real (g ⁻¹' {j}) = _
    rw [hf j, hg j]
  calc
    _ ≤ μ.real (⋃ j : Fin M, f ⁻¹' {j} ∩ g ⁻¹' {j}) :=
      measureReal_mono hcover (measure_ne_top _ _)
    _ ≤ ∑ j : Fin M, μ.real (f ⁻¹' {j} ∩ g ⁻¹' {j}) :=
      measureReal_iUnion_fintype_le _
    _ = 1 / (M : ℝ) := by
      simp only [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hMreal : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
      field_simp

/-- If [the number M of cells is positive](hyp:hM), [the sample's label functions
are jointly independent](hyp:hindep), and [each coordinate assigns probability
1/M to every cell](hyp:huniform), then [the probability of any repeated label is
at most n times n minus one divided by twice M, where n is the sample size](goal). -/
theorem collision_probability_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n M : ℕ} (hM : 0 < M) (f : Fin n → Ω → Fin M)
    (hindep : iIndepFun f μ)
    (huniform : ∀ i j, μ.real (f i ⁻¹' {j}) = 1 / (M : ℝ)) :
    μ.real (collisionEvent f) ≤
      (n : ℝ) * ((n : ℝ) - 1) / (2 * (M : ℝ)) := by
  classical
  rw [collisionEvent_eq_union]
  calc
    _ ≤ ∑ p ∈ orderedPairs n, μ.real {ω | f p.1 ω = f p.2 ω} :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ orderedPairs n, (1 / (M : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      exact pair_collision_le μ hM (f p.1) (f p.2)
        (hindep.indepFun (ne_of_lt (Finset.mem_filter.mp hp).2))
        (huniform p.1) (huniform p.2)
    _ = (n : ℝ) * ((n : ℝ) - 1) / (2 * (M : ℝ)) := by
      simp only [Finset.sum_const, nsmul_eq_mul, orderedPairs_card, Nat.cast_choose_two]
      have hMreal : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
      field_simp

end

end Papers.CateLrNov22.Prior.CollisionProbability

namespace Papers.CateLrNov22.Prior.KernelTotalVariation

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- For [a measurable event in the covariate–outcome space](hyp:hA), [its
conditional probability under a Markov kernel, viewed as a real function of
the covariate, is integrable against a probability design law](goal). -/
theorem integrable_section_probability (μ : Measure X) [IsProbabilityMeasure μ]
    (K : Kernel X Y) [IsMarkovKernel K]
    (A : Set (X × Y)) (hA : MeasurableSet A) :
    Integrable (fun x => (K x).real (Prod.mk x ⁻¹' A)) μ := by
  apply Integrable.of_bound
    (Kernel.measurable_kernel_prodMk_left hA).ennreal_toReal.aestronglyMeasurable 1
  filter_upwards with x
  rw [Real.norm_eq_abs]
  change |(K x).real (Prod.mk x ⁻¹' A)| ≤ 1
  rw [abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

/-- For [a measurable event in the covariate–outcome space](hyp:hA), [its real
probability under a joint law formed from a probability design and a Markov
kernel equals the design integral of its conditional probability](goal). -/
theorem compProd_real_event (μ : Measure X) [IsProbabilityMeasure μ]
    (K : Kernel X Y) [IsMarkovKernel K]
    (A : Set (X × Y)) (hA : MeasurableSet A) :
    (μ ⊗ₘ K).real A = ∫ x, (K x).real (Prod.mk x ⁻¹' A) ∂μ := by
  rw [measureReal_def, Measure.compProd_apply hA, ← integral_toReal]
  · rfl
  · exact (Kernel.measurable_kernel_prodMk_left hA).aemeasurable
  · filter_upwards with x
    exact measure_lt_top (K x) _

/-- If [the exceptional covariate set B is measurable](hyp:hB) and [two Markov
kernels agree outside B almost surely under their common probability design](hyp:heq),
then [the total variation distance between the joint laws is at most the
design probability of B](goal). -/
theorem tvDist_compProd_le_bad_set (μ : Measure X) [IsProbabilityMeasure μ]
    (K L : Kernel X Y) [IsMarkovKernel K] [IsMarkovKernel L]
    (B : Set X) (hB : MeasurableSet B)
    (heq : ∀ᵐ x ∂μ, x ∉ B → K x = L x) :
    Causalean.Stat.tvDist (μ ⊗ₘ K) (μ ⊗ₘ L) ≤ μ.real B := by
  classical
  unfold Causalean.Stat.tvDist
  apply ciSup_le
  rintro ⟨A, hA⟩
  let f : X → ℝ := fun x => (K x).real (Prod.mk x ⁻¹' A)
  let g : X → ℝ := fun x => (L x).real (Prod.mk x ⁻¹' A)
  have hf : Integrable f μ := integrable_section_probability μ K A hA
  have hg : Integrable g μ := integrable_section_probability μ L A hA
  have hi : Integrable (B.indicator (fun _ : X => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hB
  have hbound : ∀ᵐ x ∂μ, |f x - g x| ≤ B.indicator (fun _ => (1 : ℝ)) x := by
    filter_upwards [heq] with x hx
    by_cases hxB : x ∈ B
    · simpa only [Set.indicator_of_mem hxB] using
        Causalean.Stat.abs_measureReal_sub_le_one (μ := K x) (ν := L x)
          (Prod.mk x ⁻¹' A)
    · simp only [Set.indicator_of_notMem hxB]
      have hfg : f x = g x := by dsimp [f, g]; rw [hx hxB]
      simp only [hfg, sub_self, abs_zero, le_refl]
  rw [compProd_real_event μ K A hA, compProd_real_event μ L A hA]
  change |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ μ.real B
  calc
    _ = |∫ x, f x - g x ∂μ| := by rw [integral_sub hf hg]
    _ ≤ ∫ x, |f x - g x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, B.indicator (fun _ => (1 : ℝ)) x ∂μ :=
      integral_mono_ae (hf.sub hg).abs hi hbound
    _ = μ.real B := by simpa using integral_indicator_const (μ := μ) (1 : ℝ) hB

end

end Papers.CateLrNov22.Prior.KernelTotalVariation
