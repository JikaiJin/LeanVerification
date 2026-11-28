module

public import Batteries.Logic
public import Causalean.Stat.Concentration.ConditionalBernstein.Disintegration
public import Causalean.Stat.Minimax.MarkovKernelTransport
public import Causalean.Stat.Minimax.TotalVariation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.GroupWithZero.NeZero
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.NeZero
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Ring.CharZero
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Data.Countable.Defs
public import Mathlib.Data.ENNReal.Basic
public import Mathlib.Data.ENNReal.Inv
public import Mathlib.Data.ENNReal.Real
public import Mathlib.Data.Finite.Defs
public import Mathlib.Data.Finite.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.FunLike.Basic
public import Mathlib.Data.FunLike.Equiv
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.SProd
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.BooleanAlgebra
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Disjoint
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.SetLike.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Logic.Function.Basic
public import Mathlib.Logic.Pairwise
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.MeasurableSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.MeasureTheory.OuterMeasure.Basic
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.BourbakiWitt
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Disjoint
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Heyting.Basic
public import Mathlib.Order.Lattice
public import Mathlib.Order.Notation
public import Mathlib.Order.SetNotation
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Tactic.FieldSimp.Lemmas
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common

/-!
# Shared cell signs and sample mixtures

Comparison of shared-sign sample mixtures with independent samples through
cell-collision probabilities. A measurable finite-valued cell assignment represents
a finite measurable partition, allowing unequal probabilities and empty cells.

The main bound applies to arbitrary measurable outcome spaces and covariate-dependent
averaged outcome kernels. Its equal-mass, constant-average specialization gives the
sample-pair count divided by the number of cells. Supporting results establish the
collision bound, averaging across distinct latent coordinates, equality of restricted
sample laws, and the total variation bound outside an exceptional event.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace Toolkit.Tricks.Statistics.Testing

/-- If [the cell assigned to each covariate is measurable](hyp:hcell), then
[the event that two observations in a finite sample occupy the same cell is measurable](goal).
-/
theorem measurableSet_not_injective_cell
    {X : Type*} [MeasurableSpace X] {M : ℕ}
    (cell : X → Fin M) (hcell : Measurable cell) (n : ℕ) :
    MeasurableSet {xs : Fin n → X | ¬ Function.Injective (fun i => cell (xs i))} := by
  classical
  have hevent : {xs : Fin n → X | ¬ Function.Injective (fun i => cell (xs i))} =
      ⋃ i : Fin n, ⋃ j : Fin n, {xs | cell (xs i) = cell (xs j) ∧ i ≠ j} := by
    ext xs
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Function.not_injective_iff]
  rw [hevent]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => ?_
  exact (measurableSet_eq_fun (hcell.comp (measurable_pi_apply i))
    (hcell.comp (measurable_pi_apply j))).inter (MeasurableSet.const _)

/-- For independent draws from a probability covariate law, if
[cell assignment is measurable](hyp:hcell) and [the two sample positions are distinct](hyp:hij),
then [the probability that they occupy the same cell equals the sum of squared
cell probabilities](goal).
-/
theorem measure_pi_cell_eq
    {X : Type*} [MeasurableSpace X] {M : ℕ}
    (μ : Measure X) [IsProbabilityMeasure μ]
    (cell : X → Fin M) (hcell : Measurable cell)
    (n : ℕ) (i j : Fin n) (hij : i ≠ j) :
    (Measure.pi (fun _ : Fin n => μ)).real {xs | cell (xs i) = cell (xs j)} =
      ∑ k : Fin M, (μ.real (cell ⁻¹' {k})) ^ 2 := by
  classical
  let E : Fin M → Set (Fin n → X) := fun k =>
    {xs | cell (xs i) = k} ∩ {xs | cell (xs j) = k}
  have hE : ∀ k, MeasurableSet (E k) := fun k =>
    ((hcell.comp (measurable_pi_apply i)) (measurableSet_singleton k)).inter
      ((hcell.comp (measurable_pi_apply j)) (measurableSet_singleton k))
  have hdisj : Pairwise (fun k l => Disjoint (E k) (E l)) := by
    intro k l hkl
    apply Set.disjoint_left.mpr
    intro xs hx hy
    exact hkl (hx.1.symm.trans hy.1)
  have hevent : {xs : Fin n → X | cell (xs i) = cell (xs j)} = ⋃ k, E k := by
    ext xs
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨cell (xs i), rfl, h.symm⟩
    · rintro ⟨k, hi, hj⟩
      exact hi.trans hj.symm
  rw [hevent, measureReal_iUnion_fintype hdisj hE]
  apply Finset.sum_congr rfl
  intro k _
  have hind := (iIndepFun_pi (μ := fun _ : Fin n => μ)
    (X := fun _ => cell) (fun _ => hcell.aemeasurable)).indepFun hij
  have hpiece := hind.measure_inter_preimage_eq_mul {k} {k}
    (measurableSet_singleton k) (measurableSet_singleton k)
  have hmarg (a : Fin n) :
      (Measure.pi (fun _ : Fin n => μ)) ((fun xs => cell (xs a)) ⁻¹' {k}) =
        μ (cell ⁻¹' {k}) :=
    (measurePreserving_eval (fun _ : Fin n => μ) a).measure_preimage
      (hcell (measurableSet_singleton k)).nullMeasurableSet
  change ((Measure.pi (fun _ : Fin n => μ)) (E k)).toReal = _
  change (Measure.pi (fun _ : Fin n => μ)) (E k) = _ at hpiece
  rw [hpiece, ENNReal.toReal_mul, hmarg i, hmarg j]
  simp only [Measure.real, pow_two]

/-- For independent draws from a probability covariate law, if
[cell assignment is measurable](hyp:hcell), then [the probability that some cell is occupied
more than once is at most the number of unordered sample pairs times the sum of squared
cell probabilities](goal).
-/
theorem measure_pi_not_injective_cell_le
    {X : Type*} [MeasurableSpace X] {M : ℕ}
    (μ : Measure X) [IsProbabilityMeasure μ]
    (cell : X → Fin M) (hcell : Measurable cell) (n : ℕ) :
    (Measure.pi (fun _ : Fin n => μ)).real
        {xs | ¬ Function.Injective (fun i => cell (xs i))} ≤
      (n : ℝ) * ((n : ℝ) - 1) / 2 *
        ∑ k : Fin M, (μ.real (cell ⁻¹' {k})) ^ 2 := by
  classical
  let pairs := (Finset.univ ×ˢ (Finset.univ : Finset (Fin n))).filter
    (fun p => p.1 < p.2)
  have hevent : {xs : Fin n → X | ¬ Function.Injective (fun i => cell (xs i))} =
      ⋃ p ∈ pairs, {xs | cell (xs p.1) = cell (xs p.2)} := by
    ext xs
    simp only [Set.mem_ofPred_eq, Function.not_injective_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨i, j, heq, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(i, j), by simp [pairs, hlt], heq⟩
      · exact ⟨(j, i), by simp [pairs, hgt], heq.symm⟩
    · rintro ⟨⟨i, j⟩, hp, heq⟩
      have hlt : i < j := (Finset.mem_filter.mp hp).2
      exact ⟨i, j, heq, ne_of_lt hlt⟩
  rw [hevent]
  calc
    _ ≤ ∑ p ∈ pairs, (Measure.pi (fun _ : Fin n => μ)).real
        {xs | cell (xs p.1) = cell (xs p.2)} := measureReal_biUnion_finset_le _ _
    _ = ∑ _p ∈ pairs, ∑ k : Fin M, (μ.real (cell ⁻¹' {k})) ^ 2 := by
      apply Finset.sum_congr rfl
      intro p hp
      exact measure_pi_cell_eq μ cell hcell n p.1 p.2
        (ne_of_lt (Finset.mem_filter.mp hp).2)
    _ = (n : ℝ) * ((n : ℝ) - 1) / 2 *
        ∑ k : Fin M, (μ.real (cell ⁻¹' {k})) ^ 2 := by
      have hcard : pairs.card = n.choose 2 := by
        simpa [pairs] using
          (Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin n))))
      simp only [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_choose_two]


/-- If [an exceptional event is measurable](hyp:hB) and [two probability laws agree
on every measurable event outside it](hyp:hagree), then [their total variation distance
is at most the probability of the exceptional event under the first law](goal).
-/
theorem tvDist_le_of_restrict_compl_eq
    {Z : Type*} [MeasurableSpace Z]
    (P Q : Measure Z) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (B : Set Z) (hB : MeasurableSet B)
    (hagree : P.restrict Bᶜ = Q.restrict Bᶜ) :
    Causalean.Stat.tvDist P Q ≤ P.real B := by
  have hcompl : P.real Bᶜ = Q.real Bᶜ := by
    simpa only [measureReal_restrict_apply_univ] using
      congrArg (fun μ : Measure Z => μ.real Set.univ) hagree
  have hmass : P.real B = Q.real B := by
    rw [probReal_compl_eq_one_sub hB, probReal_compl_eq_one_sub hB] at hcompl
    linarith
  unfold Causalean.Stat.tvDist
  apply ciSup_le
  rintro ⟨A, hA⟩
  have hout : P.real (A ∩ Bᶜ) = Q.real (A ∩ Bᶜ) := by
    simpa only [measureReal_restrict_apply hA] using
      congrArg (fun μ : Measure Z => μ.real A) hagree
  have hP : P.real (A ∩ B) + P.real (A ∩ Bᶜ) = P.real A := by
    simpa only [Set.sdiff_eq] using
      (measureReal_inter_add_sdiff (μ := P) (s := A) hB)
  have hQ : Q.real (A ∩ B) + Q.real (A ∩ Bᶜ) = Q.real A := by
    simpa only [Set.sdiff_eq] using
      (measureReal_inter_add_sdiff (μ := Q) (s := A) hB)
  have hPle : P.real (A ∩ B) ≤ P.real B :=
    measureReal_mono Set.inter_subset_right
  have hQle : Q.real (A ∩ B) ≤ P.real B := by
    rw [hmass]
    exact measureReal_mono Set.inter_subset_right
  rw [abs_le]
  constructor <;>
    linarith [measureReal_nonneg (μ := P) (s := A ∩ B),
      measureReal_nonneg (μ := Q) (s := A ∩ B)]


/-- For independent finite-valued latent variables and probability outcome laws, if
[each observation selects a different latent coordinate](hyp:hselect) and [its outcome law
depends only on that coordinate](hyp:hlocal), then [averaging the product outcome law over
the latent variables equals the product of the separately averaged outcome laws](goal).
-/
theorem bind_pi_eq_pi_bind_of_coordinate_dependence
    {I J S Y : Type*} [Fintype I] [Fintype J] [Finite S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Y]
    (ρ : J → Measure S) [∀ j, IsProbabilityMeasure (ρ j)]
    (F : I → (J → S) → Measure Y) [∀ i s, IsProbabilityMeasure (F i s)]
    (select : I → J) (hselect : Function.Injective select)
    (hlocal : ∀ i s t, s (select i) = t (select i) → F i s = F i t) :
    (Measure.pi ρ).bind (fun s => Measure.pi (fun i => F i s)) =
      Measure.pi (fun i => (Measure.pi ρ).bind (F i)) := by
  classical
  have hmeas (i : I) : Measurable (F i) := measurable_of_finite _
  have (i : I) : IsProbabilityMeasure ((Measure.pi ρ).bind (F i)) :=
    isProbabilityMeasure_bind (hmeas i).aemeasurable
      (Filter.Eventually.of_forall fun s => inferInstance)
  apply Eq.symm
  apply Measure.pi_eq
  intro A hA
  rw [Measure.bind_apply (MeasurableSet.univ_pi hA)
    (measurable_of_finite _).aemeasurable]
  simp_rw [Measure.pi_pi]
  have hind : iIndepFun (fun i s => F i s (A i)) (Measure.pi ρ) := by
    have hcoord := (iIndepFun_pi (μ := ρ) (X := fun _ => id)
      (fun _ => aemeasurable_id)).precomp hselect
    have hcomp := hcoord.comp (fun i x => F i (fun _ => x) (A i))
      (fun _ => measurable_of_finite _)
    apply hcomp.congr
    intro i
    exact Filter.Eventually.of_forall fun s => by
      change F i (fun _ => s (select i)) (A i) = F i s (A i)
      rw [hlocal i (fun _ => s (select i)) s rfl]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind
    (fun _ => measurable_of_finite _)]
  congr 1
  funext i
  exact (Measure.bind_apply (hA i) (hmeas i).aemeasurable).symm


/-- For a finite latent prior, a probability covariate law, and Markov outcome kernels,
if [a set of covariate samples is measurable](hyp:hD) and [the prior-averaged conditional
product outcome law equals the reference product outcome law throughout that set](hyp:hcancel),
then [the shared-latent sample mixture and the independent reference sample law agree
when restricted to observations with covariates in that set](goal).
-/
theorem finite_mixture_product_restrict_eq
    {T X Y : Type*} [Finite T] [MeasurableSpace T] [MeasurableSingletonClass T]
    [MeasurableSpace X] [MeasurableSpace Y]
    (π : Measure T) [IsProbabilityMeasure π]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (K : T → Kernel X Y) [∀ t, IsMarkovKernel (K t)]
    (L : Kernel X Y) [IsMarkovKernel L]
    (n : ℕ) (D : Set (Fin n → X)) (hD : MeasurableSet D)
    (hcancel : ∀ xs ∈ D,
      π.bind (fun t => Measure.pi (fun i : Fin n => K t (xs i))) =
        Measure.pi (fun i : Fin n => L (xs i))) :
    (π.bind (fun t => Measure.pi (fun _ : Fin n => μ.compProd (K t)))).restrict
        ((fun z : Fin n → X × Y => fun i => (z i).1) ⁻¹' D) =
      (Measure.pi (fun _ : Fin n => μ.compProd L)).restrict
        ((fun z : Fin n → X × Y => fun i => (z i).1) ⁻¹' D) := by
  classical
  let := Fintype.ofFinite T
  let e := MeasurableEquiv.arrowProdEquivProdArrow X Y (Fin n)
  have eval (J : Kernel X Y) [IsMarkovKernel J]
      (A : Set (Fin n → X × Y)) (hA : MeasurableSet A) :
      (Measure.pi (fun _ : Fin n => μ.compProd J)) A =
        ∫⁻ xs, Causalean.Stat.finProductKernel n J xs
          (Prod.mk xs ⁻¹' (e.symm ⁻¹' A)) ∂Measure.pi (fun _ : Fin n => μ) := by
    have hm := congrArg (fun ν => ν (e.symm ⁻¹' A))
      (Causalean.Stat.Concentration.ConditionalBernstein.iid_joint_map_split n μ J)
    change ((Measure.pi (fun _ : Fin n => μ.compProd J)).map e) _ = _ at hm
    rw [Measure.map_apply e.measurable (hA.preimage e.symm.measurable),
      Measure.compProd_apply (hA.preimage e.symm.measurable)] at hm
    simpa only [← Set.preimage_comp, e.symm_comp_self, Set.preimage_id_eq, id_eq] using hm
  have hc : Measurable (fun z : Fin n → X × Y => fun i => (z i).1) := by
    fun_prop
  ext S hS
  rw [Measure.restrict_apply hS, Measure.restrict_apply hS]
  let A := S ∩ ((fun z : Fin n → X × Y => fun i => (z i).1) ⁻¹' D)
  have hA : MeasurableSet A := hS.inter (hD.preimage hc)
  change (π.bind (fun t => Measure.pi (fun _ : Fin n => μ.compProd (K t)))) A =
    (Measure.pi (fun _ : Fin n => μ.compProd L)) A
  rw [Measure.bind_apply hA (measurable_of_finite _).aemeasurable,
    lintegral_fintype, eval L A hA]
  simp_rw [eval (K _) A hA]
  simp_rw [← lintegral_mul_const' _ _ (measure_ne_top π _)]
  rw [← lintegral_finsetSum Finset.univ (fun t _ =>
    (Kernel.measurable_kernel_prodMk_left (hA.preimage e.symm.measurable)).mul_const
      (π {t}))]
  apply lintegral_congr
  intro xs
  simp_rw [Causalean.Stat.finProductKernel_apply]
  by_cases hx : xs ∈ D
  · have hm := congrArg (fun ν : Measure (Fin n → Y) =>
        ν (Prod.mk xs ⁻¹' (e.symm ⁻¹' A))) (hcancel xs hx)
    rw [Measure.bind_apply
      ((hA.preimage e.symm.measurable).preimage measurable_prodMk_left)
      (measurable_of_finite _).aemeasurable, lintegral_fintype] at hm
    exact hm
  · have hempty : Prod.mk xs ⁻¹' (e.symm ⁻¹' A) = ∅ := by
      ext ys
      simp [A, e, MeasurableEquiv.arrowProdEquivProdArrow,
        Equiv.arrowProdEquivProdArrow_symm_apply, hx]
    simp [hempty]


/-- For a probability covariate law, [a finite measurable partition represented by
cell labels](hyp:hcell), [Markov outcome kernels that depend on independent fair cell
signs only through the sign of the occupied cell](hyp:hlocal), and [a kernel equal to
their pointwise average over signs](hyp:havg), [the total variation distance between
the shared-sign sample mixture and independent samples from the averaged joint law
is at most the sample size times one less than the sample size, divided by two,
times the sum of squared cell probabilities](goal).

The outcome space is any measurable space. The averaged kernel may depend on the
covariate, and cells may have unequal probabilities or be empty. Its Markov property
follows from the averaging identity. Total variation is the supremum of absolute
probability differences over measurable events.
-/
theorem tvDist_shared_sign_mixture_le_collision
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {M : ℕ}
    (μ : Measure X) [IsProbabilityMeasure μ]
    (cell : X → Fin M) (hcell : Measurable cell)
    (K : (Fin M → Bool) → Kernel X Y) [∀ s, IsMarkovKernel (K s)]
    (L : Kernel X Y)
    (hlocal : ∀ s t x, s (cell x) = t (cell x) → K s x = K t x)
    (havg : ∀ x,
      (Measure.pi (fun _ : Fin M => (PMF.uniformOfFintype Bool).toMeasure)).bind
        (fun s => K s x) = L x)
    (n : ℕ) :
    Causalean.Stat.tvDist
        (Measure.pi (fun _ : Fin n => μ.compProd L))
        ((Measure.pi (fun _ : Fin M => (PMF.uniformOfFintype Bool).toMeasure)).bind
          (fun s => Measure.pi (fun _ : Fin n => μ.compProd (K s)))) ≤
      (n : ℝ) * ((n : ℝ) - 1) / 2 *
        ∑ j : Fin M, (μ.real (cell ⁻¹' {j})) ^ 2 := by
  classical
  let π := Measure.pi (fun _ : Fin M => (PMF.uniformOfFintype Bool).toMeasure)
  have : IsProbabilityMeasure π := by dsimp [π]; infer_instance
  have : IsMarkovKernel L := by
    constructor
    intro x
    rw [← havg x]
    exact isProbabilityMeasure_bind (measurable_of_finite _).aemeasurable
      (Filter.Eventually.of_forall fun _ => inferInstance)
  let P := Measure.pi (fun _ : Fin n => μ.compProd L)
  let Q := π.bind (fun s => Measure.pi (fun _ : Fin n => μ.compProd (K s)))
  have : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have : IsProbabilityMeasure Q :=
    isProbabilityMeasure_bind (measurable_of_finite _).aemeasurable
      (Filter.Eventually.of_forall fun _ => inferInstance)
  let B := {xs : Fin n → X | ¬ Function.Injective (fun i => cell (xs i))}
  have hB : MeasurableSet B := measurableSet_not_injective_cell cell hcell n
  let covariates : (Fin n → X × Y) → (Fin n → X) := fun z i => (z i).1
  have hcovariates : Measurable covariates := by fun_prop
  have hcancel (xs : Fin n → X) (hxs : xs ∈ Bᶜ) :
      π.bind (fun s => Measure.pi (fun i : Fin n => K s (xs i))) =
        Measure.pi (fun i : Fin n => L (xs i)) := by
    have hinj : Function.Injective (fun i => cell (xs i)) := by
      simpa only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] using hxs
    calc
      _ = Measure.pi (fun i : Fin n => π.bind (fun s => K s (xs i))) :=
        bind_pi_eq_pi_bind_of_coordinate_dependence
          (fun _ : Fin M => (PMF.uniformOfFintype Bool).toMeasure)
          (fun i s => K s (xs i)) (fun i => cell (xs i)) hinj
          (fun i s t h => hlocal s t (xs i) h)
      _ = _ := by simp only [π, havg]
  have hrestrict : P.restrict (covariates ⁻¹' B)ᶜ =
      Q.restrict (covariates ⁻¹' B)ᶜ :=
    (finite_mixture_product_restrict_eq π μ K L n Bᶜ hB.compl hcancel).symm
  have hmap : P.map covariates = Measure.pi (fun _ : Fin n => μ) := by
    dsimp [P, covariates]
    rw [Measure.pi_map_pi (fun _ => measurable_fst.aemeasurable)]
    congr 1
    funext i
    exact Measure.fst_compProd μ L
  change Causalean.Stat.tvDist P Q ≤ _
  calc
    _ ≤ P.real (covariates ⁻¹' B) :=
      tvDist_le_of_restrict_compl_eq P Q _ (hB.preimage hcovariates) hrestrict
    _ = (Measure.pi (fun _ : Fin n => μ)).real B := by
      rw [← hmap, map_measureReal_apply hcovariates hB]
    _ ≤ _ := measure_pi_not_injective_cell_le μ cell hcell n

/-- If [cell assignment is measurable](hyp:hcell), [the number of cells is positive](hyp:hM),
[each cell has probability equal to the reciprocal of that number](hyp:hmass),
[Markov outcome kernels depend on the sign vector only through
the occupied cell's sign](hyp:hlocal),
and [their average over independent fair signs is the same outcome law
at every covariate](hyp:havg),
then [the total variation distance between independent covariate–outcome samples and
their shared-sign mixture is at most the sample size times one less than the sample
size divided by twice the number of cells](goal).
-/
theorem tvDist_shared_sign_mixture_le_uniform
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {M : ℕ}
    (cell : X → Fin M)
    (K : (Fin M → Bool) → Kernel X Y) [∀ s, IsMarkovKernel (K s)]
    (L : Measure Y) [IsProbabilityMeasure L]
    (hlocal : ∀ s t x, s (cell x) = t (cell x) → K s x = K t x)
    (havg : ∀ x,
      (Measure.pi (fun _ : Fin M => (PMF.uniformOfFintype Bool).toMeasure)).bind
        (fun s => K s x) = L)
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hcell : Measurable cell) (hM : 0 < M)
    (hmass : ∀ j : Fin M, μ (cell ⁻¹' {j}) = (M : ℝ≥0∞)⁻¹) (n : ℕ) :
    Causalean.Stat.tvDist (Measure.pi (fun _ : Fin n => μ.prod L))
        ((Measure.pi (fun _ : Fin M => (PMF.uniformOfFintype Bool).toMeasure)).bind
          (fun s => Measure.pi (fun _ : Fin n => μ.compProd (K s)))) ≤
      (n : ℝ) * ((n : ℝ) - 1) / (2 * M) := by
  have h := tvDist_shared_sign_mixture_le_collision μ cell hcell K
    (Kernel.const X L) hlocal havg n
  simp only [Measure.compProd_const] at h
  have hsum : (∑ j : Fin M, (μ.real (cell ⁻¹' {j})) ^ 2) = (M : ℝ)⁻¹ := by
    simp only [measureReal_def, hmass, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hMreal : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
    field_simp
  rw [hsum] at h
  convert h using 1; ring


end Toolkit.Tricks.Statistics.Testing
