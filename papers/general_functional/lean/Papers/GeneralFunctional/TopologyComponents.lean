module

public import HamSandwich.SphereOddDegree.BorsukUlam
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Papers.GeneralFunctional.Helpers.PartitionModel

/-!
# Independent proof components for signed-weight bisection

This module proves continuity of the actual signed-integral map without using
any scaffolded theorem. Root owns this file while the scaffolder builds the
other paper interfaces. These components do not certify the complete paper.
-/

public section

open MeasureTheory Filter
open scoped Topology BigOperators

namespace Papers.GeneralFunctional.TopologyComponents

/-- Assume [measurability (`Measurable f`)](hyp:hf). Then [The sign of a measurable real function is measurable](goal).

In notation: `Measurable fun z => (f z).sign`. -/
lemma sign_comp_measurable {Z : Type*} [MeasurableSpace Z]
    {f : Z → ℝ} (hf : Measurable f) :
    Measurable (fun z => Real.sign (f z)) := by
  unfold Real.sign
  exact Measurable.ite (measurableSet_lt hf measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const hf) measurable_const measurable_const)

/-- Assume [`f` is continuous at `a`](hyp:hf); [`f a` differs from `0`](hyp:hne). Then [The sign of the real-valued function is continuous at the specified point](goal). -/
lemma sign_comp_continuousAt {A : Type*} [TopologicalSpace A]
    {f : A → ℝ} {a : A} (hf : ContinuousAt f a) (hne : f a ≠ 0) :
    ContinuousAt (fun b => Real.sign (f b)) a := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · apply (continuousAt_const : ContinuousAt (fun _ : A => (-1 : ℝ)) a).congr
    filter_upwards [hf.eventually (gt_mem_nhds hneg)] with b hb
    exact (Real.sign_of_neg hb).symm
  · apply (continuousAt_const : ContinuousAt (fun _ : A => (1 : ℝ)) a).congr
    filter_upwards [hf.eventually (lt_mem_nhds hpos)] with b hb
    exact (Real.sign_of_pos hb).symm

/-- Assume [measurable bounded family members and null zero sets for every nonzero linear combination (`Assumptions.HamSandwichFunctionFamily μ q f`)](hyp:hf), and [integrability of every weight in the family (`Assumptions.HamSandwichIntegrableWeights μ q w`)](hyp:hw). Then [Null zero sets and an integrable signed weight imply continuity of the
coefficient-sphere integral map, with no positivity or finite-measure premise](goal).

The conclusion in notation is `Continuous (signedIntegralMap μ f w)`. -/
lemma signed_integral_map_continuous {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) {q : ℕ}
    (f : Fin (q + 1) → Z → ℝ) (w : Fin q → Z → ℝ)
    (hf : Assumptions.HamSandwichFunctionFamily μ q f)
    (hw : Assumptions.HamSandwichIntegrableWeights μ q w) :
    Continuous (signedIntegralMap μ f w) := by
  have hcoef (z : Z) : Continuous
      (fun a : Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1 =>
        coefficientFunction f a.val z) := by
    unfold coefficientFunction
    fun_prop
  have hmeas (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1) :
      Measurable (fun z => coefficientFunction f a.val z) := by
    unfold coefficientFunction
    exact Finset.measurable_sum _ (fun k _ => (hf.1 k).1.const_mul _)
  unfold signedIntegralMap
  apply (PiLp.continuous_toLp 2 (fun _ : Fin q => ℝ)).comp
  apply continuous_pi
  intro j
  apply continuous_iff_continuousAt.mpr
  intro a
  apply continuousAt_of_dominated (bound := fun z => ‖w j z‖)
  · exact Eventually.of_forall (fun b =>
      (sign_comp_measurable (hmeas b)).aestronglyMeasurable.mul
        (hw j).aestronglyMeasurable)
  · apply Eventually.of_forall
    intro b
    apply ae_of_all
    intro z
    rcases Real.sign_apply_eq (coefficientFunction f b.val z) with h | h | h <;>
      simp [h]
  · exact (hw j).norm
  · have hnonzero : (fun k => a.val k) ≠ 0 := by
      intro hz
      have hv : a.val = 0 := by
        ext k
        simpa using congrFun hz k
      have hn : ‖a.val‖ = 1 := by simp
      simp [hv] at hn
    have hnull := hf.2 (fun k => a.val k) hnonzero
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with z hz
    apply (sign_comp_continuousAt (hcoef z).continuousAt ?_).mul continuousAt_const
    simpa [coefficientFunction] using hz

/-- [The signed-integral map is odd by the sign and integral negation identities](goal). -/
lemma signed_integral_map_odd {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) {q : ℕ}
    (f : Fin (q + 1) → Z → ℝ) (w : Fin q → Z → ℝ)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1) :
    signedIntegralMap μ f w (-a) = -signedIntegralMap μ f w a := by
  have hneg (z : Z) : coefficientFunction f (-a).val z =
      -coefficientFunction f a.val z := by
    simp [coefficientFunction, neg_mul, Finset.sum_neg_distrib]
  ext j
  change (∫ z, Real.sign (coefficientFunction f (-a).val z) * w j z ∂μ) =
    -(∫ z, Real.sign (coefficientFunction f a.val z) * w j z ∂μ)
  simp_rw [hneg, Real.sign_neg, neg_mul]
  exact integral_neg _

/-- With [bounded measurable functions whose every nonzero real linear combination has a null zero set for `μ (n + 1) f`](hyp:hf); [absolute integrability of each signed weight, with no sign restriction for `μ (n + 1) w`](hyp:hw), [Borsuk–Ulam and oddness give a zero of the actual integral map when
there is at least one weight](goal). -/
lemma signed_integral_map_has_zero {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (n : ℕ)
    (f : Fin (n + 1 + 1) → Z → ℝ) (w : Fin (n + 1) → Z → ℝ)
    (hf : Assumptions.HamSandwichFunctionFamily μ (n + 1) f)
    (hw : Assumptions.HamSandwichIntegrableWeights μ (n + 1) w) :
    ∃ a : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1,
      signedIntegralMap μ f w a = 0 := by
  obtain ⟨a, ha⟩ := SphereOddDegree.borsuk_ulam (n := n)
    ⟨signedIntegralMap μ f w, signed_integral_map_continuous μ f w hf hw⟩
  refine ⟨a, ?_⟩
  change signedIntegralMap μ f w a = signedIntegralMap μ f w (-a) at ha
  rw [signed_integral_map_odd μ f w a] at ha
  ext j
  have hj := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v j) ha
  change (signedIntegralMap μ f w a) j = -(signedIntegralMap μ f w a) j at hj
  change (signedIntegralMap μ f w a) j = 0
  linarith

/-- Assume [measurability of `g`](hyp:hg), and [integrability expressed by `Integrable w μ`](hyp:hw), and [the identity `μ {z | g z = 0} = 0`](hyp:hnull), and [the identity `(∫ z, Real.sign (g z) * w z ∂μ) = 0`](hyp:hzero). Then [A zero sign integral bisects a signed integrable weight when the zero set
of the cutting function is null](goal).

The conclusion in notation is `∫ (z : Z) in {z | 0 ≤ g z}, w z ∂μ = 1 / 2 * ∫ (z : Z), w z ∂μ`. -/
lemma half_integral_of_sign_integral_zero {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (g w : Z → ℝ) (hg : Measurable g)
    (hw : Integrable w μ) (hnull : μ {z | g z = 0} = 0)
    (hzero : (∫ z, Real.sign (g z) * w z ∂μ) = 0) :
    (∫ z in {z | 0 ≤ g z}, w z ∂μ) = (1 / 2 : ℝ) * ∫ z, w z ∂μ := by
  let A := {z | 0 ≤ g z}
  have hA : MeasurableSet A := measurableSet_le measurable_const hg
  have hi : Integrable (A.indicator w) μ := hw.indicator hA
  have hid : (fun z => Real.sign (g z) * w z) =ᵐ[μ]
      (fun z => 2 * A.indicator w z - w z) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with z hz
    change g z ≠ 0 at hz
    rcases lt_or_gt_of_ne hz with hneg | hpos
    · simp [A, Real.sign_of_neg hneg, hneg.not_ge]
    · simp [A, Real.sign_of_pos hpos, hpos.le]
      ring
  have heq : (∫ z, Real.sign (g z) * w z ∂μ) =
      2 * (∫ z in A, w z ∂μ) - ∫ z, w z ∂μ := by
    calc
      _ = ∫ z, 2 * A.indicator w z - w z ∂μ := integral_congr_ae hid
      _ = _ := by
        rw [integral_sub (hi.const_mul 2) hw, integral_const_mul,
          integral_indicator hA]
  rw [hzero] at heq
  change (∫ z in A, w z ∂μ) = _
  linarith

/-- With [bounded measurable functions whose every nonzero real linear combination has a null zero set for `μ q f`](hyp:hf); [absolute integrability of each signed weight, with no sign restriction for `μ q w`](hyp:hw), [One nonzero coefficient vector bisects every signed weight: the integral over its nonnegative coefficient-function set is exactly half the total weight integral, including the case of no weights](goal).

Every finite signed family is bisected by one nonzero coefficient vector
under the manuscript's null-zero-set hypothesis, including the empty family. -/
theorem signed_weight_bisection {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (q : ℕ)
    (f : Fin (q + 1) → Z → ℝ) (w : Fin q → Z → ℝ)
    (hf : Assumptions.HamSandwichFunctionFamily μ q f)
    (hw : Assumptions.HamSandwichIntegrableWeights μ q w) :
    ∃ a : Fin (q + 1) → ℝ, a ≠ 0 ∧
      ∀ j, (∫ z in {z | 0 ≤ coefficientFunction f a z}, w j z ∂μ) =
        (1 / 2 : ℝ) * ∫ z, w j z ∂μ := by
  cases q with
  | zero =>
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro h
      exact one_ne_zero (congrFun h (0 : Fin 1))
    · intro j
      exact Fin.elim0 j
  | succ n =>
    obtain ⟨a, ha⟩ := signed_integral_map_has_zero μ n f w hf hw
    have hnonzero : (fun k => a.val k) ≠ 0 := by
      intro hz
      have hv : a.val = 0 := by
        ext k
        simpa using congrFun hz k
      have hn : ‖a.val‖ = 1 := by simp
      simp [hv] at hn
    refine ⟨fun k => a.val k, hnonzero, ?_⟩
    intro j
    have hmeas : Measurable (coefficientFunction f a.val) := by
      unfold coefficientFunction
      exact Finset.measurable_sum _ (fun k _ => (hf.1 k).1.const_mul _)
    have hzero : (∫ z, Real.sign (coefficientFunction f a.val z) * w j z ∂μ) = 0 := by
      have hj := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v j) ha
      simpa [signedIntegralMap] using hj
    exact half_integral_of_sign_integral_zero μ
      (coefficientFunction f a.val) (w j) hmeas (hw j)
      (hf.2 (fun k => a.val k) hnonzero) hzero

/-- With [bounded measurable functions whose every nonzero real linear combination has a null zero set for `μ q f`](hyp:hf); [absolute integrability of each signed weight, with no sign restriction for `μ q w`](hyp:hw), [Iterated signed bisection produces exactly the power-of-two number of
measurable disjoint cells, with complete coverage and equal signed integrals](goal). -/
theorem iterated_signed_bisection {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (q : ℕ)
    (f : Fin (q + 1) → Z → ℝ) (w : Fin q → Z → ℝ)
    (hf : Assumptions.HamSandwichFunctionFamily μ q f)
    (hw : Assumptions.HamSandwichIntegrableWeights μ q w) (m : ℕ) :
    ∃ B : Fin (2 ^ m) → Set Z,
      (∀ j, MeasurableSet (B j)) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (⋃ j, B j) = Set.univ ∧
      ∀ j i, (∫ z in B j, w i z ∂μ) =
        (1 / (2 ^ m : ℕ) : ℝ) * ∫ z, w i z ∂μ := by
  classical
  induction m with
  | zero =>
    refine ⟨fun _ => Set.univ, fun _ => MeasurableSet.univ, ?_, ?_, ?_⟩
    · intro i j hij
      exact (hij (Subsingleton.elim (α := Fin 1) i j)).elim
    · apply Set.eq_univ_of_forall
      intro z
      exact Set.mem_iUnion.mpr ⟨(0 : Fin 1), Set.mem_univ z⟩
    · intro j i
      simp
  | succ m ih =>
    obtain ⟨B, hB, hdis, hcover, hval⟩ := ih
    have hcut : ∀ i : Fin (2 ^ m), ∃ A : Set Z, MeasurableSet A ∧
        ∀ j, (∫ z in A, w j z ∂μ.restrict (B i)) =
          (1 / 2 : ℝ) * ∫ z, w j z ∂μ.restrict (B i) := by
      intro i
      have hfamily : Assumptions.HamSandwichFunctionFamily (μ.restrict (B i)) q f := by
        refine ⟨hf.1, ?_⟩
        intro a ha
        have hle := Measure.restrict_apply_le (μ := μ) (B i)
          {z | ∑ k, a k * f k z = 0}
        rw [hf.2 a ha] at hle
        exact le_antisymm hle bot_le
      have hweights : Assumptions.HamSandwichIntegrableWeights (μ.restrict (B i)) q w :=
        fun j => (hw j).integrableOn
      obtain ⟨a, _, ha⟩ := signed_weight_bisection (μ.restrict (B i)) q f w hfamily hweights
      refine ⟨{z | 0 ≤ coefficientFunction f a z}, ?_, ha⟩
      apply measurableSet_le measurable_const
      unfold coefficientFunction
      exact Finset.measurable_sum _ (fun k _ => (hf.1 k).1.const_mul _)
    choose A hA hsplit using hcut
    let D : (Fin (2 ^ m) × Bool) → Set Z :=
      fun p => B p.1 ∩ if p.2 then A p.1 else (A p.1)ᶜ
    have hD : ∀ p, MeasurableSet (D p) := by
      rintro ⟨i, b⟩
      cases b
      · exact (hB i).inter (hA i).compl
      · exact (hB i).inter (hA i)
    have hDdis : ∀ p p', p ≠ p' → Disjoint (D p) (D p') := by
      rintro ⟨i, b⟩ ⟨j, c⟩ hne
      by_cases hij : i = j
      · subst j
        apply Set.disjoint_left.mpr
        intro z hz hz'
        cases b <;> cases c
        · exact hne rfl
        · exact hz.2 hz'.2
        · exact hz'.2 hz.2
        · exact hne rfl
      · exact (hdis i j hij).mono Set.inter_subset_left Set.inter_subset_left
    have hDcover : (⋃ p, D p) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro z
      have hz : z ∈ ⋃ i, B i := by rw [hcover]; trivial
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
      by_cases hzA : z ∈ A i
      · exact Set.mem_iUnion.mpr ⟨(i, true), hi, hzA⟩
      · exact Set.mem_iUnion.mpr ⟨(i, false), hi, hzA⟩
    have hfactor : (1 / (2 ^ (m + 1) : ℕ) : ℝ) =
        (1 / 2 : ℝ) * (1 / (2 ^ m : ℕ) : ℝ) := by
      simp [Nat.pow_succ, Nat.cast_mul, mul_inv_rev, one_div]
    have hDval : ∀ p j, (∫ z in D p, w j z ∂μ) =
        (1 / (2 ^ (m + 1) : ℕ) : ℝ) * ∫ z, w j z ∂μ := by
      rintro ⟨i, b⟩ j
      have hleft : (∫ z in B i ∩ A i, w j z ∂μ) =
          (1 / 2 : ℝ) * ∫ z in B i, w j z ∂μ := by
        simpa only [Measure.restrict_restrict (hA i), Set.inter_comm] using hsplit i j
      have hright : (∫ z in B i ∩ (A i)ᶜ, w j z ∂μ) =
          (1 / 2 : ℝ) * ∫ z in B i, w j z ∂μ := by
        have hsum := integral_add_compl (μ := μ.restrict (B i)) (hA i)
          ((hw j).integrableOn (s := B i))
        have hc : (∫ z in (A i)ᶜ, w j z ∂μ.restrict (B i)) =
            (1 / 2 : ℝ) * ∫ z, w j z ∂μ.restrict (B i) := by
          linarith [hsplit i j]
        simpa only [Measure.restrict_restrict (hA i).compl, Set.inter_comm] using hc
      have hchild : (∫ z in D (i, b), w j z ∂μ) =
          (1 / 2 : ℝ) * ∫ z in B i, w j z ∂μ := by
        cases b
        · exact hright
        · exact hleft
      rw [hchild, hval i j, hfactor]
      ring
    let e : (Fin (2 ^ m) × Bool) ≃ Fin (2 ^ (m + 1)) :=
      Fintype.equivFinOfCardEq (by simp [Nat.pow_succ])
    let B' : Fin (2 ^ (m + 1)) → Set Z := fun j => D (e.symm j)
    refine ⟨B', fun j => hD (e.symm j), ?_, ?_, fun j i => hDval (e.symm j) i⟩
    · intro i j hij
      exact hDdis (e.symm i) (e.symm j) (fun h => hij (e.symm.injective h))
    · apply Set.eq_univ_of_forall
      intro z
      have hz : z ∈ ⋃ p, D p := by rw [hDcover]; trivial
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hz
      apply Set.mem_iUnion.mpr
      refine ⟨e p, ?_⟩
      simpa only [B', Equiv.symm_apply_apply] using hp

end Papers.GeneralFunctional.TopologyComponents
