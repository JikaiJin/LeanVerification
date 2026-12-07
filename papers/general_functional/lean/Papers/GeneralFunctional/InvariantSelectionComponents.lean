module
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section
open Matrix MeasureTheory
open scoped Matrix
namespace Papers.GeneralFunctional.InvariantSelectionComponents
/-- [Define a real three-vector to be a function from Fin 3 to the real numbers](goal). -/
abbrev Vec3 := Fin 3 → ℝ

/-- For [the three-dimensional row vector `u`](hyp:u), define [the vector (1,0,0) when the first two coordinates of u both vanish, and (−u₁,u₀,0) otherwise](goal).

An explicit nonzero vector perpendicular to one row, including the zero row. -/
noncomputable def perp (u : Vec3) : Vec3 :=
  if u 0 = 0 ∧ u 1 = 0 then ![1, 0, 0] else ![-u 1, u 0, 0]

/-- [The perpendicular vector of the specified nonzero vector is nonzero](goal).

The conclusion in notation is `InvariantSelectionComponents.perp u ≠ 0`. -/
lemma perp_ne_zero (u : Vec3) : perp u ≠ 0 := by
  classical
  unfold perp
  split_ifs with h
  · intro hz
    have he := congrFun hz (0 : Fin 3)
    simp at he
  · intro hz
    apply h
    constructor
    · simpa using congrFun hz (1 : Fin 3)
    · simpa using congrFun hz (0 : Fin 3)

/-- [The exact identity `u ⬝ᵥ InvariantSelectionComponents.perp u = 0` holds](goal). -/
lemma dot_perp (u : Vec3) : u ⬝ᵥ perp u = 0 := by
  classical
  rw [Matrix.vec3_dotProduct]
  by_cases h : u 0 = 0 ∧ u 1 = 0
  · simp only [perp, if_pos h]
    change u 0 * 1 + u 1 * 0 + u 2 * 0 = 0
    simp [h.1]
  · simp only [perp, if_neg h]
    change u 0 * (-u 1) + u 1 * u 0 + u 2 * 0 = 0
    ring

/-- Assume [`u` differs from `0`](hyp:hu); [`u ⨯₃ v` equals `0`](hyp:hc). Then [The second vector has zero dot product with the perpendicular of the first](goal). -/
lemma dot_perp_of_cross_zero (u v : Vec3) (hu : u ≠ 0) (hc : u ⨯₃ v = 0) :
    v ⬝ᵥ perp u = 0 := by
  classical
  by_cases h : u 0 = 0 ∧ u 1 = 0
  · have hu2 : u 2 ≠ 0 := by
      intro h2
      apply hu
      ext i
      fin_cases i <;> simp_all
    have hmul : u 2 * v 0 = 0 := by
      have he := congrFun hc (1 : Fin 3)
      simpa [cross_apply, h.1] using he
    have hv0 : v 0 = 0 := (mul_eq_zero.mp hmul).resolve_left hu2
    rw [Matrix.vec3_dotProduct]
    simp only [perp, if_pos h]
    change v 0 * 1 + v 1 * 0 + v 2 * 0 = 0
    simp only [mul_one, mul_zero, add_zero]
    exact hv0
  · have hdet : u 0 * v 1 - u 1 * v 0 = 0 := by
      simpa [cross_apply] using congrFun hc (2 : Fin 3)
    rw [Matrix.vec3_dotProduct]
    simp only [perp, if_neg h]
    change v 0 * (-u 1) + v 1 * u 0 + v 2 * 0 = 0
    nlinarith

/-- For [the parameter `u, v` in `InvariantSelectionComponents.Vec3`](hyp:u,v), [Finite rank cases give an explicit nonzero vector annihilated by two rows](goal). -/
noncomputable def rawKernel (u v : Vec3) : Vec3 :=
  if u ⨯₃ v = 0 then (if u = 0 then perp v else perp u) else u ⨯₃ v

/-- [The raw kernel vector is nonzero](goal). -/
lemma rawKernel_ne_zero (u v : Vec3) : rawKernel u v ≠ 0 := by
  classical
  unfold rawKernel
  split_ifs with hc hu
  · exact perp_ne_zero _
  · exact perp_ne_zero _
  · exact hc

/-- [The raw kernel vector is orthogonal to its first input row](goal).

In notation: `u ⬝ᵥ InvariantSelectionComponents.rawKernel u v = 0`. -/
lemma dot_rawKernel_left (u v : Vec3) : u ⬝ᵥ rawKernel u v = 0 := by
  classical
  by_cases hc : u ⨯₃ v = 0
  · by_cases hu : u = 0
    · simp [rawKernel, hu]
    · simpa [rawKernel, hc, hu] using dot_perp u
  · simp [rawKernel, hc]

/-- [The raw kernel vector is orthogonal to its right argument](goal).

The conclusion in notation is `v ⬝ᵥ InvariantSelectionComponents.rawKernel u v = 0`. -/
lemma dot_rawKernel_right (u v : Vec3) : v ⬝ᵥ rawKernel u v = 0 := by
  classical
  by_cases hc : u ⨯₃ v = 0
  · by_cases hu : u = 0
    · simpa [rawKernel, hc, hu] using dot_perp v
    · simpa [rawKernel, hc, hu] using dot_perp_of_cross_zero u v hu hc
  · simp [rawKernel, hc]

/-- For [the parameter `u, v` in `InvariantSelectionComponents.Vec3`](hyp:u,v), [Scaling by one plus the norm keeps the selected vector nonzero and
uniformly bounded without dividing by a possibly vanishing norm](goal). -/
noncomputable def boundedKernel (u v : Vec3) : Vec3 :=
  (1 + ‖rawKernel u v‖)⁻¹ • rawKernel u v

/-- [The bounded kernel vector is nonzero](goal). -/
lemma boundedKernel_ne_zero (u v : Vec3) : boundedKernel u v ≠ 0 := by
  unfold boundedKernel
  apply smul_ne_zero
  · exact inv_ne_zero (ne_of_gt (by positivity))
  · exact rawKernel_ne_zero u v

/-- [The bounded-kernel vector has norm at most one](goal). -/
lemma norm_boundedKernel_le (u v : Vec3) : ‖boundedKernel u v‖ ≤ 1 := by
  have hp : 0 < 1 + ‖rawKernel u v‖ := by positivity
  rw [boundedKernel, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp,
    inv_mul_eq_div]
  exact (div_le_one hp).mpr (by linarith)

/-- [The bounded kernel vector is orthogonal to its first input row](goal).

In notation: `u ⬝ᵥ InvariantSelectionComponents.boundedKernel u v = 0`. -/
lemma dot_boundedKernel_left (u v : Vec3) : u ⬝ᵥ boundedKernel u v = 0 := by
  simp only [boundedKernel, dotProduct_smul, dot_rawKernel_left, smul_zero]

/-- [The bounded kernel vector is orthogonal to its right argument](goal).

The conclusion in notation is `v ⬝ᵥ InvariantSelectionComponents.boundedKernel u v = 0`. -/
lemma dot_boundedKernel_right (u v : Vec3) : v ⬝ᵥ boundedKernel u v = 0 := by
  simp only [boundedKernel, dotProduct_smul, dot_rawKernel_right, smul_zero]

variable {Z : Type*} [MeasurableSpace Z]

/-- Assume [measurability of `u`](hyp:hu). Then [Taking the perpendicular vector preserves measurability](goal).

The conclusion in notation is `Measurable fun z => InvariantSelectionComponents.perp (u z)`. -/
lemma measurable_perp (u : Z → Vec3) (hu : Measurable u) :
    Measurable (fun z => perp (u z)) := by
  classical
  have hui (i : Fin 3) : Measurable (fun z => u z i) := (measurable_pi_apply i).comp hu
  have hm : MeasurableSet {z | u z 0 = 0 ∧ u z 1 = 0} :=
    (measurableSet_eq_fun (hui 0) measurable_const).inter
      (measurableSet_eq_fun (hui 1) measurable_const)
  have hrot : Measurable (fun z => ![-u z 1, u z 0, (0 : ℝ)]) := by
    apply measurable_pi_lambda
    intro i
    fin_cases i
    · change Measurable (fun z => -u z 1)
      exact (hui 1).neg
    · change Measurable (fun z => u z 0)
      exact hui 0
    · exact measurable_const
  exact Measurable.ite hm measurable_const hrot

/-- Assume [measurability (`Measurable u`)](hyp:hu); [measurability (`Measurable v`)](hyp:hv). Then [The cross product of two measurable vector functions is measurable](goal).

In notation: `Measurable fun z => (crossProduct (u z)) (v z)`. -/
lemma measurable_cross (u v : Z → Vec3) (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun z => u z ⨯₃ v z) := by
  have hui (i : Fin 3) : Measurable (fun z => u z i) := (measurable_pi_apply i).comp hu
  have hvi (i : Fin 3) : Measurable (fun z => v z i) := (measurable_pi_apply i).comp hv
  apply measurable_pi_lambda
  intro i
  fin_cases i
  · change Measurable (fun z => u z 1 * v z 2 - u z 2 * v z 1)
    exact ((hui 1).mul (hvi 2)).sub ((hui 2).mul (hvi 1))
  · change Measurable (fun z => u z 2 * v z 0 - u z 0 * v z 2)
    exact ((hui 2).mul (hvi 0)).sub ((hui 0).mul (hvi 2))
  · change Measurable (fun z => u z 0 * v z 1 - u z 1 * v z 0)
    exact ((hui 0).mul (hvi 1)).sub ((hui 1).mul (hvi 0))

/-- With [measurability of `u`](hyp:hu); [measurability of `v`](hyp:hv), [The function `fun z => InvariantSelectionComponents.rawKernel (u z) (v z)` is measurable](goal). -/
lemma measurable_rawKernel (u v : Z → Vec3) (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun z => rawKernel (u z) (v z)) := by
  classical
  have hc := measurable_cross u v hu hv
  have hm : MeasurableSet {z | u z ⨯₃ v z = 0} := measurableSet_eq_fun hc measurable_const
  have hm0 : MeasurableSet {z | u z = 0} := measurableSet_eq_fun hu measurable_const
  exact Measurable.ite hm
    (Measurable.ite hm0 (measurable_perp v hv) (measurable_perp u hu)) hc

/-- Assume [`u` is measurable](hyp:hu); [`v` is measurable](hyp:hv). Then [The bounded-kernel construction is measurable in its parameter](goal). -/
lemma measurable_boundedKernel (u v : Z → Vec3) (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun z => boundedKernel (u z) (v z)) := by
  have hk := measurable_rawKernel u v hu hv
  exact ((measurable_const.add hk.norm).inv).smul hk

/-- With [measurability of `u`](hyp:hu); [measurability of `v`](hyp:hv), [Two measurable rows in three coordinates admit a measurable, uniformly
bounded nonzero annihilator, even where their rank changes](goal). -/
theorem exists_measurable_bounded_kernel (u v : Z → Vec3)
    (hu : Measurable u) (hv : Measurable v) :
    ∃ w : Z → Vec3, Measurable w ∧ (∀ z, w z ≠ 0) ∧
      (∀ z, u z ⬝ᵥ w z = 0 ∧ v z ⬝ᵥ w z = 0) ∧
      (∀ z i, |w z i| ≤ 1) := by
  refine ⟨fun z => boundedKernel (u z) (v z), measurable_boundedKernel u v hu hv,
    fun z => boundedKernel_ne_zero _ _, fun z => ?_, fun z i => ?_⟩
  · exact ⟨dot_boundedKernel_left _ _, dot_boundedKernel_right _ _⟩
  · simpa only [Real.norm_eq_abs] using
      (norm_le_pi_norm (boundedKernel (u z) (v z)) i).trans (norm_boundedKernel_le _ _)

end Papers.GeneralFunctional.InvariantSelectionComponents
