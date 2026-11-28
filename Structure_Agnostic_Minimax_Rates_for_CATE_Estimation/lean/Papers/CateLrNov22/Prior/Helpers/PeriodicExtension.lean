module
public import Papers.CateLrNov22.Prior.Helpers.PeriodicParseval

/-! Continuous periodic extension of interior-supported functions, with exact cube values.
Continuity is obtained by the compact cube quotient, not by null-set modification.
-/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped BigOperators
noncomputable section

/-- [The chosen representative of zero on the unit circle is the endpoint one](goal). -/
lemma circleRepresentative_zero :
    PeriodicCubeTransport.circleRepresentative 0 = 1 := by
  apply Subtype.ext
  change (AddCircle.equivIoc 1 0 (0 : UnitAddCircle)).val = 1
  rw [← AddCircle.coe_period (1 : ℝ)]
  exact AddCircle.equivIoc_coe_of_mem (by norm_num)

/-- If [a continuous function vanishes outside the open unit cube](hyp:hsupp),
[replacing a closed-cube point by its chosen torus representative leaves the
function's value unchanged](goal). -/
lemma periodic_representative_cube_value {d : ℕ} (F : C(Euclid d, ℝ))
    (hsupp : Function.support F ⊆ {x | ∀ j, x j ∈ Set.Ioo (0 : ℝ) 1})
    (x : Cube d) :
    F (cubeEuclid d (PeriodicCubeTransport.torusRepresentative (periodicCubeQuotient x))) =
      F (cubeEuclid d x) := by
  classical
  by_cases hx : ∀ j, (x j : ℝ) ≠ 0
  · congr 1
    apply congrArg (cubeEuclid d)
    funext j
    apply Subtype.ext
    exact AddCircle.equivIoc_coe_of_mem
      ⟨lt_of_le_of_ne (x j).property.1 (Ne.symm (hx j)), by
        simpa only [zero_add] using (x j).property.2⟩
  · push Not at hx
    obtain ⟨j, hj⟩ := hx
    have hzero : F (cubeEuclid d x) = 0 := by
      by_contra h
      have hpos := (hsupp h j).1
      simp [cubeEuclid, hj] at hpos
    have hrep : (PeriodicCubeTransport.torusRepresentative (periodicCubeQuotient x) j : ℝ) = 1 := by
      change (PeriodicCubeTransport.circleRepresentative ((x j : ℝ) : UnitAddCircle) : ℝ) = 1
      rw [hj, AddCircle.coe_zero, circleRepresentative_zero]
      rfl
    rw [hzero]
    by_contra h
    have hlt := (hsupp h j).2
    simp [cubeEuclid, hrep] at hlt

/-- If [a continuous function vanishes outside the open unit cube](hyp:hsupp),
[there exists a continuous function invariant under every integer translation
that agrees with it at every point of the closed unit cube](goal). -/
lemma supported_periodic_extension {d : ℕ} (F : C(Euclid d, ℝ))
    (hsupp : Function.support F ⊆ {x | ∀ j, x j ∈ Set.Ioo (0 : ℝ) 1}) :
    ∃ P : C(Euclid d, ℝ),
      (∀ x (z : Fin d → ℤ), P (x+WithLp.toLp 2 (fun j => (z j : ℝ))) = P x) ∧
      ∀ x : Cube d, P (cubeEuclid d x) = F (cubeEuclid d x) := by
  let g : UnitAddTorus (Fin d) → ℝ := fun x =>
    F (cubeEuclid d (PeriodicCubeTransport.torusRepresentative x))
  have hg : Continuous g := by
    apply (periodicCubeQuotient_isQuotientMap d).continuous_iff.mpr
    have heq : g ∘ periodicCubeQuotient = fun x => F (cubeEuclid d x) :=
      funext (periodic_representative_cube_value F hsupp)
    rw [heq]
    unfold cubeEuclid
    fun_prop
  let P : C(Euclid d, ℝ) := ⟨g ∘ periodicEuclidQuotient, by
    apply hg.comp
    unfold periodicEuclidQuotient
    fun_prop⟩
  refine ⟨P, ?_, ?_⟩
  · intro x z
    apply congrArg g
    funext j
    change (((x j + (z j : ℝ)) : ℝ) : UnitAddCircle) = ((x j : ℝ) : UnitAddCircle)
    rw [AddCircle.coe_add]
    have hz : (((z j : ℝ)) : UnitAddCircle) = 0 := by
      apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
      exact ⟨z j, by simp⟩
    rw [hz, add_zero]
  · exact periodic_representative_cube_value F hsupp

/-- If [two continuous functions agree at every point of the closed unit cube](hyp:h),
[their periodic Fourier coefficients agree at every integer frequency](goal). -/
lemma periodic_coefficient_eq_of_cube_eq {d : ℕ} (F P : C(Euclid d, ℝ))
    (h : ∀ x : Cube d, P (cubeEuclid d x) = F (cubeEuclid d x)) (k : Fin d → ℤ) :
    periodicFourierCoefficient d P k = periodicFourierCoefficient d F k := by
  unfold periodicFourierCoefficient
  simp_rw [h]

/-- If [two continuous functions agree at every point of the closed unit cube](hyp:h),
[their periodic Fourier norms are equal for any real smoothness exponent](goal). -/
lemma periodic_norm_eq_of_cube_eq {d : ℕ} (F P : C(Euclid d, ℝ))
    (h : ∀ x : Cube d, P (cubeEuclid d x) = F (cubeEuclid d x)) (s : ℝ) :
    periodicNorm d s P = periodicNorm d s F := by
  unfold periodicNorm
  simp_rw [periodic_coefficient_eq_of_cube_eq F P h]

end
end Papers.CateLrNov22.Prior
