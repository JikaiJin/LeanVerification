module

public import Papers.CateLrNov22.Prior.Helpers.CubePolynomialAverage
public import Papers.CateLrNov22.Prior.Helpers.PeriodicParseval
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral

/-! Local averaging over a convex-combination copy of the cube.
The L2 estimate uses only values on the original cube. -/

@[expose] public section

namespace Papers.CateLrNov22.Prior.CubePolynomialAverage

open MeasureTheory
open LegendreBounds.WeightedPolynomial
open scoped ENNReal

noncomputable section

/-- [The Euclidean image of the coordinatewise unit cube is exactly the closed
unit cube in Euclidean space](goal). -/
lemma cubeEuclid_range_closed (d : ℕ) :
    Set.range (cubeEuclid d) = {z : Euclid d | ∀ j, z j ∈ Set.Icc (0 : ℝ) 1} := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact fun j => (x j).property
  · intro hz
    refine ⟨fun j => ⟨z j, hz j⟩, ?_⟩
    ext j
    rfl

/-- [The closed unit cube in any finite-dimensional Euclidean space is compact](goal). -/
lemma cube_closed_isCompact (d : ℕ) :
    IsCompact {z : Euclid d | ∀ j, z j ∈ Set.Icc (0 : ℝ) 1} := by
  rw [← cubeEuclid_range_closed]
  have hc : Continuous (cubeEuclid d) := by unfold cubeEuclid; fun_prop
  simpa only [Set.image_univ] using isCompact_univ.image hc

/-- If [every coordinate of the second point lies between zero and one](hyp:hz),
and the averaging weight is [nonnegative](hyp:heps) and [at most one](hyp:heps1),
then [its convex combination with a point of the unit cube also has every
coordinate between zero and one](goal). -/
lemma cube_convex_combination_mem (d : ℕ) (x : Cube d) (z : Euclid d)
    (hz : ∀ j, z j ∈ Set.Icc (0 : ℝ) 1) (eps : ℝ) (heps : 0 ≤ eps) (heps1 : eps ≤ 1) :
    ∀ j, ((1 - eps) • cubeEuclid d x + eps • z) j ∈ Set.Icc (0 : ℝ) 1 := by
  intro j
  change 0 ≤ (1 - eps) * (x j : ℝ) + eps * z j ∧
    (1 - eps) * (x j : ℝ) + eps * z j ≤ 1
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr heps1) (x j).property.1)
      (mul_nonneg heps (hz j).1)
  · have hleft := mul_le_mul_of_nonneg_left (x j).property.2 (sub_nonneg.mpr heps1)
    have hright := mul_le_mul_of_nonneg_left (hz j).2 heps
    nlinarith

/-- For a continuous real function and a point of the unit cube, if the averaging
scale is [positive](hyp:heps) and [at most one](hyp:heps1), then [the integral of
the squared function over the contracted cube, parametrized by the unit cube,
is at most the original cube integral multiplied by the inverse d-th power
of the scale](goal). -/
lemma cube_local_L2 (d : ℕ) (F : C(Euclid d, ℝ)) (x : Cube d)
    (eps : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1) :
    (∫ y : Cube d, (F ((1 - eps) • cubeEuclid d x + eps • cubeEuclid d y)) ^ 2
      ∂cubeMeasure d) ≤
      (eps ^ d)⁻¹ * ∫ y : Cube d, (F (cubeEuclid d y)) ^ 2 ∂cubeMeasure d := by
  let B : Set (Euclid d) := {z | ∀ j, z j ∈ Set.Icc (0 : ℝ) 1}
  let T : Euclid d → Euclid d := fun z => (1 - eps) • cubeEuclid d x + eps • z
  let g : Euclid d → ℝ := B.indicator (fun z => (F z) ^ 2)
  have hB : IsCompact B := cube_closed_isCompact d
  have hgi : Integrable g :=
    ((F.continuous.pow 2).continuousOn.integrableOn_compact hB).integrable_indicator
      hB.measurableSet
  have hg0 (z : Euclid d) : 0 ≤ g z := by
    exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) z
  have hTi : Integrable (fun z => g (T z)) :=
    (hgi.comp_add_left ((1 - eps) • cubeEuclid d x)).comp_smul heps.ne'
  have hTmem (z : Euclid d) (hz : z ∈ B) : T z ∈ B :=
    cube_convex_combination_mem d x z hz eps heps.le heps1
  have hc : Continuous (cubeEuclid d) := by unfold cubeEuclid; fun_prop
  have hinj : Function.Injective (cubeEuclid d) := by
    intro a b hab
    funext j
    exact Subtype.ext (congrArg (fun z : Euclid d => z j) hab)
  have hemb := (hc.isClosedEmbedding hinj).measurableEmbedding
  have hscale : (∫ z, g (T z)) = (eps ^ d)⁻¹ * ∫ z, g z := by
    have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (Euclid d))
      (fun z => g ((1 - eps) • cubeEuclid d x + z)) eps (hR := heps.le)
    simpa only [T, Euclid, finrank_euclideanSpace_fin, smul_eq_mul,
      integral_add_left_eq_self] using h
  have horiginal : (∫ z, g z) = ∫ y : Cube d, (F (cubeEuclid d y)) ^ 2
      ∂cubeMeasure d := by
    rw [← cube_integral_supported g (fun z hz => by
      change B.indicator (fun w => (F w) ^ 2) z = 0
      exact Set.indicator_of_notMem (show z ∉ B from hz) _)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun y => Set.indicator_of_mem
      (show cubeEuclid d y ∈ B from fun j => (y j).property)
      (fun w : Euclid d => (F w) ^ 2))
  calc
    _ = ∫ z in B, (F (T z)) ^ 2 :=
      (cubeEuclid_measurePreserving d).integral_comp hemb _
    _ = ∫ z in B, g (T z) := by
      apply setIntegral_congr_fun hB.measurableSet
      intro z hz
      change (F (T z)) ^ 2 = B.indicator (fun w => (F w) ^ 2) (T z)
      exact (Set.indicator_of_mem (hTmem z hz) (fun w : Euclid d => (F w) ^ 2)).symm
    _ ≤ ∫ z, g (T z) := setIntegral_le_integral hTi
      (Filter.Eventually.of_forall (fun z => hg0 (T z)))
    _ = _ := by rw [hscale, horiginal]

/-- For a continuous real function, if the averaging scale is [positive](hyp:heps)
and [at most one](hyp:heps1), then [the square of its polynomial-kernel local
average at any cube point is at most the cube integral of its square times
$(m+1)^{2d}$ and the inverse d-th power of the scale](goal). -/
lemma cube_local_average_sq (d m : ℕ) (F : C(Euclid d, ℝ)) (x : Cube d)
    (eps : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1) :
    (∫ y : Cube d, evaluationKernel d m x y *
      F ((1 - eps) • cubeEuclid d x + eps • cubeEuclid d y) ∂cubeMeasure d) ^ 2 ≤
      (((m : ℝ) + 1) ^ d) ^ 2 * (eps ^ d)⁻¹ *
        ∫ y : Cube d, (F (cubeEuclid d y)) ^ 2 ∂cubeMeasure d := by
  let K : Cube d → ℝ := evaluationKernel d m x
  let G : Cube d → ℝ := fun y => F ((1 - eps) • cubeEuclid d x + eps • cubeEuclid d y)
  have hc : Continuous (cubeEuclid d) := by unfold cubeEuclid; fun_prop
  have hK : MemLp K 2 (cubeMeasure d) :=
    continuous_cube_memLp d K (continuous_evaluationKernel d m x) 2
  have hG : MemLp G 2 (cubeMeasure d) :=
    continuous_cube_memLp d G
      (F.continuous.comp (continuous_const.add (hc.const_smul eps))) 2
  have he : inner ℝ (hK.toLp K) (hG.toLp G) =
      ∫ y, K y * G y ∂cubeMeasure d := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hK.coeFn_toLp, hG.coeFn_toLp] with y hKy hGy
    simp [hKy, hGy, mul_comm]
  have hcs := pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm (hK.toLp K) (hG.toLp G)) 2
  rw [sq_abs, mul_pow, he, norm_toLp_sq_eq_integral_sq d K hK,
    norm_toLp_sq_eq_integral_sq d G hG] at hcs
  calc
    _ ≤ (∫ y, K y ^ 2 ∂cubeMeasure d) * ∫ y, G y ^ 2 ∂cubeMeasure d := hcs
    _ ≤ (((m : ℝ) + 1) ^ d) ^ 2 * ∫ y, G y ^ 2 ∂cubeMeasure d :=
      mul_le_mul_of_nonneg_right (integral_evaluationKernel_sq_le d m x)
        (integral_nonneg (fun _ => sq_nonneg _))
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (cube_local_L2 d F x eps heps heps1) (sq_nonneg (((m : ℝ) + 1) ^ d))

/-- For a continuous real function, if the averaging scale is [positive](hyp:heps)
and [at most one](hyp:heps1), then [the absolute polynomial-kernel local average
at any cube point is at most its cube L2 norm times $(m+1)^d$ and the scale
raised to $-d/2$](goal). -/
lemma cube_local_average_abs (d m : ℕ) (F : C(Euclid d, ℝ)) (x : Cube d)
    (eps : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1) :
    |∫ y : Cube d, evaluationKernel d m x y *
      F ((1 - eps) • cubeEuclid d x + eps • cubeEuclid d y) ∂cubeMeasure d| ≤
      ((m : ℝ) + 1) ^ d * eps ^ (-(d : ℝ) / 2) *
        Real.sqrt (∫ y : Cube d, (F (cubeEuclid d y)) ^ 2 ∂cubeMeasure d) := by
  have hi : 0 ≤ ∫ y : Cube d, (F (cubeEuclid d y)) ^ 2 ∂cubeMeasure d :=
    integral_nonneg (fun _ => sq_nonneg _)
  have he : (eps ^ (-(d : ℝ) / 2)) ^ 2 = (eps ^ d)⁻¹ := by
    calc
      _ = eps ^ ((-(d : ℝ) / 2) * 2) := by
        simpa only [Real.rpow_two] using
          (Real.rpow_mul heps.le (-(d : ℝ) / 2) 2).symm
      _ = eps ^ (-(d : ℝ)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_neg heps.le, Real.rpow_natCast]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, mul_pow, he, Real.sq_sqrt hi]
  exact cube_local_average_sq d m F x eps heps heps1

end
end Papers.CateLrNov22.Prior.CubePolynomialAverage
