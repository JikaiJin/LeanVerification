module
public import Papers.CateLrNov22.Prior.Helpers.CubeNativeExtension
public import Papers.CateLrNov22.Prior.Helpers.CubeLocalAverage
public import Papers.CateLrNov22.Prior.Helpers.PeriodicParseval
public import Papers.CateLrNov22.Prior.Helpers.TiledNative
public import Papers.CateLrNov22.Prior.Helpers.LocalizedPacketFromTiling
public import Mathlib.Analysis.Convex.Measure

/-! Transfer actual native packets to the cube RKHS, preserving norms and laws. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory StatLean.NonparametricStatistics
open scoped ENNReal BigOperators InnerProductSpace
noncomputable section

/-- [Every whole-space native RKHS function restricts to a cube-native function
that agrees at every embedded cube point and has no larger native norm](goal). -/
lemma cubeNative_restrict_exists {d : ℕ} (Phi : Euclid d → ℝ)
    [Fact (IsKernelFun (fun x y => Phi (x-y)))] (F : WholeNative d Phi) :
    ∃ f : CubeNativeH d Phi, ‖f‖ ≤ ‖F‖ ∧ ∀ x, f x = F (cubeEuclid d x) := by
  letI : Fact (IsKernelFun (fun x y : Cube d => Phi (cubeEuclid d x-cubeEuclid d y))) :=
    ⟨cubeNative_positive d Phi⟩
  let phi : Cube d → WholeNative d Phi := fun x => kernelFun _ (cubeEuclid d x)
  let K := fun x y : Cube d => Phi (cubeEuclid d x-cubeEuclid d y)
  have hK : ∀ x y, ⟪phi x, phi y⟫_ℝ = K x y := by
    intro x y
    rw [← scalarKernel_eq_inner]
    exact congrFun (congrFun (scalarKernel_ofScalarKernel _) _) _
  refine ⟨NativeFourier.RealFeatureNative.realize phi K hK F,
    NativeFourier.RealFeatureNative.realize_norm_le phi K hK F, ?_⟩
  intro x
  rw [NativeFourier.RealFeatureNative.realize_apply]
  exact inner_kernelFun _ _

/-- For a [real function on the closed Euclidean unit cube](hyp:h) that
[belongs to the restricted native RKHS](hyp:hh), [there is a cube-native function
agreeing with it pointwise under the coordinate embedding, whose native norm
is at most its native restriction norm](goal). -/
lemma cubeNative_closed_restriction {d : ℕ} (Phi : Euclid d → ℝ)
    [Fact (IsKernelFun (fun x y => Phi (x-y)))]
    (h : {x : Euclid d | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1} → ℝ)
    (hh : h ∈ matern_rkhs d Phi {x | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1}) :
    ∃ f : CubeNativeH d Phi,
      ‖f‖ ≤ nativeRestrictionNorm d Phi {x | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1} h ∧
      ∀ x, f x = h ⟨cubeEuclid d x, fun j => (x j).property⟩ := by
  obtain ⟨F, hF⟩ := hh
  obtain ⟨f, hfn, hf⟩ := cubeNative_restrict_exists Phi F
  refine ⟨f, ?_, fun x => (hf x).trans (hF ⟨cubeEuclid d x, fun j => (x j).property⟩)⟩
  apply le_csInf
  · exact ⟨‖F‖, F, hF, rfl⟩
  · rintro t ⟨G, hG, rfl⟩
    obtain ⟨g, hgn, hg⟩ := cubeNative_restrict_exists Phi G
    have he : f = g := by
      apply RKHS.ext
      intro x
      exact (hf x).trans ((hF ⟨cubeEuclid d x, fun j => (x j).property⟩).trans ((hG ⟨cubeEuclid d x, fun j => (x j).property⟩).symm.trans (hg x).symm))
    rwa [he]

/-- [The closed Euclidean unit cube, with the embedded uniform cube measure,
satisfies the packet domain assumptions with constant density one and both
density bounds equal to one](goal). -/
lemma cube_closed_packet_domain (d : ℕ) :
    assumption_ti_packet_domain d ((cubeMeasure d).map (cubeEuclid d))
      {x | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1} (fun _ => 1) 1 1 := by
  let B := {x : Euclid d | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1}
  have hcompact : IsCompact B := CubePolynomialAverage.cube_closed_isCompact d
  have hconv : Convex ℝ B := by
    intro x hx y hy a b ha hb hab j
    exact (convex_Icc (0 : ℝ) 1) (hx j) (hy j) ha hb hab
  have hnonempty : (interior B).Nonempty := by
    have hopen : IsOpen {x : Euclid d | ∀ j, x j ∈ Set.Ioo (0 : ℝ) 1} := by
      convert isOpen_iInter_of_finite (fun j : Fin d =>
        (isOpen_Ioo (a := (0 : ℝ)) (b := 1)).preimage (show Continuous (fun x : Euclid d => x j) by fun_prop)) using 1
      ext x
      simp
    have hsub : {x : Euclid d | ∀ j, x j ∈ Set.Ioo (0 : ℝ) 1} ⊆ B :=
      fun x hx j => ⟨(hx j).1.le, (hx j).2.le⟩
    refine ⟨WithLp.toLp 2 (fun _ => (1/2 : ℝ)),
      (hopen.subset_interior_iff.mpr hsub) ?_⟩
    intro j
    norm_num
  refine ⟨hcompact.isBounded, hcompact.isClosed.measurableSet.nullMeasurableSet,
    hnonempty, hconv.addHaar_frontier volume, zero_lt_one, le_rfl, measurable_const,
    (fun _ _ => ⟨le_rfl, le_rfl⟩), ?_⟩
  intro A hA
  rw [(cubeEuclid_measurePreserving d).map_eq, Measure.restrict_apply hA]
  simp only [ENNReal.ofReal_one, lintegral_one, Measure.restrict_apply_univ]

/-- [The coordinate embedding from the coordinatewise unit cube into the
closed Euclidean unit cube preserves the uniform cube measure, when the latter
cube carries the pullback of the embedded Euclidean measure](goal). -/
lemma cube_closed_packet_law (d : ℕ) :
    MeasurePreserving
      (fun x : Cube d => (⟨cubeEuclid d x, fun j => (x j).property⟩ :
        {z : Euclid d | ∀ j, z j ∈ Set.Icc (0 : ℝ) 1}))
      (cubeMeasure d)
      (((cubeMeasure d).map (cubeEuclid d)).comap Subtype.val) := by
  let B := {z : Euclid d | ∀ j, z j ∈ Set.Icc (0 : ℝ) 1}
  let q : Cube d → B := fun x => ⟨cubeEuclid d x, fun j => (x j).property⟩
  have hq : Measurable q := by unfold q cubeEuclid; fun_prop
  refine ⟨hq, ?_⟩
  apply (MeasurableEmbedding.subtype_coe
    (CubePolynomialAverage.cube_closed_isCompact d).isClosed.measurableSet).map_injective
  rw [Measure.map_map measurable_subtype_coe hq,
    ti_design_subtype_map (cube_closed_packet_domain d)]
  rfl

/-- If [the restricted native RKHS on the closed Euclidean unit cube admits
a restriction tiling with exponent p under the embedded uniform cube
measure](hyp:ht), then [the cube-native RKHS admits tiled packets with the same
exponent under the uniform cube measure](goal). -/
lemma cubeNative_tiling_transfer {d : ℕ} (Phi : Euclid d → ℝ)
    [Fact (IsKernelFun (fun x y => Phi (x-y)))] (p : ℝ)
    (ht : restrictionTiling d ((cubeMeasure d).map (cubeEuclid d))
      {x | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1}
      (matern_rkhs d Phi {x | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1})
      (nativeRestrictionNorm d Phi {x | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1}) p) :
    assumption_tiled_packet (cubeMeasure d) (CubeNativeH d Phi) p := by
  classical
  let B := {x : Euclid d | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1}
  let q : Cube d → B := fun x => ⟨cubeEuclid d x, fun j => (x j).property⟩
  let P := ((cubeMeasure d).map (cubeEuclid d)).comap ((↑) : B → Euclid d)
  obtain ⟨tau0, cN, CH, c2, C2, c1, C1, Ci,
    htau0, hcN, hCH, hc2, hC2, hc1, hC1, hCi, ht⟩ := ht
  refine ⟨tau0, cN, CH, c2, C2, c1, C1, Ci,
    htau0, hcN, hCH, hc2, hC2, hc1, hC1, hCi, ?_⟩
  intro tau htau htau0'
  obtain ⟨N, h, hcount, hsingle, hdisjoint, henergy⟩ := ht tau htau htau0'
  have hex (k : Fin N) := cubeNative_closed_restriction Phi (h k) (hsingle k).1
  choose f hfn hf using hex
  have he (k : Fin N) (r : ℝ≥0∞) :
      eLpNorm (fun x => f k x) r (cubeMeasure d) = eLpNorm (h k) r P := by
    simp_rw [hf k]
    exact eLpNorm_comp_measurePreserving (hsingle k).2.2.1.aestronglyMeasurable
      (cube_closed_packet_law d)
  refine ⟨N, f, hcount, ?_, ?_, ?_⟩
  · intro j k hjk
    have hset : MeasurableSet {x : B | h j x ≠ 0 ∧ h k x ≠ 0} :=
      ((hsingle j).2.2.1 (measurableSet_singleton (0 : ℝ))).compl.inter
        ((hsingle k).2.2.1 (measurableSet_singleton (0 : ℝ))).compl
    have hmeasure := (cube_closed_packet_law d).measure_preimage hset.nullMeasurableSet
    have hsets : {x : Cube d | f j x ≠ 0 ∧ f k x ≠ 0} =
        q ⁻¹' {x : B | h j x ≠ 0 ∧ h k x ≠ 0} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_preimage, hf, q]
    rw [hsets, hmeasure]
    exact hdisjoint j k hjk
  · intro k
    rcases hsingle k with ⟨hmem, hn, hm, hlo2, hup2, hlo1, hup1, hinf⟩
    refine ⟨(hfn k).trans hn, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hm' : Measurable (fun x => f k x) := by
        simp_rw [hf k]
        exact hm.comp (cube_closed_packet_law d).measurable
      exact hm'.aestronglyMeasurable
    · change c2*tau ≤ (eLpNorm (fun x => f k x) 2 (cubeMeasure d)).toReal
      rw [he]
      exact hlo2
    · change eLpNorm (fun x => f k x) 2 (cubeMeasure d) ≤ _
      rw [he]
      exact hup2
    · change c1*tau^(1+p) ≤ (eLpNorm (fun x => f k x) 1 (cubeMeasure d)).toReal
      rw [he]
      exact hlo1
    · change eLpNorm (fun x => f k x) 1 (cubeMeasure d) ≤ _
      rw [he]
      exact hup1
    · change eLpNorm (fun x => f k x) ⊤ (cubeMeasure d) ≤ _
      rw [he]
      exact hinf
  · intro b
    choose F hF using (fun k => (hsingle k).1)
    have hmem : (fun x : B => ∑ k, b k * h k x) ∈ matern_rkhs d Phi B := by
      refine ⟨∑ k, b k • F k, ?_⟩
      intro x
      rw [← RKHS.coeCLM_apply, map_sum]
      simp only [Finset.sum_apply, RKHS.coeCLM_apply, RKHS.coe_smul, Pi.smul_apply,
        smul_eq_mul, hF]
    obtain ⟨g, hgn, hg⟩ := cubeNative_closed_restriction Phi _ hmem
    have heq : (∑ k, b k • f k) = g := by
      apply RKHS.ext
      intro x
      rw [← RKHS.coeCLM_apply, map_sum]
      simp only [Finset.sum_apply, RKHS.coeCLM_apply, RKHS.coe_smul, Pi.smul_apply,
        smul_eq_mul, hf, hg]
    rw [heq]
    exact (pow_le_pow_left₀ (norm_nonneg g) hgn 2).trans (henergy b)

/-- If [the kernel and spectral density satisfy the Sobolev kernel assumptions
with smoothness s and the given lower and upper constants](hyp:hkernel), then
[the cube-native RKHS admits tiled packets under the uniform cube measure
with exponent $d/(2s)$](goal). -/
lemma cubeNative_tiled_packet {d : ℕ} (Phi mu : Euclid d → ℝ)
    [Fact (IsKernelFun (fun x y => Phi (x-y)))] (s cMinus cPlus : ℝ)
    (hkernel : assumption_sobolev_as_propti_kernel d Phi mu s cMinus cPlus) :
    assumption_tiled_packet (cubeMeasure d) (CubeNativeH d Phi) ((d : ℝ)/(2*s)) := by
  let PX := (cubeMeasure d).map (cubeEuclid d)
  have hm : Measurable (cubeEuclid d) := by unfold cubeEuclid; fun_prop
  letI : IsProbabilityMeasure PX := Measure.isProbabilityMeasure_map hm.aemeasurable
  exact cubeNative_tiling_transfer Phi _
    (tiled_packet_native Phi mu s cMinus cPlus 1 1 PX
      {x | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1} (fun _ => 1)
      hkernel.1 hkernel.2 (cube_closed_packet_domain d))


end
end Papers.CateLrNov22.Prior
