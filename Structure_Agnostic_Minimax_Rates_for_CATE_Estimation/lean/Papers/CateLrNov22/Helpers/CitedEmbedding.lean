module
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Fourier.Definitions
public import Papers.CateLrNov22.Helpers.Kernel
public import Papers.CateLrNov22.Prior.Helpers.CompactMercerCoordinates
public import Papers.CateLrNov22.Prior.Helpers.GenericMercerCoordinates
public import Papers.CateLrNov22.Prior.Helpers.MercerLower
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Current paper statements over the preserved Prior development. -/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open StatLean.NonparametricStatistics
open scoped ENNReal BigOperators Topology
noncomputable section

/-- For [an RKHS on the cube](hyp:H) [satisfying the kernel setup assumptions](hyp:hk), the [kernel integral operator](goal) maps a population L2 function to its integral against the kernel. -/
def currentIntegralOperator {d : ℕ} (H : Type*) [NormedAddCommGroup H] -- @realizes T_K(independently defined Mercer kernel integral operator)
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
    (hk : Assumptions.rkhsSetup H) : L2 (cubeMeasure d) →L[ℝ] L2 (cubeMeasure d) :=
  StatLean.NonparametricStatistics.mercerCLM (cubeMeasure d) hk.2.1

/-- For [an RKHS on the cube](hyp:H) [satisfying the kernel setup assumptions](hyp:hk), the [embedding into population L2](goal) sends each RKHS function to its almost-everywhere equivalence class as a bounded linear map. -/
def currentEmbedding {d : ℕ} (H : Type*) [NormedAddCommGroup H] -- @realizes I(actual bounded linear inclusion from the RKHS into population L2)
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
    (hk : Assumptions.rkhsSetup H) : H →L[ℝ] L2 (cubeMeasure d) :=
  Prior.CompactMercerCoordinates.embedding (cubeMeasure d) hk.2.1 (kernelBound H)
    (priorKernelSetup H hk).2.2.1 (priorKernelSetup H hk).2.2.2.1

/-- For [a bounded linear operator between real inner product spaces](hyp:I) and [an index](hyp:j) [at least one](hyp:hj), its [approximation number](goal) is the infimum of the operator-norm errors of bounded linear approximations with rank strictly below that index. -/
def approximationNumber {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (I : H →L[ℝ] E) (j : ℕ) (hj : 1 ≤ j) : ℝ :=
  sInf {a : ℝ | ∃ R : H →L[ℝ] E, Module.rank ℝ (LinearMap.range R.toLinearMap) < j ∧ a = ‖I-R‖}

variable {d : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

-- @node: currentEmbedding_eq_kernelL2
/-- Under [the RKHS kernel setup assumptions](hyp:hk), [the embedding of any RKHS function equals its population L2 equivalence class](goal). -/
lemma currentEmbedding_eq_kernelL2 (hk : Assumptions.rkhsSetup H) (f : H) :
    currentEmbedding H hk f = Prior.kernelL2 (cubeMeasure d) f := by
  have hm := Prior.kernel_measurable_memLp H (kernelBound H) (priorKernelSetup H hk) f 2
  have hf : MemLp (fun x => f x) 2 (cubeMeasure d) := ⟨hm.1.aestronglyMeasurable, hm.2⟩
  apply Lp.ext
  filter_upwards [Prior.CompactMercerCoordinates.embedding_ae (cubeMeasure d) hk.2.1
    (kernelBound H) (priorKernelSetup H hk).2.2.1
    (priorKernelSetup H hk).2.2.2.1 f, hf.coeFn_toLp] with x hx hy
  simpa only [currentEmbedding, Prior.kernelL2, dif_pos hf] using hx.trans hy.symm

-- @node: currentEmbedding_adjoint_apply
/-- Under [the RKHS kernel setup assumptions](hyp:hk), [the adjoint embedding evaluated at a cube point equals the integral of the population L2 function against the kernel at that point](goal). -/
lemma currentEmbedding_adjoint_apply (hk : Assumptions.rkhsSetup H)
    (g : L2 (cubeMeasure d)) (x : Cube d) :
    (currentEmbedding H hk).adjoint g x = Prior.integralKernel (H := H) (cubeMeasure d) g x := by
  let hf : ∀ f : H, MemLp (fun x => f x) 2 (cubeMeasure d) := fun f => by
    have hm := Prior.kernel_measurable_memLp H (kernelBound H) (priorKernelSetup H hk) f 2
    exact ⟨hm.1.aestronglyMeasurable, hm.2⟩
  have he : currentEmbedding H hk = Prior.GenericMercer.inclusion
      (cubeMeasure d) hf (kernelBound H) (priorKernelSetup H hk).2.2.2.1 := by
    apply ContinuousLinearMap.ext
    intro f
    exact (currentEmbedding_eq_kernelL2 hk f).trans
      (Prior.GenericMercer.inclusionLinear_eq (cubeMeasure d) hf f).symm
  rw [he]
  exact Prior.GenericMercer.adjoint_apply (cubeMeasure d) hf
    (kernelBound H) (priorKernelSetup H hk).2.2.2.1 g x

-- @node: currentIntegralOperator_factorization
/-- Under [the RKHS kernel setup assumptions](hyp:hk), [the kernel integral operator is the composition of the embedding with its adjoint](goal). -/
lemma currentIntegralOperator_factorization (hk : Assumptions.rkhsSetup H) :
    currentIntegralOperator H hk = (currentEmbedding H hk).comp (currentEmbedding H hk).adjoint := by
  apply ContinuousLinearMap.ext
  intro g
  apply Lp.ext
  filter_upwards [mercerCLM_coeFn_ae hk.2.1 g,
    Prior.CompactMercerCoordinates.embedding_ae (cubeMeasure d) hk.2.1
      (kernelBound H) (priorKernelSetup H hk).2.2.1
      (priorKernelSetup H hk).2.2.2.1 ((currentEmbedding H hk).adjoint g)] with x hx hy
  simpa only [currentIntegralOperator, ContinuousLinearMap.comp_apply, currentEmbedding] using
    hx.trans ((currentEmbedding_adjoint_apply hk g x).symm.trans hy.symm)

-- @node: currentEmbedding_mercer_coefficient
/-- Under [the RKHS kernel setup assumptions](hyp:hk), for an ordered Mercer system, [the population L2 inner product of any Mercer function with any RKHS function equals its eigenvalue times their RKHS inner product](goal). -/
lemma currentEmbedding_mercer_coefficient (hk : Assumptions.rkhsSetup H)
    (data : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer (cubeMeasure d) data})
    (j : ℕ) (f : H) :
    inner ℝ (Prior.kernelL2 (cubeMeasure d) (data.1.2 j))
      (Prior.kernelL2 (cubeMeasure d) f) = data.1.1 j * inner ℝ (data.1.2 j) f := by
  have he : (currentEmbedding H hk).adjoint
      (Prior.kernelL2 (cubeMeasure d) (data.1.2 j)) = data.1.1 j • data.1.2 j := by
    apply RKHS.ext
    intro x
    rw [currentEmbedding_adjoint_apply, data.2.2.2.2.2.1 j x]
    exact (congrFun (RKHS.coe_smul (data.1.2 j) (data.1.1 j)) x).symm
  rw [← currentEmbedding_eq_kernelL2 hk f,
    ← ContinuousLinearMap.adjoint_inner_left, he, inner_smul_left]
  rfl

-- @node: currentEmbedding_finite_rank_approximation
/-- Under [the RKHS kernel setup assumptions](hyp:hk), for an ordered Mercer system and any nonnegative integer, [there is a bounded linear approximation to the embedding of rank at most that integer, with operator-norm error at most the square root of the eigenvalue at that zero-based index](goal). -/
lemma currentEmbedding_finite_rank_approximation (hk : Assumptions.rkhsSetup H)
    (data : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer (cubeMeasure d) data})
    (n : ℕ) :
    ∃ R : H →L[ℝ] L2 (cubeMeasure d),
      Module.rank ℝ (LinearMap.range R.toLinearMap) ≤ n ∧
      ‖currentEmbedding H hk - R‖ ≤ Real.sqrt (data.1.1 n) := by
  classical
  let V : Submodule ℝ H := Submodule.span ℝ (Set.range (fun i : Fin n => data.1.2 i))
  let : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  let I := currentEmbedding H hk
  let R := I.comp V.starProjection
  have hdim : Module.finrank ℝ V ≤ n := by
    exact (finrank_range_le_card (R := ℝ) (fun i : Fin n => data.1.2 i)).trans_eq
      (Fintype.card_fin n)
  refine ⟨R, ?_, ?_⟩
  · have hr := LinearMap.rank_comp_le_right V.orthogonalProjectionOnto.toLinearMap
      (I.comp V.subtypeL).toLinearMap
    exact hr.trans ((LinearMap.rank_le_range V.orthogonalProjectionOnto.toLinearMap).trans
      (by simpa only [← Module.finrank_eq_rank] using (Nat.cast_le (α := Cardinal)).mpr hdim))
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro f
    have htail : ∀ j < n, inner ℝ (Prior.kernelL2 (cubeMeasure d) (data.1.2 j))
        (Prior.kernelL2 (cubeMeasure d) (f - V.starProjection f)) = 0 := by
      intro j hj
      rw [currentEmbedding_mercer_coefficient hk data]
      have hm : data.1.2 j ∈ V := Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
      rw [real_inner_comm, V.starProjection_inner_eq_zero f _ hm, mul_zero]
    have he := Prior.mercer_tail_norm_comparison data n (f - V.starProjection f) htail
    have hc : ‖f - V.starProjection f‖ ≤ ‖f‖ := by
      simpa only [Submodule.starProjection_orthogonal, sub_apply,
        ContinuousLinearMap.id_apply] using Vᗮ.norm_starProjection_apply_le f
    have hs := Real.sq_sqrt (data.2.1 n)
    have hb : ‖Prior.kernelL2 (cubeMeasure d) (f - V.starProjection f)‖ ≤
        Real.sqrt (data.1.1 n) * ‖f‖ := by
      have hc2 := sq_le_sq₀ (norm_nonneg (f - V.starProjection f)) (norm_nonneg f) |>.mpr hc
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
      rw [mul_pow, hs]
      exact he.trans (mul_le_mul_of_nonneg_left hc2 (data.2.1 n))
    change ‖I f - I (V.starProjection f)‖ ≤ _
    rw [← map_sub]
    simpa only [I, currentEmbedding_eq_kernelL2] using hb


-- @node: currentEmbedding_finite_rank_lower
/-- Under [the RKHS kernel setup assumptions](hyp:hk), for an ordered Mercer system and [an index at least one](hyp:hj), if [a bounded linear approximation has rank strictly below that index](hyp:hr), then [its operator-norm error for the embedding is at least the square root of the eigenvalue at the index minus one](goal). -/
lemma currentEmbedding_finite_rank_lower (hk : Assumptions.rkhsSetup H)
    (data : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer (cubeMeasure d) data})
    (j : ℕ) (hj : 1 ≤ j) (R : H →L[ℝ] L2 (cubeMeasure d))
    (hr : Module.rank ℝ (LinearMap.range R.toLinearMap) < j) :
    Real.sqrt (data.1.1 (j-1)) ≤ ‖currentEmbedding H hk - R‖ := by
  let W := LinearMap.range R.toLinearMap
  let : FiniteDimensional ℝ W := Module.rank_lt_aleph0_iff.mp
    (hr.trans Cardinal.natCast_lt_aleph0)
  have hd : Module.finrank ℝ W ≤ j-1 := by
    have h : Module.finrank ℝ W < j := Module.finrank_lt_of_rank_lt hr
    omega
  have h := Prior.mercer_finite_rank_upper (kernelBound H) (priorKernelSetup H hk)
    data (j-1) R.toLinearMap.rangeRestrict hd ‖currentEmbedding H hk - R‖ (by
      intro f hf
      have hz : R f = 0 := congrArg Subtype.val hf
      rw [← currentEmbedding_eq_kernelL2 hk f]
      calc
        ‖currentEmbedding H hk f‖ = ‖(currentEmbedding H hk - R) f‖ := by
          rw [sub_apply, hz, sub_zero]
        _ ≤ _ := ContinuousLinearMap.le_opNorm _ _)
  exact (Real.sqrt_le_iff).mpr ⟨norm_nonneg _, h⟩

-- @node: currentEmbedding_approximationNumber
/-- Under [the RKHS kernel setup assumptions](hyp:hk), for an ordered Mercer system and [an index at least one](hyp:hj), [the eigenvalue at the index minus one equals the square of the embedding's approximation number at that index](goal). -/
lemma currentEmbedding_approximationNumber (hk : Assumptions.rkhsSetup H)
    (data : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer (cubeMeasure d) data})
    (j : ℕ) (hj : 1 ≤ j) :
    data.1.1 (j-1) = (approximationNumber (currentEmbedding H hk) j hj)^2 := by
  let S : Set ℝ := {a | ∃ R : H →L[ℝ] L2 (cubeMeasure d),
    Module.rank ℝ (LinearMap.range R.toLinearMap) < j ∧ a = ‖currentEmbedding H hk - R‖}
  have hne : S.Nonempty := by
    refine ⟨‖currentEmbedding H hk - 0‖, 0, ?_, rfl⟩
    change LinearMap.rank (0 : H →ₗ[ℝ] L2 (cubeMeasure d)) < (j : Cardinal)
    rw [LinearMap.rank_zero]
    exact_mod_cast (show 0 < j by omega)
  have hbd : BddBelow S := ⟨0, by rintro a ⟨R, _, rfl⟩; exact norm_nonneg _⟩
  have hlo : Real.sqrt (data.1.1 (j-1)) ≤ sInf S := by
    apply le_csInf hne
    rintro a ⟨R, hr, rfl⟩
    exact currentEmbedding_finite_rank_lower hk data j hj R hr
  obtain ⟨R, hr, herr⟩ := currentEmbedding_finite_rank_approximation hk data (j-1)
  have hup : sInf S ≤ Real.sqrt (data.1.1 (j-1)) := by
    apply (csInf_le hbd (show ‖currentEmbedding H hk - R‖ ∈ S from
      ⟨R, hr.trans_lt (by exact_mod_cast (show j-1 < j by omega)), rfl⟩)).trans herr
  have he : sInf S = Real.sqrt (data.1.1 (j-1)) := le_antisymm hup hlo
  change data.1.1 (j-1) = (sInf S)^2
  rw [he, Real.sq_sqrt (data.2.1 (j-1))]

-- PRIOR: Papers.CateLrNov22.Prior.CompactMercerCoordinates.embedding_expansion
-- @node: lem:rkhs-embedding-spectrum
/-- In [positive dimension](hyp:hd), under [the Sobolev cube setting](hyp:hsetting), [the native RKHS kernel setup assumptions](hyp:hk), and [the Matérn spectral assumptions](hyp:hspectrum), for an ordered Mercer system, [the kernel integral operator factors as the embedding composed with its adjoint, and every positive-index approximation number squared equals the corresponding Mercer eigenvalue](goal).

Ingo Steinwart and Andreas Christmann (2008), Support Vector Machines, Theorems 4.26 and 4.27; cite:steinwart2008support. Approximation numbers are independently defined by finite-rank approximation. Source: https://doi.org/10.1007/978-0-387-77242-4 -/
lemma Results.rkhsEmbeddingSpectrum (d : ℕ) (hd : 1 ≤ d) (Phi mu : Euclid d → ℝ)
    [Fact (IsKernelFun (fun x y => Phi (x-y)))] (s cm cp : ℝ)
    (PX : Measure (Euclid d)) (Omega : Set (Euclid d))
    (hsetting : Assumptions.sobolevCubeSetting d PX Omega Phi mu s cm cp)
    (hk : Assumptions.rkhsSetup (Prior.CubeNativeH d Phi))
    (hspectrum : Assumptions.maternSpectrum d mu s cm cp)
    (data : {data : (ℕ → ℝ) × (ℕ → Prior.CubeNativeH d Phi) //
      Prior.orderedMercer (cubeMeasure d) data}) :
    let H := Prior.CubeNativeH d Phi
    let I := currentEmbedding H hk
    currentIntegralOperator H hk = I.comp I.adjoint ∧
    ∀ j : ℕ, ∀ hj : 1 ≤ j,
      data.1.1 (j-1) = (approximationNumber I j hj)^2 := by
  refine ⟨currentIntegralOperator_factorization hk, ?_⟩
  intro j hj
  exact currentEmbedding_approximationNumber hk data j hj

end
end Papers.CateLrNov22
