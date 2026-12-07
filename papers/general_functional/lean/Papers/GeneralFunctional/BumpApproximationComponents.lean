module
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.SimpleFunc
public import Papers.GeneralFunctional.Helpers.ModulationMeasures
public import Papers.GeneralFunctional.Helpers.MainDirections
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Tactic.Linarith

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Classical

namespace Papers.GeneralFunctional.BumpApproximationComponents.DenseKernel

/-- Assume [density of the indicated subset (`Dense ↑S`)](hyp:hS); [the equality `F x = 0`](hyp:hx). Then [A dense linear subspace remains dense after imposing finitely many continuous linear constraints](goal).

In notation: `x ∈ closure {y | y ∈ S ∧ F y = 0}`. -/
lemma dense_subspace_kernel_correction
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (S : Submodule ℝ E) (hS : Dense (S : Set E)) (F : E →L[ℝ] G)
    (x : E) (hx : F x = 0) :
    x ∈ closure {y : E | y ∈ S ∧ F y = 0} := by
  classical
  let W : Submodule ℝ G := S.map F.toLinearMap
  have hClosed : IsClosed (F ⁻¹' (W : Set G)) :=
    W.closed_of_finiteDimensional.preimage F.continuous
  have hIn : closure (S : Set E) ⊆ F ⁻¹' (W : Set G) :=
    closure_minimal (fun y hy => ⟨y,hy,rfl⟩) hClosed
  have hF (y : E) : F y ∈ W := hIn (hS y)
  let T : S →ₗ[ℝ] W := (F.toLinearMap.comp S.subtype).codRestrict W
    (fun y => ⟨y.1,y.2,rfl⟩)
  have hSurj : Function.Surjective T := by
    rintro ⟨y,hy⟩
    obtain ⟨z,hz,hEq⟩ := hy
    refine ⟨⟨z,hz⟩,?_⟩
    exact Subtype.ext hEq
  obtain ⟨R,hR⟩ := T.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hSurj)
  have hRc : Continuous R := R.continuous_of_finiteDimensional
  let FW : E →L[ℝ] W := F.codRestrict W hF
  have hRight (y : W) : F (R y : E) = (y : G) := by
    have h := congrArg (fun L : W →ₗ[ℝ] W => L y) hR
    exact congrArg Subtype.val h
  let K : E → E := fun y => y - (R (FW y) : E)
  have hK : Continuous K :=
    continuous_id.sub (continuous_subtype_val.comp (hRc.comp FW.continuous))
  have hKx : K x = x := by
    have hWx : FW x = 0 := Subtype.ext hx
    simp [K,hWx]
  have hKS : K '' (S : Set E) ⊆ {y : E | y ∈ S ∧ F y = 0} := by
    rintro y ⟨z,hz,rfl⟩
    refine ⟨S.sub_mem hz (R (FW z)).property,?_⟩
    change F (z - (R (FW z) : E)) = 0
    rw [map_sub,hRight]
    exact sub_self (F z)
  have hClosure := mem_closure_image hK.continuousAt (hS x)
  rw [hKx] at hClosure
  exact closure_mono hKS hClosure

end Papers.GeneralFunctional.BumpApproximationComponents.DenseKernel

namespace Papers.GeneralFunctional.BumpApproximationComponents.SimpleApprox

/-- Assume [measurability of `ψ`](hyp:hψ), and [the quantified bounds and implications `∀ x, |ψ x| ≤ C`](hyp:hBound), and [positivity `0 < ε`](hyp:hε). Then [Bounded measurable real functions admit uniform finite-range approximations; centering is handled separately](goal).

The conclusion in notation is `∃ f, ∀ (x : X), |f x - ψ x| ≤ ε`. -/
lemma bounded_simple_uniform_approx {X : Type*} [MeasurableSpace X]
    (ψ : X → ℝ) (hψ : Measurable ψ) (C : ℝ) (hBound : ∀ x, |ψ x| ≤ C)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ f : SimpleFunc X ℝ, ∀ x, |f x - ψ x| ≤ ε := by
  classical
  let q : X → ℤ := fun x => Int.floor (ψ x / ε)
  have hqm : Measurable q := (hψ.div_const ε).floor
  have hqFinite : (Set.range q).Finite := by
    apply (Set.finite_Icc (Int.floor (-C / ε)) (Int.floor (C / ε))).subset
    rintro n ⟨x,rfl⟩
    exact ⟨Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp (hBound x)).1 hε.le),
      Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp (hBound x)).2 hε.le)⟩
  let fq : SimpleFunc X ℤ := ⟨q,fun n => hqm (measurableSet_singleton n),hqFinite⟩
  refine ⟨fq.map (fun n : ℤ => ε * (n : ℝ)),?_⟩
  intro x
  change |ε * (Int.floor (ψ x / ε) : ℝ) - ψ x| ≤ ε
  have hLow := (le_div_iff₀ hε).mp (Int.floor_le (ψ x / ε))
  have hHigh := (div_lt_iff₀ hε).mp (Int.lt_floor_add_one (ψ x / ε))
  apply abs_le.mpr
  constructor <;> nlinarith

end Papers.GeneralFunctional.BumpApproximationComponents.SimpleApprox

namespace Papers.GeneralFunctional.BumpApproximationComponents.Uniform

/-- For [the underlying type `X`](hyp:X), [Counting measure makes equality and the essential supremum pointwise, while retaining the original measurable functions](goal). -/
noncomputable abbrev CountingLinf (X : Type*) [MeasurableSpace X] :=
  Lp ℝ ∞ (Measure.count : Measure X)

/-- [The bound `‖↑↑u x‖ ≤ ‖u‖` holds](goal). -/
lemma counting_pointwise_bound {X : Type*} [MeasurableSpace X] (u : CountingLinf X) :
    ∀ x, ‖(u : X → ℝ) x‖ ≤ ‖u‖ := by
  have hEq : lpNorm (u : X → ℝ) ∞ (Measure.count : Measure X) = ‖u‖ := by
    rw [← toReal_eLpNorm (Lp.memLp u).aestronglyMeasurable,Lp.norm_def]
  simpa only [hEq] using
    (Measure.ae_count_iff.mp (ae_le_lpNorm_exponent_top (Lp.memLp u)))

/-- Assume [nonnegativity `0 ≤ C`](hyp:hC), and [the represented uniform-space function u has norm at most C at every point](hyp:hBound). Then [The norm under counting measure is at most the stated bound C](goal).

The conclusion in notation is `‖u‖ ≤ C`. -/
lemma counting_norm_le {X : Type*} [MeasurableSpace X] (u : CountingLinf X)
    (C : ℝ) (hC : 0 ≤ C) (hBound : ∀ x, ‖(u : X → ℝ) x‖ ≤ C) : ‖u‖ ≤ C := by
  rw [Lp.norm_def,eLpNorm_exponent_top]
  exact ENNReal.toReal_le_of_le_ofReal hC
    (eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall hBound))

/-- Assume [the underlying type `X`](hyp:X). Then [Finite-range measurable functions form a real linear subspace in the uniform norm](goal). -/
noncomputable def finiteRangeSubspace (X : Type*) [MeasurableSpace X] :
    Submodule ℝ (CountingLinf X) where
  carrier := {u | (Set.range (u : X → ℝ)).Finite}
  zero_mem' := by
    have hEq : ((0 : CountingLinf X) : X → ℝ) = fun _ => 0 :=
      funext (Measure.ae_count_iff.mp (Lp.coeFn_zero ℝ ∞ (Measure.count : Measure X)))
    change (Set.range ((0 : CountingLinf X) : X → ℝ)).Finite
    rw [hEq]
    exact finite_range_const
  add_mem' := by
    intro u v hu hv
    change (Set.range ((u+v : CountingLinf X) : X → ℝ)).Finite
    apply ((hu.prod hv).image (fun p : ℝ × ℝ => p.1+p.2)).subset
    rintro y ⟨x,rfl⟩
    refine ⟨((u : X → ℝ) x,(v : X → ℝ) x),⟨⟨x,rfl⟩,⟨x,rfl⟩⟩,?_⟩
    exact (Measure.ae_count_iff.mp (Lp.coeFn_add u v) x).symm
  smul_mem' := by
    intro c u hu
    change (Set.range ((c • u : CountingLinf X) : X → ℝ)).Finite
    apply (hu.image (fun r : ℝ => c*r)).subset
    rintro y ⟨x,rfl⟩
    refine ⟨(u : X → ℝ) x,⟨x,rfl⟩,?_⟩
    simpa only [Pi.smul_apply,smul_eq_mul] using
      (Measure.ae_count_iff.mp (Lp.coeFn_smul c u) x).symm

/-- [Measurable finite-range functions are dense for the genuine uniform norm on the original measurable space](goal). -/
lemma finiteRangeSubspace_dense {X : Type*} [MeasurableSpace X] :
    Dense (finiteRangeSubspace X : Set (CountingLinf X)) := by
  intro u
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hHalf : 0 < ε / 2 := half_pos hε
  obtain ⟨f,hf⟩ := BumpApproximationComponents.SimpleApprox.bounded_simple_uniform_approx
    (u : X → ℝ) (Lp.stronglyMeasurable u).measurable ‖u‖
    (fun x => by simpa only [Real.norm_eq_abs] using counting_pointwise_bound u x) (ε/2) hHalf
  have hFBound (x : X) : ‖f x‖ ≤ ‖u‖ + ε/2 := by
    calc
      ‖f x‖ ≤ ‖f x-(u : X → ℝ) x‖ + ‖(u : X → ℝ) x‖ := norm_le_norm_sub_add _ _
      _ ≤ ε/2 + ‖u‖ := add_le_add (by simpa only [Real.norm_eq_abs] using hf x) (counting_pointwise_bound u x)
      _ = _ := add_comm _ _
  have hFLp : MemLp (f : X → ℝ) ∞ (Measure.count : Measure X) :=
    memLp_top_of_bound f.measurable.aestronglyMeasurable (‖u‖ + ε/2) (Filter.Eventually.of_forall hFBound)
  let v : CountingLinf X := hFLp.toLp f
  have hV (x : X) : (v : X → ℝ) x = f x := Measure.ae_count_iff.mp hFLp.coeFn_toLp x
  have hVS : v ∈ finiteRangeSubspace X := by
    change (Set.range (v : X → ℝ)).Finite
    rw [show (v : X → ℝ) = (f : X → ℝ) from funext hV]
    exact f.finite_range
  have hDiff (x : X) : ‖((v-u : CountingLinf X) : X → ℝ) x‖ ≤ ε/2 := by
    have hSub := Measure.ae_count_iff.mp (Lp.coeFn_sub v u) x
    rw [hSub]
    change ‖(v : X → ℝ) x-(u : X → ℝ) x‖ ≤ ε/2
    rw [hV x]
    simpa only [Real.norm_eq_abs] using hf x
  refine ⟨v,hVS,?_⟩
  rw [dist_comm,dist_eq_norm]
  exact (counting_norm_le (v-u) (ε/2) hHalf.le hDiff).trans_lt (half_lt_self hε)

/-- Assume [`ψ` belongs to L`∞` under `(Measure.count : Measure X)`](hyp:hψ); [`F (hψ.toLp ψ)` equals `0`](hyp:hCenter); [`ε` is positive](hyp:hε). Then [Uniform finite-range approximations can satisfy any finite family of continuous linear constraints exactly, including dependent or zero constraints](goal). -/
lemma centered_uniform_finite_range {X G : Type*} [MeasurableSpace X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (ψ : X → ℝ) (hψ : MemLp ψ ∞ (Measure.count : Measure X))
    (F : CountingLinf X →L[ℝ] G) (hCenter : F (hψ.toLp ψ) = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v : CountingLinf X, Measurable (v : X → ℝ) ∧
      (Set.range (v : X → ℝ)).Finite ∧ F v = 0 ∧ ∀ x, |(v : X → ℝ) x-ψ x| < ε := by
  let u : CountingLinf X := hψ.toLp ψ
  have hClosure := BumpApproximationComponents.DenseKernel.dense_subspace_kernel_correction
    (finiteRangeSubspace X) finiteRangeSubspace_dense F u hCenter
  obtain ⟨v,hv,hDist⟩ := Metric.mem_closure_iff.mp hClosure ε hε
  have hNear : ‖v-u‖ < ε := by
    rw [← dist_eq_norm,dist_comm]
    exact hDist
  have hU (x : X) : (u : X → ℝ) x = ψ x := Measure.ae_count_iff.mp hψ.coeFn_toLp x
  refine ⟨v,(Lp.stronglyMeasurable v).measurable,hv.1,hv.2,?_⟩
  intro x
  have hBound := counting_pointwise_bound (v-u) x
  have hSub := Measure.ae_count_iff.mp (Lp.coeFn_sub v u) x
  rw [hSub] at hBound
  change |(v : X → ℝ) x-(u : X → ℝ) x| ≤ ‖v-u‖ at hBound
  rw [hU x] at hBound
  exact hBound.trans_lt hNear

/-- Assume [measurability of `projection`](hyp:hProjection), and [integrability expressed by `Integrable g μ`](hyp:hg). Then [Every uniform-space function has a genuinely integrable pairing with an integrable direction density](goal).

The conclusion in notation is `Integrable (fun o => ↑↑u (projection o) * g o) μ`. -/
lemma weighted_integrable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure Ω) (projection : Ω → X) (hProjection : Measurable projection)
    (g : Ω → ℝ) (hg : Integrable g μ) (u : CountingLinf X) :
    Integrable (fun o => (u : X → ℝ) (projection o) * g o) μ := by
  exact hg.bdd_mul ((Lp.stronglyMeasurable u).measurable.comp hProjection).aestronglyMeasurable
    (Filter.Eventually.of_forall fun o => counting_pointwise_bound u (projection o))

/-- With [measurability of `projection`](hyp:hProjection); [absolute integrability of `g` under `μ`](hyp:hg), [The exact identity `∫ (o : Ω), ↑↑(u + v) (projection o) * g o ∂μ = ∫ (o : Ω), ↑↑u (projection o) * g o ∂μ + ∫ (o : Ω), ↑↑v (projection o) * g o ∂μ` holds](goal). -/
lemma weighted_integral_add {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure Ω) (projection : Ω → X) (hProjection : Measurable projection)
    (g : Ω → ℝ) (hg : Integrable g μ) (u v : CountingLinf X) :
    (∫ o, ((u+v : CountingLinf X) : X → ℝ) (projection o) * g o ∂μ) =
      (∫ o, (u : X → ℝ) (projection o) * g o ∂μ) +
        ∫ o, (v : X → ℝ) (projection o) * g o ∂μ := by
  calc
    _ = ∫ o, (u : X → ℝ) (projection o) * g o + (v : X → ℝ) (projection o) * g o ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun o => by
        dsimp only
        rw [Measure.ae_count_iff.mp (Lp.coeFn_add u v) (projection o)]
        exact add_mul _ _ _
    _ = _ := integral_add (weighted_integrable μ projection hProjection g hg u)
      (weighted_integrable μ projection hProjection g hg v)

/-- [Scalar multiplication of an L2 function pulls out of its weighted projected integral](goal).

In notation: `∫ (o : Ω), ↑↑(c • u) (projection o) * g o ∂μ = c * ∫ (o : Ω), ↑↑u (projection o) * g o ∂μ`. -/
lemma weighted_integral_smul {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure Ω) (projection : Ω → X) (g : Ω → ℝ) (c : ℝ) (u : CountingLinf X) :
    (∫ o, ((c • u : CountingLinf X) : X → ℝ) (projection o) * g o ∂μ) =
      c * ∫ o, (u : X → ℝ) (projection o) * g o ∂μ := by
  calc
    _ = ∫ o, c * ((u : X → ℝ) (projection o) * g o) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun o => by
        dsimp only
        rw [Measure.ae_count_iff.mp (Lp.coeFn_smul c u) (projection o)]
        exact mul_assoc _ _ _
    _ = _ := integral_const_mul _ _

/-- Assume [`projection` is measurable](hyp:hProjection); [`g` is integrable under `μ`](hyp:hg). Then [The norm of the weighted pullback integral is at most the integral of `‖g‖` times the uniform norm of `u`](goal). -/
lemma weighted_integral_norm_bound {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure Ω) (projection : Ω → X) (hProjection : Measurable projection)
    (g : Ω → ℝ) (hg : Integrable g μ) (u : CountingLinf X) :
    ‖∫ o, (u : X → ℝ) (projection o) * g o ∂μ‖ ≤ (∫ o, ‖g o‖ ∂μ) * ‖u‖ := by
  calc
    _ ≤ ∫ o, ‖(u : X → ℝ) (projection o) * g o‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ o, ‖u‖ * ‖g o‖ ∂μ := by
      apply integral_mono_ae (weighted_integrable μ projection hProjection g hg u).norm (hg.norm.const_mul ‖u‖)
      exact Filter.Eventually.of_forall fun o => by
        dsimp only
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (counting_pointwise_bound u (projection o)) (norm_nonneg _)
    _ = ‖u‖ * (∫ o, ‖g o‖ ∂μ) := integral_const_mul _ _
    _ = _ := mul_comm _ _

/-- For [the observation reference measure `μ`](hyp:μ), [the measurable observation-to-covariate map `projection`](hyp:projection), [measurability of the projection `hProjection`](hyp:hProjection), [the integrable signed-density weight `g`](hyp:g), [integrability of the signed-density weight `hg`](hyp:hg), define [the real linear functional taking a bounded measurable function u to the integral of u composed with projection times g under μ](goal).

The signed-mass pairing is linear on bounded measurable functions. -/
noncomputable def weightedIntegralLinear {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure Ω) (projection : Ω → X) (hProjection : Measurable projection)
    (g : Ω → ℝ) (hg : Integrable g μ) : CountingLinf X →ₗ[ℝ] ℝ where
  toFun := fun u => ∫ o, (u : X → ℝ) (projection o) * g o ∂μ
  map_add' := weighted_integral_add μ projection hProjection g hg
  map_smul' := fun c u => weighted_integral_smul μ projection g c u

/-- For [the measure `μ` on `Ω`](hyp:μ); [the function `projection` with input and output type `Ω → X`](hyp:projection); [measurability of `projection`](hyp:hProjection); [the function `g` with input and output type `Ω → ℝ`](hyp:g); [absolute integrability of `g` under `μ`](hyp:hg), [Integrability of the direction density supplies continuity of the actual mass constraint in the uniform norm](goal). -/
noncomputable def weightedIntegralCLM {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure Ω) (projection : Ω → X) (hProjection : Measurable projection)
    (g : Ω → ℝ) (hg : Integrable g μ) : CountingLinf X →L[ℝ] ℝ :=
  (weightedIntegralLinear μ projection hProjection g hg).mkContinuous (∫ o, ‖g o‖ ∂μ)
    (weighted_integral_norm_bound μ projection hProjection g hg)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint weightedIntegralCLM_apply in BumpApproximationComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [`projection` is measurable](hyp:hProjection); [`g` is integrable under `μ`](hyp:hg). Then [Applying the weighted-integral continuous linear map to `u` gives the integral of the pullback of `u` times `g`](goal). -/
lemma weightedIntegralCLM_apply {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure Ω) (projection : Ω → X) (hProjection : Measurable projection)
    (g : Ω → ℝ) (hg : Integrable g μ) (u : CountingLinf X) :
    weightedIntegralCLM μ projection hProjection g hg u =
      ∫ o, (u : X → ℝ) (projection o) * g o ∂μ := by rfl

/-- Assume [measurability of `π`](hyp:hπ), and [measurability of `κ`](hyp:hκ), and [integrability expressed by `Integrable g μ`](hyp:hg), and [integrability expressed by `Integrable k ν`](hyp:hk), and [measurability of `ψ`](hyp:hψ), and [the quantified bounds and implications `∀ x, |ψ x| ≤ C`](hyp:hBound), and [the identity `(∫ o, ψ (π o) * g o ∂μ) = 0`](hyp:hG), and [the identity `(∫ z, ψ (κ z) * k z ∂ν) = 0`](hyp:hK), and [positivity `0 < ε`](hyp:hε). Then [Finite-range measurable multipliers approximate any bounded centered multiplier while preserving both actual signed-mass integrals exactly](goal).

The conclusion in notation is `∃ φ, Measurable φ ∧ (Set.range φ).Finite ∧ ∫ (o : Ω), φ (π o) * g o ∂μ = 0 ∧ ∫ (z : Δ), φ (κ z) * k z ∂ν = 0 ∧ (∀ (x : X), |φ x - ψ x| < ε) ∧ ∀ (x : X), |φ x| ≤ C + ε`. -/
lemma two_mass_centered_finite_range {X Ω Δ : Type*}
    [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Δ]
    (μ : Measure Ω) (ν : Measure Δ) (π : Ω → X) (κ : Δ → X)
    (hπ : Measurable π) (hκ : Measurable κ) (g : Ω → ℝ) (k : Δ → ℝ)
    (hg : Integrable g μ) (hk : Integrable k ν)
    (ψ : X → ℝ) (hψ : Measurable ψ) (C : ℝ) (hBound : ∀ x, |ψ x| ≤ C)
    (hG : (∫ o, ψ (π o) * g o ∂μ) = 0) (hK : (∫ z, ψ (κ z) * k z ∂ν) = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ φ : X → ℝ, Measurable φ ∧ (Set.range φ).Finite ∧
      (∫ o, φ (π o) * g o ∂μ) = 0 ∧ (∫ z, φ (κ z) * k z ∂ν) = 0 ∧
      (∀ x, |φ x-ψ x| < ε) ∧ ∀ x, |φ x| ≤ C+ε := by
  have hψLp : MemLp ψ ∞ (Measure.count : Measure X) :=
    memLp_top_of_bound hψ.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hBound x)
  let F : CountingLinf X →L[ℝ] ℝ × ℝ :=
    (weightedIntegralCLM μ π hπ g hg).prod (weightedIntegralCLM ν κ hκ k hk)
  have hF : F (hψLp.toLp ψ) = 0 := by
    apply Prod.ext
    · change (∫ o, (hψLp.toLp ψ : X → ℝ) (π o) * g o ∂μ) = 0
      calc
        _ = ∫ o, ψ (π o) * g o ∂μ := integral_congr_ae (Filter.Eventually.of_forall fun o => by
          rw [Measure.ae_count_iff.mp hψLp.coeFn_toLp (π o)])
        _ = 0 := hG
    · change (∫ z, (hψLp.toLp ψ : X → ℝ) (κ z) * k z ∂ν) = 0
      calc
        _ = ∫ z, ψ (κ z) * k z ∂ν := integral_congr_ae (Filter.Eventually.of_forall fun z => by
          rw [Measure.ae_count_iff.mp hψLp.coeFn_toLp (κ z)])
        _ = 0 := hK
  obtain ⟨v,hm,hFinite,hCenter,hNear⟩ := centered_uniform_finite_range ψ hψLp F hF ε hε
  refine ⟨(v : X → ℝ),hm,hFinite,congrArg Prod.fst hCenter,congrArg Prod.snd hCenter,hNear,?_⟩
  intro x
  calc
    |(v : X → ℝ) x| ≤ |(v : X → ℝ) x-ψ x| + |ψ x| := by
      simpa only [Real.norm_eq_abs] using norm_le_norm_sub_add ((v : X → ℝ) x) (ψ x)
    _ ≤ ε+C := add_le_add (hNear x).le (hBound x)
    _ = _ := add_comm _ _

/-- Assume [absolute integrability (`Integrable d.1 ((μ₁.prod μ₂).prod μW)`)](hyp:hg); [absolute integrability (`Integrable d.2 (μ₁.prod μ₂)`)](hyp:hk); [measurability (`Measurable ψ`)](hyp:hψ); [the quantified bounds `∀ (x : Z₁), |ψ x| ≤ C`](hyp:hBound); [zero total mass of both raw signed density directions (`RawCentered μ₁ μ₂ μW (modulateRaw ψ d)`)](hyp:hCenter); [positivity of `ε`](hyp:hε). Then [The original signed-measure centering predicate is preserved exactly by uniformly close finite-range multipliers](goal).

In notation: `∃ φ, Measurable φ ∧ (Set.range φ).Finite ∧ RawCentered μ₁ μ₂ μW (modulateRaw φ d) ∧ (∀ (x : Z₁), |φ x - ψ x| < ε) ∧ ∀ (x : Z₁), |φ x| ≤ C + ε`. -/
lemma raw_centered_finite_range {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (d : RawDirection (Z₁ × Z₂) W)
    (hg : Integrable d.1 ((μ₁.prod μ₂).prod μW)) (hk : Integrable d.2 (μ₁.prod μ₂))
    (ψ : Z₁ → ℝ) (hψ : Measurable ψ) (C : ℝ) (hBound : ∀ x, |ψ x| ≤ C)
    (hCenter : RawCentered μ₁ μ₂ μW (modulateRaw ψ d)) (ε : ℝ) (hε : 0 < ε) :
    ∃ φ : Z₁ → ℝ, Measurable φ ∧ (Set.range φ).Finite ∧
      RawCentered μ₁ μ₂ μW (modulateRaw φ d) ∧
      (∀ x, |φ x-ψ x| < ε) ∧ ∀ x, |φ x| ≤ C+ε := by
  have hIG := bounded_modulation_integrable ((μ₁.prod μ₂).prod μW) d.1
    (fun o => ψ o.1.1) hg (hψ.comp (measurable_fst.comp measurable_fst)) C (fun o => hBound o.1.1)
  have hIK := bounded_modulation_integrable (μ₁.prod μ₂) d.2
    (fun z => ψ z.1) hk (hψ.comp measurable_fst) C (fun z => hBound z.1)
  have hG := (signed_density_zero_mass_iff ((μ₁.prod μ₂).prod μW) _ hIG).mp hCenter.1
  have hK := (signed_density_zero_mass_iff (μ₁.prod μ₂) _ hIK).mp hCenter.2
  obtain ⟨φ,hm,hFinite,hφG,hφK,hNear,hφBound⟩ := two_mass_centered_finite_range
    ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    (fun o : (Z₁ × Z₂) × W => o.1.1) (fun z : Z₁ × Z₂ => z.1)
    (measurable_fst.comp measurable_fst) measurable_fst d.1 d.2 hg hk ψ hψ C hBound hG hK ε hε
  refine ⟨φ,hm,hFinite,?_,hNear,hφBound⟩
  constructor
  · exact (signed_density_zero_mass_iff ((μ₁.prod μ₂).prod μW) _
      (bounded_modulation_integrable ((μ₁.prod μ₂).prod μW) d.1 (fun o => φ o.1.1)
        hg (hm.comp (measurable_fst.comp measurable_fst)) (C+ε) (fun o => hφBound o.1.1))).mpr hφG
  · exact (signed_density_zero_mass_iff (μ₁.prod μ₂) _
      (bounded_modulation_integrable (μ₁.prod μ₂) d.2 (fun z => φ z.1)
        hk (hm.comp measurable_fst) (C+ε) (fun z => hφBound z.1))).mpr hφK

/-- [The exactly constrained finite-range classes are dense inside the entire constrained uniform space](goal). -/
lemma constrained_finiteRange_dense {X G : Type*} [MeasurableSpace X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (F : CountingLinf X →L[ℝ] G) :
    Dense {u : LinearMap.ker F.toLinearMap |
      (Set.range ((u : CountingLinf X) : X → ℝ)).Finite} := by
  intro u
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hClosure := BumpApproximationComponents.DenseKernel.dense_subspace_kernel_correction
    (finiteRangeSubspace X) finiteRangeSubspace_dense F (u : CountingLinf X) u.property
  obtain ⟨v,hv,hDist⟩ := Metric.mem_closure_iff.mp hClosure ε hε
  refine ⟨⟨v,hv.2⟩,hv.1,?_⟩
  change dist (u : CountingLinf X) v < ε
  exact hDist

/-- Assume [continuity (`Continuous f`)](hyp:hf); [continuity (`Continuous g`)](hyp:hg); [the pointwise identities or nonvanishing requirements `∀ (u : ↥(↑F).ker), (Set.range ↑↑↑u).Finite → f u = g u`](hyp:hEqual). Then [Continuous operator identities proved on exactly centered finite-range multipliers hold for every centered bounded multiplier](goal).

In notation: `f = g`. -/
lemma continuous_eq_of_constrained_finiteRange {X G Y : Type*} [MeasurableSpace X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [TopologicalSpace Y] [T2Space Y]
    (F : CountingLinf X →L[ℝ] G)
    (f g : LinearMap.ker F.toLinearMap → Y) (hf : Continuous f) (hg : Continuous g)
    (hEqual : ∀ u : LinearMap.ker F.toLinearMap,
      (Set.range ((u : CountingLinf X) : X → ℝ)).Finite → f u = g u) : f = g := by
  have hOn : Set.EqOn f g {u : LinearMap.ker F.toLinearMap |
      (Set.range ((u : CountingLinf X) : X → ℝ)).Finite} := hEqual
  have hClosed := hOn.closure hf hg
  funext u
  exact hClosed (constrained_finiteRange_dense F u)

end Papers.GeneralFunctional.BumpApproximationComponents.Uniform
