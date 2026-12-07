module
public import Papers.CateLrNov22.Prior.Helpers.Kernel
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-! Mercer coordinates for bounded measurable real RKHS inclusions.
The finite trace bound gives a norm-convergent sum of compact rank-one operators.
Positive spectral data lift to a complete source-space basis under injectivity.
The spectral theorem proof is adapted from StatLean's private Mercer construction;
no topology or separability assumption is added to the design space.
-/
@[expose] public section

namespace Papers.CateLrNov22.Prior.GenericMercer
open MeasureTheory StatLean.NonparametricStatistics
open scoped ENNReal BigOperators InnerProductSpace Topology
noncomputable section
variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
  (μ : Measure X) [IsProbabilityMeasure μ]
  (hfinite : ∀ f : H, MemLp (fun x => f x) 2 μ)

/-- For [a probability design law](hyp:μ), given [square-integrability of every
RKHS function](hyp:hfinite), [the linear inclusion into population L2](goal)
sends each function to its equivalence class under equality almost everywhere. -/
def inclusionLinear : H →ₗ[ℝ] L2 μ where
  toFun f := (hfinite f).toLp (fun x => f x)
  map_add' f g := by
    simpa only [RKHS.coe_add] using (hfinite f).toLp_add (hfinite g)
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [(hfinite (a • f)).coeFn_toLp,
      Lp.coeFn_smul a ((hfinite f).toLp (fun x => f x)), (hfinite f).coeFn_toLp] with x hx hy hz
    change ((hfinite (a • f)).toLp (fun x => (a • f) x)) x = (a • (hfinite f).toLp (fun x => f x)) x
    rw [hx, hy]
    change (a • f) x = a * ((hfinite f).toLp (fun x => f x)) x
    rw [hz]
    exact congrFun (RKHS.coe_smul f a) x

/-- Given square-integrability of every RKHS function, [the
population L2 inclusion of any RKHS function equals that function almost
everywhere under the design law](goal). -/
lemma inclusionLinear_ae (f : H) :
    inclusionLinear μ hfinite f =ᵐ[μ] (fun x => f x) := (hfinite f).coeFn_toLp

/-- Given square-integrability of every RKHS function, [the
linear population L2 inclusion agrees with the kernel L2 map on every RKHS
function](goal). -/
lemma inclusionLinear_eq (f : H) :
    inclusionLinear μ hfinite f = kernelL2 μ f := by
  simp only [kernelL2, dif_pos (hfinite f)]
  rfl

/-- If [the square root of the kernel diagonal is everywhere at most
kappa](hyp:hdiag), [the absolute value of any RKHS function at any point is
at most the absolute value of kappa times its RKHS norm](goal). -/
lemma evaluation_bound (κ : ℝ)
    (hdiag : ∀ x, Real.sqrt (scalarKernel H x x) ≤ κ) (f : H) (x : X) :
    ‖f x‖ ≤ |κ| * ‖f‖ := by
  have hk : ‖kernelFun H x‖ ≤ |κ| := by
    rw [show ‖kernelFun H x‖ = Real.sqrt (scalarKernel H x x) by
      rw [scalarKernel_eq_inner, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]]
    exact (hdiag x).trans (le_abs_self κ)
  exact (norm_apply_le f x).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg f))

/-- Given square-integrability of every RKHS function, if
[the square root of the kernel diagonal is everywhere at most kappa](hyp:hdiag),
[each function's population L2 norm is at most the absolute value of kappa
times its RKHS norm](goal). -/
lemma inclusionLinear_bound (κ : ℝ)
    (hdiag : ∀ x, Real.sqrt (scalarKernel H x x) ≤ κ) (f : H) :
    ‖inclusionLinear μ hfinite f‖ ≤ |κ| * ‖f‖ := by
  have h := Lp.norm_le_of_ae_bound (mul_nonneg (abs_nonneg κ) (norm_nonneg f))
    (show ∀ᵐ x ∂μ, ‖inclusionLinear μ hfinite f x‖ ≤ |κ| * ‖f‖ from by
      filter_upwards [inclusionLinear_ae μ hfinite f] with x hx
      rw [hx]
      exact evaluation_bound κ hdiag f x)
  simpa only [measureUnivNNReal, measure_univ, ENNReal.toNNReal_one, NNReal.one_rpow,
    NNReal.coe_one, Real.one_rpow, mul_one, one_mul] using h

/-- For [a probability design law](hyp:μ), [square-integrability of every RKHS
function](hyp:hfinite), [a real bound kappa](hyp:κ), and [an everywhere bound
of kappa on the square root of the kernel diagonal](hyp:hdiag), [the continuous
population L2 inclusion](goal) sends each RKHS function to its L2 equivalence class. -/
def inclusion (κ : ℝ) (hdiag : ∀ x, Real.sqrt (scalarKernel H x x) ≤ κ) :
    H →L[ℝ] L2 μ :=
  (inclusionLinear μ hfinite).mkContinuous |κ| (inclusionLinear_bound μ hfinite κ hdiag)

/-- Given square-integrability of every RKHS function, [the
squared population L2 norm of any RKHS function is the integral of its square
under the design law](goal). -/
lemma inclusion_norm_sq (f : H) :
    ‖inclusionLinear μ hfinite f‖^2 = ∫ x, (f x)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [inclusionLinear_ae μ hfinite f] with x hx
  simp only [hx, RCLike.inner_apply, conj_trivial, pow_two]

/-- Given square-integrability of every RKHS function,
[an orthonormal family in the RKHS](hyp:hv), and [an everywhere bound of kappa
on the square root of the kernel diagonal](hyp:hdiag), [the sum of squared
population L2 norms over any finite subset of the family is at most the square
of the absolute value of kappa](goal). -/
lemma trace_finite_sum {I : Type*} {v : I → H} (hv : Orthonormal ℝ v)
    (κ : ℝ) (hdiag : ∀ x, Real.sqrt (scalarKernel H x x) ≤ κ) (s : Finset I) :
    ∑ i ∈ s, ‖inclusionLinear μ hfinite (v i)‖^2 ≤ |κ|^2 := by
  have hint (i : I) : Integrable (fun x => (v i x)^2) μ := by
    apply ((hfinite (v i)).integrable_mul (hfinite (v i))).congr
    exact ae_of_all μ (fun x => (pow_two (v i x)).symm)
  simp_rw [inclusion_norm_sq]
  rw [← integral_finsetSum s (fun i _ => hint i)]
  calc
    _ ≤ ∫ _ : X, |κ|^2 ∂μ := by
      apply integral_mono_ae (integrable_finsetSum s (fun i _ => hint i)) (integrable_const _)
      filter_upwards [] with x
      have hb := hv.sum_inner_products_le (kernelFun H x) (s := s)
      have hk : ‖kernelFun H x‖ ≤ |κ| := by
        rw [show ‖kernelFun H x‖ = Real.sqrt (scalarKernel H x x) by
          rw [scalarKernel_eq_inner, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]]
        exact (hdiag x).trans (le_abs_self κ)
      have he (i : I) : ‖inner ℝ (v i) (kernelFun H x)‖^2 = (v i x)^2 := by
        rw [real_inner_comm, inner_kernelFun]
        exact sq_abs _
      simp_rw [he] at hb
      exact hb.trans (pow_le_pow_left₀ (norm_nonneg _) hk 2)
    _ = _ := by simp

/-- Given square-integrability of every RKHS function,
[an orthonormal family in the RKHS](hyp:hv), and [an everywhere bound of kappa
on the square root of the kernel diagonal](hyp:hdiag), [the family's squared
population L2 norms form a summable family](goal). -/
lemma trace_summable {I : Type*} {v : I → H} (hv : Orthonormal ℝ v)
    (κ : ℝ) (hdiag : ∀ x, Real.sqrt (scalarKernel H x x) ≤ κ) :
    Summable (fun i => ‖inclusionLinear μ hfinite (v i)‖^2) :=
  summable_of_sum_le (fun _ => sq_nonneg _) (trace_finite_sum μ hfinite hv κ hdiag)

/-- [The rank-one operator sending a vector to its inner product with u times
u is compact](goal). -/
lemma rankOne_compact {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (u : F) :
    IsCompactOperator (InnerProductSpace.rankOne ℝ u u) := by
  rw [InnerProductSpace.rankOne_def']
  exact (isCompactOperator_of_locallyCompactSpace_rng
    (ContinuousLinearMap.toSpanSingleton ℝ u)).comp_clm (innerSL ℝ u)

/-- Given square-integrability of every RKHS function and
[an everywhere bound of kappa on the square root of the kernel diagonal](hyp:hdiag),
[the population L2 covariance operator obtained by composing the inclusion
with its adjoint is compact](goal). -/
lemma covariance_compact (κ : ℝ)
    (hdiag : ∀ x, Real.sqrt (scalarKernel H x x) ≤ κ) :
    IsCompactOperator ((inclusion μ hfinite κ hdiag).comp
      (inclusion μ hfinite κ hdiag).adjoint) := by
  classical
  let J := inclusion μ hfinite κ hdiag
  obtain ⟨I, b, _⟩ := exists_hilbertBasis ℝ H
  let A : I → (L2 μ →L[ℝ] L2 μ) := fun i => InnerProductSpace.rankOne ℝ (J (b i)) (J (b i))
  have hAnorm : Summable (fun i => ‖A i‖) := by
    simp only [A, InnerProductSpace.norm_rankOne, ← pow_two]
    exact trace_summable μ hfinite b.orthonormal κ hdiag
  have hA := hAnorm.of_norm
  have heq : ∑' i, A i = J.comp J.adjoint := by
    apply ContinuousLinearMap.ext
    intro f
    have ht := hA.hasSum.mapL (ContinuousLinearMap.apply ℝ (L2 μ) f)
    have hb := (b.hasSum_repr (J.adjoint f)).mapL J
    simp only [map_smul] at hb
    have he (i : I) : A i f = (b.repr (J.adjoint f) i) • J (b i) := by
      simp only [A, InnerProductSpace.rankOne_apply, HilbertBasis.repr_apply_apply,
        J.adjoint_inner_right]
    simp only [ContinuousLinearMap.apply_apply, he] at ht
    simpa only [ContinuousLinearMap.comp_apply, map_smul] using ht.unique hb
  rw [← heq]
  apply isCompactOperator_of_tendsto hA.hasSum
  filter_upwards [] with s
  have hc : ∀ s : Finset I, IsCompactOperator (∑ i ∈ s, A i : L2 μ →L[ℝ] L2 μ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (isCompactOperator_zero : IsCompactOperator (0 : L2 μ →L[ℝ] L2 μ))
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (rankOne_compact (J (b i))).add ih
  exact hc s

open Module.End in
/-- If [a continuous linear operator is compact](hyp:hTc) and
[positive](hyp:hTp), [it admits an orthonormal family of eigenvectors with
strictly positive real eigenvalues, and its value on every vector is the
convergent sum of the corresponding eigenvalue-weighted orthogonal
projections](goal).

Adapted from the private spectral construction in StatLean RKHS/Mercer/Theorem. -/
theorem exists_eigen_data {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E]
    (T : E →L[𝕜] E) (hTc : IsCompactOperator T) (hTp : T.IsPositive) :
    ∃ (ι : Type) (v : ι → E) (lam : ι → ℝ),
      (∀ n, 0 < lam n) ∧ Orthonormal 𝕜 v ∧
      (∀ n, T (v n) = (lam n : 𝕜) • v n) ∧
      ∀ g : E, HasSum (fun n => (lam n : 𝕜) • (⟪v n, g⟫_𝕜 • v n)) (T g) := by
  classical
  have hTs : (T : E →ₗ[𝕜] E).IsSymmetric := hTp.isSymmetric
  set Pos : Type := {r : ℝ // 0 < r ∧ HasEigenvalue (T : E →ₗ[𝕜] E) ((r : ℝ) : 𝕜)} with hPos
  set W : Pos → Submodule 𝕜 E := fun p => eigenspace (T : E →ₗ[𝕜] E) (((p : ℝ) : 𝕜)) with hW
  haveI hfd : ∀ p : Pos, FiniteDimensional 𝕜 (W p) := by
    intro p
    exact ContinuousLinearMap.finite_dimensional_eigenspace hTc _
      (RCLike.ofReal_ne_zero.mpr p.2.1.ne')
  set b : (p : Pos) → OrthonormalBasis (Fin (Module.finrank 𝕜 (W p))) 𝕜 (W p) :=
    fun p => stdOrthonormalBasis 𝕜 (W p) with hb
  set ι : Type := Σ p : Pos, Fin (Module.finrank 𝕜 (W p)) with hι
  set v : ι → E := fun n => ((b n.1 n.2 : W n.1) : E) with hv
  set lam : ι → ℝ := fun n => (n.1 : ℝ) with hlam
  -- orthonormality of the eigenvector family
  have hON : Orthonormal 𝕜 v := by
    constructor
    · rintro ⟨p, i⟩
      exact (b p).orthonormal.1 i
    · rintro ⟨p, i⟩ ⟨q, j⟩ hij
      by_cases hpq : p = q
      · subst hpq
        have hij' : i ≠ j := fun h => hij (by rw [h])
        have := (b p).orthonormal.2 hij'
        simpa using this
      · have hne : (((p : ℝ) : 𝕜)) ≠ (((q : ℝ) : 𝕜)) := fun h =>
          hpq (Subtype.ext (RCLike.ofReal_inj.mp h))
        exact hTs.orthogonalFamily_eigenspaces hne (b p i) (b q j)
  -- the eigenvalue equation
  have heig : ∀ n, T (v n) = ((lam n : ℝ) : 𝕜) • v n := by
    rintro ⟨p, i⟩
    exact mem_eigenspace_iff.mp (b p i).2
  -- the kernel of `T` and a Hilbert basis of it
  obtain ⟨N, hN⟩ : ∃ N : Submodule 𝕜 E, N = LinearMap.ker (T : E →ₗ[𝕜] E) := ⟨_, rfl⟩
  haveI hNc : CompleteSpace N := by rw [hN]; infer_instance
  obtain ⟨w, e, he⟩ := @exists_hilbertBasis 𝕜 _ N _ _ hNc
  set vAll : ι ⊕ w → E := Sum.elim v (fun k => ((e k : N) : E)) with hvAll
  -- membership facts
  have hvW : ∀ n : ι, v n ∈ W n.1 := fun n => (b n.1 n.2).2
  have heN : ∀ k : w, ((e k : N) : E) ∈ N := fun k => (e k).2
  have hkerN : ∀ k : w, T (((e k : N)) : E) = 0 := by
    intro k
    have h1 : ((e k : N) : E) ∈ LinearMap.ker (T : E →ₗ[𝕜] E) := by
      rw [← hN]; exact heN k
    exact h1
  have hONall : Orthonormal 𝕜 vAll := by
    constructor
    · rintro (n | k)
      · exact hON.1 n
      · exact e.orthonormal.1 k
    · rintro (n | k) (m | l) hne
      · exact hON.2 (fun h => hne (by rw [h]))
      · have h0 : (((n.1 : ℝ)) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr n.1.2.1.ne'
        have hmem : ((e l : N) : E) ∈ eigenspace (T : E →ₗ[𝕜] E) 0 := by
          rw [eigenspace_zero, ← hN]; exact heN l
        exact hTs.orthogonalFamily_eigenspaces h0 ⟨v n, hvW n⟩ ⟨_, hmem⟩
      · have h0 : (0 : 𝕜) ≠ (((m.1 : ℝ)) : 𝕜) :=
          (RCLike.ofReal_ne_zero.mpr m.1.2.1.ne').symm
        have hmem : ((e k : N) : E) ∈ eigenspace (T : E →ₗ[𝕜] E) 0 := by
          rw [eigenspace_zero, ← hN]; exact heN k
        exact hTs.orthogonalFamily_eigenspaces h0 ⟨_, hmem⟩ ⟨v m, hvW m⟩
      · exact e.orthonormal.2 (fun h => hne (by rw [h]))
  -- the combined family spans a dense subspace
  have hbot : (Submodule.span 𝕜 (Set.range vAll))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro g hg
    have hperp : ∀ i, ⟪vAll i, g⟫_𝕜 = 0 := fun i =>
      (Submodule.mem_orthogonal _ _).mp hg _ (Submodule.subset_span ⟨i, rfl⟩)
    -- `g` is orthogonal to the whole kernel
    have hgN : ∀ y : N, ⟪(y : E), g⟫_𝕜 = 0 := by
      have hMle : (Submodule.span 𝕜 (Set.range (e : w → N))).topologicalClosure
          ≤ LinearMap.ker (((innerSL 𝕜 g).comp N.subtypeL : ↥N →L[𝕜] 𝕜) : ↥N →ₗ[𝕜] 𝕜) := by
        refine Submodule.topologicalClosure_minimal _ ?_
          (ContinuousLinearMap.isClosed_ker _)
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨k, rfl⟩
        have hz : ⟪((e k : N) : E), g⟫_𝕜 = 0 := hperp (Sum.inr k)
        simp only [SetLike.mem_coe, LinearMap.mem_ker]
        show ⟪g, ((e k : N) : E)⟫_𝕜 = 0
        rw [← inner_conj_symm, hz, map_zero]
      intro y
      have h2 := hMle (e.dense_span.ge (Submodule.mem_top (x := y)))
      rw [LinearMap.mem_ker] at h2
      have h3 : ⟪g, (y : E)⟫_𝕜 = 0 := h2
      rw [← inner_conj_symm, h3, map_zero]
    -- `g` is orthogonal to every eigenspace
    have hgE : ∀ (c : 𝕜) (y : E), y ∈ eigenspace (T : E →ₗ[𝕜] E) c → ⟪y, g⟫_𝕜 = 0 := by
      intro c y hy
      rcases eq_or_ne c 0 with rfl | hc
      · rw [eigenspace_zero, ← hN] at hy
        exact hgN ⟨y, hy⟩
      · by_cases hev : eigenspace (T : E →ₗ[𝕜] E) c = ⊥
        · rw [hev, Submodule.mem_bot] at hy
          simp [hy]
        · have hHE : HasEigenvalue (T : E →ₗ[𝕜] E) c := hev
          have hcr : (((RCLike.re c : ℝ)) : 𝕜) = c :=
            RCLike.conj_eq_iff_re.mp (hTs.conj_eigenvalue_eq_self hHE)
          have hnn : ∀ x : E, 0 ≤ RCLike.re ⟪x, (T : E →ₗ[𝕜] E) x⟫_𝕜 := by
            intro x
            rw [← hTs x x]
            exact hTp.2 x
          have hge : (0 : ℝ) ≤ RCLike.re c :=
            eigenvalue_nonneg_of_nonneg (by rw [hcr]; exact hHE) hnn
          have hrne : RCLike.re c ≠ 0 := by
            intro h0
            exact hc (by rw [← hcr, h0, RCLike.ofReal_zero])
          have hrpos : 0 < RCLike.re c := lt_of_le_of_ne hge (Ne.symm hrne)
          set p : Pos := ⟨RCLike.re c, hrpos, by rw [hcr]; exact hHE⟩ with hp
          have hyW : y ∈ W p := by rw [hW]; simpa [hp, hcr] using hy
          have hexp := (b p).sum_repr ⟨y, hyW⟩
          have hy' : y = ∑ i, ((b p).repr ⟨y, hyW⟩ i) • v ⟨p, i⟩ := by
            have := congrArg (fun z : W p => (z : E)) hexp
            simpa using this.symm
          rw [hy', sum_inner]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hI : ⟪v ⟨p, i⟩, g⟫_𝕜 = 0 := hperp (Sum.inl ⟨p, i⟩)
          rw [inner_smul_left, hI, mul_zero]
    -- conclude via the spectral theorem
    have hle : (⨆ c, eigenspace (T : E →ₗ[𝕜] E) c) ≤ (𝕜 ∙ g)ᗮ := by
      refine iSup_le fun c => ?_
      intro y hy
      rw [Submodule.mem_orthogonal]
      intro u hu
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [inner_smul_left]
      have : ⟪g, y⟫_𝕜 = 0 := by
        rw [← inner_conj_symm, hgE c y hy, map_zero]
      rw [this, mul_zero]
    have hmem : g ∈ (⨆ c, eigenspace (T : E →ₗ[𝕜] E) c)ᗮ :=
      Submodule.orthogonal_le hle
        (Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self g))
    rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hTc hTs] at hmem
    simpa using hmem
  set bAll : HilbertBasis (ι ⊕ w) 𝕜 E := HilbertBasis.mkOfOrthogonalEqBot hONall hbot with hbAll
  have hcoe : ⇑bAll = vAll := HilbertBasis.coe_mkOfOrthogonalEqBot _ _
  refine ⟨ι, v, lam, fun n => n.1.2.1, hON, heig, ?_⟩
  intro g
  have hrep : HasSum (fun i => ⟪vAll i, g⟫_𝕜 • vAll i) g := by
    have h := bAll.hasSum_repr g
    simp only [hcoe, HilbertBasis.repr_apply_apply] at h
    exact h
  have hTsum := hrep.mapL T
  simp only [map_smul] at hTsum
  have hvan : ∀ x ∉ Set.range (Sum.inl : ι → ι ⊕ w),
      (fun i => ⟪vAll i, g⟫_𝕜 • T (vAll i)) x = 0 := by
    rintro (n | k) hx
    · exact absurd ⟨n, rfl⟩ hx
    · simp [hvAll, hkerN k]
  have := (Sum.inl_injective (β := w)).hasSum_iff (f := fun i => ⟪vAll i, g⟫_𝕜 • T (vAll i))
    (a := T g) hvan
  rw [← this] at hTsum
  convert hTsum using 2 with n
  have h1 : vAll (Sum.inl n) = v n := rfl
  rw [Function.comp_apply, h1, heig n, smul_comm]

/-- If [a continuous linear map J is injective](hyp:hinj), [the eigenvalues
are strictly positive](hyp:hpos), [the target-space vectors are
orthonormal](hyp:hv), [they are eigenvectors of J composed with its adjoint
with these eigenvalues](hyp:heig), and [that operator has the corresponding
convergent spectral expansion on every target-space vector](hyp:hexp), [there
is a complete orthonormal basis of the source Hilbert space whose vectors are
the adjoint images of these eigenvectors divided by the square roots of their
eigenvalues](goal). -/
lemma lifted_basis {F I : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (J : H →L[ℝ] F) (hinj : Function.Injective J)
    (v : I → F) (lam : I → ℝ) (hpos : ∀ i, 0 < lam i)
    (hv : Orthonormal ℝ v)
    (heig : ∀ i, J (J.adjoint (v i)) = lam i • v i)
    (hexp : ∀ f : F, HasSum (fun i => lam i • (inner ℝ (v i) f • v i)) (J (J.adjoint f))) :
    ∃ b : HilbertBasis I ℝ H, ∀ i, b i = (Real.sqrt (lam i))⁻¹ • J.adjoint (v i) := by
  classical
  let u : I → H := fun i => (Real.sqrt (lam i))⁻¹ • J.adjoint (v i)
  have hs (i : I) : 0 < Real.sqrt (lam i) := Real.sqrt_pos.mpr (hpos i)
  have hsq (i : I) : (Real.sqrt (lam i))^2 = lam i := Real.sq_sqrt (hpos i).le
  have huJ (i : I) : J (u i) = Real.sqrt (lam i) • v i := by
    simp only [u, map_smul, heig, smul_smul]
    congr 1
    field_simp [(hs i).ne']
    nlinarith [hsq i]
  have hu : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [show u i = (Real.sqrt (lam i))⁻¹ • J.adjoint (v i) from rfl,
      inner_smul_left, conj_trivial, J.adjoint_inner_left, huJ,
      inner_smul_right, orthonormal_iff_ite.mp hv i j]
    split_ifs with hij
    · subst j
      simp [(hs i).ne']
    · simp
  have hcoord (f : H) (i : I) :
      inner ℝ (v i) (J f) = Real.sqrt (lam i) * inner ℝ (u i) f := by
    dsimp only [u]
    rw [inner_smul_left, conj_trivial, J.adjoint_inner_left]
    field_simp [(hs i).ne']
  have hbot : (Submodule.span ℝ (Set.range u))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    have hc (i : I) : inner ℝ (v i) (J f) = 0 := by
      rw [hcoord]
      rw [(Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨i, rfl⟩), mul_zero]
    have hT : J (J.adjoint (J f)) = 0 := by
      have h := hexp (J f)
      simp only [hc, zero_smul, smul_zero] at h
      exact h.unique hasSum_zero
    have ha : J.adjoint (J f) = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [J.adjoint_inner_left, hT, inner_zero_right]
    have hz : J f = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [← J.adjoint_inner_right, ha, inner_zero_right]
    exact hinj (hz.trans (map_zero J).symm)
  exact ⟨HilbertBasis.mkOfOrthogonalEqBot hu hbot,
    fun i => congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hu hbot) i⟩

/-- Given square-integrability of every RKHS function and
[an everywhere bound of kappa on the square root of the kernel diagonal](hyp:hdiag),
[the adjoint of the population L2 inclusion, applied to any L2 function and
evaluated at any point, equals the kernel integral of that function at that
point](goal). -/
lemma adjoint_apply (κ : ℝ)
    (hdiag : ∀ x, Real.sqrt (scalarKernel H x x) ≤ κ) (g : L2 μ) (x : X) :
    (inclusion μ hfinite κ hdiag).adjoint g x = integralKernel (H := H) μ g x := by
  rw [← inner_kernelFun, ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [inclusionLinear_ae μ hfinite (kernelFun H x)] with y hy
  change inner ℝ (inclusionLinear μ hfinite (kernelFun H x) y) (g y) = _
  rw [hy]
  simp only [RCLike.inner_apply, conj_trivial, integralKernel]
  have hs := scalarKernel_conj_symm (𝕜 := ℝ) H x y
  simpa only [conj_trivial, scalarKernel, mul_comm] using
    congrArg (fun z : ℝ => z*g y) hs.symm

include hfinite in
/-- Given square-integrability of every RKHS function,
[injectivity of the population L2 inclusion](hyp:hinj), and [an everywhere
bound of kappa on the square root of the kernel diagonal](hyp:hdiag), [there
exist strictly positive summable eigenvalues and RKHS representatives that
are orthonormal in population L2, satisfy the pointwise kernel eigenvalue
equation, reconstruct every RKHS function by a convergent series, and express
its squared population L2 norm and squared RKHS norm as sums of squared
coordinates and squared coordinates divided by eigenvalues, respectively](goal).

No topology or separability is imposed on the covariate space. -/
lemma spectral_data (κ : ℝ)
    (hinj : Function.Injective (kernelL2 (H := H) μ))
    (hdiag : ∀ x, Real.sqrt (scalarKernel H x x) ≤ κ) :
    ∃ (I : Type) (lam : I → ℝ) (e : I → H),
      (∀ i, 0 < lam i) ∧ Summable lam ∧
      Orthonormal ℝ (fun i => kernelL2 μ (e i)) ∧
      (∀ i x, integralKernel (H := H) μ (kernelL2 μ (e i)) x = lam i * e i x) ∧
      (∀ f : H, HasSum (fun i =>
        inner ℝ (kernelL2 μ (e i)) (kernelL2 μ f) • e i) f) ∧
      (∀ f : H, HasSum (fun i =>
        (inner ℝ (kernelL2 μ (e i)) (kernelL2 μ f))^2) (‖kernelL2 μ f‖^2)) ∧
      (∀ f : H, HasSum (fun i =>
        (inner ℝ (kernelL2 μ (e i)) (kernelL2 μ f))^2/lam i) (‖f‖^2)) := by
  classical
  let J := inclusion μ hfinite κ hdiag
  have hJ (f : H) : kernelL2 μ f = J f := (inclusionLinear_eq μ hfinite f).symm
  have hJi : Function.Injective J := by
    intro f g hfg
    apply hinj
    simpa only [hJ] using hfg
  obtain ⟨I, v, lam, hpos, hv, heig, hexp⟩ := exists_eigen_data (J.comp J.adjoint)
    (covariance_compact μ hfinite κ hdiag) (ContinuousLinearMap.isPositive_self_comp_adjoint J)
  change (∀ i, J (J.adjoint (v i)) = lam i • v i) at heig
  change (∀ g, HasSum (fun i => lam i • (inner ℝ (v i) g • v i)) (J (J.adjoint g))) at hexp
  obtain ⟨b, hb⟩ := lifted_basis J hJi v lam hpos hv heig hexp
  have hs (i : I) : 0 < Real.sqrt (lam i) := Real.sqrt_pos.mpr (hpos i)
  have hJb (i : I) : J (b i) = Real.sqrt (lam i) • v i := by
    rw [hb, map_smul, heig, smul_smul]
    congr 1
    field_simp [(hs i).ne']
    nlinarith [Real.sq_sqrt (hpos i).le]
  let e : I → H := fun i => (Real.sqrt (lam i))⁻¹ • b i
  have he (i : I) : J (e i) = v i := by
    simp only [e, map_smul, hJb, smul_smul, inv_mul_cancel₀ (hs i).ne', one_smul]
  have hcoef (f : H) (i : I) :
      inner ℝ (kernelL2 μ (e i)) (kernelL2 μ f) =
        Real.sqrt (lam i) * inner ℝ (b i) f := by
    rw [hJ, hJ, he, hb, inner_smul_left, conj_trivial, J.adjoint_inner_left]
    field_simp [(hs i).ne']
  have hsum : Summable lam := by
    have ht := trace_summable μ hfinite b.orthonormal κ hdiag
    have heq (i : I) : ‖inclusionLinear μ hfinite (b i)‖^2 = lam i := by
      change ‖J (b i)‖^2 = _
      rw [hJb, norm_smul, Real.norm_eq_abs, abs_of_pos (hs i), hv.norm_eq_one,
        mul_one, Real.sq_sqrt (hpos i).le]
    simpa only [heq] using ht
  have hexpand (f : H) : HasSum (fun i =>
      inner ℝ (kernelL2 μ (e i)) (kernelL2 μ f) • e i) f := by
    apply (b.hasSum_repr f).congr_fun
    intro i
    rw [HilbertBasis.repr_apply_apply, hcoef]
    dsimp only [e]
    rw [smul_smul]
    congr 1
    field_simp [(hs i).ne']
  refine ⟨I, lam, e, hpos, hsum, ?_, ?_, hexpand, ?_, ?_⟩
  · simpa only [hJ, he] using hv
  · intro i x
    rw [hJ, he, ← adjoint_apply μ hfinite κ hdiag]
    have heq : J.adjoint (v i) = lam i • e i := by
      apply hJi
      rw [map_smul, he]
      exact heig i
    change J.adjoint (v i) x = _
    rw [heq]
    exact congrFun (RKHS.coe_smul (e i) (lam i)) x
  · intro f
    have ht := ((hexpand f).mapL J).mapL (innerSL ℝ (J f))
    simp only [map_smul, innerSL_apply_apply, inner_smul_right,
      real_inner_self_eq_norm_sq] at ht
    simp only [← hJ] at ht
    apply ht.congr_fun
    intro i
    rw [real_inner_comm (kernelL2 μ f) (kernelL2 μ (e i))]
    ring
  · intro f
    have ht := b.hasSum_inner_mul_inner f f
    rw [real_inner_self_eq_norm_sq] at ht
    apply ht.congr_fun
    intro i
    rw [hcoef, mul_pow, Real.sq_sqrt (hpos i).le, real_inner_comm f]
    field_simp [(hpos i).ne']

end
end Papers.CateLrNov22.Prior.GenericMercer
