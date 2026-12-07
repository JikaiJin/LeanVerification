module
public import Papers.CateLrNov22.Prior.Helpers.SobolevDefinitions

/-! Cube/torus Fourier transport and continuous periodic representatives of the
actual periodic native space. Values on every closed-cube face are retained. -/

@[expose] public section

namespace Papers.CateLrNov22.Prior.PeriodicCubeTransport
open MeasureTheory Set
open scoped ENNReal
noncomputable section

/-- The [measure on the unit circle](goal) is its normalized Haar measure. -/
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- [Reducing a point of the closed unit interval modulo one carries Lebesgue
measure to normalized Haar measure on the unit circle](goal). -/
lemma interval_to_circle :
    MeasurePreserving (fun x : unitInterval => ((x : ℝ) : UnitAddCircle))
      volume AddCircle.haarAddCircle := by
  have hI : MeasurePreserving ((↑) : unitInterval → ℝ) volume
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
    convert unitInterval.measurePreserving_coe using 1
    exact Measure.restrict_congr_set Ioc_ae_eq_Icc
  have hC : MeasurePreserving ((↑) : ℝ → UnitAddCircle)
      (volume.restrict (Ioc (0 : ℝ) 1)) AddCircle.haarAddCircle := by
    simpa only [zero_add, AddCircle.volume_eq_smul_haarAddCircle,
      ENNReal.ofReal_one, one_smul] using (UnitAddCircle.measurePreserving_mk 0)
  exact hC.comp hI

/-- [Reducing each coordinate of the closed unit cube modulo one carries product
Lebesgue measure to product normalized Haar measure on the torus](goal), in any
dimension. -/
lemma cube_to_torus (d : ℕ) :
    MeasurePreserving (fun x : Fin d → unitInterval =>
      (fun j => ((x j : ℝ) : UnitAddCircle)))
      (Measure.pi (fun _ : Fin d => (volume : Measure unitInterval)))
      (Measure.pi (fun _ : Fin d => AddCircle.haarAddCircle)) := by
  exact measurePreserving_pi _ _ (fun _ => interval_to_circle)

/-- For [a point on the unit circle](hyp:x), its [chosen representative in the
closed unit interval](goal) is the unique real representative in $(0,1]$. -/
def circleRepresentative (x : UnitAddCircle) : unitInterval :=
  ⟨(AddCircle.equivIoc 1 0 x).val,
    ⟨(AddCircle.equivIoc 1 0 x).property.1.le,
      by simpa only [zero_add] using (AddCircle.equivIoc 1 0 x).property.2⟩⟩

/-- [Choosing the representative of each unit-circle point in $(0,1]$ is a
measurable map into the closed unit interval](goal). -/
@[fun_prop] lemma circleRepresentative_measurable : Measurable circleRepresentative := by
  apply Measurable.subtype_mk
  exact measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 0).measurable

/-- [Reducing a closed-unit-interval point modulo one and then choosing its
representative in $(0,1]$ returns the original point almost everywhere with
respect to Lebesgue measure](goal). -/
lemma circleRepresentative_quotient :
    (fun x : unitInterval => circleRepresentative ((x : ℝ) : UnitAddCircle)) =ᵐ[volume] id := by
  have hne : ∀ᵐ x : unitInterval, x ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [hne] with x hx
  apply Subtype.ext
  have hx0 : 0 < (x : ℝ) := by
    have hn : (x : ℝ) ≠ 0 := by
      intro h
      apply hx
      exact Subtype.ext h
    exact lt_of_le_of_ne x.property.1 hn.symm
  exact AddCircle.equivIoc_coe_of_mem ⟨hx0, by simpa only [zero_add] using x.property.2⟩

/-- [Choosing the representative in $(0,1]$ carries normalized Haar measure on
the unit circle to Lebesgue measure on the closed unit interval](goal). -/
lemma circle_to_interval : MeasurePreserving circleRepresentative
    AddCircle.haarAddCircle (volume : Measure unitInterval) := by
  refine ⟨circleRepresentative_measurable, ?_⟩
  have h := congrArg (Measure.map circleRepresentative) interval_to_circle.map_eq
  rw [Measure.map_map circleRepresentative_measurable
    interval_to_circle.measurable] at h
  dsimp only [Function.comp_def] at h
  rw [Measure.map_congr circleRepresentative_quotient, Measure.map_id] at h
  exact h.symm

/-- For [a point on a finite-dimensional unit torus](hyp:x), its [chosen
representative in the closed unit cube](goal) selects the representative in
$(0,1]$ separately in each coordinate. -/
def torusRepresentative {d : ℕ} (x : UnitAddTorus (Fin d)) : Fin d → unitInterval :=
  fun j => circleRepresentative (x j)

/-- [Choosing each torus coordinate's representative in $(0,1]$ carries product
normalized Haar measure to product Lebesgue measure on the closed unit cube](goal),
in any dimension. -/
lemma torus_to_cube (d : ℕ) : MeasurePreserving (torusRepresentative (d := d))
    (Measure.pi (fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle)))
    (Measure.pi (fun _ : Fin d => (volume : Measure unitInterval))) := by
  exact measurePreserving_pi _ _ (fun _ => circle_to_interval)

/-- [Reducing each closed-unit-cube coordinate modulo one and then choosing its
representative in $(0,1]$ returns the original cube point almost everywhere under
product Lebesgue measure](goal), in any dimension. -/
lemma torusRepresentative_quotient (d : ℕ) :
    (fun x : Fin d → unitInterval => torusRepresentative
      (fun j => ((x j : ℝ) : UnitAddCircle))) =ᵐ[
        Measure.pi (fun _ : Fin d => (volume : Measure unitInterval))] id := by
  have hall : ∀ j : Fin d, ∀ᵐ x : Fin d → unitInterval ∂
      Measure.pi (fun _ : Fin d => (volume : Measure unitInterval)),
      circleRepresentative ((x j : ℝ) : UnitAddCircle) = x j := by
    intro j
    exact (measurePreserving_eval
      (fun _ : Fin d => (volume : Measure unitInterval)) j).quasiMeasurePreserving.ae
        circleRepresentative_quotient
  filter_upwards [ae_all_iff.mpr hall] with x hx
  exact funext hx

/-- For [a square-integrable real- or complex-valued function on the closed unit
cube](hyp:f), [composing first with the chosen torus representative and then with the
cube-to-torus map recovers the original function as an element of L²](goal). -/
lemma pullback_inverse (𝕜 : Type*) [RCLike 𝕜] (d : ℕ)
    (f : Lp 𝕜 2 (Measure.pi (fun _ : Fin d => (volume : Measure unitInterval)))) :
    Lp.compMeasurePreserving (fun x : Fin d → unitInterval =>
        (fun j => ((x j : ℝ) : UnitAddCircle))) (cube_to_torus d)
      (Lp.compMeasurePreserving (torusRepresentative (d := d)) (torus_to_cube d) f) = f := by
  apply Lp.ext
  have h₁ := Lp.coeFn_compMeasurePreserving
    (Lp.compMeasurePreserving (torusRepresentative (d := d)) (torus_to_cube d) f)
    (cube_to_torus d)
  have h₂ := (cube_to_torus d).quasiMeasurePreserving.ae
    (Lp.coeFn_compMeasurePreserving f (torus_to_cube d))
  filter_upwards [h₁, h₂, torusRepresentative_quotient d] with x hx hy hi
  exact hx.trans (hy.trans (congrArg (fun y => f y) hi))

/-- [Every real- or complex-valued L² function on the closed unit cube is the
pullback of an L² function on the unit torus under coordinatewise reduction
modulo one](goal). -/
lemma pullback_surjective (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    Function.Surjective (Lp.compMeasurePreserving (E := 𝕜) (p := 2)
      (fun x : Fin d → unitInterval => (fun j => ((x j : ℝ) : UnitAddCircle)))
      (cube_to_torus d)) := by
  intro f
  exact ⟨Lp.compMeasurePreserving (torusRepresentative (d := d)) (torus_to_cube d) f,
    pullback_inverse 𝕜 d f⟩

/-- For [real or complex scalars](hyp:𝕜) and [dimension d](hyp:d), the
[norm-preserving linear equivalence from torus L² to closed-unit-cube L²](goal)
is pullback under coordinatewise reduction modulo one. -/
def lpEquiv (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    Lp 𝕜 2 (Measure.pi (fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle))) ≃ₗᵢ[𝕜]
      Lp 𝕜 2 (Measure.pi (fun _ : Fin d => (volume : Measure unitInterval))) :=
  LinearIsometryEquiv.ofSurjective
    (Lp.compMeasurePreservingₗᵢ 𝕜
      (fun x : Fin d → unitInterval => (fun j => ((x j : ℝ) : UnitAddCircle)))
      (cube_to_torus d)) (pullback_surjective 𝕜 d)

/-- For [an L² function on the unit torus with real or complex values](hyp:f), [its image
under the torus-to-cube L² equivalence equals its composition with coordinatewise
reduction modulo one almost everywhere under product Lebesgue measure](goal). -/
lemma lpEquiv_coeFn (𝕜 : Type*) [RCLike 𝕜] (d : ℕ)
    (f : Lp 𝕜 2 (Measure.pi (fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle)))) :
    lpEquiv 𝕜 d f =ᵐ[Measure.pi (fun _ : Fin d => (volume : Measure unitInterval))]
      (fun x => f (fun j => ((x j : ℝ) : UnitAddCircle))) := by
  exact Lp.coeFn_compMeasurePreserving f (cube_to_torus d)


/-- In [dimension d](hyp:d), the [complete orthonormal Fourier basis for complex
L² on the closed unit cube](goal), indexed by integer frequency vectors, is
obtained by transporting the torus Fourier basis through the L² equivalence. -/
def cubeFourierBasis (d : ℕ) : HilbertBasis (Fin d → ℤ) ℂ (Lp ℂ 2 (cubeMeasure d)) where
  repr := (lpEquiv ℂ d).symm.trans (UnitAddTorus.mFourierBasis (d := Fin d)).repr

/-- [The cube Fourier basis function at any integer frequency vector equals the
corresponding torus Fourier character evaluated at the coordinatewise reduction
modulo one, almost everywhere under cube Lebesgue measure](goal). -/
lemma cubeFourierBasis_coeFn (d : ℕ) (k : Fin d → ℤ) :
    cubeFourierBasis d k =ᵐ[cubeMeasure d]
      (fun x => UnitAddTorus.mFourier k (fun j => ((x j : ℝ) : UnitAddCircle))) := by
  change lpEquiv ℂ d (UnitAddTorus.mFourierBasis (d := Fin d) k) =ᵐ[_] _
  have ht : (UnitAddTorus.mFourierBasis (d := Fin d) k) =ᵐ[
      Measure.pi (fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle))]
      (UnitAddTorus.mFourier k) := by
    rw [congrFun (UnitAddTorus.coe_mFourierBasis (d := Fin d)) k]
    exact ContinuousMap.coeFn_toLp _ (UnitAddTorus.mFourier k)
  exact (lpEquiv_coeFn ℂ d _).trans ((cube_to_torus d).quasiMeasurePreserving.ae ht)

/-- [The torus Fourier character at the negative of an integer frequency vector,
evaluated at a cube point modulo one, equals the complex exponential of minus
2π times the imaginary unit times the frequency vector's dot product with that
point](goal). -/
lemma cubeFourier_character_negative {d : ℕ} (k : Fin d → ℤ) (x : Cube d) :
    UnitAddTorus.mFourier (-k) (fun j => ((x j : ℝ) : UnitAddCircle)) =
      Complex.exp (-2*Real.pi*Complex.I*(∑ j, (k j : ℝ)*(x j : ℝ) : ℝ)) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply,
    Pi.neg_apply, Int.cast_neg]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- [The cube Fourier basis coefficient of a complex L² function at an integer
frequency vector is its integral over the closed unit cube against the complex
exponential of minus 2π times the imaginary unit times the frequency vector's
dot product with the integration point](goal).

No boundary-vanishing or periodicity assumption is imposed on the function. -/
lemma cubeFourierBasis_repr_integral {d : ℕ} (f : Lp ℂ 2 (cubeMeasure d))
    (k : Fin d → ℤ) :
    (cubeFourierBasis d).repr f k =
      ∫ x : Cube d, f x *
        Complex.exp (-2*Real.pi*Complex.I*(∑ j, (k j : ℝ)*(x j : ℝ) : ℝ))
        ∂cubeMeasure d := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cubeFourierBasis_coeFn d k] with x hx
  rw [hx, RCLike.inner_apply, ← UnitAddTorus.mFourier_neg,
    cubeFourier_character_negative]

end
end Papers.CateLrNov22.Prior.PeriodicCubeTransport

namespace Papers.CateLrNov22.Prior
open MeasureTheory StatLean.NonparametricStatistics
open scoped BigOperators InnerProductSpace
noncomputable section

/-- For [a point of the closed unit cube](hyp:x), its [image on the unit
torus](goal) is obtained by reducing every coordinate modulo one. -/
def periodicCubeQuotient {d : ℕ} (x : Cube d) : UnitAddTorus (Fin d) :=
  fun j => ((x j : ℝ) : UnitAddCircle)

/-- For [a point of Euclidean space](hyp:x), its [image on the unit torus](goal)
is obtained by reducing every coordinate modulo one. -/
def periodicEuclidQuotient {d : ℕ} (x : Euclid d) : UnitAddTorus (Fin d) :=
  fun j => ((x j : ℝ) : UnitAddCircle)

/-- [Every point of the unit torus has a preimage in the closed unit cube under
coordinatewise reduction modulo one](goal), in any dimension. -/
lemma periodicCubeQuotient_surjective (d : ℕ) :
    Function.Surjective (periodicCubeQuotient (d := d)) := by
  intro x
  refine ⟨PeriodicCubeTransport.torusRepresentative x, ?_⟩
  funext j
  exact AddCircle.coe_equivIoc

/-- [Coordinatewise reduction modulo one from the closed unit cube to the unit
torus is a topological quotient map](goal): a torus set is open exactly when its
preimage in the cube is open. -/
lemma periodicCubeQuotient_isQuotientMap (d : ℕ) :
    Topology.IsQuotientMap (periodicCubeQuotient (d := d)) := by
  apply Topology.IsQuotientMap.of_surjective_continuous
    (periodicCubeQuotient_surjective d)
  unfold periodicCubeQuotient
  fun_prop

/-- If [two closed-unit-cube points have the same image on the unit torus](hyp:h),
[their coordinatewise difference is an integer vector](goal), including when
either point lies on a boundary face. -/
lemma periodicCubeQuotient_integer_difference {d : ℕ} {x y : Cube d}
    (h : periodicCubeQuotient x = periodicCubeQuotient y) :
    ∃ z : Fin d → ℤ, ∀ j, (x j : ℝ) - (y j : ℝ) = (z j : ℝ) := by
  have hj (j : Fin d) : ∃ z : ℤ, (x j : ℝ) - (y j : ℝ) = (z : ℝ) := by
    have he : (((x j : ℝ) - (y j : ℝ) : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub]
      exact sub_eq_zero.mpr (congrFun h j)
    obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp he
    exact ⟨z, by simpa using hz.symm⟩
  choose z hz using hj
  exact ⟨z, hz⟩

/-- If [two closed-unit-cube points have the same image on the unit torus](hyp:h),
[the cosine of 2π times any integer frequency vector's dot product with their
displacement from a fixed cube point is the same at both points](goal). -/
lemma periodic_cosine_quotient_fiber {d : ℕ} {x y : Cube d}
    (h : periodicCubeQuotient x = periodicCubeQuotient y)
    (v : Cube d) (k : Fin d → ℤ) :
    Real.cos (2*Real.pi*∑ j, (k j : ℝ)*((x j : ℝ)-(v j : ℝ))) =
      Real.cos (2*Real.pi*∑ j, (k j : ℝ)*((y j : ℝ)-(v j : ℝ))) := by
  obtain ⟨z, hz⟩ := periodicCubeQuotient_integer_difference h
  have hphase :
      2*Real.pi*∑ j, (k j : ℝ)*((x j : ℝ)-(v j : ℝ)) =
      (2*Real.pi*∑ j, (k j : ℝ)*((y j : ℝ)-(v j : ℝ))) +
        ((∑ j, k j*z j : ℤ) : ℝ)*(2*Real.pi) := by
    push_cast
    rw [mul_comm (∑ j, (k j : ℝ)*(z j : ℝ)) (2*Real.pi),
      ← mul_add, ← Finset.sum_add_distrib]
    apply congrArg (fun a : ℝ => 2*Real.pi*a)
    apply Finset.sum_congr rfl
    intro j _
    rw [← hz j]
    ring
  rw [hphase, Real.cos_add_int_mul_two_pi]

/-- If [two closed-unit-cube points have the same image on the unit torus](hyp:h),
[the periodic kernel takes the same value at these points for every fixed second
argument and every smoothness order](goal). -/
lemma periodicKernel_quotient_fiber {d : ℕ} (s : ℝ) {x y : Cube d}
    (h : periodicCubeQuotient x = periodicCubeQuotient y) (v : Cube d) :
    periodicKernel d s x v = periodicKernel d s y v := by
  apply tsum_congr
  intro k
  rw [periodic_cosine_quotient_fiber h]

/-- When [the smoothness order exceeds half the dimension](hyp:hs), if [two cube
points have the same image on the unit torus](hyp:h), [every function in the
periodic native space takes the same value at these points](goal). -/
lemma periodic_native_quotient_fiber {d : ℕ} (s : ℝ) (hs : (d : ℝ) / 2 < s)
    (f : PeriodicH d s hs) {x y : Cube d}
    (h : periodicCubeQuotient x = periodicCubeQuotient y) : f x = f y := by
  let : Fact (IsKernelFun (periodicKernel d s)) := ⟨periodicKernel_positive d s hs⟩
  have hsection : kernelFun (PeriodicH d s hs) x = kernelFun (PeriodicH d s hs) y := by
    apply RKHS.ext
    intro v
    change scalarKernel (PeriodicH d s hs) v x = scalarKernel (PeriodicH d s hs) v y
    rw [scalarKernel_ofScalarKernel]
    have hsym := periodicKernel_positive d s hs
    have hx : periodicKernel d s v x = periodicKernel d s x v := by
      simpa only [starRingEnd_apply, star_trivial] using hsym.conj_symm v x
    have hy : periodicKernel d s v y = periodicKernel d s y v := by
      simpa only [starRingEnd_apply, star_trivial] using hsym.conj_symm v y
    exact hx.trans ((periodicKernel_quotient_fiber s h v).trans hy.symm)
  rw [← inner_kernelFun x f, ← inner_kernelFun y f, hsection]

/-- When [the smoothness order exceeds half the dimension](hyp:hs), [every
periodic native-space function has a continuous real-valued representative on
Euclidean space that is invariant under every integer translation and agrees
with the function at every point of the closed unit cube](goal). -/
lemma periodic_native_representative {d : ℕ} (s : ℝ) (hs : (d : ℝ) / 2 < s)
    (f : PeriodicH d s hs) :
    ∃ F : C(Euclid d, ℝ),
      (∀ x (z : Fin d → ℤ), F (x+WithLp.toLp 2 (fun j => (z j : ℝ))) = F x) ∧
      ∀ x : Cube d, F (cubeEuclid d x) = f x := by
  let q := periodicCubeQuotient (d := d)
  have hq := periodicCubeQuotient_surjective d
  let r : UnitAddTorus (Fin d) → Cube d := fun t => Classical.choose (hq t)
  have hr (t : UnitAddTorus (Fin d)) : q (r t) = t := Classical.choose_spec (hq t)
  let g : UnitAddTorus (Fin d) → ℝ := fun t => f (r t)
  have hgq : g ∘ q = fun x => f x := by
    funext x
    exact periodic_native_quotient_fiber s hs f (hr (q x))
  have hf : Continuous (fun x => f x) := by
    apply continuous_coe_of_continuous_scalarKernel
    simpa only [scalarKernel_ofScalarKernel] using periodicKernel_continuous d s hs
  have hg : Continuous g := by
    apply (periodicCubeQuotient_isQuotientMap d).continuous_iff.mpr
    rw [hgq]
    exact hf
  let F : C(Euclid d, ℝ) := ⟨g ∘ periodicEuclidQuotient, by
    apply hg.comp
    unfold periodicEuclidQuotient
    fun_prop⟩
  refine ⟨F, ?_, ?_⟩
  · intro x z
    apply congrArg g
    funext j
    change (((x j + (z j : ℝ)) : ℝ) : UnitAddCircle) = ((x j : ℝ) : UnitAddCircle)
    rw [AddCircle.coe_add]
    have hz : (((z j : ℝ)) : UnitAddCircle) = 0 := by
      apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
      exact ⟨z j, by simp⟩
    rw [hz, add_zero]
  · intro x
    exact congrFun hgq x

/-- [In dimension zero, the periodic kernel equals one at every pair of cube
points, for every smoothness order](goal). -/
lemma periodicKernel_zero_dimension (s : ℝ) (x y : Cube 0) :
    periodicKernel 0 s x y = 1 := by
  simp [periodicKernel, tsum_fintype]

/-- In dimension zero, when [the smoothness order is positive](hyp:hs), [the
periodic native-space norm of a function equals the absolute value of its value
at the unique cube point](goal). -/
lemma periodic_native_zero_dimension_norm (s : ℝ) (hs : ((0 : ℕ) : ℝ) / 2 < s)
    (f : PeriodicH 0 s hs) : ‖f‖ = |f default| := by
  let : Fact (IsKernelFun (periodicKernel 0 s)) := ⟨periodicKernel_positive 0 s hs⟩
  have hval (x y : Cube 0) : (kernelFun (PeriodicH 0 s hs) x) y = 1 := by
    change scalarKernel (PeriodicH 0 s hs) y x = 1
    rw [scalarKernel_ofScalarKernel]
    exact periodicKernel_zero_dimension s y x
  have hf : f = (f default) • kernelFun (PeriodicH 0 s hs) default := by
    apply RKHS.ext
    intro x
    simp only [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, hval, mul_one]
    exact congrArg f (Subsingleton.elim x default)
  have hkn : ‖kernelFun (PeriodicH 0 s hs) default‖ = 1 := by
    have hsq : ‖kernelFun (PeriodicH 0 s hs) default‖^2 = 1 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℝ), inner_kernelFun, hval]
      rfl
    calc
      ‖kernelFun (PeriodicH 0 s hs) default‖ =
          Real.sqrt (‖kernelFun (PeriodicH 0 s hs) default‖^2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      _ = 1 := by rw [hsq, Real.sqrt_one]
  calc
    ‖f‖ = ‖(f default) • kernelFun (PeriodicH 0 s hs) default‖ := congrArg norm hf
    _ = |f default| := by rw [norm_smul, hkn, mul_one, Real.norm_eq_abs]

/-- In dimension zero, [for every continuous real-valued function and every
smoothness order, the smoothness-weighted squared Fourier coefficients are
summable, and the periodic Fourier norm equals the absolute value of the function
at the unique cube point embedded in Euclidean space](goal). -/
lemma periodic_zero_dimension_fourier (s : ℝ) (F : C(Euclid 0, ℝ)) :
    Summable (fun k : Fin 0 → ℤ =>
      (1+4*Real.pi^2*∑ j, (k j : ℝ)^2)^s * ‖periodicFourierCoefficient 0 F k‖^2) ∧
      periodicNorm 0 s F = |F (cubeEuclid 0 default)| := by
  refine ⟨.of_finite, ?_⟩
  have hc (k : Fin 0 → ℤ) :
      periodicFourierCoefficient 0 F k = (F (cubeEuclid 0 default) : ℂ) := by
    unfold periodicFourierCoefficient
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one]
    have he (x : Cube 0) : x = default := Subsingleton.elim _ _
    simp_rw [he]
    simp
  simp [periodicNorm, tsum_fintype, hc, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sqrt_sq_eq_abs]

/-- In dimension zero, when [the smoothness order is positive](hyp:hs), [every
periodic native-space function has a continuous real-valued Euclidean
representative invariant under integer translations with summable
smoothness-weighted squared Fourier coefficients, and conversely every such
representative comes from a periodic native-space function; in both directions
the functions agree at every cube point and the periodic Fourier norm equals the
native-space norm](goal). -/
lemma periodic_zero_dimension_identification (s : ℝ) (hs : ((0 : ℕ) : ℝ) / 2 < s) :
    (∀ f : PeriodicH 0 s hs, ∃ F : C(Euclid 0, ℝ),
      assumption_pin_23 0 s F ∧ (∀ x : Cube 0, F (cubeEuclid 0 x) = f x) ∧
        periodicNorm 0 s F = ‖f‖) ∧
    (∀ F : C(Euclid 0, ℝ), assumption_pin_23 0 s F → ∃ f : PeriodicH 0 s hs,
      (∀ x : Cube 0, F (cubeEuclid 0 x) = f x) ∧ periodicNorm 0 s F = ‖f‖) := by
  constructor
  · intro f
    obtain ⟨F, hper, hF⟩ := periodic_native_representative s hs f
    refine ⟨F, ⟨hper, (periodic_zero_dimension_fourier s F).1⟩, hF, ?_⟩
    rw [(periodic_zero_dimension_fourier s F).2, hF,
      periodic_native_zero_dimension_norm]
  · intro F hF
    let : Fact (IsKernelFun (periodicKernel 0 s)) := ⟨periodicKernel_positive 0 s hs⟩
    let f : PeriodicH 0 s hs := (F (cubeEuclid 0 default)) • kernelFun _ default
    have hf (x : Cube 0) : f x = F (cubeEuclid 0 default) := by
      change ((F (cubeEuclid 0 default)) • kernelFun (PeriodicH 0 s hs) default) x = _
      rw [RKHS.coe_smul]
      change (F (cubeEuclid 0 default)) * scalarKernel (PeriodicH 0 s hs) x default = _
      rw [scalarKernel_ofScalarKernel, periodicKernel_zero_dimension, mul_one]
    refine ⟨f, ?_, ?_⟩
    · intro x
      rw [hf]
      exact congrArg (fun x => F (cubeEuclid 0 x)) (Subsingleton.elim x default)
    · rw [(periodic_zero_dimension_fourier s F).2, periodic_native_zero_dimension_norm, hf]

end
end Papers.CateLrNov22.Prior
