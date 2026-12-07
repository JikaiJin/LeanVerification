module
public import Papers.CateLrNov22.Prior.Helpers.PeriodicNativeSpectrum
public import Papers.CateLrNov22.Prior.Helpers.PeriodicLatticeCounting
public import Papers.CateLrNov22.Prior.Helpers.MercerLower

/-! Finite Fourier cutoffs compared with any ordered Mercer system of the periodic space. -/

public section

open MeasureTheory Module StatLean.NonparametricStatistics
open scoped BigOperators InnerProductSpace
noncomputable section
namespace Papers.CateLrNov22.Prior.PeriodicSpectralComparison
open PeriodicNativeSpectrum PeriodicLatticeCounting
variable {d : ℕ} {s : ℝ} (hd : d ≠ 0) (hs : (d : ℝ)/2 < s)

/-- With smoothness greater than half the dimension, [a function in the
periodic RKHS](hyp:f) has [the same population L2 representative under the kernel
map and the periodic embedding](goal). -/
lemma kernelL2_eq_embedding (f : PeriodicH d s hs) :
    kernelL2 (cubeMeasure d) f = embedding d s hs f := by
  have hc := continuous_coe_of_continuous_scalarKernel (continuous_kernel d s hs) f
  have hf : MemLp (fun x => f x) 2 (cubeMeasure d) :=
    (hc.memLp_top_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) _).mono_exponent le_top
  rw [kernelL2, dif_pos hf]
  apply Lp.ext
  exact (MemLp.coeFn_toLp hf).trans (embedding_ae d s hs f).symm

/-- In positive dimension, with smoothness greater than half the
dimension, [a periodic RKHS function](hyp:f) satisfies [the Parseval
identity: its squared native Fourier coefficients sum to its squared RKHS norm](goal). -/
lemma native_energy (f : PeriodicH d s hs) :
    HasSum (fun i => ((basis d s hd hs).repr f i)^2) (‖f‖^2) := by
  have h := (basis d s hd hs).hasSum_inner_mul_inner f f
  rw [real_inner_self_eq_norm_sq] at h
  apply h.congr_fun
  intro i
  rw [HilbertBasis.repr_apply_apply, real_inner_comm f]
  ring

/-- In positive dimension, with smoothness greater than half the
dimension, [a periodic RKHS function](hyp:f) satisfies [the population
Parseval identity: its squared native Fourier coefficients, weighted by their
eigenvalues, sum to its squared population L2 norm](goal). -/
lemma population_energy (f : PeriodicH d s hs) :
    HasSum (fun i => PeriodicKernelIntegrals.eigenvalue d s i *
      ((basis d s hd hs).repr f i)^2) (‖kernelL2 (cubeMeasure d) f‖^2) := by
  have h := (populationBasis d).hasSum_inner_mul_inner
    (embedding d s hs f) (embedding d s hs f)
  rw [real_inner_self_eq_norm_sq] at h
  rw [kernelL2_eq_embedding hs f]
  apply h.congr_fun
  intro i
  rw [real_inner_comm (populationBasis d i) (embedding d s hs f)]
  rw [coefficient_relation d s hd hs]
  rw [← sq, mul_pow, Real.sq_sqrt (PeriodicKernelIntegrals.eigenvalue_pos d s i).le]

/-- For [an integer cutoff radius](hyp:n) and [a real Fourier mode](hyp:i), if
[the mode lies outside the cutoff](hyp:hi), then [its squared frequency length
is at least the squared cutoff radius plus one](goal). -/
lemma energy_gap (n : ℕ) (i : PeriodicRealBasis.Index d) (hi : i ∉ modes d n) :
    (n : ℝ)^2 + 1 ≤ energy (PeriodicFourierPairing.signedFrequency i) := by
  have h : (n : ℝ)^2 < energy (PeriodicFourierPairing.signedFrequency i) :=
    lt_of_not_ge (fun h => hi (mem_modes.mpr h))
  have he (k : Fin d → ℤ) : energy k = ((∑ j, (k j)^2 : ℤ) : ℝ) := by
    simp [energy]
  rw [he] at h ⊢
  have hz : (n : ℤ)^2 < ∑ j, (PeriodicFourierPairing.signedFrequency i j)^2 := by
    exact_mod_cast h
  exact_mod_cast (show (n : ℤ)^2 + 1 ≤ ∑ j,
    (PeriodicFourierPairing.signedFrequency i j)^2 from hz)

/-- In positive dimension, with smoothness greater than half the
dimension, consider [an integer cutoff radius n](hyp:n) and
[a periodic RKHS function](hyp:f). If [all its coefficients inside the cutoff
vanish](hyp:hf), then [its squared population L2 norm is at most its squared RKHS
norm times $(1+4\pi^2(n^2+1))^{-s}$](goal). -/
lemma tail_comparison (n : ℕ) (f : PeriodicH d s hs)
    (hf : ∀ i ∈ modes d n, (basis d s hd hs).repr f i = 0) :
    ‖kernelL2 (cubeMeasure d) f‖^2 ≤
      (1+4*Real.pi^2*((n : ℝ)^2+1))^(-s) * ‖f‖^2 := by
  have hs0 : 0 < s := lt_of_le_of_lt (by positivity) hs
  rw [← (population_energy hd hs f).tsum_eq, ← ((native_energy hd hs f).mul_left ((1+4*Real.pi^2*((n : ℝ)^2+1))^(-s))).tsum_eq]
  apply (population_energy hd hs f).summable.tsum_le_tsum _
    ((native_energy hd hs f).summable.mul_left _)
  intro i
  by_cases hi : i ∈ modes d n
  · simp only [hf i hi, zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl]
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [eigenvalue_eq]
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
    nlinarith [energy_gap n i hi, sq_nonneg Real.pi]

/-- In positive dimension, with smoothness greater than half the
dimension, fix [an integer cutoff radius](hyp:n) and
[a periodic RKHS function](hyp:f). If [the function is a linear combination of
the native basis modes inside the cutoff](hyp:hf), then, for [any mode](hyp:i)
[outside that cutoff](hyp:hi), [its coefficient is zero](goal). -/
lemma head_coefficient_zero (n : ℕ) (f : PeriodicH d s hs)
    (hf : f ∈ Submodule.span ℝ ((basis d s hd hs) '' (modes d n : Set _)))
    (i : PeriodicRealBasis.Index d) (hi : i ∉ modes d n) :
    (basis d s hd hs).repr f i = 0 := by
  classical
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    have hij : j ≠ i := by intro h; exact hi (h ▸ hj)
    simp [HilbertBasis.repr_self, hij]
  | zero => simp
  | add x y hx hy hx0 hy0 => simp only [map_add, lp.coeFn_add, Pi.add_apply, hx0, hy0, add_zero]
  | smul a x hx hx0 => simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hx0, mul_zero]

/-- In positive dimension, with smoothness greater than half the
dimension, fix [an integer cutoff radius n](hyp:n) and
[a periodic RKHS function](hyp:f). If [the function lies in the span of the
native modes inside the cutoff](hyp:hf), then [its squared population L2 norm
is at least $(1+4\pi^2 n^2)^{-s}$ times its squared RKHS norm](goal). -/
lemma head_comparison (n : ℕ) (f : PeriodicH d s hs)
    (hf : f ∈ Submodule.span ℝ ((basis d s hd hs) '' (modes d n : Set _))) :
    (1+4*Real.pi^2*(n : ℝ)^2)^(-s) * ‖f‖^2 ≤
      ‖kernelL2 (cubeMeasure d) f‖^2 := by
  have hs0 : 0 < s := lt_of_le_of_lt (by positivity) hs
  rw [← ((native_energy hd hs f).mul_left ((1+4*Real.pi^2*(n : ℝ)^2)^(-s))).tsum_eq,
    ← (population_energy hd hs f).tsum_eq]
  apply ((native_energy hd hs f).summable.mul_left _).tsum_le_tsum _
    (population_energy hd hs f).summable
  intro i
  by_cases hi : i ∈ modes d n
  · exact mul_le_mul_of_nonneg_right ((mem_modes_iff_eigenvalue s hs0 i).mp hi)
      (sq_nonneg _)
  · simp only [head_coefficient_zero hd hs n f hf i hi,
      zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl]

include hd in
/-- In positive dimension, with smoothness greater than half the
dimension, take [any ordered Mercer system for the periodic RKHS](hyp:eigen)
and [an integer cutoff radius n](hyp:n). Then [the eigenvalue whose zero-based
index equals the number of modes inside the cutoff is at most
$(1+4\pi^2(n^2+1))^{-s}$](goal). -/
lemma ordered_upper_cutoff
    (eigen : {data : (ℕ → ℝ) × (ℕ → PeriodicH d s hs) //
      orderedMercer (cubeMeasure d) data}) (n : ℕ) :
    eigen.1.1 (modes d n).card ≤ (1+4*Real.pi^2*((n : ℝ)^2+1))^(-s) := by
  classical
  let A : PeriodicH d s hs →ₗ[ℝ] ((modes d n) → ℝ) :=
    LinearMap.pi fun i => (innerSL ℝ (basis d s hd hs i)).toLinearMap
  have hW : finrank ℝ ((modes d n) → ℝ) ≤ (modes d n).card := by simp
  let c : ℝ := (1+4*Real.pi^2*((n : ℝ)^2+1))^(-s)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hbound : eigen.1.1 (modes d n).card ≤ (Real.sqrt c)^2 := by
    apply mercer_finite_rank_upper (periodicKappa d s hs) (periodicKappa_setup d s hs)
      eigen (modes d n).card A hW
    intro f hf
    have ht := tail_comparison hd hs n f (fun i hi => by
      simpa [A, HilbertBasis.repr_apply_apply] using congrFun hf ⟨i, hi⟩)
    have he : (Real.sqrt c * ‖f‖)^2 = c * ‖f‖^2 := by
      rw [mul_pow, Real.sq_sqrt hc]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (ht.trans_eq he.symm)
  simpa only [Real.sq_sqrt hc] using hbound

include hd in
/-- In positive dimension, with smoothness greater than half the
dimension, take [any ordered Mercer system](hyp:eigen),
[an integer cutoff radius n](hyp:n), and [a zero-based eigenvalue index j](hyp:j).
If [j is smaller than the number of modes inside the cutoff](hyp:hj), then
[the eigenvalue at j is at least $(1+4\pi^2 n^2)^{-s}$](goal). -/
lemma ordered_lower_cutoff
    (eigen : {data : (ℕ → ℝ) × (ℕ → PeriodicH d s hs) //
      orderedMercer (cubeMeasure d) data}) (n j : ℕ) (hj : j < (modes d n).card) :
    (1+4*Real.pi^2*(n : ℝ)^2)^(-s) ≤ eigen.1.1 j := by
  classical
  let V := Submodule.span ℝ ((basis d s hd hs) '' (modes d n : Set _))
  let v : (modes d n) → PeriodicH d s hs := fun i => basis d s hd hs i
  have hrange : Set.range v = (basis d s hd hs) '' (modes d n : Set _) := by
    ext x
    simp [v]
  letI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ
    ((modes d n).finite_toSet.image _)
  have hdim : finrank ℝ V = (modes d n).card := by
    have hv := (basis d s hd hs).orthonormal.linearIndependent.comp
      (fun i : (modes d n) => i.val) Subtype.val_injective
    have h := finrank_span_eq_card hv
    change finrank ℝ (Submodule.span ℝ (Set.range v)) = Fintype.card (modes d n) at h
    rw [hrange] at h
    simpa only [V, Fintype.card_coe] using h
  exact mercer_finite_subspace_lower (periodicKappa d s hs) (periodicKappa_setup d s hs)
    eigen j V (by rw [hdim]; exact hj) _ (fun f hf => head_comparison hd hs n f hf)

include hd in
/-- In positive dimension, with smoothness greater than half the
dimension, take [any ordered Mercer system](hyp:eigen),
[an integer radius m](hyp:m), and [a zero-based eigenvalue index n](hyp:n).
If [$(2m+1)^d\le n$](hyp:hn), then [the eigenvalue at n is at most
$(1+4\pi^2(m^2+1))^{-s}$](goal). -/
lemma ordered_upper_box
    (eigen : {data : (ℕ → ℝ) × (ℕ → PeriodicH d s hs) //
      orderedMercer (cubeMeasure d) data}) (m n : ℕ) (hn : (2*m+1)^d ≤ n) :
    eigen.1.1 n ≤ (1+4*Real.pi^2*((m : ℝ)^2+1))^(-s) := by
  have hc : (modes d m).card ≤ (2*m+1)^d := by
    rw [card_modes]
    exact card_ball_upper d m
  exact (eigen.2.2.1 (hc.trans hn)).trans (ordered_upper_cutoff hd hs eigen m)

include hd in
/-- In positive dimension, with smoothness greater than half the
dimension, for [any ordered Mercer system](hyp:eigen) and
[any nonnegative integer m](hyp:m), [the eigenvalue at zero-based index
$(2m+1)^d-1$ is at least $(1+4\pi^2d^2m^2)^{-s}$](goal). -/
lemma ordered_lower_box
    (eigen : {data : (ℕ → ℝ) × (ℕ → PeriodicH d s hs) //
      orderedMercer (cubeMeasure d) data}) (m : ℕ) :
    (1+4*Real.pi^2*(d : ℝ)^2*(m : ℝ)^2)^(-s) ≤
      eigen.1.1 ((2*m+1)^d-1) := by
  have hcard : (2*m+1)^d ≤ (modes d (d*m)).card := by
    rw [card_modes]
    exact card_ball_lower_scaled d m (Nat.one_le_iff_ne_zero.mpr hd)
  have hj : (2*m+1)^d-1 < (modes d (d*m)).card :=
    lt_of_lt_of_le (Nat.sub_lt (by positivity) (by omega)) hcard
  have h := ordered_lower_cutoff hd hs eigen (d*m) _ hj
  simpa only [Nat.cast_mul, mul_pow, mul_assoc] using h

end Papers.CateLrNov22.Prior.PeriodicSpectralComparison
