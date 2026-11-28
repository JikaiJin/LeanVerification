module
public import Papers.CateLrNov22.Prior.Helpers.PeriodicExtension

/-! Realization of the interior-supported periodic packet and its all-coefficient energy.
The remaining periodic-space identification obligation is used explicitly.
-/

public section

set_option linter.style.whitespace false

namespace Papers.CateLrNov22.Prior
open MeasureTheory StatLean.NonparametricStatistics
open scoped BigOperators
noncomputable section

/-- For [smoothness s](hyp:s) [greater than half the dimension](hyp:hs), let
[F be a continuous function on Euclidean space](hyp:F). If [F vanishes outside
the open unit cube](hyp:hsupp) and [its squared Fourier coefficients weighted by
$(1+4\pi^2\lVert k\rVert^2)^s$ have a finite sum](hyp:hfinite), then
[there is a periodic RKHS function agreeing with F on the cube whose RKHS norm
equals the periodic Fourier norm of F](goal). -/
lemma periodic_supported_realization {d : ℕ} (s : ℝ) (hs : (d : ℝ)/2 < s)
    (F : C(Euclid d, ℝ))
    (hsupp : Function.support F ⊆ {x | ∀ j, x j ∈ Set.Ioo (0 : ℝ) 1})
    (hfinite : Summable (fun k : Fin d → ℤ =>
      (1+4*Real.pi^2*∑ j, (k j : ℝ)^2)^s * ‖periodicFourierCoefficient d F k‖^2)) :
    ∃ f : PeriodicH d s hs,
      (∀ x : Cube d, f x = F (cubeEuclid d x)) ∧ ‖f‖ = periodicNorm d s F := by
  obtain ⟨P, hper, hval⟩ := supported_periodic_extension F hsupp
  have hP : assumption_pin_23 d s P := by
    refine ⟨hper, ?_⟩
    simpa only [periodic_coefficient_eq_of_cube_eq F P hval] using hfinite
  obtain ⟨f, hf, hnorm⟩ := (periodic_space_identification d s hs).2 P hP
  exact ⟨f, fun x => (hf x).symm.trans (hval x),
    hnorm.symm.trans (periodic_norm_eq_of_cube_eq F P hval s)⟩

/-- For [a Schwartz profile](hyp:phi) and [smoothness s](hyp:s)
[greater than half the dimension](hyp:hs), [there is a positive normalization
constant such that every finite family of translated, rescaled copies of the
profile, at any scale between zero and one, with disjoint closed supports inside
the open cube, can be represented in the periodic RKHS after multiplication by
the constant times the scale to the power $s-d/2$; every linear combination of
these representatives has squared RKHS norm at most the sum of squared
coefficients](goal). -/
lemma periodic_tiled_normalized_realization {d : ℕ} (phi : SchwartzMap (Euclid d) ℝ)
    (s : ℝ) (hs : (d : ℝ)/2 < s) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ (I : Type) [Fintype I],
      ∀ eps : ℝ, 0 < eps → eps ≤ 1 → ∀ centers : I → Euclid d,
      ∀ F : I → SchwartzMap (Euclid d) ℝ,
      (∀ i x, F i x = phi (eps⁻¹ • (x-centers i))) →
      Pairwise (fun i j => Disjoint (tsupport (F i)) (tsupport (F j))) →
      (∀ i, tsupport (F i) ⊆ {x | ∀ j, x j ∈ Set.Ioo (0 : ℝ) 1}) →
      ∃ h : I → PeriodicH d s hs,
        (∀ i x, h i x = (c0*eps^(s-(d : ℝ)/2))*F i (cubeEuclid d x)) ∧
        ∀ b : I → ℝ, ‖∑ i, b i • h i‖^2 ≤ ∑ i, b i^2 := by
  classical
  have hs0 : 0 ≤ s := (by positivity : (0 : ℝ) ≤ (d : ℝ)/2).trans hs.le
  obtain ⟨C, hC, henergy⟩ := periodic_tiled_schwartz_energy phi s hs0
  let c0 := (Real.sqrt (C+1))⁻¹
  have hc0 : 0 < c0 := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hcC : c0^2*C ≤ 1 := by
    have hsq : (Real.sqrt (C+1))^2 = C+1 := Real.sq_sqrt (by linarith)
    dsimp only [c0]
    rw [inv_pow, ← div_eq_inv_mul]
    apply (div_le_one (by positivity : 0 < (Real.sqrt (C+1))^2)).mpr
    linarith
  refine ⟨c0, hc0, ?_⟩
  intro I inst eps heps heps1 centers F hF hdis hsupp
  let amp := c0*eps^(s-(d : ℝ)/2)
  have hsumSupport (b : I → ℝ) :
      tsupport (∑ i, b i • F i : SchwartzMap (Euclid d) ℝ) ⊆
        {x | ∀ j, x j ∈ Set.Ioo (0 : ℝ) 1} := by
    have hpartial (t : Finset I) :
        tsupport (∑ i ∈ t, b i • F i : SchwartzMap (Euclid d) ℝ) ⊆
          {x | ∀ j, x j ∈ Set.Ioo (0 : ℝ) 1} := by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert i t hit ih =>
        simp only [Finset.sum_insert hit]
        change tsupport (fun x => b i * F i x + (∑ j ∈ t, b j • F j) x) ⊆ _
        exact (tsupport_add _ _).trans (Set.union_subset
          (tsupport_mul_subset_right.trans (hsupp i)) ih)
    simpa only [Finset.mem_univ, forall_const, Finset.sum_const_zero] using hpartial Finset.univ
  have hclosed (b : I → ℝ) :
      tsupport (∑ i, b i • F i : SchwartzMap (Euclid d) ℝ) ⊆
        {x | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1} :=
    fun x hx j => Set.Ioo_subset_Icc_self (hsumSupport b hx j)
  have hrealize (b : I → ℝ) :
      ∃ f : PeriodicH d s hs,
        (∀ x : Cube d, f x = ∑ i, b i * F i (cubeEuclid d x)) ∧
        ‖f‖^2 ≤ C*eps^((d : ℝ)-2*s)*∑ i, b i^2 := by
    have hE := henergy I eps heps heps1 centers F hF hdis b (hclosed b)
    obtain ⟨f, hf, hn⟩ := periodic_supported_realization s hs
      (∑ i, b i • F i : SchwartzMap (Euclid d) ℝ).toContinuousMap
      ((subset_closure).trans (hsumSupport b)) hE.1
    refine ⟨f, ?_, ?_⟩
    · intro x
      specialize hf x
      change f x = (∑ i, b i • F i : SchwartzMap (Euclid d) ℝ) (cubeEuclid d x) at hf
      simpa only [sum_apply, smul_apply, smul_eq_mul] using hf
    · rw [hn]
      exact hE.2
  choose h hh hnorm using fun i : I => hrealize (fun j => if j=i then amp else 0)
  have hval (i : I) (x : Cube d) : h i x = amp*F i (cubeEuclid d x) := by
    simpa only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] using hh i x
  refine ⟨h, hval, ?_⟩
  intro b
  obtain ⟨f, hf, hn⟩ := hrealize (fun i => amp*b i)
  have heq : f = ∑ i, b i • h i := by
    apply RKHS.ext
    intro x
    rw [hf]
    rw [← inner_kernelFun x, inner_sum]
    simp only [inner_smul_right, inner_kernelFun, hval]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [← heq]
  calc
    ‖f‖^2 ≤ C*eps^((d : ℝ)-2*s)*∑ i, (amp*b i)^2 := hn
    _ = (c0^2*C) * ∑ i, b i^2 := by
      simp_rw [mul_pow]
      rw [← Finset.mul_sum]
      have he : eps^((d : ℝ)-2*s)*amp^2 = c0^2 := by
        dsimp only [amp]
        rw [mul_pow, ← Real.rpow_mul_natCast heps.le, mul_left_comm,
          ← Real.rpow_add heps]
        have hexp : (d : ℝ)-2*s+(s-(d : ℝ)/2)*2 = 0 := by ring
        norm_num only [Nat.cast_ofNat]
        rw [hexp, Real.rpow_zero, mul_one]
      calc
        _ = C*(eps^((d : ℝ)-2*s)*amp^2)*∑ i, b i^2 := by ring
        _ = _ := by rw [he]; ring
    _ ≤ ∑ i, b i^2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hcC
        (Finset.sum_nonneg fun i _ => sq_nonneg (b i))

end
end Papers.CateLrNov22.Prior
