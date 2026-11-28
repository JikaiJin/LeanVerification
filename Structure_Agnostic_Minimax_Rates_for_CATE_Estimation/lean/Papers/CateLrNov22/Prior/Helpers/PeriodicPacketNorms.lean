module
public import Papers.CateLrNov22.Prior.Helpers.PeriodicExtension
public import Papers.CateLrNov22.Prior.Helpers.TIProfileBounds

/-! Exact cube norms of the physical periodic packets, before any RKHS identification. -/

public section

set_option linter.style.whitespace false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal
noncomputable section

/-- Suppose [the scale eps is positive](hyp:heps), [the amplitude constant
c0 is positive](hyp:hc0), [the Schwartz profile phi takes values between
zero and one](hyp:hphi), [F is phi translated to q and rescaled by
eps](hyp:hF), and [the support of F is contained in the unit cube](hyp:hsupp).
For [a real function h on the cube](hyp:h) that [equals F times
c0 eps raised to the power s − d/2](hyp:hh), [h belongs to both L¹ and L²
under the cube measure; its L¹ norm is c0 times the integral of phi times
eps raised to the power s + d/2, its L² norm is the square root of c0²
times the integral of phi² times eps raised to the power s, and its
essential supremum norm is at most c0 eps raised to the power s − d/2](goal). -/
lemma periodic_packet_physical_norms {d : ℕ}
    (phi F : SchwartzMap (Euclid d) ℝ) (q : Euclid d) (eps c0 s : ℝ)
    (heps : 0 < eps) (hc0 : 0 < c0) (hphi : ∀ x, 0 ≤ phi x ∧ phi x ≤ 1)
    (hF : ∀ x, F x = phi (eps⁻¹ • (x-q)))
    (hsupp : tsupport F ⊆ {x | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1})
    (h : Cube d → ℝ)
    (hh : ∀ x, h x = (c0*eps^(s-(d : ℝ)/2))*F (cubeEuclid d x)) :
    MemLp h 1 (cubeMeasure d) ∧ MemLp h 2 (cubeMeasure d) ∧
      populationNorm (cubeMeasure d) 1 h =
        (c0*(∫ x, phi x))*eps^(s+(d : ℝ)/2) ∧
      populationNorm (cubeMeasure d) 2 h =
        Real.sqrt (c0^2*(∫ x, (phi x)^2))*eps^s ∧
      normBound (cubeMeasure d) ⊤ h (c0*eps^(s-(d : ℝ)/2)) := by
  let amp := c0*eps^(s-(d : ℝ)/2)
  have hamp : 0 < amp := mul_pos hc0 (Real.rpow_pos_of_pos heps _)
  have hmeas : Measurable h := by
    have heq : h = fun x => amp*F (cubeEuclid d x) := funext hh
    rw [heq]
    unfold cubeEuclid
    fun_prop
  have hn (x) : 0 ≤ h x := by rw [hh, hF]; exact mul_nonneg hamp.le (hphi _).1
  have hb (x) : ‖h x‖ ≤ amp := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hn x), hh, hF]
    exact (mul_le_mul_of_nonneg_left (hphi _).2 hamp.le).trans_eq (mul_one amp)
  have hmem (r : ℝ≥0∞) : MemLp h r (cubeMeasure d) :=
    MemLp.of_bound hmeas.aestronglyMeasurable amp (Filter.Eventually.of_forall hb)
  have hzero (x : Euclid d) (hx : ¬ ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) : F x = 0 := by
    by_contra hne
    exact hx (hsupp (subset_closure hne))
  have hI1 : (∫ x, h x ∂cubeMeasure d) =
      (c0*(∫ x, phi x))*eps^(s+(d : ℝ)/2) := by
    simp_rw [hh]
    rw [integral_const_mul, cube_integral_supported F hzero]
    simp_rw [hF]
    rw [ti_physical_dilation phi q eps heps]
    calc
      _ = (amp*eps^d)*(∫ x, phi x) := by ring
      _ = _ := by
        have hp := ti_packet_l1_power eps c0 1 s d heps
        simp only [one_mul] at hp
        rw [show c0*eps^(s-(d : ℝ)/2)*eps^d = c0*eps^(s+(d : ℝ)/2) from hp]
        ring
  have hI2 : (∫ x, (h x)^2 ∂cubeMeasure d) =
      (c0^2*(∫ x, (phi x)^2))*(eps^s)^2 := by
    simp_rw [hh, mul_pow]
    rw [integral_const_mul,
      cube_integral_supported (fun x => (F x)^2) (fun x hx => by rw [hzero x hx]; norm_num)]
    simp_rw [hF]
    rw [ti_physical_square_dilation phi q eps heps]
    calc
      _ = (amp^2*eps^d)*(∫ x, (phi x)^2) := by ring
      _ = _ := by
        have hp := ti_packet_l2_power eps c0 1 s d heps
        simp only [one_mul] at hp
        rw [show (c0*eps^(s-(d : ℝ)/2))^2*eps^d = c0^2*(eps^s)^2 from hp]
        ring
  refine ⟨hmem 1, hmem 2, ?_, ?_, ?_⟩
  · exact (ti_l1_integral (cubeMeasure d) h (hmem 1) hn).trans hI1
  · have hsq := (ti_l2_square_integral (cubeMeasure d) h (hmem 2)).trans hI2
    have ht : (Real.sqrt (c0^2*(∫ x, (phi x)^2))*eps^s)^2 =
        (c0^2*(∫ x, (phi x)^2))*(eps^s)^2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (sq_nonneg _) (integral_nonneg fun x => sq_nonneg _))]
    exact (sq_eq_sq₀ ENNReal.toReal_nonneg (by positivity)).mp (hsq.trans ht.symm)
  · exact eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall hb)

end
end Papers.CateLrNov22.Prior
