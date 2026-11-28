module
public import Papers.CateLrNov22.Prior.Helpers.MercerSampling
public import Papers.CateLrNov22.Prior.Helpers.TiledSampling
public import Papers.CateLrNov22.Prior.Helpers.GaussianSampling
public import Papers.CateLrNov22.Prior.Helpers.SamplingScale

/-! Source sampling families at a uniform fraction of the interior radius. -/

public section

set_option linter.style.whitespace false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

/-- For [a population norm exponent r](hyp:r), if [the smaller effective radius is nonnegative](hyp:ha), [it does not exceed the
larger radius](hyp:hab), and [the functions form a localized RKHS packing family at the
smaller radius](hyp:h), then [the same functions and constants form such a family at
the larger radius](goal). -/
lemma sampling_family_radius_mono (r : ℝ≥0∞) (n J : ℕ) (psi : Fin J → H)
    (cR CR Gamma Lambda a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (h : assumption_localized_rkhs_packing_family (cubeMeasure d) r n J psi
      cR CR Gamma Lambda a) :
    assumption_localized_rkhs_packing_family (cubeMeasure d) r n J psi
      cR CR Gamma Lambda b := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, ?_⟩
  exact h.2.2.2.2.2.2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ha hab 2) (Nat.cast_nonneg n))

/-- If [the maximum radius is positive](hyp:hR), [the margin is positive](hyp:hc), and
[the kernel bound is nonnegative](hyp:hk), then [there exists a positive fraction such
that, for every positive interior radius at most the maximum radius, that fraction times
the interior radius is at most both half the interior radius and half the margin divided
by one plus the kernel bound](goal). -/
lemma sampling_effective_radius_fraction (R c kappa : ℝ) (hR : 0 < R)
    (hc : 0 < c) (hk : 0 ≤ kappa) :
    ∃ b : ℝ, 0 < b ∧ ∀ rho : ℝ, 0 < rho → rho ≤ R →
      b*rho ≤ min (rho/2) ((c/2)/(1+kappa)) := by
  let b := min (1/2) (c/(2*(1+kappa)*R))
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨b, hb, ?_⟩
  intro rho hrho hrhoR
  apply le_min
  · have hh := mul_le_mul_of_nonneg_right (min_le_left (1/2) (c/(2*(1+kappa)*R))) hrho.le
    dsimp [b]
    linarith
  · calc
      b*rho ≤ b*R := mul_le_mul_of_nonneg_left hrhoR hb.le
      _ ≤ (c/(2*(1+kappa)*R))*R :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le
      _ = _ := by field_simp <;> ring

/-- For [a population norm exponent r](hyp:r), if [a linear isometry onto the Gaussian RKHS preserves every function value](hyp:he)
and [the Gaussian functions form a localized RKHS packing family](hyp:hf), then [their
inverse images under the isometry form a localized packing family in the original RKHS
with the same exponent, sample size, dimension, constants, and effective radius](goal). -/
lemma sampling_gaussian_family_transport (sigma : ℝ)
    (e : H ≃ₗᵢ[ℝ] GaussianH d sigma)
    (he : ∀ f x, RKHS.coeCLM ℝ (e f) x = f x)
    (r : ℝ≥0∞) (n J : ℕ) (psi : Fin J → GaussianH d sigma)
    (cR CR Gamma Lambda Rstar : ℝ)
    (hf : assumption_localized_rkhs_packing_family (cubeMeasure d) r n J psi
      cR CR Gamma Lambda Rstar) :
    assumption_localized_rkhs_packing_family (cubeMeasure d) r n J
      (fun j => e.symm (psi j)) cR CR Gamma Lambda Rstar := by
  have heval (b : Fin J → ℝ) :
      (fun x => (∑ j, b j • e.symm (psi j)) x) = (fun x => (∑ j, b j • psi j) x) := by
    funext x
    have heq : e (∑ j, b j • e.symm (psi j)) = ∑ j, b j • psi j := by
      simp only [map_sum, map_smul, LinearIsometryEquiv.apply_symm_apply]
    have hh := he (∑ j, b j • e.symm (psi j)) x
    rw [heq] at hh
    exact hh.symm
  refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, ?_, hf.2.2.2.2.2.2⟩
  obtain ⟨hriesz, hsign, hnorm⟩ := hf.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro b
    simpa only [kernelNorm, populationNorm, heval] using hriesz b
  · intro omega
    simpa only [normBound, heval] using hsign omega
  · intro omega
    have hh := hnorm omega
    rwa [show (∑ j, sign (omega j) • e.symm (psi j)) =
      e.symm (∑ j, sign (omega j) • psi j) by simp only [map_sum, map_smul],
      LinearIsometryEquiv.norm_map]

/-- For [a population norm exponent r](hyp:r), suppose [the cube dimension is at least one](hyp:hd), [the norm exponent is at least
two](hyp:hr), [the maximum radius and margin are positive](hyp:hR,hc), and [the RKHS
satisfies the setup assumptions with the specified kernel bound](hyp:hk). If [either
the polynomial sampling assumptions hold and the rate is the radius to the power
p divided by one plus p times sample size to the power minus one over twice one plus p,
or the Gaussian assumptions hold and the rate is inverse square root sample size times
the Gaussian logarithmic scale at sample size times squared radius to the power half
the dimension](hyp:hcase), then [there are positive packing constants and a positive rate
comparison constant, uniform over positive interior radii up to the maximum radius,
such that at every sufficiently large positive sample size the rate is nonnegative and
a localized packing family exists at the minimum of half the interior radius and half
the margin divided by one plus the kernel bound, with the square root of dimension over
sample size at least the comparison constant times that rate](goal). -/
lemma sampling_case_families (hd : 1 ≤ d) (r : ℝ≥0∞) (hr : 2 ≤ r)
    (R c kappa p cLambda CLambda sigma : ℝ) (hR : 0 < R) (hc : 0 < c)
    (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
    (S : ℝ → ℕ → ℝ)
    (hcase :
      (assumption_rkhs_sampling_polynomial_case (H := H) (cubeMeasure d)
        (mercer_system (cubeMeasure d) eigen).1 r p cLambda CLambda ∧
        S = fun (rho : ℝ) (n : ℕ) => rho^(p/(1+p))*(n : ℝ)^(-1/(2*(1+p)))) ∨
      (assumption_lr_minimax_gaussian_case d sigma (H := H) ∧
        S = fun (rho : ℝ) (n : ℕ) => (n : ℝ)^(-1/2 : ℝ)*gauss_scale (n*rho^2)^((d : ℝ)/2))) :
    ∃ cR CR Gamma B : ℝ, 0 < cR ∧ 0 < CR ∧ 0 < Gamma ∧ 0 < B ∧
      ∀ rho : ℝ, 0 < rho → rho ≤ R → ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → 1 ≤ n →
        0 ≤ S rho n ∧ ∃ (J : ℕ) (psi : Fin J → H) (Lambda : ℝ),
          assumption_localized_rkhs_packing_family (cubeMeasure d) r n J psi cR CR Gamma Lambda
            (min (rho/2) ((c/2)/(1+kappa))) ∧ B*S rho n ≤ Real.sqrt (J/(n : ℝ)) := by
  obtain ⟨b, hb, hfrac⟩ := sampling_effective_radius_fraction R c kappa hR hc hk.2.2.1
  rcases hcase with ⟨hpoly, rfl⟩ | ⟨hgauss, rfl⟩
  · have hdata : assumption_pin_20 (cubeMeasure d) (mercer_system (cubeMeasure d) eigen) :=
      eigen.2.2.2.2.2.2.1
    have hfamily : ∃ cR CR Gamma cS : ℝ, 0 < cR ∧ 0 < CR ∧ 0 < Gamma ∧ 0 < cS ∧
        ∀ Rstar : ℝ, 0 < Rstar → ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → 1 ≤ n →
          ∃ J : ℕ, ∃ psi : Fin J → H, ∃ Lambda : ℝ,
            assumption_localized_rkhs_packing_family (cubeMeasure d) r n J psi cR CR Gamma Lambda Rstar ∧
            cS*Rstar^(p/(1+p))*(n : ℝ)^(-1/(2*(1+p))) ≤ Real.sqrt (J/(n : ℝ)) := by
      rcases hpoly with ⟨hp, ht⟩ | ⟨rfl, hcap⟩
      · obtain ⟨cR, CR, Gamma, cS, hcR, hCR, hGamma, hcS, hf⟩ :=
          tiled_sampling_families (Cube d) H (cubeMeasure d) p hp ht
        exact ⟨cR, CR, Gamma, cS, hcR, hCR, hGamma, hcS, hf r hr⟩
      · exact mercer_sampling_families (Cube d) H (cubeMeasure d) p cLambda CLambda kappa
          eigen hk.2.2.2.1 hcap hdata
    obtain ⟨cR, CR, Gamma, cS, hcR, hCR, hGamma, hcS, hf⟩ := hfamily
    refine ⟨cR, CR, Gamma, cS*b^(p/(1+p)), hcR, hCR, hGamma, by positivity, ?_⟩
    intro rho hrho hrhoR
    obtain ⟨n0, hn0⟩ := hf (b*rho) (mul_pos hb hrho)
    refine ⟨n0, fun n hn hn1 => ⟨by positivity, ?_⟩⟩
    obtain ⟨J, psi, Lambda, hp, hs⟩ := hn0 n hn hn1
    refine ⟨J, psi, Lambda, sampling_family_radius_mono r n J psi cR CR Gamma Lambda
      (b*rho) _ (by positivity) (hfrac rho hrho hrhoR) hp, ?_⟩
    rw [Real.mul_rpow hb.le hrho.le] at hs
    nlinarith only [hs]
  · obtain ⟨hsigma, e, he⟩ := hgauss
    obtain ⟨cR, CR, Gamma, cS, hcR, hCR, hGamma, hcS, hf⟩ :=
      gaussian_sampling_families_native d sigma hd hsigma
    obtain ⟨B, hB, hcomp⟩ := sampling_gaussian_radius_comparison d b hb
    refine ⟨cR, CR, Gamma, cS*B, hcR, hCR, hGamma, mul_pos hcS hB, ?_⟩
    intro rho hrho hrhoR
    obtain ⟨n0, hn0⟩ := hf r hr (b*rho) (mul_pos hb hrho)
    refine ⟨n0, fun n hn hn1 => ⟨by
      exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        (Real.rpow_nonneg (GaussianLogScale.ell_pos (by positivity)).le _), ?_⟩⟩
    obtain ⟨J, psi, Lambda, hp, hs⟩ := hn0 n hn hn1
    refine ⟨J, fun j => e.symm (psi j), Lambda,
      sampling_family_radius_mono r n J _ cR CR Gamma Lambda (b*rho) _
        (by positivity) (hfrac rho hrho hrhoR)
        (sampling_gaussian_family_transport sigma e he r n J psi cR CR Gamma Lambda _ hp), ?_⟩
    have hh := mul_le_mul_of_nonneg_left (hcomp rho n) hcS.le
    apply le_trans _ hs
    simpa only [mul_assoc] using hh

end
end Papers.CateLrNov22.Prior
